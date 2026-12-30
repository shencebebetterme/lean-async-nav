// A private in-process EVM with explicit synthetic blocks. No RPC or wallets.
import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {readFileSync} from "node:fs";
import {createCustomCommon, Mainnet} from "@ethereumjs/common";
import {createEVM} from "@ethereumjs/evm";
import {createAddressFromString} from "@ethereumjs/util";
import {AbiCoder, Interface, concat, getBytes, hexlify, MaxUint256} from "ethers";
import solc from "solc";

const revision = "c39fe2ba60e78790558c271f38e01ed300144abd";

function source(name) {
  if (/^src\/(?:[\w.-]+\/)*\w+\.sol$/.test(name) && !name.includes("..")) {
    return execFileSync("git", ["-C", ".work/lagoon", "show", revision + ":" + name],
      {encoding: "utf8"});
  }
  assert.match(name, /^@openzeppelin\/contracts(?:-upgradeable)?\/(?:[\w-]+\/)*[\w-]+\.sol$/);
  return readFileSync("node_modules/" + name, "utf8");
}

export function compile() {
  assert.match(solc.version(), /^0\.8\.26\+commit\.8a97fa7a/);
  const contents = {
    "src/v0.5.2/Vault.sol": {content: source("src/v0.5.2/Vault.sol")},
    "src/protocol-v1/FeeRegistry.sol": {content: source("src/protocol-v1/FeeRegistry.sol")},
    "Local.sol": {content: readFileSync(new URL("Local.sol", import.meta.url), "utf8")}
  };
  const settings = {
    optimizer: {enabled: true, runs: 1},
    evmVersion: "shanghai",
    remappings: ["@src/=src/"],
    outputSelection: {"*": {"*": ["abi", "evm.bytecode.object"]}}
  };
  const out = JSON.parse(solc.compile(JSON.stringify({language: "Solidity", sources: contents, settings}),
    {import: name => ({contents: source(name)})}));
  assert.deepEqual((out.errors ?? []).filter(e => e.severity === "error").map(e => e.formattedMessage), []);
  return Object.assign({}, ...Object.keys(contents).map(name => out.contracts[name]));
}

const addr = createAddressFromString;
const abi = artifact => new Interface(artifact.abi);
export const actor = n => "0x" + (0x710000 + n).toString(16).padStart(40, "0");

export async function network(artifacts) {
  const evm = await createEVM({common: createCustomCommon({chainId: 31337}, Mainnet, {hardfork: "shanghai"})});
  const owner = actor(1), safe = actor(2), valuer = actor(3);
  let number = 0;
  async function run(opts, caller = owner) {
    if (!opts.isStatic) ++number;
    const header = {number: BigInt(number), timestamp: BigInt(number * 12), gasLimit: 30_000_000n,
      baseFeePerGas: 1n};
    try {
      return await evm.runCall({caller: addr(caller), gasLimit: 20_000_000n, block: {header}, ...opts});
    } finally {
      evm.stateManager.originalStorageCache.clear();
      await evm.journal.cleanup();
    }
  }
  async function deploy(name, ...args) {
    const artifact = artifacts[name], iface = abi(artifact);
    const payload = concat(["0x" + artifact.evm.bytecode.object, iface.encodeDeploy(args)]);
    const {createdAddress: to, execResult: r} = await run({data: getBytes(payload)});
    assert.ok(to && !r.exceptionError, "deploy " + name + ": " + r.exceptionError?.error);
    async function call(fn, args = [], caller = owner) {
      const data = getBytes(iface.encodeFunctionData(fn, args));
      const {execResult: r} = await run({to, data, isStatic: iface.getFunction(fn).constant}, caller);
      assert.ok(!r.exceptionError, fn + ": " + r.exceptionError?.error + " " + hexlify(r.returnValue));
      const values = iface.decodeFunctionResult(fn, r.returnValue);
      const logs = (r.logs ?? []).map(([emitter, topics, bytes]) =>
        ({emitter: hexlify(emitter), topics: topics.map(hexlify), data: hexlify(bytes)}));
      const receipt = {block: number, caller, to: to.toString(), logs};
      return {receipt, value: values.length ? values[0] : undefined};
    }
    const read = async (fn, ...args) => (await call(fn, args)).value;
    return {address: to.toString(), iface, call, read};
  }
  const token = await deploy("TestAsset");
  const sleeve = await deploy("Sleeve", token.address);
  const fees = await deploy("FeeRegistry", false);
  await fees.call("initialize", [owner, actor(4)]);
  const vault = await deploy("Vault", false);
  const params = AbiCoder.defaultAbiCoder().encode(
    ["tuple(address,string,string,address,address,address,address,address,uint16,uint16,bool,uint256)"],
    [[token.address, "Local window", "WINDOW", safe, owner, valuer, owner, actor(5), 0, 0, false, 0]]);
  await vault.call("initialize", [params, fees.address, actor(6)]);
  assert.equal(await vault.read("version"), "v0.5.2");
  assert.equal(await vault.read("safe").then(x => x.toLowerCase()), safe);
  assert.equal(await vault.read("asset").then(x => x.toLowerCase()), token.address);
  assert.equal(await sleeve.read("asset").then(x => x.toLowerCase()), token.address);
  for (const [contract, decimals] of [[vault, 18n], [token, 6n], [sleeve, 6n]]) {
    assert.equal(await contract.read("decimals"), decimals);
  }
  await token.call("approve", [vault.address, MaxUint256], safe);
  await token.call("approve", [sleeve.address, MaxUint256], safe);
  await token.call("approve", [sleeve.address, MaxUint256], owner);
  return {token, sleeve, vault, safe, valuer, owner, current: () => number};
}
