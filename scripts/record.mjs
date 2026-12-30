// Generate raw receipts and readbacks only. Booking is done independently in Python.
import assert from "node:assert/strict";
import {writeFileSync} from "node:fs";
import {join} from "node:path";
import {MaxUint256} from "ethers";
import {actor, compile, network} from "./evm.mjs";

const offer = "requestDeposit(uint256,address,address)";
const take = "deposit(uint256,address)";
const unit = 10n ** 18n;
const cases = {
  baseline: [
    {move: 8_000_001n, deposits: [7_100_099n], redemptions: [2n * unit + 3n]}
  ],
  good: [
    {move: 30_000_003n, deposits: [30_100_053n, 40_200_071n],
      redemptions: [17n * unit + 11n, 8n * unit + 31n]},
    {move: 21_500_057n, deposits: [9_000_017n, 11_500_027n],
      redemptions: [3n * unit + 123n, 5n * unit + 765n]}
  ],
  alternate: [
    {move: -12_700_091n, deposits: [18_000_007n, 5_000_011n, 11_000_019n],
      redemptions: [6n * unit + 4n]},
    {move: 9_100_031n, deposits: [4_000_017n],
      redemptions: [9n * unit + 111n, 6n * unit + 92n, 2n * unit + 153n]}
  ]
};

async function record(artifacts, plan) {
  const {vault, token, sleeve, safe, valuer, owner, current} = await network(artifacts);
  const subscribers = [], redeemers = [];
  const count = name => plan.map(r => r[name].length).reduce((a, b) => a + b);
  for (let i = 0; i < count("deposits"); i++) subscribers.push(actor(101 + i));
  for (let i = 0; i < count("redemptions"); i++) redeemers.push(actor(201 + i));
  for (const user of [...subscribers, ...redeemers]) {
    await token.call("transfer", [user, 250_000_000n]);
    await token.call("approve", [vault.address, MaxUint256], user);
  }

  // Seed outside the certified window using a real asynchronous deposit and
  // claim. A second Sleeve investor makes previewRedeem a pro-rata mark.
  await token.call("approve", [vault.address, MaxUint256]);
  const seed = await vault.call(offer, [1_000_000_000n, owner, owner]);
  const locked = seed.receipt.logs.filter(l => l.emitter === token.address)
    .map(l => token.iface.parseLog(l)).filter(e => e.name === "Transfer");
  assert.equal(locked.length, 1);
  const silo = locked[0].args.to.toLowerCase();
  const venue = {asset: token.address, vault: vault.address, sleeve: sleeve.address,
    safe, silo, valuer};
  await vault.call("updateNewTotalAssets", [0n], valuer);
  await vault.call("settleDeposit", [0n], safe);
  await vault.call(take, [1_000_000_000n, owner]);
  for (const user of redeemers) await vault.call("transfer", [user, 50n * unit]);
  await sleeve.call("deposit", [400_000_000n, safe], safe);
  await sleeve.call("deposit", [100_000_019n, owner]);

  async function balances() {
    return {
      cash: await token.read("balanceOf", safe),
      supply: await vault.read("totalSupply"),
      assets: await vault.read("totalAssets"),
      heldCash: await token.read("balanceOf", vault.address),
      heldShares: await vault.read("balanceOf", vault.address),
      siloCash: await token.read("balanceOf", silo),
      siloShares: await vault.read("balanceOf", silo)
    };
  }
  async function status(side, id, user) {
    return {pending: await vault.read("pending" + side + "Request", id, user),
      claimable: await vault.read("claimable" + side + "Request", id, user)};
  }
  const opening = {atBlock: current(), balances: await balances(),
    depositEpoch: seed.value + 2n, redeemEpoch: 2n,
    position: {units: await sleeve.read("balanceOf", safe), issued: await sleeve.read("totalSupply"),
      backing: await sleeve.read("totalAssets")}};
  const rounds = [], all = [];
  for (const step of plan) {
    const orders = [];
    for (const [side, amounts, users] of [["Deposit", step.deposits, subscribers],
      ["Redeem", step.redemptions, redeemers]]) {
      for (const amount of amounts) {
        const user = users.shift();
        const req = await vault.call(side === "Deposit" ? offer : "requestRedeem", [amount, user, user], user);
        const order = {side, request: req.receipt, id: req.value, locked: await status(side, req.value, user)};
        orders.push(order);
        all.push({order, amount, user});
      }
    }
    // A local gain or loss changes the external strategy's quote, not the
    // custodian's liquid balance or the assets in Lagoon's pending silo.
    const change = step.move > 0n
      ? await token.call("transfer", [sleeve.address, step.move])
      : await token.call("loss", [sleeve.address, -step.move]);
    const units = await sleeve.read("balanceOf", safe);
    const mark = {atBlock: current(), cash: await token.read("balanceOf", safe),
      supply: await vault.read("totalSupply"), units, issued: await sleeve.read("totalSupply"),
      backing: await sleeve.read("totalAssets"), preview: await sleeve.read("previewRedeem", units)};
    const nav = mark.cash + mark.preview;
    const proposal = await vault.call("updateNewTotalAssets", [nav], valuer);
    const settlement = await vault.call("settleDeposit", [nav], safe);
    for (const order of orders) {
      order.ready = await status(order.side, order.id, order.request.caller);
    }
    rounds.push({orders, change: change.receipt, mark, proposal: proposal.receipt,
      settlement: settlement.receipt, post: await balances()});
  }
  const cutoff = current();
  // Claims deliberately run in reverse request order, after every close.
  for (const {order, amount, user} of all.reverse()) {
    const dep = order.side === "Deposit";
    const converter = (dep ? "convertToShares" : "convertToAssets") + "(uint256,uint256)";
    order.quote = await vault.read(converter, amount, order.id);
    const claim = await vault.call(dep ? take : "redeem",
      dep ? [amount, user] : [amount, user, user], user);
    assert.equal(claim.value, order.quote);
    order.claim = claim.receipt;
    order.done = await status(order.side, order.id, user);
  }
  return {venue, opening, rounds, cutoff, closing: await balances()};
}

assert.equal(process.argv.length, 3, "node scripts/record.mjs EXISTING_EMPTY_DIRECTORY");
const artifacts = compile();
for (const [name, plan] of Object.entries(cases)) {
  const raw = await record(artifacts, plan);
  const json = JSON.stringify(raw, (_, v) => typeof v === "bigint" ? JSON.rawJSON(v.toString()) : v, 2);
  writeFileSync(join(process.argv[2], name + ".calls.json"), json + "\n", {flag: "wx"});
  console.log(name, "vault residuals", raw.closing.heldCash, raw.closing.heldShares);
}
