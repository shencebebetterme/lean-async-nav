# Lean Async NAV

Reconcile asynchronous fund subscriptions and redemptions against the price fixed for each request. The checker follows the cash, shares, unclaimed reserves and the accounting journal through a sequence of net asset value (NAV) updates.

[中文](README.zh-CN.md) · [Input guide](docs/trace.md) · [Lean statements](AsyncNAV.lean) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-async-nav)

## A ledger that balances with four wrong prices

An investor requested redemption in epoch 2 and collected after epoch 4 closed. The actual payment was **17,408,000** asset units. Applying the last available price at collection would give **17,688,170**. An indexer that copies the payment from the receipt but looks up the latest price records an inconsistent cost basis.

The experiment executes [Lagoon v0.5.2](https://github.com/hopperlabsxyz/lagoon-v0/blob/c39fe2ba60e78790558c271f38e01ed300144abd/src/v0.5.2/Vault.sol) and an [OpenZeppelin ERC-4626](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/v5.0.0/contracts/token/ERC20/extensions/ERC4626.sol) investment vault in an in-memory EVM. Four subscribers and four redeemers claim in reverse request order after both closes. Two SQLite queries book the **same [event archive](examples/raw/good.calls.json)**. The induced error is in the second query. No contract failure is alleged.

| Request block | Side | Actual epoch | Faulty booking | Paid | Hypothetical payment at booked price |
|---:|---|---:|---:|---:|---:|
| 37 | Subscribe | 3 | 5 | 29,394,582,979,795,788,125 | 28,928,989,397,413,020,942 |
| 38 | Subscribe | 3 | 5 | 39,257,881,798,519,831,448 | 38,636,059,136,980,611,236 |
| 39 | Redeem | 2 | 4 | 17,408,000 | 17,688,170 |
| 40 | Redeem | 2 | 4 | 8,192,000 | 8,323,845 |

Subscription payouts use 18-decimal share units. Redemption payouts use six-decimal asset units. The last column is a counterfactual calculation. Every real payment, beneficiary and balance is identical across the two journal exports.

## Replay offline

Use [Lean 4.35.0](lean-toolchain) and Python 3.10+ with the standard SQLite module. The archived traces require no Node packages, API keys, RPC endpoints or wallets.

```sh
lake build
python3 -S scripts/verify.py examples/good.json
python3 -S scripts/verify.py examples/bad.json   # expected exit 1
./scripts/check.sh
```

| Recording | Closes | Subscriptions / redemptions | Signed revaluation | Cash paid | Residual asset / share units | Exit |
|---|---:|---:|---:|---:|---:|---:|
| [Single close](examples/baseline.json) | 1 | 1 / 1 | +6,400,000 | 2,012,799 | 0 / 0 | 0 |
| [Join by side and request ID](examples/good.json) | 2 | 4 / 4 | +41,200,046 | 33,923,844 | 1 / 1 | 0 |
| [Loss then partial recovery](examples/alternate.json) | 2 | 4 / 4 | −2,880,048 | 22,886,665 | 1 / 1 | 0 |
| [Join by latest close before claim](examples/bad.json) | 2 | 4 / 4 | +41,200,046 | 33,923,844 | 1 / 1 | 1 |

In the last case, `balanced` and `verified` are true. The kernel established the rejection and the four `drifts`. Exit 0 means acceptance, 1 a proved rejection and 2 malformed input, certificate mismatch or tool failure.

```sh
out=$(mktemp -d)
python3 -S scripts/from_calls.py examples/raw/good.calls.json "$out/window.json"
python3 -S scripts/verify.py "$out/window.json" --write "$out/Checked.lean"
python3 -S scripts/verify.py "$out/window.json" --verify "$out/Checked.lean"
python3 -S scripts/from_calls.py examples/raw/good.calls.json "$out/latest.json" --latest
cmp "$out/latest.json" examples/bad.json
```

The issuer binds the exact normalized JSON bytes with SHA-256. It builds a typed Lean literal from validated fields. Verification compares the proposed certificate byte for byte with regenerated source and runs only regenerated source under `lean --trust=0`. The report values and decision are checked by `decide +kernel`.

## What follows for every accepted trace

[AsyncNAV.sound](AsyncNAV.lean) proves `check t = true → Valid t` for any Lean trace. `complete` proves the converse for the same profile. The executable checks local observations. The proofs derive whole-window identities by induction.

* [Order.entitled](AsyncNAV/Ledger.lean) binds the journal to the request epoch, controller, settlement block and price. The amount actually transferred is the unique integer floor of the frozen conversion. The pending, claimable and exhausted states are checked against that request.
* [Rate.dust](AsyncNAV/Rate.lean) proves that for any positive denominator and nonempty list, converting the sum and flooring once leaves at most one extra output unit per additional order. In a window with `k` closes, the final asset residual is at most the number of redeemers minus `k`. Shares have the corresponding subscriber bound.
* [Ledger.accrued](AsyncNAV/Ledger.lean) accounts for all intervening closes, including the deposits that change the price basis immediately before redemptions. Opening cash plus subscriptions equals closing cash plus payouts and unclaimed asset dust. Opening supply plus shares distributed and share dust equals closing supply plus shares burned.
* [Valid.valuationChange](AsyncNAV.lean) proves that closing net assets equal custodian cash plus the marked position, and that signed external revaluation equals the change in the position's redemption value. In the good trace the investment moves from 400,000,000 to 441,200,046 units.
* [priceInformationNecessary](scripts/pair.lean.in) uses both freshly replayed certificates to prove that no function of the trace with journal prices and epoch references erased can reproduce the checker on every input. It still sees the complete EVM observations, payees and paid quantities.

## Reproduce the contracts

Use Git, Bash, Node 24 and npm. The optional setup downloads pinned development dependencies. All contract execution stays local. The capture directory must be new.

```sh
npm ci --ignore-scripts --no-audit --no-fund
./scripts/fetch.sh
out=$(mktemp -d)
python3 -S scripts/capture.py "$out/run"
diff -ru examples "$out/run"
./scripts/check.sh --evm
```

[The compiler harness](scripts/evm.mjs) reads Lagoon Git objects at `c39fe2ba60e78790558c271f38e01ed300144abd`, including the [ERC-7540 implementation](https://github.com/hopperlabsxyz/lagoon-v0/blob/c39fe2ba60e78790558c271f38e01ed300144abd/src/v0.5.2/ERC7540.sol). The upstream source is fetched separately for this non-production experiment under [its BUSL-1.1 terms](https://github.com/hopperlabsxyz/lagoon-v0/blob/c39fe2ba60e78790558c271f38e01ed300144abd/LICENSE). The [npm lock](package-lock.json) pins OpenZeppelin Contracts and Contracts Upgradeable 5.0.0, solc 0.8.26, EthereumJS EVM 10.2.0 and ethers 6.18.0. The local [test token and investment wrapper](scripts/Local.sol) use synthetic balances. Gains are transfers into the investment vault and losses are test-token burns.

## Scope

The [ERC-7540](https://ercs.ethereum.org/ERCS/erc-7540) profile covers one vault, zero fee rates, fixed investment units and supply, one full self-directed order per controller per side, both sides settling at each close, and all claims after the final close. It assumes a closed and complete observation window. Partial claims, transfers to operators, cancellations, rolling unfilled orders, performance fees and changing investment allocations are outside this model.

The [capture](scripts/record.mjs) uses synthetic block numbers, a local custodian address and a simulated valuation manager. The kernel proves consistency of supplied typed observations. Authenticity and completeness of receipts, ABI extraction, valuation authority, economic accuracy of external NAV, chain finality and correspondence of the model with deployed bytecode remain assumptions. All amounts here are synthetic. This is a reconciliation experiment with no live funds, market data or financial advice.

Original project files are [Apache-2.0](LICENSE). External packages and fetched upstream sources retain their respective licenses.
