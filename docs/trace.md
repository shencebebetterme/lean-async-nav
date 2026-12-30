# Importing an asynchronous settlement window

[One close](../examples/baseline.json) is the smallest complete archive. The checker accepts new windows conforming to the same fields. [The parser](../scripts/model.py) defines the wire types. [The model](../AsyncNAV/Model.lean) defines the accounting checks.

## Data sources

1. Capture opening balances after any bootstrap transactions. Supply the next deposit and redeem epoch counters. The local harness starts after an asynchronous seed subscription in epoch 1. Its next epochs are 3 and 2.
2. Collect request receipts and immediate pending and claimable readings, preserving the controller and returned request ID. Capture the strategy position and the transfer that changes its backing. Observe NAV proposal and settlement separately.
3. After each close, read both request states and the custodian, silo and vault balances. Before each delayed claim, read the request-specific conversion. Capture its receipt and post-claim request state. Read the final balances after the last claim.
4. Import the fund accountant's original journal fields for each receipt. When auditing an existing indexer, **keep its booked epoch, block, NAV, supply, beneficiary and amount**. Replacing that row with a recomputed correct answer would hide precisely the fault under test.

An order key in this profile is the vault, side, controller and request ID. A request ID identifies an epoch containing several controllers. The vault address is constant throughout a trace. Block numbers supply a strict event order in this single-call-per-block profile. Assigning transactions to real chain history, verifying canonical blocks and proving completeness are external obligations.

The [calls importer](../scripts/from_calls.py) is an offline fixture adapter. It consumes the structure in [raw](../examples/raw/), validates the exact expected event sequence for the pinned contracts and generates a **simulated** journal in SQLite. Its default query joins on side and request ID. The `--latest` switch joins on side and the last settlement before claim. The receipt archive contains block, caller, destination, ordered raw event topics and ABI data, plus separate readbacks. Deployment and bootstrap precede this archive. The importer does not authenticate receipts. To evaluate a different ledger, put the actual journal in the normalized JSON before running `verify.py`.

## Normalized JSON

Use UTF-8 JSON with unique member names, exact key sets and no floats or booleans. Addresses are lowercase `0x` followed by forty hexadecimal digits. Each integer is unquoted and nonnegative. Preserve full precision when serializing quantities above 2⁵³. Blocks fit 63 bits, epochs and settlement IDs 40 bits, other quantities 256 bits. The CLI accepts at most 4 MiB, eight rounds, sixteen orders per side per round and thirty-two orders in total. These are parser limits. The theorems are parametric over natural numbers and lists.

| Object | Meaning |
|---|---|
| `venue` | Distinct nonzero addresses for the six-decimal `asset`, 18-decimal `vault`, investment `sleeve`, custodian `safe`, pending `silo` and `valuer`. |
| `opening` | `atBlock`, `balances`, odd `depositEpoch`, positive even `redeemEpoch` and investment `position`. |
| `position` | Custodian `units`, all `issued` investment shares and the sleeve's total asset `backing`. |
| `balances`, `post`, `closing` | Custodian `cash`, issued `supply`, vault-reported net `assets`, vault balances `heldCash` and `heldShares`, pending `siloCash` and `siloShares`. |
| `rounds[]` | A `mark`, two batches named `subscriptions` and `redemptions`, and a `post` settlement balance snapshot. |
| `mark` | Observation `atBlock`, `cash`, `supply`, `units`, `issued`, `backing`, `preview`, `proposedAt`, `settledAt`, `valuer`, `settler`, `proposed` NAV, `applied` NAV and the asset `movement` changing sleeve backing. |
| Batch | `epoch` and `settlement` from the settlement event, `navAfter`, `supplyAfter`, aggregate `assets` and `shares`, two ERC-20 transfers `cashFlow` and `shareFlow`, and `orders`. The selected path has one epoch per settlement. |
| `orders[]` | `requestedAt`, `owner`, `controller`, `sender`, `epoch`, `quantity`, `escrow` transfer, `locked` and `ready` states, request-specific `quote`, `claim`, `done` state and `booking`. Quantity is the input amount. |
| Request state | `pending` and `claimable` amounts measured in input units. Expected states are `(q,0)`, `(0,q)`, `(0,0)`. |
| `claim` | `atBlock`, `sender`, `controller`, `receiver`, `spent` input, `paid` output and the actual `transfer`. |
| `booking` | `epoch`, `settledAt`, pre-batch `nav` and `supply`, `beneficiary` and `paid` output. |
| Transfer | `token`, `source`, `destination`, `amount`. The zero address marks issuance or destruction. |
| `cutoff` | Final settlement block. All claims must follow it. |

## Exact accounting

Let `A` be NAV, `S` share supply, `D` aggregate assets subscribed and `R` aggregate shares tendered for redemption. The OpenZeppelin investment vault uses an offset of zero. Lagoon's six-to-eighteen decimal conversion has 10¹² virtual shares.

```text
positionValue = floor(units × (backing + 1) / (issued + 1))
A             = cash + positionValue
minted        = floor(D × (S + 10¹²) / (A + 1))
A₁            = A + D
S₁            = S + minted
reserved      = floor(R × (A₁ + 1) / (S₁ + 10¹²))
A₂            = A₁ − reserved
S₂            = S₁ − R
```

Apply the first rate to each individual subscription and the second to each redemption. Keep the same pre-batch totals for every controller in that batch. Collected cash and unclaimed payment reserves are held at different addresses. Pending balances and unclaimed reserves are excluded from the external position mark.

In the first good round the custodian holds 600,000,000 asset units and 400,000,000 of 500,000,019 strategy units. Backing grows to 530,000,022. The redeemable position is 424,000,001, so the manager proposes 1,024,000,001. The subscription moves 70,300,124 to custody. The redemption sees 1,094,300,125 in assets and 1,068,652,464,778,315,619,573 shares. Using these figures for the 17,000,000,000,000,000,011-share request gives 17,408,000 asset units, even after the second close changes the spot price.

## Reading the result

`balanced` reports only aggregate cash, supply and NAV equalities. `drifts` lists orders whose booked epoch differs from the request epoch, with the payout at the recorded booked price. Other errors such as a receiver mismatch or an extra unit paid to one investor can have an empty drift list. Use `accepted` and the exit code for the full decision. If `verified` is true, the Lean kernel checked the decision and every numeric diagnostic against the normalized trace.

The local EVM uses generated call contexts, a direct deployment with initializers enabled and a test custodian address. It does not exercise proxy upgrades, multisignature execution, external oracle signing, live authentication, chain finality or deployed-contract equivalence. Arithmetic in Lean uses mathematical integers. A passing record alone is insufficient to claim that an arbitrary sequence of EVM transactions can execute.
