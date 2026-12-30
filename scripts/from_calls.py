"""Decode a Lagoon call archive and book claims against closed price snapshots.

One archive covers a single vault, with one full request per side per controller.
The SQLite key is side + requestId. --latest replaces it with a time-only join
to simulate an indexer defect. The EVM receipt stream stays identical.
"""
from __future__ import annotations

import argparse
import contextlib
import json
from pathlib import Path
import re
import sqlite3
from verify import MAX_INPUT, _invalid_number, _object, _read, array, fields, integer, require

# topic0, number of indexed words, number of data words
EVENTS = {
    "DepositRequest": ("bb58420bb8ce44e11b84e214cc0de10ce5e7c24d0355b2815c3d758b514cae72", 3, 2),
    "RedeemRequest": ("1fdc681a13d8c5da54e301c7ce6542dcde4581e4725043fdab2db12ddc574506", 3, 2),
    "Deposit": ("dcbc1c05240f31ff3ad067ef1ee35ce4997762752e3a095284754544f4c709d7", 2, 2),
    "Withdraw": ("fbde797d201c681b91056529119e0b02407c7bb96a4a2c75c01fc9667232c8db", 3, 2),
    "SettleDeposit": ("26be8b1af887e484fec2868840869fd162e136268c24803bede886ab91aa29bc", 2, 4),
    "SettleRedeem": ("a8fe241e26fead168e608ab85aa4e059a34552bad0fc6d98961122cb5a0abefd", 2, 4),
    "NewTotalAssetsUpdated": ("3809c8827d04fcf6537fe5af7a5e42a8ec939c3556096ca7107842a2d44efca5", 0, 1),
    "TotalAssetsUpdated": ("f306601d1bd9ff6895ca817f568f68463b269e4b0cf4710e5f1003592ad29f5c", 0, 1),
    "HighWaterMarkUpdated": ("03f8f938dbe4475565f0cf1c3dcf09728208c2c6065e1f717102058c51e94d06", 0, 2),
    "Transfer": ("ddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef", 2, 1),
}


def address(n):
    return f"0x{integer(n, high=2**160 - 1):040x}"


def logs(tx, target):
    fields(tx, "block", "caller", "to", "logs")
    require(tx["to"] == target, "wrong call target")
    for item in array(tx["logs"], 1, 32):
        fields(item, "emitter", "topics", "data")
        for topic in array(item["topics"], 1, 4):
            require(re.fullmatch("0x[0-9a-f]{64}", topic), "invalid topic")
        require(re.fullmatch("0x(?:[0-9a-f]{64}){0,8}", item["data"]), "invalid data")
    return tx["logs"]


def sequence(tx, target, expected):
    actual = logs(tx, target)
    require(len(actual) == len(expected), "unexpected receipt length")
    for item, (emitter, name) in zip(actual, expected):
        topic, indexed, data = EVENTS[name]
        require(item["emitter"] == emitter and item["topics"][0] == "0x" + topic and
                len(item["topics"]) == indexed + 1 and len(item["data"]) == 2 + data * 64,
                "unexpected receipt order or encoding at " + name)


def events(tx, target, emitter, name, count=1):
    sig, indexed, data = EVENTS[name]
    found = []
    for item in logs(tx, target):
        topics, body = item["topics"], item["data"][2:]
        if item["emitter"] != emitter or topics[0] != "0x" + sig:
            continue
        require(len(topics) == indexed + 1 and len(body) == data * 64, "invalid " + name)
        words = [int(topic, 16) for topic in topics[1:]]
        found.append(words + [int(body[i:i+64], 16) for i in range(0, len(body), 64)])
    require(len(found) == count, f"expected {count} {name} events")
    return found


def event(tx, vault, name):
    return events(tx, vault, vault, name)[0]


def transfers(tx, target, token, count=1):
    return [dict(token=token, source=address(src), destination=address(dst), amount=value)
            for src, dst, value in events(tx, target, token, "Transfer", count)]


def extract_order(row, venue):
    fields(row, "side", "request", "id", "locked", "ready", "quote", "claim", "done")
    side, req, claim = row["side"], row["request"], row["claim"]
    require(side in ("Deposit", "Redeem"), "unknown side")
    vault, asset = venue["vault"], venue["asset"]
    user, owner, epoch, sender, quantity = event(req, vault, side + "Request")
    require(req["caller"] == address(sender) and epoch == integer(row["id"]), "request metadata")
    if side == "Deposit":
        controller, receiver, spent, paid = event(claim, vault, "Deposit")
        caller = controller
        token_in, token_out = asset, vault
    else:
        caller, receiver, controller, paid, spent = event(claim, vault, "Withdraw")
        token_in, token_out = vault, asset
    sequence(req, vault, [(token_in, "Transfer"), (vault, side + "Request")])
    sequence(claim, vault, [(token_out, "Transfer"), (vault, "Deposit" if side == "Deposit" else "Withdraw")])
    require(claim["caller"] == address(caller), "claim caller")
    return dict(requestedAt=req["block"], owner=address(owner), controller=address(user),
                sender=address(sender), epoch=epoch, quantity=quantity,
                escrow=transfers(req, vault, token_in)[0], locked=row["locked"], ready=row["ready"],
                quote=row["quote"], claim=dict(atBlock=claim["block"], sender=address(caller),
                    controller=address(controller), receiver=address(receiver), spent=spent, paid=paid,
                    transfer=transfers(claim, vault, token_out)[0]), done=row["done"])


def extract_round(raw, venue):
    fields(raw, "orders", "change", "mark", "proposal", "settlement", "post")
    proposal, close = raw["proposal"], raw["settlement"]
    vault, asset = venue["vault"], venue["asset"]
    mark = fields(raw["mark"], "atBlock", "cash", "supply", "units", "issued", "backing", "preview")
    change = raw["change"]
    require(change["block"] == mark["atBlock"], "observation block")
    sequence(change, asset, [(asset, "Transfer")])
    sequence(proposal, vault, [(vault, "NewTotalAssetsUpdated")])
    updates = [(vault, "TotalAssetsUpdated")]
    if len(close["logs"]) == 8:
        updates.append((vault, "HighWaterMarkUpdated"))
    sequence(close, vault, updates + [(vault, "Transfer"), (asset, "Transfer"), (vault, "SettleDeposit"),
                                      (vault, "Transfer"), (asset, "Transfer"), (vault, "SettleRedeem")])
    change_flow = transfers(change, asset, asset)[0]
    require(venue["sleeve"] in (change_flow["source"], change_flow["destination"]), "sleeve mark")
    mark = dict(mark, proposedAt=proposal["block"], settledAt=close["block"],
                valuer=proposal["caller"], settler=close["caller"],
                proposed=event(proposal, vault, "NewTotalAssetsUpdated")[0],
                applied=event(close, vault, "TotalAssetsUpdated")[0], movement=change_flow)
    cash = transfers(close, vault, asset, 2)
    shares = transfers(close, vault, vault, 2)
    batches = {}
    for index, side in enumerate(("Deposit", "Redeem")):
        epoch, settlement, post_nav, supply, assets, units = event(close, vault, "Settle" + side)
        batches[side] = dict(epoch=epoch, settlement=settlement, navAfter=post_nav, supplyAfter=supply,
                             assets=assets, shares=units, cashFlow=cash[index], shareFlow=shares[index],
                             orders=[])
    for row in array(raw["orders"], 1, 32):
        order = extract_order(row, venue)
        batches[row["side"]]["orders"].append(order)
    return dict(mark=mark, subscriptions=batches["Deposit"], redemptions=batches["Redeem"], post=raw["post"])


def book(rounds, latest):
    # SQLite INTEGER cannot hold large share quantities, so price components
    # are kept as decimal TEXT. SQL compares only epoch and block integers.
    with contextlib.closing(sqlite3.connect(":memory:")) as db:
        db.execute("""CREATE TABLE strikes(
          side TEXT, epoch INTEGER, settled INTEGER, nav TEXT, supply TEXT,
          PRIMARY KEY(side, epoch), UNIQUE(side, settled))""")
        for r in rounds:
            m, d = r["mark"], r["subscriptions"]
            for key, nav, supply in (("subscriptions", m["applied"], m["supply"]),
                                     ("redemptions", d["navAfter"], d["supplyAfter"])):
                db.execute("INSERT INTO strikes VALUES(?,?,?,?,?)",
                           (key, r[key]["epoch"], m["settledAt"], str(nav), str(supply)))
        query = "SELECT epoch, settled, nav, supply FROM strikes WHERE side=? AND "
        query += "settled < ? ORDER BY settled DESC LIMIT 1" if latest else "epoch=?"
        for r in rounds:
            for key in ("subscriptions", "redemptions"):
                for order in r[key]["orders"]:
                    q = order["claim"]
                    join_key = q["atBlock"] if latest else order["epoch"]
                    row = db.execute(query, (key, join_key)).fetchone()
                    require(row is not None, "no matching strike")
                    epoch, settled, nav, supply = row
                    order["booking"] = dict(epoch=epoch, settledAt=settled, nav=int(nav), supply=int(supply),
                                            beneficiary=q["receiver"], paid=q["paid"])


def decode(raw, latest=False):
    fields(raw, "venue", "opening", "rounds", "cutoff", "closing")
    venue = raw["venue"]
    rounds = [extract_round(r, venue) for r in array(raw["rounds"], 1, 8)]
    book(rounds, latest)
    return dict(venue=venue, opening=raw["opening"], rounds=rounds,
                cutoff=raw["cutoff"], closing=raw["closing"])


def convert(src: Path, dst: Path, latest=False):
    from model import parse
    doc = json.loads(_read(src, MAX_INPUT).decode("utf-8"), object_pairs_hook=_object,
                     parse_float=_invalid_number, parse_constant=_invalid_number)
    trace = decode(doc, latest)
    parse(trace)
    with dst.open("x", encoding="ascii") as out:
        json.dump(trace, out, indent=2)
        out.write("\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("calls", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--latest", action="store_true")
    args = parser.parse_args()
    try:
        convert(args.calls, args.output, args.latest)
    except (ValueError, TypeError, KeyError, sqlite3.Error, OSError, OverflowError) as exc:
        parser.error(str(exc))
