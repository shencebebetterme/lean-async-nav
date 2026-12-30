"""A strict trace boundary and an independent diagnostic pass.

The diagnostics choose which theorem to attempt. Verification always replays
the Lean decision on the full typed sample, including every individual booking.
"""
from __future__ import annotations
import re

from verify import array, fields, integer, require

WORD = 2**256 - 1
BLOCK = 2**63 - 1
EPOCH = 2**40 - 1
ADDRESS = "address"
VENUE = dict.fromkeys("asset vault sleeve safe silo valuer".split(), ADDRESS)
BALANCES = dict.fromkeys("cash supply assets heldCash heldShares siloCash siloShares".split(), WORD)
POSITION = dict(units=WORD, issued=WORD, backing=WORD)
OPENING = dict(atBlock=BLOCK, balances=BALANCES, depositEpoch=EPOCH, redeemEpoch=EPOCH,
               position=POSITION)
FLOW = dict(token=ADDRESS, source=ADDRESS, destination=ADDRESS, amount=WORD)
MARK = dict(atBlock=BLOCK, cash=WORD, supply=WORD, units=WORD, issued=WORD, backing=WORD,
            preview=WORD, proposedAt=BLOCK, settledAt=BLOCK, valuer=ADDRESS, settler=ADDRESS,
            proposed=WORD, applied=WORD, movement=FLOW)
STATUS = dict(pending=WORD, claimable=WORD)
CLAIM = dict(atBlock=BLOCK, sender=ADDRESS, controller=ADDRESS, receiver=ADDRESS, spent=WORD,
             paid=WORD, transfer=FLOW)
BOOK = dict(epoch=EPOCH, settledAt=BLOCK, nav=WORD, supply=WORD, beneficiary=ADDRESS, paid=WORD)
ORDER = dict(requestedAt=BLOCK, owner=ADDRESS, controller=ADDRESS, sender=ADDRESS, epoch=EPOCH,
             quantity=WORD, escrow=FLOW, locked=STATUS, ready=STATUS, quote=WORD,
             claim=CLAIM, done=STATUS, booking=BOOK)
BATCH = dict(epoch=EPOCH, settlement=EPOCH, navAfter=WORD, supplyAfter=WORD, assets=WORD,
             shares=WORD, cashFlow=FLOW, shareFlow=FLOW, orders=[ORDER, 16])
ROUND = dict(mark=MARK, subscriptions=BATCH, redemptions=BATCH, post=BALANCES)
TRACE = dict(venue=VENUE, opening=OPENING, rounds=[ROUND, 8], cutoff=BLOCK, closing=BALANCES)


def typed(value, schema):
    if type(schema) is dict:
        fields(value, *schema)
        return {k: typed(value[k], v) for k, v in schema.items()}
    if type(schema) is list:
        return [typed(item, schema[0]) for item in array(value, 0, schema[1])]
    if schema == ADDRESS:
        require(type(value) is str and re.fullmatch("0x[0-9a-f]{40}", value),
                "expected lowercase EVM address")
        return int(value, 16)
    return integer(value, high=schema)


def parse(data):
    trace = typed(data, TRACE)
    require(sum(len(r[k]["orders"]) for r in trace["rounds"]
                for k in ("subscriptions", "redemptions")) <= 32, "at most 32 orders")
    return trace


def literal(value):
    if type(value) is dict:
        return "⟨" + ", ".join(literal(x) for x in value.values()) + "⟩"
    if type(value) is list:
        return "[" + ", ".join(map(literal, value)) + "]"
    return str(value)


def flow(token, src, dst, value):
    return dict(token=token, source=src, destination=dst, amount=value)


def quote(buy, amount, nav, supply):
    a, s = nav + 1, supply + 10**12
    return amount * s // a if buy else amount * a // s


def sleeve_value(position):
    return position["units"] * (position["backing"] + 1) // (position["issued"] + 1)


def audit(t):
    venue, opening, rounds = t["venue"], t["opening"], t["rounds"]
    close, cutoff = t["closing"], t["cutoff"]
    actors = set(venue.values())
    asset, vault, safe, silo = (venue[k] for k in ("asset", "vault", "safe", "silo"))
    prev, block = opening["balances"], opening["atBlock"]
    dep, red = opening["depositEpoch"], opening["redeemEpoch"]
    valid = (len(actors) == 6 and 0 not in actors and len(rounds) > 0 and
             dep % 2 == 1 and red > 0 and red % 2 == 0 and
             prev["heldCash"] == prev["heldShares"] == prev["siloCash"] == prev["siloShares"] == 0)
    position = opening["position"]
    first = sleeve_value(position)
    valid &= position["units"] <= position["issued"] and prev["assets"] == prev["cash"] + first
    seen = {True: set(), False: set()}
    requests, claims = set(), set()
    cash_in = shares_in = cash_paid = shares_paid = delta = 0
    counts, drift = {True: 0, False: 0}, {True: [], False: []}
    for r in rounds:
        m, d, w, post = (r[k] for k in ("mark", "subscriptions", "redemptions", "post"))
        cash_in += d["assets"]
        shares_in += w["shares"]
        delta += m["applied"] - prev["assets"]
        move = m["movement"]
        gain = (move["source"] > 0 and move["source"] not in actors
                and move["destination"] == venue["sleeve"]
                and m["backing"] == position["backing"] + move["amount"])
        loss = (move["source"] == venue["sleeve"] and move["destination"] == 0
                and m["backing"] + move["amount"] == position["backing"])
        valid &= (move["token"] == asset and (gain or loss) and m["units"] == position["units"]
                  and m["issued"] == position["issued"])
        position = m
        valid &= (block < m["atBlock"] < m["proposedAt"] < m["settledAt"] <= cutoff and
                  m["valuer"] == venue["valuer"] and m["settler"] == safe and
                  m["cash"] == prev["cash"] and m["supply"] == prev["supply"] and
                  m["units"] <= m["issued"] and
                  m["preview"] == sleeve_value(m) and
                  m["applied"] == m["proposed"] == m["cash"] + m["preview"])
        valid &= (d["epoch"] == dep and w["epoch"] == red and
                  d["navAfter"] == m["applied"] + d["assets"] and
                  d["supplyAfter"] == m["supply"] + d["shares"] and
                  w["navAfter"] + w["assets"] == d["navAfter"] and
                  w["supplyAfter"] + w["shares"] == d["supplyAfter"] and
                  d["cashFlow"] == flow(asset, silo, safe, d["assets"]) and
                  d["shareFlow"] == flow(vault, 0, vault, d["shares"]) and
                  w["cashFlow"] == flow(asset, safe, vault, w["assets"]) and
                  w["shareFlow"] == flow(vault, silo, 0, w["shares"]))
        valid &= (post["cash"] + w["assets"] == prev["cash"] + d["assets"] and
                  post["assets"] == w["navAfter"] and post["supply"] == w["supplyAfter"] and
                  post["heldCash"] == prev["heldCash"] + w["assets"] and
                  post["heldShares"] == prev["heldShares"] + d["shares"] and
                  post["siloCash"] == post["siloShares"] == 0)
        for buy, batch, nav, supply, tin, tout, locked, reserved in (
                (True, d, m["applied"], m["supply"], asset, vault, d["assets"], d["shares"]),
                (False, w, d["navAfter"], d["supplyAfter"], vault, asset, w["shares"], w["assets"])):
            epoch = batch["epoch"]
            orders = batch["orders"]
            counts[buy] += len(orders)
            valid &= (len(orders) > 0 and epoch == batch["settlement"] and
                      sum(o["quantity"] for o in orders) == locked and
                      quote(buy, locked, nav, supply) == reserved)
            for o in orders:
                investor, q, claim, book = (o[k] for k in ("controller", "quantity", "claim", "booking"))
                paid = claim["paid"]
                if buy:
                    shares_paid += paid
                else:
                    cash_paid += paid
                valid &= (investor not in seen[buy] and o["requestedAt"] not in requests and
                          claim["atBlock"] not in claims)
                seen[buy].add(investor)
                requests.add(o["requestedAt"])
                claims.add(claim["atBlock"])
                valid &= (block < o["requestedAt"] < m["atBlock"] and 0 < investor and
                          investor not in actors and o["owner"] == o["sender"] == investor and
                          o["epoch"] == epoch and q > 0 and o["escrow"] == flow(tin, investor, silo, q)
                          and o["locked"] == dict(pending=q, claimable=0)
                          and o["ready"] == dict(pending=0, claimable=q)
                          and o["done"] == dict(pending=0, claimable=0))
                valid &= (claim["atBlock"] > cutoff and
                          claim["sender"] == claim["controller"] == claim["receiver"] == investor and
                          claim["spent"] == q and paid > 0 and
                          claim["transfer"] == flow(tout, vault, investor, paid) and
                          paid == o["quote"] == quote(buy, q, nav, supply) and
                          book == dict(epoch=epoch, settledAt=m["settledAt"], nav=nav, supply=supply,
                                       beneficiary=investor, paid=paid))
                if book["epoch"] != o["epoch"]:
                    repro = quote(buy, q, book["nav"], book["supply"])
                    drift[buy].append(dict(request=o["requestedAt"], epoch=o["epoch"],
                                           booked=book["epoch"], paid=paid, repriced=repro))
        block, prev = m["settledAt"], post
        dep, red = d["epoch"] + 2, w["epoch"] + 2
    valid &= (block == cutoff and prev == dict(close, heldCash=close["heldCash"] + cash_paid,
                                              heldShares=close["heldShares"] + shares_paid))
    start = opening["balances"]
    balanced = (start["cash"] + cash_in == close["cash"] + cash_paid + close["heldCash"] and
                start["supply"] + shares_paid + close["heldShares"] == close["supply"] + shares_in and
                start["assets"] + delta + cash_in == close["assets"] + cash_paid + close["heldCash"])
    return dict(accepted=valid, balanced=balanced, rounds=len(rounds), subscriptions=counts[True],
                redemptions=counts[False], cashIn=cash_in, sharesIn=shares_in,
                cashPaid=cash_paid, sharesPaid=shares_paid, heldCash=close["heldCash"],
                heldShares=close["heldShares"], openingValue=first, closingValue=sleeve_value(position),
                revaluation=delta, drifts=drift[True] + drift[False])


POSITIVE = """theorem checked : AsyncNAV.check sample = true := by decide +kernel

theorem result : AsyncNAV.Valid sample := AsyncNAV.sound checked
"""

NEGATIVE = """theorem rejected : AsyncNAV.check sample = false := by decide +kernel

theorem refuted : ¬ AsyncNAV.Valid sample := by
  intro h
  exact Bool.false_ne_true (rejected.symm.trans (AsyncNAV.complete h))
"""


def issue(data):
    sample = parse(data)
    report = audit(sample)
    source = f"""import AsyncNAV
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
namespace Replay

def sample : AsyncNAV.Trace := {literal(sample)}

theorem diagnostics :
    sample.balanced = {str(report["balanced"]).lower()} ∧
    sample.rounds.length = {report["rounds"]} ∧
    AsyncNAV.total AsyncNAV.subscribers sample.rounds = {report["subscriptions"]} ∧
    AsyncNAV.total AsyncNAV.redeemers sample.rounds = {report["redemptions"]} ∧
    AsyncNAV.total AsyncNAV.cashIn sample.rounds = {report["cashIn"]} ∧
    AsyncNAV.total AsyncNAV.sharesIn sample.rounds = {report["sharesIn"]} ∧
    AsyncNAV.total AsyncNAV.cashPaid sample.rounds = {report["cashPaid"]} ∧
    AsyncNAV.total AsyncNAV.sharesPaid sample.rounds = {report["sharesPaid"]} ∧
    sample.closing.heldCash = {report["heldCash"]} ∧
    sample.closing.heldShares = {report["heldShares"]} ∧
    sample.opening.position.value = {report["openingValue"]} ∧
    sample.endValue = {report["closingValue"]} ∧
    AsyncNAV.revaluation sample.opening.balances.assets sample.rounds = {report["revaluation"]} ∧
    sample.drifts = {literal(report["drifts"])} := by decide +kernel

"""
    source += POSITIVE if report["accepted"] else NEGATIVE
    return report, source + "\nend Replay\n"
