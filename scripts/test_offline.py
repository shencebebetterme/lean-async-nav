"""Check the archived calls, individual certificates and joint counterexample."""
from __future__ import annotations

from copy import deepcopy
from hashlib import sha256
import itertools
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from from_calls import convert, decode
from model import issue
from verify import ROOT, replay


EXAMPLES = ROOT / "examples"
RAW = EXAMPLES / "raw"
CASES = ("good", "bad", "alternate", "baseline")


def fixture(name="good"):
    return json.loads((EXAMPLES / f"{name}.json").read_bytes())


def cli(tmp, *args):
    return subprocess.run([sys.executable, "-S", ROOT / "scripts/verify.py", *args],
                          cwd=tmp, capture_output=True, timeout=180)


def par_window(n, width):
    """Synthetic stress trace at the exact 10^12 conversion, no position exposure."""
    t = fixture("baseline")
    v = t["venue"]
    vault, asset, safe, silo = (v[k] for k in ("vault", "asset", "safe", "silo"))
    scale = 10**12
    cash = 1_000_000_000
    unit = 1_000_000
    held_cash = held_shares = 0
    cutoff = (width * 2 + 3) * n
    position = dict(units=0, issued=1, backing=1)
    initial = dict(cash=cash, supply=cash * scale, assets=cash, heldCash=0, heldShares=0,
                   siloCash=0, siloShares=0)
    t["opening"] = dict(atBlock=0, balances=initial, depositEpoch=1, redeemEpoch=2, position=position)
    t["rounds"] = []
    t["cutoff"] = cutoff
    t["closing"] = initial

    def move(token, src, dst, q):
        zero = "0x" + "00" * 20
        return dict(token=token, source=src or zero, destination=dst or zero, amount=q)

    for i in range(n):
        block = (width * 2 + 3) * i
        strike = block + 2 * width + 3
        mark = dict(position, atBlock=strike - 2, cash=cash, supply=cash * scale, preview=0,
                    proposedAt=strike - 1, settledAt=strike, valuer=v["valuer"], settler=safe,
                    proposed=cash, applied=cash,
                    movement=move(asset, "0x" + "12" * 20, v["sleeve"], 0))
        amount = unit * width
        d = dict(epoch=2*i+1, settlement=2*i+1, navAfter=cash+amount, supplyAfter=(cash+amount)*scale,
                 assets=amount, shares=amount*scale, cashFlow=move(asset, silo, safe, amount),
                 shareFlow=move(vault, None, vault, amount*scale), orders=[])
        w = dict(epoch=2*i+2, settlement=2*i+2, navAfter=cash, supplyAfter=cash*scale,
                 assets=amount, shares=amount*scale, cashFlow=move(asset, safe, vault, amount),
                 shareFlow=move(vault, silo, None, amount*scale), orders=[])
        for b, tin, tout, nav, q, pay in ((d, asset, vault, cash, unit, unit*scale),
                                        (w, vault, asset, cash+amount, unit*scale, unit)):
            for _ in range(width):
                block += 1
                user = f"0x{block+1000:040x}"
                claim = dict(atBlock=cutoff+block, sender=user, controller=user, receiver=user, spent=q,
                             paid=pay, transfer=move(tout, vault, user, pay))
                booked = dict(epoch=b["epoch"], settledAt=strike, nav=nav, supply=nav*scale,
                              beneficiary=user, paid=pay)
                b["orders"].append(dict(requestedAt=block, owner=user, controller=user, sender=user,
                                        epoch=b["epoch"], quantity=q, escrow=move(tin, user, silo, q),
                                        locked=dict(pending=q, claimable=0), ready=dict(pending=0, claimable=q),
                                        quote=pay, claim=claim, done=dict(pending=0, claimable=0), booking=booked))
        held_cash += amount
        held_shares += amount * scale
        post = dict(initial, heldCash=held_cash, heldShares=held_shares)
        t["rounds"].append(dict(mark=mark, subscriptions=d, redemptions=w, post=post))
    return t


class Replay(unittest.TestCase):
    def test_digest_and_certificate(self):
        with TemporaryDirectory() as tmp:
            proofs, copies = {}, {}
            for name in CASES:
                p = proofs[name] = Path(tmp, name + ".lean")
                src = EXAMPLES / (name + ".json")
                c = copies[name] = Path(tmp, name + ".json")
                c.write_bytes(src.read_bytes())
                issued = cli(tmp, src, "--write", p)
                expected = int(name == "bad")
                self.assertEqual(issued.returncode, expected, issued.stderr)
                checked = cli(tmp, c, "--verify", p)
                self.assertEqual(checked.returncode, expected, checked.stderr)
                self.assertEqual(checked.stdout, issued.stdout)
                report = json.loads(checked.stdout)
                self.assertTrue(report["verified"] and report["balanced"])
                self.assertEqual(report["accepted"], not expected)
                self.assertIn(sha256(c.read_bytes()).hexdigest(), p.read_text().splitlines()[0])
                self.assertEqual(report["closingValue"] - report["openingValue"], report["revaluation"])
                self.assertEqual(len(report["drifts"]), 4 if expected else 0)
                if expected:
                    self.assertIn("theorem refuted", p.read_text())
                    self.assertEqual(report["drifts"][2],
                                     dict(request=39, epoch=2, booked=4, paid=17408000, repriced=17688170))
            for x, y in itertools.permutations(CASES, 2):
                wrong = cli(tmp, copies[x], "--verify", proofs[y])
                self.assertEqual(wrong.returncode, 2)
                self.assertIn(b"certificate mismatch", wrong.stderr)
            existing = proofs["good"].read_bytes()
            self.assertEqual(cli(tmp, copies["good"], "--write", proofs["good"]).returncode, 2)
            self.assertEqual(existing, proofs["good"].read_bytes())
            marker = Path(tmp, "executed")
            addition = f'\n#eval IO.FS.writeFile "{marker}" "bad"\n'.encode()
            for proof in (existing + addition, existing[:-1]):
                with self.assertRaisesRegex(ValueError, "certificate mismatch"):
                    replay(copies["good"].read_bytes(), proof)
            self.assertFalse(marker.exists())
            equivalent = json.dumps(fixture(), sort_keys=True, separators=(",", ":")).encode()
            with self.assertRaisesRegex(ValueError, "certificate mismatch"):
                replay(equivalent, existing)
            _, fresh = replay(equivalent)
            self.assertEqual(existing.split(b"\n", 1)[1], fresh.split(b"\n", 1)[1])

    def test_malformed(self):
        base = (EXAMPLES / "good.json").read_bytes()
        duplicate = base.replace(b'"cutoff":', b'"cu\\u0074off": 0, "cutoff":')
        exponent = base.replace(b'"cutoff": 50', b'"cutoff": 5e1')
        self.assertNotEqual(duplicate, base)
        self.assertNotEqual(exponent, base)
        for raw in (b"[]", b"null", b"{", b"\xff", base + b"{}", duplicate, b"NaN", exponent):
            with self.assertRaises(ValueError):
                replay(raw)
        for action in [
            lambda t: t.update(tags=[]),
            lambda t: t.update(cutoff=True),
            lambda t: t["opening"].update(depositEpoch=1 << 40),
            lambda t: t["venue"].update(asset="0x00"),
            lambda t: t["venue"].update(vault="0x" + "01"*20 + "\n#eval 1"),
            lambda t: t["closing"].pop("assets"),
            lambda t: t["opening"]["position"].update(issued=False),
            lambda t: t["rounds"][0]["mark"].update(settledAt=-1),
            lambda t: t["rounds"][0]["mark"]["movement"].update(token="0x" + "ZZ"*20),
            lambda t: t["rounds"][0]["subscriptions"]["orders"][0]["ready"].update(claimable=1 << 256),
            lambda t: t["rounds"][0]["redemptions"]["orders"][0]["claim"].update(spent="11"),
            lambda t: t["rounds"][1]["redemptions"]["orders"][0]["booking"].update(typo=0),
            lambda t: t.update(rounds={}),
            lambda t: t["rounds"].extend(t["rounds"]*4),
            lambda t: t["rounds"][0]["subscriptions"].update(orders=[{}] * 17),
        ]:
            t = fixture()
            action(t)
            with self.assertRaises(ValueError):
                issue(t)
        with self.assertRaisesRegex(ValueError, "at most 32"):
            issue(par_window(6, 3))
        with TemporaryDirectory() as tmp:
            path = Path(tmp, "corrupt.json")
            path.write_bytes(duplicate)
            self.assertEqual(cli(tmp, path).returncode, 2)
            path.write_bytes(b" " * (4 * 1024 * 1024 + 1))
            self.assertIn(b"file too large", cli(tmp, path).stderr)

    def test_raw_logs_and_sql(self):
        with TemporaryDirectory() as tmp:
            for name in CASES:
                calls = RAW / (("good" if name == "bad" else name) + ".calls.json")
                output = Path(tmp, name + ".json")
                convert(calls, output, name == "bad")
                self.assertEqual(output.read_bytes(), (EXAMPLES / output.name).read_bytes())
                with self.assertRaises(FileExistsError):
                    convert(calls, output, name == "bad")
        for mutate in [
            lambda r: r["change"].update(block=3),
            lambda r: r["proposal"]["logs"][0].update(emitter=r["proposal"]["caller"]),
            lambda r: r["settlement"]["logs"].reverse(),
            lambda r: r["settlement"]["logs"].pop(),
            lambda r: r["settlement"]["logs"][2].update(topics=["0x99"]),
            lambda r: r["orders"][0].update(side="unknown"),
            lambda r: r["orders"][0].update(id=4),
            lambda r: r["orders"][0]["request"]["logs"][1].update(data="0x"),
            lambda r: r["orders"][0]["claim"]["logs"].append(r["change"]["logs"][0]),
            lambda r: r["orders"][0]["claim"].update(caller=r["proposal"]["caller"]),
        ]:
            raw = json.loads((RAW / "good.calls.json").read_bytes())
            mutate(raw["rounds"][0])
            with self.assertRaises(ValueError):
                decode(raw)

    def test_joint_certificates(self):
        cases = [(fixture(), True), (fixture("bad"), False)]
        for change, valid in (
            (lambda t, r, o: r["subscriptions"]["orders"].reverse(), True),
            (lambda t, r, o: t.update(cutoff=0), False),
            (lambda t, r, o: t.update(rounds=[]), False),
            (lambda t, r, o: t["rounds"].reverse(), False),
            (lambda t, r, o: t["opening"]["position"].update(units=12345), False),
            (lambda t, r, o: t["opening"].update(depositEpoch=5), False),
            (lambda t, r, o: t["closing"].update(heldCash=0), False),
            (lambda t, r, o: t["closing"].update(heldShares=2), False),
            (lambda t, r, o: t["venue"].update(sleeve="0x" + "10"*20), False),
            (lambda t, r, o: r["mark"].update(proposedAt=r["mark"]["atBlock"]), False),
            (lambda t, r, o: r["mark"].update(applied=r["mark"]["proposed"]-1), False),
            (lambda t, r, o: r["mark"]["movement"].update(amount=30_000_004), False),
            (lambda t, r, o: r["subscriptions"].update(settlement=7), False),
            (lambda t, r, o: r["redemptions"].update(orders=[]), False),
            (lambda t, r, o: r["subscriptions"]["orders"].append(deepcopy(o)), False),
            (lambda t, r, o: r["redemptions"]["cashFlow"].update(destination=t["venue"]["silo"]), False),
            (lambda t, r, o: r["post"].update(siloCash=1), False),
            (lambda t, r, o: o.update(requestedAt=r["mark"]["atBlock"]), False),
            (lambda t, r, o: o["locked"].update(claimable=1), False),
            (lambda t, r, o: o["ready"].update(pending=1), False),
            (lambda t, r, o: o["done"].update(claimable=1), False),
            (lambda t, r, o: o["escrow"].update(amount=o["quantity"]-1), False),
            (lambda t, r, o: o["claim"].update(atBlock=t["cutoff"]), False),
            (lambda t, r, o: o["claim"]["transfer"].update(destination=t["venue"]["safe"]), False),
            (lambda t, r, o: o["booking"].update(beneficiary=r["redemptions"]["orders"][0]["owner"]), False),
            (lambda t, r, o: o["booking"].update(supply=o["booking"]["supply"]+1), False),
            (lambda t, r, o: o["booking"].update(nav=o["booking"]["nav"]-1), False),
        ):
            t = fixture()
            r = t["rounds"][0]
            change(t, r, r["subscriptions"]["orders"][0])
            cases.append((t, valid))
        # Keep every total, balance, reported quote and matching receipt aligned.
        # Only the per-client floor rule catches this one-unit redistribution.
        t = fixture("alternate")
        for o, delta in zip(t["rounds"][1]["redemptions"]["orders"], (1, -1, 0)):
            o["quote"] += delta
            o["claim"]["paid"] += delta
            o["claim"]["transfer"]["amount"] += delta
            o["booking"]["paid"] += delta
        self.assertTrue(issue(t)[0]["balanced"])
        cases.append((t, False))
        # Both rounds pay the same controller. Keep transfer, request, claim and
        # posting locally consistent so only global controller uniqueness fails.
        t = fixture()
        o = t["rounds"][1]["subscriptions"]["orders"][0]
        client = t["rounds"][0]["subscriptions"]["orders"][0]["controller"]
        o.update(owner=client, sender=client, controller=client)
        o["escrow"].update(source=client)
        o["claim"].update(sender=client, controller=client, receiver=client)
        o["claim"]["transfer"].update(destination=client)
        o["booking"].update(beneficiary=client)
        self.assertTrue(issue(t)[0]["balanced"])
        cases.append((t, False))
        # Saturate each dimension of the accepted input profile independently.
        cases += [(par_window(8, 2), True), (par_window(1, 16), True)]
        sources = ["import AsyncNAV"]
        for i, (trace, expected) in enumerate(cases):
            report, source = issue(trace)
            self.assertEqual(report["accepted"], expected, i)
            sources.append(source.removeprefix("import AsyncNAV").replace("Replay", f"Case{i}"))
        sources.append((ROOT / "scripts/pair.lean.in").read_text())
        result = subprocess.run(["lake", "env", "lean", "--trust=0", "-s64000",
                                 "-DwarningAsError=true", "--stdin"], cwd=ROOT, capture_output=True,
                                timeout=180, input="\n".join(sources).encode())
        self.assertEqual(result.returncode, 0, (result.stdout + result.stderr)[-2000:])


if __name__ == "__main__":
    unittest.main(verbosity=2)
