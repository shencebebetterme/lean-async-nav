"""Run pinned contracts in an isolated EVM. Write three runs and a re-booking."""
import argparse
from pathlib import Path
import subprocess

from from_calls import convert

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("destination", type=Path)
args = parser.parse_args()
dest = args.destination.resolve()
dest.mkdir()
raw = dest / "raw"
raw.mkdir()
subprocess.run(["node", "scripts/record.mjs", str(raw)],
               cwd=Path(__file__).resolve().parent.parent, check=True)
for name in ("baseline", "good", "alternate", "bad"):
    calls = "good" if name == "bad" else name
    convert(raw / (calls + ".calls.json"), dest / (name + ".json"), name == "bad")
