"""Quick audit for Erdős #1020, (r,k) = (5,5), (5,6) and (5,7).

Run from a fresh checkout. Requires Python 3.11+, an internet connection
for the upstream comparison, and a C++17 compiler. The local evidence
is inspected here. Rebuilding the proof itself is a separate step.
"""
from pathlib import Path
import hashlib
import json
from math import comb
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PROOF = ROOT / "formal"
EVIDENCE = ROOT / "evidence"
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def require(condition, why):
    if not condition:
        raise ValueError(why)


def verify_files():
    inventory = {}
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        require(name not in inventory, "Duplicate entry " + name)
        file = (ROOT / name).resolve()
        require(file.is_relative_to(ROOT) and file.is_file(), "Missing file " + name)
        with file.open("rb") as source:
            require(hashlib.file_digest(source, "sha256").hexdigest() == digest, "Changed " + name)
        inventory[name] = digest
    require({"paper.pdf", "paper.tex", "review/Check1020.lean", "verification.json",
             "formal/Axiomas.txt", ".github/workflows/lean.yml"} <= inventory.keys(),
            "Incomplete checksums")
    print("Release files checked", len(inventory), flush=True)


def boundaries():
    for k, last, expected, other, next_value in [(5, 26, 42504, 39446, 47081),
                                                  (6, 31, 118755, 104131, 120646),
                                                  (7, 37, 278256, 265986, 300566)]:
        def star(n):
            return comb(n, 5) - comb(n-k+1, 5)
        clique = comb(5*k-1, 5)
        require((clique, star(last), star(last+1)) == (expected, other, next_value),
                "Incorrect endpoints")
        require(star(last) < clique < star(last+1), "Incorrect transition")
        print(f"k={k}   n={last}  {clique:,} > {star(last):,}   "
              f"n={last+1}  {star(last+1):,} > {clique:,}", flush=True)


def local_reports():
    proof = json.loads((ROOT / "verification.json").read_text())
    require(proof["cases"] == [5, 6, 7] and proof["status"] == "local compilation", "Wrong cases")
    records = proof["evidence"]
    again = json.loads((EVIDENCE / "rebuild" / "build.json").read_text())
    require(len(records) == 1445 and records.keys() == again.keys(), "Module inventory")
    for name in sorted(records):
        for key in ["source", "axioms"]:
            require(records[name][key] == again[name][key], f"Build mismatch {name} {key}")
    focus = (EVIDENCE / "rebuild" / "five-sets.txt").read_text().splitlines()
    for k, prefix in [(5, "Five"), (6, "FiveSix"), (7, "FiveSeven")]:
        for suffix in ["counted", f"local5{k}", f"erdos_1020_5_{k}", f"value5{k}",
                       f"extremizers5{k}", f"before5{k}", f"after5{k}"]:
            line = f"'{prefix}.{suffix}' depends on axioms: " + AXIOMS
            require(focus.count(line) == 1, "Missing final declaration " + line)
    bridge = (EVIDENCE / "rebuild" / "Check1020.txt").read_text().splitlines()
    require("'Erdos1020.check_1020' depends on axioms: " + AXIOMS in bridge, "Bridge report")
    print("Two local build records agree on all source hashes and axiom lists.", flush=True)


def main():
    verify_files()
    boundaries()
    local_reports()
    for script in ["formal/cotejar.py", "check.py"]:
        subprocess.run([sys.executable, "-B", str(ROOT / script)], cwd=ROOT, check=True)
    print("Quick audit passed. Use the Lean workflow for a fresh proof build.", flush=True)


if __name__ == "__main__":
    main()
