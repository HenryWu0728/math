"""Compare an imported Lake build with the independent Windows audit."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
row = re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", re.M)


def axiom_sets(text):
    # --single changes the module component of private names.
    out = {}
    for name, deps in row.findall(text.replace("_private.ExponentProofs.", "_private.TraceIndex.")):
        if name in out:
            sys.exit("Duplicate theorem " + name)
        used = {s.strip() for s in deps.split(",") if s.strip()}
        if used - {"propext", "Classical.choice", "Quot.sound"}:
            sys.exit("Unexpected axiom dependency for " + name)
        out[name] = used
    if len(out) != 659:
        sys.exit(f"Expected 659 theorems, found {len(out)}")
    return out


expected = axiom_sets((root / "audit-4.13.0-rc3.txt").read_text(encoding="utf8"))
proc = subprocess.run(["lake", "env", "lean", "checks/NativeAudit.lean"], cwd=root,
                      stdout=subprocess.PIPE, encoding="utf8")
if proc.returncode:
    sys.exit(proc.stdout)
actual = axiom_sets(proc.stdout)
if actual != expected:
    for key in sorted(set(expected) | set(actual)):
        if expected.get(key) != actual.get(key):
            print(key, "expected", expected.get(key), "got", actual.get(key))
    sys.exit("Native axiom comparison failed")
print("PASS: 659 imported theorems match the independent audit.")
