"""Exact finite arithmetic for the draft on quadratic completions over two."""
from argparse import ArgumentParser
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
TESTS = ["four_trace", "ramified_trace", "quadratic_concentration", "split_sqrt2",
         "split_sqrt3", "quadratic_density", "quadratic_pair"]


def comparisons():
    """Check the exact minima in the support table, including separate branches."""
    sys.path.insert(0, str(ROOT/"computations"))
    from fractions import Fraction as Q
    from itertools import product
    from split_sqrt2 import energy, support, B, squares, cost
    from split_sqrt3 import U
    ds = [(x,y) for x,y in product(range(16),range(0,16,2)) if (x%4,y%4)!=(0,0)]
    for unary in (lambda h,x,y: support(h,(x,y),True), U):
        left = {unary(0,*d) for d in ds}
        right = {unary(1,*d) for d in ds}
        assert min(map(energy,left)) == Q(60,31)
        assert min(energy(t&v) for t,v in product(left,right)) == Q(11,4)
    assert cost(Q(11,4)) > 11
    assert Q(2,3)*Q(11)**2 > Q(17,2)**2
    assert min(energy(support(0,d,True) & B(1,1,(0,0))) for d in ds) == Q(44,19)
    left = {B(0,1,b) for b in squares}
    right = {B(1,1,b) for b in squares}
    assert min(map(energy,left)) == Q(326,267)
    assert min(energy(t&v) for t,v in product(left,right)) == Q(222,163)
    print("Separate support minima verified.",flush=True)


def main():
    if sys.version_info < (3,9) or not __debug__:
        sys.exit("Use Python 3.9 or newer, with assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--suite",choices=["primary","independent","both"],default="primary")
    suite = parser.parse_args().suite
    if suite in ("primary","both"):
        comparisons()
    files = []
    if suite in ("primary","both"):
        files.extend("computations/"+k+".py" for k in TESTS)
    if suite in ("independent","both"):
        files.extend("verification/"+k+"_crosscheck.py" for k in TESTS)
    for filename in files:
        print("\n"+filename,flush=True)
        subprocess.run([sys.executable,"-B",filename],cwd=ROOT,check=True)
    print("\nAll requested checks passed.")


if __name__ == "__main__":
    main()
