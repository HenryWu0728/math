"""Reproduce the finite inequalities for the dyadic finiteness draft."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
FLAGS = ["-std=c++17", "-O3", "-Wall", "-Wextra", "-ftrapv"]
PYTHON = [sys.executable, "-B"]
PRIMARY = ("computations/uniform_cost.py",
           "computations/uniform_descent.cpp",
           "computations/uniform_average.py",
           "computations/uniform_initial.py")
SECOND = ("verification/uniform_cost_crosscheck.py",
          "verification/uniform_inequalities_crosscheck.cpp",
          "verification/uniform_inequalities_crosscheck.py")


def run(files, directory):
    for name in files:
        print("\n" + name, flush=True)
        if name.endswith(".cpp"):
            exe = Path(directory) / Path(name).stem
            compiler = os.environ.get("CXX", "clang++")
            subprocess.run([compiler] + FLAGS + [name, "-o", str(exe)],
                           check=True, cwd=ROOT)
            args = [str(exe)]
        else:
            args = PYTHON + [name]
        subprocess.run(args, check=True, cwd=ROOT)
    print("\nAll requested checks passed.", flush=True)


def main():
    if sys.version_info < (3, 9) or not __debug__:
        sys.exit("Use Python 3.9 or later, with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite", choices=("primary", "independent", "both"),
                        default="primary")
    args = parser.parse_args()
    files = {"primary": PRIMARY, "independent": SECOND,
             "both": PRIMARY + SECOND}[args.suite]
    with tempfile.TemporaryDirectory(prefix="dyadic-") as directory:
        run(files, directory)


if __name__ == "__main__":
    main()
