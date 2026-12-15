"""Verify every exact numerical certificate in the supplement.

Python 3.9+ and a C++17 compiler supporting __int128 and -ftrapv.
Set CXX to the executable path or name if it is not clang++ or g++.
The executable and all compiler products are written to a temporary
directory. This command never edits the source files or the PDFs.
"""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

CHECKS = Path(__file__).resolve().parent / "checks"
SCRIPTS = ("four_trace.py", "quartic.py", "pair_certificate.py",
           "binary_certificate.py", "local_energy.py", "local_401.py")


def main():
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        sys.exit("Run Python without optimization so assertions are enabled.")
    if sys.version_info < (3, 9):
        sys.exit("Python 3.9 or later is required.")
    compiler = os.environ.get("CXX") or shutil.which("clang++") or shutil.which("g++")
    if not compiler:
        sys.exit("No C++ compiler found. Set CXX to clang++ or g++.")
    for name in SCRIPTS:
        print("\n" + name, flush=True)
        subprocess.run([sys.executable, "-B", str(CHECKS / name)], check=True)
    print("\ncoset_certificate.cpp", flush=True)
    with tempfile.TemporaryDirectory() as folder:
        executable = Path(folder) / "coset"
        subprocess.run(
            [compiler, "-std=c++17", "-O3", "-ftrapv", "-Wall", "-Wextra",
             str(CHECKS / "coset_certificate.cpp"), "-o", str(executable)],
            check=True,
        )
        result = subprocess.run([str(executable)], text=True,
                                stdout=subprocess.PIPE, check=True)
        print(result.stdout, end="")
        if result.stdout.splitlines() != [
            "Chart 1: 121397 visits, 59323 certified, 1376 empty, depth 26",
            "Chart 3: 186256 visits, 89899 certified, 3230 empty, depth 26",
        ]:
            sys.exit("Unexpected counts in the interval certificate.")
    print("\nAll exact certificate checks completed.")


if __name__ == "__main__":
    main()
