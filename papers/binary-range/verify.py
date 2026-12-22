"""Verify the standalone files and finite examples of Littlewood polynomials IX.

Run with CPython 3.11 and assertions enabled. Uses only the standard library.
See README.md for the two finite proof steps and the supplementary examples.
"""
from pathlib import Path
from hashlib import sha256
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PROGRAMS = {"check": ["9"], "repeat": ["9"], "easy": [], "examples": [],
            "poles": [], "concentration": ["120"]}
FILES = {".gitattributes", "CITATION.bib", "LICENSE", "README.md", "typeset.py", "verify.py"}
FILES |= {"binary-range" + ext for ext in (".pdf", ".md", ".tex")}
FILES |= {"checks/" + program + ext for program in PROGRAMS for ext in (".py", ".txt")}


def check_files():
    seen = set()
    for line in (ROOT / "SHA256SUMS").read_text("ascii").splitlines():
        h, name = line.split("  ", 1)
        if name not in FILES or name in seen or not re.fullmatch(r"[a-f0-9]{64}", h):
            raise ValueError("Check the inventory in SHA256SUMS")
        f = ROOT / name
        if f.is_symlink() or f.resolve() != f or sha256(f.read_bytes()).hexdigest() != h:
            raise ValueError("File mismatch for " + name)
        seen.add(name)
    if seen != FILES:
        raise ValueError("Incomplete inventory")
    print("Matched", len(seen), "file hashes.")


def run(name, *args):
    job = subprocess.run([sys.executable, "-I", "-B", "-X", "utf8", name + ".py", *args],
                         cwd=ROOT, check=True, stdout=subprocess.PIPE)
    return job.stdout.replace(b"\r\n", b"\n")


def main():
    if not __debug__ or sys.version_info < (3, 11):
        raise SystemExit("Use Python 3.11 or newer with assertions enabled.")
    check_files()
    if run("typeset") != b"Matched binary-range.tex\n":
        raise ValueError("TeX comparison failed")
    print("Matched the TeX source generated from Markdown.")
    for program, args in PROGRAMS.items():
        name = "checks/" + program
        expected = (ROOT / (name + ".txt")).read_bytes()
        if run(name, *args) != expected:
            raise ValueError("Calculation differs from " + name + ".txt")
        print("Matched", name + ".txt")
    print("Six finite checks passed. The general theorems of Paper IX use written proofs.")


if __name__ == "__main__":
    main()
