"""Verify the standalone files and finite examples of Littlewood polynomials XII.

Run with CPython 3.11 and assertions enabled. Uses only the standard library.
See README.md for the five checks and their scope.
"""
from pathlib import Path
from hashlib import sha256
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PROGRAMS = {p: [] for p in ("prices", "roots", "reserve", "cuts", "scale")}
FILES = {".gitattributes", "CITATION.bib", "LICENSE", "README.md", "typeset.py", "verify.py"}
FILES |= {"remainder-rounding" + ext for ext in (".pdf", ".md", ".tex")}
FILES |= {"checks/" + program + ext for program in PROGRAMS for ext in (".py", ".txt")}


FILES |= {"CITATION-v1.bib", "lean/inputs.sha256", "lean/rebuild.py", "lean/GUIDE.md",
          "lean/COST.md", "lean/README.md", "lean/INPUTS.md"}
PROOF_INPUTS = "b68a767d3123be9fe278d7ee941953ee23309b379139b16850913a7346dfaf90"
DRIVER = "2faac38bc0dd292075400a8beafc7edf749038be91cb4b69704b90ed5cf81b69"


def lean_inventory():
    source = ROOT / "lean/inputs.sha256"
    if sha256(source.read_bytes()).hexdigest() != PROOF_INPUTS:
        raise ValueError("Check the Lean input list")
    if sha256((ROOT / "lean/rebuild.py").read_bytes()).hexdigest() != DRIVER:
        raise ValueError("Check the Lean driver")
    entries = {}
    for line in source.read_text("ascii").splitlines():
        h, name = line.split("  ", 1)
        if (not re.fullmatch(r"[a-zA-Z0-9._/-]+", name) or ".." in name or name.startswith("/")
                or not re.fullmatch(r"[a-f0-9]{64}", h) or "lean/" + name in entries):
            raise ValueError("Check Lean input names and hashes")
        entries["lean/" + name] = h
    if len(entries) != 769 or FILES.intersection(entries):
        raise ValueError("Incomplete Lean input list")
    return entries


def check_files():
    proof = lean_inventory()
    expected = FILES | proof.keys()
    seen = set()
    for line in (ROOT / "SHA256SUMS").read_text("ascii").splitlines():
        h, name = line.split("  ", 1)
        if name not in expected or name in seen or proof.get(name, h) != h or not re.fullmatch(r"[a-f0-9]{64}", h):
            raise ValueError("Check the inventory in SHA256SUMS")
        f = ROOT / name
        if f.is_symlink() or f.resolve() != f or sha256(f.read_bytes()).hexdigest() != h:
            raise ValueError("File mismatch for " + name)
        seen.add(name)
    if seen != expected:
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
    if run("typeset") != b"Matched remainder-rounding.tex\n":
        raise ValueError("TeX comparison failed")
    print("Matched the TeX source generated from Markdown.")
    for program, args in PROGRAMS.items():
        name = "checks/" + program
        expected = (ROOT / (name + ".txt")).read_bytes()
        if run(name, *args) != expected:
            raise ValueError("Calculation differs from " + name + ".txt")
        print("Matched", name + ".txt")
    print("Five finite checks passed. For a proof build and both kernel replays, see lean/README.md.")


if __name__ == "__main__":
    main()
