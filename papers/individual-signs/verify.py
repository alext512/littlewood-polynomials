"""Offline checks for Littlewood polynomials VII. Python 3.11+.

Reproduce the TeX source and four sets of finite calculations. Compare
the recorded Lean audit with the sources. See lean/README.md for replay.
"""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT / "lean" / "Transport"
PROGRAMS = ("check", "orbits", "center", "queries")
MODULES = "Accounting Affine Alternating Audit Displacement Motion Odd Orientation Powers Sites Template Transfer"
SOURCES = {"Transport/" + m + ".lean" for m in MODULES.split()}
INPUTS = SOURCES | {"lean-toolchain", "pins.json", "verify.py", "Replay.lean"}
FILES = {".gitattributes", "CITATION.bib", "LICENSE", "README.md", "typeset.py", "verify.py",
         "digits.py", "lift.py", "lean/README.md"}
FILES |= {"individual-signs" + ext for ext in (".pdf", ".md", ".tex")}
FILES |= {program + ext for program in PROGRAMS for ext in (".py", ".txt")}
FILES |= {"lean/Transport/" + n for n in INPUTS | {"inputs.sha256", "replay.txt"}}


def check_files(path, expected):
    seen = set()
    for line in path.read_text("ascii").splitlines():
        h, name = line.split("  ", 1)
        if name not in expected or name in seen or not re.fullmatch(r"[a-f0-9]{64}", h):
            raise ValueError("Check inventory in " + path.name)
        f = path.parent / name
        if f.is_symlink() or not f.resolve().is_relative_to(path.parent) or sha256(f.read_bytes()).hexdigest() != h:
            raise ValueError("File mismatch for " + name)
        seen.add(name)
    if seen != expected:
        raise ValueError("Incomplete inventory")


def proof_record():
    check_files(PROJECT / "inputs.sha256", INPUTS)
    log = (PROJECT / "replay.txt").read_text("utf-8")
    assert sha256((PROJECT / "inputs.sha256").read_bytes()).hexdigest() in log
    assert "Fresh project modules 12 named axiom checks 99" in log
    assert "Project proof includes 107 theorem declarations in 12 modules." in log
    assert "All logical roots 180." in log
    assert "Verified 6377 types." in log
    assert log.endswith("Rehashed all verification inputs. Verification passed.\n")
    names = [name for n in SOURCES for name in
             re.findall(r"^#print axioms ([\w.]+)$", (PROJECT / n).read_text("utf-8"), re.M)]
    audited = re.findall(r"^'([^']+)' (?:depends on axioms: \[.*\]|does not depend on any axioms)$", log, re.M)
    assert len(set(names)) == len(names) == 99 and sorted(audited) == sorted(names)
    for profile in re.findall(r"depends on axioms: \[(.*?)\]", log):
        assert set(profile.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
    checked = re.findall(r"^Checked Transport\.(\w+) with \d+ dependencies", log, re.M)
    assert len(set(checked)) == len(checked) == 23
    assert {"eq10", "eq12", "eq13", "word_transfer", "through_leading", "template_exact"} <= set(checked)
    print("Transport record matches 99 named checks and 23 dependency checks")


def main():
    if not __debug__ or sys.version_info < (3, 11):
        raise RuntimeError("Enable assertions and use Python 3.11 or later")
    check_files(ROOT / "SHA256SUMS", FILES)
    print(len(FILES), "file hashes match")
    subprocess.run([sys.executable, "-I", "-B", "-X", "utf8", "typeset.py"], cwd=ROOT, check=True)
    proof_record()
    for p in PROGRAMS:
        cmd = [sys.executable, "-I", "-B", "-X", "utf8", str(ROOT / (p + ".py"))]
        proc = subprocess.run(cmd, check=True, cwd=ROOT, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, text=True, encoding="utf-8")
        if proc.stdout != (ROOT / (p + ".txt")).read_text("utf-8"):
            raise ValueError("Check output from " + p)
        print(p, "matched", len(proc.stdout.splitlines()), "lines")
    check_files(ROOT / "SHA256SUMS", FILES)
    print("All recorded outputs reproduced. These checks cover finite instances.")


if __name__ == "__main__":
    main()
