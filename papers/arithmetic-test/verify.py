"""Offline checks for a released paper. Requires Python 3.11+.

This script compares the supplied evidence with the text and runs the
arithmetic checks. The Lean rebuild is a separate command in lean/README.md.
"""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
PROJECTS = [("Margins", 16, 129, 19, 14396), ("Variation", 19, 116, 27, 7544)]
TASKS = ["margins.py", "variation.py"]


def read(p):
    return p.read_text(encoding="utf-8")


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def inventory(path):
    seen = set()
    for row in read(path).splitlines():
        h, f = row.split("  ", 1)
        if not re.fullmatch(r"[A-Za-z0-9._/-]+", f) or ".." in f or f.startswith("/"):
            raise ValueError(f)
        p = path.parent / f
        if not p.resolve().is_relative_to(path.parent) or f in seen or sha(p) != h:
            raise ValueError("Check file " + f)
        seen.add(f)
    if not seen:
        raise ValueError("Empty inventory")
    return seen


def lean_record(name, modules, checks, boundaries, types):
    d = HERE / "lean" / name
    listed = inventory(d / "inputs.sha256")
    proof = [d / p for p in listed if p.endswith(".lean") and p != "Replay.lean"]
    assert len(proof) == modules
    names = [decl for p in proof for decl in
             re.findall(r"^#print axioms ([\w.]+)$", read(p), re.M)]
    assert len(names) == len(set(names)) == checks
    log = read(d / "replay.txt")
    assert sha(d / "inputs.sha256") in log
    assert f"Fresh project modules {modules} named axiom checks {checks}" in log
    verified = re.findall(r"^'([^']+)' (?:depends on axioms: \[.*\]|does not depend on any axioms)$", log, re.M)
    assert sorted(verified) == sorted(names)
    for profile in re.findall(r"depends on axioms: \[([^\]]*)\]", log):
        assert set(profile.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
    assert len(re.findall(r"^Checked \S+ with \d+ dependencies", log, re.M)) == boundaries
    assert f"Verified {types} types." in log
    assert log.rstrip().endswith("Rehashed all verification inputs. Verification passed.")
    print(name, "record matches", checks, "named checks and", boundaries, "dependency checks")


def run(task):
    return subprocess.check_output(
        [sys.executable, "-I", "-B", "-X", "utf8", *task.split()], cwd=HERE, encoding="utf-8"
    )


def stable(s):
    return "\n".join(line.rstrip() for line in s.splitlines()
                     if line.strip() and not re.fullmatch(r"verified [0-9.eE+-]+ CPU seconds|CPU seconds [0-9.eE+-]+", line))


def paper_checks(outputs):
    """Match the examples, the counting identity and the role of pair averages."""
    from fractions import Fraction as Q
    from itertools import product
    from math import prod

    text = read(HERE / "arithmetic-test.md")
    tags = re.findall(r"\\tag\{(\d+)\}", text)
    assert list(map(int, tags)) == list(range(1, 71))
    assert "X^{1/8+o(1)}" in text
    assert "11/15" in text and "$-198$" in text and "$n=48$, $k=7$" in text
    assert "11/15" in outputs["margins.py"]
    assert "(8, -198)" in outputs["margins.py"]
    assert "grid 9301 discarded product 1616615" in outputs["variation.py"]

    def moment(v, h):
        return sum(y*j**h for j, y in enumerate(v))

    halves = re.search(r"first six entries \$([+,-]+)\$", text)[1].split(",")
    assert len(halves) == 6 and set(halves) == {"+", "-"}
    half = [{"+": 1, "-": -1}[c] for c in halves]
    signs = half + [-x for x in reversed(half)]
    alt = [(-1)**j for j in range(12)]
    assert [moment(signs, h) for h in range(4)] == [0, 0, 0, -198]
    assert sum(a*s for a, s in zip(alt, signs)) == 8
    # Dual bound and a matching real witness at the smaller amplitude.
    dual = sum(abs(a+Q(2*j-11, 11)) for j, a in enumerate(alt))
    radius = 8/dual
    assert radius == Q(11, 15)
    real = [a*radius for a in alt]
    for j in [0, 11]:
        real[j] *= Q(5, 11)
    assert max(map(abs, real)) == radius
    assert all(moment(real, h) == 0 for h in range(3))
    assert sum(a*s for a, s in zip(alt, real)) == 8

    # In characteristic two, U_(3*2^d) has multiplicities 2^d-1 at one
    # and 2^d on Phi_3. Check both products by binary polynomial division.
    def remainder(f, d):
        while f and f.bit_length() >= d.bit_length():
            shift = f.bit_length() - d.bit_length()
            f ^= d << shift
        return f

    def times(f, g):
        z = 0
        for bit in range(g.bit_length()):
            if (g >> bit) & 1:
                z ^= f << bit
        return z

    def power(f, d):
        z = 1
        for _ in range(d):
            z = times(z, f)
        return z

    u12, u48 = (1 << 12)-1, (1 << 48)-1
    assert remainder(u12, power(3, 3)) == 0
    assert remainder(u12, power(3, 4)) != 0
    assert remainder(u48, times(power(3, 9), 7)) == 0
    # The five classes each meet both signs imposed modulo seven.
    assert [len(range(i, 48, 5)) for i in range(5)] == [10, 10, 10, 9, 9]
    assert all({j % 7 for j in range(i, 48, 5)} == set(range(7)) for i in range(5))
    assert (3-4) % 5 != 0  # Derivative of z^3-z^4 at one.

    # Residues.Example. An omitted pair average leaves a cross term.
    def leakage(moduli):
        g = [Q(1, 2), -Q(1, 2), Q(0)]
        shifts = map(sum, product(*(range(m) for m in moduli)))
        return sum((g[j % 3] for j in shifts if j % 5 == 3), Q(0)) / prod(moduli)

    assert leakage([3, 5]) == Q(1, 10) and leakage([3, 5, 15]) == 0
    # Identity (70) has degree two. Check three distinct rational points.
    for a in (Q(1, 2), Q(3, 4), Q(1)):
        x = a*(2*a-1)
        assert 2*a-1-x == Q(1, 8)-2*(a-Q(3, 4))**2
    print("Matched the examples, pair-average check and quadratic identity.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    if not __debug__ or sys.version_info < (3, 11):
        raise SystemExit("Run with Python 3.11+ and assertions enabled")
    listed = inventory(HERE / "SHA256SUMS")
    print("Release hashes match", len(listed), "files")
    print(run("typeset.py").strip())
    for project in PROJECTS:
        lean_record(*project)
    expected = read(HERE / "results.txt").strip().split("\n\n")
    assert len(expected) == len(TASKS)
    outputs = {}
    for task, block in zip(TASKS, expected, strict=True):
        head, body = block.split("\n", 1)
        assert head == "python -I -B " + task
        outputs[task] = stable(run(task))
        if outputs[task] != stable(body):
            raise SystemExit("Unexpected output from " + task + "\n" + outputs[task])
        print("Matched", task, flush=True)
    paper_checks(outputs)
    print("Checks passed. See lean/README.md to rebuild the Lean proofs.")


if __name__ == "__main__":
    main()
