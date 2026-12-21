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
PROJECTS = [("Doubling", 29, 216, 27, 10852), ("CriticalBlock", 19, 107, 20, 4817)]
TASKS = ["doubling.py", "parameters.py", "blocks31.py --short", "blocks31.py"]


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
                     if line.strip() and not re.fullmatch(r"verified [0-9.eE+-]+ CPU seconds", line))


def paper_checks(outputs):
    """Check that the reported parameters and named blocks match the paper."""
    from math import comb

    text = read(HERE / "shortest-reflection.md")
    r0 = 2 * 2187 * 38587
    assert (r0, r0 + 2185) == (168779538, 168781723)
    assert sum(i % 2 == 0 for i in range(r0 - 1, r0 + 2186)) == 1093
    assert all(str(t) in text for t in (r0, r0 + 2185))
    m = 31 ** 3
    first = lambda s: m * (30 * 1151144 + s + 1) - 1
    ends = first(1), first(31) - 1, first(14), first(15) - 1
    assert ends[1] - ends[0] + 1 == 893730 and ends[3] - ends[2] + 1 == 29791
    assert all(str(v) in text for v in ends)
    assert "K W k H " + " ".join(map(str, ends)) in outputs["parameters.py"]
    grid = {}
    for name in "hGAP":
        pieces = re.findall(r"^ *" + name + r"((?:&\d+){11})", text, re.M)
        assert len(pieces) == 2
        grid[name] = [int(n) for row in pieces for n in row.split("&")[1:]]
    assert grid["h"] == list(range(1, 23))
    for mode in ("blocks31.py --short", "blocks31.py"):
        if mode not in outputs:
            continue
        rows = [list(map(int, row.split())) for row in outputs[mode].splitlines()[1:]]
        assert len(rows) == (4 if "--short" in mode else 22)
        for i, (h, w, cap, a, b, c) in enumerate(rows):
            assert [h, a, b, c] == [grid[f][i] for f in "hGAP"]
            assert w == min(14*h % 62, (-14*h) % 62)
            assert cap == 134980*h // 100000 == 134981*h // 100000
    for s in range(1, 31):
        for flag in "GAP":
            column = grid[flag] + [30]
            h = next(i for i, top in enumerate(column, 1) if top >= s)
            assert h <= (11 if s <= 6 else 23)
            if s == 14:
                assert h == (3 if flag == "G" else 4)
    display = text.split(r"\tag{58}")[0].rsplit(r"\begin{gathered}", 1)[1]
    row = list(map(int, re.findall(r"-?\d+", display)))
    data = read(HERE / "lean/CriticalBlock/Block14/Exhibits.lean")
    for name, h, sign, total in (("seed", 3, 0, 0), ("plus", 4, 1, 0), ("minus", 4, -1, 0),
                                ("low", 3, 1, -62), ("high", 3, 1, 62)):
        v = data.split("def " + name + " : Word := entries", 1)[1].split("]", 1)[0]
        z = list(map(int, re.findall(r"-?\d+", v)))
        w, cap = (20, 4) if h == 3 else (6, 5)
        assert len(z) == 31 and sum(z) == total
        assert all(abs(a) <= cap and a % 2 == (i < w) for i, a in enumerate(z))
        moments = [sum(comb(i, j) * a for i, a in enumerate(z)) % 31 for j in range(15)]
        assert not any(moments[:14])
        reverse = [z[(w-1-i) % 31] for i in range(31)]
        if sign:
            assert reverse == [sign * a for a in z]
        else:
            assert z == row and moments[14] == 2 and reverse not in [z, [-a for a in z]]
    print("Order ranges, printed table, (58) and five Lean blocks agree")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--short", action="store_true", help="Run the four critical columns only")
    args = parser.parse_args()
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
        if task == "blocks31.py" and args.short:
            continue
        outputs[task] = stable(run(task))
        if outputs[task] != stable(body):
            raise SystemExit("Unexpected output from " + task + "\n" + outputs[task])
        print("Matched", task, flush=True)
    paper_checks(outputs)
    print("Checks passed. See lean/README.md to rebuild the Lean proofs.")


if __name__ == "__main__":
    main()
