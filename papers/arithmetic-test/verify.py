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


def full_record():
    """Compare the archived replay to its sources. Executing Lean is a separate step."""
    folder = HERE / "lean" / "Full"
    manifest = folder / "inputs.sha256"
    files = inventory(manifest)
    project = {p[:-5].replace("/", "."): folder / p for p in files
               if p.endswith(".lean") and p != "Replay.lean"}
    sources = {m: sha(path) for m, path in project.items()}
    for line in read(folder / "pnt.lock").splitlines():
        h, name = line.split("  ")
        assert name.startswith("PrimeNumberTheoremAnd/") and name.endswith(".lean")
        m = name[:-5].replace("/", ".")
        assert m not in sources
        sources[m] = h
    assert len(project) == 505 and len(sources) == 515
    assert {"Arithmetic.Uniform", "Arithmetic.Exceptional", "Audit",
            "PrimeNumberTheoremAnd.Wiener"} <= set(sources)
    log = read(folder / "replay.txt")
    lines = log.splitlines()
    assert lines[:3] == ["Verified 3279 external files.", "Input list " + sha(manifest),
                         "Checked 505 project and 10 external sources."]
    assert not re.search(r"(?i)error:|warning:|panic|uncaught exception", log)
    records = re.findall(r"^([\w.\x27]+) ([0-9a-f]{64})(?: (.*))?$", log, re.M)
    assert len(records) == len(sources) and records[-1][0] == "Audit"
    used = set()
    edges = {}
    libraries = {row.split()[0] for row in read(folder / "mathlib.lock").splitlines()}
    for mod, h, row in records:
        assert mod not in used and sources[mod] == h, mod
        imports = row.split()
        if mod in project:
            code = re.sub(r"/-.*?-/|--[^\n]*", "", read(project[mod]), flags=re.S)
            assert imports == re.findall(r"^[ \t]*import[ \t]+([\w.\x27]+)[ \t]*$", code, re.M), mod
        assert all(m in used or m in libraries for m in imports), mod
        edges[mod] = set(imports) - libraries
        used.add(mod)
    reached = {"Audit"}
    for mod, _, _ in reversed(records):
        if mod in reached:
            reached.update(edges[mod])
    assert reached == used == set(sources)

    axioms = {"propext", "Classical.choice", "Quot.sound"}
    profiles = re.findall(r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                          log, re.M)
    expected = [n for p in project.values()
                for n in re.findall(r"^#print axioms ([\w.\x27]+)[ \t]*$", read(p), re.M)]
    assert len(profiles) == len(expected) == len(set(expected)) == 97
    assert sorted(n for n, _ in profiles) == sorted(expected)
    assert all(not a or set(a.split(", ")) <= axioms for _, a in profiles)
    assert "515 modules and 97 named axiom checks." in lines
    assert "Local proof includes 6226 theorem declarations in 515 modules." in lines

    replay = read(folder / "Replay.lean")
    requests = re.findall(r"^\s*boundary env \x60(\S+)\s*\[([^\]]*)\]\s*\[([^\]]*)\]", replay, re.M)
    checked = re.findall(r"^Checked (\S+) with (\d+) dependencies including \[(.*)\]\.\n"
                         r"  Required \[(.*)\]\n  Excluded \[(.*)\]$", log, re.M)
    assert len(requests) == len(checked) == len(set(m for m, _, _ in requests)) == 72
    assert len(re.findall(r"^Checked ", log, re.M)) == len(checked) + 3
    table = read(folder / "statements.tsv").splitlines()
    assert table[0] == "Declaration\tModule\tKind\tLine\tArticle"
    rows = [s.split("\t") for s in table[1:]]
    assert len(rows) == 3324 and len({row[0] for row in rows}) == len(rows)
    assert sum(row[-1] != "-" for row in rows) == 691
    assert lines.count("Checked 3324 indexed declarations, 691 distinct V1 references.") == 1
    assert "Index only." not in log
    local_text = {m: read(p).splitlines() for m, p in project.items()}
    for name, mod, kind, number, article in rows:
        assert mod in sources
        if number == "-":
            assert kind == "support"
        else:
            assert int(number) > 0 and name.split(".")[-1] in local_text[mod][int(number)-1]
    assert lines.count("Imported project and support modules match the source inventory.") == 1
    assert lines.count("All proof boundaries agree.") == 1 and "Inspection only." not in log
    assert {"Arithmetic.theorem_one", "Arithmetic.theorem_two", "Arithmetic.Grid.manuscript_one",
            "Arithmetic.quotient_one", "Arithmetic.ContinuousTime.manuscript_transfer",
            "Arithmetic.ContinuousTime.manuscript_two", "Arithmetic.Examples.coarse_contrast",
            "Arithmetic.Paper.one", "Arithmetic.Paper.two",
            "Arithmetic.Paper.outside", "Arithmetic.Paper.hole_count"} <= (
        set(expected) & {m for m, _, _ in requests})
    for (name, yes, no), (actual, size, ax, got, omitted) in zip(requests, checked, strict=True):
        assert name == actual and 0 < int(size) <= 78627
        assert not ax or set(ax.split(", ")) <= axioms
        assert re.findall(r"\x60([\w.\x27]+)", yes) == (got.split(", ") if got else [])
        assert re.findall(r"\x60([\w.\x27]+)", no) == (omitted.split(", ") if omitted else [])
    assert sorted(re.findall(r"^Axiom (\S+) agrees with the pinned Init\.$", log, re.M)) == sorted(axioms)
    assert re.findall(r"^Rechecking (\d+) declarations including transitive dependencies\.$",
                      log, re.M) == ["78627"]
    assert re.findall(r"^Kernel accepted (\d+) entries in \d+ batches\. Verified (\d+) types, bodies and kinds\.$",
                      log, re.M) == [(str(78627 - 3), "78627")]
    assert lines.count("Wrote the 78627-node kernel dependency graph to closure.tsv.") == 1
    assert lines.count("Checked 78627 graph vertices, 2345492 edges, 7826 roots and 72 paths.") == 1
    assert re.findall(r"^Ignored \d+ nonlogical compiler entries\. All logical roots (\d+)\.$",
                      log, re.M) == ["7837"]
    assert lines.count("Matched 7837 root occurrences to 7826 distinct names.") == 1
    repeated = re.findall(r"^Matched duplicate root (\S+) in (\S+)\.$", log, re.M)
    assert len(set(repeated)) == len(repeated) == 7837 - 7826
    assert all(n.endswith(".eq_1") and m in sources for n, m in repeated)
    assert lines.count("Per-name audit 3324 rows SHA-256 fd66e18647b1e21240622884fcb543ec6cbb0a7a455e7e379c1dd825688bf65c") == 1
    assert len(re.findall(r"^Per-name audit ", log, re.M)) == 1
    assert re.fullmatch(r"Rehashed all inputs\. Verification passed in [0-9.]+ seconds\.", lines[-1])
    print("Full proof record matches", len(sources), "modules,", len(profiles), "named profiles,",
          len(checked), "dependency checks and 78627 declarations with types, bodies and kinds")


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
    full_record()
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
