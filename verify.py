"""Verify the distributed files, run examples and inspect the saved Lean logs.

Run in a trusted, unpacked release with Python 3.11+. No network, Lean, TeX
or installed Python packages are needed. For source builds see REPRODUCE.md.
"""

import argparse
from hashlib import sha256
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PROJECTS = {
    # subdirectory: (module count, named axiom checks, dependency checks, types)
    "OrderInterpolation": (14, 82, 9, 25395),
    "ForcedLength": (17, 123, 10, 16162),
    "SymmetryObstruction": (21, 123, 10, 11450),
    "ProfileMinima": (24, 196, 12, 7587),
    "SymmetryFailure": (82, 490, 21, 23141),
}
PAPERS = {
    "order": ("maximum-order", "orders"),
    "minimum": ("least-length", "graph"),
    "reflection": ("reflection", "pairs"),
    "threshold": ("thresholds", "costs"),
    "companion": ("counterexample", None),
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(test, detail):
    if not test:
        raise SystemExit(f"Check failed: {detail}")


def manifest(root, filename="SHA256SUMS"):
    index = root / filename
    entries = {}
    for number, line in enumerate(index.read_text("utf-8").splitlines(), 1):
        m = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9._/-]+)", line)
        require(m, f"{index.name} line {number}")
        digest, name = m.groups()
        path = PurePosixPath(name)
        require(not path.is_absolute() and path.as_posix() == name
                and ".." not in path.parts and ".git" not in path.parts
                and name not in entries and name != filename, name)
        file = root / path
        require(file.is_file() and not file.is_symlink()
                and file.resolve().is_relative_to(root), name)
        require(sha256(file.read_bytes()).hexdigest() == digest, name)
        entries[name] = digest
    require(entries, filename)
    return entries


def coverage(inventory):
    # Detect a truncated top-level index, including lost paper entries.
    needed = {".gitattributes", ".gitignore", "README.md", "GUIDE.md",
              "LICENSE", "CITATION.bib", "CITATION.cff",
              "REPRODUCE.md", "lean/README.md", "verify.py", "typeset.py",
              "check.py", "examples.txt", "papers/reflection/lift.py",
              "CHANGES.md", "papers/companion/certificates.py"}
    for key, (title, drawing) in PAPERS.items():
        prefix = f"papers/{key}/"
        needed.add(prefix + "check.py")
        if drawing:
            needed.add(prefix + drawing + ".svg")
        needed.update(prefix + title + ext for ext in (".pdf", ".md", ".tex"))
    needed.update(f"lean/{name}/SHA256SUMS" for name in PROJECTS)
    needed.update({
        "papers/shortest-reflection/README.md",
        "papers/shortest-reflection/SHA256SUMS",
        "papers/shortest-reflection/blocks31.py",
        "papers/shortest-reflection/doubling.py",
        "papers/shortest-reflection/lean/CriticalBlock/Replay.lean",
        "papers/shortest-reflection/lean/CriticalBlock/inputs.sha256",
        "papers/shortest-reflection/lean/CriticalBlock/lean-toolchain",
        "papers/shortest-reflection/lean/CriticalBlock/replay.txt",
        "papers/shortest-reflection/lean/CriticalBlock/verify.py",
        "papers/shortest-reflection/lean/Doubling/Replay.lean",
        "papers/shortest-reflection/lean/Doubling/inputs.sha256",
        "papers/shortest-reflection/lean/Doubling/lean-toolchain",
        "papers/shortest-reflection/lean/Doubling/replay.txt",
        "papers/shortest-reflection/lean/Doubling/verify.py",
        "papers/shortest-reflection/lean/README.md",
        "papers/shortest-reflection/parameters.py",
        "papers/shortest-reflection/results.txt",
        "papers/shortest-reflection/shortest-reflection.md",
        "papers/shortest-reflection/shortest-reflection.pdf",
        "papers/shortest-reflection/shortest-reflection.tex",
        "papers/shortest-reflection/typeset.py",
        "papers/shortest-reflection/verify.py",
    })
    needed.update({
        "papers/arithmetic-test/README.md",
        "papers/arithmetic-test/SHA256SUMS",
        "papers/arithmetic-test/arithmetic-test.md",
        "papers/arithmetic-test/arithmetic-test.pdf",
        "papers/arithmetic-test/arithmetic-test.tex",
        "papers/arithmetic-test/lean/Margins/Replay.lean",
        "papers/arithmetic-test/lean/Margins/inputs.sha256",
        "papers/arithmetic-test/lean/Margins/lean-toolchain",
        "papers/arithmetic-test/lean/Margins/replay.txt",
        "papers/arithmetic-test/lean/Margins/verify.py",
        "papers/arithmetic-test/lean/README.md",
        "papers/arithmetic-test/lean/Variation/Replay.lean",
        "papers/arithmetic-test/lean/Variation/inputs.sha256",
        "papers/arithmetic-test/lean/Variation/lean-toolchain",
        "papers/arithmetic-test/lean/Variation/replay.txt",
        "papers/arithmetic-test/lean/Variation/verify.py",
        "papers/arithmetic-test/margins.py",
        "papers/arithmetic-test/results.txt",
        "papers/arithmetic-test/typeset.py",
        "papers/arithmetic-test/variation.py",
        "papers/arithmetic-test/verify.py",
        "papers/individual-signs/README.md",
        "papers/individual-signs/SHA256SUMS",
        "papers/individual-signs/individual-signs.md",
        "papers/individual-signs/individual-signs.pdf",
        "papers/individual-signs/individual-signs.tex",
        "papers/individual-signs/lean/README.md",
        "papers/individual-signs/lean/Transport/Replay.lean",
        "papers/individual-signs/lean/Transport/inputs.sha256",
        "papers/individual-signs/lean/Transport/lean-toolchain",
        "papers/individual-signs/lean/Transport/replay.txt",
        "papers/individual-signs/lean/Transport/verify.py",
        "papers/individual-signs/digits.py",
        "papers/individual-signs/lift.py",
        "papers/individual-signs/check.py",
        "papers/individual-signs/orbits.py",
        "papers/individual-signs/center.py",
        "papers/individual-signs/queries.py",
        "papers/individual-signs/typeset.py",
        "papers/individual-signs/verify.py",
    })
    needed.update({
        "papers/arithmetic-test/lean/Full/Arithmetic/Exceptional.lean",
        "papers/arithmetic-test/lean/Full/Arithmetic/Paper.lean",
        "papers/arithmetic-test/lean/Full/Arithmetic/QuotientBox.lean",
        "papers/arithmetic-test/lean/Full/Audit.lean",
        "papers/arithmetic-test/lean/Full/GUIDE.md",
        "papers/arithmetic-test/lean/Full/INPUTS.md",
        "papers/arithmetic-test/lean/Full/README.md",
        "papers/arithmetic-test/lean/Full/Replay.lean",
        "papers/arithmetic-test/lean/Full/archives.py",
        "papers/arithmetic-test/lean/Full/inputs.sha256",
        "papers/arithmetic-test/lean/Full/lean-toolchain",
        "papers/arithmetic-test/lean/Full/mathlib.lock",
        "papers/arithmetic-test/lean/Full/pins.json",
        "papers/arithmetic-test/lean/Full/pnt.lock",
        "papers/arithmetic-test/lean/Full/rebuild.py",
        "papers/arithmetic-test/lean/Full/replay.txt",
        "papers/arithmetic-test/lean/Full/statements.tsv",
    })
    needed.update({
        "papers/shortest-reflection/lean/Full/GUIDE.md",
        "papers/shortest-reflection/lean/Full/INPUTS.md",
        "papers/shortest-reflection/lean/Full/README.md",
        "papers/shortest-reflection/lean/Full/Replay.lean",
        "papers/shortest-reflection/lean/Full/Sw/Minima31.lean",
        "papers/shortest-reflection/lean/Full/Sw/Peak.lean",
        "papers/shortest-reflection/lean/Full/inputs.sha256",
        "papers/shortest-reflection/lean/Full/lean-toolchain",
        "papers/shortest-reflection/lean/Full/rebuild.py",
        "papers/shortest-reflection/lean/Full/replay.txt",
    })
    new_paper = "papers/exact-orders/"
    needed.update(new_paper + item for item in (
        ".gitattributes", "CITATION.bib", "LICENSE", "README.md", "SHA256SUMS",
        "exact-orders.md", "exact-orders.pdf", "exact-orders.tex", "typeset.py", "verify.py"))
    for name in ("counts", "recovery", "progressions", "primes", "prefix",
                 "reserve", "distance", "subtraction", "strides"):
        needed.update(new_paper + name + ext for ext in (".py", ".txt"))
    binary = "papers/binary-range/"
    needed.update(binary + item for item in (
        ".gitattributes", "CITATION.bib", "LICENSE", "README.md", "SHA256SUMS",
        "binary-range.md", "binary-range.pdf", "binary-range.tex", "typeset.py", "verify.py"))
    for name in ("check", "repeat", "easy", "examples", "poles", "concentration"):
        needed.update(binary + "checks/" + name + ext for ext in (".py", ".txt"))
    dyadic = "papers/dyadic-thresholds/"
    needed.update(dyadic + item for item in (
        ".gitattributes", "CITATION.bib", "LICENSE", "README.md", "SHA256SUMS",
        "dyadic-thresholds.md", "dyadic-thresholds.pdf", "dyadic-thresholds.tex",
        "typeset.py", "verify.py"))
    for name in ("cycle", "odd", "first", "switches", "masses", "cubic"):
        needed.update(dyadic + "checks/" + name + ext for ext in (".py", ".txt"))
    joint = "papers/joint-primes/"
    needed.update(joint + item for item in (
        ".gitattributes", "CITATION.bib", "LICENSE", "README.md", "SHA256SUMS",
        "joint-primes.md", "joint-primes.pdf", "joint-primes.tex",
        "typeset.py", "verify.py"))
    for name in ("profiles", "lifting", "orders", "supports", "multisets", "bounds"):
        needed.update(joint + "checks/" + name + ext for ext in (".py", ".txt"))
    rounding = "papers/remainder-rounding/"
    needed.update(rounding + item for item in (
        ".gitattributes", "CITATION.bib", "LICENSE", "README.md", "SHA256SUMS",
        "remainder-rounding.md", "remainder-rounding.pdf", "remainder-rounding.tex",
        "typeset.py", "verify.py"))
    for name in ("prices", "roots", "reserve", "cuts", "scale"):
        needed.update(rounding + "checks/" + name + ext for ext in (".py", ".txt"))
    needed.update(rounding + item for item in (
        "CITATION-v1.bib", "lean/README.md", "lean/GUIDE.md", "lean/COST.md",
        "lean/INPUTS.md", "lean/inputs.sha256", "lean/lean-toolchain",
        "lean/rebuild.py", "lean/Replay.lean", "lean/LocalXII/Replay.lean",
        "lean/AB.tsv", "lean/CE.tsv", "lean/statements.sha256"))
    covers = "papers/progression-covers/"
    needed.update(covers + item for item in (
        ".gitattributes", "CITATION.bib", "LICENSE", "README.md", "SHA256SUMS",
        "progression-covers.md", "progression-covers.pdf", "progression-covers.tex",
        "typeset.py", "verify.py"))
    for name in ("rays", "lower", "contacts", "ordinary", "steps", "cutoff", "tables", "profiles", "bits"):
        needed.update(covers + "checks/" + name + ext for ext in (".py", ".txt"))
    cyclic = "papers/cyclic-tests/"
    needed.update(cyclic + item for item in (
        ".gitattributes", "CITATION.bib", "LICENSE", "README.md", "SHA256SUMS",
        "cyclic-tests.md", "cyclic-tests.pdf", "cyclic-tests.tex",
        "typeset.py", "verify.py"))
    for name in ("levels", "chains", "kernel", "transfer"):
        needed.update(cyclic + "checks/" + name + ext for ext in (".py", ".txt"))
    records = "papers/short-sign-records/"
    needed.update(records + item for item in (
        ".gitattributes", "CITATION.bib", "LICENSE", "README.md", "SHA256SUMS",
        "short-sign-records.md", "short-sign-records.pdf", "short-sign-records.tex",
        "typeset.py", "verify.py"))
    for name in ("record", "product_check", "sparse_check", "record_check", "windows_check", "means", "split"):
        needed.update(records + "checks/" + name + ext for ext in (".py", ".txt"))
    progression_words = "papers/progression-words/"
    needed.update(progression_words + item for item in (
        ".gitattributes", "CITATION.bib", "LICENSE", "README.md", "SHA256SUMS",
        "progression-words.md", "progression-words.pdf", "progression-words.tex",
        "typeset.py", "verify.py"))
    for name in ("partition", "words", "digits", "replace", "refine"):
        needed.update(progression_words + "checks/" + name + ext for ext in (".py", ".txt"))
    fixed_accuracy = "papers/fixed-accuracy/"
    needed.update(fixed_accuracy + item for item in (
        ".gitattributes", "CITATION.bib", "LICENSE", "README.md", "SHA256SUMS",
        "fixed-accuracy.md", "fixed-accuracy.pdf", "fixed-accuracy.tex",
        "typeset.py", "verify.py"))
    for name in ("channels", "fields", "lifts", "readings", "residues"):
        needed.update(fixed_accuracy + "checks/" + name + ext for ext in (".py", ".txt"))
    missing = needed - inventory.keys()
    require(not missing, f"missing entries: {sorted(missing)}")


def paper_inventory(inventory, paper):
    prefix = f"papers/{paper}/"
    local = manifest(ROOT / "papers" / paper)
    published = {p[len(prefix):]: h for p, h in inventory.items()
                 if p.startswith(prefix) and p != prefix + "SHA256SUMS"}
    require(local == published, f"{paper} file inventory")
    print(f"{paper}: {len(local)} files match the local manifest")


def paper_inputs(inventory, paper, project):
    folder = ROOT / "papers" / paper / "lean" / project
    inputs = manifest(folder, "inputs.sha256")
    prefix = folder.relative_to(ROOT).as_posix() + "/"
    names = {p[len(prefix):] for p in inventory if p.startswith(prefix) and p.endswith(".lean")}
    require(names and names == {p for p in inputs if p.endswith(".lean")},
            f"{project} Lean files")
    require(all(inventory.get(prefix + p) == h for p, h in inputs.items()),
            f"{project} proof inputs")
    print(f"{project or paper}: {len(inputs)} proof inputs match the paper inventory")


def companion(inventory):
    # This project includes the old obstruction as actual Lean sources.
    old = "lean/SymmetryObstruction/Obstruction/"
    new = "lean/SymmetryFailure/Obstruction/"
    source = {p[len(old):]: h for p, h in inventory.items()
              if p.startswith(old) and p.endswith(".lean") and p != old + "Audit.lean"}
    included = {p[len(new):]: h for p, h in inventory.items()
                if p.startswith(new) and p.endswith(".lean")}
    require(len(source) == 20 and source == included, "shared obstruction sources")
    report = (ROOT / "lean/SymmetryFailure/logs/check.log").read_text("utf-8")
    guide = (ROOT / "lean/README.md").read_text("utf-8")
    stamp = "f627cdbdba50e12cde75adc39d228ce965f8943919ae75287ba7013040f9320f"
    require(stamp in report and stamp in guide and "length bits 5265591" in report,
            "first family length")
    print("All 20 obstruction sources and the first family length fingerprint agree")


def names_in_list(raw):
    return [s.strip().removeprefix("`") for s in raw.split(",") if s.strip()]


def boundaries(folder, name, log, checks):
    # Compare both sides of each request against the recorded traversal.
    src = (folder / "Replay.lean").read_text("utf-8")
    tests = re.findall(r"^  boundary env `(\S+)\s*\[([^\]]*)\]\s*\[([^\]]*)\]", src, re.M)
    rows = re.findall(r"^Checked (\S+) with \d+ dependencies including \[(.*)\]\.\n"
                      r"  Required \[(.*)\]\n  Excluded \[(.*)\]$", log, re.M)
    require(len(tests) == len(rows) == checks, f"{name} dependency records")
    for (target, yes, no), (actual, axioms, required, excluded) in zip(tests, rows):
        require(target == actual and set(names_in_list(axioms)) <= AXIOMS
                and names_in_list(yes) == names_in_list(required)
                and names_in_list(no) == names_in_list(excluded),
                f"{name} dependency record for {target}")


def evidence(name, counts, inventory):
    folder = ROOT / "lean" / name
    files = manifest(folder)
    prefix = f"lean/{name}/"
    distributed = {p[len(prefix):]: value for p, value in inventory.items()
                   if p.startswith(prefix) and p != prefix + "SHA256SUMS"}
    require(files == distributed and prefix + "SHA256SUMS" in inventory, name)
    inputs = manifest(folder, "inputs.sha256")
    require(inputs.items() <= files.items(), f"{name} proof inputs")
    modules, profiles, checks, types = counts
    log = (folder / "logs/verify.log").read_text("utf-8")
    digest = files["inputs.sha256"]
    require(f"Checked verification inventory {digest}" in log.splitlines()
            and f"Checked project verification files {len(inputs)} {digest}" in log.splitlines(),
            f"{name} transcript source inventory")
    proof = [p for p in inputs if p.endswith(".lean") and "/" in p]
    audit = [p for p in proof if p.endswith("/Audit.lean")]
    require(len(proof) == modules and len(audit) == 1, f"{name} module inventory")
    built = re.findall(r"^Building (\S+)$", log, re.M)
    require(len(built) == modules and {p + ".lean" for p in built} == set(proof),
            f"{name} built modules")
    requested = re.findall(r"^#print axioms (\S+)$",
                           (folder / audit[0]).read_text("utf-8"), re.M)
    printed = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",
                         log, re.M)
    require(requested == printed, f"{name} audit targets")
    require(f"Fresh project modules {modules} named axiom checks {profiles}" in log, name)
    require(f"Verified {types} types." in log and "Verification passed." in log, name)
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
    clear = re.findall(r"'([^']+)' does not depend on any axioms", log)
    names = {decl for decl, _ in reports} | set(clear)
    require(len(names) == profiles == len(reports) + len(clear), name)
    if name == "SymmetryFailure":
        endpoints = {
            "disproof", "original_unbounded", "counterexample", "family", "unbounded",
            "FrequencyLower.frequent_failures", "frame_failure", "frame_profiles",
            "has_signs", "count_signs", "test", "box_means", "even_phase", "mode",
            "Orbit.all_profiles", "Orbit.many", "Orbit.equal_groups",
            "Explicit.period_spec", "Explicit.parameters", "Explicit.first_length",
            "Explicit.products", "Explicit.margins", "Explicit.obstruction_at_n",
            "Explicit.means_at_n",
        }
        require({"Symmetry." + decl for decl in endpoints} <= names, "companion targets")
    for decl, axioms in reports:
        require(set(axioms.split(", ")) <= AXIOMS, f"{name} {decl}")
    deps = re.findall(r"^Checked (\S+) with \d+ dependencies including ", log, re.M)
    require(len(deps) == checks == len(set(deps)) and set(deps) <= names, f"{name} dependencies")
    boundaries(folder, name, log, checks)
    require(f"Rechecking {types} declarations including transitive dependencies." in log.splitlines(),
            f"{name} replay inputs")
    require(set(re.findall(r"^Axiom (\S+) agrees with the pinned Init\.$", log, re.M))
            == AXIOMS, f"{name} replay axioms")
    print(f"{name} saved log: {profiles} axiom checks, {checks} dependency checks, "
          f"{types} types")


def run(folder, script, expected=None):
    command = [sys.executable, "-I", "-B", "-X", "utf8", script]
    result = subprocess.run(command, cwd=folder, check=True, stdout=subprocess.PIPE,
                            text=True, encoding="utf-8")
    if expected is not None:
        require(result.stdout == (folder / expected).read_text("utf-8"),
                f"{script} differs from {expected}")
    else:
        print(result.stdout, end="")


def example():
    # Order three in GUIDE.md. Build signs on the positive coordinates first.
    for n in range(8, 257, 4):
        plus = [-1, -1, -1, 1, -1, 1] if n % 8 else []
        plus += [1, -1, -1, 1] * ((n // 2 - len(plus)) // 4)
        signs = [-x for x in reversed(plus)] + plus
        require(len(signs) == n, n)
        sums = [[sum(j**h for j in range(n) if signs[j] == sign) for h in range(4)]
                for sign in (1, -1)]
        require(sums[0][:3] == sums[1][:3] and sums[0][3] > sums[1][3], n)
        if n == 8:
            require(sums == [[4, 14, 70, 416], [4, 14, 70, 368]], n)
    print("Order-three example: all multiples of four from 8 through 256")


def ninths():
    # Order-eight certificates in lean/README.md, centered at residue seven.
    certificates = [
        ((0, 0, -3, -3, -3, 3, 3, 3, 0), (-21, 21, 53, 60, 39, 0, -39, -60, -53)),
        ((-6, -6, 3, 3, 3, 3, 3, 3, -6), (117, 117, 71, 0, -63, -88, -63, 0, 71)),
    ]
    text = (ROOT / "lean/README.md").read_text("utf-8")
    for reflected, (s, g) in enumerate(certificates):
        for v in (s, g):
            require(str(v).replace(" ", "") in text, "displayed certificate")
        for _ in range(8):
            g = tuple(g[i-1] - g[i] for i in range(9))
        require(g == s, "eighth cyclic difference")
        require(all(s[i] % 2 == int((i+7) % 9 < 6) for i in range(9)), "class parity")
        require(all(s[-i] == s[i] for i in range(9)) == bool(reflected), "reflection")
        require(9*max(map(abs, s)) == (27, 54)[reflected], "profile cost")
    print("Order-eight example: both profile certificates modulo nine")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--files-only", action="store_true",
                        help="check files and saved logs without running examples")
    args = parser.parse_args()
    require(sys.version_info >= (3, 11) and __debug__, "use Python 3.11+ with assertions")
    inventory = manifest(ROOT)
    coverage(inventory)
    print(f"SHA-256: {len(inventory)} indexed files")
    for name, counts in PROJECTS.items():
        evidence(name, counts, inventory)
    companion(inventory)
    paper_inventory(inventory, "fixed-accuracy")
    paper_inventory(inventory, "progression-words")
    paper_inventory(inventory, "short-sign-records")
    paper_inventory(inventory, "cyclic-tests")
    paper_inventory(inventory, "progression-covers")
    paper_inventory(inventory, "remainder-rounding")
    paper_inputs(inventory, "remainder-rounding", "")
    paper_inventory(inventory, "joint-primes")
    paper_inventory(inventory, "dyadic-thresholds")
    paper_inventory(inventory, "binary-range")
    paper_inventory(inventory, "exact-orders")
    paper_inventory(inventory, "individual-signs")
    paper_inputs(inventory, "individual-signs", "Transport")
    paper_inventory(inventory, "arithmetic-test")
    for project in ("Margins", "Variation", "Full"):
        paper_inputs(inventory, "arithmetic-test", project)
    paper_inventory(inventory, "shortest-reflection")
    for project in ("CriticalBlock", "Doubling", "Full"):
        paper_inputs(inventory, "shortest-reflection", project)
    if not args.files_only:
        example()
        ninths()
        run(ROOT, "typeset.py")
        run(ROOT, "check.py", "examples.txt")
        print("Seven paper checks agree with examples.txt")
        for name in PROJECTS:
            run(ROOT / "lean" / name, "check.py", "logs/check.log")
            print(f"{name}: independent examples agree with logs/check.log")
        run(ROOT / "papers" / "shortest-reflection", "verify.py")
        run(ROOT / "papers" / "arithmetic-test", "verify.py")
        run(ROOT / "papers" / "individual-signs", "verify.py")
        run(ROOT / "papers" / "exact-orders", "verify.py")
        run(ROOT / "papers" / "binary-range", "verify.py")
        run(ROOT / "papers" / "dyadic-thresholds", "verify.py")
        run(ROOT / "papers" / "joint-primes", "verify.py")
        run(ROOT / "papers" / "remainder-rounding", "verify.py")
        run(ROOT / "papers" / "progression-covers", "verify.py")
        run(ROOT / "papers" / "cyclic-tests", "verify.py")
        run(ROOT / "papers" / "short-sign-records", "verify.py")
        run(ROOT / "papers" / "progression-words", "verify.py")
        run(ROOT / "papers" / "fixed-accuracy", "verify.py")
    print("Checks passed. See lean/README.md to rebuild the formal proofs.")


if __name__ == "__main__":
    main()
