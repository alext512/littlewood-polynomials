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
}
PAPERS = {
    "order": ("maximum-order", "orders"),
    "minimum": ("least-length", "graph"),
    "reflection": ("reflection", "pairs"),
    "threshold": ("thresholds", "costs"),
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
              "check.py", "examples.txt", "papers/reflection/lift.py"}
    for key, (title, drawing) in PAPERS.items():
        prefix = f"papers/{key}/"
        needed.update(prefix + p for p in (drawing + ".svg", "check.py"))
        needed.update(prefix + title + ext for ext in (".pdf", ".md", ".tex"))
    needed.update(f"lean/{name}/SHA256SUMS" for name in PROJECTS)
    missing = needed - inventory.keys()
    require(not missing, f"missing entries: {sorted(missing)}")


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
    for decl, axioms in reports:
        require(set(axioms.split(", ")) <= AXIOMS, f"{name} {decl}")
    deps = re.findall(r"^Checked (\S+) with \d+ dependencies including ", log, re.M)
    require(len(deps) == checks == len(set(deps)) and set(deps) <= names, f"{name} dependencies")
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
    if not args.files_only:
        example()
        ninths()
        run(ROOT, "typeset.py")
        run(ROOT, "check.py", "examples.txt")
        print("Five paper checks agree with examples.txt")
        for name in PROJECTS:
            run(ROOT / "lean" / name, "check.py", "logs/check.log")
            print(f"{name}: independent examples agree with logs/check.log")
    print("Checks passed. See lean/README.md to rebuild the formal proofs.")


if __name__ == "__main__":
    main()
