"""Reproduce the two Lean proof closures in Littlewood XII from source.

Python 3.11+. The Windows archive route verifies all library archives and
objects. The installation route uses a local build. This driver is offline.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import runpy
import shutil
import stat
import subprocess
import sys
import time
import zipfile


HERE = Path(__file__).resolve().parent
INPUTS = "b68a767d3123be9fe278d7ee941953ee23309b379139b16850913a7346dfaf90"
PROJECT = 754
EXTERNAL = 10
LEAN_REVISION = "6caaee842e9495688c1567e78c0e68dbb96942aa"
LIB = ".lake/build/lib/lean"
AXIOMS = ("propext", "Classical.choice", "Quot.sound")
NAMES = {"Arithmetic", "Audit", "Biased", "Symmetry", "Obstruction", "XII", "F167", "SignReserve", "LocalXII"}
EXTRA = ("Mathlib.Data.Nat.Choose.Central", "Mathlib.Data.Nat.Choose.Factorization",
         "Mathlib.Analysis.Convex.SpecificFunctions.Deriv", "Mathlib.NumberTheory.Bertrand")
FORBIDDEN = (r"\b(?:sorry|sorryAx|admit|native_decide|axiom|unsafe|partial|implemented_by|extern|"
             r"run_cmd|run_tac|of_decide_true|ofReduceBool|ofReduceNat|implementedBy|elab|macro|opaque|"
             r"initialize|builtin_initialize)\b|#eval|\bIO\.")
# The two projects import shared modules, but the replay roots and tests differ.
SPECS = {
    # root, driver, count, indexed, dependency checks, theorems, logical roots,
    # distinct names, size of the logical closure (including Quot operations), batches
    "AB": ("Audit", "Replay.lean", 300, 1414, 20, 4077, 5227, 5221, 75277, 2491),
    "CE": ("LocalXII.Audit", "LocalXII/Replay.lean", 645, 1756, 115, 6387, 8562, 8552, 79160, 2846),
}
REPORTS = {"Audit": 48, "SignReserve.Audit": 381, "LocalXII.Audit": 1375}
DECL = re.compile(r"^(?:@\[[^]]+\]\s*)?(?:noncomputable )?"
                  r"(theorem|lemma|def|abbrev|structure|inductive) ([^\s(:]+)")


def need(ok, explanation):
    if not ok:
        raise RuntimeError(explanation)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(path, value):
    with path.open("rb") as f:
        need(hashlib.file_digest(f, "sha256").hexdigest() == value.lower(), "Digest mismatch for " + path.name)


def manifest(path):
    ans = {}
    for line in path.read_text("utf-8").splitlines():
        h, name = line.split("  ")
        need(re.fullmatch(r"[a-zA-Z0-9._/-]+", name) and not name.startswith("/") and ".." not in name
             and re.fullmatch(r"[a-f0-9]{64}", h) and name not in ans, "Check the input manifest")
        ans[name] = h
    return ans


def save(path, data):
    path.parent.mkdir(exist_ok=True, parents=True)
    with path.open("xb") as writer:
        writer.write(data)
    require(path, digest(data))


def filename(mod, ext=".lean"):
    return mod.replace(".", "/") + ext


def local():
    require(HERE / "inputs.sha256", INPUTS)
    pins = manifest(HERE / "inputs.sha256")
    sources = {p.relative_to(HERE).as_posix() for p in HERE.rglob("*.lean")}
    fixed = {"lean-toolchain", "pins.json", "pnt.lock", "mathlib.lock", "archives.py", "objects.lock",
             "bertrand.lock", "statements.sha256", "origins.sha256", "AB.txt", "CE.txt", "AB.tsv", "CE.tsv"}
    need(sources | fixed == set(pins), "Unexpected input inventory")
    for f, h in pins.items():
        p = HERE / f
        need(p.resolve() == p, "Check the source path")
        require(p, h)
    for f, h in manifest(HERE / "origins.sha256").items():
        need(pins.get(f) == h, "Origin mismatch for " + f)
    need((HERE / "lean-toolchain").read_text("utf-8").strip() == "leanprover/lean4:v4.19.0", "Compiler pin")
    for _, replay, *_ in SPECS.values():
        sources.remove(replay)
    need(len(sources) == PROJECT, "Check the project sources")
    result = {}
    for f in sorted(sources):
        name = f[:-5].replace("/", ".")
        need(name.split(".")[0] in NAMES and name not in result, "Invalid project module " + name)
        result[name] = (HERE / f).read_bytes()
    return result


def pnt(source, tools):
    """Use only the dependency closure ending at WeakPNT, with the upstream license."""
    require(source, tools["PNT_SHA"])
    rev = tools["PNT"]
    prefix = "PrimeNumberTheoremAnd-" + rev + "/"
    result = {}
    with zipfile.ZipFile(source) as z:
        need(z.comment == rev.encode(), "Prime number theorem revision")
        need(z.read(prefix + "lean-toolchain").strip() == b"leanprover/lean4:v4.19.0", "External compiler pin")
        license_text = z.read(prefix + "LICENSE")
        need(b"Apache License" in license_text, "External license")
        for path, h in manifest(HERE / "pnt.lock").items():
            need(re.fullmatch(r"PrimeNumberTheoremAnd(/[A-Za-z0-9_]+)+\.lean", path), "External module path")
            data = z.read(prefix + path)
            if path == "PrimeNumberTheoremAnd/Wiener.lean":
                marker = b"-- #print axioms WeakPNT"
                need(data.count(marker) == 1, "WeakPNT boundary")
                data = data.partition(marker)[0]
                need(data.rstrip().endswith(b"apply WienerIkeharaTheorem' l1 l5 l4 l3 l2"), "WeakPNT proof end")
            need(digest(data) == h, "External source hash for " + path)
            result[path[:-5].replace("/", ".")] = data
    need(len(result) == EXTERNAL and "PrimeNumberTheoremAnd.Wiener" in result, "External dependency count")
    return result, license_text


def graph(data, libraries):
    used = {}
    active = set()

    def visit(name):
        if name in used:
            return
        need(name in data and name not in active, "Unresolved or circular import " + name)
        active.add(name)
        code = re.sub(r"/-.*?-/|--[^\n]*", "", data[name].decode("utf-8-sig"), flags=re.S)
        hit = re.search(FORBIDDEN, code)
        need(not hit, f"Check the proof source {name} {hit}")
        deps = re.findall(r"^[ \t]*import[ \t]+([\w.\x27]+)[ \t]*\r?$", code, re.M)
        need(len(deps) == len(re.findall(r"^\s*import\b", code, re.M)), "Check import syntax " + name)
        for dep in deps:
            if dep in libraries:
                continue
            if name.startswith("PrimeNumberTheoremAnd."):
                need(dep.startswith("PrimeNumberTheoremAnd."), "Unexpected external dependency " + dep)
            visit(dep)
        active.remove(name)
        used[name] = deps

    sets = {}
    for section, (root, _, count, *rest) in SPECS.items():
        visit(root)
        todo, actual = [root], set()
        while todo:
            name = todo.pop()
            if name not in actual:
                actual.add(name)
                todo.extend(n for n in used[name] if n in data)
        supplied = (HERE / (section + ".txt")).read_text("ascii").splitlines()
        need(sorted(actual) == supplied and len(actual) == count, "Module inventory " + section)
        sets[section] = actual
    need(set(data) == set(used) and len(sets["AB"] & sets["CE"]) == 181, "Combined import closure")
    return used, sets


def indices(data, groups):
    index = {}
    records = {m: v.decode("utf-8").splitlines() for m, v in data.items()}
    for key, group in groups.items():
        table = (HERE / (key + ".tsv")).read_text("utf-8").splitlines()
        need(table[0] == "name\tmodule\tkind\tline\trole", "Index header")
        entries, locations = {}, set()
        for row in table[1:]:
            name, mod, kind, pos, note = row.split("\t")
            loc = (mod, int(pos))
            need(name not in entries and loc not in locations and mod in group
                 and 0 < loc[1] <= len(records[mod]) and note, "Index entry for " + name)
            match = DECL.match(records[mod][loc[1] - 1])
            need(match and name.endswith("." + match[2]), "Declaration location for " + name)
            expected = {"theorem": "theorem", "lemma": "theorem", "structure": "inductive",
                        "inductive": "inductive"}.get(match[1], "def")
            need(kind == expected, "Declaration kind for " + name)
            entries[name] = (mod, kind)
            locations.add(loc)
        for mod in group:
            is_ab = mod.startswith("XII.") and key == "AB"
            if not (is_ab or (key == "CE" and mod.startswith(("SignReserve.", "LocalXII.")))):
                continue
            for i, line in enumerate(records[mod], 1):
                match = DECL.match(line)
                if match and (is_ab or match[1] in ("lemma", "theorem")):
                    need((mod, i) in locations, f"Unindexed declaration at {mod} line {i}")
        need(len(entries) == SPECS[key][3], "Index size")
        if key == "AB":
            counts = Counter(k for m, k in entries.values() if m.startswith("XII."))
            need(counts == {"theorem": 956, "inductive": 33, "def": 231}, "A and B inventory")
        else:
            need(all(kind == "theorem" for _, kind in entries.values()), "C through E inventory")
        index[key] = entries

    printed = {}
    for mod, count in REPORTS.items():
        names = re.findall(r"^#print axioms (\S+)$", data[mod].decode(), re.M)
        need(len(names) == len(set(names)) == count, "Printed names in " + mod)
        printed[mod] = set(names)
    need(printed["Audit"] <= index["AB"].keys(), "A and B names")
    need(printed["SignReserve.Audit"] | printed["LocalXII.Audit"] == index["CE"].keys(), "C through E names")
    return index, printed


def extract(source, target):
    """The pinned archives have one top-level directory. Adapted from the Paper III reader."""
    target.mkdir(parents=True, exist_ok=False)
    with zipfile.ZipFile(source) as z:
        prefix = z.infolist()[0].filename.split("/", 1)[0] + "/"
        count = 0
        for item in z.infolist():
            if item.is_dir():
                continue
            need(item.filename.startswith(prefix), "Unexpected archive member")
            name = item.filename.removeprefix(prefix)
            if source.name == "batteries.zip" and name == "docs/README.md":
                continue  # An upstream documentation link.
            rel = PurePosixPath(name)
            need(name and not rel.is_absolute() and ".." not in rel.parts and "\\" not in name and ":" not in name
                 and not stat.S_ISLNK(item.external_attr >> 16), "Unexpected archive entry " + name)
            leaf = target.joinpath(*rel.parts)
            need(leaf.resolve().is_relative_to(target), "Check extraction path")
            leaf.parent.mkdir(exist_ok=True, parents=True)
            with z.open(item) as src, leaf.open("xb") as dst:
                shutil.copyfileobj(src, dst, 1 << 20)
            count += 1
        need(count, "Empty archive " + source.name)
        print("Extracted", source.name, count, flush=True)


def environment():
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_", "MATHLIB_"))}
    env["LEAN_NUM_THREADS"] = env["RAYON_NUM_THREADS"] = "1"
    return env


def prepare(work, archives, pins, items):
    lean = work / "compiler"
    archive = work / "archive"
    math = work / "mathlib"
    deps = math / ".lake/packages"
    extract(archives / "lean.zip", lean)
    extract(archives / "leantar.zip", archive)
    extract(archives / "mathlib.zip", math)
    for p in pins["packages"]:
        name = p["name"]
        if name != "mathlib":
            extract(archives / (name + ".zip"), deps / name)
    exe = archive / "leantar.exe"
    require(exe, "a623f68963b36b1c33ebe1c4fa0f73f4103f3282b940320a9c1d1b543744c3d2")
    paths = [str(archives / "lt" / k) for _, k, _ in items]
    env = environment()
    env["PATH"] = str(lean / "bin") + os.pathsep + env["PATH"]
    subprocess.run([exe, "--jobs", "1", "-x", "-j", "-"], cwd=math, env=env, check=True,
                   input=json.dumps(paths).encode("utf-8"))
    return lean / "bin/lean.exe", math, deps


def trace(path, key, modules, index, replay, profiles):
    """Check graph reachability and recompute every axiom set in both directions."""
    _, _, _, _, tests, _, _, distinct, total, _ = SPECS[key]
    kinds = {"def", "theorem", "axiom", "opaque", "quotient", "inductive", "constructor", "recursor"}
    labels, owners, tags, edges = [], [], [], []
    with path.open(encoding="utf-8") as src:
        need(next(src).rstrip("\n") == "id\tname\tmodule\tkind\tdependencies", "Proof graph header")
        for line in src:
            i, encoded, mod, tag, neighbours = line.rstrip("\n").split("\t")
            name = json.loads(encoded)
            need(str(len(edges)) == i and isinstance(name, str) and name and mod and tag in kinds,
                 "Invalid proof graph vertex")
            labels.append(name)
            owners.append(mod)
            tags.append(tag)
            edges.append(tuple(set(map(int, neighbours.split()))))
    need(len(edges) == total, "Kernel count differs from proof graph")
    roots = {i for i, mod in enumerate(owners) if mod in modules}
    need(len(roots) == distinct, "Unexpected number of project roots")
    axioms = [i for i, tag in enumerate(tags) if tag == "axiom"]
    need(len(axioms) == len(AXIOMS) and {labels[i] for i in axioms} == set(AXIOMS)
         and all(owners[i].split(".")[0] == "Init" for i in axioms), "Unexpected axiom in closure")
    reverse = [[] for _ in edges]
    for i, row in enumerate(edges):
        for j in row:
            need(0 <= j < total, "Unresolved edge")
            reverse[j].append(i)

    def visit(initial, adj):
        seen = set(initial)
        stack = list(seen)
        while stack:
            for j in adj[stack.pop()]:
                if j not in seen:
                    seen.add(j)
                    stack.append(j)
        return seen

    need(len(visit(roots, edges)) == total, "Extraneous declarations")
    by_axiom = {labels[i]: visit([i], reverse) for i in axioms}
    # Independent forward propagation of a three-bit mask along the dependency lists.
    # Work to a fixed point, including the edges of mutually inductive declarations.
    masks = [0] * total
    for i in axioms:
        masks[i] = 1 << AXIOMS.index(labels[i])
    pending = set(range(total))
    while pending:
        again = set()
        for i in pending:
            value = masks[i]
            for j in edges[i]:
                value |= masks[j]
                if value == 7:
                    break
            if value != masks[i]:
                masks[i] = value
                again.update(reverse[i])
        pending = again
    for i in range(total):
        check = sum(1 << j for j, a in enumerate(AXIOMS) if i in by_axiom[a])
        need(masks[i] == check, "Inconsistent closure at " + labels[i])
    checks = re.findall(r"^Checked (\S+) with (\d+) dependencies including \[(.*)\]\.\n"
                        r"  Required \[(.*)\]\n  Excluded \[(.*)\]$", replay, re.M)
    need(len(checks) == len({row[0] for row in checks}) == tests, "Incomplete proof paths")
    wanted = set(index) | {c[0] for c in checks}
    found = {}
    for i in roots:
        name = labels[i]
        if name in wanted:
            need(name not in found, "Ambiguous named root " + name)
            found[name] = i
    need(set(found) == wanted, "Missing named root")
    records = ["name\tmodule\tkind\tdirect\t" + "\t".join(AXIOMS)]
    for name in sorted(index):
        mod, kind = index[name]
        i = found[name]
        need(owners[i] == mod and tags[i] == kind, "Unexpected module or declaration kind for " + name)
        uses = [str(int(i in by_axiom[a])) for a in AXIOMS]
        records.append("\t".join([name, mod, tags[i], str(len(edges[i])), *uses]))
        if name in profiles:
            need({a for a in AXIOMS if i in by_axiom[a]} == profiles[name], "Printed axiom mismatch for " + name)
    for name, count, uses, required, excluded in checks:
        i = found[name]
        seen = visit([i], edges)
        names = {labels[j] for j in seen}
        need(len(seen) == int(count), "Dependency count for " + name)
        need({a for a in AXIOMS if i in by_axiom[a]} == {labels[j] for j in axioms if j in seen}
             == set(filter(None, uses.split(", "))), "Axiom mismatch for " + name)
        need(set(filter(None, required.split(", "))) <= names
             and not names.intersection(filter(None, excluded.split(", "))), "Proof path for " + name)
    data = ("\n".join(records) + "\n").encode()
    if key == "AB":
        need(digest(data) == "28648d74f3152f42360edb4d8bfacc09962bcb2b8027c8e6b54f21870ced1b32",
             "A and B profile comparison")
    print(f"{key} graph with {total} vertices, {sum(map(len, edges))} edges, {len(roots)} roots and {tests} paths.")
    print(f"Per-name audit {len(index)} rows SHA-256 {digest(data)}", flush=True)
    save(path.parent / "axioms.tsv", data)
    return digest(data)


def statement(mod, text, expected, printed):
    data = ("\n".join(line.rstrip() for line in text.splitlines()).strip() + "\n").encode()
    need(digest(data) == expected[filename(mod, ".txt")], "Mismatched statements in " + mod)
    profiles = {}
    for name, uses in re.findall(r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                                data.decode(), re.M):
        need(name not in profiles, "Duplicate axiom check for " + name)
        used = set(filter(None, uses.split(", ")))
        need(used <= set(AXIOMS), "Unexpected axioms for " + name)
        profiles[name] = used
    need(set(profiles) == printed[mod], "Printed profile inventory for " + mod)
    print("Matched", mod, "statement transcript and", len(profiles), "named profiles.", flush=True)
    return data, profiles


def inspect(key, work, invoke, group, index, profiles):
    _, driver, count, indexed, _, theorems, logical, distinct, total, batches = SPECS[key]
    directory = work / key
    directory.mkdir()
    trace_file = directory / "closure.tsv"
    replay = invoke(HERE, ["--run", driver, "replay", HERE / (key + ".txt"),
                           HERE / (key + ".tsv"), trace_file])
    graph_msg = re.findall(r"^Wrote the (\d+)-node kernel dependency graph to (.+)\.$", replay, re.M)
    need(len(graph_msg) == 1 and graph_msg[0][0] == str(total)
         and Path(graph_msg[0][1]) == trace_file, "Unexpected graph path")
    replay = replay.replace(graph_msg[0][1], "closure.tsv")
    save(directory / "replay.txt", replay.encode())
    for item in (f"Project proof includes {theorems} theorem declarations in {count} modules.",
                 f"Matched {logical} root occurrences to {distinct} distinct names.",
                 "Imported project and support modules match the source inventory.",
                 "All proof boundaries agree.",
                 f"Rechecking {total} declarations including transitive dependencies.",
                 f"Kernel accepted {total-3} entries in {batches} batches. Verified {total} types, bodies and kinds."):
        need(replay.splitlines().count(item) == 1, "Missing replay result " + item)
    need(re.search(fr"^Checked {indexed} indexed declarations, \d+ with stated roles\.$", replay, re.M),
         "Missing or incorrect source index")
    need(set(re.findall(r"^Axiom (\S+) agrees with the pinned Init\.$", replay, re.M)) == set(AXIOMS),
         "Standard axiom check")
    return trace(trace_file, key, group, index, replay, profiles)


def supplements():
    locked = manifest(HERE / "bertrand.lock")
    need(set(locked) == {filename(n) for n in EXTRA}, "Mathlib supplement inventory")
    return locked


def library_layout(libraries, strict, extra):
    """Check all library roots for collisions and verify restored object bytes."""
    hashes = [l.split() for l in (HERE / "objects.lock").read_text("ascii").splitlines()]
    wanted = dict(hashes)
    need(len(hashes) == len(wanted) == 3267, "Library object inventory")
    actual = {}
    for folder in libraries:
        need(not any((folder / m).exists() or (folder / (m + ".olean")).exists()
                     for m in NAMES | {"PrimeNumberTheoremAnd"}), "Module name collision in library")
        if strict and folder.is_dir():
            for leaf in folder.rglob("*.olean"):
                mod = ".".join(leaf.relative_to(folder).with_suffix("").parts)
                need(mod not in actual and leaf == leaf.resolve(), "Unexpected or duplicate object " + mod)
                if mod in wanted:
                    require(leaf, wanted[mod])
                else:
                    need(mod in extra, "Unlisted library object " + mod)
                    require(leaf, extra[mod])
                actual[mod] = leaf
    if strict:
        need(set(actual) == set(wanted) | set(extra), "Incomplete library objects")
        print("Verified", len(actual), "library object hashes.", flush=True)


def check_supplement(data, libraries):
    need(set(data) == set(EXTRA), "Bertrand dependencies")
    seen = set(libraries)
    for name in EXTRA:
        need(name not in seen, "Unexpected overlap with archived objects")
        code = re.sub(r"/-.*?-/|--[^\n]*", "", data[name].decode("utf-8-sig"), flags=re.S)
        for mod in re.findall(r"^import\s+(\S+)", code, re.M):
            need(mod in seen, f"Missing prerequisite {mod} of {name}")
        seen.add(name)


def launch(work, lean, math, deps, pins, items, data, order, groups, index, printed, license_text, strict, preflight):
    lean, math, deps = (p.resolve(strict=True) for p in (lean, math, deps))
    if sys.platform == "win32":
        require(lean, "f59b0c515f65dbf96526279d77fb43152f76bdd77f5fb94f387b75139fafe68c")
    env = environment()
    env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
    need(subprocess.check_output([lean, "--githash"], env=env).decode().strip() == LEAN_REVISION, "Lean commit")
    version = subprocess.check_output([lean, "--version"], env=env, text=True).strip()
    need("version 4.19.0," in version, "Lean version")
    print(version, flush=True)
    require(math / "lake-manifest.json", pins["mathlibManifest"])
    libraries = [math / LIB] + [deps / p["name"] / LIB for p in pins["packages"] if p["name"] != "mathlib"]
    additional = {}
    library_layout(libraries, strict, additional)
    for path, h in supplements().items():
        require(math / path, h)
    check_supplement({m: (math / filename(m)).read_bytes() for m in EXTRA}, {m for m, _, _ in items})
    direct = {imp for imports in order.values() for imp in imports if imp not in data}
    for mod in sorted(direct | set(EXTRA)):
        rel = filename(mod, ".olean")
        count = sum((lib / rel).is_file() for lib in libraries)
        need(count == (0 if strict and mod in EXTRA else 1), "Missing or duplicate import " + mod)
    print("Verified", len(direct), "direct library imports.", flush=True)
    if preflight:
        print("Verified compiler and dependency layout. No proof build or replay.")
        return
    start = time.monotonic()
    out, ext = work / "objects", work / "pnt"
    out.mkdir()
    ext.mkdir()
    save(ext / "LICENSE", license_text)
    need(all(os.pathsep not in str(p) for p in [out, *libraries]), "Search path separator in input path")
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *libraries]))

    def invoke(base, flags):
        cmd = [lean, "-j1", "--trust=0", "-DwarningAsError=true", *flags]
        text = subprocess.check_output(cmd, cwd=base, env=env, stdin=subprocess.DEVNULL,
                                       stderr=subprocess.STDOUT).decode("utf-8").replace("\r\n", "\n")
        need(not re.search(r"PANIC|error:|uncaught exception|declaration uses 'sorry'", text), "Lean diagnostic")
        return text

    if strict:
        # Keep Mathlib's namespace in the same newly restored library directory.
        for mod in EXTRA:
            rel = filename(mod)
            obj = libraries[0] / filename(mod, ".olean")
            need(not obj.exists(), "Duplicate supplement")
            obj.parent.mkdir(exist_ok=True, parents=True)
            print("Building", mod, flush=True)
            invoke(math, ["-o", obj, rel])
            additional[mod] = digest(obj.read_bytes())
    expected = manifest(HERE / "statements.sha256")
    profiles, objects = {}, {}
    for i, mod in enumerate(order, 1):
        external = mod.startswith("PrimeNumberTheoremAnd.")
        base = ext if external else HERE
        path = Path(filename(mod))
        raw = data[mod]
        if external:
            save(base / path, raw)
        obj = out / path.with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        need(not obj.exists(), "Duplicate object " + mod)
        h = digest(raw)
        require(base / path, h)
        print(f"[{i:3}/{len(order)}] {mod} {h}", flush=True)
        flags = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-Dpp.unicode.fun=true",
                 "-Dpp.proofs.withType=false"] if external else []
        report = invoke(base, [*flags, "-o", obj, path])
        require(base / path, h)
        need(obj.is_file(), "Missing object " + mod)
        objects[mod] = digest(obj.read_bytes())
        if mod in REPORTS:
            text, named = statement(mod, report, expected, printed)
            save(work / "statements" / filename(mod, ".txt"), text)
            need(not profiles.keys() & named.keys(), "Duplicate named profile")
            profiles.update(named)
        elif report.strip():
            print(report, end="", flush=True)

    def verify_objects():
        need({p.relative_to(out).as_posix() for p in out.rglob("*.olean")} ==
             {filename(m, ".olean") for m in order} and len(objects) == PROJECT + EXTERNAL, "Object inventory")
        for mod, h in sorted(objects.items()):
            require(out / filename(mod, ".olean"), h)
        for mod, raw in data.items():
            require((ext if mod.startswith("PrimeNumberTheoremAnd.") else HERE) / filename(mod), digest(raw))
        local()

    verify_objects()
    save(work / "objects.sha256", "".join(f"{h}  {filename(m, '.olean')}\n"
                                         for m, h in sorted(objects.items())).encode("ascii"))
    need(len(profiles) == sum(REPORTS.values()), "Printed profile count")
    result = {}
    for key in SPECS:
        print("Full kernel replay", key, flush=True)
        result[key] = inspect(key, work, invoke, groups[key], index[key], profiles)
    verify_objects()
    require(math / "lake-manifest.json", pins["mathlibManifest"])
    library_layout(libraries, strict, additional)
    for path, h in supplements().items():
        require(math / path, h)
    result = {"inputs": INPUTS, "driver": digest((HERE / "rebuild.py").read_bytes()),
              "lean": LEAN_REVISION, "lean_binary": digest(lean.read_bytes()), "archive_route": strict,
              "profile_digests": result, "compiler": version, "modules": len(order)}
    save(work / "verified.json", (json.dumps(result, indent=2, sort_keys=True) + "\n").encode())
    print("Both proof closures verified in %.1f seconds." % (time.monotonic() - start), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archives", type=Path, help="directory with the pinned Windows archives and pnt.zip")
    parser.add_argument("--out", type=Path, help="new directory outside the sources")
    parser.add_argument("--lean", type=Path, help="Lean 4.19.0 executable")
    parser.add_argument("--mathlib", type=Path, help="built Mathlib directory")
    parser.add_argument("--packages", type=Path, help="alternative to the Mathlib .lake/packages directory")
    parser.add_argument("--pnt", type=Path, help="path to the pinned PrimeNumberTheoremAnd archive")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check-only", action="store_true", help="check the inputs without running Lean")
    mode.add_argument("--prepare-only", action="store_true", help="also restore or check the compiler and libraries")
    args = parser.parse_args()
    if args.archives:
        if args.lean or args.mathlib or args.packages or args.pnt:
            parser.error("Choose either --archives or the individual input paths")
        if sys.platform != "win32" and not args.check_only:
            parser.error("Use individual input paths outside Windows")
    elif not args.pnt or (not args.check_only and not (args.lean and args.mathlib)):
        parser.error("Use --archives or specify --pnt, --lean and --mathlib")
    data = local()
    tools = runpy.run_path(str(HERE / "archives.py"))
    pins, items = tools["pins"]()
    imported = {m for m, k, h in items}
    need(len(imported) == 3267, "Library size")
    if args.archives:
        base = args.archives.resolve(strict=True)
        tools["verify"](base)
        archive = base / "pnt.zip"
        with zipfile.ZipFile(base / "mathlib.zip") as z:
            extra = {}
            for rel, h in supplements().items():
                entries = [p for p in z.namelist() if p.endswith("/" + rel)]
                need(len(entries) == 1, "Missing or duplicate Mathlib source " + rel)
                value = z.read(entries[0])
                need(digest(value) == h, "Mathlib supplement hash for " + rel)
                extra[rel[:-5].replace("/", ".")] = value
        check_supplement(extra, imported)
    else:
        archive = args.pnt.resolve(strict=True)
    public, license_text = pnt(archive, tools)
    data.update(public)
    order, groups = graph(data, imported | set(EXTRA))
    index, printed = indices(data, groups)
    print("Input list", INPUTS, flush=True)
    print("Checked", PROJECT, "project and", EXTERNAL, "external sources and",
          sum(len(t) for t in index.values()), "indexed declarations.", flush=True)
    if args.check_only:
        print("Input check only. No project build or replay.")
        return
    if args.out is None:
        parser.error("Supply --out pointing to a new directory outside the source tree")
    work = args.out.resolve()
    need(work.parent.is_dir() and not work.exists() and not work.is_relative_to(HERE.parent),
         "Choose a new output directory outside the paper with an existing parent")
    if args.archives:
        need(not work.is_relative_to(base) and shutil.disk_usage(work.parent).free >= (9 << 30),
             "Allow 9 GiB outside the archives")
    work.mkdir()
    if args.archives:
        lean, math, packages = prepare(work, base, pins, items)
    else:
        lean, math = args.lean, args.mathlib
        packages = args.packages or math / ".lake/packages"
    launch(work, lean, math, packages, pins, items, data, order, groups, index, printed,
           license_text, bool(args.archives), args.prepare_only)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as e:
        if e.output:
            print(e.output.decode("utf-8", "replace"), file=sys.stderr)
        raise
