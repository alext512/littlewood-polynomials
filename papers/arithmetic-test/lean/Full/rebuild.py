"""Build the Lean proof of An arithmetic test for Littlewood orders and replay its logical closure offline."""
from __future__ import annotations

import argparse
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
import tempfile
import time
import zipfile


HERE = Path(__file__).resolve().parent
INPUTS = "c790ccadbd09b11f44291daff5dc65b52c75c2c68b3ff8cb6dc32b65c656b030"
PROJECT = 505
EXTERNAL = 10
BOUNDARIES = 72
PROFILES = 97
INDEXED = 3324
REFERENCES = 691
LEAN_REVISION = "6caaee842e9495688c1567e78c0e68dbb96942aa"
LIB = ".lake/build/lib/lean"
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
NAMES = {"Arithmetic", "Audit", "Biased", "Symmetry", "Obstruction", "Margin", "Residues"}
FORBIDDEN = (r"\b(?:sorry|sorryAx|admit|native_decide|axiom|unsafe|partial|implemented_by|extern|"
             r"run_cmd|run_tac|of_decide_true|ofReduceBool|ofReduceNat|implementedBy|elab|macro|opaque|"
             r"initialize|builtin_initialize)\b|#eval|\bIO\.")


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


def local():
    require(HERE / "inputs.sha256", INPUTS)
    pins = manifest(HERE / "inputs.sha256")
    sources = {p.relative_to(HERE).as_posix() for p in HERE.rglob("*.lean")}
    fixed = {"lean-toolchain", "pins.json", "pnt.lock", "mathlib.lock", "archives.py", "statements.tsv"}
    need(sources | fixed == set(pins), "Unexpected input inventory")
    for f, h in pins.items():
        p = HERE / f
        need(p.resolve() == p, "Check the source path")
        require(p, h)
    need((HERE / "lean-toolchain").read_text("utf-8").strip() == "leanprover/lean4:v4.19.0", "Compiler pin")
    sources.remove("Replay.lean")
    need(len(sources) == PROJECT and "Audit.lean" in sources, "Check the project sources")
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
        need(not re.search(FORBIDDEN, code), "Check the proof source " + name)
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
    visit("Audit")
    need(set(data) == set(used), "The audit must include every source")
    return used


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

def trace_profiles(path, total, modules, replay):
    """Check all submitted roots, then independently trace each named dependency test."""
    ids = ("propext", "Classical.choice", "Quot.sound")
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
    axioms = [i for i, tag in enumerate(tags) if tag == "axiom"]
    need(len(axioms) == len(ids) and {labels[i] for i in axioms} == set(ids)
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
    entries = {}
    for row in (HERE / "statements.tsv").read_text("utf-8").splitlines()[1:]:
        name, mod, kind, _, _ = row.split("\t")
        need(name not in entries and mod in modules, "Duplicate or missing index entry")
        entries[name] = mod, kind
    need(len(entries) == INDEXED, "Index size")
    checks = re.findall(r"^Checked (\S+) with (\d+) dependencies including \[(.*)\]\.\n"
                        r"  Required \[(.*)\]\n  Excluded \[(.*)\]$", replay, re.M)
    need(len(checks) == BOUNDARIES, "Incomplete proof paths")
    wanted = set(entries) | {c[0] for c in checks}
    found = {}
    for i in roots:
        name = labels[i]
        if name in wanted:
            need(name not in found, "Ambiguous named root " + name)
            found[name] = i
    need(set(found) == wanted, "Missing named root")
    records = ["name\tmodule\tkind\tdirect\t" + "\t".join(ids)]
    for name in sorted(entries):
        mod, kind = entries[name]
        i = found[name]
        need(owners[i] == mod and (kind not in ("theorem", "lemma") or tags[i] == "theorem"),
             "Unexpected module or declaration kind for " + name)
        uses = [str(int(i in by_axiom[a])) for a in ids]
        records.append("\t".join([name, mod, tags[i], str(len(edges[i])), *uses]))
    for name, count, uses, required, excluded in checks:
        i = found[name]
        seen = visit([i], edges)
        names = {labels[j] for j in seen}
        need(len(seen) == int(count), "Dependency count for " + name)
        need({a for a in ids if i in by_axiom[a]} == {labels[j] for j in axioms if j in seen}
             == set(filter(None, uses.split(", "))), "Axiom mismatch for " + name)
        need(set(filter(None, required.split(", "))) <= names
             and not names.intersection(filter(None, excluded.split(", "))), "Proof path for " + name)
    data = ("\n".join(records) + "\n").encode()
    print(f"Checked {total} graph vertices, {sum(map(len, edges))} edges, {len(roots)} roots and {len(checks)} paths.")
    print(f"Per-name audit {len(entries)} rows SHA-256 {digest(data)}", flush=True)
    return data


def run(work, compiler, mathlib, packages, pins, items, data, order, license_text, prepare_only, audit_dir):
    lean = compiler.resolve(strict=True)
    math = mathlib.resolve(strict=True)
    deps = packages.resolve(strict=True)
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
    for folder in libraries:
        need(not any((folder / m).exists() or (folder / (m + ".olean")).exists()
                     for m in NAMES | {"PrimeNumberTheoremAnd"}), "Module name collision in library")
    direct = {imp for imports in order.values() for imp in imports if imp not in data}
    for mod in sorted(direct):
        rel = mod.replace(".", "/") + ".olean"
        need(sum((lib / rel).is_file() for lib in libraries) == 1, "Missing or duplicate import " + mod)
    print("Verified", len(direct), "direct library imports.", flush=True)
    if prepare_only:
        print("Verified dependency layout only. No project build or replay.")
        return
    start = time.monotonic()
    out, ext = work / "obj", work / "pnt"
    out.mkdir()
    ext.mkdir()
    (ext / "LICENSE").write_bytes(license_text)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *libraries]))
    def invoke(base, flags):
        cmd = [lean, "-j1", "--trust=0", "-DwarningAsError=true", *flags]
        text = subprocess.check_output(cmd, cwd=base, env=env, stdin=subprocess.DEVNULL,
                                       stderr=subprocess.STDOUT).decode("utf-8").replace("\r\n", "\n")
        if flags[0] == "--run":
            # Use a portable filename in the transcript. Check the original path before shortening it.
            msg = re.findall(r"^Wrote the (\d+)-node kernel dependency graph to (.+)\.$", text, re.M)
            need(len(msg) == 1 and Path(msg[0][1]) == flags[-1], "Unexpected graph path")
            text = text.replace(msg[0][1], "closure.tsv")
        if text:
            print(text, end="" if text.endswith("\n") else "\n", flush=True)
        need(not re.search(r"PANIC|error:|uncaught exception|declaration uses 'sorry'", text), "Lean diagnostic")
        return text
    audited = set()
    for mod, deps_used in order.items():
        external = mod.startswith("PrimeNumberTheoremAnd.")
        base = ext if external else HERE
        path = Path(mod.replace(".", "/") + ".lean")
        raw = data[mod]
        if external:
            (base / path).parent.mkdir(exist_ok=True, parents=True)
            with (base / path).open("xb") as f:
                f.write(raw)
        obj = out / path.with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        need(not obj.exists(), "Duplicate object " + mod)
        h = digest(raw)
        require(base / path, h)
        print(mod, h, " ".join(deps_used), flush=True)
        flags = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-Dpp.unicode.fun=true",
                 "-Dpp.proofs.withType=false"] if external else []
        report = invoke(base, [*flags, "-o", obj, path])
        require(base / path, h)
        need(obj.is_file(), "Missing object " + mod)
        expected = re.findall(r"^#print axioms ([\w.\x27]+)\s*$", raw.decode(), re.M)
        got = []
        for decl, used in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", report, re.M):
            need(set(used.split(", ")) <= AXIOMS, "Unexpected axioms for " + decl)
            got.append(decl)
        got.extend(re.findall(r"^'([^']+)' does not depend on any axioms$", report, re.M))
        need(sorted(got) == sorted(expected) and len(got) == len(set(got)) and not audited.intersection(got),
             "Axiom profile count or name in " + mod)
        audited.update(got)
    need(len(list(out.rglob("*.olean"))) == len(order) == PROJECT + EXTERNAL, "Object count")
    need(len(audited) == PROFILES, "Check the number of printed profiles")
    print(len(order), "modules and", len(audited), "named axiom checks.", flush=True)
    local()
    modules = work / "modules.txt"
    wanted = "".join(name + "\n" for name in sorted(order)).encode("utf-8")
    with modules.open("xb") as file:
        file.write(wanted)
    require(modules, digest(wanted))
    trace = work / "closure.tsv"
    need(not trace.exists(), "Use a fresh graph")
    replay = invoke(HERE, ["--run", "Replay.lean", "replay", modules, HERE / "statements.tsv", trace])
    need(replay.splitlines().count(f"Checked {INDEXED} indexed declarations, {REFERENCES} distinct V1 references.") == 1,
         "Declaration locator")
    need("Index only." not in replay, "Replay required")
    require(modules, digest(wanted))
    need(replay.splitlines().count("Imported project and support modules match the source inventory.") == 1,
         "Module inventory comparison")
    need(replay.splitlines().count("All proof boundaries agree.") == 1, "Named dependency checks")
    need("Inspection only." not in replay, "Replay required")
    need(re.search(fr"Local proof includes \d+ theorem declarations in {len(order)} modules\.", replay),
         "Unexpected module count during replay")
    boundaries = re.findall(r"^Checked (\S+) with \d+ dependencies including \[.*\]\.$", replay, re.M)
    need(len(boundaries) == len(set(boundaries)) == BOUNDARIES
         and {"Arithmetic.theorem_one", "Arithmetic.theorem_two", "Arithmetic.quotient_one",
              "Arithmetic.Grid.manuscript_one", "Arithmetic.ContinuousTime.manuscript_transfer",
              "Arithmetic.ContinuousTime.manuscript_two", "Arithmetic.Examples.coarse_contrast",
              "Arithmetic.Paper.one", "Arithmetic.Paper.two",
              "Arithmetic.Paper.outside", "Arithmetic.Paper.hole_count"} <= set(boundaries), "Dependency checks")
    need(set(re.findall(r"^Axiom (\S+) agrees with the pinned Init\.$", replay, re.M)) == AXIOMS,
         "Standard axiom check")
    count = re.findall(r"^Rechecking (\d+) declarations including transitive dependencies\.$", replay, re.M)
    result = re.findall(r"^Kernel accepted (\d+) entries in \d+ batches\. Verified (\d+) types, bodies and kinds\.$", replay, re.M)
    need(len(result) == len(count) == 1 and int(result[0][0])+3 == int(result[0][1]) == int(count[0]),
         "Kernel replay summary")
    need(f"Wrote the {count[0]}-node kernel dependency graph to closure.tsv." in replay.splitlines(),
         "Graph count")
    profiles = trace_profiles(trace, int(count[0]), set(order), replay)
    if audit_dir is not None:
        audit_dir.mkdir()
        with (audit_dir / "axioms.tsv").open("xb") as f:
            f.write(profiles)
        with (audit_dir / "closure.tsv").open("xb") as f, trace.open("rb") as src:
            shutil.copyfileobj(src, f)
    local()
    require(math / "lake-manifest.json", pins["mathlibManifest"])
    print("Rehashed all inputs. Verification passed in %.1f seconds." % (time.monotonic()-start), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archives", type=Path, help="directory with the pinned Windows archives and pnt.zip")
    parser.add_argument("--scratch", type=Path, help="existing temporary directory outside the sources")
    parser.add_argument("--lean", type=Path, help="Lean 4.19.0 executable")
    parser.add_argument("--mathlib", type=Path, help="built Mathlib directory")
    parser.add_argument("--packages", type=Path, help="alternative to the Mathlib .lake/packages directory")
    parser.add_argument("--pnt", type=Path, help="path to the pinned PrimeNumberTheoremAnd archive")
    parser.add_argument("--audit-dir", type=Path, help="new directory outside the sources for closure.tsv and axioms.tsv")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check-only", action="store_true", help="check the inputs without running Lean")
    mode.add_argument("--prepare-only", action="store_true", help="also check the compiler and library layout")
    args = parser.parse_args()
    if args.audit_dir is not None:
        args.audit_dir = args.audit_dir.resolve()
        need(not args.check_only and not args.prepare_only, "Only a full replay exports audit files")
        need(not args.audit_dir.exists() and args.audit_dir.parent.is_dir()
             and not args.audit_dir.is_relative_to(HERE), "Choose a new directory outside the sources")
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
    if args.archives:
        base = args.archives.resolve(strict=True)
        tools["verify"](base)
        archive = base / "pnt.zip"
    else:
        archive = args.pnt.resolve(strict=True)
    public, license_text = pnt(archive, tools)
    data.update(public)
    order = graph(data, {m for m, k, h in items})
    print("Input list", INPUTS, flush=True)
    print("Checked", PROJECT, "project and", EXTERNAL, "external sources.", flush=True)
    if args.check_only:
        print("Input check only. No project build or replay.")
        return
    scratch = (args.scratch or Path(tempfile.gettempdir())).resolve(strict=True)
    need(scratch.is_dir() and not scratch.is_relative_to(HERE), "Choose scratch space outside the proof sources")
    if args.archives:
        need(shutil.disk_usage(scratch).free >= (7 << 30), "Allow at least 7 GiB of free scratch space")
    with tempfile.TemporaryDirectory(prefix="arith-", dir=scratch) as fresh:
        work = Path(fresh).resolve(strict=True)
        need(work.parent == scratch and not HERE.is_relative_to(work), "Unexpected scratch path")
        if args.archives:
            lean, math, packages = prepare(work, base, pins, items)
        else:
            lean, math = args.lean, args.mathlib
            packages = args.packages or math / ".lake/packages"
        run(work, lean, math, packages, pins, items, data, order, license_text, args.prepare_only, args.audit_dir)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as e:
        if e.output:
            print(e.output.decode("utf-8", "replace"), file=sys.stderr)
        raise
