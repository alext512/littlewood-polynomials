"""Build the Lean proof of Reflection at the shortest length for Littlewood polynomials and replay its logical closure offline."""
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
INPUTS = "f5cf135a58f6e8d528a85586a02dc1d72dca0daea815881c1db71c2744669dd1"
PROJECT = 667
AUDIT = "Sw.FinalAudit"
BOUNDARIES = 47
PROFILES = 294
LEAN_REVISION = "6caaee842e9495688c1567e78c0e68dbb96942aa"
LIB = ".lake/build/lib/lean"
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
NAMES = {"Sw", "Biased", "Symmetry", "Obstruction", "Rays", "Reflection", "Block14"}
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
    fixed = {"lean-toolchain", "pins.json", "mathlib.lock", "archives.py"}
    need(sources | fixed == set(pins), "Unexpected input inventory")
    for f, h in pins.items():
        p = HERE / f
        need(p.resolve() == p, "Check the source path")
        require(p, h)
    need((HERE / "lean-toolchain").read_text("utf-8").strip() == "leanprover/lean4:v4.19.0", "Compiler pin")
    sources.remove("Replay.lean")
    need(len(sources) == PROJECT and AUDIT.replace(".", "/") + ".lean" in sources, "Check the project sources")
    result = {}
    for f in sorted(sources):
        name = f[:-5].replace("/", ".")
        need(name.split(".")[0] in NAMES and name not in result, "Invalid project module " + name)
        result[name] = (HERE / f).read_bytes()
    return result


def graph(data, libraries):
    used = {}
    active = set()
    def visit(name):
        if name in used:
            return
        need(name in data and name not in active, "Unresolved or circular import " + name)
        active.add(name)
        code = re.sub(r"/-.*?-/|--[^\n]*", "", data[name].decode("utf-8-sig"), flags=re.S)
        # Input.admit is the proved method in Sw/Basis.lean. An admit tactic is disallowed.
        checked = re.sub(r"\bInput\.admit\b", "", code)
        need(not re.search(FORBIDDEN, checked), "Check the proof source " + name)
        deps = re.findall(r"^[ \t]*import[ \t]+([\w.\x27]+)[ \t]*\r?$", code, re.M)
        need(len(deps) == len(re.findall(r"^\s*import\b", code, re.M)), "Check import syntax " + name)
        for dep in deps:
            if dep in libraries:
                continue
            visit(dep)
        active.remove(name)
        used[name] = deps
    visit(AUDIT)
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

def run(work, compiler, mathlib, packages, pins, items, data, order, prepare_only):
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
                     for m in NAMES), "Module name collision in library")
    direct = {imp for imports in order.values() for imp in imports if imp not in data}
    for mod in sorted(direct):
        rel = mod.replace(".", "/") + ".olean"
        need(sum((lib / rel).is_file() for lib in libraries) == 1, "Missing or duplicate import " + mod)
    print("Verified", len(direct), "direct library imports.", flush=True)
    if prepare_only:
        print("Verified dependency layout only. No project build or replay.")
        return
    start = time.monotonic()
    out = work / "obj"
    out.mkdir()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *libraries]))
    def invoke(base, flags):
        cmd = [lean, "-j1", "--trust=0", "-DwarningAsError=true", *flags]
        text = subprocess.check_output(cmd, cwd=base, env=env, stdin=subprocess.DEVNULL,
                                       stderr=subprocess.STDOUT).decode("utf-8").replace("\r\n", "\n")
        if text:
            print(text, end="" if text.endswith("\n") else "\n", flush=True)
        need(not re.search(r"PANIC|error:|uncaught exception|declaration uses 'sorry'", text), "Lean diagnostic")
        return text
    audited = set()
    for mod, deps_used in order.items():
        base = HERE
        path = Path(mod.replace(".", "/") + ".lean")
        raw = data[mod]
        obj = out / path.with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        need(not obj.exists(), "Duplicate object " + mod)
        h = digest(raw)
        require(base / path, h)
        print(mod, h, " ".join(deps_used), flush=True)
        report = invoke(base, ["-o", obj, path])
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
    need(len(list(out.rglob("*.olean"))) == len(order) == PROJECT, "Object count")
    need(len(audited) == PROFILES, "Check the number of printed profiles")
    print(len(order), "modules and", len(audited), "named axiom checks.", flush=True)
    local()
    replay = invoke(HERE, ["--run", "Replay.lean"])
    need(re.search(fr"Local proof includes \d+ theorem declarations in {len(order)} modules\.", replay),
         "Unexpected module count during replay")
    boundaries = re.findall(r"^Checked (\S+) with \d+ dependencies including \[.*\]\.$", replay, re.M)
    need(len(boundaries) == len(set(boundaries)) == BOUNDARIES
         and {"Shortest.Frequency.disproof"} <= set(boundaries), "Dependency checks")
    need(set(re.findall(r"^Axiom (\S+) agrees with the pinned Init\.$", replay, re.M)) == AXIOMS,
         "Standard axiom check")
    count = re.findall(r"^Rechecking (\d+) declarations including transitive dependencies\.$", replay, re.M)
    result = re.findall(r"^Kernel accepted (\d+) entries in \d+ batches\. Verified (\d+) types\.$", replay, re.M)
    need(len(result) == len(count) == 1 and int(result[0][0])+3 == int(result[0][1]) == int(count[0]),
         "Kernel replay summary")
    local()
    require(math / "lake-manifest.json", pins["mathlibManifest"])
    print("Rehashed all inputs. Verification passed in %.1f seconds." % (time.monotonic()-start), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archives", type=Path, help="directory with the pinned Windows archives")
    parser.add_argument("--scratch", type=Path, help="existing temporary directory outside the sources")
    parser.add_argument("--lean", type=Path, help="Lean 4.19.0 executable")
    parser.add_argument("--mathlib", type=Path, help="built Mathlib directory")
    parser.add_argument("--packages", type=Path, help="alternative to the Mathlib .lake/packages directory")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check-only", action="store_true", help="check the inputs without running Lean")
    mode.add_argument("--prepare-only", action="store_true", help="also check the compiler and library layout")
    args = parser.parse_args()
    if args.archives:
        if args.lean or args.mathlib or args.packages:
            parser.error("Choose either --archives or the individual input paths")
        if sys.platform != "win32" and not args.check_only:
            parser.error("Use individual input paths outside Windows")
    elif not args.check_only and not (args.lean and args.mathlib):
        parser.error("Use --archives or specify --lean and --mathlib")
    data = local()
    tools = runpy.run_path(str(HERE / "archives.py"))
    pins, items = tools["pins"]()
    if args.archives:
        base = args.archives.resolve(strict=True)
        tools["verify"](base)
    order = graph(data, {m for m, k, h in items})
    print("Input list", INPUTS, flush=True)
    print("Checked", PROJECT, "project sources.", flush=True)
    if args.check_only:
        print("Input check only. No project build or replay.")
        return
    scratch = (args.scratch or Path(tempfile.gettempdir())).resolve(strict=True)
    need(scratch.is_dir() and not scratch.is_relative_to(HERE), "Choose scratch space outside the proof sources")
    if args.archives:
        need(shutil.disk_usage(scratch).free >= (7 << 30), "Allow at least 7 GiB of free scratch space")
    with tempfile.TemporaryDirectory(prefix="short-", dir=scratch) as fresh:
        work = Path(fresh).resolve(strict=True)
        need(work.parent == scratch and not HERE.is_relative_to(work), "Unexpected scratch path")
        if args.archives:
            lean, math, packages = prepare(work, base, pins, items)
        else:
            lean, math = args.lean, args.mathlib
            packages = args.packages or math / ".lake/packages"
        run(work, lean, math, packages, pins, items, data, order, args.prepare_only)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as e:
        if e.output:
            print(e.output.decode("utf-8", "replace"), file=sys.stderr)
        raise
