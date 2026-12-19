"""Offline Paper III finite verification under Lean 4.19.0. Requires built Mathlib."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import zipfile


HERE = Path(__file__).resolve().parent
SOURCES = """
Obstruction/Moments
Obstruction/Expansion
Obstruction/Cyclic
Obstruction/Reduction
Obstruction/Fold
Obstruction/Residues
Obstruction/Interval
Obstruction/Block
Obstruction/Shift
Obstruction/Pairs
Obstruction/Search
Obstruction/Computation
Obstruction/Enumeration
Obstruction/Profiles
Obstruction/Vector
Obstruction/Patterns
Obstruction/Scale
Obstruction/Translate
Obstruction/Bound
Obstruction/Obstruction
Biased/Model
Biased/Product
Biased/Angles
Biased/Orthogonal
Biased/Inversion
Biased/Oscillator
Biased/Rotation
Biased/Taylor
Biased/Chord
Biased/Shift
Biased/Decay
Biased/Cone
Biased/Small
Biased/Arc
Biased/Matched
Biased/Average
Biased/Lower
Biased/Criterion
Symmetry/Shift
Symmetry/Budget
Symmetry/Size
Symmetry/Vandermonde
Symmetry/Stencil
Symmetry/Sampling
Symmetry/Strides
Symmetry/Local
Symmetry/Extension
Symmetry/Period
Symmetry/LargeStep
Symmetry/Power29
Symmetry/Descent
Symmetry/Split
Symmetry/Scales
Symmetry/Collapse
Symmetry/Wide
Symmetry/Margins
Symmetry/Mode
Symmetry/Box
Symmetry/Pattern
Symmetry/Ramification
Symmetry/CyclicLift
Symmetry/Parity
Symmetry/Dyadic
Symmetry/Explicit
Symmetry/OddLift
Symmetry/ShortLift
Symmetry/Pairing
Symmetry/Base
Symmetry/Orbit
Symmetry/Lengths
Symmetry/Powers
Symmetry/Frame
Symmetry/ProfileCount
Symmetry/Frequency
Symmetry/Energy
Symmetry/Test
Symmetry/Conclusion
Symmetry/Polynomial
Symmetry/Partition
Symmetry/Original
Symmetry/Density
Symmetry/Audit
""".split()
EXTRA = ["lean-toolchain", "pins.json", "Replay.lean", "verify.py"]
PINNED = {x + ".lean" for x in SOURCES} | set(EXTRA)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digest(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def manifest(path: Path) -> dict[str, str]:
    result = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9_./-]+)", line)
        if not m or m[2] in result or m[2].startswith("/") or ".." in m[2]:
            raise RuntimeError(f"Bad digest record in {path.name}")
        result[m[2]] = m[1]
    return result


def require(path: Path, expected: str) -> None:
    if digest(path) != expected.lower():
        raise RuntimeError(f"Digest mismatch {path}")


def sources() -> str:
    pins = manifest(HERE / "inputs.sha256")
    if set(pins) != PINNED:
        raise RuntimeError(f"Expected certificate inventory differs: {sorted(set(pins) ^ PINNED)}")
    for name, h in pins.items():
        p = HERE / name
        require(p, h)
        if p.suffix == ".lean" and p.name != "Replay.lean":
            body = p.read_text(encoding="utf-8")
            if re.search(r"\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|partial|implemented_by|extern)\b", body):
                raise RuntimeError(f"Disallowed token in {name}")
    return digest(HERE / "inputs.sha256")


def check_archives(folder: Path, pins: dict) -> None:
    revisions = {m["name"] + ".zip": m["rev"] for m in pins["packages"]}
    for name, sha in pins["archive"].items():
        require(folder / name, sha)
        if name in revisions:
            with zipfile.ZipFile(folder / name) as z:
                if z.comment.decode("ascii") != revisions[name]:
                    raise RuntimeError("Unexpected revision " + name)
    print("Verified original archive digests and revision tags", len(pins["archive"]), flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True, help="Pinned Mathlib project")
    parser.add_argument("--packages", type=Path, help="Default is MATHLIB/.lake/packages")
    parser.add_argument("--archives", type=Path, help="Optional original Windows cache ZIPs")
    parser.add_argument("--scratch", type=Path, help="Existing writable directory for temporary objects")
    args = parser.parse_args()
    math = args.mathlib.resolve(strict=True)
    deps = (args.packages or math / ".lake/packages").resolve(strict=True)
    scratch = (args.scratch or Path(tempfile.gettempdir())).resolve(strict=True)
    source_hash = sources()
    pins = json.loads((HERE / "pins.json").read_text(encoding="utf-8"))
    require(math / "lake-manifest.json", pins["mathlibManifest"])
    packages = json.loads((math / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    if [{k: p[k] for k in ("name", "url", "rev")} for p in packages] != pins["packages"][1:]:
        raise RuntimeError("Package resolution changed")
    for source in [HERE, math]:
        if (source / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.19.0":
            raise RuntimeError(f"Unexpected toolchain in {source}")
    if args.archives:
        check_archives(args.archives.resolve(strict=True), pins)
    count = len(SOURCES)
    paths = [math / ".lake/build/lib/lean"] + [
        deps / p["name"] / ".lake/build/lib/lean" for p in packages if p["name"] != "mathlib"]
    for path in paths:
        for name in ["Symmetry","Obstruction","Biased"]:
            if (path / name).exists() or (path / (name + ".olean")).exists():
                raise RuntimeError(f"Shadow module under {path}: {name}")
    print("Paper III finite verification", flush=True)
    print("Checked project verification files", len(PINNED), source_hash, flush=True)
    print("Mathlib revision", pins["packages"][0]["rev"], "additional packages", len(packages), flush=True)
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    for var in ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS"]:
        env.pop(var, None)
    lean = ["lean", "-j1", "--trust=0", "-DwarningAsError=true"]

    def invoke(cmd: list[str], cwd: Path = HERE) -> str:
        parts = []
        with subprocess.Popen(cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              encoding="utf-8") as child:
            for line in child.stdout:
                parts.append(line)
                print(line, end="", flush=True)
            rc = child.wait()
            if rc:
                raise subprocess.CalledProcessError(rc, cmd)
        body = "".join(parts)
        if re.search(r"PANIC|error:|uncaught exception|declaration uses 'sorry'", body):
            raise RuntimeError("Failure diagnostic")
        return body

    ver = invoke(["lean", "--version"])
    if "version 4.19.0," not in ver or pins["commit"] not in ver:
        raise RuntimeError("Lean toolchain mismatch")
    with tempfile.TemporaryDirectory(prefix="proof-", dir=scratch) as fresh:
        tmp = Path(fresh).resolve(strict=True)
        if tmp.parent != scratch or not tmp.name.startswith("proof-"):
            raise RuntimeError("Unexpected scratch directory")
        local = tmp / "project"
        local.mkdir()
        env["LEAN_PATH"] = os.pathsep.join(map(str, [local, *paths]))
        audited = set()
        for module in SOURCES:
            out = local / (module + ".olean")
            out.parent.mkdir(exist_ok=True, parents=True)
            print("Building", module, flush=True)
            response = invoke([*lean, "-o", str(out), module + ".lean"])
            if not out.is_file():
                raise RuntimeError(f"Missing generated object {module}")
            src = (HERE / (module + ".lean")).read_text(encoding="utf-8")
            expected = set(re.findall(r"^#print axioms ([\w.]+)$", src, re.M))
            got = set()
            for decl, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", response):
                if set(axioms.split(", ")) - AXIOMS or decl in audited or decl in got:
                    raise RuntimeError(f"Unexpected axiom profile or duplicate for {decl}")
                got.add(decl)
            for decl in re.findall(r"'([^']+)' does not depend on any axioms", response):
                if decl in audited or decl in got:
                    raise RuntimeError(f"Duplicate axiom profile for {decl}")
                got.add(decl)
            if got != expected:
                raise RuntimeError(f"Audit mismatch in {module}: {sorted(got ^ expected)}")
            audited |= got
        if len(audited) != 490:
            raise RuntimeError("Incorrect number of checks")
        print("Fresh project modules", count, "named axiom checks", len(audited), flush=True)
        replay = invoke([*lean, "--run", "Replay.lean"])
        if replay.count("Checked Symmetry.") != 21:
            raise RuntimeError("Incorrect number of boundary checks")
        if "Kernel accepted " not in replay or "Verified " not in replay:
            raise RuntimeError("Missing replay result")
        if not re.search(fr"Project proof includes \d+ theorem declarations in {count} modules\.", replay):
            raise RuntimeError("Unexpected import count in replay")
        if sources() != source_hash:
            raise RuntimeError("Sources changed during verification")
        require(math / "lake-manifest.json", pins["mathlibManifest"])
    print("Rehashed all verification inputs. Verification passed.", flush=True)


if __name__ == "__main__":
    main()
