"""List or verify public dependency files. Only --download uses the network."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import tempfile
from urllib.request import urlopen
import zipfile

HERE = Path(__file__).resolve().parent
PINS = "118c7d77ca912735de177d667c2359262cfe9963daff1a626d6d3efaf902521e"
LIBRARY = "5751c4c5fb1445dfe5e502fda71cd98cb06195a0fd5c5d7699048a626ea32906"
PNT = "426b540a86d5b4a103cec5528e68168ea172da66"
PNT_SHA = "698c9fe82129395ee84cf3831dbdaf4d64a9ad41cf7d2d72a4a07f85c12df0cd"


def need(ok, explanation):
    if not ok:
        raise ValueError(explanation)


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def require(path, value):
    need(path.is_file() and sha(path) == value.lower(), "Digest mismatch for " + path.name)


def pins():
    require(HERE / "pins.json", PINS)
    p = json.loads((HERE / "pins.json").read_bytes())
    require(HERE / "mathlib.lock", LIBRARY)
    items = [line.split() for line in (HERE / "mathlib.lock").read_text("utf-8").splitlines()]
    need(len(items) == len({row[0] for row in items}) == len({row[1] for row in items}), "Library inventory")
    for mod, key, h in items:
        need(re.fullmatch(r"[a-zA-Z0-9_.']+", mod) and re.fullmatch(r"[0-9a-f]{16}\.ltar", key)
             and re.fullmatch(r"[0-9a-f]{64}", h), "Invalid library entry")
    return p, items


def inventory(cache):
    p, items = pins()
    links = {
        "lean.zip": "https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-windows.zip",
        "leantar.zip": "https://github.com/digama0/leangz/releases/download/v0.1.15/leantar-v0.1.15-x86_64-pc-windows-msvc.zip",
        "mathlib.zip": "https://codeload.github.com/leanprover-community/mathlib4/zip/refs/tags/v4.19.0",
    }
    commits = {}
    for pkg in p["packages"]:
        name = pkg["name"] + ".zip"
        repo = pkg["url"].removeprefix("https://github.com/").removesuffix(".git")
        rev = pkg["rev"]
        need(re.fullmatch(r"[\w.-]+/[\w.-]+", repo) and re.fullmatch(r"\w+\.zip", name)
             and re.fullmatch(r"[\da-f]{40}", rev), "Source origin")
        commits[name] = rev
        if name != "mathlib.zip":
            links[name] = f"https://codeload.github.com/{repo}/zip/{rev}"
    need(links.keys() == p["archive"].keys(), "Archive inventory")
    if cache:
        for name, url in links.items():
            yield name, url, p["archive"][name].lower(), commits.get(name)
    yield "pnt.zip", "https://codeload.github.com/AlexKontorovich/PrimeNumberTheoremAnd/zip/" + PNT, PNT_SHA, PNT
    if cache:
        for _, name, h in items:
            yield "lt/" + name, "https://lakecache.blob.core.windows.net/mathlib4/f/" + name, h, None


def verify(base, download=False, cache=True):
    count = 0
    for name, url, wanted, commit in inventory(cache):
        target = base / name
        need(target.resolve().is_relative_to(base), "Check the archive directory")
        if not target.exists() and download:
            target.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
                candidate = Path(tmp) / "download"
                with urlopen(url, timeout=90) as r, candidate.open("xb") as f:
                    need(r.geturl().startswith("https://"), "Use HTTPS")
                    shutil.copyfileobj(r, f, 1 << 20)
                require(candidate, wanted)
                with candidate.open("rb") as r, target.open("xb") as f:
                    shutil.copyfileobj(r, f, 1 << 20)
        require(target, wanted)
        if commit is not None:
            with zipfile.ZipFile(target) as z:
                need(z.comment.decode("ascii") == commit, "Revision mismatch for " + name)
        count += 1
        if download and (count % 100 == 0 or name.endswith(".zip")):
            print("Checked", count, "files", flush=True)
    print("Verified", count, "external files.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--list", action="store_true")
    mode.add_argument("--check", type=Path)
    mode.add_argument("--download", type=Path)
    parser.add_argument("--pnt-only", action="store_true", help="use with an existing Lean installation")
    args = parser.parse_args()
    if args.list:
        for name, url, h, _ in inventory(not args.pnt_only):
            print(h, name, url)
    else:
        folder = (args.download or args.check).resolve()
        need(not folder.is_relative_to(HERE.parent), "Keep downloaded archives outside the proof package")
        verify(folder, args.download is not None, not args.pnt_only)


if __name__ == "__main__":
    main()
