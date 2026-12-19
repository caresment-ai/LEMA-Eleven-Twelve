"""Verify the extracted review package. No private GitHub access is required."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
os.environ["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
os.environ.pop("LEAN_PATH", None)
os.environ.pop("LEAN_SRC_PATH", None)


def run(args, cwd, quiet=False):
    p = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    if p.returncode or not quiet:
        print(p.stdout[-7000:], flush=True)
    p.check_returncode()
    return p.stdout


def unpack(dest):
    listed = set()
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        digest, raw = line.split("  ", 1)
        rel = Path(raw)
        if rel.is_absolute() or ".." in rel.parts or rel.as_posix() != raw or raw in listed:
            raise ValueError(raw)
        listed.add(raw)
        data = (ROOT / rel).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError("Changed file " + raw)
        target = dest / rel
        target.parent.mkdir(exist_ok=True, parents=True)
        target.write_bytes(data)
    if listed != {f.relative_to(ROOT).as_posix() for f in ROOT.rglob("*")
                  if f.is_file() and f != ROOT / "SHA256SUMS"}:
        raise ValueError("Use a fresh extraction. Unexpected files in the package.")


def verify(work):
    sys.path.insert(0, str(work))
    from review.reproduce import compare_reports, fetch_pins, negative_controls, require
    proofs = work / "proofs"
    negative_controls()
    tests = run([sys.executable, "-B", "-m", "unittest", "discover", "-s", "tests"], work)
    require("Ran 29 tests in " in tests, "Exact checks")
    require("version 4.30.0," in run(["lean", "--version"], proofs), "Lean version")
    lock = proofs / "lake-manifest.json"
    frozen = lock.read_bytes()
    fetch_pins(proofs)
    imports = sorted({line.split()[1] for folder in [proofs / "Compatibility", work / "edition2/supplement"]
                      for path in folder.glob("*.lean")
                      for line in path.read_text().splitlines() if line.startswith("import Mathlib.")})
    require(imports, "No Mathlib imports found")
    run(["lake", "exe", "cache", "get", *imports], proofs, quiet=True)
    result = run(["lake", "build", "Compatibility"], proofs)
    require(not re.search("^warning: Compatibility/", result, re.M), "Library warning")
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    run([*lean, "../review/Statements.lean"], proofs)
    base = run([sys.executable, "-B", "audit.py"], proofs, quiet=True)
    compare_reports(base, work)
    print("325 baseline reports match the article-only table", flush=True)
    run([sys.executable, "-B", "edition2/check.py"], work)
    require(frozen == lock.read_bytes(), "Dependency manifest changed")
    for pkg in json.loads(frozen)["packages"]:
        actual = run(["git", "rev-parse", "HEAD"], proofs / ".lake/packages" / pkg["name"], True)
        require(actual.strip() == pkg["rev"], pkg["name"])
    print("All checks passed in a fresh directory", flush=True)


with tempfile.TemporaryDirectory() as directory:
    build = Path(directory)
    unpack(build)
    if sys.argv[1:] == ["--check-only"]:
        print("File set and SHA-256 checks passed")
    elif not sys.argv[1:]:
        verify(build)
    else:
        raise SystemExit("Use no argument or --check-only")
