"""Review a clean Git revision or the standalone LEMA edition."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
REFERENCE = ROOT / "review" / "axioms.tsv"
MANIFEST = ROOT / "docs" / "FILES.git-blobs"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NAMES = {"eleven": "CheckSchurSpectralEleven.lean", "twelve": "CheckSchurAmplification.lean"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def output(*args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def check_blob(data, expected, name):
    oid = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    require(oid == expected, f"Source mismatch: {name}")


def prepare(work):
    sources = {}
    for line in MANIFEST.read_text().splitlines():
        oid, name = line.split("  ", 1)
        path = Path(name)
        require(not path.is_absolute() and ".." not in path.parts and name == str(path),
                "Unsafe manifest entry")
        require(name not in sources and re.fullmatch("[a-f0-9]{40}", oid), "Malformed manifest")
        data = (ROOT / path).read_bytes()
        check_blob(data, oid, name)
        dest = work / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        sources[name] = hashlib.sha256(data).hexdigest()
    require(len(sources) == 79, "Unexpected number of inputs")
    print(f"Verified {len(sources)} Git objects in a fresh directory", flush=True)
    return sources


def parse_reports(text, expected):
    hits = re.findall(r"'(\S+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
    rows = {}
    for name, raw in hits:
        require(name not in rows, f"Duplicate report: {name}")
        used = {ax.strip() for ax in raw.split(",") if ax.strip()}
        require(used <= ALLOWED, f"Unexpected axioms for {name}: {used - ALLOWED}")
        rows[name] = ",".join(sorted(used))
    require(rows.keys() == set(expected), "Missing or unexpected declaration")
    return rows


def compare_reports(text, work):
    ordered = []
    for paper, filename in NAMES.items():
        lines = (work / "proofs" / filename).read_text().splitlines()
        names = [s.split()[-1] for s in lines if s.startswith("#print axioms ")]
        require(len(names) == {"eleven": 89, "twelve": 236}[paper], "Incorrect declaration count")
        ordered.extend((paper, name) for name in names)
    require(len({name for _, name in ordered}) == 325, "Duplicate declaration in audit list")
    observed = parse_reports(text, [n for _, n in ordered])
    table = "paper\tdeclaration\taxioms\n" + "".join(
        f"{paper}\t{name}\t{observed[name]}\n" for paper, name in ordered)
    require(table == REFERENCE.read_text(), "Axiom reports differ from the reference")
    return table


def negative_controls():
    def reject(fn, *args):
        try:
            fn(*args)
        except ValueError:
            return
        raise RuntimeError("An intentionally invalid input passed")
    good = "'Example.act'' depends on axioms: [propext]\n"
    names = ["Example.act'"]
    require(parse_reports(good, names) == {names[0]: "propext"}, "Identifier parsing")
    reject(check_blob, b"x", "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391", "altered")
    reject(parse_reports, "", names)
    reject(parse_reports, good + good, names)
    reject(parse_reports, good.replace("propext", "sorryAx"), names)
    reject(parse_reports, good.replace("propext", "Extra.axiom"), names)
    print("Five negative controls passed", flush=True)


def run_command(args, cwd, dest):
    with dest.open("w", encoding="utf-8") as log:
        proc = subprocess.Popen(args, cwd=cwd, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        for line in proc.stdout:
            log.write(line)
            print(line, end="", flush=True)
        if proc.wait():
            raise subprocess.CalledProcessError(proc.returncode, args)
    return dest.read_text()


def fetch_pins(proofs):
    """Populate only this fresh build, one public Git commit per dependency."""
    packages = json.loads((proofs / "lake-manifest.json").read_bytes())["packages"]
    require(len(packages) == 9, "Unexpected dependency count")
    for pkg in packages:
        name, url, rev = pkg["name"], pkg["url"], pkg["rev"]
        require(pkg["type"] == "git" and re.fullmatch(r"[a-zA-Z0-9_-]+", name),
                "Dependency type or name")
        require(re.fullmatch(r"https://github\.com/(leanprover-community|leanprover)/[a-zA-Z0-9_-]+", url)
                and re.fullmatch("[0-9a-f]{40}", rev), "Expected a pinned Lean dependency")
        dest = proofs / ".lake/packages" / name
        dest.mkdir(parents=True, exist_ok=False)
        subprocess.run(["git", "init", "--quiet"], cwd=dest, check=True)
        subprocess.run(["git", "remote", "add", "origin", url], cwd=dest, check=True)
        for delay in (0, 3, 10, 25):
            time.sleep(delay)
            proc = subprocess.run(["git", "-c", "http.version=HTTP/1.1", "fetch",
                                   "--quiet", "--no-tags", "--depth=1", "origin", rev], cwd=dest)
            if not proc.returncode:
                break
        proc.check_returncode()
        subprocess.run(["git", "checkout", "--quiet", "--detach", rev], cwd=dest, check=True)
        require(output("git", "rev-parse", "HEAD", cwd=dest) == rev, f"Wrong checkout: {name}")
        print(f"Checked out {name} at {rev}", flush=True)


def check_edition():
    """Check all declared files first. The external ZIP digest is the trust anchor."""
    listed = set()
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        path = Path(name)
        require(not path.is_absolute() and ".." not in path.parts and str(path) == name,
                "Invalid edition path")
        require(name not in listed and re.fullmatch("[0-9a-f]{64}", digest), "Bad checksum row")
        src = ROOT / path
        require(not src.is_symlink() and src.resolve().is_relative_to(ROOT), "External file")
        require(hashlib.sha256(src.read_bytes()).hexdigest() == digest, f"Bad checksum for {name}")
        listed.add(name)
    report = json.loads((ROOT / "checks.json").read_text())
    inputs = report["inputs_sha256"]
    expected = set(inputs) | {"README.md", "checks.json", "docs/FILES.git-blobs",
        "review/reproduce.py", "review/Statements.lean", "review/axioms.tsv",
        "01-eleven-twelve.pdf"}
    require(listed == expected and len(inputs) == 79, "Incomplete edition")
    require(report["status"] == "passed" and re.fullmatch("[a-f0-9]{40}", report["commit"]),
            "Missing reference revision")
    with tempfile.TemporaryDirectory(prefix="edition-check-") as tmp:
        require(prepare(Path(tmp)) == inputs, "Source inventory mismatch")
    print(f"Matched {len(listed)} files in the standalone edition", flush=True)
    return report["commit"]


def check_checkout(revision):
    sha = output("git", "rev-parse", "HEAD")
    require(re.fullmatch("[0-9a-f]{40}", revision) and sha == revision, "Wrong Git revision")
    require(not output("git", "status", "--porcelain", "--untracked-files=all"), "Use a clean checkout")
    return sha


def run(sha, out, mode):
    require(not out.exists(), "Use a new report directory")
    negative_controls()
    out.mkdir(parents=True)
    info = {"commit": sha, "source_mode": mode, "lean": output("lean", "--version"),
            "lake": output("lake", "--version"), "python": output("python3", "--version"),
            "tex": output("pdflatex", "--version").splitlines()[0],
            "git": output("git", "--version")}
    print(json.dumps(info, indent=2), flush=True)
    with tempfile.TemporaryDirectory(prefix="reflection-") as tmp:
        work = Path(tmp)
        info["inputs_sha256"] = prepare(work)
        fetch_pins(work / "proofs")
        transcript = run_command(["bash", "verify.sh"], work, out / "verification.log")
        require(re.search(r"^Ran 29 tests in ", transcript, re.M), "Arithmetic test count")
        require(not re.search(r"^warning: Compatibility/", transcript, re.M),
                "A Lean library warning needs review")
        table = compare_reports(transcript, work)
        (out / "axioms.tsv").write_text(table)
        proofs = work / "proofs"
        manifest = (proofs / "lake-manifest.json").read_bytes()
        require(manifest == (ROOT / "proofs/lake-manifest.json").read_bytes(), "Lake changed the lockfile")
        deps = {}
        for pkg in json.loads(manifest)["packages"]:
            name = pkg["name"]
            require(pkg["type"] == "git" and re.fullmatch(r"[a-zA-Z0-9_-]+", name), "Dependency type or name")
            actual = output("git", "rev-parse", "HEAD", cwd=proofs / ".lake/packages" / name)
            require(actual == pkg["rev"], f"Wrong revision: {name}")
            deps[name] = actual
        require(len(deps) == 9, "Unexpected dependency count")
        info["dependencies"] = deps
        shutil.copyfile(ROOT / "review/Statements.lean", proofs / "Statements.lean")
        run_command(["lake", "env", "lean", "-DwarningAsError=true", "Statements.lean"],
                    proofs, out / "statements.log")
        for paper in ["eleven-twelve"]:
            shutil.copyfile(work / "papers" / (paper + ".pdf"), out / (paper + ".pdf"))
        print("Verified 9 dependencies, 325 axiom reports and the reader's Lean statements", flush=True)
    info.update(status="passed", arithmetic_tests=29, negative_controls=5, eleven=89, twelve=236)
    (out / "result.json").write_text(json.dumps(info, indent=2, sort_keys=True) + "\n")
    (out / "SHA256SUMS").write_text("".join(
        f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}\n" for p in sorted(out.iterdir())))
    subprocess.run(["sha256sum", "--check", "SHA256SUMS"], cwd=out, check=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    source = cli.add_mutually_exclusive_group(required=True)
    source.add_argument("--commit", help="Full 40-character commit for a clean checkout")
    source.add_argument("--edition", action="store_true", help="Rebuild the standalone edition")
    cli.add_argument("--out", type=Path, help="New directory for the review bundle")
    cli.add_argument("--check-only", action="store_true", help="Check edition integrity without a build")
    args = cli.parse_args()
    if args.check_only and (not args.edition or args.out):
        cli.error("--check-only is for --edition without --out")
    if not args.check_only and args.out is None:
        cli.error("--out is required for a build")
    revision = check_edition() if args.edition else check_checkout(args.commit)
    if not args.check_only:
        run(revision, args.out.resolve(), "edition" if args.edition else "checkout")
