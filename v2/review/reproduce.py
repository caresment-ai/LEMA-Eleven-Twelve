"""Pinned Lean dependencies and validation of the audit transcript."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
REFERENCE = ROOT / "review" / "axioms.tsv"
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
