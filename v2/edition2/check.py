"""Check the article interface against a freshly built proof library."""
from pathlib import Path
import re
import subprocess
import sys
import os
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from review.reproduce import ROOT, parse_reports, require

EXPECTED = [
    "LEMA.EditionTwo.signs_match",
    "LEMA.EditionTwo.fourthMoment",
    "LEMA.EditionTwo.dualMoment",
    "LEMA.EditionTwo.levels4",
    "LEMA.EditionTwo.levels43",
    "LEMA.EditionTwo.conclusions4",
    "LEMA.EditionTwo.positiveRoot",
    "LEMA.EditionTwo.article",
    "LEMA.EditionTwo.jumps",
    "LEMA.EditionTwo.five",
    "LEMA.EditionTwo.operatorBounds",
    "LEMA.EditionTwo.finiteEleven",
    "LEMA.EditionTwo.noLevel",
    "LEMA.EditionTwo.refuteBoth",
    "LEMA.EditionTwo.questions",
    "LEMA.EditionTwo.scalarIdentity",
    "LEMA.EditionTwo.weightedIdentity"
]
source = HERE / "Article.lean"
text = source.read_text()
require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", text), "Forbidden command")
require(["LEMA.EditionTwo." + name for name in re.findall(r"^theorem (\w+)", text, re.M)] == EXPECTED,
        "An exported theorem is missing from the audit")
require(re.findall(r"^#print axioms (\S+)$", text, re.M) == EXPECTED, "Unexpected audit list")
result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                        cwd=ROOT / "proofs", stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT, text=True)
print(result.stdout, flush=True)
result.check_returncode()
reports = parse_reports(result.stdout, EXPECTED)
print(f"Verified {len(reports)} named statements for the second edition")


# Distinct expected names prevent a file removal from silently reducing coverage.
MODULES = {
    "Basis": [
        "projectionBasis",
        "concreteFive",
        "smallSupport"
    ],
    "Coefficients": [
        "elevenInterval",
        "fiveInterval",
        "cost_scale",
        "ratio_scale",
        "reducedRatio",
        "bestLine_ratio",
        "complexPairs"
    ],
    "Explore": [
        "fourthDifference",
        "firstMoment",
        "integralSquare",
        "minimumAtZero",
        "twoAtomEquality"
    ],
    "Five": [
        "pencilMoment",
        "pencilDiagonal",
        "pencilSign",
        "pencilRatio",
        "pencilMaximum",
        "supportedFive"
    ],
    "Fourier": [
        "chiSelf",
        "chiOrthogonal",
        "ftCell",
        "ftFlat",
        "ftUnitary",
        "blockOne",
        "liftUnitary",
        "meanBlock",
        "fourierSign",
        "phaseUnitary",
        "orbitCell",
        "orbitAverage",
        "orbitSign"
    ],
    "Operator": [
        "sameBounds",
        "sameInduced",
        "sandwichSign",
        "operatorLevel"
    ],
    "Quadrature": [
        "scalarAtoms",
        "matrixAtoms"
    ],
    "Scaling": [
        "cornerCell",
        "cornerSign",
        "cornerRelations",
        "mixSquare",
        "mixMetric",
        "cornerExpansion"
    ],
    "ScalingOpt": [
        "cornerValues",
        "cornerImprovement"
    ],
    "Symmetries": [
        "blockBases",
        "basisMoment",
        "permuteSign",
        "permuteMoment",
        "anyCut",
        "transformedCore"
    ],
    "Transfer": [
        "massEigen",
        "spectralDiag",
        "spectralConj",
        "massConj",
        "blockProduct",
        "massDirectSum",
        "massReindex",
        "vectorReindex",
        "fourierGain",
        "phaseGain",
        "finiteComparison",
        "transfer"
    ],
    "Vectors": [
        "circCell",
        "circDiag",
        "circSign",
        "circCost",
        "vRatio",
        "vDen",
        "vectorBound",
        "vectorTie",
        "spikeMean",
        "spikeCell",
        "spikeTie",
        "oneCoordinate",
        "orbitSpike",
        "vectorExtremizers",
        "vectorMaximum"
    ]
}
sources = HERE / "supplement"
require(set(p.stem for p in sources.glob("*.lean")) == set(MODULES), "Supplement file set")
proofs = ROOT / "proofs"
paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=proofs, text=True)
env = os.environ.copy()
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    env["LEAN_PATH"] = os.pathsep.join([str(work)] + [
        str((proofs / p).resolve()) for p in paths.strip().split(os.pathsep) if p])
    for key, names in MODULES.items():
        name = key + ".lean"
        source = sources / name
        text = source.read_text()
        expected = ["LEMA.EditionTwo." + x for x in names]
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", text), name)
        require(re.findall(r"^theorem (\w+)", text, re.M) == names, name)
        require(re.findall(r"^#print axioms (\S+)$", text, re.M) == expected, name)
        shutil.copyfile(source, work / name)
        p = subprocess.run(["lean", "-DwarningAsError=true", "-o", key + ".olean", name],
                           cwd=work, env=env, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        print(p.stdout, flush=True)
        p.check_returncode()
        found = parse_reports(p.stdout, expected)
        require(not (reports.keys() & found.keys()), "Duplicate theorem")
        reports.update(found)
print(f"Verified {len(reports)} named statements across the interface and supplements")
