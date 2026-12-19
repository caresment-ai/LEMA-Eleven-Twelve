"""Check the Lean reports for the research collection, including the axiom lists."""
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
EXPECTED = {
    "CheckSchurSpectralEleven.lean": (89, {"eleven_bound", "eleven_formula", "eleven_extremizers"}),
    "CheckSchurAmplification.lean": (236, {"extend_order", "order_mono", "eleven_twelve_transition", "sharp_twelve", "sharp_twelve_norm", "no_finite_level", "two_point_deficit", "rate_of_ranks", "fixed_symbol", "escape_cutoff", "level_duality", "fixed_symbol_dual", "growing_jumps", "quantitative_level", "quantitative_dual", "matrix_gap", "separation", "threshold", "one_sided", "all_levels", "supremum_attained", "witness_five", "separation_five", "sum_cost", "trace_bound", "trace_54", "block_support", "four_levels", "sum_slack", "trace_charge", "one_way", "mixed_blocks", "bands_bound", "block_basis", "no_mixing", "cycle_identity", "two_way", "either_sign", "family_test", "cut_test", "through_four", "at_five", "local_bound", "required_energy", "shield", "fixed_pair", "core_extension", "five_identity", "pair_unique", "optimal_five_witness"}),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit(filename, count, key):
    requests = [line.split()[-1] for line in (HERE / filename).read_text().splitlines()
                if line.startswith("#print axioms ")]
    names = set(requests)
    if len(names) != count or len(requests) != count or not key <= {n.split(".")[-1] for n in names}:
        raise ValueError(f"{filename}: unexpected audit coverage")
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", filename],
                            cwd=HERE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(result.stdout)
    result.check_returncode()
    reports = re.findall(r"'(\S+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                         result.stdout)
    if {n for n, _ in reports} != names or len(reports) != count:
        seen = {n for n, _ in reports}
        raise ValueError(f"{filename}: {len(reports)} reports, missing {names-seen}, extra {seen-names}")
    for name, axioms in reports:
        used = {ax.strip() for ax in axioms.split(",") if ax.strip()}
        if used - ALLOWED:
            raise ValueError(f"{name}: unexpected axioms {used - ALLOWED}")
    print(f"{filename}: {count} declarations checked")


if __name__ == "__main__":
    for filename, (count, key) in EXPECTED.items():
        audit(filename, count, key)
