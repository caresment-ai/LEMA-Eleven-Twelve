# The Eleven–Twelve Transition in Schur Multiplier Amplifications

[**Read the preprint on Zenodo**](https://doi.org/10.5281/zenodo.25401630) · [PDF](01-eleven-twelve.pdf) · [Lean statements](review/Statements.lean) · [Reproduce the results](#reproduce-the-results)

**19 December 2026 · Preprint and reproducibility materials · Not peer reviewed**

**[Carmen Esteban](https://orcid.org/0009-0009-8062-5492)** · LEMA, Laboratorio Eficiente de Matemática Avanzada

The article is licensed under [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/). This notice applies to the article only. No software licence is granted by this notice. AI tools assisted with mathematical exploration, writing, programming and verification. Scientific priority and external review are pending.

## Main article

**[The Eleven–Twelve Transition in Schur Multiplier Amplifications](01-eleven-twelve.pdf)**

Fix the matrix of signs that reverses each diagonal block and keeps every other block. Its order counts the blocks along the diagonal. The level is the size of each block. For Schatten exponents 4 and 4/3 the two adjacent orders behave differently.

* At order eleven every positive level gives the same exact norm. That value is the best common upper bound for **all** levels and all orders up to eleven.
* At order twelve a block size of five already exceeds this entire range. The supremum over levels is $\sqrt{1+\sqrt2}$ and every finite level falls strictly short.

Theorem 1 states both conclusions. Read Sections 2 and 3 for the limiting construction and a uniform gap, Sections 4 and 5 for the exact value and Section 6 for the comparison at level five. Sections 7–9 explore smaller block sizes. The minimality result in Schatten 4 has explicit support and scale conditions. The unrestricted minimum remains open.

The first theorem and the corollary on consecutive jumps address Questions 9.1, 9.2 and the existence part of 9.3 in [Arhancet and González-Pérez, version 3, p. 24](https://hexagonmath.org/pdf/2612.00960v3#page=24). To check the identification of map norms, see [their Lemma 3.1](https://hexagonmath.org/pdf/2612.00960v3#page=6). That identification is an external input. The matrix proof works directly with Schatten norms.

The least order at which this sign family reaches the stated **limiting value** is twelve. The least order exhibiting **nonattainment of its own supremum** is a different question.

The article includes 19 references in the self-contained TeX source. The scalar reduction via a two-dimensional embedding and the Fourier comparison with matrix-valued means are written arguments. The proof of the main inequalities in Lean is independent of these two observations. The fourth-power deficit has a one-sided upper bound. Optimality of the decay rate remains open.

## How to audit the claims

| Claim | What to check in the accompanying files | Additional written step |
|---|---|---|
| The joint comparison in Theorem 1 | `extend_order`, `order_mono`, `eleven_twelve_transition` | Check zero extension and distinguish the order of the sign matrix from the block size. |
| A fixed symbol and a strict gap at every finite level | `fixed_symbol`, `fixed_symbol_dual`, `escape_cutoff`, `growing_jumps` | Compare map norms in Lemma 3.1 and the quantifiers in the questions. |
| Threshold and rate in fourth powers | `threshold`, `quantitative_level`, `quantitative_dual` | Compare the squared estimates in the formal proof with the manuscript's estimates. |
| Exact norm and equality in dimension eleven | `eleven_formula`, `eleven_extremizers`, `all_levels` | The vector consequence uses circulant matrices and Fourier diagonalization. |
| Restricted size-five comparison | `witness_five`, `separation_five`, `block_support`, `no_mixing` | Check the support of the witness and the hypotheses of each exclusion. |

Read [the explicit theorem types](review/Statements.lean), then locate the full names and dependencies in [the reference table](review/axioms.tsv). The [Lean sources](proofs/Compatibility) and [independent tests](tests) accompany the [TeX sources](papers). Report counts include supporting lemmas. Successful compilation alone cannot verify the additional written arguments.

## Reproduce the results

Use a fresh checkout of this repository or extract the source archive on Linux. The checksums detect changes to the files listed in this edition. For independent confirmation, compare the PDF with the [Zenodo deposit](https://doi.org/10.5281/zenodo.25401630) and inspect the scripts before running them. Run these integrity checks from the repository root. They require Python 3 and GNU coreutils.

~~~bash
sha256sum --check SHA256SUMS
python3 -B review/reproduce.py --edition --check-only
~~~

For a full rebuild use Python 3.10 or later, Git, Bash, Lean and Lake 4.30.0, pdfLaTeX with the base and recommended TeX Live collections, and network access to the public Lean packages and Mathlib cache. No private Git repository or private token is needed. The reference environment is Ubuntu 24.04. Run in the same directory.

~~~bash
report="$(mktemp -d)/report"
python3 -B review/reproduce.py --edition --out "$report"
(cd "$report" && sha256sum --check SHA256SUMS)
cmp review/axioms.tsv "$report/axioms.tsv"
~~~

The full run checks the [pinned dependencies](proofs/lake-manifest.json), runs 29 exact tests and five negative controls, builds the library and checks 325 declarations and the reader's statements. The expected split is 89 for dimension eleven and 236 for amplification. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Verification record

The [reference results](checks.json) come from the original validation run. The field `commit` identifies the public snapshot of the inputs in this repository. Every one of the 79 build inputs matches the validated file byte for byte. The verification script, theorem statements, axiom table and PDF are unchanged. The public snapshot was assembled after the run. Compare the input hashes, dependency revisions and axiom table when reproducing the results. Timestamps, PDF metadata and logs can vary.

## Citation

Esteban, Carmen. *The Eleven–Twelve Transition in Schur Multiplier Amplifications*. Zenodo, 2026. [doi:10.5281/zenodo.25401630](https://doi.org/10.5281/zenodo.25401630).
