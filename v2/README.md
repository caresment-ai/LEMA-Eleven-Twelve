# The Eleven–Twelve Transition in Schur Multiplier Amplifications

**Carmen Esteban** • [ORCID 0009-0009-8062-5492](https://orcid.org/0009-0009-8062-5492) • LEMA

Second edition. This preprint has not undergone independent peer review. The [first edition](https://doi.org/10.5281/zenodo.25401630) remains available separately.

Start with [the article](article.pdf). [The longer PDF](complete.pdf) adds the companion notes, including an alternate proof at level one and restricted comparisons. Neither PDF is a formal proof object. The theorem statements to compare with the article are in [Article.lean](edition2/Article.lean).

## What to check

Here `n` counts blocks and `m` gives their size. The matrix indices in Lean are ordered pairs. Only equality of the first coordinates determines the sign. Use the namespace `LEMA.EditionTwo`.

| Manuscript | Check in the interface | Why it matters |
|---|---|---|
| Definitions and §2 | `signs_match`, `fourthMoment`, `dualMoment`, `levels4`, `levels43`, `operatorBounds` | Whole diagonal blocks change sign. The quotient and the best-constant formulations have the same nonnegative upper bounds. |
| Theorem 1 | `positiveRoot`, `article` and the definition of `Conclusions` | The single statement includes both exponents. The finite comparison and the error use fourth powers. Supremum, strictness and escape use the norms. |
| §3 | `Conclusions`, `noLevel` | All positive levels at every order at least twelve. See also `fixed_symbol`, `quantitative_level` and `quantitative_dual`. |
| §4 | `finiteEleven`, `article` | The order-eleven maximum is attained at level one and equals every other level norm. See `sharp_moment`, `all_levels` and `supremum_attained`. |
| §5 | `five` and the first clause of `Conclusions` | Existence of an input with the stated exact quotient, and a strict comparison against all levels through order eleven. |
| §6 and Questions 9.1–9.3 | `AtLevel`, `NegativeAnswers`, `questions`, `jumps` | Both quantifier orders fail for each order at least twelve at these exponents. The consecutive jumps are existential. |
| Note A | [Quadrature](edition2/supplement/Quadrature.lean) and [integral comparison](edition2/supplement/Explore.lean) | Three nonnegative weights represent the fourth powers of the Hermitian pair. Polarization justifies integration. |
| Note C | [Vectors](edition2/supplement/Vectors.lean), [Fourier matrices](edition2/supplement/Fourier.lean) and [norm comparison](edition2/supplement/Transfer.lean) | One exceptional coordinate characterizes equality. The level comparison tracks the change from $m$ to $nm$. |
| Note D | [Basis](edition2/supplement/Basis.lean) and [the actual projections](edition2/supplement/Five.lean) | Dimension 54 in an ambient space of dimension 60. The level-five minimum is restricted to the specified support class. |
| Note F | [Symmetries](edition2/supplement/Symmetries.lean), [scaling](edition2/supplement/Scaling.lean) and [optimal difference](edition2/supplement/ScalingOpt.lean) | One pair of corners is scaled. The optimal difference from the original ratio and the optimal ratio on the two-projection span are distinct problems. |
| Notes C and F | [Coefficients](edition2/supplement/Coefficients.lean) and [pencilMaximum](edition2/supplement/Five.lean) | Exact rational enclosures. Normalization of every nonzero complex pair, including equal coefficients. |
| Notes B, E and G | [Reader statements](review/Statements.lean) and [audit table](review/axioms.tsv) | The original library also covers the quantitative gap and the mixing estimates. Note G explains the proof conventions. |

## Where external mathematics enters

The [cited preprint, version 3](https://hexagonmath.org/pdf/2612.00960v3) states Questions 9.1–9.3 on page 24. Its Lemma 3.1 identifies two induced norms. [Operator.lean](edition2/supplement/Operator.lean) proves both implications from the factorization and testing formulas used there. Those classical formulas for the natural operator space structure are inputs. Inspect the hypotheses of `operatorLevel` alongside the unconditional [finite matrix theorem](edition2/Article.lean).

The three-atom representation in Note A avoids invoking the general embedding theorem for the pair under consideration. The proof of the main result uses neither this representation nor the operator-space formulas. Unrestricted minimality of level five, optimality of the error exponent and historical priority are outside the claims.

## Verify the package

In a fresh extraction, the following commands first check every listed file and then rebuild in an independent temporary directory. They require Python 3.10 or later, Git, Lean and Lake 4.30.0 on PATH, network access to the pinned public Lean packages and Mathlib cache, and sufficient temporary disk space. Run these commands from the directory containing this file.

~~~bash
python3 -B verify.py --check-only
python3 -B verify.py
~~~

The full run checks the exact tests, rejection of five deliberately malformed inputs, all nine dependency revisions, the reader statements, the baseline reports and every named theorem in the second-edition interface. The baseline has 89 plus 236 declarations. The interface adds 17 named declarations. The supplement adds 81 more, including supporting lemmas. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The table records the baseline and the interface reports are printed during verification.

To typeset the two PDFs use pdfLaTeX with the base and recommended LaTeX collections and Latin Modern fonts. Use a disposable copy for typesetting so that generated files do not affect the integrity check.

~~~bash
cd edition2
for paper in article complete
do
  for pass in 1 2 3
  do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode "$paper.tex"
  done
done
~~~

The two versions share the same main source. PDF metadata can change between builds. The checksums identify the supplied files. No tokens or access to a private repository are required.

The [CC BY-NC-ND 4.0 licence](https://creativecommons.org/licenses/by-nc-nd/4.0/) applies to the article and its accompanying mathematical notes only. This notice grants no software licence. AI tools assisted with exploration, proof development, testing and writing.
