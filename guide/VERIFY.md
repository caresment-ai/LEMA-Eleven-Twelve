# From the first edition to Lean

For the second edition, start with the [new proof guide](../v2/README.md). The commands below reproduce the earlier edition.

[Overview](../README.md) · [Guided proof](PROOF.md) · [Paper](../01-eleven-twelve.pdf) · [Run the checks](#reproduce-the-calculations)

## Read one theorem without knowing Lean

Open [the expanded comparison](../review/Statements.lean#L395-L408) in a second tab. The file asks Lean to check that the cited results really have the displayed types. Each `example` is a type check, not a test of selected matrix sizes.

| Expression | Meaning |
| --- | --- |
| `n m : ℕ`, `hn : n ≤ 11`, `hm : 0 < m` | Natural numbers and hypotheses. The comparison works for every positive block size and every order from one to eleven. Lean also permits the empty order here. |
| `Blocks n (Fin m)` | Complex matrices indexed by a block index and an index within a block. |
| `reflect X` | Reverse the signs on whole diagonal blocks. [Check one entry](../review/Statements.lean#L103-L109). |
| `moment X` | $\operatorname{Re}\operatorname{tr}((X^*X)^2)=\|X\|_4^4$. |
| `levelNorm` and `level43` | The level norms for $p=4$ and $p=4/3$. An explicit power `^ 4` turns either norm into its fourth power. |
| `∀`, `∃`, `∧`, `→` | For every, there exists, and, implies. |
| `sSup S` and `IsLUB S c` | The supremum of $S$, and the assertion that $c$ is its least upper bound. Neither expression requires $c$ to belong to $S$. |
| `claim levelNorm ∧ claim level43` | Both exponents satisfy the displayed claim. The proof is the expression after `:=`. |

Follow [the joint proof](../proofs/Compatibility/SchurTransition.lean#L22-L37). Its last lines combine zero extension, the sharp value at eleven, the rational upper cut, the level-five separation and nonattainment at twelve. The rate and the extension to every order above twelve have their own statements below.

## Match the claims

Click the middle column for the mathematical assertion in Lean and the last column for the proof. The first column points to the exact passage in the article source.

| Paper | Statement to inspect | Proof to follow |
| --- | --- | --- |
| [§1 · Theorem 1](../papers/eleven-twelve.tex#L98-L112) | [Joint comparison](../review/Statements.lean#L395-L408) | [Assembly and zero extension](../proofs/Compatibility/SchurTransition.lean#L10-L37) |
| [§2 · The supremum and strictness](../papers/eleven-twelve.tex#L153-L195) | [Exponent four](../review/Statements.lean#L111-L118) and [dual exponent](../review/Statements.lean#L125-L139) | [All fixed orders from twelve](../proofs/Compatibility/SchurAmplification.lean#L349-L361) and [levelwise duality](../proofs/Compatibility/SchurAmplificationDual.lean#L266-L301) |
| [§2 · Beyond a finite list](../papers/eleven-twelve.tex#L346-L379) | [A fixed symbol for both exponents](../review/Statements.lean#L150-L180) and [consecutive levels](../review/Statements.lean#L141-L148) | [Escape from a cutoff](../proofs/Compatibility/SchurAmplification.lean#L319-L345) and [late jumps](../proofs/Compatibility/SchurAmplificationDual.lean#L304-L343) |
| [§2 · Fourth-power error](../papers/eleven-twelve.tex#L381-L446) | [Bound at actual block sizes](../review/Statements.lean#L182-L191) | [Realization and ranks](../proofs/Compatibility/SchurAmplificationRate.lean#L131-L180) and [unconditional estimates](../proofs/Compatibility/SchurAmplificationRate.lean#L252-L275) |
| [§3 · Uniform gap and threshold](../papers/eleven-twelve.tex#L463-L482) | [Gap, separation and threshold](../review/Statements.lean#L208-L228) | [Gap argument](../proofs/Compatibility/SchurGap.lean#L84-L170) |
| [§4 · Scalar equality cases](../papers/eleven-twelve.tex#L618-L642) | [Parameter, optimum and orbit](../review/Statements.lean#L23-L52) | [Equality and greatest ratio](../proofs/Compatibility/SchurSpectralEleven.lean#L356-L381) |
| [§5 · Arbitrary block size](../papers/eleven-twelve.tex#L932-L954) | [Upper bound, exact levels, attainment](../review/Statements.lean#L230-L249) | [Variance and absorption](../proofs/Compatibility/SchurElevenSharp.lean#L57-L102), [arbitrary inputs](../proofs/Compatibility/SchurElevenLevels.lean#L116-L158) and [all levels](../proofs/Compatibility/SchurElevenLevels.lean#L200-L246) |
| [§6 · The finite separation](../papers/eleven-twelve.tex#L1109-L1157) | [Exact fraction and two exponents](../review/Statements.lean#L251-L260) | [Witness, cut and separation](../proofs/Compatibility/SchurElevenLevels.lean#L286-L329) |

**Two details that matter for an audit.** Lean includes the zero input with quotient zero. This does not change the supremum at positive sizes since the other ratios are nonnegative. Also, the early [scalar rate calculation](../review/Statements.lean#L82-L101) takes rank data as hypotheses. The later [matrix-level theorems](../review/Statements.lean#L182-L191) establish the estimate for actual levels. The comment above the early calculation is narrower than the scope of the completed development.

For the additional results consult [§7 on support](../review/Statements.lean#L262-L286), [§8 on mixing](../review/Statements.lean#L288-L333) and [§9 on the cut and two coefficients](../review/Statements.lean#L335-L391). Keep their hypotheses when quoting them. They do not prove unrestricted minimality of level five.

## Reproduce the calculations

Use a fresh checkout or an extracted [source archive](https://github.com/caresment-ai/LEMA-Eleven-Twelve/archive/refs/heads/main.zip). Run the commands from the directory containing `README.md`. No private credentials are required.

### One example with standard Python

The [level-five test](../tests/test_reflection_papers.py#L63-L97) constructs the full matrix in a basis of the sum-zero space. The basis has Gram matrix $I+J$ with $J$ the all-ones matrix. The code compensates for that metric and uses the trace of the fourth power of the self-adjoint operator. It checks the projection identities, the size and the exact fraction independently of Lean.

~~~bash
python3 -B -m unittest discover -s tests -p 'test_reflection_papers.py' -k level_five_separation -v
~~~

Expect one test ending in `OK`. This example gives a lower bound at order twelve. The uniform upper bound for eleven requires the proof linked above.

### Check the first-edition files

On Linux with Python 3.10 or later and GNU coreutils, run

~~~bash
sha256sum --check SHA256SUMS
python3 -B review/reproduce.py --edition --check-only
~~~

Expect 86 matched files, including 79 build inputs. [The build manifest](../docs/FILES.git-blobs) and [reference report](../checks.json) identify those inputs. The additional reading guides are outside the mathematical build. A checksum can detect a changed file within this copy. For an independent reference, compare the [article PDF](../01-eleven-twelve.pdf) with the [Zenodo deposit](https://doi.org/10.5281/zenodo.25401630).

### Full verification

The reference environment is Ubuntu 24.04 with Python 3.10 or later, Git, Bash, Lean and Lake 4.30.0, pdfLaTeX with the base and recommended TeX Live collections, and access to the pinned public dependencies and Mathlib cache. Inspect [the driver](../review/reproduce.py) and [build script](../verify.sh) before running them.

~~~bash
set -e
report="$(mktemp -d)/report"
python3 -B review/reproduce.py --edition --out "$report"
(cd "$report" && sha256sum --check SHA256SUMS)
cmp review/axioms.tsv "$report/axioms.tsv"
~~~

The last command is silent on success. Open `result.json`, `verification.log` and `statements.log` in the new report directory if a check needs investigation. The run verifies nine pinned dependencies, 29 arithmetic tests, five rejection controls, the reader statements and 325 axiom reports. The [reference table](../review/axioms.tsv) lists 89 declarations for eleven and 236 for amplification. Counts include auxiliary lemmas. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Scope of verification

The finite matrix proofs and the operator-space interpretation have different foundations. The latter uses [Lemma 3.1 of Arhancet and González-Pérez](https://hexagonmath.org/pdf/2612.00960v3#page=6). In the first edition the alternative scalar embedding argument and the Fourier comparisons were written deductions. For the new proofs see [the finite representation](../v2/edition2/supplement/Quadrature.lean) and [the transfer theorem](../v2/edition2/supplement/Transfer.lean). See [§10 of the article](../papers/eleven-twelve.tex#L1635-L1774) for differences between the written and formal arguments. Neither a successful build nor these tests establish priority or replace peer review.

[Back to the guided proof](PROOF.md) · [Back to the overview](../README.md)
