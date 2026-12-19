# The Eleven–Twelve Transition in Schur Multiplier Amplifications

**Carmen Esteban** · [ORCID](https://orcid.org/0009-0009-8062-5492) · LEMA · 19 December 2026

[**Read the paper**](01-eleven-twelve.pdf) · [Follow the proof](guide/PROOF.md) · [Check a concrete example](guide/PROOF.md#the-sixty-dimensional-example) · [Verify the results](guide/VERIFY.md) · [Zenodo](https://doi.org/10.5281/zenodo.25401630)

## Can a finite sign pattern require arbitrarily large blocks?

Take a square matrix of blocks. Reverse the sign of every diagonal block and keep every other block. For example, with two block rows the operation is

$$
\begin{pmatrix} B & C \\ D & F\end{pmatrix}
\longmapsto
\begin{pmatrix} -B & C \\ D & -F\end{pmatrix}.
$$

Each letter can itself be a matrix. The **order** $n$ counts the blocks along the diagonal. The **level** $m$ is the side length of each block. This makes the full matrix $nm$ by $nm$. We keep $n$ fixed and ask how much the sign change can increase the Schatten norm when $m$ grows.

For $p=4$ and $p=4/3$ the answer changes between eleven and twelve blocks.

| Fixed order | What happens as the block size varies? |
| --- | --- |
| **11** | An $11\times11$ input with scalar blocks already attains the best possible ratio. Every positive level has exactly the same norm. This is the sharp common bound for all orders up to eleven. |
| **12** | A single input with blocks of size five beats that entire bound. The level norms approach $\sqrt{1+\sqrt{2}}$, and each finite level stays strictly below it. |
| **Above 12** | Embedding the twelve-block construction gives the same supremum and the same failure of finite attainment. |

The distinction is between **maximizing at one level** and **finding a level that is best among all levels**. Compactness gives a maximizer for every fixed $m$. At order twelve every finite list of levels can still be beaten.

## Where to start

1. **For the mathematics**, read the [guided proof](guide/PROOF.md). It starts with the definition of the norm, derives the obstruction to equality, and explains how to check the comparison on a $60\times60$ matrix. You can follow it in the browser without installing anything.
2. **For the formal argument**, open the [statement of the comparison](review/Statements.lean#L395-L408) alongside the [proof that assembles it](proofs/Compatibility/SchurTransition.lean#L22-L37). The [verification guide](guide/VERIFY.md) translates the notation and links the other conclusions to their proofs.
3. **For an independent check**, [run one exact example or rebuild the project](guide/VERIFY.md#reproduce-the-calculations). The verification guide explains what each check establishes.

## What this answers

For these two exponents the same sign matrix rules out both a finite attaining level depending on the symbol and a common attaining level for all symbols of a given order $n\ge12$. There are also arbitrarily late strict increases between consecutive levels. See [Questions 9.1–9.3 of Arhancet and González-Pérez, version 3](https://hexagonmath.org/pdf/2612.00960v3#page=24) and the [precise scope of the answers](guide/PROOF.md#what-follows).

Twelve is the first order in this family with **this limiting value**. The first order whose own supremum fails to be attained remains open here. Level five is sufficient for the finite comparison. Whether level four or lower can do the same without extra hypotheses also remains open here.

## Citation and status

Carmen Esteban. *The Eleven–Twelve Transition in Schur Multiplier Amplifications*. Zenodo, 2026. [doi:10.5281/zenodo.25401630](https://doi.org/10.5281/zenodo.25401630).

[Preprint](01-eleven-twelve.pdf) · [LaTeX source](papers/eleven-twelve.tex) · [Formal proof library](proofs/Compatibility) · [Exact tests](tests) · [Reference checks](checks.json)

The preprint has not been peer reviewed. No claim of historical priority is made. AI tools assisted with mathematical exploration, writing, programming and verification. The [CC BY-NC-ND 4.0 licence](https://creativecommons.org/licenses/by-nc-nd/4.0/) applies to the article only. This notice grants no software licence.
