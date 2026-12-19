# The Eleven–Twelve Transition in Schur Multiplier Amplifications

**Carmen Esteban** · [ORCID](https://orcid.org/0009-0009-8062-5492) · LEMA · Second edition · Preprint

[**Read the article**](v2/article.pdf) · [Article with companion notes](v2/complete.pdf) · [Proof guide](v2/README.md) · [Zenodo](https://doi.org/10.5281/zenodo.25420073)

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

## How to read the proof

Start with [the statement and conventions](v2/article.pdf#page=1). The sharp comparison uses **fourth powers of norms**. At order eleven the constant is determined by the unique positive root of $3a^4+60a^2=910$. At order twelve the obstruction is an irrational ratio of spectral multiplicities. The recursive construction approaches that ratio using integer ranks.

| To check | Start here | What the proof must show |
|---|---|---|
| The full statement | [Definitions and conclusions](v2/edition2/Article.lean#L12-L63) and [the theorem](v2/edition2/Article.lean#L88-L94) | Both exponents, the quantifiers over block size and the strict finite comparison. |
| The concrete example | [Work through the 60-dimensional calculation](guide/PROOF.md#the-sixty-dimensional-example) and [inspect its projections](v2/edition2/supplement/Basis.lean) | The support has dimension 54, with complementary ranks 5 and 49. |
| Equality for vectors | [Note C](v2/complete.pdf) and [the equality proof](v2/edition2/supplement/Vectors.lean) | Up to permutation and a nonzero complex factor, exactly one coordinate differs from the rest. |
| The role of outside results | [The norm formulas](v2/edition2/supplement/Operator.lean) and [the scope of verification](v2/README.md#where-external-mathematics-enters) | The operator-space interpretation invokes Pisier’s formulas. The finite matrix theorem does not require these hypotheses. |

For a theorem-by-theorem map, see the [second-edition guide](v2/README.md). To reproduce the checks, use a fresh checkout with Python, Git, Lean and Lake 4.30.0 available. From the repository root run

```bash
python3 -B v2/verify.py --check-only
python3 -B v2/verify.py
```

The first command checks file integrity. The second runs the arithmetic tests, rebuilds the proof library and checks the axioms of the listed declarations. The [full instructions](v2/README.md#verify-the-package) explain the dependencies. All second-edition files live under [v2](v2/).

## What this answers

For these two exponents the same sign matrix rules out both a finite attaining level depending on the symbol and a common attaining level for all symbols of a given order $n\ge12$. There are also arbitrarily late strict increases between consecutive levels. See [Questions 9.1–9.3 of Arhancet and González-Pérez, version 3](https://hexagonmath.org/pdf/2612.00960v3#page=24) and the [precise scope of the answers](guide/PROOF.md#what-follows).

Twelve is the first order in this family with **this limiting value**. The first order whose own supremum fails to be attained remains open here. Level five is sufficient for the finite comparison. Whether level four or lower can do the same without extra hypotheses also remains open here.

## Citation and status

Carmen Esteban. *The Eleven–Twelve Transition in Schur Multiplier Amplifications*. Second edition, Zenodo, 2026. [doi:10.5281/zenodo.25420073](https://doi.org/10.5281/zenodo.25420073).

The [first edition](https://doi.org/10.5281/zenodo.25401630), its [original paper](01-eleven-twelve.pdf) and the [earlier reading guide](guide/PROOF.md) remain available. The original source and verification files outside `v2` refer to that edition.

This preprint has not undergone independent peer review. No historical priority is claimed. AI tools assisted with mathematical exploration, writing, programming and verification. The [CC BY-NC-ND 4.0 licence](https://creativecommons.org/licenses/by-nc-nd/4.0/) applies to the article and accompanying mathematical notes only. This notice grants no software licence.
