# A guided proof of the eleven–twelve transition

[Overview](../README.md) · [Paper](../01-eleven-twelve.pdf) · [Lean and reproducibility](VERIFY.md)

**Reading route.** First see [what is being maximized](#the-quantity). Then follow the two independent arguments for [twelve](#why-twelve-can-approach-the-bound) and [eleven](#why-eleven-stops-earlier). They meet in [one finite comparison](#the-sixty-dimensional-example). Links to the paper below open the corresponding LaTeX lines. The section numbers refer to the first edition.

## The quantity

Write $X=(X_{ij})$ for an $n$ by $n$ array of complex $m$ by $m$ blocks. Let $E$ keep the diagonal blocks and put zero elsewhere. The map $T=I-2E$ sends $X_{ii}$ to $-X_{ii}$ and leaves $X_{ij}$ unchanged for $i\ne j$. Thus an entry inside a diagonal block changes sign even if it is off the diagonal of the full matrix.

If $\sigma_i(X)$ are the singular values, the Schatten norm is $\|X\|_p=(\sum_i\sigma_i(X)^p)^{1/p}$. The paper calls the sign matrix $A_n$ and writes $\nu_{p,m}(A_n)$ for the level norm. Here we abbreviate it to $L_p(n,m)$.

$$
L_p(n,m)=\max_{X\ne 0}\frac{\|TX\|_p}{\|X\|_p},
\qquad L_p(n,\infty)=\sup_{m\ge1} L_p(n,m).
$$

The maximum on the left exists by compactness of the unit sphere in finite dimension. The index set on the right is unbounded. The question is whether one of its terms equals the supremum.

**Two reductions.** At $p=4$, put $M(X)=\operatorname{tr}((X^*X)^2)$. The trace is unnormalized. We can now compute fourth powers by matrix multiplication. The Hermitian matrix with off-diagonal blocks $X,X^*$ and zeros on its diagonal has moment $2M(X)$. Pair the two copies of each original block space. The reflection on this larger space doubles the output moment as well. This lets us prove uniform upper bounds on Hermitian inputs. Separately, $T$ is self-adjoint for the trace pairing. Schatten duality therefore gives $L_{4/3}(n,m)=L_4(n,m)$ at each level. The same maximizing matrix need not work at both exponents.

[Definitions and Theorem 1](../papers/eleven-twelve.tex#L68-L116) · [Dilation](../papers/eleven-twelve.tex#L188-L195) · [Duality](../papers/eleven-twelve.tex#L313-L344)

## Why twelve can approach the bound

### The obstruction at every finite level

For Hermitian $X$ put $D=EX$, $O=X-D$ and $s=\sqrt 2$. The off-diagonal part satisfies $\operatorname{tr}(OD^3)=0$. With $\Lambda=3+2\sqrt 2$, the trace identity in §2 reads

$$
\frac{s-1}{2}\bigl(\Lambda M(X)-M(TX)\bigr)
=\|O^2-D^2+s(OD+DO)\|_F^2+\|OD-DO\|_F^2 .
$$

Here $\|B\|_F^2=\operatorname{tr}(B^*B)$. This proves the upper bound. Why is it strict? Equality makes both squares vanish. Commutation lets us restrict $O$ to each eigenspace of $D$. Its trace there is zero because the spectral projection is block diagonal and $EO=0$.

On an eigenspace with eigenvalue $d\ne0$, the first square forces $O/d$ to have eigenvalues in $\{-\sqrt2+\sqrt3,-\sqrt2-\sqrt3\}$. If their multiplicities are $r,t$, the trace condition gives

$$
\frac{r-t}{r+t}=\sqrt{\frac{2}{3}}.
$$

The left side is rational. The right side is irrational. Thus $D=0$, and the first square now gives $O^2=0$. Since $O$ is Hermitian, $X=0$. This rules out equality on the unit sphere. Compactness at each fixed level is the step that turns the pointwise strict inequality into a strict inequality for the norm.

[Check the expansion of the two squares](../papers/eleven-twelve.tex#L165-L195)

### Approximating the forbidden proportion

The smaller eigenvalue would have to occupy the proportion $q_*=(\sqrt3-\sqrt2)/(2\sqrt3)$. To approach it we need projections that also give the right compression on **every** diagonal block.

Start with twelve identity projections in dimension one. Each step takes a family $E_i$ with sum $\alpha S$ for a projection $S$ containing their ranges. Put $q=1/\alpha$. On the direct sum of twelve copies, form

$$
D_0=\operatorname{diag}(E_i),\qquad P=(qE_iE_j)_{ij},\qquad Q=D_0-P .
$$

Indeed $(P^2)_{ij}=q^2 E_i(\sum_k E_k)E_j=qE_iE_j$. Thus $P,Q$ are orthogonal projections with diagonal blocks $qE_i,(1-q)E_i$. The input $xP+yQ$ has block diagonal $\mu D_0$, where $\mu=qx+(1-q)y$. Reflection replaces its two coefficients by $x-2\mu,y-2\mu$. The same mean works in every block.

Taking two complements as in [the projection lemma](../papers/eleven-twelve.tex#L219-L258) replaces $\alpha$ by $12-\alpha/(\alpha-1)$. Starting at $12$, the iterates decrease to $6+2\sqrt6=1/q_*$. Taking $x=1-\sqrt2-\sqrt3$ and $y=1-\sqrt2+\sqrt3$ gives a moment ratio tending to $\Lambda$. Only the block size changes. Padding by zero block rows and columns gives the lower bound for all $n\ge12$.

[Follow the iteration and the limit](../papers/eleven-twelve.tex#L260-L312)

### Why the error bound has power four

Compress to the common rank $r_j$ of the projections and choose $r_j\le m<r_{j+1}$. The rank recurrence gives $0<m^2(q_*-q_j)<125/144$. The moment deficit has a double zero at the required mean. Substituting $\mu-1=2\sqrt3(q_*-q_j)$ therefore squares an error of order $m^{-2}$. The resulting estimate for $n\ge12$ and $p=4,4/3$ is

$$
0<\Lambda-L_p(n,m)^4<250/m^4.
$$

This is a one-sided estimate. [Check the rank calculation, compression and exact deficit](../papers/eleven-twelve.tex#L381-L446).

## Why eleven stops earlier

The irrationality argument alone would still allow the same limiting value at eleven. A different estimate is needed to control **all block sizes at once**.

Let $a$ be the unique positive root of $3a^4+60a^2=910$. At level one take $W$ with $-a$ on the diagonal and $1$ elsewhere. On the constant vector its eigenvalue is $10-a$. On the ten-dimensional orthogonal complement the eigenvalue is $-1-a$. Reflection gives $10+a$ and $a-1$. Hence

$$
R=\frac{M(TW)}{M(W)}
=\frac{(10+a)^4+10(a-1)^4}{(10-a)^4+10(a+1)^4}
=\frac{a(a^2+30)+90}{a(a^2+30)-90}.
$$

Tensoring $W$ with $I_m$ multiplies both moments by $m$. That proves a lower bound at every level. The difficult direction is to prove that arbitrary complex blocks cannot do better.

Read §5 in the following order.

1. [Look at the final comparison](../papers/eleven-twelve.tex#L1072-L1087). Its left side is a positive multiple of $R M(X)-M(TX)$. The right side contains three nonnegative squared errors and one possibly adverse term $-\gamma\Delta$.
2. [Identify the errors](../papers/eleven-twelve.tex#L1001-L1013). They measure a mismatch on the diagonal, a commutator and a quadratic relation off the diagonal. Their sum is $N=Z+U+J$. All three vanish for $W\otimes I_m$.
3. [Follow the block-column estimate](../papers/eleven-twelve.tex#L962-L997) and [the variance calculation](../papers/eleven-twelve.tex#L1014-L1070). The deviations $S_i$ of the eleven column products from their average sum to zero. This controls their negative parts by the positive parts, giving $\Delta\le445N$ independently of $m$.
4. The three squares contribute at least $(1-\gamma)N$. Subtracting the adverse term leaves at least $(1-446\gamma)N\ge0$, since $\gamma<21/10000$. This supplies the upper bound. Padding any smaller order to eleven gives $L_p(n,m)^4\le R$ for $n\le11$.

[Eigenvalue calculation](../papers/eleven-twelve.tex#L618-L642) · [Extension by zero](../papers/eleven-twelve.tex#L1092-L1103)

## The sixty-dimensional example

Can the bounds be separated **without taking a limit**? Take $n=12$, $m=5$. The full input is $60$ by $60$.

In the five-dimensional sum-zero subspace $V$ of $\mathbb C^6$, put $u_i=e_i-\mathbf 1/6$ for $1\le i\le6$. Use six projections $I_V-(6/5)u_i u_i^*$ and six copies of $I_V$. In this notation $\mathbf 1$ is the vector of six ones. The first six projections have rank four because $\|u_i\|^2=5/6$. Their sum together with the other six is $(54/5)I_V$, since $\sum_{i=1}^{6}u_i u_i^*=I_V$.

Apply the $P,Q$ construction above with $q=5/54$. The supporting projection $D_0$ has rank $6\cdot4+6\cdot5=54$. The ranks of $P,Q$ are $5$ and $49$. The remaining six dimensions contribute zero. For $X=-86P+53Q$, the common mean is $\mu=(5(-86)+49(53))/54=2167/54$.

$$
\frac{M(TX)}{M(X)}
=\frac{5(-86-2\mu)^4+49(53-2\mu)^4}{5\cdot86^4+49\cdot53^4}
=\frac{75730247446207}{12993489345267}.
$$

To check the strict comparison by hand, put $b=31753992/10^7$. Substitution gives $3b^4+60b^2<910$, so $3<b<a$. The rational expression for $R$ decreases on this interval. Substituting $b$ gives an upper bound below $5828322/10^6$. Cross multiplication shows the displayed witness exceeds the same rational cut.

$$
\underbrace{R}_{\text{eleven, all levels}}
<\frac{5828322}{10^6}
<\underbrace{\frac{75730247446207}{12993489345267}}_{\text{one input at twelve}}
\le L_4(12,5)^4 .
$$

**What the example proves.** It is a lower bound at level five. It does not determine the exact norm at that level. Duality transfers the strict comparison of norms to $4/3$.

[Check the paper calculation](../papers/eleven-twelve.tex#L1109-L1157) · [Inspect the independent matrix calculation](../tests/test_reflection_papers.py#L63-L97) · [Run the exact check](VERIFY.md#reproduce-the-calculations)

## What follows

For fixed $n\ge12$, the maximum of any finite list of level norms is strictly below the supremum. Some later level beats that entire list. Applied to the same symbol, this rules out both quantifier orders in Questions 9.1 and 9.2 at the two stated exponents. For the operator-space interpretation, the article uses [Lemma 3.1 of the cited preprint](https://hexagonmath.org/pdf/2612.00960v3#page=6).

There must be a strict increase between consecutive levels beyond any prescribed cutoff. Otherwise the tail could never beat that cutoff. Taking $n_j=12+j$ and choosing such an increase at $m_j>\exp(j\sqrt{n_j})$ gives $\log(m_j)/\sqrt{n_j}\to\infty$. This addresses the existence part of [Question 9.3](https://hexagonmath.org/pdf/2612.00960v3#page=24). It gives no general bound under extra hypotheses.

[Corollaries on finite lists and jumps](../papers/eleven-twelve.tex#L346-L379)

## Further reading

| If your question is about… | Continue with… |
| --- | --- |
| A separate, weaker uniform gap below twelve | [§3](../papers/eleven-twelve.tex#L463-L601) |
| The equality cases for scalar inputs at eleven | [§4](../papers/eleven-twelve.tex#L603-L870) |
| Reflection of a vector about its mean | [§4, circulant consequence](../papers/eleven-twelve.tex#L871-L929) |
| Which restricted classes cannot win at level four | [§7, support](../papers/eleven-twelve.tex#L1260-L1288) and [§8, mixing](../papers/eleven-twelve.tex#L1289-L1455) |
| Extending an eleven-block input or optimizing two coefficients | [§9](../papers/eleven-twelve.tex#L1457-L1633) |

[Next · Follow each claim into Lean](VERIFY.md) · [Back to the overview](../README.md)
