import Compatibility.SchurSpectralEleven
import Compatibility.SchurTransition

/- Reader's contract. This file is downstream of the proofs.
   It matches the principal declarations against explicit types.
   It also checks the polynomial, the sign operations and the trace convention. -/
open Matrix
open scoped Matrix ComplexConjugate
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection
noncomputable section
namespace LEMA.Review

section Eleven
open LEMA.SchurSmall.DualPaths.Eleven

example (X : Matrix (Fin 11) (Fin 11) ℂ) :
    moment X = ((Xᴴ * X) ^ 2).trace.re := rfl

example (X : Matrix (Fin 11) (Fin 11) ℂ) (i j : Fin 11) :
    LEMA.Schur.SchattenFour.Reflection.flip 11 X i j = if i = j then -X i j else X i j :=
  flip_apply 11 X i j

example : 0 < optimalParameter 11 ∧
    3 * (optimalParameter 11)^4 + 60 * (optimalParameter 11)^2 = 910 := by
  have h := parameter_spec 11 (by decide)
  norm_num at h
  exact h

example (i j : Fin 11) :
    test i j = if i = j then ((-optimalParameter 11 : ℝ) : ℂ) else 1 :=
  family_apply 11 ((-optimalParameter 11 : ℝ) : ℂ) 1 i j

example (X : Matrix (Fin 11) (Fin 11) ℂ) :
    energy 11 (-(optimalParameter 11)) 0 * norm4 (LEMA.Schur.SchattenFour.Reflection.flip 11 X)^4 ≤
      energy 11 (optimalParameter 11) 0 * norm4 X^4 :=
  eleven_bound X

example :
    let a := optimalParameter 11
    IsGreatest {r : ℝ | ∃ X : Matrix (Fin 11) (Fin 11) ℂ,
      0 < norm4 X^4 ∧ r = norm4 (LEMA.Schur.SchattenFour.Reflection.flip 11 X)^4 / norm4 X^4}
      ((a*(a^2+30)+90)/(a*(a^2+30)-90)) :=
  eleven_formula

-- The phases and scale send X to the witness, as in the formal theorem.
example (X : Matrix (Fin 11) (Fin 11) ℂ) :
    (0 < norm4 X^4 ∧ energy 11 (optimalParameter 11) 0 * norm4 X^4 =
      energy 11 (-(optimalParameter 11)) 0 * norm4 (LEMA.Schur.SchattenFour.Reflection.flip 11 X)^4) ↔
    ∃ (R : ℝ) (u v : Fin 11 → ℂ), 0 < R ∧
      (∀ i, LEMA.SchurSmall.mag (u i) = R) ∧
      (∀ i, LEMA.SchurSmall.mag (v i) = 1) ∧ move u v X = test :=
  eleven_extremizers X

end Eleven

section Blocks
open LEMA.Schur.SchattenFour.Reflection.Twelve

-- The sign depends on the block indices even when the inner indices differ.
example (m : ℕ) (X : B (Fin m)) (i j : Fin 12) (a b : Fin m) :
    reflect X (i,a) (j,b) = if i = j then -X (i,a) (j,b) else X (i,a) (j,b) := by
  by_cases h : i = j
  · subst j
    simp [reflect, assemble, block]
  · simp [reflect, assemble, block, h]

example : IsLeast {C : ℝ | ∀ m : ℕ, ∀ X : B (Fin m),
    moment (reflect X) ≤ C * moment X} (3 + 2 * Real.sqrt 2) :=
  sharp_twelve

example : IsLeast {C : ℝ | 0 ≤ C ∧ ∀ m : ℕ, ∀ X : B (Fin m),
    norm4 (reflect X) ≤ C * norm4 X} (Real.sqrt (1 + Real.sqrt 2)) :=
  sharp_twelve_norm

example (m : ℕ) :
    ∃ C : ℝ, (∀ X : B (Fin m), moment (reflect X) ≤ C * moment X) ∧
      C < 3 + 2 * Real.sqrt 2 ∧
      ∃ k : ℕ, ∃ Y : B (Fin k), C * moment Y < moment (reflect Y) :=
  no_finite_level m


-- Scalar checks for the approximation proposition. The construction of
-- the rank data and compression onto the ranges are written arguments.
example (q s u : ℝ) (hs : s^2=2) (hu : u^2=3) :
    let x := 1-s-u
    let y := 1-s+u
    let z := mean q x y
    law q x y = 24*(s-1)+(40-32*s)*z ∧
    (3+2*s)*law q x y-reflectedLaw q x y =
      16*(z-1)^2*(z^2+(3*s-1)*z+3) :=
  two_point_deficit q s u hs hu

example (r d m q c : ℝ) (hr : 0<r) (hm : 0<m) (hscale : m<10*r)
    (hp : 12*r*q=d) (hi : (12*r)^2-12*(12*r)*d+12*d^2=12)
    (hc : 2*Real.sqrt 3*c=Real.sqrt 3-Real.sqrt 2)
    (hq : 1/12≤q) (hqc : q≤c) (hc1 : c<1/10) :
    let x := 1-Real.sqrt 2-Real.sqrt 3
    let y := 1-Real.sqrt 2+Real.sqrt 3
    0 < law q x y ∧
      3+2*Real.sqrt 2-reflectedLaw q x y / law q x y < 250 / m^4 :=
  rate_of_ranks r d m q c hr hm hscale hp hi hc hq hqc hc1

-- The symbol order and the amplification size vary independently.
example (n m : ℕ) (X : Blocks n (Fin m)) (i j : Fin n) (a b : Fin m) :
    reflect X (i,a) (j,b) = if i = j then -X (i,a) (j,b) else X (i,a) (j,b) := by
  by_cases h : i = j
  · subst j
    simp [reflect, assemble, block]
  · simp [reflect, assemble, block, h]

example (n m : ℕ) : levelNorm n m = sSup (Set.range fun X : Blocks n (Fin m) =>
    norm4 (reflect X) / norm4 X) := rfl

example (n : ℕ) (hn : 12 ≤ n) :
    IsLUB {v : ℝ | ∃ m : ℕ, 0 < m ∧ v = levelNorm n m}
      (Real.sqrt (1 + Real.sqrt 2)) ∧
    ∀ m : ℕ, 0 < m → levelNorm n m < Real.sqrt (1 + Real.sqrt 2) :=
  fixed_symbol hn

example (n : ℕ) (hn : 12 ≤ n) (m : ℕ) (c : ℝ) (hc : c < Real.sqrt (1 + Real.sqrt 2)) :
    ∃ k : ℕ, m < k ∧ c < levelNorm n k ∧
      ∀ j : ℕ, j ≤ m → levelNorm n j < levelNorm n k :=
  escape_cutoff hn m hc

-- At exponent 4/3 the Gram eigenvalues are squared singular values.
example (n m : ℕ) (Y : Blocks n (Fin m)) :
    norm43 Y = (Real.sqrt (Real.sqrt (∑ i,
      ((isHermitian_conjTranspose_mul_self Y).eigenvalues i ^ ((3:ℝ)⁻¹))^2)))^3 := rfl

example (n m : ℕ) : level43 n m = sSup (Set.range fun Y : Blocks n (Fin m) =>
    norm43 (reflect Y) / norm43 Y) := rfl

example (n m : ℕ) : level43 n m = levelNorm n m := level_duality n m

example (n : ℕ) (hn : 12 ≤ n) :
    IsLUB {v : ℝ | ∃ m : ℕ, 0 < m ∧ v = level43 n m}
      (Real.sqrt (1 + Real.sqrt 2)) ∧
    ∀ m : ℕ, 0 < m → level43 n m < Real.sqrt (1 + Real.sqrt 2) :=
  fixed_symbol_dual hn

open Filter

example : ∃ m : ℕ → ℕ,
    (∀ j : ℕ, 1 < m j ∧
      levelNorm (12+j) (m j-1) < levelNorm (12+j) (m j) ∧
      level43 (12+j) (m j-1) < level43 (12+j) (m j)) ∧
    Tendsto (fun j => Real.log (m j : ℝ) / Real.sqrt ((12+j : ℕ) : ℝ)) atTop atTop :=
  growing_jumps

-- Independent reconstruction of the symbol as a general Schur product.
-- The output is a matrix of arbitrarily large complex blocks.
private def bySymbol {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (X : Blocks n (Fin m)) :
    Blocks n (Fin m) := Matrix.of fun i j => A i.1 j.1 * X i j

private def signMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i = j then -1 else 1

private theorem signs_match {n m : ℕ} (X : Blocks n (Fin m)) :
    bySymbol (signMatrix n) X = reflect X := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i = j <;> simp [bySymbol,signMatrix,reflect,assemble,block,h]

private def amplitude {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (m : ℕ)
    (N : Blocks n (Fin m) → ℝ) : ℝ :=
  sSup (Set.range fun X : Blocks n (Fin m) => N (bySymbol A X) / N X)

-- A single matrix defeats every proposed finite index, at both exponents.
example (n : ℕ) (hn : 12 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, ∀ m : ℕ, 0 < m →
      ∃ k : ℕ, m < k ∧ amplitude A m norm4 < amplitude A k norm4 ∧
        amplitude A m norm43 < amplitude A k norm43 := by
  refine ⟨signMatrix n,?_⟩
  intro m _
  obtain ⟨k,hk,h,_⟩ := escape_cutoff hn m (level_spec n m).1
  refine ⟨k,hk,?_,?_⟩
  · simp only [amplitude,signs_match]
    exact h
  · simp only [amplitude,signs_match]
    change level43 n m < level43 n k
    simpa only [level_duality] using h

-- No abstract rank hypothesis remains in the estimate at an actual level.
example (n m : ℕ) (hn : 12 ≤ n) (hm : 1 ≤ m) :
    0 < 3+2*Real.sqrt 2 - levelNorm n m ^ 4 ∧
      3+2*Real.sqrt 2 - levelNorm n m ^ 4 < 250 / (m:ℝ)^4 :=
  quantitative_level hn hm

example (n m : ℕ) (hn : 12 ≤ n) (hm : 1 ≤ m) :
    0 < 3+2*Real.sqrt 2 - level43 n m ^ 4 ∧
      3+2*Real.sqrt 2 - level43 n m ^ 4 < 250 / (m:ℝ)^4 :=
  quantitative_dual hn hm

-- This scalar implication is conditional. The unconditional results follow below.
example (a e z eps F x y : ℝ)
    (ha : 0<a) (hz : 0≤z)
    (lo : a^2/10-7*a*e ≤ z^2) (hi : z ≤ 11*a/100+10*e)
    (res : e ≤ 15*eps) (sq : 36*eps^2 ≤ F)
    (input : x ≤ 4096*(a+eps)^2) (pos : 0<x)
    (cert : 2*F=(Real.sqrt 2-1)*((3+2*Real.sqrt 2)*x-y)) :
    y/x < 3+2*Real.sqrt 2-1/100000000 :=
  eleven_gap_of_estimates a e z eps F x y ha hz lo hi res sq input pos cert

example : ∃ X : B (Fin 99), 0 < moment X ∧
    582842712/100000000 < moment (reflect X) / moment X := witness_99

example : 3+2*Real.sqrt 2 - 1/100000000 < 582842712/100000000 := gap_threshold

-- No residual estimate or spectral hypothesis is assumed in these statements.
example (n m : ℕ) (hn : n ≤ 11) (X : Blocks n (Fin m)) :
    moment (reflect X) ≤ (3+2*Real.sqrt 2-1/100000000)*moment X :=
  Gap.matrix_gap hn X

example (n m : ℕ) (hn : n ≤ 11) :
    levelNorm n m ^ 4 ≤ 3+2*Real.sqrt 2-1/100000000 ∧
    level43 n m ^ 4 ≤ 3+2*Real.sqrt 2-1/100000000 :=
  ⟨Gap.level_gap hn m,Gap.dual_gap hn m⟩

example (n : ℕ) (hn : n ≤ 11) :
    (sSup {v : ℝ | ∃ m : ℕ, 0 < m ∧ v = levelNorm n m})^4 < 582842712/100000000 ∧
    582842712/100000000 < levelNorm 12 99 ^ 4 ∧
    (sSup {v : ℝ | ∃ m : ℕ, 0 < m ∧ v = level43 n m})^4 < 582842712/100000000 ∧
    582842712/100000000 < level43 12 99 ^ 4 :=
  Gap.separation hn

example (n : ℕ) :
    (sSup {v : ℝ | ∃ m : ℕ, 0 < m ∧ v = levelNorm n m} = Real.sqrt (1+Real.sqrt 2) ↔ 12 ≤ n) ∧
    (sSup {v : ℝ | ∃ m : ℕ, 0 < m ∧ v = level43 n m} = Real.sqrt (1+Real.sqrt 2) ↔ 12 ≤ n) :=
  Gap.threshold n

-- The eleven-block theorem has no spectral or commutation assumptions on X.
example (m : ℕ) (X : Blocks 11 (Fin m)) :
    let a := optimalParameter 11
    moment (reflect X) ≤ ((a*(a^2+30)+90)/(a*(a^2+30)-90))*moment X :=
  Exact.sharp_moment X

example (m : ℕ) (hm : 0 < m) :
    let a := optimalParameter 11
    levelNorm 11 m ^ 4=(a*(a^2+30)+90)/(a*(a^2+30)-90) ∧
    level43 11 m ^ 4=(a*(a^2+30)+90)/(a*(a^2+30)-90) :=
  Exact.all_levels m hm

example (m : ℕ) (hm : 0 < m) :
    levelNorm 11 m=levelNorm 11 1 ∧ level43 11 m=level43 11 1 :=
  Exact.stable m hm

example :
    sSup {v : ℝ | ∃ m : ℕ, 0 < m ∧ v = levelNorm 11 m}=levelNorm 11 1 ∧
    sSup {v : ℝ | ∃ m : ℕ, 0 < m ∧ v = level43 11 m}=level43 11 1 :=
  Exact.supremum_attained

example : ∃ X : Blocks 12 (Fin 5), 0 < moment X ∧
    moment (reflect X) / moment X = 75730247446207/12993489345267 :=
  Exact.witness_five

example :
    sSup {v : ℝ | ∃ m : ℕ, 0 < m ∧ v = levelNorm 11 m} ^ 4 < 5828322/1000000 ∧
    5828322/1000000 < levelNorm 12 5 ^ 4 ∧
    sSup {v : ℝ | ∃ m : ℕ, 0 < m ∧ v = level43 11 m} ^ 4 < 5828322/1000000 ∧
    5828322/1000000 < level43 12 5 ^ 4 :=
  Exact.separation_five

-- The trace reflection acts on every square complex matrix.
example {ι : Type} [Fintype ι] [DecidableEq ι] (X : M ι)
    (hn : Fintype.card ι ≤ 53) (z : ℂ) (ht : X.trace=z*(Fintype.card ι:ℂ)) :
    moment (X-(2*z) • (1 : M ι)) ≤ Exact.ratio*moment X :=
  Small.trace_bound X hn z ht

example : Fintype.card Small.N=54 ∧ ∃ (X : M Small.N) (z : ℂ),
    X.trace=z*(Fintype.card Small.N:ℂ) ∧
    Exact.ratio*moment X < moment (X-(2*z) • (1 : M Small.N)) :=
  Small.trace_54

-- For the block reflection, the common scale and support matter.
example {m : ℕ} (hm : m ≤ 4) (X U : B (Fin m)) (hu : Uᴴ*U=1) (z : ℂ)
    (diag : ∀ i, block X i i=z • block U i i)
    (off : ∀ i j, i ≠ j → block U i j=0) :
    moment (reflect X) ≤ Exact.ratio*moment X :=
  Small.four_levels hm X U hu z diag off

example {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (V W : Matrix (Fin 12 × Fin m) κ ℂ) (hv : Vᴴ*V=1) (hw : Wᴴ*W=1)
    (hn : Fintype.card κ ≤ 53) (Y : M κ) (z : ℂ)
    (diag : ∀ i, block (V*Y*Wᴴ) i i=z • block (V*Wᴴ) i i)
    (off : ∀ i j, i ≠ j → block (V*Wᴴ) i j=0) :
    moment (reflect (V*Y*Wᴴ)) ≤ Exact.ratio*moment (V*Y*Wᴴ) :=
  Small.block_support V W hv hw hn Y z diag off

-- The rectangular coupling may have arbitrary complex entries.
example {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : M ι) (Z : Matrix ι κ ℂ) (B : M κ)
    (hn : Fintype.card ι ≤ 53) (hm : Fintype.card κ ≤ 53)
    (p q : ℂ) (ha : A.trace=p*(Fintype.card ι:ℂ)) (hb : B.trace=q*(Fintype.card κ:ℂ)) :
    moment (Matrix.fromBlocks (A-(2*p) • (1:M ι)) Z 0 (B-(2*q) • (1:M κ))) +
      (Exact.ratio-1)*moment Z/2 ≤ Exact.ratio*moment (Matrix.fromBlocks A Z 0 B) :=
  Mixing.one_way A Z B hn hm p q ha hb

example {m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : M ι) (Z : Matrix ι κ ℂ) (B : M κ)
    (V W : Matrix (Fin 12 × Fin m) (ι ⊕ κ) ℂ) (hv : Vᴴ*V=1) (hw : Wᴴ*W=1)
    (hn : Fintype.card ι ≤ 53) (hm : Fintype.card κ ≤ 53)
    (p q : ℂ) (ha : A.trace=p*(Fintype.card ι:ℂ)) (hb : B.trace=q*(Fintype.card κ:ℂ))
    (pin : bd (fun i => block (V*Mixing.upper A Z B*Wᴴ) i i) =
      V*Mixing.upper (p • (1:M ι)) 0 (q • (1:M κ))*Wᴴ) :
    moment (reflect (V*Mixing.upper A Z B*Wᴴ)) + (Exact.ratio-1)*moment Z/2 ≤
      Exact.ratio*moment (V*Mixing.upper A Z B*Wᴴ) :=
  Mixing.mixed_blocks A Z B V W hv hw hn hm p q ha hb pin

-- The several-scale result is stated directly in terms of the pinching.
example {m : ℕ} (hm : m ≤ 4) (X : B (Fin m)) :
    let D := bd (fun i => block X i i)
    D*Dᴴ*X=X*(Dᴴ*D) → moment (reflect X) ≤ Exact.ratio*moment X :=
  Mixing.no_mixing hm X

-- When both corners are nonzero only the signed four-cycle can give a gain.
example {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B : M κ)
    (hn : Fintype.card ι ≤ 53) (hm : Fintype.card κ ≤ 53)
    (p q : ℂ) (ha : A.trace=p*(Fintype.card ι:ℂ)) (hb : B.trace=q*(Fintype.card κ:ℂ)) :
    let A' := A-(2*p) • (1:M ι)
    let B' := B-(2*q) • (1:M κ)
    moment (Matrix.fromBlocks A' Z W B')-Exact.ratio*moment (Matrix.fromBlocks A Z W B) ≤
      4*(((Zᴴ*A')*(Wᴴ*B')).trace.re-Exact.ratio*((Zᴴ*A)*(Wᴴ*B)).trace.re) :=
  Mixing.two_way A Z W B hn hm p q ha hb

example {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B : M κ)
    (hn : Fintype.card ι ≤ 53) (hm : Fintype.card κ ≤ 53)
    (p q : ℂ) (ha : A.trace=p*(Fintype.card ι:ℂ)) (hb : B.trace=q*(Fintype.card κ:ℂ)) :
    let A' := A-(2*p) • (1:M ι)
    let B' := B-(2*q) • (1:M κ)
    moment (Matrix.fromBlocks A' Z W B') ≤ Exact.ratio*moment (Matrix.fromBlocks A Z W B) ∨
    moment (Matrix.fromBlocks A' Z (-W) B') ≤ Exact.ratio*moment (Matrix.fromBlocks A Z (-W) B) :=
  Mixing.either_sign A Z W B hn hm p q ha hb

-- Exact maximization over a common scale and a relative phase.
example {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A A' : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B B' : M κ)
    (hd : 0 ≤ Cut.deficit A A' B B') :
    (∃ (t : ℝ) (u : ℂ), Complex.normSq u=1 ∧
      0 < Cut.excess A A' ((t:ℂ) • Z) (((t:ℂ)*u) • W) B B') ↔
      0 < Cut.peak A A' Z W B B' ∧
      4*Cut.tail Z W*Cut.deficit A A' B B' < Cut.peak A A' Z W B B'^2 :=
  Cut.family_test A A' Z W B B' hd

-- No restriction on the twelve diagonal blocks or the off-diagonal entries.
example (m : ℕ) :
    (∃ X : B (Fin m), Exact.ratio*moment X < moment (reflect X)) ↔
    ∃ (A : Blocks 11 (Fin m)) (Z : Matrix (Cut.Left m) (Cut.Right m) ℂ)
      (W : Matrix (Cut.Right m) (Cut.Left m) ℂ) (D : M (Cut.Right m)),
      0 < Cut.peak A (reflect A) Z W D (-D) ∧
      4*Cut.tail Z W*Cut.deficit A (reflect A) D (-D) <
        Cut.peak A (reflect A) Z W D (-D)^2 :=
  Cut.cut_test m

example : (∃ m : ℕ, 1 ≤ m ∧ m ≤ 4 ∧
    ∃ X : B (Fin m), Exact.ratio*moment X < moment (reflect X)) ↔ Cut.candidate 4 :=
  Cut.through_four

example : Cut.candidate 5 := Cut.at_five

-- Improvement forces a large relative gain on the two connecting rectangles.
example {m : ℕ} (A : Blocks 11 (Fin m)) (Z : Matrix (Cut.Left m) (Cut.Right m) ℂ)
    (W : Matrix (Cut.Right m) (Cut.Left m) ℂ) (D : M (Cut.Right m))
    (h : Exact.ratio*moment (Matrix.fromBlocks A Z W D) <
      moment (Matrix.fromBlocks (reflect A) Z W (-D))) :
    2*Exact.ratio*Cut.energy A Z W < 3*Cut.energy (reflect A) Z W :=
  Cut.required_energy A Z W D (sub_pos.mpr h)

example {m : ℕ} (s : ℝ) (i j : Fin 11) (x y : Fin m) :
    Cut.core m s (i,x) (j,y) = if x=y then (if i=j then (s:ℂ) else 1) else 0 :=
  Cut.core_entry s i j x y

-- Arbitrary last row and column of blocks, including the last diagonal block.
example {m : ℕ} (Z : Matrix (Cut.Left m) (Cut.Right m) ℂ)
    (W : Matrix (Cut.Right m) (Cut.Left m) ℂ) (D : M (Cut.Right m)) :
    moment (Matrix.fromBlocks (Cut.core m Exact.par) Z W (-D)) ≤
      Exact.ratio*moment (Matrix.fromBlocks (Cut.core m (-Exact.par)) Z W D) :=
  Cut.core_extension Z W D

-- Normalized two-point law. Optimality is within the rank 5/49 construction.
example : 0 < Cut.rootFive ∧ 3*Cut.rootFive^4+1470*Cut.rootFive^2=534345 :=
  Cut.root_spec

example (t v : ℝ) :
    Cut.den (-t) v / Cut.den t v ≤ Cut.bestFive ∧
    (Cut.den (-t) v / Cut.den t v = Cut.bestFive ↔ t=Cut.rootFive ∧ v=0) :=
  ⟨Cut.best_pair t v,Cut.pair_unique t v⟩

example : ∃ X : B (Fin 5), 0 < moment X ∧
    moment (reflect X)/moment X=Cut.bestFive :=
  Cut.optimal_five_witness

end Blocks

section TransitionCheck
open LEMA.Schur.SchattenFour.Reflection.Twelve

-- Expand the joint assertion to check its numerical cut, exact ratio and quantifiers.
example (n m : ℕ) (hn : n ≤ 11) (hm : 0 < m) :
    let a := optimalParameter 11
    let r := (a*(a^2+30)+90)/(a*(a^2+30)-90)
    let claim := fun L : ℕ → ℕ → ℝ =>
      L n m ^ 4 ≤ L 11 m ^ 4 ∧ L 11 m ^ 4 = r ∧
      r < 5828322/1000000 ∧ 5828322/1000000 < L 12 5 ^ 4 ∧
      IsLUB {v : ℝ | ∃ k : ℕ, 0 < k ∧ v = L 12 k} (Real.sqrt (1 + Real.sqrt 2)) ∧
      ∀ k : ℕ, 0 < k → L 12 k < Real.sqrt (1 + Real.sqrt 2)
    claim levelNorm ∧ claim level43 :=
  eleven_twelve_transition hn hm

end TransitionCheck
end LEMA.Review
