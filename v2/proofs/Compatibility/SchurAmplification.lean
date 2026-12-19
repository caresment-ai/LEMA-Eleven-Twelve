import Compatibility.SchurAmplificationLower
import Compatibility.SchurAmplificationUpper

open Matrix Filter Topology
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve

set_option maxHeartbeats 1400000

/-- The symbol is -1 on the diagonal of a 12 by 12 square and +1 elsewhere.
At level m each symbol entry acts on a full m by m block. -/
def boundAt (m : ℕ) (C : ℝ) : Prop :=
  ∀ X : B (Fin m), moment (reflect X) ≤ C * moment X

theorem finite_indices {C : ℝ} (h : ∀ m : ℕ, boundAt m C) : Uniform C := by
  intro ι ft de X
  let e := Equiv.prodCongr (Equiv.refl I) (Fintype.equivFin ι)
  have he : reflect (Matrix.reindex e e X) = Matrix.reindex e e (reflect X) := by
    ext ⟨i,x⟩ ⟨j,y⟩
    by_cases ij : i=j <;> simp [e,reflect,assemble,block,Matrix.reindex_apply,ij]
  have z := h (Fintype.card ι) (Matrix.reindex e e X)
  rw [he,reindex_moment,reindex_moment] at z
  exact z

/-- Least common fourth-power bound across all finite amplifications. -/
theorem sharp_twelve :
    IsLeast {C : ℝ | ∀ m : ℕ, boundAt m C} (3+2*Real.sqrt 2) := by
  constructor
  · intro m X
    obtain ⟨C,hC,h⟩ := strict_level 12 (Fin m)
    exact (h X).trans (mul_le_mul_of_nonneg_right hC.le (moment_nonneg X))
  · intro C h
    exact sharp_lower (finite_indices h)

/-- No finite matrix level gives the completely bounded norm.
Every fixed level admits a strict upper bound beaten at another finite level. -/
theorem no_finite_level (m : ℕ) :
    ∃ C : ℝ, boundAt m C ∧ C < 3+2*Real.sqrt 2 ∧
      ∃ k : ℕ, ∃ X : B (Fin k), C * moment X < moment (reflect X) := by
  obtain ⟨C,hC,h⟩ := strict_level 12 (Fin m)
  refine ⟨C,h,hC,?_⟩
  by_contra! contra
  exact hC.not_ge (sharp_twelve.2 (show ∀ k, boundAt k C from contra))

/-- The same optimal bound in ordinary norm units. -/
theorem sharp_twelve_norm :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ d (X : B (Fin d)), norm4 (reflect X) ≤ C*norm4 X}
      (Real.sqrt (1+Real.sqrt 2)) := by
  let F := Real.sqrt (1+Real.sqrt 2)
  have hF : F^4 = 3+2*Real.sqrt 2 := by
    have h : F^2=1+Real.sqrt 2 := Real.sq_sqrt (by positivity)
    rw [show F^4=(F^2)^2 by ring, h]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hpos : 0 ≤ F := Real.sqrt_nonneg _
  constructor
  · refine ⟨hpos, ?_⟩
    intro d X
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (mul_nonneg hpos (show 0 ≤ norm4 X from Real.sqrt_nonneg _))
    rw [mul_pow, hF]
    rw [norm4_pow_four,norm4_pow_four]
    exact sharp_twelve.1 d X
  · rintro C ⟨hc, hb⟩
    have hC : 3+2*Real.sqrt 2 ≤ C^4 := sharp_twelve.2 (by
      intro d X
      simpa only [mul_pow,norm4_pow_four] using pow_le_pow_left₀ (show 0 ≤ norm4 (reflect X) from Real.sqrt_nonneg _) (hb d X) 4)
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) hc
    change F^4 ≤ C^4
    rw [hF]
    exact hC

/-- Scalar arithmetic for the compression estimate. Here r is a common
projection rank and d is the dimension of the support. -/
theorem rank_invariant (r d : ℝ) :
    (12*(11*r-d))^2-12*(12*(11*r-d))*(12*r-d)+12*(12*r-d)^2 =
       (12*r)^2-12*(12*r)*d+12*d^2 := by ring

theorem probability_deficit (r d p q : ℝ) (hp : 12*r*p=d)
    (hi : (12*r)^2-12*(12*r)*d+12*d^2=12) (hq : 1-12*q+12*q^2=0) :
    144*r^2*(q-p)*(1-q-p)=1 := by
  subst d
  linear_combination hi/12 - 12*r^2*hq

/-- Exact loss for the two spectral values. The equality is polynomial
and does not require the probability to lie in the unit interval. -/
theorem two_point_deficit (q s u : ℝ) (hs : s^2=2) (hu : u^2=3) :
    let x := 1-s-u
    let y := 1-s+u
    let z := mean q x y
    law q x y = 24*(s-1)+(40-32*s)*z ∧
    (3+2*s)*law q x y-reflectedLaw q x y =
      16*(z-1)^2*(z^2+(3*s-1)*z+3) := by
  intro x y z
  have hx : x^2 = (2-2*s)*x+2*s := by
    dsimp [x]
    linear_combination hu - hs
  have hy : y^2 = (2-2*s)*y+2*s := by
    dsimp [y]
    linear_combination hu - hs
  have hz : q*x+(1-q)*y = z := rfl
  have sq : q*x^2+(1-q)*y^2 = (2-2*s)*z+2*s := by
    linear_combination q*hx + (1-q)*hy + (2-2*s)*hz
  have cube : q*x^3+(1-q)*y^3 = (12-6*s)*z+4*s-8 := by
    linear_combination q*x*hx + (1-q)*y*hy + (2-2*s)*sq + 2*s*hz + 4*(z-1)*hs
  have fourth : law q x y = 24*(s-1)+(40-32*s)*z := by
    unfold law
    linear_combination q*x^2*hx + (1-q)*y^2*hy + (2-2*s)*cube + 2*s*sq + (8*z-4)*hs
  have expand : reflectedLaw q x y = law q x y - 8*z*(q*x^3+(1-q)*y^3)
      + 24*z^2*(q*x^2+(1-q)*y^2) - 16*z^4 := by
    change law q (x-2*z) (y-2*z) = _
    unfold law
    linear_combination (-32*z^3)*hz
  refine ⟨fourth, ?_⟩
  rw [expand,fourth,cube,sq]
  linear_combination (48-64*z)*hs

/-- Scalar part of the approximation estimate. The matrix construction
supplies the rank identities and realizes the quotient at level r.
The chosen block size m satisfies m < 10r. -/
theorem rate_of_ranks (r d m q c : ℝ) (_hr : 0<r) (hm : 0<m) (hscale : m<10*r)
    (hp : 12*r*q=d) (hi : (12*r)^2-12*(12*r)*d+12*d^2=12)
    (hc : 2*Real.sqrt 3*c=Real.sqrt 3-Real.sqrt 2)
    (hq : 1/12≤q) (hqc : q≤c) (hc1 : c<1/10) :
    let x := 1-Real.sqrt 2-Real.sqrt 3
    let y := 1-Real.sqrt 2+Real.sqrt 3
    0 < law q x y ∧
      3+2*Real.sqrt 2-reflectedLaw q x y / law q x y < 250 / m^4 := by
  intro x y
  let s := Real.sqrt 2
  let u := Real.sqrt 3
  let z := mean q x y
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have hu : u^2=3 := Real.sq_sqrt (by norm_num)
  have sp : 0<s := Real.sqrt_pos.2 (by norm_num)
  have up : 0<u := Real.sqrt_pos.2 (by norm_num)
  change 2*u*c=u-s at hc
  have poly : 1-12*c+12*c^2=0 := by
    linear_combination hs - (1-2*c)^2*hu - (u*(1-2*c)+s)*hc
  have gap := probability_deficit r d q c hp hi poly
  have scaled : r^2*(c-q) ≤ 5/576 := by
    have pos : 0 ≤ r^2*(c-q) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hqc)
    have h := mul_le_mul_of_nonneg_left (show (4:ℝ)/5 ≤ 1-c-q by linarith) pos
    linarith only [gap,h]
  have sl : 707/500 < s := by nlinarith only [sp,hs]
  have sh : s < 283/200 := by nlinarith only [sp,hs]
  have uh : u < 87/50 := by nlinarith only [up,hu]
  have hz : z = 1+2*u*(c-q) := by
    change q*(1-s-u)+(1-q)*(1-s+u) = _
    linear_combination -hc
  have zl : 1 ≤ z := by nlinarith only [hz,mul_nonneg up.le (sub_nonneg.mpr hqc)]
  have zh : z ≤ 26/25 := by
    linarith only [hz,hc,sl,uh,mul_le_mul_of_nonneg_left hq up.le]
  have zp : 0 ≤ z := by linarith
  have quad : z^2+(3*s-1)*z+3 ≤ 15/2 := by
    nlinarith only [pow_le_pow_left₀ zp zh 2,
      mul_le_mul (show 3*s-1 ≤ (3:ℝ)*(283/200)-1 by linarith) zh zp (by norm_num)]
  obtain ⟨formula,loss⟩ := two_point_deficit q s u hs hu
  change law q x y = 24*(s-1)+(40-32*s)*z at formula
  have lower : 22/5 < law q x y := by
    linarith only [formula,sl,zh,mul_le_mul_of_nonneg_right sh.le zp]
  have val : 0 < law q x y := by linarith
  have eq : (3+2*s)*law q x y-reflectedLaw q x y =
      192*(c-q)^2*(z^2+(3*s-1)*z+3) := by
    change _ = 16*(z-1)^2*(z^2+(3*s-1)*z+3) at loss
    rw [loss,show z-1=2*u*(c-q) by linarith only [hz]]
    linear_combination 64*(c-q)^2*(z^2+(3*s-1)*z+3)*hu
  have bd : m^2*(c-q) ≤ 125/144 := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hscale.le 2)
      (sub_nonneg.mpr hqc)
    linarith only [h,scaled]
  have small := pow_le_pow_left₀ (mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hqc)) bd 2
  have hprod : m^4*((3+2*s)*law q x y-reflectedLaw q x y) < 250*law q x y := by
    rw [eq]
    linarith only [lower,small,mul_le_mul_of_nonneg_left quad (sq_nonneg (m^2*(c-q)))]
  refine ⟨val, ?_⟩
  change 3+2*s-reflectedLaw q x y / law q x y < 250 / m^4
  have quotient : 3+2*s-reflectedLaw q x y / law q x y =
      ((3+2*s)*law q x y-reflectedLaw q x y) / law q x y := by
    rw [sub_div,mul_div_cancel_right₀ _ val.ne']
  rw [quotient]
  exact (div_lt_div_iff₀ val (pow_pos hm 4)).2 (by linarith only [hprod])

/-! The diagonal sign symbol at every order n ≥ 12.
The block size and the symbol order are separate parameters. -/

private def padIndex (k t m : ℕ) :
    (Fin k × Fin m ⊕ Fin t × Fin m) ≃ (Fin (k+t) × Fin m) :=
  let split : (Fin k × Fin m ⊕ Fin t × Fin m) ≃ ((Fin k ⊕ Fin t) × Fin m) :=
    { toFun := Sum.elim (fun p => (Sum.inl p.1,p.2)) (fun p => (Sum.inr p.1,p.2))
      invFun := fun p => Sum.elim (fun a => Sum.inl (a,p.2)) (fun b => Sum.inr (b,p.2)) p.1
      left_inv := by intro x; cases x <;> rfl
      right_inv := by rintro ⟨a|b,i⟩ <;> rfl }
  split.trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl _))

private def addZeros {k m : ℕ} (t : ℕ) (X : Blocks k (Fin m)) :
    M (Fin k × Fin m ⊕ Fin t × Fin m) :=
  Matrix.fromBlocks X 0 0 0

private theorem zeros_moment {k m : ℕ} (t : ℕ) (X : Blocks k (Fin m)) :
    moment (addZeros t X) = moment X := by
  have tr (A : Blocks k (Fin m)) : (addZeros t A).trace=A.trace := by
    simp [addZeros,Matrix.trace,Matrix.diag,Fintype.sum_sum_type]
  have sq : ((addZeros t X)ᴴ * addZeros t X)^2 = addZeros t ((Xᴴ * X)^2) := by
    simp [addZeros,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,pow_two]
  rw [moment,sq,tr,moment]

/-- Enlarge the symbol without changing either of the two norms.
The same isometry on block indices works before and after the sign change. -/
theorem extend_order {k n m : ℕ} (hn : k ≤ n) (X : Blocks k (Fin m)) :
    ∃ Y : Blocks n (Fin m), norm4 Y = norm4 X ∧
      norm4 (reflect Y) = norm4 (reflect X) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  let e := padIndex k t m
  let pad (A : Blocks k (Fin m)) := Matrix.reindex e e (addZeros t A)
  have keep (A : Blocks k (Fin m)) : norm4 (pad A)=norm4 A := by
    simp only [norm4,pad,reindex_moment,zeros_moment]
  have sign {d : ℕ} (Z : Blocks d (Fin m)) (p q : Fin d × Fin m) :
      reflect Z p q = if p.1=q.1 then -Z p q else Z p q := by
    obtain ⟨i,a⟩ := p
    obtain ⟨j,b⟩ := q
    by_cases h : i=j <;> simp [reflect,assemble,block,h]
  have at_e (A : Blocks k (Fin m)) (p q : Fin k × Fin m ⊕ Fin t × Fin m) :
      pad A (e p) (e q) = addZeros t A p q := by
    simp only [pad,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  have commute : reflect (pad X)=pad (reflect X) := by
    ext a b
    obtain ⟨p,rfl⟩ := e.surjective a
    obtain ⟨q,rfl⟩ := e.surjective b
    rw [sign,at_e,at_e]
    rcases p with ⟨i,x⟩|⟨i,x⟩ <;> rcases q with ⟨j,y⟩|⟨j,y⟩
    · have h : (e (Sum.inl (i,x))).1=(e (Sum.inl (j,y))).1 ↔ i=j := by
        change finSumFinEquiv (Sum.inl i : Fin k ⊕ Fin t) =
          finSumFinEquiv (Sum.inl j : Fin k ⊕ Fin t) ↔ i=j
        constructor
        · intro h'
          exact Sum.inl.inj (finSumFinEquiv.injective h')
        · intro h'
          subst j
          rfl
      rw [if_congr h rfl rfl]
      change (if i=j then -X (i,x) (j,y) else X (i,x) (j,y)) = reflect X (i,x) (j,y)
      exact (sign X (i,x) (j,y)).symm
    · simp [addZeros]
    · simp [addZeros]
    · simp [addZeros]
  exact ⟨pad X,keep X,by rw [commute,keep]⟩

theorem extend_symbol {n m : ℕ} (hn : 12 ≤ n) (X : B (Fin m)) :
    ∃ Y : Blocks n (Fin m), norm4 Y = norm4 X ∧
      norm4 (reflect Y) = norm4 (reflect X) :=
  extend_order hn X

/-- At each level take the supremum of the actual Schatten-four ratios.
Division at zero contributes just zero, also in the empty level. -/
def levelNorm (n m : ℕ) : ℝ :=
  sSup (Set.range fun X : Blocks n (Fin m) => norm4 (reflect X) / norm4 X)

private theorem fourth_limit :
    (Real.sqrt (1+Real.sqrt 2))^4 = 3+2*Real.sqrt 2 := by
  rw [show (4 : ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- A single strict cap works simultaneously for every input at this level. -/
theorem level_cap (n m : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ c < Real.sqrt (1+Real.sqrt 2) ∧
      ∀ X : Blocks n (Fin m), norm4 (reflect X) / norm4 X ≤ c := by
  obtain ⟨C,hC,h⟩ := strict_level n (Fin m)
  let d := max 0 C
  have hd : 0 ≤ d := le_max_left _ _
  have small : d < 3+2*Real.sqrt 2 := max_lt (by positivity) hC
  let c := Real.sqrt (Real.sqrt d)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc4 : c^4=d := by
    unfold c
    rw [show (4 : ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hd]
  refine ⟨c,hc,?_,?_⟩
  · by_contra! hle
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 4
    rw [hc4,fourth_limit] at hh
    exact small.not_ge hh
  · intro X
    rcases (show 0 ≤ norm4 X from Real.sqrt_nonneg _).eq_or_lt with hz | hp
    · rw [← hz,div_zero]; exact hc
    apply (div_le_iff₀ hp).2
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (mul_nonneg hc hp.le)
    rw [mul_pow,hc4,norm4_pow_four,norm4_pow_four]
    exact (h X).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (moment_nonneg X))

theorem level_spec (n m : ℕ) :
    levelNorm n m < Real.sqrt (1+Real.sqrt 2) ∧
    ∀ X : Blocks n (Fin m), norm4 (reflect X) / norm4 X ≤ levelNorm n m := by
  obtain ⟨c,_,hc,h⟩ := level_cap n m
  let f := fun X : Blocks n (Fin m) => norm4 (reflect X) / norm4 X
  have hbound : c ∈ upperBounds (Set.range f) := by
    rintro _ ⟨X,rfl⟩
    exact h X
  have lub := isLUB_csSup (Set.range_nonempty f) (show BddAbove (Set.range f) from ⟨c,hbound⟩)
  exact ⟨(lub.2 hbound).trans_lt hc,fun X => lub.1 (Set.mem_range_self X)⟩

private theorem better_level {n : ℕ} (hn : 12 ≤ n) {c : ℝ}
    (hc : 0 ≤ c) (hlt : c < Real.sqrt (1+Real.sqrt 2)) :
    ∃ k : ℕ, c < levelNorm n k := by
  by_contra! all
  apply hlt.not_ge
  apply sharp_twelve_norm.2
  refine ⟨hc,?_⟩
  intro k X
  obtain ⟨Y,hY,hr⟩ := extend_symbol hn X
  have hh := ((level_spec n k).2 Y).trans (all k)
  rw [hr,hY] at hh
  rcases (show 0 ≤ norm4 X from Real.sqrt_nonneg _).eq_or_lt with hz | hp
  · have u := sharp_twelve_norm.1.2 k X
    rw [← hz,mul_zero] at u ⊢
    exact u
  exact (div_le_iff₀ hp).1 hh

/-- A later level beats *every* level up to any proposed cutoff, even
if the cutoff itself is not a strict increase over the preceding level. -/
theorem escape_cutoff {n : ℕ} (hn : 12 ≤ n) (m : ℕ) {c : ℝ}
    (hc : c < Real.sqrt (1+Real.sqrt 2)) :
    ∃ k : ℕ, m < k ∧ c < levelNorm n k ∧
      ∀ j : ℕ, j ≤ m → levelNorm n j < levelNorm n k := by
  have caps (s : ℕ) : ∃ d : ℝ, d < Real.sqrt (1+Real.sqrt 2) ∧
      ∀ j : ℕ, j ≤ s → levelNorm n j ≤ d := by
    induction s with
    | zero =>
      refine ⟨_,(level_spec n 0).1,?_⟩
      intro j hj
      have hz : j=0 := by omega
      subst j
      exact le_rfl
    | succ s ih =>
      obtain ⟨d,hd,h⟩ := ih
      refine ⟨max d (levelNorm n (s+1)),max_lt hd (level_spec n (s+1)).1,?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with he|hl
      · rw [he]; exact le_max_right _ _
      · exact (h j (by omega)).trans (le_max_left _ _)
  obtain ⟨d,hd,h⟩ := caps m
  obtain ⟨k,hk⟩ := better_level hn (le_max_left 0 (max c d))
    (max_lt (by positivity) (max_lt hc hd))
  have hd' := (le_max_right c d).trans (le_max_right 0 (max c d))
  have win (j : ℕ) (hj : j ≤ m) := ((h j hj).trans hd').trans_lt hk
  exact ⟨k,lt_of_not_ge (fun hkm => (lt_irrefl _) (win k hkm)),
    ((le_max_left c d).trans (le_max_right _ _)).trans_lt hk,win⟩

/-- The nonattainment statement in norm units, with only positive block
sizes in the supremum and no restriction on the complex inputs. -/
theorem fixed_symbol {n : ℕ} (hn : 12 ≤ n) :
    IsLUB {v : ℝ | ∃ m : ℕ, 0 < m ∧ v = levelNorm n m}
      (Real.sqrt (1+Real.sqrt 2)) ∧
    ∀ m : ℕ, 0 < m → levelNorm n m < Real.sqrt (1+Real.sqrt 2) := by
  refine ⟨⟨?_,?_⟩,fun m _ => (level_spec n m).1⟩
  · rintro _ ⟨m,_,rfl⟩
    exact (level_spec n m).1.le
  · intro c hc
    by_contra! h
    obtain ⟨k,hk,hw,_⟩ := escape_cutoff hn 0 h
    exact hw.not_ge (hc (show levelNorm n k ∈ {v : ℝ | ∃ m : ℕ, 0 < m ∧ v = levelNorm n m}
      from ⟨k,hk,rfl⟩))

end LEMA.Schur.SchattenFour.Reflection.Twelve
