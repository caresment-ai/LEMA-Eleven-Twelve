import Compatibility.SchurAmplification

/-! Schatten duality at the exponents 4 and 4/3, in finite dimensions.
We use the real part of the trace pairing. The spectral definition uses the
eigenvalues of YᴴY, hence the squares of the singular values of Y. -/

open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve

set_option maxHeartbeats 2000000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pairing (Y X : M ι) := (Yᴴ * X).trace.re
def cubeMap (X : M ι) := X * (Xᴴ * X)

/-- The three-quarter power of the sum of the two-thirds powers
of the Gram eigenvalues. All fractional powers are nonnegative. -/
def norm43 (Y : M ι) : ℝ :=
  (Real.sqrt (Real.sqrt (∑ i,
    ((isHermitian_conjTranspose_mul_self Y).eigenvalues i ^ ((3:ℝ)⁻¹))^2)))^3

private theorem nn4 (X : M ι) : 0 ≤ norm4 X := Real.sqrt_nonneg _
private theorem nn43 (Y : M ι) : 0 ≤ norm43 Y := pow_nonneg (Real.sqrt_nonneg _) _

omit [DecidableEq ι] in
theorem pairing_symm (X Y : M ι) : pairing X Y = pairing Y X := by
  have h := Matrix.trace_conjTranspose (Xᴴ * Y)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at h
  exact (congrArg Complex.re h).symm

theorem pairing_pos (X : M ι) : 0 ≤ pairing X X := by
  have e : pairing X X = ∑ i, (isHermitian_conjTranspose_mul_self X).eigenvalues i := by
    rw [pairing,(isHermitian_conjTranspose_mul_self X).trace_eq_sum_eigenvalues]
    simp
  rw [e]
  exact Finset.sum_nonneg fun i _ => eigenvalues_conjTranspose_mul_self_nonneg X i

theorem trace_cs (X Y : M ι) :
    pairing X Y ^ 2 ≤ pairing X X * pairing Y Y := by
  rcases (pairing_pos Y).eq_or_lt with hz | hp
  · have eq : Y=0 := gram_trace_zero Y hz.symm
    subst Y
    simp [pairing]
  let a := pairing Y Y
  let b := pairing X Y
  have h := pairing_pos ((a:ℂ) • X - (b:ℂ) • Y)
  have ex (u v : ℝ) (P Q : M ι) : pairing ((u:ℂ) • P) ((v:ℂ) • Q) =
      u*(v*pairing P Q) := by
    simp only [pairing,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
    ring
  have sub (P Q : M ι) : pairing (P-Q) (P-Q) =
      pairing P P - pairing P Q - (pairing Q P - pairing Q Q) := by
    simp only [pairing,Matrix.conjTranspose_sub,sub_mul,mul_sub,Matrix.trace_sub,Complex.sub_re]
    ring
  rw [sub,ex,ex,ex,ex,pairing_symm Y X] at h
  apply le_of_mul_le_mul_left _ hp
  dsimp [a,b] at h
  linarith only [h]

theorem pair_gram (X : M ι) :
    pairing (Xᴴ * X) (Xᴴ * X) = norm4 X ^ 4 := by
  rw [pairing,(isHermitian_conjTranspose_mul_self X).eq,norm4_pow_four,moment,pow_two]

theorem pair_other (X : M ι) :
    pairing (X * Xᴴ) (X * Xᴴ) = norm4 X ^ 4 := by
  rw [pairing,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    norm4_pow_four,moment,pow_two,Matrix.mul_assoc,Matrix.trace_mul_comm X]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem mixed (X Z : M ι) : pairing (Xᴴ * Z) (Xᴴ * Z) =
    pairing (X * Xᴴ) (Z * Zᴴ) := by
  simp only [pairing,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Zᴴ]
  simp only [Matrix.mul_assoc]

theorem cube_pairing (X : M ι) : pairing (cubeMap X) X = norm4 X ^ 4 := by
  unfold cubeMap pairing
  rw [Matrix.conjTranspose_mul,(isHermitian_conjTranspose_mul_self X).eq,
    Matrix.mul_assoc,norm4_pow_four,moment,pow_two]

/-- Two trace Cauchy--Schwarz inequalities provide a norming functional. -/
theorem cube_bound (X Z : M ι) :
    pairing (cubeMap X) Z ≤ norm4 X ^ 3 * norm4 Z := by
  have h := trace_cs (X * Xᴴ) (Z * Zᴴ)
  rw [pair_other,pair_other] at h
  have hh : pairing (X * Xᴴ) (Z * Zᴴ) ≤ norm4 X ^ 2 * norm4 Z ^ 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    exact h.trans_eq (by ring)
  have hc := trace_cs (Xᴴ * X) (Xᴴ * Z)
  rw [pair_gram,mixed] at hc
  have e : pairing (cubeMap X) Z = pairing (Xᴴ * X) (Xᴴ * Z) := by
    rw [pairing,pairing,cubeMap,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [e]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (mul_nonneg (pow_nonneg (nn4 X) 3) (nn4 Z))
  exact (hc.trans (mul_le_mul_of_nonneg_left hh (pow_nonneg (nn4 X) 4))).trans_eq (by ring)

/-- Spectral factorization, including the zero singular values.
The inverse in the diagonal formula is zero at a zero eigenvalue. -/
theorem cubic_factor (Y : M ι) :
    ∃ A : M ι, cubeMap A=Y ∧ norm43 Y=norm4 A ^ 3 := by
  let h := isHermitian_conjTranspose_mul_self Y
  let U : M ι := h.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  let D (v : ι → ℝ) := Matrix.diagonal (fun i => (v i:ℂ))
  let H (v : ι → ℝ) := U * D v * Uᴴ
  have herm (v : ι → ℝ) : (H v)ᴴ = H v := by
    have d : (D v)ᴴ = D v := by
      ext i j
      by_cases he : i=j
      · subst j; simp [D]
      · simp [D,he,Ne.symm he]
    simp only [H,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,d,Matrix.mul_assoc]
  have product (v w : ι → ℝ) : H v * H w = H (fun i => v i*w i) := by
    have dd : D v * D w = D (fun i => v i*w i) := by
      simp only [D,Matrix.diagonal_mul_diagonal,Complex.ofReal_mul]
    unfold H
    rw [← dd]
    simp only [Matrix.mul_assoc,show Uᴴ * (U * (D w * Uᴴ))=D w * Uᴴ by
      rw [← Matrix.mul_assoc,hu,one_mul]]
  let b : ι → ℝ := fun i => h.eigenvalues i ^ ((3:ℝ)⁻¹)
  have b3 (i : ι) : b i ^ 3 = h.eigenvalues i := by
    simpa [b,h] using Real.rpow_inv_natCast_pow (eigenvalues_conjTranspose_mul_self_nonneg Y i)
      (by decide : (3:ℕ) ≠ 0)
  have gram : Yᴴ * Y = H (fun i => b i ^ 3) := by
    simp only [b3]
    have hs := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  let invb (i : ι) := (b i)⁻¹
  let A := Y * H invb
  have ay : Aᴴ * Y = H (fun i => b i ^ 2) := by
    unfold A
    rw [Matrix.conjTranspose_mul,herm,Matrix.mul_assoc,gram,product]
    congr 1
    funext i
    unfold invb
    by_cases hz : b i = 0
    · simp [hz]
    · field_simp
  have aa : Aᴴ * A = H b := by
    change Aᴴ * (Y * H invb) = _
    rw [← Matrix.mul_assoc,ay,product]
    congr 1
    funext i
    unfold invb
    by_cases hz : b i = 0
    · simp [hz]
    · field_simp
  have right : (A * H b)ᴴ * Y = Yᴴ * Y := by
    rw [Matrix.conjTranspose_mul,herm,Matrix.mul_assoc,ay,product,gram]
    congr 1
    funext i
    ring
  have left : Yᴴ * (A * H b) = Yᴴ * Y := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose right
  have both : (A * H b)ᴴ * (A * H b) = Yᴴ * Y := by
    rw [Matrix.conjTranspose_mul,herm,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ A,aa,
      product,product,gram]
    congr 1
    funext i
    ring
  have eq : A * H b = Y := by
    apply sub_eq_zero.mp
    apply gram_trace_zero
    rw [Matrix.conjTranspose_sub,sub_mul,mul_sub,mul_sub,both,right,left]
    simp
  refine ⟨A,by rw [cubeMap,aa,eq],?_⟩
  have tr : moment A = ∑ i, b i ^ 2 := by
    rw [moment,aa,pow_two,product]
    unfold H
    rw [Matrix.trace_mul_cycle,hu,one_mul]
    unfold D
    rw [Matrix.trace_diagonal]
    simp [pow_two]
  rw [norm4,tr]
  rfl

theorem holder43 (Y X : M ι) : pairing Y X ≤ norm43 Y * norm4 X := by
  obtain ⟨A,hA,hv⟩ := cubic_factor Y
  rw [hv,← hA]
  exact cube_bound A X

theorem norm43_cube (X : M ι) : norm43 (cubeMap X) = norm4 X ^ 3 := by
  obtain ⟨A,ha,hv⟩ := cubic_factor (cubeMap X)
  have compare (P Q : M ι) (h : cubeMap P=cubeMap Q) : norm4 P ^ 3 ≤ norm4 Q ^ 3 := by
    rcases (nn4 P).eq_or_lt with hz | hp
    · rw [← hz,zero_pow (by decide : (3:ℕ)≠0)]
      exact pow_nonneg (nn4 Q) _
    have w := cube_bound Q P
    rw [← h,cube_pairing] at w
    exact le_of_mul_le_mul_right (by rw [← pow_succ]; exact w) hp
  rw [hv]
  exact le_antisymm (compare A X ha) (compare X A ha.symm)

variable {n m : ℕ}

theorem reflect_adjoint (Y X : Blocks n (Fin m)) :
    pairing (reflect Y) X = pairing Y (reflect X) := by
  have eq : ((reflect Y)ᴴ * X).trace = (Yᴴ * reflect X).trace := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl
    rintro ⟨i,a⟩ _
    apply Finset.sum_congr rfl
    rintro ⟨j,b⟩ _
    by_cases h : j=i <;> simp [reflect,assemble,block,h]
  exact congrArg Complex.re eq

private theorem to_dual (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ X : Blocks n (Fin m), norm4 (reflect X) ≤ c * norm4 X)
    (Y : Blocks n (Fin m)) : norm43 (reflect Y) ≤ c * norm43 Y := by
  obtain ⟨A,ha,hv⟩ := cubic_factor (reflect Y)
  rw [hv]
  rcases (nn4 A).eq_or_lt with hz | hp
  · rw [← hz,zero_pow (by decide : (3:ℕ)≠0)]
    exact mul_nonneg hc (nn43 Y)
  have w := (holder43 Y (reflect A)).trans (mul_le_mul_of_nonneg_left (h A) (nn43 Y))
  rw [← reflect_adjoint,← ha,cube_pairing] at w
  apply le_of_mul_le_mul_right _ hp
  rw [← pow_succ]
  exact w.trans_eq (by ring)

private theorem from_dual (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ Y : Blocks n (Fin m), norm43 (reflect Y) ≤ c * norm43 Y)
    (X : Blocks n (Fin m)) : norm4 (reflect X) ≤ c * norm4 X := by
  rcases (nn4 (reflect X)).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg hc (nn4 X)
  have w := (holder43 (reflect (cubeMap (reflect X))) X).trans
    (mul_le_mul_of_nonneg_right (h (cubeMap (reflect X))) (nn4 X))
  rw [reflect_adjoint,cube_pairing,norm43_cube] at w
  apply le_of_mul_le_mul_right _ (pow_pos hp 3)
  exact (show norm4 (reflect X) * norm4 (reflect X)^3 =
    norm4 (reflect X)^4 by ring).trans_le (w.trans_eq (by ring))

/-- The order and level are unchanged in both directions. -/
theorem dual_caps (n m : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (∀ X : Blocks n (Fin m), norm4 (reflect X) ≤ c * norm4 X) ↔
    (∀ Y : Blocks n (Fin m), norm43 (reflect Y) ≤ c * norm43 Y) :=
  ⟨to_dual c hc,from_dual c hc⟩

def level43 (n m : ℕ) : ℝ :=
  sSup (Set.range fun Y : Blocks n (Fin m) => norm43 (reflect Y) / norm43 Y)

private theorem bound_iff (f : Blocks n (Fin m) → ℝ) (hf : ∀ X, 0 ≤ f X)
    (hzero : ∀ X, f X=0 → f (reflect X)=0) {c : ℝ} (hc : 0 ≤ c) :
    c ∈ upperBounds (Set.range fun X : Blocks n (Fin m) => f (reflect X) / f X) ↔
    ∀ X, f (reflect X) ≤ c * f X := by
  constructor
  · intro h X
    rcases (hf X).eq_or_lt with hz|hp
    · rw [hzero X hz.symm,← hz,mul_zero]
    exact (div_le_iff₀ hp).1 (h (Set.mem_range_self X))
  · rintro h _ ⟨X,rfl⟩
    change f (reflect X) / f X ≤ c
    rcases (hf X).eq_or_lt with hz|hp
    · rw [← hz,div_zero]; exact hc
    exact (div_le_iff₀ hp).2 (h X)

theorem level_duality (n m : ℕ) : level43 n m = levelNorm n m := by
  let S := Set.range fun X : Blocks n (Fin m) => norm4 (reflect X) / norm4 X
  let T := Set.range fun Y : Blocks n (Fin m) => norm43 (reflect Y) / norm43 Y
  have fz (X : Blocks n (Fin m)) (hz : norm4 X=0) : norm4 (reflect X)=0 := by
    obtain ⟨C,_,h⟩ := strict_level n (Fin m)
    have w := h X
    rw [← norm4_pow_four,← norm4_pow_four,hz,zero_pow (by decide : (4:ℕ) ≠ 0),mul_zero] at w
    exact le_antisymm (le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) le_rfl
      (by rw [zero_pow (by decide : (4:ℕ)≠0)]; exact w)) (nn4 _)
  have s0 : 0 ≤ levelNorm n m :=
    (div_nonneg (nn4 _) (nn4 _)).trans ((level_spec n m).2 0)
  have s : levelNorm n m ∈ upperBounds S := by
    rintro _ ⟨X,rfl⟩
    exact (level_spec n m).2 X
  have hb := (bound_iff norm4 nn4 fz s0).1 s
  have hb' := (dual_caps n m _ s0).1 hb
  have gz (Y : Blocks n (Fin m)) (hz : norm43 Y=0) : norm43 (reflect Y)=0 := by
    have hh := hb' Y
    rw [hz,mul_zero] at hh
    exact le_antisymm hh (nn43 _)
  have t : levelNorm n m ∈ upperBounds T := (bound_iff norm43 nn43 gz s0).2 hb'
  have tlub : IsLUB T (level43 n m) :=
    isLUB_csSup (Set.range_nonempty _) (show BddAbove T from ⟨_,t⟩)
  have t0 : 0 ≤ level43 n m :=
    (div_nonneg (nn43 _) (nn43 _)).trans (tlub.1 (Set.mem_range_self (0 : Blocks n (Fin m))))
  have low := (dual_caps n m _ t0).2 ((bound_iff norm43 nn43 gz t0).1 tlub.1)
  exact le_antisymm (tlub.2 t)
    (csSup_le (Set.range_nonempty _) ((bound_iff norm4 nn4 fz t0).2 low))

theorem fixed_symbol_dual {n : ℕ} (hn : 12 ≤ n) :
    IsLUB {v : ℝ | ∃ m : ℕ, 0 < m ∧ v = level43 n m}
      (Real.sqrt (1+Real.sqrt 2)) ∧
    ∀ m : ℕ, 0 < m → level43 n m < Real.sqrt (1+Real.sqrt 2) := by
  simpa only [level_duality] using fixed_symbol hn

open Filter

/-- Above each prescribed cutoff some consecutive pair has a strict increase. -/
theorem late_jump {n : ℕ} (hn : 12 ≤ n) (M₀ : ℕ) :
    ∃ k : ℕ, M₀ < k ∧ levelNorm n (k-1) < levelNorm n k := by
  obtain ⟨k,hk,higher,_⟩ := escape_cutoff hn M₀ (level_spec n M₀).1
  by_contra! h
  have fall (j : ℕ) (hj : M₀ ≤ j) : levelNorm n j ≤ levelNorm n M₀ := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have step := h (j+1) (by omega)
      exact le_trans (by simpa only [Nat.add_sub_cancel] using step) ih
  exact higher.not_ge (fall k hk.le)

/-- The existence part of Question 9.3 for both exponents simultaneously.
The orders grow, and even the same jump indices work for both norms. -/
theorem growing_jumps :
    ∃ m : ℕ → ℕ,
      (∀ j : ℕ, 1 < m j ∧
        levelNorm (12+j) (m j-1) < levelNorm (12+j) (m j) ∧
        level43 (12+j) (m j-1) < level43 (12+j) (m j)) ∧
      Tendsto (fun j => Real.log (m j : ℝ) / Real.sqrt ((12+j : ℕ) : ℝ)) atTop atTop := by
  have each (j : ℕ) : ∃ k : ℕ, 1 < k ∧
      levelNorm (12+j) (k-1) < levelNorm (12+j) k ∧
      (j:ℝ) ≤ Real.log (k:ℝ) / Real.sqrt ((12+j : ℕ) : ℝ) := by
    let r := Real.sqrt ((12+j : ℕ) : ℝ)
    have hr : 0 < r := by unfold r; positivity
    obtain ⟨B,hB⟩ := exists_nat_gt (Real.exp ((j:ℝ)*r))
    obtain ⟨k,hk,hjump⟩ := late_jump (show 12 ≤ 12+j by omega) (B+1)
    refine ⟨k,by omega,hjump,(le_div_iff₀ hr).2 ?_⟩
    have hh : Real.exp ((j:ℝ)*r) ≤ (k:ℝ) :=
      hB.le.trans (by exact_mod_cast (show B ≤ k by omega))
    have step := Real.log_le_log (Real.exp_pos _) hh
    rwa [Real.log_exp] at step
  let m := fun j => Classical.choose (each j)
  have hm (j : ℕ) := Classical.choose_spec (each j)
  refine ⟨m,?_,?_⟩
  · intro j
    exact ⟨(hm j).1,(hm j).2.1,by simpa only [level_duality] using (hm j).2.1⟩
  · exact tendsto_atTop_mono (fun j => (hm j).2.2)
      (show Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)

end LEMA.Schur.SchattenFour.Reflection.Twelve
