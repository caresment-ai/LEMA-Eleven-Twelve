import Compatibility.SchurSmallTrace

/-! Reflection in the normalized trace, and its application on a pair
of support spaces. The rank bound concerns the common support. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Small
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap
open LEMA.Schur.SchattenFour.Reflection.Twelve.Exact

set_option maxHeartbeats 3200000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem scale_four (X : M ι) (k : ℂ) :
    moment (k • X)=Complex.normSq k ^ 2*moment X := by
  have kk : star k*k=(Complex.normSq k : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    ring
  rw [moment,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,kk,pow_two,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,Matrix.trace_smul,
    smul_eq_mul,Complex.re_ofReal_mul,moment]
  simp only [pow_two]

/-- Reflection about the mean of the diagonal, for arbitrary complex matrices. -/
theorem trace_bound (X : M ι) (hn : Fintype.card ι ≤ 53) (z : ℂ)
    (ht : X.trace=z*(Fintype.card ι:ℂ)) :
    moment (X-(2*z) • (1 : M ι)) ≤ ratio*moment X := by
  by_cases hz : z=0
  · rw [hz,mul_zero,zero_smul,sub_zero]
    have r : 1 ≤ ratio := by
      rw [exact_ratio]
      apply (le_div_iff₀ (sub_pos.mpr coefficients.1)).2
      linarith
    exact le_mul_of_one_le_left (moment_nonneg _) r
  let k := -(par:ℂ)/z
  have kn : k ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast quartic.1.ne')) hz
  have kz : k*z= -(par:ℂ) := div_mul_cancel₀ _ hz
  let A := shifted (k • X) par
  have zero : A.trace=0 := by
    rw [show A=k • X+(par:ℂ) • (1:M ι) by rfl,Matrix.trace_add,
      Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,ht,← mul_assoc,kz,Matrix.trace_one]
    ring
  have input : shifted A (-par)=k • X := by
    simp [A,shifted]
  have output : shifted A par = k • (X-(2*z) • (1:M ι)) := by
    unfold A shifted
    rw [smul_sub,smul_smul,show k*(2*z) = -((par:ℂ)+par) by linear_combination 2*kz,
      neg_smul,add_smul,sub_neg_eq_add,add_assoc]
  have h := centered A hn (by rw [zero]; rfl)
  rw [input,output,scale_four,scale_four,← mul_assoc,mul_comm ratio, mul_assoc] at h
  have hk : 0 < Complex.normSq k := Complex.normSq_pos.mpr kn
  exact le_of_mul_le_mul_left h (sq_pos_of_pos hk)

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem embed_moment (V W : Matrix ι κ ℂ) (hv : Vᴴ*V=1) (hw : Wᴴ*W=1) (Y : M κ) :
    moment (V*Y*Wᴴ)=moment Y := by
  have g : (V*Y*Wᴴ)ᴴ*(V*Y*Wᴴ)=W*(Yᴴ*Y)*Wᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V,hv,Matrix.one_mul]
  have sq (Z : M κ) : (W*Z*Wᴴ)^2=W*Z^2*Wᴴ := by
    simp only [pow_two,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W,hw,Matrix.one_mul]
  rw [moment,g,sq,Matrix.trace_mul_comm,← Matrix.mul_assoc,hw,Matrix.one_mul,moment]

/-- The nonzero part of the pinching is a common multiple of a partial
isometry. The input is supported between the same two subspaces. -/
theorem supported_bound (V W : Matrix ι κ ℂ) (hv : Vᴴ*V=1) (hw : Wᴴ*W=1)
    (hn : Fintype.card κ ≤ 53) (Y : M κ) (z : ℂ)
    (ht : Y.trace=z*(Fintype.card κ:ℂ)) :
    moment (V*Y*Wᴴ-(2*z) • (V*Wᴴ)) ≤ ratio*moment (V*Y*Wᴴ) := by
  have h := trace_bound Y hn z ht
  rw [← embed_moment V W hv hw (Y-(2*z) • (1:M κ)),← embed_moment V W hv hw Y,
    Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul] at h
  exact h

variable {m : ℕ}

theorem block_support (V W : Matrix (I × Fin m) κ ℂ) (hv : Vᴴ*V=1) (hw : Wᴴ*W=1)
    (hn : Fintype.card κ ≤ 53) (Y : M κ) (z : ℂ)
    (diag : ∀ i, block (V*Y*Wᴴ) i i=z • block (V*Wᴴ) i i)
    (off : ∀ i j, i ≠ j → block (V*Wᴴ) i j=0) :
    moment (reflect (V*Y*Wᴴ)) ≤ ratio*moment (V*Y*Wᴴ) := by
  let X := V*Y*Wᴴ
  let D := V*Wᴴ
  have eq : reflect X=X-(2*z) • D := by
    apply by_blocks
    intro i j
    by_cases h : i=j
    · subst j
      simp only [reflect,block_of,if_true,block_sub,block_scale,X,D,diag]
      rw [mul_smul,two_smul]
      abel
    · simp [reflect,block_sub,block_scale,D,off i j h,h]
  have pinD : D=bd (fun i => block D i i) := by
    apply by_blocks
    intro i j
    by_cases h : i=j
    · subst j; simp [bd]
    · simp [bd,D,off i j h,h]
  have tt : (Dᴴ*X).trace=z*(Dᴴ*D).trace := by
    rw [trace_blocks,trace_blocks,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have pd : Dᴴ=bd (fun j => (block D j j)ᴴ) := by
      exact (congrArg Matrix.conjTranspose pinD).trans (bd_adj _)
    rw [pd,bd_left,bd_left,show block X i i=z • block D i i from diag i,
        Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  have tr (Z : M κ) : (Dᴴ*(V*Z*Wᴴ)).trace=Z.trace := by
    unfold D
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V,hv,Matrix.one_mul,← Matrix.mul_assoc,
      Matrix.trace_mul_comm,← Matrix.mul_assoc,hw,Matrix.one_mul]
  have dt : (Dᴴ*D).trace=(Fintype.card κ:ℂ) := by
    simpa only [Matrix.mul_one,Matrix.trace_one] using tr 1
  rw [dt,show (Dᴴ*X).trace=Y.trace from tr Y] at tt
  change moment (reflect X) ≤ ratio*moment X
  rw [eq]
  exact supported_bound V W hv hw hn Y z tt

/-- In particular, sizes one through four cannot separate the orders
when the diagonal blocks share one scale and are otherwise unitary. -/
theorem four_levels (hm : m ≤ 4) (X U : B (Fin m)) (hu : Uᴴ*U=1) (z : ℂ)
    (diag : ∀ i, block X i i=z • block U i i)
    (off : ∀ i j, i ≠ j → block U i j=0) :
    moment (reflect X) ≤ ratio*moment X := by
  have hv : U*Uᴴ=1 := mul_eq_one_comm.mp hu
  have card : Fintype.card (I × Fin m) ≤ 53 := by
    simp only [Fintype.card_prod,Fintype.card_fin,I]
    omega
  have e : U*(Uᴴ*X)*(1 : B (Fin m))ᴴ=X := by
    rw [Matrix.conjTranspose_one,Matrix.mul_one,← Matrix.mul_assoc,hv,Matrix.one_mul]
  have f : U*(1 : B (Fin m))ᴴ=U := by rw [Matrix.conjTranspose_one,Matrix.mul_one]
  have h := block_support U (1 : B (Fin m)) hu (by simp) card (Uᴴ*X) z
    (by rw [e,f]; exact diag) (by rw [f]; exact off)
  rwa [e] at h

end LEMA.Schur.SchattenFour.Reflection.Twelve.Small
