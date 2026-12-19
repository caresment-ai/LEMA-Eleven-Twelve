import Compatibility.SchurMixingGram

/-! Each end of a one-way coupling can be charged one quarter of
its fourth moment. This leaves half for a strict remainder. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
open LEMA.Schur.SchattenFour.Reflection.Twelve.Small
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap hiding b c
open LEMA.Schur.SchattenFour.Reflection.Twelve.Exact

set_option maxHeartbeats 3200000

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem gram_diag (Z : Matrix κ ι ℂ) (i : ι) : 0 ≤ ((Zᴴ*Z) i i).re := by
  have e : ((Zᴴ*Z) i i).re = ∑ j, Complex.normSq (Z j i) := by
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,Complex.mul_re,Complex.normSq_apply]
  rw [e]
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [DecidableEq ι] in
theorem gram_trace (Z : Matrix κ ι ℂ) : 0 ≤ (Zᴴ*Z).trace.re := by
  rw [Matrix.trace,Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => gram_diag Z i

omit [DecidableEq ι] in
theorem mixed_pos (Z : Matrix κ ι ℂ) (X : M ι) :
    0 ≤ pairing (Zᴴ*Z) (Xᴴ*X) := by
  have h := gram_trace (Z*Xᴴ)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc X,Matrix.trace_mul_comm X] at h
  unfold pairing
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simpa only [Matrix.mul_assoc] using h

omit [DecidableEq ι] in
theorem sq_plus (G C : M ι) (t : ℝ) :
    sqN (G+(t:ℂ) • C) = sqN G + 2*t*pairing C G + t^2*sqN C := by
  have h := sq_sub G (((-t:ℝ):ℂ) • C)
  rw [sq_scale,pair_scale,pairing_symm G C,Complex.ofReal_neg,neg_smul,sub_neg_eq_add] at h
  linarith only [h]

def charge (X C : M ι) := moment X+2*pairing C (Xᴴ*X)+1/4*sqN C

theorem charge_eq (X C : M ι) :
    charge X C=aug X C+pairing C (Xᴴ*X) := by
  have e : sqN (Xᴴ*X) = moment X := by rw [sqN,pair_gram,norm4_pow_four]
  rw [charge,aug,sq_plus,e]
  ring

theorem pair_shift (A C : M ι) (t : ℝ) :
    pairing C ((shifted A t)ᴴ*shifted A t) =
      pairing C (Aᴴ*A)+t*pairing C (Aᴴ+A)+t^2*C.trace.re := by
  have h : pairing C 1 = C.trace.re := by
    rw [pairing,Matrix.mul_one,Matrix.trace_conjTranspose]; rfl
  rw [shift_gram,pair_add,pair_add,pair_scale,← Complex.ofReal_mul,pair_scale,h,pow_two]

theorem charge_bound (A : M ι) (Z : Matrix κ ι ℂ)
    (hn : Fintype.card ι ≤ 53) (hz : A.trace.re=0) :
    charge (shifted A par) (Zᴴ*Z) ≤ ratio*charge (shifted A (-par)) (Zᴴ*Z) := by
  have hc (U : M ι) (i : ι) : 0 ≤ ((Uᴴ*(Zᴴ*Z)*U) i i).re := by
    simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using gram_diag (Z*U) i
  have h := enhanced_turn A (Zᴴ*Z) hn hz hc
  have g := mixed_pos Z (shifted A (-w))
  rw [pair_shift] at g
  have z := mul_le_mul_of_nonneg_right numerical.1 (gram_trace Z)
  rw [charge_eq,charge_eq,exact_ratio,div_mul_eq_mul_div (weight+1) (weight-1)]
  apply (le_div_iff₀ (sub_pos.mpr coefficients.1)).2
  rw [pair_shift,pair_shift]
  unfold b w at z
  unfold w at g
  linarith only [h,g,z,gram_trace Z]

omit [Fintype ι] [DecidableEq ι] in
theorem scaled_gram (Z : Matrix κ ι ℂ) (k : ℂ) :
    (k • Z)ᴴ*(k • Z)=(Complex.normSq k:ℂ) • (Zᴴ*Z) := by
  have kk : star k*k=(Complex.normSq k : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    ring
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,kk]

theorem scaled_charge (A : M ι) (Z : Matrix κ ι ℂ) (k : ℂ) :
    charge (k • A) ((k • Z)ᴴ*(k • Z))=Complex.normSq k^2*charge A (Zᴴ*Z) := by
  rw [charge,charge,scaled_gram,scaled_gram,scale_four,sq_scale,pair_scale,
    pairing_symm,pair_scale,pairing_symm]
  ring

theorem trace_charge (X : M ι) (Z : Matrix κ ι ℂ) (hn : Fintype.card ι ≤ 53)
    (z : ℂ) (ht : X.trace=z*(Fintype.card ι:ℂ)) :
    charge (X-(2*z) • (1:M ι)) (Zᴴ*Z) ≤ ratio*charge X (Zᴴ*Z) := by
  by_cases hz : z=0
  · rw [hz,mul_zero,zero_smul,sub_zero]
    have r : 1 ≤ ratio := by
      rw [exact_ratio]
      apply (le_div_iff₀ (sub_pos.mpr coefficients.1)).2
      linarith
    apply le_mul_of_one_le_left _ r
    unfold charge
    linarith only [moment_nonneg X,mixed_pos Z X,sq_nn (Zᴴ*Z)]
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
  have h := charge_bound A (k • Z) hn (by rw [zero]; rfl)
  rw [input,output,scaled_charge,scaled_charge,← mul_assoc,mul_comm ratio, mul_assoc] at h
  have hk : 0 < Complex.normSq k := Complex.normSq_pos.mpr kn
  exact le_of_mul_le_mul_left h (sq_pos_of_pos hk)


end LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
