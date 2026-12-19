import Compatibility.SchurHadamard
import Mathlib.Tactic.LinearCombination

/-! A dimension-free fourth-moment bound for diagonal sign reflection. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev Mat (ι : Type*) := Matrix ι ι ℂ

private theorem fourth (A : Mat ι) : A^4 = (A*A)*(A*A) := by
  rw [show (4 : ℕ) = 2+2 by decide, pow_add, pow_two]

theorem trace_certificate (A P : Mat ι) (z : ℂ) :
    (1+z)*((A+P)^4).trace + (1-z)*((A-P)^4).trace =
    2*(((A*A-P*P+z • (A*P+P*A))^2).trace - ((A*P-P*A)^2).trace) +
    16*z*(A*(P*(P*P))).trace -
    4*(z^2-2)*((A*(A*(P*P))).trace+(A*(P*(A*P))).trace) := by
  have cycle (W X Y Z : Mat ι) :
      (W*(X*(Y*Z))).trace = (X*(Y*(Z*W))).trace := by
    rw [Matrix.trace_mul_comm W (X*(Y*Z))]
    simp only [Matrix.mul_assoc]
  -- Reduce every length-four trace word to one cyclic representative.
  have hPAAA := cycle P A A A
  have hPAAP := cycle P A A P
  have hPAPA := cycle P A P A
  have hPAPP := cycle P A P P
  have hAPAA := (cycle A P A A).trans hPAAA
  have hPPAA := (cycle P P A A).trans hPAAP
  have hPPAP := (cycle P P A P).trans hPAPP
  have hAAPA := (cycle A A P A).trans hAPAA
  have hAPPA := (cycle A P P A).trans hPPAA
  have hPPPA := (cycle P P P A).trans hPPAP
  simp only [fourth, pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul]
  simp only [hAAPA, hAPAA, hAPPA, hPAAA, hPAAP, hPAPA, hPAPP, hPPAA, hPPAP, hPPPA]
  ring

private theorem gram_trace_nonneg (X : Mat ι) : 0 ≤ (Xᴴ*X).trace.re := by
  have e : (Xᴴ*X).trace.re = ∑ i, (isHermitian_conjTranspose_mul_self X).eigenvalues i := by
    rw [(isHermitian_conjTranspose_mul_self X).trace_eq_sum_eigenvalues]
    simp
  rw [e]
  exact Finset.sum_nonneg fun i _ => eigenvalues_conjTranspose_mul_self_nonneg X i

/-- A trace sum-of-squares bound with the single cubic orthogonality condition. -/
theorem hermitian_bound (A P : Mat ι) (hA : Aᴴ=A) (hP : Pᴴ=P)
    (h0 : (A*(P*(P*P))).trace.re=0) :
    ((A-P)^4).trace.re ≤ (3+2*Real.sqrt 2)*((A+P)^4).trace.re := by
  let r := Real.sqrt 2
  have hr : r^2=2 := Real.sq_sqrt (by norm_num)
  have hr' : 1 < r := by
    have hn : 0 ≤ r := Real.sqrt_nonneg _
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (by linarith : 0 ≤ 1+r)]
  let S := A*A-P*P+(r : ℂ) • (A*P+P*A)
  let C := A*P-P*A
  have hs : Sᴴ=S := by
    simp [S, Matrix.conjTranspose_mul, hA, hP, add_comm]
  have hk : Cᴴ= -C := by
    simp [C, Matrix.conjTranspose_mul, hA, hP, neg_sub]
  have hS : 0 ≤ (S^2).trace.re := by simpa only [hs, pow_two] using gram_trace_nonneg S
  have hC : (C^2).trace.re ≤ 0 := by
    simpa [hk, pow_two, Matrix.neg_mul] using gram_trace_nonneg C
  have h2 : (r : ℂ)^2=2 := by exact_mod_cast hr
  have cert := trace_certificate A P (r : ℂ)
  rw [h2, sub_self, mul_zero, zero_mul, sub_zero] at cert
  change (1+(r : ℂ))*((A+P)^4).trace + (1-(r : ℂ))*((A-P)^4).trace =
    2*((S^2).trace-(C^2).trace)+16*(r : ℂ)*(A*(P*(P*P))).trace at cert
  have hh := congrArg Complex.re cert
  norm_num [Complex.mul_re, Complex.mul_im, h0] at hh
  have hn : 0 ≤ (1+r)*((A+P)^4).trace.re+(1-r)*((A-P)^4).trace.re := by
    nlinarith only [hh, hS, hC]
  suffices h : 0 ≤ (3+2*r)*((A+P)^4).trace.re-((A-P)^4).trace.re by
    exact sub_nonneg.mp h
  have eqn : (r-1)*((3+2*r)*((A+P)^4).trace.re-((A-P)^4).trace.re) =
      (1+r)*((A+P)^4).trace.re+(1-r)*((A-P)^4).trace.re := by
    linear_combination 2*((A+P)^4).trace.re * hr
  exact (mul_nonneg_iff_of_pos_left (sub_pos.mpr hr')).mp (eqn.symm ▸ hn)

omit [DecidableEq ι] in
theorem gram_trace_zero (A : Mat ι) (h : (Aᴴ*A).trace.re=0) : A=0 := by
  have e : (Aᴴ*A).trace.re=∑ j, ∑ i, Complex.normSq (A i j) := by
    simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Complex.mul_re,Complex.normSq_apply]
  rw [e] at h
  ext i j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (A i j)))).mp h j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Complex.normSq_nonneg (A i j))).mp hj i (Finset.mem_univ i))

/-- Vanishing of both matrices in the trace certificate at equality. -/
theorem hermitian_equality (A P : Mat ι) (hA : Aᴴ=A) (hP : Pᴴ=P)
    (h0 : (A*(P*(P*P))).trace.re=0)
    (heq : ((A-P)^4).trace.re=(3+2*Real.sqrt 2)*((A+P)^4).trace.re) :
    A*P=P*A ∧ A*A-P*P+(Real.sqrt 2 : ℂ) • (A*P+P*A)=0 := by
  let r := Real.sqrt 2
  have hr : r^2=2 := Real.sq_sqrt (by norm_num)
  let S := A*A-P*P+(r : ℂ) • (A*P+P*A)
  let C := A*P-P*A
  have hs : Sᴴ=S := by simp [S, Matrix.conjTranspose_mul,hA,hP,add_comm]
  have hc : Cᴴ= -C := by simp [C, Matrix.conjTranspose_mul,hA,hP,neg_sub]
  have h2 : (r : ℂ)^2=2 := by exact_mod_cast hr
  have h := trace_certificate A P (r : ℂ)
  rw [h2,sub_self,mul_zero,zero_mul,sub_zero] at h
  change (1+(r:ℂ))*((A+P)^4).trace+(1-(r:ℂ))*((A-P)^4).trace =
    2*((S^2).trace-(C^2).trace)+16*(r:ℂ)*(A*(P*(P*P))).trace at h
  have hh := congrArg Complex.re h
  norm_num [Complex.mul_re,Complex.mul_im,h0] at hh
  change ((A-P)^4).trace.re=(3+2*r)*((A+P)^4).trace.re at heq
  rw [heq] at hh
  have zero : (S^2).trace.re-(C^2).trace.re=0 := by
    linear_combination -hh/2 - ((A+P)^4).trace.re*hr
  have ns := gram_trace_nonneg S
  have nc := gram_trace_nonneg C
  have es : (Sᴴ*S).trace.re=(S^2).trace.re := by rw [hs,pow_two]
  have ec : (Cᴴ*C).trace.re= -(C^2).trace.re := by simp [hc,pow_two]
  constructor
  · exact sub_eq_zero.mp (gram_trace_zero C (by linarith only [zero,ns,nc,es,ec]))
  · exact gram_trace_zero S (by linarith only [zero,ns,nc,es,ec])


end LEMA.Schur.SchattenFour.Reflection
