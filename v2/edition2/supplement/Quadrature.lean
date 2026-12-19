import Compatibility.SchurTransition

open Matrix
open scoped Matrix BigOperators ComplexConjugate
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection
open LEMA.Schur.SchattenFour.Reflection.Twelve
noncomputable section
namespace LEMA.EditionTwo
set_option maxHeartbeats 3200000

/- An elementary three-atom representation in the orthogonal Hermitian
case. The comparison needs no general embedding theorem. -/

def atoms (D B C E : ℝ) : Prop :=
  ∃ w v r u h : ℝ, 0 ≤ w ∧ 0 ≤ v ∧ 0 ≤ h ∧ w+v=D ∧ w*r+v*u=0 ∧
    ∀ x y : ℝ, D*x^4+6*B*x^2*y^2+4*C*x*y^3+E*y^4 =
      w*(x+y*r)^4 + v*(x+y*u)^4 + h*y^4

theorem scalarAtoms (D B C E : ℝ) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (q : ∀ x y : ℝ, 0 ≤ x → 0 ≤ E + D*x^2 + B*y^2 - 2*B*x - 2*C*y) :
    atoms D B C E := by
  have he : 0 ≤ E := by simpa using q 0 0 le_rfl
  rcases hb.eq_or_lt with h|b
  · subst B
    have hc : C=0 := by
      by_contra hn
      have neg := q 0 ((E+1)/(2*C)) le_rfl
      rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hn)] at neg
      linarith
    subst C
    refine ⟨D,0,0,0,E,hd,le_rfl,he,?_,?_,?_⟩
    · ring
    · ring
    · intro x y; ring
  have d : 0 < D := by
    by_contra! h
    have hz : D=0 := le_antisymm h hd
    have neg := q ((E+1)/(2*B)) 0 (by positivity)
    rw [hz,mul_div_cancel₀ _ (by positivity : 2*B ≠ 0)] at neg
    linarith
  let a := B/D
  let c := C/B
  have da : D*a = B := mul_div_cancel₀ _ d.ne'
  have bc : B*c = C := mul_div_cancel₀ _ b.ne'
  have residual : 0 ≤ E - (c*C+a*B) := by
    have z := q a c (div_nonneg b.le d.le)
    have z1 : D*a^2=a*B := by rw [pow_two,← mul_assoc,da,mul_comm]
    have z2 : B*c^2=c*C := by rw [pow_two,← mul_assoc,bc,mul_comm]
    linarith only [z,z1,z2]
  let s := Real.sqrt (c^2+4*a)
  have ap : 0 < a := div_pos b d
  have ss : s^2=c^2+4*a := Real.sq_sqrt (by positivity)
  have sp : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let r := (c+s)/2
  let u := (c-s)/2
  have gap : 0 < r-u := by unfold r u; linarith
  have rp : 0 < r := by
    unfold r
    nlinarith
  have up : u < 0 := by
    unfold u
    nlinarith
  let w := D*(-u)/(r-u)
  let v := D*r/(r-u)
  have rr : r^2=c*r+a := by unfold r; linear_combination ss/4
  have uu : u^2=c*u+a := by unfold u; linear_combination ss/4
  have zero : w+v=D := by unfold w v; field_simp; ring
  have one : w*r+v*u=0 := by unfold w v; field_simp; ring
  have two : w*r^2+v*u^2=B := by
    linear_combination w*rr + v*uu + c*one + a*zero + da
  have three : w*r^3+v*u^3=C := by
    linear_combination w*r*rr + v*u*uu + c*two + a*one + bc
  have four : w*r^4+v*u^4=c*C+a*B := by
    linear_combination w*r^2*rr + v*u^2*uu + c*three + a*two
  refine ⟨w,v,r,u,E-(c*C+a*B),div_nonneg (mul_nonneg hd (neg_nonneg.mpr up.le)) gap.le,
    div_nonneg (mul_nonneg hd rp.le) gap.le,residual,zero,one,?_⟩
  intro x y
  linear_combination -x^4*zero - 4*x^3*y*one - 6*x^2*y^2*two - 4*x*y^3*three - y^4*four

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem gram_trace_nonneg (X : M ι) : 0 ≤ (Xᴴ*X).trace.re := by
  have e : (Xᴴ*X).trace.re = ∑ i, (isHermitian_conjTranspose_mul_self X).eigenvalues i := by
    rw [(isHermitian_conjTranspose_mul_self X).trace_eq_sum_eigenvalues]
    simp
  rw [e]
  exact Finset.sum_nonneg fun i _ => eigenvalues_conjTranspose_mul_self_nonneg X i

theorem matrixAtoms (A P : M ι) (ha : Aᴴ=A) (hp : Pᴴ=P)
    (h : (A*(P*(P*P))).trace.re = 0) :
    ∃ w v r u h : ℝ, 0 ≤ w ∧ 0 ≤ v ∧ 0 ≤ h ∧ w+v=(P^4).trace.re ∧ w*r+v*u=0 ∧
      ∀ x y : ℝ, (((x:ℂ) • P + (y:ℂ) • A)^4).trace.re =
        w*(x+y*r)^4+v*(x+y*u)^4+h*y^4 := by
  let D := (P*(P*(P*P))).trace.re
  let E := (A*(A*(A*A))).trace.re
  let C := (A*(A*(A*P))).trace.re
  let F := (A*(A*(P*P))).trace.re
  let G := (A*(P*(A*P))).trace.re
  let B := (2*F+G)/3
  have cycle (W X Y Z : M ι) :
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

  have hd : 0 ≤ D := by
    simpa only [D,Matrix.conjTranspose_mul,hp,Matrix.mul_assoc] using gram_trace_nonneg (P*P)
  have fg : G ≤ F := by
    have m := gram_trace_nonneg (A*P-P*A)
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,ha,hp,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.mul_assoc,Matrix.trace_sub,hAPPA,hPAAP,hPAPA,Complex.sub_re] at m
    unfold G F
    linarith
  have hf : 0 ≤ F+G := by
    have m := gram_trace_nonneg (A*P+P*A)
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_mul,ha,hp,Matrix.add_mul,Matrix.mul_add,
      Matrix.mul_assoc,Matrix.trace_add,hAPPA,hPAAP,hPAPA,Complex.add_re] at m
    unfold G F
    linarith
  have hb : 0 ≤ B := by unfold B; linarith
  have q (x y : ℝ) (hx : 0 ≤ x) : 0 ≤ E + D*x^2+B*y^2-2*B*x-2*C*y := by
    have m := gram_trace_nonneg (A*A - (x:ℂ) • (P*P) - ((y/2:ℝ):ℂ) • (A*P+P*A))
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul,ha,hp,Complex.star_def,Complex.conj_ofReal,Matrix.add_mul,
      Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,
      Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul] at m
    simp only [hAAPA,hAPAA,hAPPA,hPAAA,hPAAP,hPAPA,hPAPP,hPPAA,hPPAP,hPPPA,
      Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul,h] at m
    have h1 := mul_nonneg (sub_nonneg.mpr fg) hx
    have h2 := mul_nonneg (sub_nonneg.mpr fg) (sq_nonneg y)
    unfold B
    unfold E D F G C
    unfold F G at h1 h2
    linarith only [m,h1,h2]
  obtain ⟨w,v,r,u,k,hw,hv,hk,hz,ho,ht⟩ := scalarAtoms D B C E hd hb q
  have fourth (X : M ι) : X^4 = X*(X*(X*X)) := by
    simp only [show (4 : ℕ) = 2+2 by decide,pow_add,pow_two,Matrix.mul_assoc]
  refine ⟨w,v,r,u,k,hw,hv,hk,by rw [fourth]; exact hz,ho,?_⟩
  intro x y
  rw [← ht,fourth]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  simp only [hAAPA,hAPAA,hAPPA,hPAAA,hPAAP,hPAPA,hPAPP,hPPAA,hPPAP,hPPPA,
    Complex.add_re,Complex.re_ofReal_mul,h]
  unfold B D F G C E
  ring

end LEMA.EditionTwo

#print axioms LEMA.EditionTwo.scalarAtoms
#print axioms LEMA.EditionTwo.matrixAtoms
