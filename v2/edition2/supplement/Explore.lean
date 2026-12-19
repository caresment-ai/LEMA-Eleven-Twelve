import Compatibility.SchurTransition
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Matrix
open scoped Matrix BigOperators ComplexConjugate
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection
open LEMA.Schur.SchattenFour.Reflection.Twelve
noncomputable section
namespace LEMA.EditionTwo
set_option maxHeartbeats 3200000

open MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem fourthDifference (A P : M ι) (h : (A*(P*(P*P))).trace = 0) (t : ℝ) :
    ((P+(t:ℂ) • A)^4).trace.re - ((P+((-t:ℝ):ℂ) • A)^4).trace.re =
      8*t^3*(A*(A*(A*P))).trace.re := by
  have fourth (X : M ι) : X^4 = (X*X)*(X*X) := by
    rw [show (4 : ℕ) = 2+2 by decide, pow_add, pow_two]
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
  have e : ((P+(t:ℂ) • A)^4).trace - ((P+((-t:ℝ):ℂ) • A)^4).trace =
      ((8*t^3:ℝ):ℂ)*(A*(A*(A*P))).trace := by
    simp only [fourth,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_assoc,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
    simp only [hAAPA,hAPAA,hAPPA,hPAAA,hPAAP,hPAPA,hPAPP,hPPAA,hPPAP,hPPPA,h]
    push_cast
    ring
  rw [← Complex.sub_re,e,Complex.re_ofReal_mul]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
def power (d o : Ω → ℝ) (t : ℝ) := fun x => (d x+t*o x)^4

/-- Only the fourth powers of linear combinations are assumed integrable.
Polarization gives both integrability of the mixed term and its integral. -/
theorem firstMoment (A P : M ι) (h : (A*(P*(P*P))).trace = 0)
    (d o : Ω → ℝ) (hi : ∀ t, Integrable (power d o t) μ)
    (he : ∀ t : ℝ, (∫ x, power d o t x ∂μ) = ((P+(t:ℂ) • A)^4).trace.re) :
    Integrable (fun x => o x*d x^3) μ ∧ (∫ x, o x*d x^3 ∂μ) = 0 := by
  let δ := fun (t : ℝ) x => power d o t x - power d o (-t) x
  have hid (t : ℝ) : Integrable (δ t) μ := (hi t).sub (hi (-t))
  have hd (t : ℝ) : (∫ x, δ t x ∂μ) = 8*t^3*(A*(A*(A*P))).trace.re := by
    unfold δ
    rw [integral_sub (hi _) (hi _),he,he,fourthDifference A P h]
  have e : (fun x => o x*d x^3) = fun x => (1/48:ℝ)*(8*δ 1 x-δ 2 x) := by
    funext x
    unfold δ power
    ring
  constructor
  · rw [e]
    exact (((hid 1).const_mul 8).sub (hid 2)).const_mul _
  · rw [e,integral_const_mul,integral_sub ((hid 1).const_mul 8) (hid 2),
      integral_const_mul,hd,hd]
    ring

theorem integralSquare (d o : Ω → ℝ) (hi : ∀ t, Integrable (power d o t) μ)
    (hi3 : Integrable (fun x => o x*d x^3) μ) (h3 : (∫ x, o x*d x^3 ∂μ) = 0)
    (s : ℝ) (hs : s^2=2) :
    ((1+s)*(∫ x, power d o 1 x ∂μ)+(1-s)*(∫ x, power d o (-1) x ∂μ))/2 =
      ∫ x, (o x^2-d x^2+2*s*o x*d x)^2 ∂μ := by
  have e : (fun x => (o x^2-d x^2+2*s*o x*d x)^2) =
      fun x => (1/2:ℝ)*((1+s)*power d o 1 x+(1-s)*power d o (-1) x)-
        (8*s)*(o x*d x^3) := by
    funext x
    unfold power
    linear_combination 4*o x^2*d x^2*hs
  have hsum : Integrable (fun x => (1+s)*power d o 1 x+(1-s)*power d o (-1) x) μ :=
    ((hi 1).const_mul (1+s)).add ((hi (-1)).const_mul (1-s))
  rw [e,integral_sub (hsum.const_mul (1/2))
    (hi3.const_mul (8*s)),integral_const_mul,
    integral_add ((hi 1).const_mul (1+s)) ((hi (-1)).const_mul (1-s)),
    integral_const_mul,integral_const_mul,integral_const_mul,h3]
  ring

theorem minimumAtZero (d o : Ω → ℝ) (hi : ∀ t, Integrable (power d o t) μ)
    (hi3 : Integrable (fun x => o x*d x^3) μ) (h3 : (∫ x, o x*d x^3 ∂μ) = 0)
    (t : ℝ) : (∫ x, power d o 0 x ∂μ) ≤ ∫ x, power d o t x ∂μ := by
  have h : (fun x => power d o 0 x + (4*t)*(o x*d x^3)) ≤ power d o t := by
    intro x
    unfold power
    linarith only [mul_nonneg (sq_nonneg (t*o x))
      (add_nonneg (sq_nonneg (t*o x+2*d x)) (mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg (d x))))]
  have m := integral_mono ((hi 0).add (hi3.const_mul (4*t))) (hi t) h
  change (∫ x, power d o 0 x + (4*t)*(o x*d x^3) ∂μ) ≤ _ at m
  rwa [integral_add (hi 0) (hi3.const_mul (4*t)),integral_const_mul,h3,mul_zero,add_zero] at m

theorem twoAtomEquality :
    let s := Real.sqrt 2
    let r := Real.sqrt 3
    let p := (r-s)/(2*r)
    let u := -s-r
    let v := -s+r
    0 < p ∧ p < 1 ∧ p*u+(1-p)*v=0 ∧
      p*(u^2-1+2*s*u)^2+(1-p)*(v^2-1+2*s*v)^2=0 := by
  dsimp only
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have hp := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)
  have lt := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)<3)
  refine ⟨div_pos (sub_pos.mpr lt) (by positivity),?_,?_,?_⟩
  · rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.sqrt 3)]
    linarith [Real.sqrt_nonneg 2]
  · field_simp
    ring
  · have u : (-Real.sqrt 2-Real.sqrt 3)^2-1+2*Real.sqrt 2*(-Real.sqrt 2-Real.sqrt 3)=0 := by
      linear_combination hr-hs
    have v : (-Real.sqrt 2+Real.sqrt 3)^2-1+2*Real.sqrt 2*(-Real.sqrt 2+Real.sqrt 3)=0 := by
      linear_combination hr-hs
    rw [u,v]
    ring

end LEMA.EditionTwo

#print axioms LEMA.EditionTwo.fourthDifference
#print axioms LEMA.EditionTwo.firstMoment
#print axioms LEMA.EditionTwo.integralSquare
#print axioms LEMA.EditionTwo.minimumAtZero
#print axioms LEMA.EditionTwo.twoAtomEquality
