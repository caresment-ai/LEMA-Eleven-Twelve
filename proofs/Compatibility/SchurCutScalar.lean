import Compatibility.SchurMixingCycle

/-! Exact scalar maximization. No division by a vanishing fourth moment.
The complex phase is chosen for the whole trace, not for individual entries. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Cut
open LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap
open LEMA.Schur.SchattenFour.Reflection.Twelve.Exact

set_option maxHeartbeats 3200000

def modulus (z : ℂ) := Real.sqrt (Complex.normSq z)

theorem phase_upper (z u : ℂ) (h : Complex.normSq u=1) :
    (star u*z).re ≤ modulus z := by
  have sq : (star u*z).re^2 ≤ Complex.normSq z := by
    have e : Complex.normSq (star u*z)=Complex.normSq z := by
      rw [map_mul,show Complex.normSq (star u)=1 by simpa using h,one_mul]
    rw [← e]
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg (star u*z).im]
  unfold modulus
  nlinarith only [sq,Real.sq_sqrt (Complex.normSq_nonneg z),
    Real.sqrt_nonneg (Complex.normSq z)]

theorem phase_attained (z : ℂ) :
    ∃ u : ℂ, Complex.normSq u=1 ∧ (star u*z).re=modulus z := by
  by_cases hz : z=0
  · subst z; exact ⟨1,by simp,by simp [modulus]⟩
  let r := modulus z
  have rp : 0 < r := Real.sqrt_pos.2 (Complex.normSq_pos.mpr hz)
  have e : z.re*z.re+z.im*z.im=r^2 := by
    rw [show r=Real.sqrt (Complex.normSq z) by rfl,Real.sq_sqrt (Complex.normSq_nonneg _),
      Complex.normSq_apply]
  refine ⟨⟨z.re/r,z.im/r⟩,?_,?_⟩
  · simp only [Complex.normSq_apply]
    field_simp
    nlinarith only [e]
  · change _=r
    simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    field_simp
    nlinarith only [e]

def passes (d h c : ℝ) : Prop := 0 < h ∧ 4*c*d < h^2

theorem scalar_test {d h c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) :
    (∃ t : ℝ, 0 < -d+h*t^2-c*t^4) ↔ passes d h c := by
  constructor
  · rintro ⟨t,ht⟩
    have pos : 0 < h := by
      by_contra! hneg
      linarith only [ht,hd,mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg t),
        mul_nonneg hc (show 0 ≤ t^4 by positivity)]
    refine ⟨pos,?_⟩
    rcases hc.eq_or_lt with e|e
    · rw [← e]; nlinarith only [sq_pos_of_pos pos]
    · nlinarith only [mul_pos e ht,sq_nonneg (h-2*c*t^2)]
  · rintro ⟨hp,disc⟩
    rcases hc.eq_or_lt with e|e
    · subst c
      refine ⟨Real.sqrt ((d+1)/h),?_⟩
      rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hp.ne']
      linarith
    · let t := Real.sqrt (h/(2*c))
      have ht : 2*c*t^2=h := by
        dsimp [t]
        rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
      refine ⟨t,?_⟩
      have id : 4*c*(-d+h*t^2-c*t^4)=h^2-4*c*d := by
        linear_combination -(2*c*t^2-h)*ht
      have pos : 0 < 4*c*(-d+h*t^2-c*t^4) := by rw [id]; exact sub_pos.mpr disc
      exact pos_of_mul_pos_right pos (by positivity)

end LEMA.Schur.SchattenFour.Reflection.Twelve.Cut
