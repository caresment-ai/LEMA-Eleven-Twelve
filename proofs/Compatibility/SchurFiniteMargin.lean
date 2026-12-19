import Compatibility.SchurFiniteStrict
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Matrix
open scoped Matrix Matrix.Norms.Frobenius BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection

theorem positive_moment {d : ℕ} (X : Sq d) (hx : X≠0) : 0<moment X := by
  apply lt_of_le_of_ne (moment_nonneg X)
  intro h
  let G := Xᴴ*X
  have hg : Gᴴ=G := (Matrix.isHermitian_conjTranspose_mul_self X).eq
  have z : G=0 := gram_trace_zero G (by rw [hg,← pow_two]; exact h.symm)
  apply hx
  apply gram_trace_zero
  change G.trace.re=0
  rw [z];simp

theorem scale_moment {d : ℕ} (x : ℝ) (X : Sq d) :
    moment (x • X)=x^4*moment X := by
  have eq : x • X=(x:ℂ) • X := by ext i j; simp
  rw [eq]
  simp [moment,Matrix.conjTranspose_smul,
    pow_two,smul_smul,Matrix.trace_smul,Complex.mul_re,Complex.mul_im]
  ring; simp

theorem scale_flip {d : ℕ} (c : ℝ) (X : Sq d) : flip d (c • X)=c • flip d X := by
  ext i j;by_cases h : i=j <;> simp [flip_apply,h]

private theorem unitize {d : ℕ} (X : Sq d) (hx : X≠0) :
    ‖X‖⁻¹ • X∈Metric.sphere (0:Sq d) 1 := by
  simp [norm_smul,hx]

/-- In positive dimension the bound is attained by a nonzero matrix. -/
theorem attained_fourth_bound (d : ℕ) (hd : 0<d) :
    ∃ A : Sq d, 0<moment A ∧ ∀ X : Sq d,
      moment (flip d X)≤(moment (flip d A)/moment A)*moment X := by
  classical
  letI : NeZero d := ⟨hd.ne'⟩
  let S := Metric.sphere (0:Sq d) 1
  let q := fun X : Sq d => moment (flip d X)/moment X
  have sphere_ne (X : Sq d) (h : X∈S) : X≠0 := by
    rintro rfl; simp [S] at h
  have ex : S.Nonempty := ⟨_,unitize (1:Sq d) one_ne_zero⟩
  have cm : Continuous (fun X : Sq d => moment X) := by unfold moment;fun_prop
  have cf : Continuous (fun X : Sq d => flip d X) := by
    apply continuous_pi;intro i;apply continuous_pi;intro j
    by_cases h : i=j <;> simp [flip_apply,h] <;> fun_prop
  have cq : ContinuousOn q S := (cm.comp cf).continuousOn.div cm.continuousOn
    (fun X h => (positive_moment X (sphere_ne X h)).ne')
  obtain ⟨A,ha,hmax⟩ := (isCompact_sphere (0:Sq d) 1).exists_isMaxOn ex cq
  refine ⟨A,positive_moment A (sphere_ne A ha),?_⟩
  intro X
  by_cases hx : X=0
  · subst X;have f : flip d 0=0 := by ext i j;simp [flip_apply]
    simp [f,moment]
  let c := ‖X‖⁻¹
  have cp : 0<c := inv_pos.mpr (norm_pos_iff.mpr hx)
  have inS : c • X∈S := unitize X hx
  have t := (div_le_iff₀ (positive_moment _ (sphere_ne _ inS))).mp (hmax inS)
  change moment (flip d (c • X))≤q A*moment (c • X) at t
  rw [scale_flip,scale_moment,scale_moment,mul_left_comm] at t
  exact le_of_mul_le_mul_left t (pow_pos cp 4)

/-- Each fixed matrix size has a strict margin below the sharp bound over all sizes. -/
theorem finite_uniform_margin (d : ℕ) : ∃ C : ℝ, C<3+2*Real.sqrt 2 ∧
    ∀ X : Sq d, norm4 (flip d X)^4 ≤ C*norm4 X^4 := by
  cases d with
  | zero =>
    refine ⟨0,by positivity,?_⟩
    intro X
    have h : flip 0 X=0 := Subsingleton.elim _ _
    simp [h,norm4_pow_four,moment]
  | succ k =>
    obtain ⟨A,pa,hb⟩ := attained_fourth_bound (k+1) (by omega)
    refine ⟨_,(div_lt_iff₀ pa).2 ?_,fun X => by simpa only [norm4_pow_four] using hb X⟩
    simpa only [norm4_pow_four] using finite_strict (k+1) A (by rwa [norm4_pow_four])

end LEMA.Schur.SchattenFour.Reflection
