import Compatibility.SchurElevenWords

/-! Absorb the negative remainder and recover the sharp threshold. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Exact
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap

set_option maxHeartbeats 3200000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def par := optimalParameter 11
def tau := par^2/10
def coef := (tau+3)/2
def lam := 2*par/9
def weight := coef*lam
def loss := 1-coef*lam^2
def ratio := (par*(par^2+30)+90)/(par*(par^2+30)-90)

theorem quartic : 0 < par ∧ 3*par^4+60*par^2=910 := by
  have h := parameter_spec 11 (by decide)
  norm_num at h
  exact h

theorem loss_formula : tau^2-1=81/10*loss := by
  unfold loss coef lam tau
  linear_combination quartic.2/100

theorem coefficients : 1 < weight ∧ 1 < tau ∧ 2 < coef ∧ 0 < loss ∧ loss < 21/10000 := by
  have qa : 30*tau^2+60*tau-91=0 := by
    unfold tau
    linear_combination quartic.2/10
  have ta : 10083/10000 ≤ tau ∧ tau ≤ 10084/10000 := by
    have pos : 0 ≤ tau := div_nonneg (sq_nonneg _) (by norm_num)
    constructor <;> nlinarith only [qa,pos]
  have tl : 1<tau := by linarith [ta.1]
  have cl : 2<coef := by unfold coef; linarith
  have pl : 3<par := by
    have w : 10<par^2 := by unfold tau at tl; linarith
    nlinarith [quartic.1]
  have ln : 2/3<lam := by unfold lam; linarith
  refine ⟨?_,tl,cl,?_,?_⟩
  · unfold weight
    nlinarith only [cl,ln]
  · nlinarith only [loss_formula,tl]
  · nlinarith only [loss_formula,tl,ta.2]

theorem exact_ratio : ratio=(weight+1)/(weight-1) := by
  have w : weight=par*(par^2+30)/90 := by unfold weight coef tau lam; ring
  unfold ratio
  rw [show par*(par^2+30)=90*weight by linarith]
  have p := coefficients.1
  apply (div_eq_div_iff (by linarith : 90*weight-90≠0) (by linarith : weight-1≠0)).2
  ring

theorem absorb (z u j d : ℝ) (hz : 0 ≤ z) (hu : 0 ≤ u) (hj : 0 ≤ j)
    (bound : d ≤ 445*(z+u+j)) :
    0 ≤ tau^2*z+(coef-1)*tau*j+coef*lam^2*u-loss*d := by
  obtain ⟨_,ht,hk,hg,hl⟩ := coefficients
  have t : 1 ≤ tau^2 := by nlinarith
  have k : 1 ≤ (coef-1)*tau := by nlinarith
  have f : 1-loss=coef*lam^2 := by unfold loss; ring
  have z1 := mul_le_mul_of_nonneg_right t hz
  have j1 := mul_le_mul_of_nonneg_right k hj
  rw [← f]
  linarith only [z1,j1,mul_le_mul_of_nonneg_left bound hg.le,
    mul_le_mul_of_nonneg_right hl.le hz,mul_le_mul_of_nonneg_right hl.le hu,
    mul_le_mul_of_nonneg_right hl.le hj,hz,hu,hj]

theorem comparison (A Y D : M ι) (h : Words A Y D) :
    50*((1+weight)*moment (trial A Y (-par/10))+(1-weight)*moment (trial A Y (par/10))) =
      tau^2*zed A Y D+(coef-1)*tau*commErr A Y D+coef*lam^2*offErr A Y D-loss*rem11 A D := by
  rw [trial_moment A Y D h,trial_moment A Y D h]
  have g := loss_formula
  unfold zed commErr offErr rem11 evalQ weight
  unfold loss coef lam tau at g ⊢
  linear_combination -100 * trR (D*D) * g

theorem remainder (A Y D : M ι) (h : Words A Y D)
    (bound : 121*sqN (retained Y D)-11*sqN (high A Y*high A Y) ≤
      12*(363*sqN (retained Y D-((11:ℝ):ℂ) • (Y*Y))+
      132*sqN (high A Y*high A Y-((11:ℝ):ℂ) • (high A Y*Y)))) :
    rem11 A D ≤ 445*(zed A Y D+offErr A Y D+commErr A Y D) := by
  obtain ⟨e,f,g⟩ := variance_identity A Y D h
  obtain ⟨hz,hu,hj⟩ := nonnegative A Y D h
  rw [e,f,g] at bound
  linarith only [bound,hz,hu,hj]

theorem sharp_from_variance (A Y D : M ι) (h : Words A Y D)
    (bound : 121*sqN (retained Y D)-11*sqN (high A Y*high A Y) ≤
      12*(363*sqN (retained Y D-((11:ℝ):ℂ) • (Y*Y))+
      132*sqN (high A Y*high A Y-((11:ℝ):ℂ) • (high A Y*Y)))) :
    moment (trial A Y (par/10)) ≤ ratio*moment (trial A Y (-par/10)) := by
  have w := remainder A Y D h bound
  obtain ⟨hz,hu,hj⟩ := nonnegative A Y D h
  have r := absorb _ _ _ _ hz hu hj w
  rw [← comparison A Y D h] at r
  rw [exact_ratio,div_mul_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.mpr coefficients.1)).2
  linarith only [r]

end LEMA.Schur.SchattenFour.Reflection.Twelve.Exact
