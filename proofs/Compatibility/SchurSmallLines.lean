import Compatibility.SchurElevenLevels

/-! Two lower supporting lines, separated at x = 8. The nonnegative
slack u-x^2 allows nonnormal matrices in the trace reflection theorem. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Small
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap
open LEMA.Schur.SchattenFour.Reflection.Twelve.Exact

set_option maxHeartbeats 3200000

def b := par^2
def w := par*weight
def c := b^2-6*b-8*w-3
def slope := 4+12*w+12*b+4*w*b
def cost (x u : ℝ) := (u+b)^2+4*b*x^2-4*w*x*(u+b)
def side (x : ℝ) : ℝ := if 8 ≤ x then -10 else 1

theorem params : 3*b^2+60*b=910 ∧ 9*w=b+91/3 := by
  constructor
  · unfold b
    linear_combination quartic.2
  · unfold b w weight coef lam tau
    linear_combination quartic.2/30

theorem ranges :
    10083/1000 ≤ b ∧ b ≤ 10084/1000 ∧ 449/100 ≤ w ∧ w ≤ 4491/1000 := by
  have bn : 0 ≤ b := sq_nonneg par
  have lo : 10083/1000 ≤ b := by
    by_contra! h
    nlinarith only [params.1,mul_nonneg bn (sub_nonneg.mpr h.le),h]
  have hi : b ≤ 10084/1000 := by
    by_contra! h
    nlinarith only [params.1,mul_nonneg bn (sub_nonneg.mpr h.le),h]
  exact ⟨lo,hi,by linarith only [lo,params.2],by linarith only [hi,params.2]⟩

theorem margins : 0 < c ∧ c < 23/10 ∧ 350 ≤ slope := by
  obtain ⟨l,r,s,t⟩ := ranges
  unfold c slope
  exact ⟨by linarith only [params.1,r,t],by linarith only [params.1,l,s],
    by nlinarith only [l,s]⟩

theorem tails (x u : ℝ) (hu : x^2 ≤ u) (hx : x ≤ 1 ∨ 8 ≤ x) :
    cost x (x^2) ≤ cost x u := by
  obtain ⟨l,_,s,t⟩ := ranges
  have h : 0 ≤ x^2+b-2*w*x := by
    rcases hx with q | q
    · nlinarith only [l,t,sq_nonneg x,mul_nonneg (by linarith : 0 ≤ w) (sub_nonneg.mpr q)]
    · nlinarith only [l,t,q,mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr q),
        mul_nonneg (by linarith : 0 ≤ x) (sub_nonneg.mpr t)]
  unfold cost
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u-x^2+2*(x^2+b-2*w*x) by linarith)]

theorem low_factor (x : ℝ) :
    cost x (x^2)+slope*x-c =
      (x+1)^2*(x^2-(2+4*w)*x+3+8*w+6*b) := by
  unfold cost slope c
  ring

theorem high_factor (x : ℝ) :
    cost x (x^2)+slope*x+10*c =
      (x-10)^2*(x^2+(20-4*w)*x+300-80*w+6*b) := by
  unfold cost slope c
  linear_combination (11/3)*params.1 + (880-132*x)*params.2

theorem two_lines (x u : ℝ) (hu : x^2 ≤ u) :
    c*side x ≤ cost x u+slope*x ∧
    (c-9/2)*side x-81/1600 ≤ cost x u+(slope+9/2)*x := by
  obtain ⟨l,_,s,t⟩ := ranges
  have big (z : ℝ) : 0 ≤ z^2*100 + 9/2*z+81/1600 := by
    nlinarith only [sq_nonneg (10*z+9/40)]
  unfold side
  by_cases hx : 8 ≤ x
  · rw [if_pos hx]
    have h := tails x u hu (Or.inr hx)
    let q := x^2+(20-4*w)*x+300-80*w+6*b
    have ql : x^2+2*x+1 ≤ q := by
      unfold q
      nlinarith only [l,t,mul_nonneg (by linarith : 0 ≤ 18-4*w) (by linarith : 0 ≤ x)]
    have base := mul_nonneg (sq_nonneg (x-10)) (show 0 ≤ q by nlinarith only [ql,hx,sq_nonneg x])
    refine ⟨by linarith only [base,h,high_factor x],?_⟩
    by_cases h9 : 9 ≤ x
    · have hq : 100 ≤ q := by nlinarith only [ql,h9]
      linarith only [big (x-10),mul_le_mul_of_nonneg_left hq (sq_nonneg (x-10)),h,high_factor x]
    · have hq : 80 ≤ q := by nlinarith only [ql,hx]
      have hp := mul_le_mul_of_nonneg_left hq (sq_nonneg (x-10))
      have hh : 1 ≤ (x-10)^2 := by nlinarith
      linarith only [hp,hh,hx,h,high_factor x]
  rw [if_neg hx]
  by_cases one : x ≤ 1
  · have h := tails x u hu (Or.inl one)
    let q := x^2-(2+4*w)*x+3+8*w+6*b
    have ql : 0 ≤ q := by
      unfold q
      nlinarith only [sq_nonneg x,l,s,
        mul_nonneg (by linarith : 0 ≤ 2+4*w) (sub_nonneg.mpr one)]
    have base := mul_nonneg (sq_nonneg (x+1)) ql
    refine ⟨by linarith only [base,h,low_factor x],?_⟩
    by_cases hn : -1 ≤ x
    · linarith only [base,h,low_factor x,hn]
    · have hq : 100 ≤ q := by
        unfold q
        nlinarith only [sq_nonneg x,l,s,
          mul_nonneg (by linarith : 0 ≤ 2+4*w) (sub_nonneg.mpr (le_of_not_ge hn))]
      linarith only [big (x+1),mul_le_mul_of_nonneg_left hq (sq_nonneg (x+1)),h,low_factor x]
  · have sq : -41 ≤ 4*(b-w^2) := by nlinarith only [l,s,t]
    have bot : 4*(b-w^2)*x^2 ≤ cost x u := by
      unfold cost
      nlinarith only [sq_nonneg (u+b-2*w*x)]
    have xm : x^2 ≤ 8*x := by nlinarith
    have z := mul_le_mul_of_nonneg_right sq (sq_nonneg x)
    have y := mul_le_mul_of_nonneg_right margins.2.2 (by linarith : 0 ≤ x)
    constructor <;> linarith only [z,y,xm,bot,one,margins.2.1]

variable {ι : Type} [Fintype ι]

theorem sum_cost (hn : Fintype.card ι ≤ 53) (x u : ι → ℝ)
    (hx : ∑ i, x i=0) (hu : ∀ i, (x i)^2 ≤ u i) :
    0 ≤ ∑ i, cost (x i) (u i) := by
  let k := (Finset.univ.filter (fun i => 8 ≤ x i)).card
  have hs : ∑ i, side (x i) = (Fintype.card ι:ℝ)-11*k := by
    have h (i : ι) : side (x i) = 1 - (if 8 ≤ x i then (11:ℝ) else 0) := by
      unfold side
      split <;> norm_num
    simp only [h,Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one]
    dsimp [k]
    ring
  by_cases hk : 11*k ≤ Fintype.card ι
  · have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (two_lines _ _ (hu i)).1)
    rw [← Finset.mul_sum,hs,Finset.sum_add_distrib,← Finset.mul_sum,hx,mul_zero,add_zero] at a
    exact (mul_nonneg margins.1.le (sub_nonneg.mpr (by exact_mod_cast hk))).trans a
  · have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (two_lines _ _ (hu i)).2)
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hs,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,hx,mul_zero,add_zero] at a
    have hi : 44*Fintype.card ι ≤ 473*k := by omega
    have r : 44*(Fintype.card ι:ℝ) ≤ 473*k := by exact_mod_cast hi
    have h : (Fintype.card ι:ℝ) ≤ 11*k := by exact_mod_cast (le_of_not_ge hk)
    have p := mul_nonneg (sub_nonneg.mpr margins.2.1.le) (sub_nonneg.mpr h)
    linarith only [a,p,r,h]

end LEMA.Schur.SchattenFour.Reflection.Twelve.Small
