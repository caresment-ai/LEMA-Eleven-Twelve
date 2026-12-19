import Compatibility.SchurSmallLevels

/-! A quantitative form of the two supporting lines. The cost of the
extra diagonal Gram energy is retained in the estimate. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
open LEMA.Schur.SchattenFour.Reflection.Twelve.Small
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap hiding b c
open LEMA.Schur.SchattenFour.Reflection.Twelve.Exact

set_option maxHeartbeats 3200000

theorem numerical : -101/10 ≤ b-w^2 ∧ 359 ≤ slope := by
  obtain ⟨l,_,s,t⟩ := ranges
  unfold slope
  constructor <;> nlinarith only [l,s,t]

theorem slack_lines (x u : ℝ) (hu : x^2 ≤ u) :
    c*side x ≤ cost x u-21*(u-x^2)+slope*x ∧
    (c-9/2)*side x-81/1600 ≤ cost x u-21*(u-x^2)+(slope+9/2)*x := by
  obtain ⟨l,r,s,t⟩ := ranges
  by_cases tail : x ≤ -1/10 ∨ 91/10 ≤ x
  · have q : 21/2 ≤ x^2+b-2*w*x := by
      rcases tail with h | h
      · nlinarith only [l,s,sq_nonneg x,mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ w)]
      · nlinarith only [l,h,mul_le_mul_of_nonneg_left (by linarith : 1/10 ≤ x-2*w) (by linarith : 0 ≤ x)]
    have extra : cost x (x^2) ≤ cost x u-21*(u-x^2) := by
      unfold cost
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
        (show 0 ≤ u+x^2+2*b-4*w*x-21 by linarith only [hu,q])]
    obtain ⟨ha,hb⟩ := two_lines x (x^2) le_rfl
    constructor <;> linarith only [extra,ha,hb]
  have tail : -1/10 < x ∧ x < 91/10 := ⟨lt_of_not_ge (fun h => tail (.inl h)),
    lt_of_not_ge (fun h => tail (.inr h))⟩
  have co : 170 ≤ slope-42*w ∧ slope-42*w ≤ 175 := by
    unfold slope
    constructor <;> nlinarith only [l,r,s,t]
  have sq : x^2 ≤ 9*x+91/100 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr tail.1.le) (sub_nonneg.mpr tail.2.le)]
  have low : 30 ≤ cost x u-21*(u-x^2)+slope*x := by
    unfold cost
    nlinarith only [sq_nonneg (u+b-2*w*x-21/2),
      mul_le_mul_of_nonneg_right numerical.1 (sq_nonneg x),
      mul_le_mul_of_nonneg_right co.1 (sub_nonneg.mpr tail.1.le),co.2,l,sq,tail.2]
  unfold side
  by_cases h : 8 ≤ x
  · rw [if_pos h]
    constructor <;> linarith only [low,h,margins.1]
  · rw [if_neg h]
    constructor <;> linarith only [low,tail.1,margins.2.1]

variable {ι : Type} [Fintype ι]

theorem sum_slack (hn : Fintype.card ι ≤ 53) (x u : ι → ℝ)
    (hx : ∑ i, x i=0) (hu : ∀ i, (x i)^2 ≤ u i) :
    0 ≤ ∑ i, (cost (x i) (u i)-21*(u i-(x i)^2)) := by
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
  · have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (slack_lines _ _ (hu i)).1)
    rw [← Finset.mul_sum,hs,Finset.sum_add_distrib,← Finset.mul_sum,hx,mul_zero,add_zero] at a
    have h : 11*(k:ℝ) ≤ (Fintype.card ι:ℝ) := by exact_mod_cast hk
    exact (mul_nonneg margins.1.le (sub_nonneg.mpr h)).trans a
  · have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (slack_lines _ _ (hu i)).2)
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hs,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,hx,mul_zero,add_zero] at a
    have hi : 44*Fintype.card ι ≤ 473*k := by omega
    have r : 44*(Fintype.card ι:ℝ) ≤ 473*k := by exact_mod_cast hi
    have h : (Fintype.card ι:ℝ) ≤ 11*k := by exact_mod_cast (le_of_not_ge hk)
    have p := mul_nonneg (sub_nonneg.mpr margins.2.1.le) (sub_nonneg.mpr h)
    linarith only [a,p,r,h]

end LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
