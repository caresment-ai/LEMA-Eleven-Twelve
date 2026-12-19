import Compatibility.SchurTransition

open Matrix
open scoped Matrix BigOperators ComplexConjugate
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection
open LEMA.Schur.SchattenFour.Reflection.Twelve
noncomputable section
namespace LEMA.EditionTwo
set_option maxHeartbeats 3200000

open Exact Cut

/-- Rational enclosures. No approximation of a real number by a float is used. -/
theorem elevenInterval :
    (15537669193/10000000000 : ℝ)^4 < ratio ∧
    ratio < (15537669194/10000000000 : ℝ)^4 := by
  let l : ℝ := 317539925707872061/100000000000000000
  let h : ℝ := 317539925707872062/100000000000000000
  have lp : 0 ≤ l := by norm_num [l]
  have hp : 0 ≤ h := by norm_num [h]
  have lo : l ≤ par := by
    by_contra! e
    have a := pow_le_pow_left₀ quartic.1.le e.le 2
    have b := pow_le_pow_left₀ quartic.1.le e.le 4
    dsimp [l] at a b
    linarith only [a,b,quartic.2]
  have hi : par ≤ h := by
    by_contra! e
    have a := pow_le_pow_left₀ hp e.le 2
    have b := pow_le_pow_left₀ hp e.le 4
    dsimp [h] at a b
    linarith only [a,b,quartic.2]
  have low := pow_le_pow_left₀ lp lo 3
  have high := pow_le_pow_left₀ quartic.1.le hi 3
  dsimp [l,h] at lo hi low high
  have pos : 0 < par^3+30*par-90 := by linarith only [lo,low]
  unfold ratio
  rw [show par*(par^2+30)=par^3+30*par by ring,lt_div_iff₀ pos,div_lt_iff₀ pos]
  constructor
  · linarith only [hi,high]
  · linarith only [lo,low]

theorem fiveInterval :
    5828322718206/1000000000000 < bestFive ∧
    bestFive < 5828322718207/1000000000000 := by
  refine ⟨lt_of_lt_of_le ?_ better_five.1, ?_⟩
  · norm_num
  let l : ℝ := 1558832581203429066/100000000000000000
  let h : ℝ := 1558832581203429067/100000000000000000
  have hp : 0 ≤ h := by norm_num [h]
  have lo : l ≤ rootFive := by
    by_contra! e
    have a := pow_le_pow_left₀ root_spec.1.le e.le 2
    have b := pow_le_pow_left₀ root_spec.1.le e.le 4
    dsimp [l] at a b
    linarith only [a,b,root_spec.2]
  have hi : rootFive ≤ h := by
    by_contra! e
    have a := pow_le_pow_left₀ hp e.le 2
    have b := pow_le_pow_left₀ hp e.le 4
    dsimp [h] at a b
    linarith only [a,b,root_spec.2]
  have a := pow_le_pow_left₀ (show 0 ≤ 49-h by norm_num [h])
    (show 49-h ≤ 49-rootFive by linarith) 4
  have b := pow_le_pow_left₀ (show 0 ≤ l+5 by norm_num [l])
    (show l+5 ≤ rootFive+5 by linarith) 4
  have c := pow_le_pow_left₀ (show 0 ≤ rootFive+49 by linarith [root_spec.1])
    (show rootFive+49 ≤ h+49 by linarith) 4
  have d := pow_le_pow_left₀ (show 0 ≤ rootFive-5 by linarith [show 5 ≤ l by norm_num [l]])
    (show rootFive-5 ≤ h-5 by linarith) 4
  dsimp [l,h] at a b c d
  unfold bestFive
  apply (div_lt_iff₀ (den_pos rootFive 0)).2
  unfold den
  linarith only [a,b,c,d]

/-- Fourth moments on the two orthogonal ranges, divided by 54. -/
def pairCost (x y : ℂ) : ℝ :=
  (5 * Complex.normSq x ^ 2 + 49 * Complex.normSq y ^ 2) / 54

def mean54 (x y : ℂ) := (5*x+49*y)/54

def pairRatio (x y : ℂ) : ℝ :=
  pairCost (x - 2*mean54 x y) (y - 2*mean54 x y) / pairCost x y

theorem cost_scale (c x y : ℂ) :
    pairCost (c*x) (c*y) = Complex.normSq c ^ 2 * pairCost x y := by
  unfold pairCost
  rw [map_mul,map_mul]
  ring

theorem ratio_scale (c x y : ℂ) (hc : c ≠ 0) :
    pairRatio (c*x) (c*y) = pairRatio x y := by
  have e : mean54 (c*x) (c*y) = c*mean54 x y := by unfold mean54; ring
  unfold pairRatio
  rw [e,show c*x-2*(c*mean54 x y)=c*(x-2*mean54 x y) by ring,
    show c*y-2*(c*mean54 x y)=c*(y-2*mean54 x y) by ring,cost_scale,cost_scale,
    mul_div_mul_left _ _ (pow_ne_zero 2 (mt Complex.normSq_eq_zero.mp hc))]

theorem reducedRatio (z : ℂ) :
    pairRatio (z-49) (z+5) = den (-z.re) z.im / den z.re z.im := by
  have h : mean54 (z-49) (z+5) = z := by unfold mean54; ring
  unfold pairRatio
  rw [h,show z-49-2*z = -z-49 by ring,show z+5-2*z = -z+5 by ring]
  unfold pairCost den
  norm_num [Complex.normSq_apply]
  ring

def BestLine (x y : ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ x=c*((rootFive:ℂ)-49) ∧ y=c*((rootFive:ℂ)+5)

theorem bestLine_ratio {x y : ℂ} (e : BestLine x y) : pairRatio x y=bestFive := by
  obtain ⟨c,hc,rfl,rfl⟩ := e
  rw [ratio_scale _ _ _ hc,reducedRatio,Complex.ofReal_re,Complex.ofReal_im]
  rfl

theorem complexPairs (x y : ℂ) (hne : x ≠ 0 ∨ y ≠ 0) :
    pairRatio x y ≤ bestFive ∧ (pairRatio x y = bestFive ↔ BestLine x y) := by
  suffices pairRatio x y ≤ bestFive ∧ (pairRatio x y = bestFive → BestLine x y) from
    ⟨this.1,this.2,bestLine_ratio⟩
  by_cases h : x = y
  · subst y
    have hx : x ≠ 0 := or_self_iff.mp hne
    have one : pairRatio x x = 1 := by
      have g := ratio_scale x 1 1 hx
      rw [mul_one] at g
      rw [g]
      have h : mean54 1 1 = 1 := by norm_num [mean54]
      unfold pairRatio
      rw [h]
      norm_num [pairCost,Complex.normSq_apply]
    have gt : 1 < bestFive := by linarith [better_five.1]
    rw [one]
    exact ⟨gt.le,fun h => (gt.ne h).elim⟩
  let c := (y-x)/54
  let z := (5*x+49*y)/(y-x)
  have diff : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hc : c ≠ 0 := div_ne_zero diff (by norm_num)
  have ex : x=c*(z-49) := by unfold c z; field_simp; ring
  have ey : y=c*(z+5) := by unfold c z; field_simp; ring
  have r : pairRatio x y = den (-z.re) z.im / den z.re z.im :=
    calc
      _ = pairRatio (c*(z-49)) (c*(z+5)) := congrArg₂ pairRatio ex ey
      _ = _ := by rw [ratio_scale _ _ _ hc,reducedRatio]
  rw [r]
  refine ⟨best_pair _ _,fun eq => ?_⟩
  obtain ⟨ht,hv⟩ := (pair_unique _ _).mp eq
  have ez : z=(rootFive:ℂ) := Complex.ext ht hv
  rw [ez] at ex ey
  exact ⟨c,hc,ex,ey⟩

end LEMA.EditionTwo

#print axioms LEMA.EditionTwo.elevenInterval
#print axioms LEMA.EditionTwo.fiveInterval
#print axioms LEMA.EditionTwo.cost_scale
#print axioms LEMA.EditionTwo.ratio_scale
#print axioms LEMA.EditionTwo.reducedRatio
#print axioms LEMA.EditionTwo.bestLine_ratio
#print axioms LEMA.EditionTwo.complexPairs
