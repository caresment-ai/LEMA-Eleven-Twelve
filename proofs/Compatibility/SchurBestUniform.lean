import Compatibility.SchurWalshLaw
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

open Filter Topology
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection

/-- Any constant valid on every finite square must also bound real two-point laws
at every probability strictly between zero and one. -/
theorem all_laws_of_uniform (C : ℝ)
    (hC : ∀ d (X : Sq d), norm4 (flip d X)^4 ≤ C*norm4 X^4)
    (p x y : ℝ) (hp : 0<p) (hp' : p<1) : reflectedLaw p x y ≤ C*law p x y := by
  let N (k : ℕ) : ℕ := 2^k
  let m (k : ℕ) : ℕ := ⌊p*(N k : ℝ)⌋₊
  let weight (k : ℕ) := (m k : ℝ)/(N k : ℝ)
  have hN (k : ℕ) : 0 < (N k : ℝ) := by dsimp [N]; positivity
  have hm (k : ℕ) : m k ≤ N k := by
    have hlt : p*(N k : ℝ) < (N k : ℝ) := by nlinarith only [mul_pos (sub_pos.mpr hp') (hN k)]
    exact ((Nat.floor_lt (mul_nonneg hp.le (hN k).le)).2 hlt).le
  have bounds (k : ℕ) : reflectedLaw (weight k) x y ≤ C*law (weight k) x y := by
    obtain ⟨X, hin, hout⟩ := realize_dyadic k (m k) (hm k) x y
    have h := hC (N k) X
    rw [hout, hin] at h
    change (N k : ℝ)^5*reflectedLaw (weight k) x y ≤ C*((N k : ℝ)^5*law (weight k) x y) at h
    by_contra! hh
    have hpos : 0 < (N k : ℝ)^5 := pow_pos (hN k) _
    nlinarith only [mul_lt_mul_of_pos_left hh hpos, h]
  have hn : Tendsto (fun k : ℕ => (N k : ℝ)) atTop atTop := by
    simpa [N] using (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ)<2))
  have hw : Tendsto weight atTop (𝓝 p) :=
    (tendsto_nat_floor_mul_div_atTop hp.le).comp hn
  have hleft : Continuous (fun q : ℝ => reflectedLaw q x y) := by unfold reflectedLaw law mean; fun_prop
  have hright : Continuous (fun q : ℝ => C*law q x y) := by unfold law; fun_prop
  exact le_of_tendsto_of_tendsto (hleft.continuousAt.tendsto.comp hw)
    (hright.continuousAt.tendsto.comp hw) (Eventually.of_forall bounds)

private theorem extremal_law :
    ∃ p x y : ℝ, 0<p ∧ p<1 ∧ 0<law p x y ∧
      reflectedLaw p x y=(3+2*Real.sqrt 2)*law p x y := by
  let r := Real.sqrt 2
  let u := Real.sqrt 3
  have hr : r^2=2 := Real.sq_sqrt (by norm_num)
  have hu : u^2=3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0<r := Real.sqrt_pos.2 (by norm_num)
  have hu0 : 0<u := Real.sqrt_pos.2 (by norm_num)
  have hru : r<u := by
    by_contra! h
    nlinarith only [hr, hu, mul_nonneg (sub_nonneg.mpr h) (add_pos hr0 hu0).le]
  let a := r+u
  let b := r-u
  have ha : 0<a := add_pos hr0 hu0
  have hb : b<0 := sub_neg.mpr hru
  have hab : 0<a-b := by linarith
  let p := -b/(a-b)
  have hp : 0<p := div_pos (neg_pos.mpr hb) hab
  have hp' : p<1 := by dsimp [p]; apply (div_lt_iff₀ hab).2; linarith
  have hz : p*a+(1-p)*b=0 := by
    dsimp [p]; field_simp [hab.ne']; ring
  have hm : mean p (1-a) (1-b)=1 := by unfold mean; linear_combination -hz
  have ha2 : a^2=2*r*a+1 := by dsimp [a]; nlinarith only [hr, hu]
  have hb2 : b^2=2*r*b+1 := by dsimp [b]; nlinarith only [hr, hu]
  have term (v : ℝ) (hv : v^2=2*r*v+1) :
      (1+v)^4-(3+2*r)*(1-v)^4=(32+16*r)*v := by
    linear_combination ((-2-2*r)*v^2+(8+4*r)*v+(2+2*r))*hv+
      (-4*v^3+8*v^2+4*v)*hr
  refine ⟨p, 1-a, 1-b, hp, hp', ?_, ?_⟩
  · unfold law
    have : 0 < 1-b := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg hp.le (by positivity))
      (mul_pos (sub_pos.mpr hp') (pow_pos this _))
  · unfold reflectedLaw
    rw [hm]
    unfold law
    change _ = (3+2*r)*_
    linear_combination p*term a ha2 + (1-p)*term b hb2 + (32+16*r)*hz

/-- The optimal dimension-independent bound for the fourth power of the Schatten-four
quotient. No claim about attaining the uniform supremum in a fixed finite order is needed. -/
theorem sharp_uniform_fourth :
    IsLeast {C : ℝ | ∀ d (X : Sq d), norm4 (flip d X)^4 ≤ C*norm4 X^4}
      (3+2*Real.sqrt 2) := by
  refine ⟨universal_upper, ?_⟩
  intro C hC
  obtain ⟨p,x,y,hp,hp',hin,hout⟩ := extremal_law
  have h := all_laws_of_uniform C hC p x y hp hp'
  rw [hout] at h
  by_contra! hh
  linarith only [h, mul_lt_mul_of_pos_right hh hin]

/-- Optimal dimension-independent induced norm, in the original Schatten norm units. -/
theorem sharp_uniform :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ d (X : Sq d), norm4 (flip d X) ≤ C*norm4 X}
      (Real.sqrt (1+Real.sqrt 2)) := by
  let F := Real.sqrt (1+Real.sqrt 2)
  have hF : F^4 = 3+2*Real.sqrt 2 := by
    have h : F^2=1+Real.sqrt 2 := Real.sq_sqrt (by positivity)
    rw [show F^4=(F^2)^2 by ring, h]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hpos : 0 ≤ F := Real.sqrt_nonneg _
  constructor
  · refine ⟨hpos, ?_⟩
    intro d X
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (mul_nonneg hpos (Real.sqrt_nonneg _))
    rw [mul_pow, hF]
    exact universal_upper d X
  · rintro C ⟨hc, hb⟩
    have hC : 3+2*Real.sqrt 2 ≤ C^4 := sharp_uniform_fourth.2 (by
      intro d X
      simpa only [mul_pow] using pow_le_pow_left₀ (Real.sqrt_nonneg _) (hb d X) 4)
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) hc
    change F^4 ≤ C^4
    rw [hF]
    exact hC

end LEMA.Schur.SchattenFour.Reflection
