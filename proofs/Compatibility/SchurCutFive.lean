import Compatibility.SchurCutCore

/-! Best coefficients for the rank-five/rank-forty-nine construction.
The imaginary offset is allowed. The positive maximizer is realized at level five. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Cut
open LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap
open LEMA.Schur.SchattenFour.Reflection.Twelve.Exact

set_option maxHeartbeats 3200000

def rootFive : ℝ := Real.sqrt (Real.sqrt 238140-245)

def den (t v : ℝ) :=
  (5*((t-49)^2+v^2)^2+49*((t+5)^2+v^2)^2)/54

def bestFive : ℝ := den (-rootFive) 0 / den rootFive 0

theorem root_spec : 0 < rootFive ∧ 3*rootFive^4+1470*rootFive^2=534345 := by
  have a := Real.sq_sqrt (show (0:ℝ) ≤ 238140 by norm_num)
  have p : 0 < Real.sqrt 238140-245 := by
    nlinarith only [a,Real.sqrt_nonneg 238140]
  unfold rootFive
  refine ⟨Real.sqrt_pos.mpr p,?_⟩
  rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt p.le]
  linarith only [a]

theorem den_pos (t v : ℝ) : 0 < den t v := by
  unfold den
  by_cases h : t=49
  · subst t; positivity
  · have g := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    positivity

theorem five_identity (t v : ℝ) :
    den (-rootFive) 0*den t v-den (-t) v*den rootFive 0 =
      86240*rootFive*((t-rootFive)^2*((t+rootFive)^2+2*rootFive^2+1470)+
        2*v^2*(t^2+245)+v^4) := by
  unfold den
  linear_combination 86240*(t-rootFive)*root_spec.2

theorem best_pair (t v : ℝ) : den (-t) v / den t v ≤ bestFive := by
  rw [bestFive,div_le_div_iff₀ (den_pos _ _) (den_pos _ _),← sub_nonneg,five_identity]
  have h := root_spec.1
  positivity

theorem pair_unique (t v : ℝ) :
    den (-t) v / den t v = bestFive ↔ t=rootFive ∧ v=0 := by
  constructor
  · intro h
    rw [bestFive,div_eq_div_iff (den_pos _ _).ne' (den_pos _ _).ne'] at h
    have e := five_identity t v
    rw [h,sub_self] at e
    have p := root_spec.1
    constructor
    · by_contra ht
      have g := sq_pos_of_ne_zero (sub_ne_zero.mpr ht)
      exact (show 0 < 86240*rootFive*((t-rootFive)^2*((t+rootFive)^2+2*rootFive^2+1470)+
        2*v^2*(t^2+245)+v^4) by positivity).ne e
    · by_contra hv
      have g := sq_pos_of_ne_zero hv
      exact (show 0 < 86240*rootFive*((t-rootFive)^2*((t+rootFive)^2+2*rootFive^2+1470)+
        2*v^2*(t^2+245)+v^4) by positivity).ne e
  · rintro ⟨rfl,rfl⟩
    rfl

theorem better_five :
    8494092445275876178867/1457381970072236756367 ≤ bestFive ∧
    (678881892386467255588224853:ℝ)/116479805951137342008328533 <
      8494092445275876178867/1457381970072236756367 := by
  have h := best_pair (222991/14305) 0
  norm_num [den] at h
  exact ⟨h,by norm_num⟩

theorem optimal_five_witness :
    ∃ X : B (Fin 5), 0 < moment X ∧ moment (reflect X)/moment X=bestFive := by
  have ha : 1 < nextA 6 := by norm_num [nextA]
  let g := iterate six (by norm_num) (by linarith only [ha])
  have ranks (i : I) : (g.e i).trace.re ≤ (↑(5:ℕ):ℝ) := by
    rw [Nat.cast_ofNat]
    exact five_ranks i
  have base : law (nextA 6)⁻¹ (rootFive-49) (rootFive+5) = den rootFive 0 := by
    unfold law nextA den
    ring
  have top : reflectedLaw (nextA 6)⁻¹ (rootFive-49) (rootFive+5) = den (-rootFive) 0 := by
    unfold reflectedLaw mean law nextA den
    ring
  obtain ⟨X,hx,h⟩ := realize_law g ha (m := 5) ranks (rootFive-49) (rootFive+5)
    (by rw [base]; exact den_pos _ _)
  exact ⟨X,hx,by rw [h,top,base,bestFive]⟩

end LEMA.Schur.SchattenFour.Reflection.Twelve.Cut
