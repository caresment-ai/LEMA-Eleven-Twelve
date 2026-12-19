import Compatibility.SchurCutFive

/-! The diagonal sign reflection at the eleven–twelve transition.
The first dimension counts blocks, the second is the size of each block.
The same fourth-power comparisons hold at both dual exponents. -/

noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve

theorem order_mono {n k : ℕ} (hn : n ≤ k) (m : ℕ) :
    levelNorm n m ≤ levelNorm k m := by
  unfold levelNorm
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨X,rfl⟩
  obtain ⟨Y,hy,hr⟩ := extend_order hn X
  have bound := (level_spec k m).2 Y
  rw [hr,hy] at bound
  exact bound

/-- An exact upper envelope up to eleven, a strict separation at level five,
and the unattained supremum at order twelve. -/
def Transition (L : ℕ → ℕ → ℝ) (n m : ℕ) : Prop :=
  L n m ^ 4 ≤ L 11 m ^ 4 ∧
  L 11 m ^ 4 = Exact.ratio ∧
  Exact.ratio < 5828322/1000000 ∧
  5828322/1000000 < L 12 5 ^ 4 ∧
  IsLUB {v : ℝ | ∃ k : ℕ, 0 < k ∧ v = L 12 k} (Real.sqrt (1 + Real.sqrt 2)) ∧
  ∀ k : ℕ, 0 < k → L 12 k < Real.sqrt (1 + Real.sqrt 2)

theorem eleven_twelve_transition {n m : ℕ} (hn : n ≤ 11) (hm : 0 < m) :
    Transition levelNorm n m ∧ Transition level43 n m := by
  have dual : level43 = levelNorm := funext fun i => funext (level_duality i)
  rw [dual, and_self]
  have nn : 0 ≤ levelNorm n m :=
    (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ((level_spec n m).2 0)
  exact ⟨pow_le_pow_left₀ nn (order_mono hn m) 4, (Exact.all_levels m hm).1,
    Exact.ratio_cut, Exact.separation_five.2.1, fixed_symbol (n := 12) (by decide)⟩

end LEMA.Schur.SchattenFour.Reflection.Twelve
