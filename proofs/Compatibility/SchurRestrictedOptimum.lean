import Compatibility.SchurReflection

/-! Exact maximum *within* the complex diagonal/off-diagonal family. -/
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection

/-- Positive stationary parameter, characterized and used by a polynomial identity. -/
def optimalParameter (d : ℕ) : ℝ :=
  let c : ℝ := (d : ℝ)-1
  Real.sqrt (Real.sqrt (c^2 + c*((c-1)^2+c)/3)-c)

theorem parameter_spec (d : ℕ) (hd : 3 ≤ d) :
    0 < optimalParameter d ∧
    3*(optimalParameter d)^4 + 6*((d : ℝ)-1)*(optimalParameter d)^2 =
      ((d : ℝ)-1)*((((d : ℝ)-1)-1)^2+((d : ℝ)-1)) := by
  let c : ℝ := (d : ℝ)-1
  have hD : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc : 0 < c := by dsimp [c]; linarith
  let K := c*((c-1)^2+c)
  have hK : 0 < K := by dsimp [K]; positivity
  let r := Real.sqrt (c^2 + K/3)
  have hr2 : r^2=c^2+K/3 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrc : c < r := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hc.le hr0)]
  have ha : 0 < optimalParameter d := Real.sqrt_pos.2 (sub_pos.mpr hrc)
  have ha2 : (optimalParameter d)^2 = r-c := Real.sq_sqrt (sub_nonneg.mpr hrc.le)
  refine ⟨ha, ?_⟩
  change 3*(optimalParameter d)^4+6*c*(optimalParameter d)^2=K
  rw [show (optimalParameter d)^4=((optimalParameter d)^2)^2 by ring, ha2]
  nlinarith only [hr2]

private theorem energy_optimal (c a t s : ℝ) (hc : 2 ≤ c) (ha : 0 < a)
    (hs : 3*a^4+6*c*a^2=c*((c-1)^2+c)) :
    energy (c+1) (-a) 0 * energy (c+1) (-t) (-s) ≤
      energy (c+1) a 0 * energy (c+1) t s := by
  have hpos : 0 ≤ 8*c*(c-1)*a*((t+a)^2*((t-a)^2+2*a^2+6*c)+
      s^2*(2*t^2+s^2+2*c)) := by
    have : 0 ≤ c-1 := by linarith
    positivity
  have e : energy (c+1) a 0 * energy (c+1) t s -
      energy (c+1) (-a) 0 * energy (c+1) (-t) (-s) =
      8*c*(c-1)*a*((t+a)^2*((t-a)^2+2*a^2+6*c)+s^2*(2*t^2+s^2+2*c)) +
      8*c*(c-1)*(t+a)*(c*((c-1)^2+c)-(3*a^4+6*c*a^2)) := by
    unfold energy
    ring
  rw [hs, sub_self, mul_zero, add_zero] at e
  linarith only [e, hpos]

/-- The pair has positive input and output moments; their ratio bounds all complex pairs. -/
theorem optimum_bound (d : ℕ) (hd : 3 ≤ d) (x y : ℂ) :
    energy d (-(optimalParameter d)) 0 * norm4 (flip d (family d x y))^4 ≤
      energy d (optimalParameter d) 0 * norm4 (family d x y)^4 := by
  obtain ⟨ha, hs⟩ := parameter_spec d hd
  have hD : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc : (2 : ℝ) ≤ (d : ℝ)-1 := by linarith
  have he : ∀ t s : ℝ, energy d (-(optimalParameter d)) 0 * energy d (-t) (-s) ≤
        energy d (optimalParameter d) 0 * energy d t s := by
    intro t s
    simpa only [sub_add_cancel] using energy_optimal ((d : ℝ)-1) (optimalParameter d) t s hc ha hs
  have hh : energy d (-(optimalParameter d)) 0 ≤ energy d (optimalParameter d) 0 := by
    have hn : 0 ≤ 8*((d : ℝ)-1)*((d : ℝ)-2)*optimalParameter d := by
      have h1 : 0 ≤ (d : ℝ)-1 := by linarith
      have h2 : 0 ≤ (d : ℝ)-2 := by linarith
      positivity
    unfold energy
    nlinarith only [hn]
  exact family_bound_of_energy d _ _ hh he x y

/-- Rational expression in the single algebraic parameter, used for interval evaluation. -/
theorem optimal_ratio_formula (d : ℕ) (hd : 3 ≤ d) :
    let c : ℝ := (d : ℝ)-1
    let a := optimalParameter d
    energy d a 0 / energy d (-a) 0 =
      (a*(a^2+3*c) + c*(c-1)) / (a*(a^2+3*c) - c*(c-1)) := by
  dsimp only
  let c : ℝ := (d : ℝ)-1
  let a := optimalParameter d
  obtain ⟨ha, hs⟩ := parameter_spec d hd
  change 3*a^4+6*c*a^2=c*((c-1)^2+c) at hs
  have hD : (d : ℝ) = c+1 := by dsimp [c]; ring
  have hin : energy d (-a) 0 = 4*a*(a*(a^2+3*c)-c*(c-1)) := by
    rw [hD]; unfold energy; nlinarith only [hs]
  have hout : energy d a 0 = 4*a*(a*(a^2+3*c)+c*(c-1)) := by
    rw [hD]; unfold energy; nlinarith only [hs]
  change energy d a 0 / energy d (-a) 0 = _
  rw [hout, hin, mul_div_mul_left _ _ (show 4*a ≠ 0 by positivity)]

/-- Maximum of the set of fourth-power quotients on the full complex two-value family. -/
theorem restricted_maximum (d : ℕ) (hd : 3 ≤ d) :
    IsGreatest {r : ℝ | ∃ x y : ℂ, 0 < norm4 (family d x y)^4 ∧
        r = norm4 (flip d (family d x y))^4 / norm4 (family d x y)^4}
      (energy d (optimalParameter d) 0 / energy d (-(optimalParameter d)) 0) := by
  let a := optimalParameter d
  have hD : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h₁ : 0 < a^2 + 0^2 + (d : ℝ) - 1 := by nlinarith [sq_nonneg a]
  have h₂ : 0 ≤ (d : ℝ)-1 := by linarith
  have hp : 0 < energy d (-a) 0 := by
    unfold energy
    rw [neg_sq]
    positivity
  have hd' : (0 : ℝ) < (d : ℝ) := by linarith
  have val (z : ℝ) : norm4 (family d (z : ℂ) 1)^4 = (d : ℝ)*energy d z 0 := by
    simpa [norm4_pow_four] using moment_family_scaled d (z : ℂ) 1
  constructor
  · refine ⟨((-a : ℝ) : ℂ), 1, ?_, ?_⟩
    · rw [val]; exact mul_pos hd' hp
    · rw [flip_family, ← Complex.ofReal_neg, neg_neg, val, val]
      change energy d a 0 / energy d (-a) 0 = _
      rw [mul_div_mul_left _ _ hd'.ne']
  · rintro _ ⟨x, y, hxy, rfl⟩
    apply (div_le_div_iff₀ hxy hp).2
    simpa only [mul_comm] using optimum_bound d hd x y

end LEMA.Schur.SchattenFour.Reflection
