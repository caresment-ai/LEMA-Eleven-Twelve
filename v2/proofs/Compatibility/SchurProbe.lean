import Compatibility.SchurParity

open Matrix
open scoped Matrix
namespace LEMA.Schur.SchattenFour.SignSearch

theorem lift_hadamard {m n : Type*} (A B : Matrix m n ℤ) :
    lift (A.hadamard B) = (lift A).hadamard (lift B) := by
  ext i j
  simp [lift]

/-- Input with diagonal -a and off-diagonal b for the diagonal-flip symbol. -/
def probe (d : ℕ) (a b : ℤ) : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j =>
  if i = j then -a else b

private theorem probe_moments {d : ℕ} {a b u v : ℤ}
    (hin : intMoment (probe d a b) = u)
    (hout : intMoment ((diagFlipped d).hadamard (probe d a b)) = v) :
    norm4 (lift (probe d a b)) ^ 4 = (u : ℝ) ∧
    norm4 ((lift (diagFlipped d)).hadamard (lift (probe d a b))) ^ 4 = (v : ℝ) := by
  constructor
  · rw [norm4_pow_four, moment_lift, hin]
  · rw [← lift_hadamard, norm4_pow_four, moment_lift, hout]

set_option maxRecDepth 16384 in
theorem probe_three :
    norm4 (lift (probe 3 2 3)) ^ 4 = 1506 ∧
    norm4 ((lift (diagFlipped 3)).hadamard (lift (probe 3 2 3))) ^ 4 = 4098 := by
  exact_mod_cast (probe_moments (d := 3) (a := 2) (b := 3) (u := 1506) (v := 4098)
    (by decide) (by decide))

set_option maxRecDepth 16384 in
theorem probe_five :
    norm4 (lift (probe 5 4 3)) ^ 4 = 13700 ∧
    norm4 ((lift (diagFlipped 5)).hadamard (lift (probe 5 4 3))) ^ 4 = 65540 := by
  exact_mod_cast (probe_moments (d := 5) (a := 4) (b := 3) (u := 13700) (v := 65540)
    (by decide) (by decide))

private theorem self_moments {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℤ) (hs : HasSigns Z) :
    norm4 ((lift Z).hadamard (lift Z)) ^ 4 = (d : ℝ)^4 ∧
    norm4 (lift Z)^4 = (intMoment Z : ℝ) := by
  constructor
  · simpa only [norm4_pow_four, Fintype.card_fin] using self_output hs
  · rw [norm4_pow_four, moment_lift]

/-- One rational two-level input improves on every sign self-witness in order three. -/
theorem beyond_self_three (Z : Matrix (Fin 3) (Fin 3) ℤ) (hs : HasSigns Z) :
    norm4 ((lift Z).hadamard (lift Z))^4 * norm4 (lift (probe 3 2 3))^4 <
    norm4 ((lift (diagFlipped 3)).hadamard (lift (probe 3 2 3)))^4 * norm4 (lift Z)^4 := by
  have h : (33 : ℤ) ≤ intMoment Z := least_three.2 ⟨Z, hs, rfl⟩
  have hr : (33 : ℝ) ≤ (intMoment Z : ℝ) := by exact_mod_cast h
  rcases self_moments Z hs with ⟨h1, h2⟩
  rw [h1, h2, probe_three.1, probe_three.2]
  norm_num
  linarith

/-- One rational two-level input improves on every sign self-witness in order five. -/
theorem beyond_self_five (Z : Matrix (Fin 5) (Fin 5) ℤ) (hs : HasSigns Z) :
    norm4 ((lift Z).hadamard (lift Z))^4 * norm4 (lift (probe 5 4 3))^4 <
    norm4 ((lift (diagFlipped 5)).hadamard (lift (probe 5 4 3)))^4 * norm4 (lift Z)^4 := by
  have h : (145 : ℤ) ≤ intMoment Z := least_five.2 ⟨Z, hs, rfl⟩
  have hr : (145 : ℝ) ≤ (intMoment Z : ℝ) := by exact_mod_cast h
  rcases self_moments Z hs with ⟨h1, h2⟩
  rw [h1, h2, probe_five.1, probe_five.2]
  norm_num
  linarith

end LEMA.Schur.SchattenFour.SignSearch
