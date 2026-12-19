import Compatibility.SchurSchattenFour
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Sharp fourth-Schatten bounds for finite real Hadamard sign symbols over complex inputs. -/

open scoped BigOperators Matrix
open Matrix
namespace LEMA.Schur.SchattenFour.Hadamard

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

noncomputable def gramMass (X : Matrix m n ℂ) : ℝ := (Xᴴ * X).trace.re

/-- Entrywise phase condition in the form used by the Gram diagonal. -/
def IsPhase (A : Matrix m n ℂ) : Prop := ∀ i j, star (A i j) * A i j = 1

omit [DecidableEq n] in
theorem gramMass_hadamard {A : Matrix m n ℂ} (ha : IsPhase A) (X : Matrix m n ℂ) :
    gramMass (A.hadamard X) = gramMass X := by
  unfold gramMass
  apply congrArg Complex.re
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro j _
  change (∑ i, star (A i j * X i j) * (A i j * X i j)) = ∑ i, star (X i j) * X i j
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul]
  calc
    star (X i j) * star (A i j) * (A i j * X i j) =
      (star (A i j) * A i j) * (star (X i j) * X i j) := by ring
    _ = _ := by rw [ha, one_mul]

noncomputable def dimFactor (d : ℕ) : ℝ := Real.sqrt (Real.sqrt (d : ℝ))

theorem dimFactor_pow_four (d : ℕ) : dimFactor d ^ 4 = (d : ℝ) := by
  calc
    dimFactor d ^ 4 = (dimFactor d ^ 2) ^ 2 := by ring
    _ = _ := by rw [dimFactor, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]

theorem mass_bounds (X : Matrix m n ℂ) :
    moment X ≤ gramMass X ^ 2 ∧ gramMass X ^ 2 ≤ (Fintype.card n : ℝ) * moment X := by
  let e := (isHermitian_conjTranspose_mul_self X).eigenvalues
  have hmass : gramMass X = ∑ i, e i := by
    unfold gramMass
    rw [(isHermitian_conjTranspose_mul_self X).trace_eq_sum_eigenvalues]
    simp [e]
  rw [hmass, moment_eq_sum_gram_eigenvalues_sq]
  change (∑ i, e i ^ 2) ≤ (∑ i, e i) ^ 2 ∧ (∑ i, e i) ^ 2 ≤ _ * ∑ i, e i ^ 2
  constructor
  · exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => eigenvalues_conjTranspose_mul_self_nonneg X i
  · simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) (fun _ => (1 : ℝ)) e

/-- A rectangular phase multiplier has a dimension bound in terms of its column count. -/
theorem phase_bound {A : Matrix m n ℂ} (ha : IsPhase A) (X : Matrix m n ℂ) :
    norm4 (A.hadamard X) ≤ dimFactor (Fintype.card n) * norm4 X := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  change norm4 (A.hadamard X) ^ 4 ≤ (dimFactor (Fintype.card n) * norm4 X) ^ 4
  rw [norm4_pow_four, mul_pow, dimFactor_pow_four, norm4_pow_four]
  calc
    moment (A.hadamard X) ≤ gramMass (A.hadamard X) ^ 2 := (mass_bounds _).1
    _ = gramMass X ^ 2 := by rw [gramMass_hadamard ha X]
    _ ≤ _ := (mass_bounds X).2

structure IsSignHadamard (H : Matrix n n ℂ) : Prop where
  sign : ∀ i j, H i j = 1 ∨ H i j = -1
  gram : Hᴴ * H = (Fintype.card n : ℂ) • (1 : Matrix n n ℂ)

theorem IsSignHadamard.phase {H : Matrix n n ℂ} (hh : IsSignHadamard H) : IsPhase H := by
  intro i j
  rcases hh.sign i j with h | h <;> simp [h]

/-- Constant matrices here include off-diagonal entries. -/
def constant (n : Type*) (z : ℂ) : Matrix n n ℂ := Matrix.of fun _ _ => z

theorem hadamard_self {H : Matrix n n ℂ} (hh : IsSignHadamard H) :
    H.hadamard H = constant n 1 := by
  apply Matrix.ext
  intro i j
  rcases hh.sign i j with h | h <;> simp [Matrix.hadamard_apply, constant, h]

omit [DecidableEq n] in
private theorem constant_mul (z w : ℂ) :
    constant n z * constant n w = constant n ((Fintype.card n : ℂ) * (z * w)) := by
  apply Matrix.ext
  intro i j
  simp [constant, Matrix.mul_apply, nsmul_eq_mul]

omit [DecidableEq n] in
private theorem trace_constant (z : ℂ) : (constant n z).trace = (Fintype.card n : ℂ) * z := by
  simp [Matrix.trace, Matrix.diag, constant, nsmul_eq_mul]

theorem moment_allOnes : moment (constant n 1) = (Fintype.card n : ℝ) ^ 4 := by
  have hs : (constant n 1)ᴴ = constant n 1 := by
    apply Matrix.ext
    intro i j
    simp [constant, Matrix.conjTranspose_apply]
  have ht : (((constant n 1)ᴴ * constant n 1) ^ 2).trace =
      (((Fintype.card n : ℝ) ^ 4 : ℝ) : ℂ) := by
    rw [hs, pow_two, constant_mul, constant_mul, trace_constant]
    push_cast
    ring
  simpa only [moment, Complex.ofReal_re] using congrArg Complex.re ht

theorem moment_hadamard_input {H : Matrix n n ℂ} (hh : IsSignHadamard H) :
    moment H = (Fintype.card n : ℝ) ^ 3 := by
  have ht : ((Hᴴ * H) ^ 2).trace = (((Fintype.card n : ℝ) ^ 3 : ℝ) : ℂ) := by
    rw [hh.gram, pow_two, Matrix.smul_mul, Matrix.mul_smul, one_mul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
    simp only [smul_eq_mul]
    push_cast
    ring
  simpa only [moment, Complex.ofReal_re] using congrArg Complex.re ht

theorem signs_hadamard : IsSignHadamard signs := by
  constructor
  · intro i j
    by_cases h : i = 1 ∧ j = 1 <;> simp [signs, h]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [signs, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- The same sign matrix is an extremizing input. -/
theorem attains {H : Matrix n n ℂ} (hh : IsSignHadamard H) :
    norm4 (H.hadamard H) = dimFactor (Fintype.card n) * norm4 H := by
  apply le_antisymm (phase_bound hh.phase H)
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (Real.sqrt_nonneg _)
  change (dimFactor (Fintype.card n) * norm4 H) ^ 4 ≤ norm4 (H.hadamard H) ^ 4
  rw [mul_pow, dimFactor_pow_four, norm4_pow_four, moment_hadamard_input hh,
    norm4_pow_four, hadamard_self hh, moment_allOnes]
  exact le_of_eq (by ring)

/-- Least nonnegative multiplier bound, with zero included for the empty space. -/
theorem sharp {H : Matrix n n ℂ} (hh : IsSignHadamard H) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ X : Matrix n n ℂ, norm4 (H.hadamard X) ≤ C * norm4 X}
      (dimFactor (Fintype.card n)) := by
  refine ⟨⟨Real.sqrt_nonneg _, phase_bound hh.phase⟩, ?_⟩
  intro C hC
  by_cases hz : Fintype.card n = 0
  · simpa [dimFactor, hz] using hC.1
  · have hd : (0 : ℝ) < (Fintype.card n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hp : 0 < norm4 H := by
      unfold norm4
      rw [moment_hadamard_input hh]
      exact Real.sqrt_pos.2 (Real.sqrt_pos.2 (pow_pos hd 3))
    have hv := hC.2 H
    rw [attains hh] at hv
    by_contra! hc
    exact (not_lt_of_ge hv) (mul_lt_mul_of_pos_right hc hp)

end LEMA.Schur.SchattenFour.Hadamard
