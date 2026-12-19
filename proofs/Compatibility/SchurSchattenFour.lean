import Compatibility.SchurFrobenius
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Fourth Schatten moment and the sharp norm of the two-by-two sign multiplier. -/

open scoped BigOperators Matrix ComplexConjugate
open Matrix

namespace LEMA.Schur.SchattenFour

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Fourth Schatten moment from the ordinary trace of the squared Gram matrix. -/
noncomputable def moment (X : Matrix m n ℂ) : ℝ := ((Xᴴ * X) ^ 2).trace.re

/-- The Schatten-four norm, implemented using its nonnegative fourth root. -/
noncomputable def norm4 (X : Matrix m n ℂ) : ℝ := Real.sqrt (Real.sqrt (moment X))

/-- Spectral interpretation. Each Gram eigenvalue is a squared singular value. -/
theorem moment_eq_sum_gram_eigenvalues_sq (X : Matrix m n ℂ) :
    moment X = ∑ i, ((isHermitian_conjTranspose_mul_self X).eigenvalues i) ^ 2 := by
  let G := Xᴴ * X
  let h : G.IsHermitian := isHermitian_conjTranspose_mul_self X
  have ht : (G ^ 2).trace = ∑ i, ((h.eigenvalues i : ℂ) ^ 2) := by
    conv_lhs => rw [h.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
      trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
    all_goals rfl
  change (G ^ 2).trace.re = _
  rw [ht]
  simp [← Complex.ofReal_pow]

theorem moment_nonneg (X : Matrix m n ℂ) : 0 ≤ moment X := by
  rw [moment_eq_sum_gram_eigenvalues_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm4_pow_four (X : Matrix m n ℂ) : norm4 X ^ 4 = moment X := by
  calc
    norm4 X ^ 4 = (norm4 X ^ 2) ^ 2 := by ring
    _ = moment X := by rw [norm4, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (moment_nonneg _)]

abbrev Two := Matrix (Fin 2) (Fin 2) ℂ

/-- The real Hadamard sign matrix, considered over the complex numbers. -/
def signs : Two := Matrix.of fun i j => if i = 1 ∧ j = 1 then -1 else 1

/-- Every entry is one (including off-diagonal entries). -/
def ones : Two := Matrix.of fun _ _ => 1

theorem signs_hadamard_self : signs.hadamard signs = ones := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = 1 ∧ j = 1 <;> simp [signs, ones, hij]

theorem peak_signs : LEMA.Schur.peak signs = 1 := by
  apply le_antisymm
  · refine Finset.sup_le fun (p : Fin 2 × Fin 2) _ => ?_
    change ‖(if p.1 = 1 ∧ p.2 = 1 then (-1 : ℂ) else 1)‖₊ ≤ 1
    split <;> simp
  · simpa [signs] using LEMA.Schur.entry_le_peak signs (0 : Fin 2) 0

theorem moment_signs : moment signs = 8 := by
  norm_num [moment, pow_two, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, signs]

theorem moment_ones : moment ones = 16 := by
  norm_num [moment, pow_two, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, ones]

/-- Squared Hilbert–Schmidt norm, used to compare input and output. -/
private noncomputable def mass (X : Two) : ℝ := (Xᴴ * X).trace.re

private theorem mass_hadamard_signs (X : Two) : mass (signs.hadamard X) = mass X := by
  simp [mass, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, signs]

private theorem two_column_bounds (X : Two) :
    moment X ≤ mass X ^ 2 ∧ mass X ^ 2 ≤ 2 * moment X := by
  let h := isHermitian_conjTranspose_mul_self X
  have hm : mass X = h.eigenvalues 0 + h.eigenvalues 1 := by
    unfold mass
    rw [h.trace_eq_sum_eigenvalues, Fin.sum_univ_two]
    simp
  have h0 := eigenvalues_conjTranspose_mul_self_nonneg X (0 : Fin 2)
  have h1 := eigenvalues_conjTranspose_mul_self_nonneg X (1 : Fin 2)
  change 0 ≤ h.eigenvalues 0 at h0
  change 0 ≤ h.eigenvalues 1 at h1
  rw [moment_eq_sum_gram_eigenvalues_sq, Fin.sum_univ_two, hm]
  change h.eigenvalues 0 ^ 2 + h.eigenvalues 1 ^ 2 ≤ _ ∧ _ ≤ 2 * (h.eigenvalues 0 ^ 2 + h.eigenvalues 1 ^ 2)
  constructor
  · nlinarith [mul_nonneg h0 h1]
  · nlinarith [sq_nonneg (h.eigenvalues 0 - h.eigenvalues 1)]

/-- Positive fourth root of two. -/
noncomputable def factor : ℝ := Real.sqrt (Real.sqrt 2)

theorem factor_pow_four : factor ^ 4 = 2 := by
  calc
    factor ^ 4 = (factor ^ 2) ^ 2 := by ring
    _ = 2 := by rw [factor, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem one_lt_factor : 1 < factor := by
  by_contra! h
  have h4 : factor ^ 4 ≤ (1 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 4
  rw [factor_pow_four] at h4
  norm_num at h4

/-- Upper bound for every complex input, including nonsymmetric matrices. -/
theorem uniform_bound (X : Two) : norm4 (signs.hadamard X) ≤ factor * norm4 X := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  change norm4 (signs.hadamard X) ^ 4 ≤ (factor * norm4 X) ^ 4
  rw [norm4_pow_four, mul_pow, factor_pow_four, norm4_pow_four]
  calc
    moment (signs.hadamard X) ≤ mass (signs.hadamard X) ^ 2 := (two_column_bounds _).1
    _ = mass X ^ 2 := by rw [mass_hadamard_signs]
    _ ≤ 2 * moment X := (two_column_bounds _).2

theorem signs_attain : norm4 (signs.hadamard signs) = factor * norm4 signs := by
  apply le_antisymm (uniform_bound signs)
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (Real.sqrt_nonneg _)
  change (factor * norm4 signs) ^ 4 ≤ norm4 (signs.hadamard signs) ^ 4
  rw [mul_pow, factor_pow_four, norm4_pow_four, moment_signs, signs_hadamard_self,
    norm4_pow_four, moment_ones]
  norm_num

/-- The sharp induced S4-to-S4 norm, characterized as the least uniform bound. -/
theorem sharp_constant :
    IsLeast {C : ℝ | ∀ X : Two, norm4 (signs.hadamard X) ≤ C * norm4 X} factor := by
  refine ⟨uniform_bound, ?_⟩
  intro C hC
  have h := hC signs
  rw [signs_attain] at h
  have hp : 0 < norm4 signs := by
    unfold norm4
    rw [moment_signs]
    exact Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))
  by_contra! hc
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right hc hp)

/-- The coefficient maximum from L006 is not an S4 uniform bound. -/
theorem peak_bound_fails :
    ¬ (∀ X : Two, norm4 (signs.hadamard X) ≤ (LEMA.Schur.peak signs : ℝ) * norm4 X) := by
  intro bad
  have h := sharp_constant.2 bad
  rw [peak_signs] at h
  exact (not_le_of_gt one_lt_factor) h

end LEMA.Schur.SchattenFour
