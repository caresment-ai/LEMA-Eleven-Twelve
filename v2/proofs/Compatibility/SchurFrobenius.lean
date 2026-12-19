import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.Hadamard

/-! The exact operator norm of an entrywise multiplier for the Frobenius matrix norm. -/

open scoped BigOperators Matrix.Norms.Frobenius NNReal

namespace LEMA.Schur

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Largest coefficient modulus, with value zero for an empty matrix. -/
noncomputable def peak (A : Matrix m n ℂ) : ℝ≥0 :=
  Finset.univ.sup fun p : m × n => ‖A p.1 p.2‖₊

theorem entry_le_peak (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖₊ ≤ peak A :=
  Finset.le_sup (f := fun p : m × n => ‖A p.1 p.2‖₊) (Finset.mem_univ (i, j))

private theorem frobenius_sq (X : Matrix m n ℂ) :
    ‖X‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

/-- Bounding every coefficient bounds the action on all rectangular matrices. -/
theorem norm_hadamard_le (A X : Matrix m n ℂ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i j, ‖A i j‖ ≤ C) : ‖A.hadamard X‖ ≤ C * ‖X‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  simp only [mul_pow, frobenius_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.hadamard_apply, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h i j) 2) (sq_nonneg _)

/-- The Schur multiplier as a continuous complex-linear endomorphism for Frobenius. -/
noncomputable def multiplier (A : Matrix m n ℂ) : Matrix m n ℂ →L[ℂ] Matrix m n ℂ :=
  let L : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ :=
    { toFun := A.hadamard
      map_add' := fun X Y => Matrix.hadamard_add A X Y
      map_smul' := fun c X => Matrix.hadamard_smul A X c }
  L.mkContinuous (peak A : ℝ) fun X =>
    norm_hadamard_le A X (peak A).property fun i j =>
      NNReal.coe_le_coe.mpr (entry_le_peak A i j)

@[simp] theorem multiplier_apply (A X : Matrix m n ℂ) : multiplier A X = A.hadamard X := rfl

/-- One nonzero entry contributes exactly its complex modulus to the Frobenius norm. -/
theorem norm_single [DecidableEq m] [DecidableEq n] (i : m) (j : n) (z : ℂ) :
    ‖(Matrix.single i j z : Matrix m n ℂ)‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_sq]
  calc
    ∑ a, ∑ b, ‖Matrix.single i j z a b‖ ^ 2
        = ∑ b, ‖Matrix.single i j z i b‖ ^ 2 :=
      Finset.sum_eq_single i (fun a _ ha => by simp [Ne.symm ha]) (by simp)
    _ = ‖Matrix.single i j z i j‖ ^ 2 :=
      Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)
    _ = ‖z‖ ^ 2 := by simp

theorem multiplier_single [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) (i : m) (j : n) :
    multiplier A (Matrix.single i j 1) = Matrix.single i j (A i j) := by
  ext a b
  change A a b * (if i = a ∧ j = b then (1 : ℂ) else 0) =
    (if i = a ∧ j = b then A i j else 0)
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [h]

/-- Mathlib's continuous-linear-map operator norm, with its domain and codomain specified. -/
noncomputable def multiplierNorm (A : Matrix m n ℂ) : ℝ :=
  ContinuousLinearMap.opNorm (E := Matrix m n ℂ) (F := Matrix m n ℂ)
    (σ₁₂ := RingHom.id ℂ) (multiplier A)

/-- Testing a uniform estimate on matrix units bounds every symbol coefficient. -/
theorem entry_le_of_bound (A : Matrix m n ℂ) {C : ℝ}
    (h : ∀ X : Matrix m n ℂ, ‖A.hadamard X‖ ≤ C * ‖X‖) (i : m) (j : n) :
    ‖A i j‖ ≤ C := by
  classical
  have hunit := h (Matrix.single i j 1)
  change ‖multiplier A (Matrix.single i j 1)‖ ≤ C * ‖Matrix.single i j (1 : ℂ)‖ at hunit
  simpa only [multiplier_single, norm_single, norm_one, mul_one] using hunit

/-- The coefficient maximum is the least nonnegative uniform bound. -/
theorem peak_isLeast (A : Matrix m n ℂ) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ X : Matrix m n ℂ, ‖A.hadamard X‖ ≤ C * ‖X‖}
      (peak A : ℝ) := by
  refine ⟨⟨(peak A).property, fun X => norm_hadamard_le A X (peak A).property
    (fun i j => NNReal.coe_le_coe.mpr (entry_le_peak A i j))⟩, ?_⟩
  intro C hC
  let c : ℝ≥0 := ⟨C, hC.1⟩
  have h : peak A ≤ c := Finset.sup_le fun (p : m × n) _ =>
    NNReal.coe_le_coe.mp (entry_le_of_bound A hC.2 p.1 p.2)
  exact NNReal.coe_le_coe.mpr h

/-- Exact Schatten-2 multiplier norm, including either empty index type. -/
theorem opNorm_eq_peak (A : Matrix m n ℂ) : multiplierNorm A = (peak A : ℝ) := by
  change sInf {C : ℝ | 0 ≤ C ∧ ∀ X : Matrix m n ℂ, ‖A.hadamard X‖ ≤ C * ‖X‖} = _
  exact (peak_isLeast A).csInf_eq

theorem entry_le_opNorm (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ multiplierNorm A := by
  rw [opNorm_eq_peak]
  exact NNReal.coe_le_coe.mpr (entry_le_peak A i j)

/-- For nonempty rectangle dimensions a single matrix unit attains the norm. -/
theorem exists_unit_attains [Nonempty m] [Nonempty n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) :
    ∃ (i : m) (j : n), ‖(Matrix.single i j (1 : ℂ) : Matrix m n ℂ)‖ = 1 ∧
      ‖multiplier A (Matrix.single i j 1)‖ = multiplierNorm A := by
  obtain ⟨p, _, hp⟩ := Finset.univ.exists_max_image
    (fun q : m × n => ‖A q.1 q.2‖₊) Finset.univ_nonempty
  have hg : peak A = ‖A p.1 p.2‖₊ :=
    le_antisymm (Finset.sup_le fun q hq => hp q hq) (entry_le_peak A p.1 p.2)
  refine ⟨p.1, p.2, ?_, ?_⟩
  · rw [norm_single, norm_one]
  · rw [multiplier_single, norm_single, opNorm_eq_peak, hg, coe_nnnorm]

end LEMA.Schur
