import Compatibility.SchurHadamard
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Exact integer certificates for fourth-Schatten moments and row/column sign reductions. -/

open Matrix
open scoped Matrix BigOperators
namespace LEMA.Schur.SchattenFour.SignSearch

variable {m n : Type*} [Fintype m] [Fintype n]

noncomputable def lift (Z : Matrix m n ℤ) : Matrix m n ℂ := Z.map (Int.castRingHom ℂ)
def gram (Z : Matrix m n ℤ) : Matrix n n ℤ := Zᵀ * Z
def intMoment (Z : Matrix m n ℤ) : ℤ := (gram Z * gram Z).trace
def HasSigns (Z : Matrix m n ℤ) : Prop := ∀ i j, Z i j = 1 ∨ Z i j = -1

omit [Fintype n] in
private theorem lift_mul {l : Type*} (A : Matrix l m ℤ) (B : Matrix m n ℤ) :
    lift (A * B) = lift A * lift B := by
  apply Matrix.ext
  intro i j
  simp [lift, Matrix.mul_apply]

omit [Fintype n] in
theorem gram_lift (Z : Matrix m n ℤ) : (lift Z)ᴴ * lift Z = lift (gram Z) := by
  apply Matrix.ext
  intro i j
  simp [lift, gram, Matrix.mul_apply, Matrix.conjTranspose_apply]

private theorem trace_lift (A : Matrix n n ℤ) : (lift A).trace = (A.trace : ℂ) := by
  simp [lift, Matrix.trace, Matrix.diag]

theorem moment_lift [DecidableEq n] (Z : Matrix m n ℤ) : moment (lift Z) = (intMoment Z : ℝ) := by
  unfold moment intMoment
  rw [gram_lift, pow_two, ← lift_mul, trace_lift]
  simp

theorem self_output [DecidableEq n] {Z : Matrix n n ℤ} (hs : HasSigns Z) :
    moment ((lift Z).hadamard (lift Z)) = (Fintype.card n : ℝ) ^ 4 := by
  have he : (lift Z).hadamard (lift Z) = Hadamard.constant n 1 := by
    apply Matrix.ext
    intro i j
    rcases hs i j with h | h <;> simp [lift, Hadamard.constant, h]
  rw [he, Hadamard.moment_allOnes]

def switch (r : m → ℤ) (c : n → ℤ) (Z : Matrix m n ℤ) : Matrix m n ℤ :=
  Matrix.of fun i j => r i * Z i j * c j

omit [Fintype n] in
theorem gram_switch (Z : Matrix m n ℤ) (r : m → ℤ) (c : n → ℤ)
    (hr : ∀ i, r i * r i = 1) (i j : n) :
    gram (switch r c Z) i j = c i * c j * gram Z i j := by
  change (∑ k, (r k * Z k i * c i) * (r k * Z k j * c j)) = c i * c j * ∑ k, Z k i * Z k j
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    _ = (r k * r k) * ((c i * c j) * (Z k i * Z k j)) := by ring
    _ = _ := by rw [hr, one_mul]

theorem intMoment_switch (Z : Matrix m n ℤ) (r : m → ℤ) (c : n → ℤ)
    (hr : ∀ i, r i * r i = 1) (hc : ∀ j, c j * c j = 1) :
    intMoment (switch r c Z) = intMoment Z := by
  change (∑ i, ∑ j, gram (switch r c Z) i j * gram (switch r c Z) j i) =
    ∑ i, ∑ j, gram Z i j * gram Z j i
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [gram_switch Z r c hr i j, gram_switch Z r c hr j i]
  calc
    _ = (c i * c i) * (c j * c j) * (gram Z i j * gram Z j i) := by ring
    _ = _ := by simp only [hc, one_mul]

private theorem sign_square {a : ℤ} (h : a = 1 ∨ a = -1) : a * a = 1 := by
  rcases h with h | h <;> simp [h]

/-- Normalize using a distinguished row and column. -/
def normalizeAt (Z : Matrix m n ℤ) (i₀ : m) (j₀ : n) : Matrix m n ℤ :=
  switch (fun i => Z i j₀) (fun j => Z i₀ j₀ * Z i₀ j) Z

theorem intMoment_normalizeAt (Z : Matrix m n ℤ) (hZ : HasSigns Z) (i₀ : m) (j₀ : n) :
    intMoment (normalizeAt Z i₀ j₀) = intMoment Z := by
  apply intMoment_switch
  · exact fun i => sign_square (hZ i j₀)
  · intro j
    calc
      _ = (Z i₀ j₀ * Z i₀ j₀) * (Z i₀ j * Z i₀ j) := by ring
      _ = 1 := by rw [sign_square (hZ i₀ j₀), sign_square (hZ i₀ j), one_mul]

omit [Fintype m] [Fintype n] in
theorem normalizeAt_row (Z : Matrix m n ℤ) (hZ : HasSigns Z) (i₀ : m) (j₀ j : n) :
    normalizeAt Z i₀ j₀ i₀ j = 1 := by
  change Z i₀ j₀ * Z i₀ j * (Z i₀ j₀ * Z i₀ j) = 1
  calc
    _ = (Z i₀ j₀ * Z i₀ j₀) * (Z i₀ j * Z i₀ j) := by ring
    _ = 1 := by rw [sign_square (hZ i₀ j₀), sign_square (hZ i₀ j), one_mul]

omit [Fintype m] [Fintype n] in
theorem normalizeAt_col (Z : Matrix m n ℤ) (hZ : HasSigns Z) (i₀ i : m) (j₀ : n) :
    normalizeAt Z i₀ j₀ i j₀ = 1 := by
  change Z i j₀ * Z i j₀ * (Z i₀ j₀ * Z i₀ j₀) = 1
  rw [sign_square (hZ i j₀), sign_square (hZ i₀ j₀), one_mul]

end LEMA.Schur.SchattenFour.SignSearch
