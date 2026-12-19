import Compatibility.SchurHadamard
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Constructive tensor closure and Sylvester matrices of every order 2^k. -/

open scoped Matrix Kronecker
open Matrix
namespace LEMA.Schur.SchattenFour.Hadamard

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

theorem IsSignHadamard.kronecker {A : Matrix n n ℂ} {B : Matrix p p ℂ}
    (ha : IsSignHadamard A) (hb : IsSignHadamard B) : IsSignHadamard (A ⊗ₖ B) := by
  constructor
  · rintro ⟨i,j⟩ ⟨k,l⟩
    rw [Matrix.kronecker_apply]
    rcases ha.sign i k with h | h <;> rcases hb.sign j l with g | g <;> simp [h, g]
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, ha.gram, hb.gram,
      smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul,
      Fintype.card_prod, Nat.cast_mul]

/-- A binary index at level k has exactly 2^k values. -/
def Index : ℕ → Type
  | 0 => Unit
  | k + 1 => Fin 2 × Index k

instance indexFintype (k : ℕ) : Fintype (Index k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih =>
    letI : Fintype (Index k) := ih
    exact inferInstanceAs (Fintype (Fin 2 × Index k))

instance indexDecidableEq (k : ℕ) : DecidableEq (Index k) := by
  induction k with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ k ih =>
    letI : DecidableEq (Index k) := ih
    exact inferInstanceAs (DecidableEq (Fin 2 × Index k))

theorem card_index (k : ℕ) : Fintype.card (Index k) = 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    change Fintype.card (Fin 2 × Index k) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ, Nat.mul_comm]

noncomputable def sylvester : (k : ℕ) → Matrix (Index k) (Index k) ℂ
  | 0 => Matrix.of fun _ _ => 1
  | k + 1 => signs ⊗ₖ sylvester k

theorem sylvester_hadamard (k : ℕ) : IsSignHadamard (sylvester k) := by
  induction k with
  | zero =>
    constructor
    · intro _ _
      exact Or.inl rfl
    · apply Matrix.ext
      intro i j
      change (∑ _a : Unit, star (1 : ℂ) * 1) =
        ((Fintype.card Unit : ℂ) * (1 : Matrix Unit Unit ℂ) i j)
      cases i; cases j
      simp
  | succ k ih => exact signs_hadamard.kronecker ih

/-- Exact least Schatten-four multiplier bound for a computable infinite family. -/
theorem sylvester_sharp (k : ℕ) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ X : Matrix (Index k) (Index k) ℂ,
      norm4 ((sylvester k).hadamard X) ≤ C * norm4 X} (dimFactor (2 ^ k)) := by
  simpa only [card_index] using sharp (sylvester_hadamard k)

end LEMA.Schur.SchattenFour.Hadamard
