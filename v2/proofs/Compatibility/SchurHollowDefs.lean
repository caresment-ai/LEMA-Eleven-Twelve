import Compatibility.SchurSchattenFour

open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.SchurSmall

variable {d : ℕ}

def mag (z : ℂ) : ℝ := z.re^2 + z.im^2
def col (A : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) := ∑ k, mag (A k i)
def row (A : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) := ∑ k, mag (A i k)
def off (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) : ℂ :=
  if i=j then 0 else (Aᴴ*A) i j

theorem mag_nonneg (z : ℂ) : 0 ≤ mag z := by unfold mag; positivity
@[simp] theorem mag_zero : mag 0 = 0 := by simp [mag]
@[simp] theorem mag_conj (z : ℂ) : mag (conj z) = mag z := by simp [mag]
@[simp] theorem mag_mul (z w : ℂ) : mag (z*w) = mag z * mag w := by
  simp only [mag, Complex.mul_re, Complex.mul_im]; ring

end LEMA.SchurSmall
