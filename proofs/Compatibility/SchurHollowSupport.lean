import Compatibility.SchurSmall

open LEMA.SchurSmall
open scoped BigOperators Matrix ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Exterior.HollowSupport

variable {n : ℕ}

/-- Total squared entry mass; row and column sums have this same total. -/
def total (O : Sq n) : ℝ := ∑ j,LEMA.SchurSmall.col O j

private theorem total_row (O : Sq n) : (∑ i,LEMA.SchurSmall.row O i)=total O :=
  Finset.sum_comm

private theorem mag_eq (z : ℂ) : mag z=‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]; unfold mag; ring

private theorem complex_cs (x y : Fin n → ℂ) :
    mag (∑ k,conj (x k)*y k)≤(∑ k,mag (x k))*(∑ k,mag (y k)) := by
  have bound : ‖∑ k,conj (x k)*y k‖ ≤ ∑ k,‖x k‖*‖y k‖ := by
    simpa [norm_mul] using norm_sum_le Finset.univ (fun k => conj (x k)*y k)
  simp only [mag_eq]
  exact (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖x k‖) (fun k => ‖y k‖))

private def omitRow (O : Sq n) (i j k : Fin n) := if k=j then (0:ℂ) else O k i

private theorem omit_mass (O : Sq n) (i j : Fin n) :
    (∑ k,mag (omitRow O i j k))=LEMA.SchurSmall.col O i-mag (O j i) := by
  have eqn (k) : mag (omitRow O i j k)=mag (O k i)-(if k=j then mag (O j i) else 0) := by
    by_cases e : k=j <;> simp [omitRow,e]
  simp_rw [eqn]; simp [LEMA.SchurSmall.col,Finset.sum_sub_distrib]

/-- Both missing diagonal entries can be removed before applying Cauchy–Schwarz. -/
theorem punctured_gram (O : Sq n) (hz : ∀ i,O i i=0) (i j : Fin n) (ij : i≠j) :
    mag (off O i j)≤(LEMA.SchurSmall.col O i-mag (O j i))*(LEMA.SchurSmall.col O j-mag (O i j)) := by
  have eqn (k) : conj (omitRow O i j k)*omitRow O j i k=conj (O k i)*O k j := by
    by_cases a : k=j
    · subst k; simp [omitRow,hz]
    · by_cases b : k=i
      · subst k; simp [omitRow,hz]
      · simp [omitRow,a,b]
  have lhs : (∑ k,conj (omitRow O i j k)*omitRow O j i k)=off O i j := by
    simp_rw [eqn]
    simp [off,ij,Matrix.mul_apply,Matrix.conjTranspose_apply]
  have cs := complex_cs (omitRow O i j) (omitRow O j i)
  rwa [lhs,omit_mass,omit_mass] at cs

end LEMA.Schur.SchattenFour.Reflection.Exterior.HollowSupport
