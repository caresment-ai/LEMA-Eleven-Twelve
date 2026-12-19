import Compatibility.SchurSignSearch

open Matrix
open scoped BigOperators Matrix
namespace LEMA.Schur.SchattenFour.SignSearch

variable {n : Type*} [Fintype n]

theorem gram_apply (Z : Matrix n n ℤ) (i j : n) :
    gram Z i j = ∑ k, Z k i * Z k j := rfl

theorem gram_symm (Z : Matrix n n ℤ) (i j : n) : gram Z j i = gram Z i j := by
  simp only [gram_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem gram_diag (Z : Matrix n n ℤ) (hs : HasSigns Z) (i : n) :
    gram Z i i = (Fintype.card n : ℤ) := by
  rw [gram_apply]
  calc
    _ = ∑ _k : n, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases hs k i with h | h <;> simp [h]
    _ = _ := by simp

theorem gram_ne_zero_of_odd (Z : Matrix n n ℤ) (hs : HasSigns Z)
    (ho : Odd (Fintype.card n)) (i j : n) : gram Z i j ≠ 0 := by
  classical
  let e (k : n) : ℤ := if Z k i = Z k j then 0 else 1
  have he (k : n) : Z k i * Z k j = 1 - 2 * e k := by
    rcases hs k i with h | h <;> rcases hs k j with h' | h' <;> simp [e, h, h']
  have hG : gram Z i j = (Fintype.card n : ℤ) - 2 * ∑ k, e k := by
    simp only [gram_apply, he, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  rcases ho with ⟨t, ht⟩
  have ht' : (Fintype.card n : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
  omega

theorem intMoment_eq_sum_sq (Z : Matrix n n ℤ) :
    intMoment Z = ∑ i, ∑ j, (gram Z i j)^2 := by
  change (∑ i, ∑ j, gram Z i j * gram Z j i) = _
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [gram_symm Z i j, pow_two]

/-- Parity forces every off-diagonal Gram entry to contribute at least one. -/
theorem intMoment_lower_bound_odd (Z : Matrix n n ℤ) (hs : HasSigns Z)
    (ho : Odd (Fintype.card n)) :
    (Fintype.card n : ℤ)^3 + (Fintype.card n : ℤ) * ((Fintype.card n : ℤ)-1) ≤ intMoment Z := by
  classical
  let d : ℤ := Fintype.card n
  have entry (i j : n) : 1 + (if i = j then d^2 - 1 else 0) ≤ (gram Z i j)^2 := by
    by_cases h : i = j
    · subst j
      simp [gram_diag Z hs, d]
    · have hp := sq_pos_of_ne_zero (gram_ne_zero_of_odd Z hs ho i j)
      simp only [if_neg h, add_zero]
      omega
  rw [intMoment_eq_sum_sq]
  calc
    _ = ∑ i : n, ∑ j : n, (1 + (if i = j then d^2 - 1 else 0)) := by
      simp [Finset.sum_add_distrib, d]; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => entry i j

/-- A fixed sign symbol attaining the parity bound in orders three and five. -/
def diagFlipped (d : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => if i = j then -1 else 1

theorem diagFlipped_signs (d : ℕ) : HasSigns (diagFlipped d) := by
  intro i j
  by_cases h : i = j <;> simp [diagFlipped, h]

private theorem attained {d : ℕ} (ho : Odd d) {v : ℤ}
    (hv : (d : ℤ)^3 + (d : ℤ) * ((d : ℤ)-1) = v)
    (he : intMoment (diagFlipped d) = v) :
    IsLeast {a : ℤ | ∃ Z : Matrix (Fin d) (Fin d) ℤ, HasSigns Z ∧ intMoment Z = a} v := by
  refine ⟨⟨diagFlipped d, diagFlipped_signs d, he⟩, ?_⟩
  rintro _ ⟨Z, hs, rfl⟩
  rw [← hv]
  simpa using intMoment_lower_bound_odd Z hs (by simpa using ho)

set_option maxRecDepth 16384 in
theorem least_three :
    IsLeast {a : ℤ | ∃ Z : Matrix (Fin 3) (Fin 3) ℤ, HasSigns Z ∧ intMoment Z = a} 33 := by
  apply attained (by decide) (by norm_num)
  decide

set_option maxRecDepth 16384 in
theorem least_five :
    IsLeast {a : ℤ | ∃ Z : Matrix (Fin 5) (Fin 5) ℤ, HasSigns Z ∧ intMoment Z = a} 145 := by
  apply attained (by decide) (by norm_num)
  decide

end LEMA.Schur.SchattenFour.SignSearch
