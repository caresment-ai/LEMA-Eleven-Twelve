import Compatibility.SchurProbe

open Matrix
open scoped Matrix BigOperators
namespace LEMA.Schur.SchattenFour.SignSearch

private def block (d : ℕ) (u v : ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => (if i = j then u else 0) + v

private theorem gram_block (d : ℕ) (u v : ℤ) :
    gram (block d u v) = block d (u*u) (2*u*v+(d : ℤ)*v^2) := by
  ext i j
  have e (k : Fin d) : block d u v k i * block d u v k j =
      (if k = i then (if i = j then u*u else 0) else 0) +
      (if k = i then u*v else 0) + (if k = j then u*v else 0) + v^2 := by
    by_cases h : k = i
    · subst k
      by_cases h' : i = j <;> simp [block, h'] <;> ring
    · by_cases h' : k = j
      · subst j
        simp [block, h, mul_add, pow_two, mul_comm]
      · simp [block, h, h', pow_two]
  rw [gram_apply]
  simp only [e, Finset.sum_add_distrib]
  simp [block]
  ring

private theorem block_sum_sq (d : ℕ) (u v : ℤ) :
    (∑ i, ∑ j, (block d u v i j)^2) =
      (d : ℤ)*(u^2 + 2*u*v + (d : ℤ)*v^2) := by
  have e (i j : Fin d) : (block d u v i j)^2 =
      (if j = i then u^2+2*u*v else 0) + v^2 := by
    by_cases h : i = j
    · subst j
      simp [block]
      ring
    · simp [block, h, Ne.symm h]
  simp only [e, Finset.sum_add_distrib]
  simp
  ring

/-- The fourth moment on the two-dimensional algebra spanned by I and J. -/
def twoLevelMoment (d : ℕ) (x y : ℤ) : ℤ :=
  (x+((d : ℤ)-1)*y)^4 + ((d : ℤ)-1)*(x-y)^4

theorem intMoment_probe (d : ℕ) (a b : ℤ) :
    intMoment (probe d a b) = twoLevelMoment d (-a) b := by
  have eqb : probe d a b = block d (-a-b) b := by
    ext i j
    by_cases h : i = j <;> simp [probe, block, h]
  rw [eqb, intMoment_eq_sum_sq, gram_block, block_sum_sq]
  unfold twoLevelMoment
  ring

theorem diagFlip_probe (d : ℕ) (a b : ℤ) :
    (diagFlipped d).hadamard (probe d a b) = probe d (-a) b := by
  ext i j
  by_cases h : i = j <;> simp [diagFlipped, probe, h]

theorem probe_fourth_moments (d : ℕ) (a b : ℤ) :
    norm4 (lift (probe d a b))^4 = (twoLevelMoment d (-a) b : ℝ) ∧
    norm4 ((lift (diagFlipped d)).hadamard (lift (probe d a b)))^4 = (twoLevelMoment d a b : ℝ) := by
  constructor
  · rw [norm4_pow_four, moment_lift, intMoment_probe]
  · rw [← lift_hadamard, norm4_pow_four, moment_lift, diagFlip_probe, intMoment_probe, neg_neg]

/-- In every order at least five, the fixed diagonal/off-diagonal pair (4,3)
improves on choosing the diagonal-flip sign symbol itself as input. -/
theorem better_than_diag_self (d : ℕ) (hd : 5 ≤ d) :
    norm4 ((lift (diagFlipped d)).hadamard (lift (diagFlipped d)))^4 * norm4 (lift (probe d 4 3))^4 <
    norm4 ((lift (diagFlipped d)).hadamard (lift (probe d 4 3)))^4 * norm4 (lift (diagFlipped d))^4 := by
  have e : diagFlipped d = probe d 1 1 := by
    rfl
  rw [show norm4 ((lift (diagFlipped d)).hadamard (lift (diagFlipped d)))^4 =
          (twoLevelMoment d 1 1 : ℝ) by
        simpa only [← e] using (probe_fourth_moments d 1 1).2,
      show norm4 (lift (diagFlipped d))^4 = (twoLevelMoment d (-1) 1 : ℝ) by
        simpa only [← e] using (probe_fourth_moments d 1 1).1,
      (probe_fourth_moments d 4 3).1, (probe_fourth_moments d 4 3).2]
  exact_mod_cast (show twoLevelMoment d 1 1 * twoLevelMoment d (-4) 3 <
      twoLevelMoment d 4 3 * twoLevelMoment d (-1) 1 by
    let t : ℤ := (d : ℤ)-5
    have ht : 0 ≤ t := by dsimp [t]; omega
    have hdt : (d : ℤ) = t+5 := by dsimp [t]; ring
    unfold twoLevelMoment
    rw [hdt]
    apply sub_pos.mp
    ring_nf
    positivity)

end LEMA.Schur.SchattenFour.SignSearch
