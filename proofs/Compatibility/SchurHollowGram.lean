import Compatibility.SchurHollowDefs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.SchurSmall

private theorem cs {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ k ∈ s, f k)^2 ≤ (s.card:ℝ)*∑ k ∈ s, (f k)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

theorem mag_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    mag (∑ k ∈ s, f k) ≤ (s.card:ℝ)*∑ k ∈ s, mag (f k) := by
  simpa only [mag, Complex.re_sum, Complex.im_sum, Finset.sum_add_distrib, mul_add]
    using add_le_add (cs s (fun k => (f k).re)) (cs s (fun k => (f k).im))

variable {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)

private def pairTerm (k i j : Fin d) : ℝ := if i=j then 0 else mag (A k i)*mag (A k j)

private theorem pair_bound (hd : 3≤d) (ha : ∀ i, A i i=0) (i j : Fin d) :
    mag (off A i j) ≤ ((d:ℝ)-2)*∑ k, pairTerm A k i j := by
  by_cases hij : i=j
  · subst j; simp [off,pairTerm]
  let s := (Finset.univ.erase i).erase j
  let f := fun k => conj (A k i)*A k j
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ _⟩
  have hcard : (s.card:ℝ)=(d:ℝ)-2 := by
    dsimp only [s]
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [Nat.cast_sub (by omega : 1≤d-1), Nat.cast_sub (by omega : 1≤d), Nat.cast_one]
    ring
  have e (k : Fin d) (hk : k ∉ s) : f k=0 := by
    by_cases h : k=i
    · subst k; simp [f,ha]
    by_cases h' : k=j
    · subst k; simp [f,ha]
    exact False.elim (hk (by simp [s,h,h']))
  have total : ∑ k ∈ s, f k=∑ k, f k :=
    Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => e k hk)
  have total' : ∑ k ∈ s, mag (f k)=∑ k, mag (f k) :=
    Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => by rw [e k hk,mag_zero])
  have b := mag_sum s f
  rw [hcard,total,total'] at b
  simpa [off,hij,Matrix.mul_apply,Matrix.conjTranspose_apply,f,pairTerm] using b

private theorem pairs_row (hd : 3≤d) (ha : ∀ i, A i i=0) (k : Fin d) :
    (∑ i, ∑ j, pairTerm A k i j) ≤ (((d:ℝ)-2)/((d:ℝ)-1))*(row A k)^2 := by
  let f := fun i => mag (A k i)
  have hf : f k=0 := by simp [f,ha]
  have h (i j : Fin d) : pairTerm A k i j =
      f i*f j-(if i=j then (f i)^2 else 0) := by
    by_cases e : i=j
    · subst j; simp [pairTerm,f,pow_two]
    · simp [pairTerm,f,e]
  have hp : (∑ i, ∑ j, pairTerm A k i j)=(row A k)^2-∑ i, (f i)^2 := by
    simp [h,row,f,pow_two,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
    exact Finset.sum_comm
  have s₁ := Finset.sum_erase_add Finset.univ f (Finset.mem_univ k)
  have s₂ := Finset.sum_erase_add Finset.univ (fun i => (f i)^2) (Finset.mem_univ k)
  simp only [hf,zero_pow (by decide : 2≠0),add_zero] at s₁ s₂
  have bound := cs (Finset.univ.erase k) f
  rw [s₁,s₂,Finset.card_erase_of_mem (Finset.mem_univ k)] at bound
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_sub (by omega : 1≤d),Nat.cast_one] at bound
  change (row A k)^2≤_ at bound
  have hn : (3:ℝ)≤(d:ℝ) := by exact_mod_cast hd
  have hpos : 0<(d:ℝ)-1 := by linarith
  rw [hp,div_mul_eq_mul_div]
  apply (le_div_iff₀ hpos).2
  nlinarith only [bound]

/-- Hollow columns share at most d-2 coordinates. Summing their squared
inner products costs at most (d-2)^2/(d-1) times the fourth row energy. -/
theorem gram_bound (hd : 3≤d) (ha : ∀ i, A i i=0) :
    (∑ i, ∑ j, mag (off A i j)) ≤ (((d:ℝ)-2)^2/((d:ℝ)-1))*∑ k, (row A k)^2 := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => pair_bound A hd ha i j
  simp only [← Finset.mul_sum] at h
  have order : (∑ i, ∑ j, ∑ k, pairTerm A k i j)=∑ k, ∑ i, ∑ j, pairTerm A k i j := by
    calc
      _ = ∑ i, ∑ k, ∑ j, pairTerm A k i j := by
        apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  rw [order] at h
  have hp := Finset.sum_le_sum (s:=Finset.univ) fun k _ => pairs_row A hd ha k
  rw [← Finset.mul_sum] at hp
  have hn : (3:ℝ)≤(d:ℝ) := by exact_mod_cast hd
  calc
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by linarith)
    _ = _ := by ring

/-- Entrywise fourth energy, with ordinary unnormalized sums. -/
def entryFourth (A : Matrix (Fin d) (Fin d) ℂ) := ∑ k, ∑ i, mag (A k i)^2

/-- Retain the row concentration term instead of replacing it by 1/(d−1). -/
theorem gram_concentration (hd : 3≤d) (ha : ∀ i, A i i=0) :
    (∑ i, ∑ j, mag (off A i j)) ≤ ((d:ℝ)-2)*((∑ k, (row A k)^2)-entryFourth A) := by
  have bound := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => pair_bound A hd ha i j
  simp only [← Finset.mul_sum] at bound
  have per (k : Fin d) : (∑ i, ∑ j, pairTerm A k i j) =
      (row A k)^2-∑ i, mag (A k i)^2 := by
    have elem (i j : Fin d) : pairTerm A k i j =
        mag (A k i)*mag (A k j)-(if i=j then (mag (A k i))^2 else 0) := by
      by_cases e : i=j <;> simp [pairTerm,e,pow_two]
    simp [elem,row,pow_two,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
    exact Finset.sum_comm
  have order : (∑ i, ∑ j, ∑ k, pairTerm A k i j)=∑ k, ∑ i, ∑ j, pairTerm A k i j := by
    calc
      _ = ∑ i, ∑ k, ∑ j, pairTerm A k i j := by
        apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  simpa only [order,per,Finset.sum_sub_distrib,entryFourth] using bound

theorem sparse_row_fourth (A : Matrix (Fin d) (Fin d) ℂ) (k : Fin d)
    (h : (Finset.univ.filter (fun j => A k j≠0)).card≤8) :
    (row A k)^2≤8*∑ j, mag (A k j)^2 := by
  classical
  let s := Finset.univ.filter (fun j => A k j≠0)
  let f := fun j => mag (A k j)
  have zero (j : Fin d) (hj : j∉s) : f j=0 := by
    have hz : A k j=0 := by simpa [s] using hj
    simp [f,hz]
  have e₁ : ∑ j ∈ s, f j=∑ j, f j :=
    Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => zero j hj)
  have e₂ : ∑ j ∈ s, (f j)^2=∑ j, (f j)^2 :=
    Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simp [zero j hj])
  have bound := cs s f
  rw [e₁,e₂] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h : (s.card:ℝ)≤8)
    (Finset.sum_nonneg (fun j _ => sq_nonneg _)))

end LEMA.SchurSmall
