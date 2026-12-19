import Compatibility.SchurCutTwelve

/-! Padding acts inside each block. This differs from padding the sign symbol. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Cut
open LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap
open LEMA.Schur.SchattenFour.Reflection.Twelve.Exact

set_option maxHeartbeats 3200000

def widen (m t : ℕ) : ((I × Fin m) ⊕ (I × Fin t)) ≃ (I × Fin (m+t)) :=
  let split : ((I × Fin m) ⊕ (I × Fin t)) ≃ (I × (Fin m ⊕ Fin t)) :=
    { toFun := Sum.elim (fun p => (p.1,Sum.inl p.2)) (fun p => (p.1,Sum.inr p.2))
      invFun := fun p => Sum.elim (fun a => Sum.inl (p.1,a)) (fun b => Sum.inr (p.1,b)) p.2
      left_inv := by intro x; cases x <;> rfl
      right_inv := by rintro ⟨i,a|b⟩ <;> rfl }
  split.trans (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv)

theorem pad {m k : ℕ} (hm : m ≤ k) (X : B (Fin m)) :
    ∃ Y : B (Fin k), moment Y=moment X ∧ moment (reflect Y)=moment (reflect X) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
  let e := widen m t
  let z := fun A : B (Fin m) => (Matrix.fromBlocks A 0 0 0 : M ((I × Fin m) ⊕ (I × Fin t)))
  let inc := fun A : B (Fin m) => Matrix.reindex e e (z A)
  have keep (A : B (Fin m)) : moment (inc A)=moment A := by
    have tr (U : B (Fin m)) : (z U).trace=U.trace := by
      simp [z,Matrix.trace,Matrix.diag,Fintype.sum_sum_type]
    have sq : ((z A)ᴴ * z A)^2 = z ((Aᴴ * A)^2) := by
      simp [z,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,pow_two]
    rw [show inc A=Matrix.reindex e e (z A) by rfl,reindex_moment,moment,sq,tr,moment]
  have entry (A : B (Fin m)) (p q : (I × Fin m) ⊕ (I × Fin t)) :
      inc A (e p) (e q)=z A p q := by
    simp only [inc,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  have eq : reflect (inc X)=inc (reflect X) := by
    ext a b
    obtain ⟨p,rfl⟩ := e.surjective a
    obtain ⟨q,rfl⟩ := e.surjective b
    rw [sign_entry,entry,entry]
    rcases p with ⟨i,x⟩|⟨i,x⟩ <;> rcases q with ⟨j,y⟩|⟨j,y⟩
    · exact (sign_entry X (i,x) (j,y)).symm
    · simp [z]
    · simp [z]
    · simp [z]
  exact ⟨inc X,keep X,by rw [eq,keep]⟩

theorem wins_mono {m k : ℕ} (hm : m ≤ k) (h : wins m) : wins k := by
  obtain ⟨X,hx⟩ := h
  obtain ⟨Y,hy,hr⟩ := pad hm X
  exact ⟨Y,by rw [hy,hr]; exact hx⟩

theorem through_four :
    (∃ m : ℕ, 1 ≤ m ∧ m ≤ 4 ∧ wins m) ↔ candidate 4 := by
  constructor
  · rintro ⟨m,_,hm,h⟩
    exact (cut_test 4).mp (wins_mono hm h)
  · exact fun h => ⟨4,by decide,le_rfl,(cut_test 4).mpr h⟩

theorem at_five : candidate 5 := by
  apply (cut_test 5).mp
  obtain ⟨X,hx,he⟩ := witness_five
  refine ⟨X,?_⟩
  apply (lt_div_iff₀ hx).mp
  rw [he]
  have h := ratio_cut
  linarith

end LEMA.Schur.SchattenFour.Reflection.Twelve.Cut
