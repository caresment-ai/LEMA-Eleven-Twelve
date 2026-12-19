import Compatibility.SchurCutFamily

/-! No spectral hypothesis is needed. Split twelve original blocks into
the first eleven and the last one. The two diagonal deficits are nonnegative. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Cut
open LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap
open LEMA.Schur.SchattenFour.Reflection.Twelve.Exact

set_option maxHeartbeats 3200000

variable {m : ℕ}

abbrev Left (k : ℕ) := Fin 11 × Fin k
abbrev Right (k : ℕ) := Fin 1 × Fin k

def join (k : ℕ) : (Left k ⊕ Right k) ≃ (I × Fin k) :=
  let split : (Left k ⊕ Right k) ≃ ((Fin 11 ⊕ Fin 1) × Fin k) :=
    { toFun := Sum.elim (fun p => (Sum.inl p.1,p.2)) (fun p => (Sum.inr p.1,p.2))
      invFun := fun p => Sum.elim (fun a => Sum.inl (a,p.2)) (fun b => Sum.inr (b,p.2)) p.1
      left_inv := by intro x; cases x <;> rfl
      right_inv := by rintro ⟨a|b,i⟩ <;> rfl }
  split.trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl _))

theorem sign_entry {n : ℕ} (X : Blocks n (Fin m)) (p q : Fin n × Fin m) :
    reflect X p q = if p.1=q.1 then -X p q else X p q := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  by_cases h : i=j <;> simp [reflect,assemble,block,h]

theorem cut_sign (A : Blocks 11 (Fin m)) (Z : Matrix (Left m) (Right m) ℂ)
    (W : Matrix (Right m) (Left m) ℂ) (B : M (Right m)) :
    reflect (Matrix.reindex (join m) (join m) (Matrix.fromBlocks A Z W B)) =
      Matrix.reindex (join m) (join m) (Matrix.fromBlocks (reflect A) Z W (-B)) := by
  have at_e (Y : M (Left m ⊕ Right m)) (p q : Left m ⊕ Right m) :
      Matrix.reindex (join m) (join m) Y (join m p) (join m q)=Y p q := by
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  ext i j
  obtain ⟨p,rfl⟩ := (join m).surjective i
  obtain ⟨q,rfl⟩ := (join m).surjective j
  rw [sign_entry,at_e,at_e]
  rcases p with ⟨i,x⟩|⟨i,x⟩ <;> rcases q with ⟨j,y⟩|⟨j,y⟩
  · have eq : (join m (Sum.inl (i,x))).1=(join m (Sum.inl (j,y))).1 ↔ i=j := by
      change finSumFinEquiv (Sum.inl i : Fin 11 ⊕ Fin 1) =
        finSumFinEquiv (Sum.inl j : Fin 11 ⊕ Fin 1) ↔ i=j
      simp
    rw [if_congr eq rfl rfl]
    exact (sign_entry A (i,x) (j,y)).symm
  · have ne : (join m (Sum.inl (i,x))).1≠(join m (Sum.inr (j,y))).1 := by
      change finSumFinEquiv (Sum.inl i : Fin 11 ⊕ Fin 1) ≠ finSumFinEquiv (Sum.inr j)
      simp
    rw [if_neg ne]; rfl
  · have ne : (join m (Sum.inr (i,x))).1≠(join m (Sum.inl (j,y))).1 := by
      change finSumFinEquiv (Sum.inr i : Fin 11 ⊕ Fin 1) ≠ finSumFinEquiv (Sum.inl j)
      simp
    rw [if_neg ne]; rfl
  · have h : i=j := Subsingleton.elim _ _
    subst j
    rw [if_pos (show (join m (Sum.inr (i,x))).1=(join m (Sum.inr (i,y))).1 by rfl)]
    rfl

theorem base_nonneg (A : Blocks 11 (Fin m)) (B : M (Right m)) :
    0 ≤ deficit A (reflect A) B (-B) := by
  have neg : moment (-B)=moment B := by
    rw [moment,Matrix.conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg,moment]
  have hr : 1 ≤ ratio := by
    rw [exact_ratio]
    apply (le_div_iff₀ (sub_pos.mpr coefficients.1)).2
    linarith
  rw [deficit,neg]
  linarith only [sharp_moment A,mul_le_mul_of_nonneg_right hr (moment_nonneg B)]

def wins (k : ℕ) : Prop := ∃ X : B (Fin k), ratio*moment X < moment (reflect X)

def candidate (k : ℕ) : Prop :=
  ∃ (A : M (Left k)) (Z : Matrix (Left k) (Right k) ℂ)
    (W : Matrix (Right k) (Left k) ℂ) (B : M (Right k)),
    passes (deficit A (reflect A) B (-B)) (peak A (reflect A) Z W B (-B)) (tail Z W)

theorem cut_test (k : ℕ) : wins k ↔ candidate k := by
  constructor
  · rintro ⟨X,h⟩
    let Y := Matrix.reindex (join k).symm (join k).symm X
    let A : M (Left k) := Y.submatrix Sum.inl Sum.inl
    let Z : Matrix (Left k) (Right k) ℂ := Y.submatrix Sum.inl Sum.inr
    let W : Matrix (Right k) (Left k) ℂ := Y.submatrix Sum.inr Sum.inl
    let B : M (Right k) := Y.submatrix Sum.inr Sum.inr
    have parts : Matrix.fromBlocks A Z W B=Y := by
      ext i j
      cases i <;> cases j <;> rfl
    have back : X=Matrix.reindex (join k) (join k) (Matrix.fromBlocks A Z W B) := by
      rw [parts]
      ext i j
      simp [Y,Matrix.reindex_apply]
    rw [back,cut_sign,reindex_moment,reindex_moment] at h
    refine ⟨A,Z,W,B,(family_test _ _ _ _ _ _ (base_nonneg A B)).mp ⟨1,1,by simp,?_⟩⟩
    simpa only [Complex.ofReal_one,mul_one,one_smul,excess,sub_pos] using h
  · rintro ⟨A,Z,W,B,h⟩
    obtain ⟨t,u,_,he⟩ := (family_test _ _ _ _ _ _ (base_nonneg A B)).mpr h
    refine ⟨Matrix.reindex (join k) (join k)
      (Matrix.fromBlocks A ((t:ℂ) • Z) (((t:ℂ)*u) • W) B),?_⟩
    rw [cut_sign,reindex_moment,reindex_moment]
    exact sub_pos.mp he

end LEMA.Schur.SchattenFour.Reflection.Twelve.Cut
