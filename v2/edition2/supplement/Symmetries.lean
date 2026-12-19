import Compatibility.SchurTransition

open Matrix
open scoped Matrix BigOperators ComplexConjugate
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection
open LEMA.Schur.SchattenFour.Reflection.Twelve
noncomputable section
namespace LEMA.EditionTwo
set_option maxHeartbeats 3200000

open Exact Cut Gap Mixing
variable {m n : ℕ}

theorem blockBases (X : Blocks n (Fin m)) (U V : Fin n → M (Fin m)) :
    reflect (bd U * X * (bd V)ᴴ) = bd U * reflect X * (bd V)ᴴ := by
  apply by_blocks
  intro i j
  rw [bd_adj,bd_right,bd_left,reflect,block_of,bd_right,bd_left,reflect,block_of]
  by_cases e : i=j <;> simp [e]

theorem basisMoment (X : Blocks n (Fin m)) (U V : Fin n → M (Fin m))
    (hu : ∀ i, (U i)ᴴ*U i=1) (hv : ∀ i, (V i)ᴴ*V i=1) :
    moment (bd U * X * (bd V)ᴴ) = moment X := by
  have lift (F : Fin n → M (Fin m)) (h : ∀ i, (F i)ᴴ*F i=1) :
      (bd F)ᴴ * bd F = 1 := by
    apply by_blocks
    intro i j
    rw [bd_adj,bd_left,bd,block_of]
    by_cases e : i=j
    · subst j
      rw [if_pos rfl,h]
      ext a b
      simp [block,Matrix.one_apply]
    rw [if_neg e,mul_zero]
    ext a b
    simp [block,e]
  exact Small.embed_moment _ _ (lift U hu) (lift V hv) X

def permute (σ : Equiv.Perm (Fin n)) (X : Blocks n (Fin m)) : Blocks n (Fin m) :=
  let e := Equiv.prodCongr σ (Equiv.refl (Fin m))
  Matrix.reindex e e X

theorem permuteSign (σ : Equiv.Perm (Fin n)) (X : Blocks n (Fin m)) :
    reflect (permute σ X) = permute σ (reflect X) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [sign_entry]
  simp [permute,Matrix.reindex_apply,sign_entry]

theorem permuteMoment (σ : Equiv.Perm (Fin n)) (X : Blocks n (Fin m)) :
    moment (permute σ X) = moment X := by
  unfold permute
  exact reindex_moment _ _

def glue (A : Blocks 11 (Fin m)) (Z : Matrix (Left m) (Right m) ℂ)
    (W : Matrix (Right m) (Left m) ℂ) (H : M (Right m)) :=
  Matrix.reindex (Cut.join m) (Cut.join m) (Matrix.fromBlocks A Z W H)

theorem anyCut (A : Blocks 11 (Fin m)) (Z : Matrix (Left m) (Right m) ℂ)
    (W : Matrix (Right m) (Left m) ℂ) (H : M (Right m)) (σ : Equiv.Perm I)
    (h : ratio*moment (permute σ (glue A Z W H)) < moment (reflect (permute σ (glue A Z W H)))) :
    2*ratio*Cut.energy A Z W < 3*Cut.energy (reflect A) Z W := by
  rw [permuteSign,permuteMoment,permuteMoment,glue,cut_sign,reindex_moment,reindex_moment] at h
  exact required_energy _ _ _ H (sub_pos.mpr h)

theorem transformedCore (Z : Matrix (Left m) (Right m) ℂ)
    (W : Matrix (Right m) (Left m) ℂ) (H : M (Right m))
    (U V : I → M (Fin m)) (hu : ∀ i, (U i)ᴴ*U i=1) (hv : ∀ i, (V i)ᴴ*V i=1)
    (σ : Equiv.Perm I) :
    let Y := permute σ (bd U * glue (core m (-par)) Z W H * (bd V)ᴴ)
    moment (reflect Y) ≤ ratio*moment Y := by
  have hr : reflect (core m (-par))=core m par := by
    ext ⟨i,x⟩ ⟨j,y⟩
    rw [sign_entry,core_entry,core_entry]
    by_cases a : i=j <;> by_cases b : x=y <;> simp [a,b]
  dsimp only
  rw [permuteSign,permuteMoment,permuteMoment,blockBases,basisMoment _ _ _ hu hv,
    basisMoment _ _ _ hu hv,glue,cut_sign,hr,reindex_moment,reindex_moment]
  exact core_extension Z W H

end LEMA.EditionTwo

#print axioms LEMA.EditionTwo.blockBases
#print axioms LEMA.EditionTwo.basisMoment
#print axioms LEMA.EditionTwo.permuteSign
#print axioms LEMA.EditionTwo.permuteMoment
#print axioms LEMA.EditionTwo.anyCut
#print axioms LEMA.EditionTwo.transformedCore
