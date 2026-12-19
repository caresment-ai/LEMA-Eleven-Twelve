import Compatibility.SchurMixingBands

/-! No mixing between distinct singular values of the pinching.
Choose a right singular basis independently on each of the twelve blocks. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
open LEMA.Schur.SchattenFour.Reflection.Twelve.Small
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap hiding b c
open LEMA.Schur.SchattenFour.Reflection.Twelve.Exact

set_option maxHeartbeats 3200000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem bands_bound (v : ι → ℝ) (P Y : M ι)
    (hn : ∀ t, Fintype.card (Band v t) ≤ 53) (hp : Pᴴ*P=diagR v)
    (hy : P*Pᴴ*Y=Y*diagR v) (he : ∀ i,(Pᴴ*Y) i i=(v i:ℂ)) :
    moment (Y-(2:ℂ) • P) ≤ ratio*moment Y := by
  have alt : P*Pᴴ*(Y-(2:ℂ) • P)=(Y-(2:ℂ) • P)*diagR v := by
    rw [Matrix.mul_sub,Matrix.mul_smul,hy,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc P,hp]
  rw [← bands_sum v _ (unmix v P _ _ alt alt),← bands_sum v Y (unmix v P Y Y hy hy),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ => band_bound v t P Y (hn t) hp hy he

theorem right_four (U X : M ι) (hu : U*Uᴴ=1) : moment (X*U)=moment X := by
  have e : (X*U)ᴴ*(X*U)=Uᴴ*(Xᴴ*X)*U := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [← gram_sq,e,turn U U hu hu,gram_sq]

variable {m : ℕ}

theorem bd_unit (U : I → M (Fin m)) (hu : ∀ i, U i*(U i)ᴴ=1) :
    bd U*(bd U)ᴴ=1 := by
  rw [bd_adj]
  ext ⟨i,a⟩ ⟨j,b⟩
  change block (bd U*bd (fun k => (U k)ᴴ)) i j a b = _
  rw [bd_left]
  by_cases h : i=j
  · subst j
    simp [bd,hu,Matrix.one_apply]
  · simp [bd,h]

def pinning (X : B (Fin m)) := bd (fun i => block X i i)

theorem block_basis (X : B (Fin m)) :
    ∃ (U : B (Fin m)) (v : I × Fin m → ℝ),
      U*Uᴴ=1 ∧ (pinning X*U)ᴴ*(pinning X*U)=diagR v ∧
      ∀ i, ((pinning X*U)ᴴ*(X*U)) i i=(v i:ℂ) := by
  let d := fun i => block X i i
  have h (i : I) := decomp ((d i)ᴴ*d i) (by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose])
  choose U v hv hu he using h
  have eig (i : I) : (d i*U i)ᴴ*(d i*U i)=diagR (v i) := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (d i)ᴴ,he,spec]
    simp only [Matrix.mul_assoc,hv,Matrix.mul_one]
    rw [← Matrix.mul_assoc,hv,Matrix.one_mul]
  let P := pinning X*bd U
  have pb : P=bd (fun i => d i*U i) := by
    apply by_blocks
    intro i j
    unfold P pinning
    rw [bd_right]
    by_cases h : i=j
    · subst j; simp [bd,d]
    · simp [bd,h]
  refine ⟨bd U,fun p => v p.1 p.2,bd_unit U hu,?_,?_⟩
  · change Pᴴ*P=_
    rw [pb,bd_adj]
    ext ⟨i,a⟩ ⟨j,b⟩
    change block (bd (fun k => (d k*U k)ᴴ)*bd (fun k => d k*U k)) i j a b=_
    rw [bd_left]
    by_cases h : i=j
    · subst j
      have mid : block (bd (fun k => d k*U k)) i i = d i*U i := by simp [bd]
      rw [mid,eig]
      simp [diagR,Matrix.diagonal_apply]
    · simp [bd,h,diagR]
  · rintro ⟨i,a⟩
    change block (Pᴴ*(X*bd U)) i i a a=(v i a:ℂ)
    rw [pb,bd_adj,bd_left,bd_right]
    change ((d i*U i)ᴴ*(d i*U i)) a a=_
    rw [eig,diagR,Matrix.diagonal_apply_eq]

/-- Equality of the left and right singular-value labels suffices.
No assumptions on the number, multiplicity or positivity of the labels. -/
theorem no_mixing (hm : m ≤ 4) (X : B (Fin m))
    (h : pinning X*(pinning X)ᴴ*X=X*((pinning X)ᴴ*pinning X)) :
    moment (reflect X) ≤ ratio*moment X := by
  obtain ⟨U,v,hu,hp,he⟩ := block_basis X
  have hn (t : ℝ) : Fintype.card (Band v t) ≤ 53 := by
    have le : Fintype.card (Band v t) ≤ Fintype.card (I × Fin m) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    simp only [I,Fintype.card_prod,Fintype.card_fin] at le
    omega
  have hy : (pinning X*U)*(pinning X*U)ᴴ*(X*U)=X*U*diagR v := by
    rw [← hp,Matrix.conjTranspose_mul]
    have a (Z : B (Fin m)) : U*(Uᴴ*Z)=Z := by rw [← Matrix.mul_assoc,hu,one_mul]
    simp only [Matrix.mul_assoc,a]
    simpa only [Matrix.mul_assoc] using congrArg (fun T => T*U) h
  have cmp := bands_bound v (pinning X*U) (X*U) hn hp hy he
  rw [← Matrix.smul_mul,← Matrix.sub_mul,right_four U _ hu,right_four U X hu] at cmp
  rw [reflect_sub]
  exact cmp

end LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
