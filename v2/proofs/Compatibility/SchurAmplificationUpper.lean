import Compatibility.SchurAmplificationBlocks
import Compatibility.SchurFiniteMargin

open Matrix Filter Topology
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve

set_option maxHeartbeats 1400000

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem reindex_moment (e : ι ≃ κ) (X : M ι) :
    moment (Matrix.reindex e e X) = moment X := by
  have prod (A B : M ι) : Matrix.reindex e e A * Matrix.reindex e e B =
      Matrix.reindex e e (A*B) := Matrix.reindexLinearEquiv_mul ℂ ℂ e e e A B
  have adj : (Matrix.reindex e e X)ᴴ=Matrix.reindex e e Xᴴ := rfl
  have tr (A : M ι) : (Matrix.reindex e e A).trace=A.trace :=
    Equiv.sum_comp e.symm (fun i => A i i)
  rw [moment,moment,adj,prod,pow_two,prod,tr,pow_two]

def dbl (X : M ι) : M (ι ⊕ ι) := Matrix.fromBlocks 0 X Xᴴ 0

omit [DecidableEq ι] in
private theorem block_trace (A B C D : M ι) :
    (Matrix.fromBlocks A B C D).trace = A.trace+D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

private theorem dbl_trace (X : M ι) :
    ((dbl X)^4).trace.re = 2*moment X := by
  have cycle : ((X*Xᴴ)^2).trace = ((Xᴴ*X)^2).trace := by
    calc
      _ = (X*(Xᴴ*(X*Xᴴ))).trace := by simp only [pow_two, Matrix.mul_assoc]
      _ = ((Xᴴ*(X*Xᴴ))*X).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [pow_two, Matrix.mul_assoc]
  have h : (dbl X)^4 = Matrix.fromBlocks ((X*Xᴴ)^2) 0 0 ((Xᴴ*X)^2) := by
    rw [show (4 : ℕ) = 2+2 by decide, pow_add]
    simp [dbl, pow_two, Matrix.fromBlocks_multiply]
  rw [h, block_trace, cycle, Complex.add_re]
  unfold moment
  ring


variable {n : ℕ}

def shuffle : (Fin n × ι ⊕ Fin n × ι) ≃ (Fin n × (ι ⊕ ι)) where
  toFun := Sum.elim (fun p => (p.1,Sum.inl p.2)) (fun p => (p.1,Sum.inr p.2))
  invFun := fun p => Sum.elim (fun a => Sum.inl (p.1,a)) (fun b => Sum.inr (p.1,b)) p.2
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ⟨i,a|b⟩ <;> rfl

def liftHerm (X : Blocks n ι) : Blocks n (ι ⊕ ι) := Matrix.reindex shuffle shuffle (dbl X)

omit [Fintype ι] [DecidableEq ι] in
theorem lift_adj (X : Blocks n ι) : (liftHerm X)ᴴ=liftHerm X := by
  change Matrix.reindex shuffle shuffle (dbl X)ᴴ = Matrix.reindex shuffle shuffle (dbl X)
  simp [dbl,Matrix.fromBlocks_conjTranspose]

theorem lift_moment (X : Blocks n ι) : moment (liftHerm X)=2*moment X := by
  rw [liftHerm,reindex_moment,moment,show (dbl X)ᴴ=dbl X by simp [dbl,Matrix.fromBlocks_conjTranspose],
    ← pow_two,← pow_mul]
  exact dbl_trace X

omit [Fintype ι] [DecidableEq ι] in
theorem lift_reflect (X : Blocks n ι) : liftHerm (reflect X)=reflect (liftHerm X) := by
  apply by_blocks
  intro i j
  ext a b
  by_cases h : i=j
  · subst j
    cases a <;> cases b <;>
      simp [reflect,liftHerm,block,assemble,Matrix.reindex_apply,Matrix.submatrix_apply,
        shuffle,dbl,Matrix.conjTranspose_apply]
  · cases a <;> cases b <;>
      simp [reflect,liftHerm,block,assemble,Matrix.reindex_apply,Matrix.submatrix_apply,
        shuffle,dbl,Matrix.conjTranspose_apply,h,Ne.symm h]

def rotate (U : Fin n → M ι) (X : Blocks n ι) := (bd U)ᴴ*X*bd U

theorem rotate_cell (U : Fin n → M ι) (X : Blocks n ι) (i j : Fin n) :
    block (rotate U X) i j=(U i)ᴴ*block X i j*U j := by
  rw [rotate,bd_right,bd_adj,bd_left]

theorem rotate_comm (U : Fin n → M ι) (X : Blocks n ι) :
    rotate U (reflect X)=reflect (rotate U X) := by
  apply by_blocks
  intro i j
  by_cases h : i=j <;> simp [rotate_cell,reflect,h]

theorem rotate_moment (U : Fin n → M ι) (hu : ∀ i,U i*(U i)ᴴ=1) (X : Blocks n ι) :
    moment (rotate U X)=moment X := by
  let V := bd U
  have h : V*Vᴴ=1 := by
    dsimp [V]
    rw [bd_adj]
    apply by_blocks
    intro i j
    rw [bd_left]
    by_cases ij : i=j
    · subst j
      simp only [bd,block_of,if_true,hu]
      ext x y
      simp [block,Matrix.one_apply]
    · simp only [bd,block_of,if_neg ij,mul_zero]
      ext x y
      simp [block,ij]
  have mult (A C : Blocks n ι) : (Vᴴ*A*V)*(Vᴴ*C*V)=Vᴴ*(A*C)*V := by
    simp only [Matrix.mul_assoc,show V*(Vᴴ*(C*V))=C*V by rw [← Matrix.mul_assoc,h,one_mul]]
  have tr (A : Blocks n ι) : (Vᴴ*A*V).trace=A.trace := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,h,one_mul]
  have e : (rotate U X)ᴴ=Vᴴ*Xᴴ*V := by
    simp [V,rotate,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [moment,e]
  change (((Vᴴ*Xᴴ*V)*(Vᴴ*X*V))^2).trace.re=_
  rw [mult,pow_two,mult,tr,moment,pow_two]

/-- Diagonalize each Hermitian diagonal block, retaining all off-block entries. -/
theorem flatten (X : Blocks n ι) (hx : Xᴴ=X) :
    ∃ Z : Sq (Fintype.card (Fin n × ι)), moment Z=moment X ∧
      moment (flip _ Z)=moment (reflect X) := by
  have hj (i : Fin n) : (block X i i).IsHermitian := by
    change (block X i i)ᴴ=block X i i
    rw [← block_adj,hx]
  let U (i : Fin n) : M ι := (hj i).eigenvectorUnitary
  have hu (i : Fin n) : U i*(U i)ᴴ=1 := Unitary.coe_mul_star_self _
  have hv (i : Fin n) : (U i)ᴴ*U i=1 := Unitary.coe_star_mul_self _
  have diag (i : Fin n) : block (rotate U X) i i =
      Matrix.diagonal (fun k => ((hj i).eigenvalues k:ℂ)) := by
    rw [rotate_cell]
    have h := (hj i).spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    let D := Matrix.diagonal (fun k => ((hj i).eigenvalues k:ℂ))
    have hh : block X i i=U i*D*(U i)ᴴ := h
    change (U i)ᴴ * block X i i * U i = D
    rw [hh, Matrix.mul_assoc (U i)ᴴ,Matrix.mul_assoc (U i * D),hv,mul_one,← Matrix.mul_assoc,hv,one_mul]
  let e := Fintype.equivFin (Fin n × ι)
  have link : flip _ (Matrix.reindex e e (rotate U X)) =
      Matrix.reindex e e (rotate U (reflect X)) := by
    rw [rotate_comm]
    ext a b
    rw [flip_apply]
    have equiv : a=b ↔ e.symm a=e.symm b := e.symm.injective.eq_iff.symm
    simp only [equiv,Matrix.reindex_apply,Matrix.submatrix_apply]
    generalize e.symm a = i
    generalize e.symm b = j
    obtain ⟨i,x⟩ := i
    obtain ⟨j,y⟩ := j
    change (if (i,x)=(j,y) then -block (rotate U X) i j x y else block (rotate U X) i j x y) =
      block (reflect (rotate U X)) i j x y
    by_cases h : i=j
    · subst j
      by_cases k : x=y <;> simp [reflect,diag,k]
    · simp [reflect,h]
  exact ⟨_,(reindex_moment e _).trans (rotate_moment U hu X),
    by rw [link,reindex_moment,rotate_moment U hu]⟩

/-- At each fixed finite amplification the fourth-power bound has a strict gap. -/
theorem strict_level (n : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ C : ℝ, C<3+2*Real.sqrt 2 ∧ ∀ X : Blocks n σ, moment (reflect X) ≤ C*moment X := by
  obtain ⟨C,hC,h⟩ := finite_uniform_margin (Fintype.card (Fin n × (σ ⊕ σ)))
  refine ⟨C,hC,fun X => ?_⟩
  obtain ⟨Z,hz,he⟩ := flatten (liftHerm X) (lift_adj X)
  have w := h Z
  rw [norm4_pow_four,norm4_pow_four,hz,he,← lift_reflect,lift_moment,lift_moment] at w
  linarith only [w]

end LEMA.Schur.SchattenFour.Reflection.Twelve
