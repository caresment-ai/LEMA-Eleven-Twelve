import Compatibility.SchurTraceCertificate
import Compatibility.SchurReflection
import Mathlib.Data.Matrix.Block

open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection

private def dilation {d : ℕ} (X : Sq d) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ :=
  Matrix.fromBlocks 0 X Xᴴ 0

private theorem dilation_adj {d : ℕ} (X : Sq d) : (dilation X)ᴴ=dilation X := by
  simp [dilation, Matrix.fromBlocks_conjTranspose]

private theorem dilation_add {d : ℕ} (X Y : Sq d) : dilation (X+Y)=dilation X+dilation Y := by
  ext i j
  cases i <;> cases j <;> simp [dilation]

private theorem dilation_sub {d : ℕ} (X Y : Sq d) : dilation (X-Y)=dilation X-dilation Y := by
  ext i j
  cases i <;> cases j <;> simp [dilation]

private theorem block_trace {d : ℕ} (A B C D : Sq d) :
    (Matrix.fromBlocks A B C D).trace = A.trace+D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

private theorem dilation_trace {d : ℕ} (X : Sq d) :
    ((dilation X)^4).trace.re = 2*moment X := by
  have cycle : ((X*Xᴴ)^2).trace = ((Xᴴ*X)^2).trace := by
    calc
      _ = (X*(Xᴴ*(X*Xᴴ))).trace := by simp only [pow_two, Matrix.mul_assoc]
      _ = ((Xᴴ*(X*Xᴴ))*X).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [pow_two, Matrix.mul_assoc]
  have h : (dilation X)^4 = Matrix.fromBlocks ((X*Xᴴ)^2) 0 0 ((Xᴴ*X)^2) := by
    rw [show (4 : ℕ) = 2+2 by decide, pow_add]
    simp [dilation, pow_two, Matrix.fromBlocks_multiply]
  rw [h, block_trace, cycle, Complex.add_re]
  unfold moment
  ring

private theorem cubic_zero {d : ℕ} (v : Fin d → ℂ) (O : Sq d) (ho : ∀ i, O i i=0) :
    (dilation O*(dilation (Matrix.diagonal v)*
      (dilation (Matrix.diagonal v)*dilation (Matrix.diagonal v)))).trace.re=0 := by
  let D : Sq d := Matrix.diagonal v
  have hD : Dᴴ = Matrix.diagonal (fun i => conj (v i)) := by
    ext i j
    by_cases h : i=j
    · subst j; simp [D, Matrix.conjTranspose_apply]
    · simp [D, Matrix.conjTranspose_apply, h, Ne.symm h]
  change (dilation O*(dilation D*(dilation D*dilation D))).trace.re=0
  simp only [dilation, Matrix.fromBlocks_multiply, zero_mul, mul_zero, zero_add, add_zero,
    block_trace, hD]
  simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag,
    Matrix.mul_diagonal, Matrix.conjTranspose_apply, ho]

/-- Uniform in the order, for arbitrary complex matrices and ordinary Schatten four. -/
theorem universal_upper (d : ℕ) (X : Sq d) :
    norm4 (flip d X)^4 ≤ (3+2*Real.sqrt 2)*norm4 X^4 := by
  let D : Sq d := Matrix.diagonal fun i => X i i
  let O := X-D
  have hdiag (i : Fin d) : O i i=0 := by simp [O, D]
  have he : flip d X=O-D := by
    ext i j
    by_cases h : i=j
    · subst j; simp [flip_apply, O, D]
    · simp [flip_apply, O, D, h]
  have h := hermitian_bound (dilation O) (dilation D) (dilation_adj O) (dilation_adj D)
    (cubic_zero (fun i => X i i) O hdiag)
  rw [← dilation_sub, ← dilation_add, ← he, show O+D=X by simp [O],
    dilation_trace, dilation_trace] at h
  rw [norm4_pow_four, norm4_pow_four]
  linarith only [h]

/-- The off-diagonal and diagonal parts of a matrix satisfy these Gram
relations at equality in the dimension-free inequality. -/
theorem equality_grams (d : ℕ) (X : Sq d)
    (heq : norm4 (flip d X)^4=(3+2*Real.sqrt 2)*norm4 X^4) :
    let D := Matrix.diagonal fun i => X i i
    let O := X-D
    O*Dᴴ=D*Oᴴ ∧ Oᴴ*D=Dᴴ*O ∧ O*Oᴴ-D*Dᴴ+(2*(Real.sqrt 2:ℂ)) • (O*Dᴴ)=0 := by
  let D : Sq d := Matrix.diagonal fun i => X i i
  let O := X-D
  have hdiag (i : Fin d) : O i i=0 := by simp [O,D]
  have he : flip d X=O-D := by
    ext i j; by_cases h : i=j
    · subst j; simp [flip_apply,O,D]
    · simp [flip_apply,O,D,h]
  rw [norm4_pow_four,norm4_pow_four] at heq
  have hh : ((dilation O-dilation D)^4).trace.re=
      (3+2*Real.sqrt 2)*((dilation O+dilation D)^4).trace.re := by
    rw [← dilation_sub,← dilation_add,← he,show O+D=X by simp [O],dilation_trace,dilation_trace,heq]; ring
  obtain ⟨comm,square⟩ := hermitian_equality (dilation O) (dilation D)
    (dilation_adj O) (dilation_adj D) (cubic_zero _ O hdiag) hh
  have f : O*Dᴴ=D*Oᴴ := by
    simpa [dilation,Matrix.fromBlocks_multiply] using congrArg Matrix.toBlocks₁₁ comm
  have g : Oᴴ*D=Dᴴ*O := by
    simpa [dilation,Matrix.fromBlocks_multiply] using congrArg Matrix.toBlocks₂₂ comm
  refine ⟨f,g,?_⟩
  change O*Oᴴ-D*Dᴴ+(2*(Real.sqrt 2:ℂ)) • (O*Dᴴ)=0
  ext i j
  have h := congrFun (congrFun square (Sum.inl i)) (Sum.inl j)
  simpa [dilation,Matrix.fromBlocks_multiply,← f,two_mul,add_smul,smul_add] using h


end LEMA.Schur.SchattenFour.Reflection
