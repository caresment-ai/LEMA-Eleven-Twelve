import Compatibility.SchurRestrictedOptimum

open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection

/-- A scalar bound on reflection about the arithmetic mean transfers to all Hermitian matrices
with constant diagonal in the same dimension. -/
theorem hermitian_of_scalar {d : ℕ} (hd : 0<d) (p q : ℝ)
    (hb : ∀ w : Fin d → ℝ, p*(∑ i,(w i-2*(∑ j,w j)/(d:ℝ))^4)≤q*(∑ i,(w i)^4))
    (X : Sq d) (h : X.IsHermitian) (z : ℝ) (hdiag : ∀ i,X i i=(z:ℂ)) :
    p*norm4 (flip d X)^4 ≤ q*norm4 X^4 := by
  let E := (Unitary.conjStarAlgAut ℂ (Sq d)) h.eigenvectorUnitary
  let D := fun w : Fin d → ℝ => Matrix.diagonal (fun i => (w i : ℂ))
  let v : Fin d → ℝ := h.eigenvalues
  have diagonalize : X=E (D v) := h.spectral_theorem
  have moment_eq (w : Fin d → ℝ) : moment (E (D w))=∑ i,(w i)^4 := by
    have hd : star (D w)=D w := by
      change (D w)ᴴ=D w
      ext i j
      by_cases hij : i=j
      · subst j; simp [D,Matrix.conjTranspose_apply]
      · simp [D,Matrix.conjTranspose_apply,hij,Ne.symm hij]
    have adj : (E (D w))ᴴ=E (D w) := by change star (E (D w))=E (D w); rw [← map_star,hd]
    have pow : ((E (D w))*(E (D w)))^2=E ((D w)^4) := by
      rw [← pow_two,← pow_mul, ← map_pow]
    unfold moment
    rw [adj,pow]
    dsimp only [E,D]
    rw [Unitary.conjStarAlgAut_apply,trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,
      diagonal_pow,trace_diagonal]
    simp [← Complex.ofReal_pow]
  have hm : (∑ i,v i)/(d:ℝ)=z := by
    have e := congrArg Complex.re h.trace_eq_sum_eigenvalues
    have tr : X.trace=(d:ℂ)*(z : ℂ) := by simp [Matrix.trace,Matrix.diag,hdiag,nsmul_eq_mul]
    rw [tr] at e
    simp at e
    apply (div_eq_iff (by exact_mod_cast (Nat.ne_of_gt hd) : (d:ℝ)≠0)).2
    dsimp only [v]; linarith only [e]
  let b : ℂ := 2*(z:ℂ)
  have flipEq : flip d X=X-b • (1:Sq d) := by
    ext i j
    by_cases hij : i=j
    · subst j; simp [flip_apply,hdiag,b]; ring
    · simp [flip_apply,hij]
  let w : Fin d → ℝ := fun i => v i-2*((∑ j,v j)/(d:ℝ))
  have subD : D w=D v-b • (1:Sq d) := by
    ext i j
    by_cases e : i=j
    · subst j; simp [D,w,b,hm]
    · simp [D,e]
  have shift : flip d X=E (D w) := by
    rw [flipEq,subD,map_sub,map_smul,map_one,← diagonalize]
  rw [norm4_pow_four,norm4_pow_four,shift,moment_eq,diagonalize,moment_eq]
  simpa only [w,mul_div_assoc] using hb v

end LEMA.Schur.SchattenFour.Reflection
