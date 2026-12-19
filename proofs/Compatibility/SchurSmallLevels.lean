import Compatibility.SchurSmallSupport

/-! Fifty-four coordinates suffice for the trace reflection. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Small
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap
open LEMA.Schur.SchattenFour.Reflection.Twelve.Exact

set_option maxHeartbeats 3200000

abbrev N := Fin 5 ⊕ Fin 49

def pairD (p q : ℝ) : M N := Matrix.diagonal (Sum.elim (fun _ => (p:ℂ)) (fun _ => (q:ℂ)))

theorem pairD_trace (p q : ℝ) : (pairD p q).trace = 5*(p:ℂ)+49*(q:ℂ) := by
  simp [pairD,Matrix.trace_diagonal,Fintype.sum_sum_type,nsmul_eq_mul]

theorem pairD_moment (p q : ℝ) : moment (pairD p q)=5*p^4+49*q^4 := by
  have adj : (pairD p q)ᴴ=pairD p q := by
    ext i j
    by_cases h : i=j
    · subst j; cases i <;> simp [pairD]
    · simp [pairD,h,Ne.symm h]
  have sq (x y : ℝ) : pairD x y * pairD x y=pairD (x^2) (y^2) := by
    unfold pairD
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    cases i <;> simp [pow_two]
  rw [moment,adj,sq,pow_two,sq,pairD_trace]
  rw [show (5:ℂ)=((5:ℝ):ℂ) by norm_num,show (49:ℂ)=((49:ℝ):ℂ) by norm_num,
    Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.ofReal_re,Complex.ofReal_re]
  ring

theorem trace_54 :
    Fintype.card N=54 ∧ ∃ (X : M N) (z : ℂ),
      X.trace=z*(Fintype.card N:ℂ) ∧ ratio*moment X < moment (X-(2*z) • (1:M N)) := by
  have card : Fintype.card N=54 := by simp [N]
  let z : ℂ := 2167/54
  let X := pairD (-86) 53
  refine ⟨card,X,z,?_,?_⟩
  · rw [card]
    norm_num [X,z,pairD_trace]
  have d : X-(2*z) • (1:M N)=pairD (-86-2*(2167/54)) (53-2*(2167/54)) := by
    ext i j
    by_cases h : i=j
    · subst j; cases i <;> norm_num [X,z,pairD]
    · simp [X,pairD,h]
  rw [d,show X=pairD (-86) 53 by rfl,pairD_moment,pairD_moment]
  linarith only [ratio_cut]

end LEMA.Schur.SchattenFour.Reflection.Twelve.Small
