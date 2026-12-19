import Compatibility.SchurHermitianTransfer
import Mathlib.NumberTheory.Real.Irrational

open Matrix
open scoped Matrix BigOperators
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection

unseal Nat.sqrt.iter in
private theorem irrational_six : Irrational (Real.sqrt 6) := by decide

/-- A finite Hermitian matrix with unit diagonal cannot realize the two
spectral values forced by equality in the uniform Schatten-four estimate. -/
theorem no_quadratic_block {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Z : Matrix ι ι ℂ) (hz : Z.IsHermitian) (hd : ∀ i,Z i i=1)
    (hq : Z*Z=(2-2*(Real.sqrt 2:ℂ)) • Z+(2*(Real.sqrt 2:ℂ)) • (1:Matrix ι ι ℂ)) : False := by
  classical
  let r := Real.sqrt 2
  let s := Real.sqrt 3
  have hr : r^2=2 := Real.sq_sqrt (by norm_num)
  have hs : s^2=3 := Real.sq_sqrt (by norm_num)
  let w := hz.eigenvalues
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i => (w i:ℂ)
  let E := (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ)) hz.eigenvectorUnitary
  have diag : Z=E D := hz.spectral_theorem
  have hdq : D*D=(2-2*(r:ℂ)) • D+(2*(r:ℂ)) • (1:Matrix ι ι ℂ) := by
    apply E.injective
    change E (D*D)=E ((2-2*(r:ℂ)) • D+(2*(r:ℂ)) • (1:Matrix ι ι ℂ))
    rwa [map_mul,map_add,map_smul,map_smul,map_one,← diag]
  have roots (i : ι) : w i=1-r+s ∨ w i=1-r-s := by
    have ee := congrArg (fun M : Matrix ι ι ℂ => M i i) hdq
    simp [D] at ee
    have e := congrArg Complex.re ee
    simp [Complex.mul_re,Complex.mul_im] at e
    have f : (w i-(1-r+s))*(w i-(1-r-s))=0 := by nlinarith only [e,hr,hs]
    simpa only [mul_eq_zero,sub_eq_zero] using f
  have tr : Z.trace=(Fintype.card ι:ℂ) := by simp [Matrix.trace,Matrix.diag,hd]
  have sum : ∑ i,w i=(Fintype.card ι:ℝ) := by
    have h := hz.trace_eq_sum_eigenvalues
    rw [tr] at h
    simpa [w] using (congrArg Complex.re h).symm
  let P := Finset.univ.filter fun i => w i=1-r+s
  let N := Fintype.card ι
  have each (i : ι) : w i=(1-r-s)+(if w i=1-r+s then 2*s else 0) := by
    rcases roots i with h|h
    · rw [if_pos h,h];ring
    · by_cases hh : w i=1-r+s
      · rw [if_pos hh,hh];ring
      · rw [if_neg hh,h,add_zero]
  have val : (N:ℝ)=(N:ℝ)*(1-r-s)+(P.card:ℝ)*(2*s) := by
    calc
      _ = ∑ i,w i := sum.symm
      _ = _ := by rw [Finset.sum_congr rfl (fun i _ => each i)];rw [Finset.sum_add_distrib];simp [P,N,nsmul_eq_mul,← Finset.sum_filter];ring
  have rel : ((2*P.card:ℝ)-N)*s=(N:ℝ)*r := by linarith only [val]
  have hrs : r*s=Real.sqrt 6 := by
    dsimp [r,s];rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤2)];norm_num
  have val' : Real.sqrt 6*(N:ℝ)=3*(2*(P.card:ℝ)-N) := by
    rw [← hrs]
    linear_combination -s*rel+(2*(P.card:ℝ)-N)*hs
  have hn : (N:ℝ)≠0 := by exact_mod_cast (Fintype.card_ne_zero (α:=ι))
  apply irrational_six.ne_rational (3*(2*(P.card:ℤ)-N)) N
  apply (eq_div_iff hn).2
  push_cast
  exact val'

end LEMA.Schur.SchattenFour.Reflection
