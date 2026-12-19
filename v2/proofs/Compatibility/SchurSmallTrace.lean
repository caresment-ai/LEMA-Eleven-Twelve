import Compatibility.SchurSmallLines

/-! Diagonalize the Hermitian part, not the input. The two Gram matrices
have identical off-diagonal entries in this basis. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Small
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap
open LEMA.Schur.SchattenFour.Reflection.Twelve.Exact

set_option maxHeartbeats 3200000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def shifted (A : M ι) (t : ℝ) := A+(t:ℂ) • (1 : M ι)

theorem shift_gram (A : M ι) (t : ℝ) :
    (shifted A t)ᴴ*shifted A t = Aᴴ*A + (t:ℂ) • (Aᴴ+A) + ((t:ℂ)*(t:ℂ)) • (1 : M ι) := by
  simp only [shifted,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Complex.star_def,Complex.conj_ofReal,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_smul,smul_add]
  abel

theorem shift_turn (A U : M ι) (hu : U*Uᴴ=1) (hv : Uᴴ*U=1) (t : ℝ) :
    moment (shifted (Uᴴ*A*U) t) = moment (shifted A t) := by
  have e : shifted (Uᴴ*A*U) t=Uᴴ*shifted A t*U := by
    rw [shifted,shifted,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,
      Matrix.smul_mul,hv]
  have mm (Z : M ι) : moment Z=sqN (Zᴴ*Z) := by
    rw [sqN,pairing,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,moment,pow_two]
  have g (Z : M ι) : (Uᴴ*Z*U)ᴴ*(Uᴴ*Z*U)=Uᴴ*(Zᴴ*Z)*U := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,hu,Matrix.one_mul]
  rw [e,mm,mm,g,turn U U hu hu]

omit [DecidableEq ι] in
theorem diag_slack (A : M ι) (i : ι) : (A i i).re^2 ≤ ((Aᴴ*A) i i).re := by
  have h : Complex.normSq (A i i) ≤ ∑ j, Complex.normSq (A j i) :=
    Finset.single_le_sum (f:=fun j => Complex.normSq (A j i))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ _)
  have e : ((Aᴴ*A) i i).re = ∑ j, Complex.normSq (A j i) := by
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,Complex.mul_re,Complex.normSq_apply]
  rw [e]
  apply le_trans _ h
  rw [Complex.normSq_apply]
  nlinarith only [sq_nonneg (A i i).im]

theorem center_bound (A : M ι) (hn : Fintype.card ι ≤ 53) (hz : A.trace.re=0)
    (diag : ∀ i j, i ≠ j → (Aᴴ+A) i j=0) :
    moment (shifted A par) ≤ ratio*moment (shifted A (-par)) := by
  let x := fun i => (A i i).re
  let u := fun i => ((Aᴴ*A) i i).re
  have hx : ∑ i,x i=0 := by simpa [Matrix.trace,Matrix.diag,Complex.re_sum,x] using hz
  have hp := sum_cost hn x u hx (diag_slack A)
  let G := fun t => (shifted A t)ᴴ*shifted A t
  let z := fun i j => (1+weight)*Complex.normSq (G (-par) i j) +
    (1-weight)*Complex.normSq (G par i j)
  have main (j : ι) : 2*cost (x j) (u j) ≤ ∑ i, z i j := by
    have d : z j j=2*cost (x j) (u j) + 2*((Aᴴ*A) j j).im^2 := by
      simp only [z,G,shift_gram,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,
        Matrix.conjTranspose_apply,Complex.star_def,smul_eq_mul,Complex.normSq_apply,
        Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.conj_re,
        Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
        cost,x,u,b,w]
      ring
    have entry (i : ι) : (if i=j then 2*cost (x j) (u j) else 0) ≤ z i j := by
      by_cases h : i=j
      · subst i
        rw [if_pos rfl,d]
        linarith only [sq_nonneg ((Aᴴ*A) j j).im]
      · have out (t : ℝ) : G t i j=(Aᴴ*A) i j := by
          unfold G
          rw [shift_gram,Matrix.add_apply,Matrix.add_apply,Matrix.smul_apply,diag i j h,
            Matrix.smul_apply,Matrix.one_apply_ne h,smul_zero,smul_zero,add_zero,add_zero]
        rw [if_neg h]
        unfold z
        rw [out,out]
        linarith only [Complex.normSq_nonneg ((Aᴴ*A) i j)]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => entry i)
  have eq (t : ℝ) : moment (shifted A t)=∑ j, ∑ i, Complex.normSq (G t i j) := by
    rw [← sq_entries]
    unfold G
    rw [sqN,pairing,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,moment,pow_two]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => main j)
  simp only [z,Finset.sum_add_distrib,← Finset.mul_sum,← eq] at h
  rw [exact_ratio,div_mul_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.mpr coefficients.1)).2
  linarith only [h,hp]

/-- A trace condition suffices. The input need not be Hermitian or normal. -/
theorem centered (A : M ι) (hn : Fintype.card ι ≤ 53) (hz : A.trace.re=0) :
    moment (shifted A par) ≤ ratio*moment (shifted A (-par)) := by
  obtain ⟨U,v,hv,hu,hs⟩ := decomp (Aᴴ+A) (by
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose,add_comm])
  let B := Uᴴ*A*U
  have tr : B.trace.re=0 := by
    unfold B
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul,hz]
  have hd : Bᴴ+B=diagR v := by
    calc
      Bᴴ+B=Uᴴ*(Aᴴ+A)*U := by
        simp only [B,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
          Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
      _=diagR v := by
        rw [hs,spec]
        simp only [Matrix.mul_assoc,hv,Matrix.mul_one]
        rw [← Matrix.mul_assoc,hv,Matrix.one_mul]
  have hh := center_bound B hn tr (fun i j h => by rw [hd]; simp [diagR,h])
  unfold B at hh
  rwa [shift_turn A U hu hv,shift_turn A U hu hv] at hh

end LEMA.Schur.SchattenFour.Reflection.Twelve.Small
