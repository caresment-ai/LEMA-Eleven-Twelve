import Compatibility.SchurMixingLines

/-! A positive addition to both Gram matrices leaves a trace surplus. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
open LEMA.Schur.SchattenFour.Reflection.Twelve.Small
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap hiding b c
open LEMA.Schur.SchattenFour.Reflection.Twelve.Exact

set_option maxHeartbeats 3200000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def aug (X C : M ι) := sqN (Xᴴ*X + ((1/2:ℝ):ℂ) • C)

theorem enhanced (A C : M ι) (hc : ∀ i, 0 ≤ (C i i).re) (hn : Fintype.card ι ≤ 53) (hz : A.trace.re=0)
    (diag : ∀ i j, i ≠ j → (Aᴴ+A) i j=0) :
    21*C.trace.re ≤ (1+weight)*aug (shifted A (-par)) C +
      (1-weight)*aug (shifted A par) C := by
  let x := fun i => (A i i).re
  let u := fun i => ((Aᴴ*A) i i).re+1/2*(C i i).re
  have hx : ∑ i,x i=0 := by simpa [Matrix.trace,Matrix.diag,Complex.re_sum,x] using hz
  have base (i : ι) : x i ^ 2 ≤ ((Aᴴ*A) i i).re := diag_slack A i
  have hp := sum_slack hn x u hx (fun i => by
    unfold u
    linarith only [base i,hc i])
  let G := fun t => (shifted A t)ᴴ*shifted A t + ((1/2:ℝ):ℂ) • C
  let z := fun i j => (1+weight)*Complex.normSq (G (-par) i j) +
    (1-weight)*Complex.normSq (G par i j)
  have main (j : ι) : 2*cost (x j) (u j) ≤ ∑ i, z i j := by
    have d : z j j=2*cost (x j) (u j) + 2*(((Aᴴ*A) j j).im+1/2*(C j j).im)^2 := by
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
        linarith only [sq_nonneg (((Aᴴ*A) j j).im+1/2*(C j j).im)]
      · have out (t : ℝ) : G t i j=(Aᴴ*A) i j+((1/2:ℝ):ℂ)*C i j := by
          unfold G
          rw [Matrix.add_apply,shift_gram,Matrix.add_apply,Matrix.add_apply,Matrix.smul_apply,diag i j h,
            Matrix.smul_apply,Matrix.one_apply_ne h,smul_zero,smul_zero,add_zero,add_zero,Matrix.smul_apply,smul_eq_mul]
        rw [if_neg h]
        unfold z
        rw [out,out]
        linarith only [Complex.normSq_nonneg ((Aᴴ*A) i j+((1/2:ℝ):ℂ)*C i j)]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => entry i)
  have eq (t : ℝ) : aug (shifted A t) C=∑ j, ∑ i, Complex.normSq (G t i j) :=
    sq_entries _
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => main j)
  simp only [z,Finset.sum_add_distrib,← Finset.mul_sum,← eq] at h
  have pos : 0 ≤ ∑ i, (((Aᴴ*A) i i).re-x i^2) :=
    Finset.sum_nonneg fun i _ => sub_nonneg.mpr (base i)
  have he : C.trace.re=∑ i, (C i i).re := by simp [Matrix.trace,Matrix.diag,Complex.re_sum]
  rw [he]
  simp only [u,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at hp h pos
  linarith only [hp,h,pos]

theorem aug_turn (A C U : M ι) (hu : U*Uᴴ=1) (hv : Uᴴ*U=1) (t : ℝ) :
    aug (shifted (Uᴴ*A*U) t) (Uᴴ*C*U)=aug (shifted A t) C := by
  have e : shifted (Uᴴ*A*U) t=Uᴴ*shifted A t*U := by
    rw [shifted,shifted,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,
      Matrix.smul_mul,hv]
  have g (Z : M ι) : (Uᴴ*Z*U)ᴴ*(Uᴴ*Z*U)=Uᴴ*(Zᴴ*Z)*U := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,hu,Matrix.one_mul]
  rw [aug,e,g,aug,← turn U U hu hu ((shifted A t)ᴴ*shifted A t+((1/2:ℝ):ℂ) • C),
    Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul]

theorem enhanced_turn (A C : M ι) (hn : Fintype.card ι ≤ 53) (hz : A.trace.re=0)
    (hc : ∀ U : M ι, ∀ i, 0 ≤ ((Uᴴ*C*U) i i).re) :
    21*C.trace.re ≤ (1+weight)*aug (shifted A (-par)) C +
      (1-weight)*aug (shifted A par) C := by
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
  have hh := enhanced B (Uᴴ*C*U) (hc U) hn tr (fun i j h => by rw [hd]; simp [diagR,h])
  have tc : (Uᴴ*C*U).trace=C.trace := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul]
  unfold B at hh
  rwa [aug_turn A C U hu hv,aug_turn A C U hu hv,tc] at hh

end LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
