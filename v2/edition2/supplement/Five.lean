import Coefficients
import Basis

open Matrix
open scoped Matrix BigOperators ComplexConjugate
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection
open LEMA.Schur.SchattenFour.Reflection.Twelve
noncomputable section
namespace LEMA.EditionTwo
set_option maxHeartbeats 3200000

open Exact Cut
variable (f : FiveFrame)

def complement := f.D-f.P
def pencil (x y : ℂ) := x • f.P + y • complement f

theorem pencilMoment (x y : ℂ) :
    moment (pencil f x y) = 54 * pairCost x y := by
  have pq : f.P*complement f=0 := by rw [complement,mul_sub,f.pd,f.pp,sub_self]
  have qp : complement f*f.P=0 := by rw [complement,sub_mul,f.dp,f.pp,sub_self]
  have qq : complement f*complement f=complement f := by
    unfold complement
    rw [sub_mul,mul_sub,mul_sub,f.dd,f.dp,f.pd,f.pp,sub_self,sub_zero]
  have qs : (complement f)ᴴ=complement f := by rw [complement,conjTranspose_sub,f.ds,f.ps]
  have prod (a b c d : ℂ) : pencil f a b * pencil f c d = pencil f (a*c) (b*d) := by
    simp only [pencil,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      f.pp,qq,pq,qp,smul_zero,zero_add,add_zero]
    rw [mul_comm c a,mul_comm d b]
  have adj : (pencil f x y)ᴴ = pencil f (star x) (star y) := by
    simp only [pencil,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,f.ps,qs]
  have kk (z : ℂ) : star z*z=(Complex.normSq z : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    ring
  rw [moment,adj,prod,pow_two,prod,kk,kk,pencil,Matrix.trace_add,Matrix.trace_smul,
    Matrix.trace_smul,complement,Matrix.trace_sub]
  simp only [smul_eq_mul,Complex.add_re,← Complex.ofReal_mul,Complex.re_ofReal_mul,
    Complex.sub_re,f.td,f.tp,pairCost]
  ring

theorem pencilDiagonal (x y : ℂ) (i : I) :
    block (pencil f x y) i i = mean54 x y • block f.D i i := by
  simp only [pencil,complement,block_add,block_scale,block_sub,f.avg,smul_sub,smul_smul,
    ← sub_smul,← add_smul]
  congr 1
  unfold mean54
  ring

theorem pencilSign (x y : ℂ) :
    reflect (pencil f x y) = pencil f (x-2*mean54 x y) (y-2*mean54 x y) := by
  have h : pencil f (x-2*mean54 x y) (y-2*mean54 x y) =
      pencil f x y - (2*mean54 x y) • f.D := by
    simp only [pencil,sub_smul,complement,smul_sub]
    abel
  rw [h]
  apply by_blocks
  intro i j
  by_cases ij : i=j
  · subst j
    rw [reflect,block_of,if_pos rfl,block_sub,pencilDiagonal,block_scale,mul_smul,two_smul]
    abel
  · simp [reflect,block_sub,block_scale,f.off _ _ ij,ij]

theorem pencilRatio (x y : ℂ) :
    moment (reflect (pencil f x y)) / moment (pencil f x y) = pairRatio x y := by
  rw [pencilSign,pencilMoment,pencilMoment,pairRatio,mul_div_mul_left _ _ (by norm_num : (54:ℝ) ≠ 0)]

theorem pencilMaximum (x y : ℂ) (h : x ≠ 0 ∨ y ≠ 0) :
    let r := moment (reflect (pencil f x y)) / moment (pencil f x y)
    r ≤ bestFive ∧ (r = bestFive ↔ BestLine x y) := by
  dsimp only
  rw [pencilRatio]
  exact complexPairs x y h

/-- An isometric realization on 54 coordinates, including the pinching condition. -/
theorem supportedFive :
    ∃ (V : Matrix (I × Fin 5) (Fin 54) ℂ) (Y : M (Fin 54)) (z : ℂ),
      Vᴴ*V=1 ∧ (∀ i, block (V*Y*Vᴴ) i i=z • block (V*Vᴴ) i i) ∧
      (∀ i j, i ≠ j → block (V*Vᴴ) i j=0) ∧
      ratio*moment (V*Y*Vᴴ) < moment (reflect (V*Y*Vᴴ)) := by
  obtain ⟨g⟩ := concreteFive
  obtain ⟨V,hv,hi⟩ := projectionBasis g.D g.ds g.dd 54 (by simpa using g.td)
  let X := pencil g (-86) 53
  have l : g.D*X=X := by
    simp only [X,pencil,complement,mul_add,mul_sub,Matrix.mul_smul,g.dp,g.dd]
  have r : X*g.D=X := by
    simp only [X,pencil,complement,add_mul,sub_mul,Matrix.smul_mul,g.pd,g.dd]
  have e : V*(Vᴴ*X*V)*Vᴴ=X := by
    rw [← Matrix.mul_assoc V,← Matrix.mul_assoc V,hv,l,Matrix.mul_assoc,hv,r]
  refine ⟨V,Vᴴ*X*V,mean54 (-86) 53,hi,?_,?_,?_⟩
  · intro i
    rw [e,hv]
    exact pencilDiagonal g _ _ _
  · rw [hv]
    exact g.off
  · rw [e]
    have pos : 0 < moment X := by
      rw [show X=pencil g (-86) 53 from rfl,pencilMoment]
      norm_num [pairCost,Complex.normSq_apply]
    apply (lt_div_iff₀ pos).mp
    unfold X
    rw [pencilRatio]
    refine lt_trans ratio_cut ?_
    norm_num [pairRatio,pairCost,mean54,Complex.normSq_apply]

end LEMA.EditionTwo

#print axioms LEMA.EditionTwo.pencilMoment
#print axioms LEMA.EditionTwo.pencilDiagonal
#print axioms LEMA.EditionTwo.pencilSign
#print axioms LEMA.EditionTwo.pencilRatio
#print axioms LEMA.EditionTwo.pencilMaximum
#print axioms LEMA.EditionTwo.supportedFive
