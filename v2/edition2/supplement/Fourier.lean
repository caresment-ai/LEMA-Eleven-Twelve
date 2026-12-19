import Compatibility.SchurTransition
import Mathlib.Analysis.Fourier.ZMod

open Matrix
open scoped Matrix BigOperators ComplexConjugate
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection
open LEMA.Schur.SchattenFour.Reflection.Twelve
noncomputable section
namespace LEMA.EditionTwo
set_option maxHeartbeats 3200000

open AddChar ZMod Finset

variable {n : ℕ} [NeZero n]

def chi (i k : Fin n) : ℂ := stdAddChar (finEquiv n i * finEquiv n k)

theorem chiSelf (i k : Fin n) : chi i k * conj (chi i k)=1 := by
  rw [chi,← map_neg_eq_conj,← map_add_eq_mul,add_neg_cancel,map_zero_eq_one]

theorem chiOrthogonal (i j : Fin n) :
    ∑ k, chi i k * conj (chi j k) = if i=j then (n:ℂ) else 0 := by
  by_cases e : i=j
  · subst j
    simp [chiSelf]
  rw [if_neg e]
  have h : finEquiv n i - finEquiv n j ≠ 0 :=
    sub_ne_zero.mpr ((finEquiv n).injective.ne e)
  calc
    _ = ∑ k : Fin n, stdAddChar ((finEquiv n i-finEquiv n j)*finEquiv n k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [chi,chi,← map_neg_eq_conj,← map_add_eq_mul,sub_mul,sub_eq_add_neg]
    _ = ∑ t : ZMod n, stdAddChar ((finEquiv n i-finEquiv n j)*t) :=
      (finEquiv n).toEquiv.sum_comp (fun t => stdAddChar ((finEquiv n i-finEquiv n j)*t))
    _ = 0 := sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n h)

def ft (n : ℕ) [NeZero n] : M (Fin n) :=
  Matrix.of fun i j => ((Real.sqrt n:ℂ))⁻¹ * chi i j

theorem ftCell (i j k : Fin n) :
    ft n i k * conj (ft n j k) = (n:ℂ)⁻¹ * (chi i k * conj (chi j k)) := by
  have sq : (Real.sqrt n:ℂ)*(Real.sqrt n:ℂ)=(n:ℂ) := by
    rw [← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  simp only [ft,Matrix.of_apply,map_mul,map_inv₀,Complex.conj_ofReal]
  rw [mul_mul_mul_comm,← mul_inv,sq]

theorem ftFlat (i k : Fin n) :
    ft n i k * conj (ft n i k) = (n:ℂ)⁻¹ := by rw [ftCell,chiSelf,mul_one]

theorem ftUnitary (n : ℕ) [NeZero n] : (ft n)ᴴ * ft n = 1 := by
  apply mul_eq_one_comm.mpr
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,← starRingEnd_apply,
    ftCell,← Finset.mul_sum,chiOrthogonal,Matrix.one_apply]
  by_cases e : i=j <;> simp [e,NeZero.ne n]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def liftBlocks (U : M (Fin n)) : Blocks n ι := assemble fun i j => U i j • (1 : M ι)

omit [NeZero n] [Fintype ι] in
theorem blockOne (i j : Fin n) :
    block (1 : Blocks n ι) i j = if i=j then 1 else 0 := by
  ext a b
  by_cases e : i=j <;> simp [block,Matrix.one_apply,e]

omit [NeZero n] in
theorem liftUnitary (U : M (Fin n)) (h : Uᴴ*U=1) :
    (liftBlocks U : Blocks n ι)ᴴ * liftBlocks U = 1 := by
  apply by_blocks
  intro i j
  rw [block_mul,blockOne]
  simp only [block_adj,liftBlocks,block_of,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul,
    ← Finset.sum_smul]
  have eq := congrArg (fun A : M (Fin n) => A i j) h
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] at eq
  simp_rw [mul_comm (U _ j)]
  rw [eq]
  split <;> simp

def avg (X : Fin n → M ι) : M ι := (n:ℂ)⁻¹ • ∑ i, X i
def centeredList (X : Fin n → M ι) : Fin n → M ι := fun i => X i - (2:ℂ) • avg X

theorem meanBlock (X : Fin n → M ι) (i : Fin n) :
    block (liftBlocks (ft n) * bd X * (liftBlocks (ft n))ᴴ) i i = avg X := by
  rw [block_mul,avg,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [bd_right,block_adj,liftBlocks,block_of,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_smul]
  rw [mul_comm (star _)]
  change (ft n i k * conj (ft n i k)) • X k = _
  rw [ftFlat]

theorem fourierSign (X : Fin n → M ι) :
    let U : Blocks n ι := liftBlocks (ft n)
    reflect (U * bd X * Uᴴ) = U * bd (centeredList X) * Uᴴ := by
  let U : Blocks n ι := liftBlocks (ft n)
  let Y : Blocks n ι := bd (fun _ => avg X)
  have he : bd (centeredList X) = bd X - (2:ℂ) • Y := by
    apply by_blocks
    intro i j
    by_cases h : i=j <;> simp [block_sub,block_scale,centeredList,bd,Y,h]
  have commute : U*Y=Y*U := by
    apply by_blocks
    intro i j
    simp [Y,bd_left,bd_right,U,liftBlocks]
  have hu : U*Uᴴ=1 := mul_eq_one_comm.mp (liftUnitary _ (ftUnitary n))
  change reflect (U * bd X * Uᴴ) = U * bd (centeredList X) * Uᴴ
  rw [he,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,commute,Matrix.mul_assoc Y,hu,mul_one]
  apply by_blocks
  intro i j
  by_cases e : i=j
  · subst j
    have d : block (U * bd X * Uᴴ) i i = avg X := meanBlock X i
    rw [reflect,block_of,if_pos rfl,block_sub,d,block_scale,show Y=bd (fun _ => avg X) from rfl,bd,block_of,if_pos rfl,two_smul]
    abel
  · simp [reflect,block_sub,block_scale,Y,bd,e]

def phase (k : Fin n) : Blocks n ι := bd fun i => chi i k • (1 : M ι)
def orbitList (X : Blocks n ι) (k : Fin n) := phase k * X * (phase k)ᴴ

theorem phaseUnitary (k : Fin n) :
    (phase k : Blocks n ι)ᴴ * phase k = 1 := by
  apply mul_eq_one_comm.mpr
  apply by_blocks
  intro i j
  by_cases e : i=j
  · subst j
    rw [blockOne,if_pos rfl,phase,bd_adj,bd_left,bd,block_of,if_pos rfl,
      Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,one_mul,smul_smul]
    change (chi i k * conj (chi i k)) • (1 : M ι) = _
    rw [chiSelf,one_smul]
  · rw [phase,bd_adj,bd_left,blockOne]
    simp [bd,e]

theorem orbitCell (X : Blocks n ι) (i j k : Fin n) :
    block (orbitList X k) i j = (chi i k * conj (chi j k)) • block X i j := by
  rw [orbitList,phase,bd_adj,bd_right,bd_left,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.smul_mul,one_mul,Matrix.mul_smul,
    mul_one,smul_smul]
  rfl

theorem orbitAverage (X : Blocks n ι) (i j : Fin n) :
    block (avg (orbitList X)) i j = if i=j then block X i j else 0 := by
  have sm : block (∑ k, orbitList X k) i j = ∑ k, block (orbitList X k) i j := by
    ext a b
    simp only [block,Matrix.of_apply,Matrix.sum_apply]
  rw [avg,block_scale,sm]
  simp only [orbitCell,← Finset.sum_smul,chiOrthogonal,smul_smul]
  by_cases e : i=j <;> simp [e,NeZero.ne n]

theorem orbitSign (X : Blocks n ι) (k : Fin n) :
    centeredList (orbitList X) k = orbitList (reflect X) k := by
  apply by_blocks
  intro i j
  rw [centeredList,block_sub,block_scale,orbitAverage,orbitCell,orbitCell,reflect,block_of]
  by_cases e : i=j
  · subst j
    rw [if_pos rfl,if_pos rfl,chiSelf,one_smul,one_smul,two_smul]
    abel
  · simp [e]

end LEMA.EditionTwo

#print axioms LEMA.EditionTwo.chiSelf
#print axioms LEMA.EditionTwo.chiOrthogonal
#print axioms LEMA.EditionTwo.ftCell
#print axioms LEMA.EditionTwo.ftFlat
#print axioms LEMA.EditionTwo.ftUnitary
#print axioms LEMA.EditionTwo.blockOne
#print axioms LEMA.EditionTwo.liftUnitary
#print axioms LEMA.EditionTwo.meanBlock
#print axioms LEMA.EditionTwo.fourierSign
#print axioms LEMA.EditionTwo.phaseUnitary
#print axioms LEMA.EditionTwo.orbitCell
#print axioms LEMA.EditionTwo.orbitAverage
#print axioms LEMA.EditionTwo.orbitSign
