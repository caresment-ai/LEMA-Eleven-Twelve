import Fourier

open Matrix
open scoped Matrix BigOperators ComplexConjugate
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection
open LEMA.Schur.SchattenFour.Reflection.Twelve
noncomputable section
namespace LEMA.EditionTwo
set_option maxHeartbeats 3200000

open scoped ENNReal

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {n : ℕ}

def spectralSum (p : ℝ) (H : M ι) : ℝ :=
  (H.charpoly.roots.map (fun z : ℂ => z.re ^ (p/2))).sum

def spMass (p : ℝ) (X : M ι) := spectralSum p (Xᴴ*X)

theorem massEigen (p : ℝ) (X : M ι) :
    spMass p X = ∑ i, ((isHermitian_conjTranspose_mul_self X).eigenvalues i) ^ (p/2) := by
  unfold spMass spectralSum
  rw [(isHermitian_conjTranspose_mul_self X).roots_charpoly_eq_eigenvalues,Multiset.map_map]
  rfl

theorem spectralDiag (p : ℝ) (x : ι → ℂ) :
    spectralSum p (diagonal x) = ∑ i, (x i).re ^ (p/2) := by
  have roots : (diagonal x).charpoly.roots = Finset.univ.val.map x := by
    rw [Matrix.charpoly_diagonal,Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]
  unfold spectralSum
  rw [roots,Multiset.map_map]
  rfl

theorem spectralConj (p : ℝ) (U H : M ι) (h : Uᴴ*U=1) :
    spectralSum p (U * H * Uᴴ) = spectralSum p H := by
  unfold spectralSum
  rw [Matrix.charpoly_mul_comm,← Matrix.mul_assoc,h,one_mul]

theorem massConj (p : ℝ) (U X : M ι) (h : Uᴴ*U=1) :
    spMass p (U * X * Uᴴ) = spMass p X := by
  have e : (U*X*Uᴴ)ᴴ*(U*X*Uᴴ) = U*(Xᴴ*X)*Uᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      show Uᴴ*(U*(X*Uᴴ))=X*Uᴴ by rw [← Matrix.mul_assoc,h,one_mul]]
  rw [spMass,e,spectralConj _ _ _ h,spMass]

theorem blockProduct (X Y : Fin n → M ι) : bd X * bd Y = bd (fun i => X i * Y i) := by
  apply by_blocks
  intro i j
  rw [bd_left,bd,bd,block_of,block_of]
  split <;> simp

theorem massDirectSum (p : ℝ) (X : Fin n → M ι) :
    spMass p (bd X) = ∑ i, spMass p (X i) := by
  let h := fun i => isHermitian_conjTranspose_mul_self (X i)
  let U : Fin n → M ι := fun i => (h i).eigenvectorUnitary
  let d : Fin n → ι → ℂ := fun i a => ((h i).eigenvalues a:ℂ)
  have he (i : Fin n) : (X i)ᴴ*X i = U i * diagonal (d i) * (U i)ᴴ := by
    have e := (h i).spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at e
    exact e
  have hu : (bd U)ᴴ * bd U = 1 := by
    rw [bd_adj,blockProduct]
    apply by_blocks
    intro i j
    have hf : (U i)ᴴ * U i = 1 := Unitary.coe_star_mul_self _
    rw [blockOne,bd,block_of,hf]
  have diag : bd (fun i => diagonal (d i)) = diagonal (fun k : Fin n × ι => d k.1 k.2) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases e : i=j <;> simp [bd,assemble,diagonal_apply,e]
  have factor : (bd X)ᴴ * bd X =
      bd U * bd (fun i => diagonal (d i)) * (bd U)ᴴ := by
    rw [bd_adj,bd_adj,blockProduct,blockProduct,blockProduct]
    exact congrArg bd (funext he)
  rw [spMass,factor,spectralConj _ _ _ hu,diag,spectralDiag,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [massEigen]
  simp [d]

def gain (p a b : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((a/b) ^ p⁻¹)

def vectorGain (p : ℝ) (X : Fin n → M ι) :=
  gain p (∑ i, spMass p (centeredList X i)) (∑ i, spMass p (X i))

def matrixGain (p : ℝ) (X : Blocks n ι) :=
  gain p (spMass p (reflect X)) (spMass p X)

theorem massReindex (p : ℝ) (e : ι ≃ κ) (X : M ι) :
    spMass p (Matrix.reindex e e X) = spMass p X := by
  have eq : (Matrix.reindex e e X)ᴴ * Matrix.reindex e e X = Matrix.reindex e e (Xᴴ*X) :=
    Matrix.submatrix_mul_equiv Xᴴ X e.symm e.symm e.symm
  rw [spMass,eq,spectralSum,Matrix.charpoly_reindex,spMass,spectralSum]

theorem vectorReindex (p : ℝ) (e : ι ≃ κ) (X : Fin n → M ι) :
    vectorGain p (fun i => Matrix.reindex e e (X i)) = vectorGain p X := by
  have h (i : Fin n) : centeredList (fun j => Matrix.reindex e e (X j)) i =
      Matrix.reindex e e (centeredList X i) := by
    ext a b
    simp [centeredList,avg,Matrix.reindex_apply,Matrix.sum_apply]
  simp only [vectorGain,h,massReindex]

variable [NeZero n]

theorem fourierGain (p : ℝ) (X : Fin n → M ι) :
    matrixGain p (liftBlocks (ft n) * bd X * (liftBlocks (ft n))ᴴ) = vectorGain p X := by
  have hu : (liftBlocks (ft n) : Blocks n ι)ᴴ * liftBlocks (ft n) = 1 :=
    liftUnitary _ (ftUnitary _)
  rw [matrixGain,fourierSign,massConj _ _ _ hu,massConj _ _ _ hu,massDirectSum,massDirectSum]
  rfl

theorem phaseGain (p : ℝ) (X : Blocks n ι) : vectorGain p (orbitList X) = matrixGain p X := by
  have h (Z : Blocks n ι) (k : Fin n) : spMass p (orbitList Z k) = spMass p Z :=
    massConj p _ _ (phaseUnitary k)
  simp only [vectorGain,orbitSign,h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,matrixGain,gain]
  rw [mul_div_mul_left _ _ (by exact_mod_cast NeZero.ne n : (n:ℝ) ≠ 0)]

def bNorm (p : ℝ) (n m : ℕ) := ⨆ X : Fin n → M (Fin m), vectorGain p X
def aNorm (p : ℝ) (n m : ℕ) := ⨆ X : Blocks n (Fin m), matrixGain p X

theorem finiteComparison (p : ℝ) (m : ℕ) :
    bNorm p n m ≤ aNorm p n m ∧ aNorm p n m ≤ bNorm p n (n*m) := by
  constructor
  · apply iSup_le
    intro X
    rw [← fourierGain p X]
    exact le_iSup (fun Z : Blocks n (Fin m) => matrixGain p Z) _
  · let e : (Fin n × Fin m) ≃ Fin (n*m) := Fintype.equivOfCardEq (by simp)
    apply iSup_le
    intro X
    rw [← phaseGain p X,← vectorReindex p e]
    exact le_iSup (fun Z : Fin n → M (Fin (n*m)) => vectorGain p Z) _

def allLevels (f : ℕ → ℝ≥0∞) := ⨆ m : ℕ, ⨆ _ : 0 < m, f m
def attained (f : ℕ → ℝ≥0∞) := ∃ m, 0 < m ∧ f m = allLevels f

theorem transfer (p : ℝ) :
    allLevels (bNorm p n) = allLevels (aNorm p n) ∧
    (attained (bNorm p n) ↔ attained (aNorm p n)) := by
  have up (f : ℕ → ℝ≥0∞) (m : ℕ) (hm : 0 < m) : f m ≤ allLevels f :=
    le_iSup_of_le m (le_iSup_of_le hm le_rfl)
  have he : allLevels (bNorm p n) = allLevels (aNorm p n) := by
    apply le_antisymm
    · exact iSup_le fun m => iSup_le fun hm =>
        (finiteComparison (n := n) p m).1.trans (up _ m hm)
    · exact iSup_le fun m => iSup_le fun hm =>
        (finiteComparison (n := n) p m).2.trans (up _ (n*m) (Nat.mul_pos (NeZero.pos n) hm))
  refine ⟨he,?_,?_⟩
  · rintro ⟨m,hm,h⟩
    refine ⟨m,hm,le_antisymm (up _ m hm) ?_⟩
    rw [← he,← h]
    exact (finiteComparison p m).1
  · rintro ⟨m,hm,h⟩
    have hn := Nat.mul_pos (NeZero.pos n) hm
    refine ⟨n*m,hn,le_antisymm (up _ _ hn) ?_⟩
    rw [he,← h]
    exact (finiteComparison p m).2

end LEMA.EditionTwo

#print axioms LEMA.EditionTwo.massEigen
#print axioms LEMA.EditionTwo.spectralDiag
#print axioms LEMA.EditionTwo.spectralConj
#print axioms LEMA.EditionTwo.massConj
#print axioms LEMA.EditionTwo.blockProduct
#print axioms LEMA.EditionTwo.massDirectSum
#print axioms LEMA.EditionTwo.massReindex
#print axioms LEMA.EditionTwo.vectorReindex
#print axioms LEMA.EditionTwo.fourierGain
#print axioms LEMA.EditionTwo.phaseGain
#print axioms LEMA.EditionTwo.finiteComparison
#print axioms LEMA.EditionTwo.transfer
