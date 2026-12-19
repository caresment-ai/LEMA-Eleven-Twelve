import Compatibility.SchurGapObstruction
import Compatibility.SchurGapDeficit

/-! A gap independent of the block size, followed by a comparison of suprema. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Gap

set_option maxHeartbeats 2400000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {n : ℕ}

theorem hermitian_gap (hn : n ≤ 11) (X : Blocks n ι) (hx : Xᴴ=X) :
    moment (reflect X) ≤ (3+2*Real.sqrt 2-1/100000000)*moment X := by
  let D := bd (fun i => block X i i)
  let A := X-D
  have hd : Dᴴ=D := by
    unfold D
    rw [bd_adj]
    simp only [← block_adj,hx]
  have ha : Aᴴ=A := by rw [show A=X-D by rfl,Matrix.conjTranspose_sub,hx,hd]
  have zero (i : Fin n) : block A i i=0 := by simp [A,block_sub,D,bd]
  have tr : (A*(D*(D*D))).trace.re=0 := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,trace_blocks]
    simp only [D,bd_right,zero,Matrix.zero_mul,Matrix.trace_zero,Finset.sum_const_zero,Complex.zero_re]
  have out : reflect X=A-D := by
    apply by_blocks
    intro i j
    by_cases h : i=j
    · subst j; simp [block_sub,zero,reflect,D,bd]
    · simp [A,block_sub,D,bd,reflect,h]
  let slot (k : Fin n) : J := ⟨k.val,lt_of_lt_of_le k.isLt hn⟩
  have inj : Function.Injective slot := fun _ _ h => Fin.ext (congrArg (fun p : J => p.val) h)
  let P (i : J) : Blocks n ι :=
    Matrix.diagonal fun k => if slot k.1=i then (1:ℂ) else 0
  have hp (i : J) : (P i)ᴴ=P i := by
    ext x y
    by_cases h : x=y
    · subst y
      by_cases k : slot x.1=i <;> simp [P,k]
    · simp [P,h,Ne.symm h]
  have pp (i : J) : P i*P i=P i := by
    ext x y
    by_cases h : x=y
    · subst y
      by_cases k : slot x.1=i <;> simp [P,k]
    · simp [P,h]
  have total : ∑ i, P i = 1 := by
    ext x y
    by_cases h : x=y
    · subst y; simp [Matrix.sum_apply,P]
    · simp [Matrix.sum_apply,P,h]
  have pd (i : J) : D*P i=P i*D := by
    ext ⟨j,x⟩ ⟨k,y⟩
    by_cases jk : j=k
    · subst k
      rw [show P i=Matrix.diagonal (fun k : Fin n × ι => if slot k.1=i then (1:ℂ) else 0) by rfl,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm]
    · simp [D,bd,assemble,P,Matrix.mul_diagonal,Matrix.diagonal_mul,jk]
  have hollow (i : J) : P i*A*P i=0 := by
    ext ⟨j,x⟩ ⟨k,y⟩
    simp only [P,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.zero_apply]
    by_cases a : slot j=i
    · by_cases d : slot k=i
      · have jk := inj (a.trans d.symm)
        subst k
        have v : A (j,x) (j,y) = 0 := congrArg (fun Z : M ι => Z x y) (zero j)
        simp only [v,mul_zero,zero_mul]
      · simp [d]
    · simp [a]
  have diag (i : J) : (alpha:ℂ) • (P i*aux A D*P i) = D*P i := by
    have e : P i*D*P i=D*P i := by rw [← pd,Matrix.mul_assoc,pp]
    rw [aux,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.smul_mul,hollow,smul_zero,sub_zero,e,smul_smul,← Complex.ofReal_mul,
      inv,Complex.ofReal_one,one_smul]
  have z := obstruction (aux A D) D (aux_adj A D ha hd) hd P hp pp total pd
    alpha scale_bounds.1 scale_bounds.2 diag
  have w := conclude A D ha hd tr z
  rw [← out,show A+D=X by unfold A; abel] at w
  exact w

/-- All complex inputs, including singular matrices, at all block sizes. -/
theorem matrix_gap (hn : n ≤ 11) (X : Blocks n ι) :
    moment (reflect X) ≤ (3+2*Real.sqrt 2-1/100000000)*moment X := by
  have h := hermitian_gap hn (liftHerm X) (lift_adj X)
  rw [← lift_reflect,lift_moment,lift_moment] at h
  linarith only [h]

theorem level_gap (hn : n ≤ 11) (m : ℕ) :
    levelNorm n m ^ 4 ≤ 3+2*Real.sqrt 2-1/100000000 := by
  let d := 3+2*Real.sqrt 2-1/100000000
  have hd : 0 ≤ d := by unfold d; linarith [Real.sqrt_nonneg (2:ℝ)]
  let q := Real.sqrt (Real.sqrt d)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have q4 : q^4=d := by
    unfold q
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hd]
  have bound : levelNorm n m ≤ q := by
    unfold levelNorm
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨X,rfl⟩
    change norm4 (reflect X) / norm4 X ≤ q
    rcases (show 0 ≤ norm4 X from Real.sqrt_nonneg _).eq_or_lt with hz | hp
    · rw [← hz,div_zero]; exact hq
    apply (div_le_iff₀ hp).2
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (mul_nonneg hq hp.le)
    rw [mul_pow,q4,norm4_pow_four,norm4_pow_four]
    exact matrix_gap hn X
  have nn : 0 ≤ levelNorm n m := (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans
    ((level_spec n m).2 0)
  exact (pow_le_pow_left₀ nn bound 4).trans_eq q4

theorem dual_gap (hn : n ≤ 11) (m : ℕ) :
    level43 n m ^ 4 ≤ 3+2*Real.sqrt 2-1/100000000 := by
  rw [level_duality]
  exact level_gap hn m

def supremum (f : ℕ → ℝ) := sSup {v : ℝ | ∃ m : ℕ, 0 < m ∧ v = f m}

theorem supremum_gap (hn : n ≤ 11) :
    supremum (levelNorm n) ^ 4 ≤ 3+2*Real.sqrt 2-1/100000000 := by
  let d := 3+2*Real.sqrt 2-1/100000000
  have hd : 0 ≤ d := by unfold d; linarith [Real.sqrt_nonneg (2:ℝ)]
  let q := Real.sqrt (Real.sqrt d)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have q4 : q^4=d := by
    unfold q
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hd]
  let S := {v : ℝ | ∃ m : ℕ, 0 < m ∧ v = levelNorm n m}
  have one : levelNorm n 1 ∈ S := ⟨1,by decide,rfl⟩
  have cap : q ∈ upperBounds S := by
    rintro _ ⟨m,_,rfl⟩
    exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) hq ((level_gap hn m).trans_eq q4.symm)
  have lub := isLUB_csSup (show S.Nonempty from ⟨_,one⟩) (show BddAbove S from ⟨q,cap⟩)
  have nn : 0 ≤ levelNorm n 1 := (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans
    ((level_spec n 1).2 0)
  exact (pow_le_pow_left₀ (nn.trans (lub.1 one)) (lub.2 cap) 4).trans_eq q4

theorem separation (hn : n ≤ 11) :
    supremum (levelNorm n)^4 < 582842712/100000000 ∧
    582842712/100000000 < levelNorm 12 99 ^ 4 ∧
    supremum (level43 n)^4 < 582842712/100000000 ∧
    582842712/100000000 < level43 12 99 ^ 4 := by
  have low := (supremum_gap hn).trans_lt gap_threshold
  obtain ⟨X,_,h⟩ := witness_99
  have hi := pow_le_pow_left₀ (show 0 ≤ norm4 (reflect X) / norm4 X from
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ((level_spec 12 99).2 X) 4
  rw [div_pow,norm4_pow_four,norm4_pow_four] at hi
  rw [show level43 n=levelNorm n from funext (level_duality n),level_duality]
  exact ⟨low,h.trans_le hi,low,h.trans_le hi⟩

/-- The order threshold concerns the value of the supremum, independently
of whether a smaller supremum is attained. -/
theorem threshold (n : ℕ) :
    (supremum (levelNorm n) = Real.sqrt (1+Real.sqrt 2) ↔ 12 ≤ n) ∧
    (supremum (level43 n) = Real.sqrt (1+Real.sqrt 2) ↔ 12 ≤ n) := by
  rw [show level43 n=levelNorm n from funext (level_duality n),and_self]
  constructor
  · intro h
    by_contra! hlt
    have cap := supremum_gap (n := n) (by omega)
    rw [h,show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)] at cap
    nlinarith only [cap,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · intro hn
    let S := {v : ℝ | ∃ m : ℕ, 0 < m ∧ v = levelNorm n m}
    have ne : S.Nonempty := ⟨_,1,by decide,rfl⟩
    have goal : IsLUB S (Real.sqrt (1+Real.sqrt 2)) := (fixed_symbol hn).1
    have here := isLUB_csSup ne (show BddAbove S from ⟨_,goal.1⟩)
    exact le_antisymm (here.2 goal.1) (goal.2 here.1)

end LEMA.Schur.SchattenFour.Reflection.Twelve.Gap
