import Compatibility.SchurTransition

open Matrix
open scoped Matrix BigOperators ComplexConjugate
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection
open LEMA.Schur.SchattenFour.Reflection.Twelve
noncomputable section
namespace LEMA.EditionTwo
set_option maxHeartbeats 3200000

open Exact

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- At the exact rank the columns may be chosen isometric. -/
theorem projectionBasis (E : M ι) (he : Eᴴ=E) (hs : E*E=E)
    (m : ℕ) (hm : E.trace.re = (m : ℝ)) :
    ∃ V : Matrix ι (Fin m) ℂ, V * Vᴴ = E ∧ Vᴴ * V = 1 := by
  classical
  have herm : E.IsHermitian := he
  let U : M ι := herm.eigenvectorUnitary
  let b := herm.eigenvalues
  let D := Matrix.diagonal (fun i => (b i:ℂ))
  have fact : E = U * D * Uᴴ := by
    have h := herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have diag : Uᴴ * E * U = D := by
    rw [fact, Matrix.mul_assoc U D, ← Matrix.mul_assoc Uᴴ U,hu,one_mul,Matrix.mul_assoc,hu,mul_one]
  have dd : D*D=D := by
    have rr : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
    rw [← diag]
    simp only [Matrix.mul_assoc,show U*(Uᴴ*(E*U))=E*U by rw [← Matrix.mul_assoc,rr,one_mul],
      show E*(E*U)=E*U by rw [← Matrix.mul_assoc,hs]]
  have roots (i : ι) : b i=0 ∨ b i=1 := by
    have z := congrArg (fun A : M ι => A i i) dd
    have z' : (b i:ℂ) * (b i:ℂ) = b i := by
      simpa only [D,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_eq] using z
    have zz : b i * b i = b i := by exact_mod_cast z'
    exact (mul_eq_zero.mp (show b i * (b i-1) = 0 by linarith)).imp_right sub_eq_zero.mp
  have count : (Fintype.card {i // b i=1} : ℝ) = E.trace.re := by
    have tr : ∑ i,b i = E.trace.re := by
      simpa [b] using (congrArg Complex.re herm.trace_eq_sum_eigenvalues).symm
    rw [← tr,Fintype.card_subtype]
    have each (i : ι) : b i = if b i=1 then 1 else 0 := by
      rcases roots i with h|h <;> simp [h]
    rw [Finset.sum_congr rfl (fun i _ => each i)]
    simp
  have card : Fintype.card {i // b i=1} = Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact_mod_cast count.trans hm
  let g := Fintype.equivOfCardEq card
  let R : Matrix ι (Fin m) ℂ := Matrix.of fun i j =>
    if h : b i=1 then (if g ⟨i,h⟩ = j then 1 else 0) else 0
  have rd : R * Rᴴ = D := by
    ext i j
    by_cases h : i=j
    · subst j
      rcases roots i with hi|hi <;>
        simp [R,D,Matrix.mul_apply,Matrix.conjTranspose_apply,hi]
    · by_cases hi : b i=1
      · by_cases hj : b j=1
        · have ne : g ⟨i,hi⟩ ≠ g ⟨j,hj⟩ := fun eq => h (congrArg Subtype.val (g.injective eq))
          simp [R,D,Matrix.mul_apply,Matrix.conjTranspose_apply,h,hi,hj,ne]
        · simp [R,D,Matrix.mul_apply,Matrix.conjTranspose_apply,h,hj]
      · simp [R,D,Matrix.mul_apply,h,hi]
  have entry (i : ι) (j : Fin m) :
      R i j = if i=(g.symm j).val then 1 else 0 := by
    by_cases h : i=(g.symm j).val
    · subst i
      simp [R,(g.symm j).property]
    · by_cases hi : b i=1
      · have hn : g ⟨i,hi⟩ ≠ j := by
          intro e
          apply h
          rw [← e,g.symm_apply_apply]
        simp [R,h,hi,hn]
      · simp [R,h,hi]
  have rr : Rᴴ * R = 1 := by
    ext i j
    have ij : ((g.symm j).val = (g.symm i).val) ↔ i=j := by
      exact ⟨fun e => g.symm.injective (Subtype.ext e.symm), fun e => by rw [e]⟩
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,entry,ij,Matrix.one_apply]
  refine ⟨U*R,?_,?_⟩
  · rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U R,rd,← fact]
  · rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,rr]

private def columns {m : ℕ} (V : I → Matrix ι (Fin m) ℂ) :
    Matrix (I × ι) (I × Fin m) ℂ :=
  Matrix.of fun p q => if p.1=q.1 then V p.1 p.2 q.2 else 0

omit [Fintype ι] [DecidableEq ι] in
private theorem columns_bd {m : ℕ} (V : I → Matrix ι (Fin m) ℂ) :
    columns V * (columns V)ᴴ = bd (fun i => V i * (V i)ᴴ) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i=j
  · subst j
    simp [columns,bd,assemble,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
      ite_mul]
  · simp [columns,bd,assemble,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
      h,Ne.symm h,ite_mul]

omit [DecidableEq ι] in
private theorem compress_cell {m : ℕ} (V : I → Matrix ι (Fin m) ℂ)
    (X : B ι) (i j : I) :
    block ((columns V)ᴴ * X * columns V) i j = (V i)ᴴ * block X i j * V j := by
  have starIf (p : Prop) [Decidable p] (z : ℂ) :
      conj (if p then z else 0) = if p then conj z else 0 := by
    by_cases h : p <;> simp [h]
  ext a b
  simp [columns,block,starIf,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
    ite_mul,mul_ite]


/-- The projections and their common block support in the 60-dimensional space. -/
structure FiveFrame where
  D : B (Fin 5)
  P : B (Fin 5)
  ds : Dᴴ = D
  ps : Pᴴ = P
  dd : D*D = D
  pp : P*P = P
  dp : D*P = P
  pd : P*D = P
  td : D.trace.re = 54
  tp : P.trace.re = 5
  off : ∀ i j, i ≠ j → block D i j = 0
  avg : ∀ i, block P i i = (5/54:ℂ) • block D i i
  last : block D 11 11 = 1

theorem concreteFive : Nonempty FiveFrame := by
  have ha : 1 < nextA 6 := by norm_num [nextA]
  let g := iterate six (by norm_num) (by linarith only [ha])
  have ranks (i : I) : (g.e i).trace.re ≤ (↑(5:ℕ):ℝ) := by
    rw [Nat.cast_ofNat]
    exact five_ranks i
  have ht : (bd six.e).trace.re = 6 := by
    rw [trace_blocks]
    simpa [bd,six] using half_trace
  have qt : (rest six).trace.re=5 := by
    rw [rest,Matrix.trace_sub,tr_proj,Complex.sub_re,Complex.re_ofReal_mul,ht]
    norm_num
  have hlast : (g.e 11).trace.re=5 := by
    change (newE six 11).trace.re=5
    rw [newE,Matrix.trace_sub,Matrix.trace_smul,piece_trace six (by norm_num),smul_eq_mul,
      Complex.sub_re,qt,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    norm_num [six,halfSeed]
  have fac (i : I) : ∃ T : Matrix (I × Fin 1) (Fin 5) ℂ,
      T * Tᴴ = g.e i ∧ (i=11 → Tᴴ * T = 1) := by
    by_cases h : i=11
    · subst i
      obtain ⟨T,ht1,ht2⟩ := projectionBasis (g.e 11) (g.adj 11) (g.sq 11) 5
        (by simpa using hlast)
      exact ⟨T,ht1,fun _ => ht2⟩
    obtain ⟨T,t⟩ := projection_columns (g.e i) (g.adj i) (g.sq i) 5 (ranks i)
    exact ⟨T,t,fun w => (h w).elim⟩
  let V := fun i => Classical.choose (fac i)
  have hv (i : I) : V i * (V i)ᴴ = g.e i := (Classical.choose_spec (fac i)).1
  have eq : (V 11)ᴴ * V 11 = 1 := (Classical.choose_spec (fac 11)).2 rfl
  let W := columns V
  have hw : W * Wᴴ = bd g.e := by rw [show W=columns V from rfl,columns_bd,funext hv]
  let c := fun A : B (I × Fin 1) => Wᴴ * A * W
  have mul (A C : B (I × Fin 1)) (h : bd g.e * C = C) :
      c A * c C = c (A*C) := by
    simp only [c,Matrix.mul_assoc,show W*(Wᴴ*(C*W))=C*W by
      rw [← Matrix.mul_assoc,hw,← Matrix.mul_assoc,h]]
  have tr (A : B (I × Fin 1)) (h : bd g.e * A = A) :
      (c A).trace=A.trace := by
    unfold c
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hw,h]
  have tot : (bd g.e).trace.re=54 := by
    rw [trace_blocks]
    simp only [bd,block_of,if_true]
    rw [← Matrix.trace_sum]
    change (∑ i, newE six i).trace.re=54
    rw [new_sum six (by norm_num),Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul,qt]
    norm_num [nextA]
  have Dherm : (bd g.e)ᴴ=bd g.e := by rw [bd_adj,funext g.adj]
  refine ⟨⟨c (bd g.e), c (proj g),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simp only [c,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Dherm,Matrix.mul_assoc]
  · simp only [c,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,proj_adj,Matrix.mul_assoc]
  · rw [mul _ _ (bd_sq g),bd_sq]
  · rw [mul _ _ (bd_proj g),proj_sq g ha]
  · rw [mul _ _ (bd_proj g),bd_proj]
  · rw [mul _ _ (bd_sq g),proj_bd]
  · rw [tr _ (bd_sq g),tot]
  · rw [tr _ (bd_proj g),tr_proj,Complex.re_ofReal_mul,tot]
    norm_num [nextA]
  · intro i j h
    simp [c,W,compress_cell,bd,h]
  · intro i
    simp only [c,W,compress_cell,proj,bd,block_of,if_true,g.sq,Matrix.mul_smul,Matrix.smul_mul]
    norm_num [nextA]
  · simp only [c,W,compress_cell,bd,block_of,if_true,← hv,← Matrix.mul_assoc,eq,Matrix.one_mul]

/-- The lower obstruction uses the dimension of the domain of the isometries. -/
theorem smallSupport {m r : ℕ} (hm : m ≤ 4)
    (V W : Matrix (I × Fin m) (Fin r) ℂ) (hv : Vᴴ*V=1) (hw : Wᴴ*W=1)
    (Y : M (Fin r)) (z : ℂ)
    (diag : ∀ i, block (V*Y*Wᴴ) i i=z • block (V*Wᴴ) i i)
    (off : ∀ i j, i ≠ j → block (V*Wᴴ) i j=0) :
    moment (reflect (V*Y*Wᴴ)) ≤ ratio*moment (V*Y*Wᴴ) := by
  have h := (Matrix.rank_mul_le_right Vᴴ V).trans (Matrix.rank_le_card_height V)
  rw [hv,Matrix.rank_one] at h
  apply Small.block_support V W hv hw _ Y z diag off
  refine h.trans ?_
  simp only [Fintype.card_prod,Fintype.card_fin,I]
  omega

end LEMA.EditionTwo

#print axioms LEMA.EditionTwo.projectionBasis
#print axioms LEMA.EditionTwo.concreteFive
#print axioms LEMA.EditionTwo.smallSupport
