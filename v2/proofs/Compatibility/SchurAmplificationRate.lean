import Compatibility.SchurAmplificationDual

/-! Realization of the quantitative estimate in actual finite matrix levels. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve

set_option maxHeartbeats 2400000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A projection of trace at most m can be factored through exactly m columns.
The extra columns may be zero. -/
theorem projection_columns (E : M ι) (he : Eᴴ=E) (hs : E*E=E)
    (m : ℕ) (hm : E.trace.re ≤ (m : ℝ)) :
    ∃ V : Matrix ι (Fin m) ℂ, V * Vᴴ = E := by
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
  have card : Fintype.card {i // b i=1} ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact_mod_cast count.trans_le hm
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le card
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
  refine ⟨U*R,?_⟩
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U R,rd,← fact]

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

omit [DecidableEq ι] in
private theorem compress_sign {m : ℕ} (V : I → Matrix ι (Fin m) ℂ) (X : B ι) :
    reflect ((columns V)ᴴ * X * columns V) = (columns V)ᴴ * reflect X * columns V := by
  apply by_blocks
  intro i j
  by_cases h : i=j <;> simp [reflect,compress_cell,h]

private theorem compress_moment {m : ℕ} (W : Matrix (I × ι) (I × Fin m) ℂ)
    (X : B ι) (hl : (W*Wᴴ)*X=X) (hr : X*(W*Wᴴ)=X) :
    moment (Wᴴ * X * W) = moment X := by
  have hx : (W*Wᴴ)*Xᴴ=Xᴴ := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hr
  have squash (A C : B ι) (hc : (W*Wᴴ)*C=C) :
      (Wᴴ*A*W)*(Wᴴ*C*W)=Wᴴ*(A*C)*W := by
    simp only [Matrix.mul_assoc,show W*(Wᴴ*(C*W))=C*W by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hc]]
  have adj : (Wᴴ*X*W)ᴴ = Wᴴ*Xᴴ*W := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hh : (W*Wᴴ)*(Xᴴ*X)=Xᴴ*X := by rw [← Matrix.mul_assoc,hx]
  rw [moment,adj,squash _ _ hl,pow_two,squash _ _ hh,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,hh,moment,pow_two]

variable {a : ℝ} (f : Family a ι)

private theorem keep_witness {m : ℕ} (V : I → Matrix ι (Fin m) ℂ)
    (hv : ∀ i, V i * (V i)ᴴ = f.e i) (x y : ℝ) :
    moment ((columns V)ᴴ * witness f x y * columns V) = moment (witness f x y) := by
  apply compress_moment
  · rw [columns_bd,funext hv]
    have left : bd f.e * rest f = rest f := by rw [rest,mul_sub,bd_sq,bd_proj]
    rw [witness,mul_add,Matrix.mul_smul,Matrix.mul_smul,bd_proj,left]
  · rw [columns_bd,funext hv,witness,add_mul,Matrix.smul_mul,Matrix.smul_mul,proj_bd,rest_bd]

/-- No support or divisibility hypothesis on m beyond the individual traces. -/
theorem realize_law (ha : 1<a) {m : ℕ} (hm : ∀ i, (f.e i).trace.re ≤ m)
    (x y : ℝ) (hp : 0 < law a⁻¹ x y) :
    ∃ X : B (Fin m), 0 < moment X ∧
      moment (reflect X) / moment X = reflectedLaw a⁻¹ x y / law a⁻¹ x y := by
  have fac (i : I) := projection_columns (f.e i) (f.adj i) (f.sq i) m (hm i)
  let V := fun i => Classical.choose (fac i)
  have hv (i : I) : V i * (V i)ᴴ = f.e i := Classical.choose_spec (fac i)
  refine ⟨(columns V)ᴴ * witness f x y * columns V,?_,?_⟩
  · rw [keep_witness f V hv,witness_moment f ha]
    exact mul_pos (tr_pos f) hp
  · rw [compress_sign,witness_reflect,keep_witness f V hv,keep_witness f V hv,
      witness_moment f ha,witness_moment f ha,reflectedLaw]
    exact mul_div_mul_left _ _ (tr_pos f).ne'

theorem piece_trace (ha : 1<a) (k : I) :
    (piece f k).trace = ((1-a⁻¹:ℝ):ℂ) * (f.e k).trace := by
  have diag : block (rest f) k k = ((1-a⁻¹:ℝ):ℂ) • f.e k := by
    simp [rest,block_sub,bd,proj,f.sq,sub_smul]
  calc
    _ = (block (rest f * rest f) k k).trace := by
      rw [trace_blocks,block_mul,Matrix.trace_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [piece,block_of,Matrix.trace_mul_comm]
    _ = _ := by rw [rest_sq f ha,diag,Matrix.trace_smul,smul_eq_mul]

theorem rank_step (ha : 1<a) {r : ℝ} (ht : ∀ i, (f.e i).trace.re = r) (k : I) :
    (newE f k).trace.re = 11*r-12*r*a⁻¹ := by
  have tr : (bd f.e).trace.re = 12*r := by
    rw [trace_blocks]
    simp [bd,ht]
  have ne : 1-a⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)).ne'
  have restTr : (rest f).trace.re = 12*r-a⁻¹*(12*r) := by
    rw [rest, Matrix.trace_sub,tr_proj,Complex.sub_re,Complex.re_ofReal_mul,tr]
  rw [newE,Matrix.trace_sub,Matrix.trace_smul,piece_trace f ha,smul_eq_mul,
    Complex.sub_re,restTr,Complex.re_ofReal_mul,Complex.re_ofReal_mul,ht,← mul_assoc (1-a⁻¹)⁻¹ (1-a⁻¹) r,
    inv_mul_cancel₀ ne,one_mul]
  ring

private def DataAt (a r d : ℝ) : Prop :=
  target ≤ a ∧ a ≤ 12 ∧ 1 ≤ r ∧ 12*r*a⁻¹=d ∧
  (12*r)^2-12*(12*r)*d+12*d^2=12 ∧
  ∃ (τ : Type) (_ : Fintype τ) (_ : DecidableEq τ) (g : Family a τ),
    ∀ i, (g.e i).trace.re=r

private theorem next_data {a r d : ℝ} (h : DataAt a r d) :
    DataAt (nextA a) (11*r-d) (12*r-d) ∧ r+1 ≤ 11*r-d ∧ 11*r-d ≤ 10*r := by
  obtain ⟨ta,al,hr,hp,hi,τ,ft,de,g,ht⟩ := h
  have ha : 1<a := by linarith [target_spec.1]
  have low : (1:ℝ)/12 ≤ a⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by linarith) al
  have high : a⁻¹ < (1:ℝ)/10 := by
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [target_spec.1])
  have rp : 0 < 12*r := by linarith
  have dl : r ≤ d := by linarith only [hp,mul_le_mul_of_nonneg_left low rp.le]
  have dh : d ≤ 2*r := by linarith only [hr,hp,mul_lt_mul_of_pos_left high rp]
  have ne : 0 < 1-a⁻¹ := by linarith
  have tb := (step_bound ta).1
  have bp : 0<nextA a := by linarith [target_spec.1]
  refine ⟨⟨tb,?_,by linarith,?_,(rank_invariant r d).trans hi,?_⟩,by linarith,by linarith⟩
  · exact sub_le_self _ (inv_pos.mpr ne).le
  · have eq : (12*r-d) * nextA a = 12*(11*r-d) := by
      rw [nextA,mul_sub,show 12*r-d=12*r*(1-a⁻¹) by rw [← hp]; ring,
        mul_assoc (12*r) (1-a⁻¹) (1-a⁻¹)⁻¹,mul_inv_cancel₀ ne.ne']
      linarith only [hp]
    rw [← eq,mul_assoc,mul_inv_cancel₀ bp.ne',mul_one]
  · refine ⟨I × τ,inferInstance,inferInstance,iterate g ha bp,?_⟩
    intro i
    change (newE g i).trace.re = _
    rw [rank_step g ha ht,hp]

private theorem choose_data (m : ℕ) (hm : 1 ≤ m) :
    ∃ a r d : ℝ, DataAt a r d ∧ r ≤ (m : ℝ) ∧ (m : ℝ) < 10*r := by
  have aux (k : ℕ) (a r d : ℝ) (h : DataAt a r d)
      (lo : r ≤ (m:ℝ)) (hi : (m:ℝ) < r+(k:ℝ)) :
      ∃ b s e : ℝ, DataAt b s e ∧ s ≤ (m:ℝ) ∧ (m:ℝ)<10*s := by
    induction k generalizing a r d with
    | zero => norm_num at hi; linarith
    | succ k ih =>
      obtain ⟨step,grow,cap⟩ := next_data h
      by_cases endHere : (m:ℝ) < 10*r
      · exact ⟨a,r,d,h,lo,endHere⟩
      · push_cast at hi
        exact ih _ _ _ step (by linarith) (by linarith)
  have init : DataAt 12 1 1 := by
    refine ⟨target_spec.2.1.le,le_rfl,le_rfl,by norm_num,by norm_num,
      Fin 1,inferInstance,inferInstance,seed,?_⟩
    intro i
    norm_num [seed,Matrix.trace,Matrix.diag]
  exact aux m 12 1 1 init (by exact_mod_cast hm) (by linarith)

theorem level_witness (m : ℕ) (hm : 1 ≤ m) :
    ∃ X : B (Fin m), 0 < moment X ∧
      3+2*Real.sqrt 2 - moment (reflect X) / moment X < 250 / (m:ℝ)^4 := by
  obtain ⟨b,r,d,⟨tb,bl,hr,hp,hi,τ,ft,de,g,ht⟩,small,big⟩ := choose_data m hm
  have tp : 0<target := by linarith [target_spec.1]
  have bp : 1<b := by linarith [target_spec.1]
  have qlo : (1:ℝ)/12 ≤ b⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by linarith) bl
  have qhi : b⁻¹ ≤ target⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le tp tb
  have cap : target⁻¹ < (1:ℝ)/10 := by
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) target_spec.1
  have spec : 2*Real.sqrt 3*target⁻¹=Real.sqrt 3-Real.sqrt 2 := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have hu := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    rw [← div_eq_mul_inv,div_eq_iff tp.ne',target]
    linear_combination 2*Real.sqrt 3*hs - 2*Real.sqrt 2*hu
  obtain ⟨pos,rate⟩ := rate_of_ranks r d m b⁻¹ target⁻¹ (by linarith) (by exact_mod_cast (show 0<m by omega))
    big hp hi spec qlo qhi cap
  obtain ⟨X,hx,he⟩ := realize_law g bp (m := m) (fun i => (ht i).trans_le small)
    (1-Real.sqrt 2-Real.sqrt 3) (1-Real.sqrt 2+Real.sqrt 3) pos
  exact ⟨X,hx,by rw [he]; exact rate⟩

/-- Quantitative nonattainment for every symbol order from twelve and
every positive amplification size, with a bound on the fourth powers. -/
theorem quantitative_level {n m : ℕ} (hn : 12 ≤ n) (hm : 1 ≤ m) :
    0 < 3+2*Real.sqrt 2 - levelNorm n m ^ 4 ∧
      3+2*Real.sqrt 2 - levelNorm n m ^ 4 < 250 / (m:ℝ)^4 := by
  obtain ⟨X,_,h⟩ := level_witness m hm
  obtain ⟨Y,hy,hz⟩ := extend_symbol hn X
  have hx0 : 0 ≤ norm4 (reflect X) / norm4 X :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have cap := (level_spec n m).2 Y
  rw [hz,hy] at cap
  have nn := hx0.trans cap
  have top : (Real.sqrt (1+Real.sqrt 2))^4 = 3+2*Real.sqrt 2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have strict := pow_lt_pow_left₀ (level_spec n m).1 nn (by decide : (4:ℕ)≠0)
  rw [top] at strict
  have low := pow_le_pow_left₀ hx0 cap 4
  rw [div_pow,norm4_pow_four,norm4_pow_four] at low
  exact ⟨sub_pos.mpr strict, (sub_le_sub_left low _).trans_lt h⟩

theorem quantitative_dual {n m : ℕ} (hn : 12 ≤ n) (hm : 1 ≤ m) :
    0 < 3+2*Real.sqrt 2 - level43 n m ^ 4 ∧
      3+2*Real.sqrt 2 - level43 n m ^ 4 < 250 / (m:ℝ)^4 := by
  rw [level_duality]
  exact quantitative_level hn hm

/-! Numerical part of the uniform gap for eleven blocks.
The hypotheses below are the matrix estimates in the manuscript. -/

/-- Scalar comparison in the two different eigenbases of the rectangular estimate. -/
theorem rectangular_scalar (b t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (b*(b-t))^2 ≤ (b^2-t^2)^2 := by
  rw [show b^2-t^2=(b+t)*(b-t) by ring,mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb (by linarith : b ≤ b+t) 2)
    (sq_nonneg _)

/-- The simultaneous direct-sum bounds force a positive relative residual. -/
theorem eleven_obstruction (a e z : ℝ) (ha : 0<a) (hz : 0≤z)
    (lo : a^2/10-7*a*e ≤ z^2) (hi : z ≤ 11*a/100+10*e) : a<125*e := by
  by_contra! h
  have he' : e ≤ a/125 := by linarith
  have zz : z ≤ 19*a/100 := by linarith
  have zz' := pow_le_pow_left₀ hz zz 2
  nlinarith only [lo,zz',mul_le_mul_of_nonneg_left he' ha.le,pow_pos ha 2]

/-- End of the gap proof in fourth powers. F is the trace certificate,
x is the input moment and y the reflected moment. -/
theorem eleven_gap_of_estimates (a e z eps F x y : ℝ)
    (ha : 0<a) (hz : 0≤z)
    (lo : a^2/10-7*a*e ≤ z^2) (hi : z ≤ 11*a/100+10*e)
    (res : e ≤ 15*eps) (sq : 36*eps^2 ≤ F)
    (input : x ≤ 4096*(a+eps)^2) (pos : 0<x)
    (cert : 2*F=(Real.sqrt 2-1)*((3+2*Real.sqrt 2)*x-y)) :
    y/x < 3+2*Real.sqrt 2-1/100000000 := by
  have gap := eleven_obstruction a e z ha hz lo hi
  have ep : 0<eps := by linarith
  have sm : a+eps < 1876*eps := by linarith
  have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ a+eps) sm.le 2
  have ratio : x < 450000000*F := by
    linarith only [sq,input,h2,pow_pos ep 2]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have ss : 0 < Real.sqrt 2-1 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have ub : Real.sqrt 2-1 < 4/9 := by nlinarith
  apply (div_lt_iff₀ pos).2
  apply lt_of_mul_lt_mul_left _ ss.le
  linarith only [cert,ratio,mul_lt_mul_of_pos_right ub pos]

/-- A rational two-point witness in block size 99. Its fourth-power
ratio exceeds the threshold used for the eleven-block obstruction. -/
theorem witness_99 :
    ∃ X : B (Fin 99), 0 < moment X ∧
      582842712/100000000 < moment (reflect X) / moment X := by
  have init : DataAt 12 1 1 := by
    refine ⟨target_spec.2.1.le,le_rfl,le_rfl,by norm_num,by norm_num,
      Fin 1,inferInstance,inferInstance,seed,?_⟩
    intro i
    norm_num [seed,Matrix.trace,Matrix.diag]
  have first : DataAt (nextA 12) 10 11 := by
    have h := (next_data init).1
    rw [show (11:ℝ)*1-1=10 by norm_num,show (12:ℝ)*1-1=11 by norm_num] at h
    exact h
  have second : DataAt (nextA (nextA 12)) 99 109 := by
    have h := (next_data first).1
    rw [show (11:ℝ)*10-11=99 by norm_num,show (12:ℝ)*10-11=109 by norm_num] at h
    exact h
  obtain ⟨ht,_,_,hp,_,τ,ft,de,g,he⟩ := second
  have ha : 1 < nextA (nextA 12) := by linarith [target_spec.1]
  have q : (nextA (nextA 12))⁻¹ = 109/1188 := by linarith only [hp]
  have pos : 0 < law (nextA (nextA 12))⁻¹ (-614) 377 := by
    rw [q]
    norm_num [law]
  obtain ⟨X,hx,h⟩ := realize_law g ha (m := 99) (fun i => by rw [he]; norm_num)
    (-614) 377 pos
  refine ⟨X,hx,?_⟩
  rw [h,q]
  norm_num [reflectedLaw,mean,law]

theorem gap_threshold : 3+2*Real.sqrt 2 - 1/100000000 < 582842712/100000000 := by
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

end LEMA.Schur.SchattenFour.Reflection.Twelve
