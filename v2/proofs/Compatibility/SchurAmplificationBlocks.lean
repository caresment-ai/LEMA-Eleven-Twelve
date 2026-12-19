import Compatibility.SchurBestUniform

open Matrix Filter Topology
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve

set_option maxHeartbeats 1400000

abbrev I := Fin 12
abbrev M (ι : Type) := Matrix ι ι ℂ
abbrev Blocks (n : ℕ) (ι : Type) := M (Fin n × ι)
abbrev B (ι : Type) := Blocks 12 ι

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {n : ℕ}

def block (X : Blocks n ι) (i j : Fin n) : M ι := Matrix.of fun a b => X (i,a) (j,b)
def assemble (x : Fin n → Fin n → M ι) : Blocks n ι := Matrix.of fun a b => x a.1 b.1 a.2 b.2

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem block_of (x : Fin n → Fin n → M ι) (i j : Fin n) :
    block (assemble x) i j = x i j := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem by_blocks {X Y : Blocks n ι} (h : ∀ i j, block X i j = block Y i j) : X=Y := by
  ext ⟨i,a⟩ ⟨j,b⟩
  exact congrArg (fun A : M ι => A a b) (h i j)

omit [DecidableEq ι] in
theorem block_mul (X Y : Blocks n ι) (i j : Fin n) :
    block (X*Y) i j = ∑ k, block X i k * block Y k j := by
  ext a b
  simp only [block, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]

omit [Fintype ι] [DecidableEq ι] in
theorem block_adj (X : Blocks n ι) (i j : Fin n) : block Xᴴ i j=(block X j i)ᴴ := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem block_add (X Y : Blocks n ι) (i j : Fin n) : block (X+Y) i j=block X i j+block Y i j := rfl
omit [Fintype ι] [DecidableEq ι] in
theorem block_sub (X Y : Blocks n ι) (i j : Fin n) : block (X-Y) i j=block X i j-block Y i j := rfl
omit [Fintype ι] [DecidableEq ι] in
theorem block_scale (z : ℂ) (X : Blocks n ι) (i j : Fin n) :
    block (z • X) i j=z • block X i j := rfl
omit [DecidableEq ι] in
theorem trace_blocks (X : Blocks n ι) : X.trace=∑ i, (block X i i).trace := by
  simp only [Matrix.trace, Matrix.diag, block, Matrix.of_apply, Fintype.sum_prod_type]

def bd (E : Fin n → M ι) := assemble fun i j => if i=j then E i else 0
theorem bd_left (E : Fin n → M ι) (X : Blocks n ι) (i j : Fin n) :
    block (bd E * X) i j=E i*block X i j := by
  simp [bd, block_mul, ite_mul]

theorem bd_right (X : Blocks n ι) (E : Fin n → M ι) (i j : Fin n) :
    block (X * bd E) i j=block X i j * E j := by
  simp [bd, block_mul, mul_ite]

omit [Fintype ι] [DecidableEq ι] in
theorem bd_adj (E : Fin n → M ι) :
    (bd E)ᴴ=bd fun i => (E i)ᴴ := by
  apply by_blocks
  intro i j
  by_cases h : i=j
  · subst j; simp [block_adj,bd]
  · simp [block_adj,bd,h,Ne.symm h]

/-- Reflection of all diagonal blocks at an arbitrary finite level. -/
def reflect (X : Blocks n ι) := assemble fun i j => if i=j then -block X i j else block X i j

/-- A sum of projections which is scalar on its support. The ambient complement
is allowed to be nonzero, avoiding any choice of bases in the recursion. -/
structure Family (a : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  e : I → M ι
  adj : ∀ i, (e i)ᴴ=e i
  sq : ∀ i, e i*e i=e i
  total : ∀ i, e i*(∑ j,e j)=(a:ℂ) • e i
  pos : 0 < (∑ j,(e j).trace).re

def seed : Family 12 (Fin 1) where
  e := fun _ => 1
  adj := by simp
  sq := by simp
  total := by
    intro i
    simp [I, ← Nat.cast_smul_eq_nsmul ℂ]
  pos := by norm_num [I, Matrix.trace, Matrix.diag]

variable {a : ℝ} (f : Family a ι)

def proj : B ι := assemble fun i j => ((a⁻¹:ℝ):ℂ) • (f.e i * f.e j)
def rest : B ι := bd f.e - proj f

theorem proj_adj : (proj f)ᴴ=proj f := by
  apply by_blocks; intro i j
  simp [block_adj,proj,Matrix.conjTranspose_mul,f.adj]

theorem bd_proj : bd f.e * proj f=proj f := by
  apply by_blocks; intro i j
  rw [bd_left]
  simp only [proj,block_of,Matrix.mul_smul,← Matrix.mul_assoc,f.sq]

theorem proj_bd : proj f * bd f.e=proj f := by
  apply by_blocks; intro i j
  rw [bd_right]
  simp only [proj,block_of,Matrix.smul_mul,Matrix.mul_assoc,f.sq]

theorem bd_sq : bd f.e * bd f.e=bd f.e := by
  apply by_blocks; intro i j
  rw [bd_left]; by_cases h : i=j <;> simp [bd,h,f.sq]

theorem proj_sq (ha : 1<a) : proj f * proj f=proj f := by
  apply by_blocks; intro i j
  rw [block_mul]
  have term (k : I) : (f.e i * f.e k)*(f.e k*f.e j)=(f.e i*f.e k)*f.e j := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (f.e k),f.sq,Matrix.mul_assoc]
  simp only [proj,block_of,Matrix.smul_mul,Matrix.mul_smul,term,← Finset.smul_sum,
    ← Finset.sum_mul,← Finset.mul_sum,f.total]
  have u : ((a⁻¹:ℝ):ℂ)*(a:ℂ)=1 := by
    rw [← Complex.ofReal_mul,inv_mul_cancel₀ (show a≠0 by linarith),Complex.ofReal_one]
  rw [smul_smul _ (a:ℂ),u,one_smul]

theorem rest_adj : (rest f)ᴴ=rest f := by
  rw [rest, Matrix.conjTranspose_sub,bd_adj,proj_adj]; simp only [f.adj]

theorem rest_sq (ha : 1<a) : rest f * rest f=rest f := by
  rw [rest,sub_mul,mul_sub,mul_sub,bd_sq,bd_proj,proj_bd,proj_sq f ha,sub_self,sub_zero]

theorem rest_bd : rest f * bd f.e=rest f := by
  rw [rest,sub_mul,bd_sq,proj_bd]

theorem tr_proj : (proj f).trace=((a⁻¹:ℝ):ℂ) * (bd f.e).trace := by
  rw [trace_blocks,trace_blocks,Finset.mul_sum]
  simp [proj,bd,f.sq, Matrix.trace_smul]

theorem tr_pos : 0 < (bd f.e).trace.re := by
  rw [trace_blocks]; simpa [bd] using f.pos

/-- The part of Q² supported at the intermediate block k. -/
def piece (k : I) := assemble fun i j => block (rest f) i k * block (rest f) k j

theorem piece_left (ha : 1<a) (k : I) : piece f k * rest f=piece f k := by
  apply by_blocks; intro i j
  rw [block_mul]
  simp only [piece,block_of,Matrix.mul_assoc,← Finset.mul_sum,← block_mul,rest_sq f ha]

theorem piece_adj (k : I) : (piece f k)ᴴ=piece f k := by
  apply by_blocks; intro i j
  rw [block_adj]
  simp only [piece,block_of,Matrix.conjTranspose_mul,← block_adj,rest_adj]

theorem piece_right (ha : 1<a) (k : I) : rest f * piece f k=piece f k := by
  have h := congrArg Matrix.conjTranspose (piece_left f ha k)
  simpa only [Matrix.conjTranspose_mul,rest_adj,piece_adj] using h

theorem piece_sq (ha : 1<a) (k : I) :
    piece f k * piece f k=(((1-a⁻¹:ℝ)):ℂ) • piece f k := by
  apply by_blocks; intro i j
  have step : block (rest f) i k * f.e k = block (rest f) i k := by
    rw [← bd_right,rest_bd]
  have diag : block (rest f) k k=((1-a⁻¹:ℝ):ℂ) • f.e k := by
    simp [rest,block_sub,bd,proj,f.sq,sub_smul]
  rw [block_mul,block_scale]
  simp only [piece,block_of,Matrix.mul_assoc,← Finset.mul_sum]
  rw [show (∑ l,block (rest f) k l*(block (rest f) l k * block (rest f) k j)) =
      block (rest f) k k * block (rest f) k j by
        simp only [← Matrix.mul_assoc,← Finset.sum_mul,← block_mul,rest_sq f ha]]
  rw [diag, ← Matrix.mul_assoc, Matrix.mul_smul,step,Matrix.smul_mul]

theorem pieces (ha : 1<a) : ∑ k, piece f k = rest f := by
  apply by_blocks; intro i j
  have h := block_mul (rest f) (rest f) i j
  rw [rest_sq f ha] at h
  rw [h]; ext x y
  simp only [block,piece,assemble,Matrix.of_apply,Matrix.sum_apply]

def nextA (a : ℝ) := 12 - (1-a⁻¹)⁻¹
def newE (k : I) := rest f - (((1-a⁻¹)⁻¹:ℝ):ℂ) • piece f k

theorem new_sum (ha : 1<a) : ∑ k, newE f k = (nextA a:ℂ) • rest f := by
  simp only [newE,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    ← Finset.smul_sum,pieces f ha,nextA,Complex.ofReal_sub,sub_smul]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  norm_num [I]

theorem new_sq (ha : 1<a) (k : I) : newE f k * newE f k = newE f k := by
  have ne : 0 < 1-a⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  have h : (((1-a⁻¹)⁻¹:ℝ):ℂ)*((1-a⁻¹:ℝ):ℂ)=1 := by
    rw [← Complex.ofReal_mul,inv_mul_cancel₀ ne.ne',Complex.ofReal_one]
  rw [newE,sub_mul,mul_sub,mul_sub,rest_sq f ha,Matrix.mul_smul,piece_right f ha,
    Matrix.smul_mul,piece_left f ha,Matrix.smul_mul,Matrix.mul_smul,piece_sq f ha,
    smul_smul _ ((1-a⁻¹:ℝ):ℂ),h,one_smul,sub_self,sub_zero]

/-- Iteration by taking the complement in the dilation and then complementing
each of the new projections on that support. -/
def iterate (ha : 1<a) (hb : 0<nextA a) : Family (nextA a) (I × ι) where
  e := newE f
  adj := by intro k; simp [newE,rest_adj,piece_adj]
  sq := new_sq f ha
  total := by
    intro i
    rw [new_sum f ha,Matrix.mul_smul]
    unfold newE
    rw [sub_mul,rest_sq f ha,Matrix.smul_mul,piece_left f ha]
  pos := by
    rw [← Matrix.trace_sum,new_sum f ha,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
    apply mul_pos hb
    rw [rest,Matrix.trace_sub,tr_proj,Complex.sub_re,Complex.re_ofReal_mul]
    exact sub_pos.mpr (mul_lt_of_lt_one_left (tr_pos f) (inv_lt_one_of_one_lt₀ ha))

end LEMA.Schur.SchattenFour.Reflection.Twelve
