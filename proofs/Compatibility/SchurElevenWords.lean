import Compatibility.SchurGap

/-! A trace polynomial in six cyclic words. The off-diagonal variable
is scaled by sqrt(10) relative to the manuscript, removing radicals.
Only cyclic rotations of a word are identified. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Exact
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap

set_option maxHeartbeats 3200000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def trR (X : M ι) := X.trace.re

structure Words (A Y D : M ι) : Prop where
  a : Aᴴ=A
  y : Yᴴ=Y
  d : Dᴴ=D
  cubic : trR (A*(Y*(Y*Y)))=0
  aa : trR (D*(A*A))=trR (D*D)
  yy : trR (D*(Y*Y))=trR (A*(A*(Y*Y)))
  ay : trR (D*(A*Y))=0
  ya : trR (D*(Y*A))=0

def quad (A Y D : M ι) (x y z w d : ℝ) :=
  (x:ℂ) • (A*A)+(y:ℂ) • (Y*Y)+(z:ℂ) • (A*Y)+(w:ℂ) • (Y*A)+(d:ℂ) • D

def evalQ (A Y D : M ι) (x y z w d : ℝ) : ℝ :=
  x^2*trR (A*(A*(A*A)))+y^2*trR (Y*(Y*(Y*Y)))+
  (d^2+2*x*d)*trR (D*D)+(2*x*y+z^2+w^2+2*y*d)*trR (A*(A*(Y*Y)))+
  2*z*w*trR (A*(Y*(A*Y)))+2*x*(z+w)*trR (A*(A*(A*Y)))

omit [DecidableEq ι] in
theorem evaluate (A Y D : M ι) (h : Words A Y D) (x y z w d : ℝ) :
    sqN (quad A Y D x y z w d) = evalQ A Y D x y z w d := by
  have cycle (W X V Z : M ι) :
      (W*(X*(V*Z))).trace = (X*(V*(Z*W))).trace := by
    rw [Matrix.trace_mul_comm W (X*(V*Z))]
    simp only [Matrix.mul_assoc]
  have c1 := cycle Y A A A
  have c2 := cycle Y A A Y
  have c3 := cycle Y A Y A
  have c4 := cycle Y A Y Y
  have c5 := (cycle A Y A A).trans c1
  have c6 := (cycle Y Y A A).trans c2
  have c7 := (cycle Y Y A Y).trans c4
  have c8 := (cycle A A Y A).trans c5
  have c9 := (cycle A Y Y A).trans c6
  have c10 := (cycle Y Y Y A).trans c7
  have last (X Z : M ι) : (X*(Z*D)).trace=(D*(X*Z)).trace := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm _ D]
  have hc := h.cubic
  have ha := h.aa
  have hy := h.yy
  have h1 := h.ay
  have h2 := h.ya
  unfold trR at hc ha hy h1 h2
  simp only [sqN,pairing,quad,evalQ,trR,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul,h.a,h.y,h.d,Complex.star_def,Complex.conj_ofReal,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,
    Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul,Complex.add_re]
  simp only [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,last,hc,ha,hy,h1,h2]
  ring

def trial (A Y : M ι) (q : ℝ) := A+(q:ℂ) • Y
def high (A Y : M ι) := Y+((10:ℝ):ℂ) • A
def retained (Y D : M ι) := Y*Y+((100:ℝ):ℂ) • D

theorem trial_moment (A Y D : M ι) (h : Words A Y D) (q : ℝ) :
    moment (trial A Y q) = evalQ A Y D 1 (q*q) q q 0 := by
  have adj : (trial A Y q)ᴴ=trial A Y q := by
    simp only [trial,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
      Complex.star_def,Complex.conj_ofReal,h.a,h.y]
  have sq : trial A Y q * trial A Y q=quad A Y D 1 (q*q) q q 0 := by
    simp only [trial,quad,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
      Matrix.mul_smul,smul_add,smul_smul,Complex.ofReal_one,Complex.ofReal_zero,
      Complex.ofReal_mul,one_smul,zero_smul]
    abel
  rw [← evaluate A Y D h,← sq,sqN,pairing,Matrix.conjTranspose_mul,adj,moment,adj,pow_two]

omit [DecidableEq ι] in
theorem trace_data (A Y D : M ι) (h : Words A Y D) :
    sqN (high A Y*high A Y) = evalQ A Y D 100 1 10 10 0 ∧
    sqN (retained Y D) = evalQ A Y D 0 1 0 0 100 ∧
    sqN (high A Y*high A Y-((11:ℝ):ℂ) • (high A Y*Y))=evalQ A Y D 100 (-10) (-100) 10 0 ∧
    sqN (retained Y D-((11:ℝ):ℂ) • (Y*Y))=evalQ A Y D 0 (-10) 0 0 100 := by
  have e1 : high A Y*high A Y=quad A Y D 100 1 10 10 0 := by
    ext i j
    simp only [high,quad,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.add_apply,Matrix.smul_apply,Complex.ofReal_ofNat,Complex.ofReal_one,
      Complex.ofReal_zero,smul_eq_mul]
    ring
  have e2 : retained Y D=quad A Y D 0 1 0 0 100 := by
    simp [retained,quad]
  have e3 : high A Y*high A Y-((11:ℝ):ℂ) • (high A Y*Y)=
      quad A Y D 100 (-10) (-100) 10 0 := by
    rw [e1]
    ext i j
    simp only [high,quad,Matrix.add_mul,Matrix.smul_mul,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,Complex.ofReal_neg,Complex.ofReal_ofNat,Complex.ofReal_one,
      Complex.ofReal_zero,smul_eq_mul]
    ring
  have e4 : retained Y D-((11:ℝ):ℂ) • (Y*Y)=quad A Y D 0 (-10) 0 0 100 := by
    ext i j
    simp only [retained,quad,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Complex.ofReal_neg,Complex.ofReal_ofNat,Complex.ofReal_zero,smul_eq_mul]
    ring
  exact ⟨by rw [e1,evaluate _ _ _ h],by rw [e2,evaluate _ _ _ h],
    by rw [e3,evaluate _ _ _ h],by rw [e4,evaluate _ _ _ h]⟩

def zed (A Y D : M ι) := evalQ A Y D 0 (-1) 0 0 10
def offErr (A Y D : M ι) := evalQ A Y D 10 0 (-9/2) (-9/2) (-10)
def commErr (A Y D : M ι) := 10*evalQ A Y D 0 0 (-1) 1 0
def rem11 (A D : M ι) := 910*trR (D*D)-100*trR (A*(A*(A*A)))

theorem nonnegative (A Y D : M ι) (h : Words A Y D) :
    0 ≤ zed A Y D ∧ 0 ≤ offErr A Y D ∧ 0 ≤ commErr A Y D := by
  unfold zed offErr commErr
  rw [← evaluate _ _ _ h,← evaluate _ _ _ h,← evaluate _ _ _ h]
  exact ⟨sq_nn _,sq_nn _,mul_nonneg (by norm_num) (sq_nn _)⟩

omit [DecidableEq ι] in
theorem variance_identity (A Y D : M ι) (h : Words A Y D) :
    121*sqN (retained Y D)-11*sqN (high A Y*high A Y) =
      11*(1100/9*rem11 A D+10*zed A Y D+200/9*offErr A Y D+55*commErr A Y D) ∧
    sqN (retained Y D-((11:ℝ):ℂ) • (Y*Y)) = 100*zed A Y D ∧
    sqN (high A Y*high A Y-((11:ℝ):ℂ) • (high A Y*Y)) =
      100*(zed A Y D+offErr A Y D+121/40*commErr A Y D) := by
  obtain ⟨h1,h2,h3,h4⟩ := trace_data A Y D h
  rw [h1,h2,h3,h4]
  unfold zed offErr commErr rem11 evalQ
  exact ⟨by ring,by ring,by ring⟩

end LEMA.Schur.SchattenFour.Reflection.Twelve.Exact
