import Compatibility.SchurMixingCharge

/-! Two possibly different means, coupled by an arbitrary rectangular
matrix. The fourth moment of the coupling gives a strict margin. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
open LEMA.Schur.SchattenFour.Reflection.Twelve.Small
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap hiding b c
open LEMA.Schur.SchattenFour.Reflection.Twelve.Exact

set_option maxHeartbeats 3200000

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def upper (A : M ι) (Z : Matrix ι κ ℂ) (B : M κ) := Matrix.fromBlocks A Z 0 B

omit [DecidableEq ι] [DecidableEq κ] in
theorem split_trace (A : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B : M κ) :
    (Matrix.fromBlocks A Z W B).trace = A.trace+B.trace := by
  simp [Matrix.trace,Matrix.diag,Fintype.sum_sum_type]

omit [DecidableEq ι] in
theorem gram_sq (Z : Matrix ι κ ℂ) : sqN (Zᴴ*Z)=moment Z := by
  rw [sqN,pairing,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,moment,pow_two]

theorem adj_four (Z : Matrix ι κ ℂ) : moment Zᴴ=moment Z := by
  rw [moment,moment,Matrix.conjTranspose_conjTranspose,pow_two,pow_two,
    Matrix.mul_assoc Z,Matrix.trace_mul_comm Z]
  simp only [Matrix.mul_assoc]

omit [DecidableEq κ] in
theorem diagonal_cost (A : M ι) (W : Matrix κ ι ℂ) :
    ((Wᴴ*W+Aᴴ*A)*(Wᴴ*W+Aᴴ*A)).trace.re =
      moment A+2*pairing (Wᴴ*W) (Aᴴ*A)+moment W := by
  have e := sq_plus (Aᴴ*A) (Wᴴ*W) 1
  rw [Complex.ofReal_one,one_smul,add_comm (Aᴴ*A),gram_sq,gram_sq] at e
  rw [sqN,pairing,Matrix.conjTranspose_add,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at e
  linarith only [e]

omit [DecidableEq ι] [DecidableEq κ] in
theorem corner_cost (A : M ι) (Z : Matrix ι κ ℂ) :
    ((Zᴴ*A)*(Aᴴ*Z)).trace.re=pairing (Z*Zᴴ) (A*Aᴴ) := by
  rw [← Matrix.mul_assoc (Zᴴ*A) Aᴴ Z,Matrix.trace_mul_comm _ Z,
    pairing,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem upper_moment (A : M ι) (Z : Matrix ι κ ℂ) (B : M κ) :
    moment (upper A Z B)=charge Aᴴ (Z*Zᴴ)+charge B (Zᴴ*Z)+moment Z/2 := by
  have g : (upper A Z B)ᴴ*upper A Z B =
      Matrix.fromBlocks (Aᴴ*A) (Aᴴ*Z) (Zᴴ*A) (Zᴴ*Z+Bᴴ*B) := by
    simp [upper,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
  have z : sqN (Z*Zᴴ)=moment Z := by
    simpa only [Matrix.conjTranspose_conjTranspose,adj_four] using gram_sq Zᴴ
  rw [moment,g,pow_two,Matrix.fromBlocks_multiply,split_trace,Matrix.trace_add,Matrix.trace_add,
    Complex.add_re,Complex.add_re,Complex.add_re,Matrix.trace_mul_comm (Aᴴ*Z) (Zᴴ*A),
    corner_cost A Z,diagonal_cost B Z,
    charge,charge,adj_four,Matrix.conjTranspose_conjTranspose,z,gram_sq]
  rw [show ((Aᴴ*A)*(Aᴴ*A)).trace.re=moment A by rw [moment,pow_two]]
  ring

/-- No smallness hypothesis on Z and no normality hypothesis on A or B. -/
theorem one_way (A : M ι) (Z : Matrix ι κ ℂ) (B : M κ)
    (hn : Fintype.card ι ≤ 53) (hm : Fintype.card κ ≤ 53)
    (p q : ℂ) (ha : A.trace=p*(Fintype.card ι:ℂ)) (hb : B.trace=q*(Fintype.card κ:ℂ)) :
    moment (upper (A-(2*p) • (1:M ι)) Z (B-(2*q) • (1:M κ))) +
      (ratio-1)*moment Z/2 ≤ ratio*moment (upper A Z B) := by
  have hc : (Aᴴ).trace=conj p*(Fintype.card ι:ℂ) := by
    rw [Matrix.trace_conjTranspose,ha]
    simp
  have left := trace_charge Aᴴ Zᴴ hn (conj p) hc
  rw [Matrix.conjTranspose_conjTranspose] at left
  have right := trace_charge B Z hm q hb
  have adj : (A-(2*p) • (1:M ι))ᴴ=Aᴴ-(2*conj p) • (1:M ι) := by
    simp
  rw [upper_moment,upper_moment,adj]
  linarith only [left,right]

variable {m : ℕ}

theorem reflect_sub (X : B (Fin m)) :
    reflect X=X-(2:ℂ) • bd (fun i => block X i i) := by
  apply by_blocks
  intro i j
  by_cases h : i=j
  · subst j
    simp only [reflect,bd,block_of,if_true,block_sub,block_scale]
    rw [two_smul]
    abel
  · simp [reflect,bd,block_sub,block_scale,h]

/-- Pull the two trace reflections back to the original twelve blocks.
The pinching and both trace identities are explicit hypotheses. -/
theorem mixed_blocks (A : M ι) (Z : Matrix ι κ ℂ) (B : M κ)
    (V W : Matrix (I × Fin m) (ι ⊕ κ) ℂ) (hv : Vᴴ*V=1) (hw : Wᴴ*W=1)
    (hn : Fintype.card ι ≤ 53) (hm : Fintype.card κ ≤ 53)
    (p q : ℂ) (ha : A.trace=p*(Fintype.card ι:ℂ)) (hb : B.trace=q*(Fintype.card κ:ℂ))
    (pin : bd (fun i => block (V*upper A Z B*Wᴴ) i i) =
      V*upper (p • (1:M ι)) 0 (q • (1:M κ))*Wᴴ) :
    moment (reflect (V*upper A Z B*Wᴴ)) + (ratio-1)*moment Z/2 ≤
      ratio*moment (V*upper A Z B*Wᴴ) := by
  have diff : upper (A-(2*p) • (1:M ι)) Z (B-(2*q) • (1:M κ)) =
      upper A Z B-(2:ℂ) • upper (p • (1:M ι)) 0 (q • (1:M κ)) := by
    ext i j
    cases i <;> cases j <;> simp [upper,mul_smul]
  have e : reflect (V*upper A Z B*Wᴴ)=
      V*upper (A-(2*p) • (1:M ι)) Z (B-(2*q) • (1:M κ))*Wᴴ := by
    rw [diff,Matrix.mul_sub,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,reflect_sub,pin]
  rw [e,embed_moment V W hv hw,embed_moment V W hv hw]
  exact one_way A Z B hn hm p q ha hb

end LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
