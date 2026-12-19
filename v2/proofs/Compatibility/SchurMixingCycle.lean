import Compatibility.SchurMixingSpectrum

/-! For two-way mixing, separate a signed trace of a four-cycle.
The rest satisfies the eleven-block inequality unconditionally. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
open LEMA.Schur.SchattenFour.Reflection.Twelve.Small
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap hiding b c
open LEMA.Schur.SchattenFour.Reflection.Twelve.Exact

set_option maxHeartbeats 3200000


variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def halfCost (A : M ι) (W : Matrix κ ι ℂ) :=
  charge A (((2:ℝ):ℂ) • (Wᴴ*W))/2

omit [DecidableEq κ] in
theorem half_eq (A : M ι) (W : Matrix κ ι ℂ) :
    halfCost A W=moment A/2+2*pairing (Wᴴ*W) (Aᴴ*A)+moment W/2 := by
  rw [halfCost,charge,sq_scale,gram_sq,pairing_symm,pair_scale,pairing_symm]
  ring

omit [DecidableEq κ] in
theorem half_bound (A : M ι) (W : Matrix κ ι ℂ) (hn : Fintype.card ι ≤ 53)
    (p : ℂ) (ha : A.trace=p*(Fintype.card ι:ℂ)) :
    halfCost (A-(2*p) • (1:M ι)) W ≤ ratio*halfCost A W := by
  have h := trace_charge A ((1+Complex.I) • W) hn p ha
  have n : Complex.normSq (1+Complex.I)=2 := by norm_num [Complex.normSq_apply]
  rw [scaled_gram,n] at h
  unfold halfCost
  linarith only [h]

omit [DecidableEq κ] in
theorem half_adj (A : M ι) (Z : Matrix ι κ ℂ) (hn : Fintype.card ι ≤ 53)
    (p : ℂ) (ha : A.trace=p*(Fintype.card ι:ℂ)) :
    halfCost (A-(2*p) • (1:M ι))ᴴ Zᴴ ≤ ratio*halfCost Aᴴ Zᴴ := by
  have hc : Aᴴ.trace=conj p*(Fintype.card ι:ℂ) := by
    rw [Matrix.trace_conjTranspose,ha]
    simp
  rw [show (A-(2*p) • (1:M ι))ᴴ=Aᴴ-(2*conj p) • (1:M ι) by simp]
  exact half_bound Aᴴ Zᴴ hn _ hc

def loopTerm (A : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B : M κ) :=
  ((Zᴴ*A)*(Wᴴ*B)).trace.re

omit [DecidableEq ι] [DecidableEq κ] in
theorem off_cost (A : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B : M κ) :
    ((Zᴴ*A+Bᴴ*W)*(Aᴴ*Z+Wᴴ*B)).trace.re =
      pairing (Z*Zᴴ) (A*Aᴴ)+pairing (W*Wᴴ) (B*Bᴴ)+2*loopTerm A Z W B := by
  have e : ((Bᴴ*W)*(Aᴴ*Z)).trace.re=loopTerm A Z W B := by
    have d := Matrix.trace_conjTranspose ((Zᴴ*A)*(Wᴴ*B))
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at d
    rw [d]; rfl
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
  simp only [Matrix.trace_add,Complex.add_re]
  rw [corner_cost A Z,e,Matrix.trace_mul_comm (Bᴴ*W) (Wᴴ*B),corner_cost B W]
  unfold loopTerm
  ring

theorem cycle_identity (A : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B : M κ) :
    moment (Matrix.fromBlocks A Z W B)-4*loopTerm A Z W B =
      halfCost A W+halfCost Aᴴ Zᴴ+halfCost B Z+halfCost Bᴴ Wᴴ := by
  have g : (Matrix.fromBlocks A Z W B)ᴴ*Matrix.fromBlocks A Z W B =
      Matrix.fromBlocks (Wᴴ*W+Aᴴ*A) (Aᴴ*Z+Wᴴ*B) (Zᴴ*A+Bᴴ*W) (Zᴴ*Z+Bᴴ*B) := by
    rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,add_comm (Aᴴ*A)]
  rw [moment,g,pow_two,Matrix.fromBlocks_multiply,split_trace,Matrix.trace_add,Matrix.trace_add,
    Complex.add_re,Complex.add_re,Complex.add_re,
    Matrix.trace_mul_comm (Aᴴ*Z+Wᴴ*B) (Zᴴ*A+Bᴴ*W),off_cost A Z W B,
    diagonal_cost A W,diagonal_cost B Z]
  simp only [half_eq,adj_four,Matrix.conjTranspose_conjTranspose]
  ring

/-- Only the signed four-cycle can contribute a positive excess. -/
theorem two_way (A : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B : M κ)
    (hn : Fintype.card ι ≤ 53) (hm : Fintype.card κ ≤ 53)
    (p q : ℂ) (ha : A.trace=p*(Fintype.card ι:ℂ)) (hb : B.trace=q*(Fintype.card κ:ℂ)) :
    let A' := A-(2*p) • (1:M ι)
    let B' := B-(2*q) • (1:M κ)
    moment (Matrix.fromBlocks A' Z W B')-ratio*moment (Matrix.fromBlocks A Z W B) ≤
      4*(loopTerm A' Z W B'-ratio*loopTerm A Z W B) := by
  dsimp only
  linarith only [cycle_identity (A-(2*p) • (1:M ι)) Z W (B-(2*q) • (1:M κ)),
    congrArg (fun x : ℝ => ratio*x) (cycle_identity A Z W B),
    half_bound A W hn p ha,half_adj A Z hn p ha,half_bound B Z hm q hb,half_adj B W hm q hb]

/-- Changing only the reverse corner cannot give two strict improvements. -/
theorem either_sign (A : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B : M κ)
    (hn : Fintype.card ι ≤ 53) (hm : Fintype.card κ ≤ 53)
    (p q : ℂ) (ha : A.trace=p*(Fintype.card ι:ℂ)) (hb : B.trace=q*(Fintype.card κ:ℂ)) :
    let A' := A-(2*p) • (1:M ι)
    let B' := B-(2*q) • (1:M κ)
    moment (Matrix.fromBlocks A' Z W B') ≤ ratio*moment (Matrix.fromBlocks A Z W B) ∨
    moment (Matrix.fromBlocks A' Z (-W) B') ≤ ratio*moment (Matrix.fromBlocks A Z (-W) B) := by
  have pos := two_way A Z W B hn hm p q ha hb
  have neg := two_way A Z (-W) B hn hm p q ha hb
  have flip (C : M ι) (D : M κ) : loopTerm C Z (-W) D = -loopTerm C Z W D := by
    simp [loopTerm]
  dsimp only at pos neg ⊢
  rw [flip,flip] at neg
  by_cases h : moment (Matrix.fromBlocks (A-(2*p) • (1:M ι)) Z W (B-(2*q) • (1:M κ))) ≤
      ratio*moment (Matrix.fromBlocks A Z W B)
  · exact Or.inl h
  · right
    linarith only [pos,neg,h]

end LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
