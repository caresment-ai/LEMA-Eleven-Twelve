import Compatibility.SchurCutScalar

/-! The two corners are scaled together, with an independent unit phase
on the return corner. All four blocks may be nonnormal. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Cut
open LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap
open LEMA.Schur.SchattenFour.Reflection.Twelve.Exact

set_option maxHeartbeats 3200000

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def cost (A : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B : M κ) :=
  2*(pairing (Wᴴ*W) (Aᴴ*A)+pairing (Z*Zᴴ) (A*Aᴴ)+
    pairing (Zᴴ*Z) (Bᴴ*B)+pairing (W*Wᴴ) (B*Bᴴ))

def path (A : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B : M κ) :=
  ((Zᴴ*A)*(Wᴴ*B)).trace

theorem expand_four (A : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B : M κ) :
    moment (Matrix.fromBlocks A Z W B) =
      moment A+moment B+cost A Z W B+4*(path A Z W B).re+moment Z+moment W := by
  have e := cycle_identity A Z W B
  simp only [half_eq,adj_four,Matrix.conjTranspose_conjTranspose] at e
  unfold cost path
  unfold loopTerm at e
  linarith only [e]

omit [DecidableEq ι] in
theorem rect_scale (Z : Matrix ι κ ℂ) (k : ℂ) :
    moment (k • Z)=Complex.normSq k ^ 2*moment Z := by
  rw [← gram_sq,scaled_gram,sq_scale,gram_sq]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem scale_left (Z : Matrix ι κ ℂ) (k : ℂ) :
    (k • Z)*(k • Z)ᴴ=(Complex.normSq k:ℂ) • (Z*Zᴴ) := by
  have h := scaled_gram Zᴴ (star k)
  rw [Matrix.conjTranspose_smul,star_star,Matrix.conjTranspose_conjTranspose] at h
  simpa only [Matrix.conjTranspose_smul,Complex.star_def,Complex.normSq_conj] using h

omit [DecidableEq ι] [DecidableEq κ] in
theorem scaled_cost (A : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B : M κ)
    (x y : ℂ) (s : ℝ) (hx : Complex.normSq x=s) (hy : Complex.normSq y=s) :
    cost A (x • Z) (y • W) B=s*cost A Z W B := by
  have h {α : Type} [Fintype α] (T U : M α) :
      pairing ((s:ℂ) • T) U=s*pairing T U := by
    rw [pairing_symm,pair_scale,pairing_symm]
  rw [cost,cost,scaled_gram,scaled_gram,scale_left,scale_left,hx,hy,h,h,h,h]
  ring

omit [DecidableEq ι] [DecidableEq κ] in
theorem scaled_path (A : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B : M κ)
    (t : ℝ) (u : ℂ) :
    path A ((t:ℂ) • Z) (((t:ℂ)*u) • W) B=((t^2:ℝ):ℂ) * (star u*path A Z W B) := by
  rw [path,path,Matrix.conjTranspose_smul,Matrix.conjTranspose_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,
    Matrix.trace_smul,smul_eq_mul,smul_eq_mul,star_mul]
  simp only [Complex.star_def,Complex.conj_ofReal,Complex.ofReal_pow]
  ring

def deficit (A A' : M ι) (B B' : M κ) :=
  ratio*(moment A+moment B)-(moment A'+moment B')

def tail (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) :=
  (ratio-1)*(moment Z+moment W)

def signal (A A' : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B B' : M κ) :=
  path A' Z W B'-(ratio:ℂ)*path A Z W B

def middle (A A' : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B B' : M κ) (u : ℂ) :=
  cost A' Z W B'-ratio*cost A Z W B+4*(star u*signal A A' Z W B B').re

def peak (A A' : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B B' : M κ) :=
  cost A' Z W B'-ratio*cost A Z W B+4*modulus (signal A A' Z W B B')

def excess (A A' : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B B' : M κ) :=
  moment (Matrix.fromBlocks A' Z W B')-ratio*moment (Matrix.fromBlocks A Z W B)

theorem polynomial (A A' : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B B' : M κ)
    (t : ℝ) (u : ℂ) (hu : Complex.normSq u=1) :
    excess A A' ((t:ℂ) • Z) (((t:ℂ)*u) • W) B B' =
      -deficit A A' B B'+middle A A' Z W B B' u*t^2-tail Z W*t^4 := by
  have hx : Complex.normSq (t:ℂ)=t^2 := by simp [Complex.normSq_apply,pow_two]
  have hy : Complex.normSq ((t:ℂ)*u)=t^2 := by rw [map_mul,hx,hu,mul_one]
  rw [excess,expand_four,expand_four,scaled_cost _ _ _ _ _ _ _ hx hy,
    scaled_cost _ _ _ _ _ _ _ hx hy,rect_scale,rect_scale,hx,hy,scaled_path,scaled_path]
  unfold deficit middle signal tail
  rw [mul_sub (star u),mul_left_comm (star u) (ratio:ℂ)]
  simp only [Complex.sub_re,Complex.re_ofReal_mul]
  ring

theorem family_test (A A' : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B B' : M κ)
    (hd : 0 ≤ deficit A A' B B') :
    (∃ (t : ℝ) (u : ℂ), Complex.normSq u=1 ∧
      0 < excess A A' ((t:ℂ) • Z) (((t:ℂ)*u) • W) B B') ↔
      passes (deficit A A' B B') (peak A A' Z W B B') (tail Z W) := by
  have hc : 0 ≤ tail Z W := by
    apply mul_nonneg _ (add_nonneg (moment_nonneg Z) (moment_nonneg W))
    apply sub_nonneg.mpr
    rw [exact_ratio]
    apply (le_div_iff₀ (sub_pos.mpr coefficients.1)).2
    linarith
  rw [← scalar_test hd hc]
  constructor
  · rintro ⟨t,u,hu,h⟩
    rw [polynomial _ _ _ _ _ _ _ _ hu] at h
    have le : middle A A' Z W B B' u ≤ peak A A' Z W B B' := by
      unfold middle peak
      linarith only [phase_upper (signal A A' Z W B B') u hu]
    exact ⟨t,by linarith only [h,mul_le_mul_of_nonneg_right le (sq_nonneg t)]⟩
  · rintro ⟨t,h⟩
    obtain ⟨u,hu,e⟩ := phase_attained (signal A A' Z W B B')
    refine ⟨t,u,hu,?_⟩
    rw [polynomial _ _ _ _ _ _ _ _ hu,middle,e]
    exact h

end LEMA.Schur.SchattenFour.Reflection.Twelve.Cut
