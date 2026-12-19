import Compatibility.SchurReflectionUniform
import Compatibility.SchurSylvester
import Mathlib.LinearAlgebra.Matrix.Reindex

open Matrix
open scoped Matrix BigOperators Kronecker ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def spectral (H : Matrix ι ι ℂ) (w : ι → ℝ) : Matrix ι ι ℂ :=
  H * Matrix.diagonal (fun j => (w j : ℂ)) * Hᴴ

private theorem spectral_mul (H : Matrix ι ι ℂ) (hh : Hadamard.IsSignHadamard H) (u v : ι → ℝ) :
    spectral H u * spectral H v = (Fintype.card ι : ℂ) • spectral H (fun i => u i*v i) := by
  unfold spectral
  have h (A B : Matrix ι ι ℂ) : (H*A*Hᴴ)*(H*B*Hᴴ) = H*(A*(Hᴴ*H)*B)*Hᴴ := by
    simp only [Matrix.mul_assoc]
  rw [h, hh.gram, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.diagonal_mul_diagonal, Matrix.mul_smul, Matrix.smul_mul]
  simp

private theorem spectral_adj (H : Matrix ι ι ℂ) (w : ι → ℝ) :
    (spectral H w)ᴴ = spectral H w := by
  have hd : (Matrix.diagonal fun i => (w i : ℂ))ᴴ = Matrix.diagonal fun i => (w i : ℂ) := by
    ext i j
    by_cases hij : i=j
    · subst j; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply,hij,Ne.symm hij]
  simp [spectral, Matrix.conjTranspose_mul, hd, Matrix.mul_assoc]

private theorem spectral_diag (H : Matrix ι ι ℂ) (hh : Hadamard.IsSignHadamard H) (w : ι → ℝ) (i : ι) :
    spectral H w i i = ∑ j, (w j : ℂ) := by
  unfold spectral
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  rcases hh.sign i j with h | h <;> simp [h]

private theorem spectral_moment (H : Matrix ι ι ℂ) (hh : Hadamard.IsSignHadamard H) (w : ι → ℝ) :
    moment (spectral H w) = (Fintype.card ι : ℝ)^4 * ∑ i, (w i)^4 := by
  have ht (u : ι → ℝ) : (spectral H u).trace = (Fintype.card ι : ℂ)*(∑ i, (u i : ℂ)) := by
    simp [Matrix.trace, Matrix.diag, spectral_diag H hh, nsmul_eq_mul]
  have eqn : (((spectral H w)ᴴ*spectral H w)^2).trace =
      (((Fintype.card ι : ℝ)^4 * ∑ i, (w i)^4 : ℝ) : ℂ) := by
    rw [spectral_adj, spectral_mul H hh, pow_two, Matrix.smul_mul, Matrix.mul_smul,
      spectral_mul H hh, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, ht]
    push_cast
    simp only [smul_eq_mul]
    have point (i : ι) : (w i : ℂ) * (w i : ℂ) * ((w i : ℂ)*(w i : ℂ)) = (w i : ℂ)^4 := by ring
    simp only [point]
    ring
  simpa only [moment, Complex.ofReal_re] using congrArg Complex.re eqn

private theorem sylvester_adj (k : ℕ) : (Hadamard.sylvester k)ᴴ = Hadamard.sylvester k := by
  induction k with
  | zero =>
    ext i j; cases i; cases j; simp [Hadamard.sylvester, Matrix.conjTranspose_apply]
  | succ k ih =>
    have h₂ : signsᴴ=signs := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [signs, Matrix.conjTranspose_apply]
    change (signs ⊗ₖ Hadamard.sylvester k)ᴴ = signs ⊗ₖ Hadamard.sylvester k
    rw [conjTranspose_kronecker, h₂, ih]

/-- An unnormalized Walsh change of basis realizes arbitrary spectra with one common diagonal. -/
private theorem flip_spectral {d : ℕ} (hd : 0<d) (H : Sq d) (hh : Hadamard.IsSignHadamard H)
    (hrow : H*Hᴴ=(d : ℂ) • (1 : Sq d)) (w : Fin d → ℝ) :
    flip d (spectral H w) = spectral H (fun i => w i - 2*(∑ j, w j)/(d : ℝ)) := by
  let b : ℝ := 2*(∑ j, w j)/(d : ℝ)
  have hsub : (Matrix.diagonal fun i => ((w i - b : ℝ) : ℂ)) =
        (Matrix.diagonal fun i => (w i : ℂ)) - (b : ℂ) • (1 : Sq d) := by
    ext i j
    by_cases h : i=j <;> simp [h]
  have hs : spectral H (fun i => w i-b) = spectral H w - (b : ℂ) • ((d : ℂ) • (1 : Sq d)) := by
    unfold spectral
    rw [hsub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hrow]
  change _ = spectral H (fun i => w i-b)
  rw [hs]
  ext i j
  by_cases hij : i=j
  · subst j
    simp only [flip_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, spectral_diag H hh]
    have hdn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    dsimp [b]
    push_cast
    field_simp; ring
  · simp [flip_apply, hij]

private theorem flat_basis (k : ℕ) :
    ∃ H : Sq (2^k), Hadamard.IsSignHadamard H ∧ H*Hᴴ=((2^k : ℕ) : ℂ) • 1 := by
  let e : Hadamard.Index k ≃ Fin (2^k) := Fintype.equivOfCardEq (by simp [Hadamard.card_index])
  let A := Hadamard.sylvester k
  let H := Matrix.reindex e e A
  have hh := Hadamard.sylvester_hadamard k
  have adj : Hᴴ=H := congrArg (Matrix.reindex e e) (sylvester_adj k)
  have hg : Hᴴ*H=((2^k : ℕ) : ℂ) • 1 := by
    calc
      _ = Matrix.reindex e e (Aᴴ*A) := Matrix.reindexLinearEquiv_mul ℂ ℂ e e e Aᴴ A
      _ = _ := by
        dsimp only [A]
        rw [hh.gram, Hadamard.card_index]
        ext i j
        change ((2^k : ℕ) : ℂ)*(if e.symm i=e.symm j then 1 else 0) =
          ((2^k : ℕ) : ℂ)*(if i=j then 1 else 0)
        simp
  refine ⟨H, ⟨fun i j => hh.sign (e.symm i) (e.symm j), ?_⟩, ?_⟩
  · simpa only [Fintype.card_fin] using hg
  · simpa only [adj] using hg

/-- Fourth moment of the real two-point distribution with weights p and 1-p. -/
def law (p x y : ℝ) : ℝ := p*x^4+(1-p)*y^4

def mean (p x y : ℝ) : ℝ := p*x+(1-p)*y

def reflectedLaw (p x y : ℝ) : ℝ := law p (x-2*mean p x y) (y-2*mean p x y)

/-- Every dyadic two-point law is represented by a concrete Walsh-conjugated matrix,
with both moments scaled by the same explicit factor. -/
theorem realize_dyadic (k m : ℕ) (hm : m ≤ 2^k) (x y : ℝ) :
    let N : ℕ := 2^k
    let p := (m : ℝ)/(N : ℝ)
    ∃ X : Sq N, norm4 X^4=(N : ℝ)^5*law p x y ∧
      norm4 (flip N X)^4=(N : ℝ)^5*reflectedLaw p x y := by
  let N : ℕ := 2^k
  let p := (m : ℝ)/(N : ℝ)
  have hmN : m ≤ N := hm
  have hN : 0<N := by dsimp [N]; positivity
  have hr : (N : ℝ)≠0 := by exact_mod_cast hN.ne'
  let e : Fin m ⊕ Fin (N-m) ≃ Fin N := finSumFinEquiv.trans (finCongr (by omega))
  let w (i : Fin N) := Sum.elim (fun _ : Fin m => x) (fun _ : Fin (N-m) => y) (e.symm i)
  have sumw (g : ℝ → ℝ) : ∑ i, g (w i) = (N : ℝ)*(p*g x+(1-p)*g y) := by
    calc
      _ = ∑ j : Fin m ⊕ Fin (N-m), g (w (e j)) := (e.sum_comp fun i => g (w i)).symm
      _ = _ := by
        simp [w, Fintype.sum_sum_type, nsmul_eq_mul]
        rw [Nat.cast_sub hmN]
        dsimp only [p]
        field_simp [hr]
  have sm : ∑ i, w i = (N : ℝ)*mean p x y := sumw id
  have avg : 2*(∑ i, w i)/(N : ℝ) = 2*mean p x y := by
    rw [sm]; field_simp [hr]
  obtain ⟨H, hH, hrow⟩ := flat_basis k
  refine ⟨spectral H w, ?_, ?_⟩
  · rw [norm4_pow_four, spectral_moment H hH, Fintype.card_fin, sumw (fun t => t^4)]
    change (N : ℝ)^4*((N : ℝ)*_)=(N : ℝ)^5*_
    unfold law; ring
  · rw [flip_spectral hN H hH hrow, norm4_pow_four, spectral_moment H hH, Fintype.card_fin, avg,
      sumw (fun t => (t-2*mean p x y)^4)]
    change (N : ℝ)^4*((N : ℝ)*_)=(N : ℝ)^5*_
    unfold reflectedLaw law; ring

/-- A finite two-point spectral witness with all moments given as integers. -/
theorem witness_512 :
    ∃ X : Sq 512, norm4 X^4 = 2023018874492432678912 ∧ norm4 (flip 512 X)^4 = 11791017394900081958912 := by
  obtain ⟨X, hin, hout⟩ := realize_dyadic 9 47 (by decide) (-127) 78
  norm_num [law, reflectedLaw, mean] at hin hout
  exact ⟨X, hin, hout⟩

end LEMA.Schur.SchattenFour.Reflection
