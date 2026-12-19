import Compatibility.SchurTwoLevel

/-! Diagonal sign reflection on the full complex two-parameter family. -/
noncomputable section

open Matrix
open scoped Matrix BigOperators ComplexConjugate
namespace LEMA.Schur.SchattenFour.Reflection

abbrev Sq (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Change the sign of every diagonal entry. -/
noncomputable def flip (d : ℕ) (X : Sq d) : Sq d :=
  (SignSearch.lift (SignSearch.diagFlipped d)).hadamard X

theorem flip_apply (d : ℕ) (X : Sq d) (i j : Fin d) :
    flip d X i j = if i = j then -X i j else X i j := by
  by_cases h : i = j <;> simp [flip, SignSearch.lift, SignSearch.diagFlipped, h]

private def slab (d : ℕ) (u v : ℂ) : Sq d :=
  Matrix.of fun i j => (if i = j then u else 0) + v

/-- Complex matrices with diagonal x and all off-diagonal entries y. -/
def family (d : ℕ) (x y : ℂ) : Sq d := slab d (x-y) y

theorem family_apply (d : ℕ) (x y : ℂ) (i j : Fin d) :
    family d x y i j = if i = j then x else y := by
  by_cases h : i = j <;> simp [family, slab, h]

theorem flip_family (d : ℕ) (x y : ℂ) : flip d (family d x y) = family d (-x) y := by
  ext i j
  by_cases h : i = j <;> simp [flip_apply, family_apply, h]

private theorem mul_slab (d : ℕ) (u v s t : ℂ) :
    slab d u v * slab d s t = slab d (u*s) (u*t+v*s+(d : ℂ)*v*t) := by
  ext i j
  have entry (k : Fin d) : slab d u v i k * slab d s t k j =
      (if k = i then (if i = j then u*s else 0) else 0) +
      (if k = i then u*t else 0) + (if k = j then v*s else 0) + v*t := by
    by_cases h : k = i
    · subst k
      by_cases h' : i = j <;> simp [slab, h'] <;> ring
    · by_cases h' : k = j
      · subst j
        simp [slab, h, Ne.symm h, mul_add]
      · simp [slab, h, Ne.symm h, h']
  rw [Matrix.mul_apply]
  simp only [entry, Finset.sum_add_distrib]
  simp [slab]
  ring

private theorem adj_slab (d : ℕ) (u v : ℂ) : (slab d u v)ᴴ = slab d (conj u) (conj v) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [slab, Matrix.conjTranspose_apply]
  · simp [slab, Matrix.conjTranspose_apply, h, Ne.symm h]

private theorem tr_slab (d : ℕ) (u v : ℂ) : (slab d u v).trace = (d : ℂ)*(u+v) := by
  simp [slab, Matrix.trace, Matrix.diag, mul_add]

/-- Per-row fourth moment of a matrix with diagonal t+is and ones elsewhere. -/
def energy (D t s : ℝ) := (t^2+s^2+D-1)^2 + (D-1)*(2*t+D-2)^2

theorem moment_family_scaled (d : ℕ) (z y : ℂ) :
    moment (family d (z*y) y) =
      (d : ℝ)*(y.re^2+y.im^2)^2 * energy d z.re z.im := by
  let S := y.re^2 + y.im^2
  let L := (z.re-1)^2 + z.im^2
  let K := 2*z.re+(d : ℝ)-2
  have g : (family d (z*y) y)ᴴ * family d (z*y) y =
      slab d ((S*L : ℝ) : ℂ) ((S*K : ℝ) : ℂ) := by
    unfold family
    rw [adj_slab, mul_slab]
    congr 1 <;> apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im] <;>
      (try dsimp only [S, L, K]) <;> ring
  unfold moment
  rw [g, pow_two, mul_slab, tr_slab]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im]
  dsimp only [S, L, K, energy]
  ring

private theorem energy_bound (n t s : ℝ) (hn : 0 ≤ n) :
    11 * energy (n+12) (-t) (-s) ≤ 64 * energy (n+12) t s := by
  let A := 2*n+12
  let B := 4770+530*n
  let K := 300*(n+11)*(n+10)
  have hb : 0 < B := by dsimp [B]; positivity
  have ident :
      4*B*(64*energy (n+12) t s - 11*energy (n+12) (-t) (-s)) =
      4*B*53*((t^2-A)^2+s^2*(2*t^2+s^2+2*(n+11))) +
      (2*B*t+K)^2 + (105480+2516280*n+1858560*n^2+377320*n^3+22360*n^4) := by
    dsimp [energy, A, B, K]
    ring
  have h : 0 ≤ 4*B*(64*energy (n+12) t s - 11*energy (n+12) (-t) (-s)) := by
    rw [ident]
    positivity
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by positivity : 0 < 4*B)).mp h)

/-- Transfer a weighted scalar moment inequality to every complex two-value input. -/
theorem family_bound_of_energy (d : ℕ) (p q : ℝ) (hpq : p ≤ q)
    (he : ∀ t s : ℝ, p * energy d (-t) (-s) ≤ q * energy d t s) (x y : ℂ) :
    p * norm4 (flip d (family d x y))^4 ≤ q * norm4 (family d x y)^4 := by
  rw [norm4_pow_four, norm4_pow_four]
  by_cases hy : y = 0
  · subst y
    have h : flip d (family d x 0) = -(family d x 0) := by
      ext i j
      by_cases hij : i = j <;> simp [flip_apply, family_apply, hij]
    have hneg (X : Sq d) : moment (-X) = moment X := by simp [moment]
    rw [h, hneg]
    exact mul_le_mul_of_nonneg_right hpq (moment_nonneg _)
  · let z := x/y
    have hx : z*y=x := div_mul_cancel₀ _ hy
    have hscalar := he z.re z.im
    rw [← hx, flip_family, ← neg_mul, moment_family_scaled, moment_family_scaled,
      Complex.neg_re, Complex.neg_im]
    have hc : 0 ≤ (d : ℝ)*(y.re^2+y.im^2)^2 := by positivity
    nlinarith only [mul_nonneg hc (sub_nonneg.mpr hscalar)]

/-- Uniform fourth-power bound for the full complex two-value family. -/
theorem family_upper (d : ℕ) (hd : 12 ≤ d) (x y : ℂ) :
    11 * norm4 (flip d (family d x y))^4 ≤ 64 * norm4 (family d x y)^4 := by
  refine family_bound_of_energy d 11 64 (by norm_num) ?_ x y
  intro t s
  have hn : (0 : ℝ) ≤ (d : ℝ)-12 := sub_nonneg.mpr (by exact_mod_cast hd)
  simpa only [sub_add_cancel] using energy_bound ((d : ℝ)-12) t s hn

/-- The cubic of the real two-value witness, evaluated using the rank-one all-ones matrix. -/
theorem family_cubic_eleven (z : ℝ) :
    let A := family 11 (z:ℂ) 1
    A*(Aᴴ*A)=family 11 ((z^3+30*z+90:ℝ):ℂ) ((3*z^2+27*z+91:ℝ):ℂ) := by
  dsimp only
  unfold family
  rw [adj_slab,mul_slab,mul_slab]
  congr 1 <;> push_cast <;> simp <;> ring


end LEMA.Schur.SchattenFour.Reflection
