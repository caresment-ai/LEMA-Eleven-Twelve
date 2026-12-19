import Compatibility.SchurTransition
import Compatibility.SchurSpectralEleven

/-! A reader-facing statement of the finite matrix theorem.
The symbol is specified entry by entry, independently of the block proof. -/
open Matrix Filter
open scoped Matrix ComplexConjugate
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection
open LEMA.Schur.SchattenFour.Reflection.Twelve

noncomputable section
namespace LEMA.EditionTwo

def bySymbol {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (X : Blocks n (Fin m)) :
    Blocks n (Fin m) := Matrix.of fun i j => A i.1 j.1 * X i j

def signMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i = j then -1 else 1

theorem signs_match {n m : ℕ} (X : Blocks n (Fin m)) :
    bySymbol (signMatrix n) X = reflect X := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i = j <;> simp [bySymbol,signMatrix,reflect,assemble,block,h]

def amplitude {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (m : ℕ)
    (N : Blocks n (Fin m) → ℝ) : ℝ :=
  sSup (Set.range fun X : Blocks n (Fin m) => N (bySymbol A X) / N X)

def L4 (n m : ℕ) := amplitude (signMatrix n) m norm4
def L43 (n m : ℕ) := amplitude (signMatrix n) m norm43

theorem fourthMoment (n m : ℕ) (X : Blocks n (Fin m)) :
    norm4 X ^ 4 = ((Xᴴ * X) ^ 2).trace.re := norm4_pow_four X

theorem dualMoment (n m : ℕ) (Y : Blocks n (Fin m)) :
    norm43 Y = (Real.sqrt (Real.sqrt (∑ i,
      ((isHermitian_conjTranspose_mul_self Y).eigenvalues i ^ ((3:ℝ)⁻¹))^2)))^3 := rfl

theorem levels4 : L4 = levelNorm := by
  funext n m
  simp only [L4, amplitude, signs_match, levelNorm]

theorem levels43 : L43 = levelNorm := by
  funext n m
  simp only [L43, amplitude, signs_match]
  exact level_duality n m

/-- All ratios here are taken after raising the operator norm to power four. -/
def Conclusions (L : ℕ → ℕ → ℝ) (a : ℝ) : Prop :=
  (∀ n m : ℕ, n ≤ 11 → 0 < m →
    L n m ^ 4 ≤ L 11 m ^ 4 ∧
    L 11 m ^ 4 = (a*(a^2+30)+90)/(a*(a^2+30)-90) ∧
    (a*(a^2+30)+90)/(a*(a^2+30)-90) < 5828322/1000000 ∧
    5828322/1000000 < L 12 5 ^ 4) ∧
  (∀ n : ℕ, 12 ≤ n →
    IsLUB {v : ℝ | ∃ m : ℕ, 0 < m ∧ v = L n m} (Real.sqrt (1 + Real.sqrt 2)) ∧
    ∀ m : ℕ, 0 < m → L n m < Real.sqrt (1 + Real.sqrt 2) ∧
      0 < 3+2*Real.sqrt 2 - L n m ^ 4 ∧
      3+2*Real.sqrt 2 - L n m ^ 4 < 250 / (m:ℝ)^4) ∧
  (∀ n : ℕ, sSup {v : ℝ | ∃ m : ℕ, 0 < m ∧ v = L n m} =
      Real.sqrt (1+Real.sqrt 2) ↔ 12 ≤ n) ∧
  (∀ n : ℕ, 12 ≤ n → ∀ M : ℕ, ∀ c : ℝ, c < Real.sqrt (1 + Real.sqrt 2) →
    ∃ k : ℕ, M < k ∧ c < L n k ∧ ∀ j : ℕ, j ≤ M → L n j < L n k)

theorem conclusions4 : Conclusions levelNorm Exact.par := by
  refine ⟨?_, ?_, fun n => (Gap.threshold n).1, ?_⟩
  · intro n m hn hm
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := (eleven_twelve_transition hn hm).1
    exact ⟨h₁,h₂,h₃,h₄⟩
  · intro n hn
    obtain ⟨hs,hf⟩ := fixed_symbol hn
    exact ⟨hs, fun m hm => ⟨hf m hm, quantitative_level hn hm⟩⟩
  · intro n hn M c hc
    exact escape_cutoff hn M hc

theorem positiveRoot (x : ℝ) (hx : 0 < x) (eq : 3*x^4+60*x^2=910) :
    x = Exact.par := by
  have monotone (u v : ℝ) (hu : 0 < u) (huv : u < v) :
      3*u^4+60*u^2 < 3*v^4+60*v^2 := by
    have h₄ := pow_le_pow_left₀ hu.le huv.le 4
    have h₂ : u^2 < v^2 := by nlinarith
    linarith only [h₄, h₂]
  rcases lt_trichotomy x Exact.par with h | h | h
  · linarith only [eq, Exact.quartic.2, monotone _ _ hx h]
  · exact h
  · linarith only [eq, Exact.quartic.2, monotone _ _ Exact.quartic.1 h]

theorem article :
    ∃! a : ℝ, 0 < a ∧ 3*a^4+60*a^2=910 ∧ L43 = L4 ∧
      Conclusions L4 a ∧ Conclusions L43 a := by
  rw [levels43, levels4]
  refine ⟨Exact.par, ⟨Exact.quartic.1, Exact.quartic.2, rfl,
    conclusions4, conclusions4⟩, ?_⟩
  exact fun x h => positiveRoot x h.1 h.2.1

theorem jumps : ∃ m : ℕ → ℕ,
    (∀ j : ℕ, 1 < m j ∧
      L4 (12+j) (m j-1) < L4 (12+j) (m j) ∧
      L43 (12+j) (m j-1) < L43 (12+j) (m j)) ∧
    Tendsto (fun j => Real.log (m j : ℝ) / Real.sqrt ((12+j : ℕ) : ℝ)) atTop atTop := by
  rw [levels4, levels43]
  simpa only [show level43 = levelNorm from funext fun i => funext (level_duality i)]
    using growing_jumps

theorem five :
    ∃ X : B (Fin 5), 0 < moment X ∧
      moment (bySymbol (signMatrix 12) X) / moment X = 75730247446207/12993489345267 := by
  simp only [signs_match]
  exact Exact.witness_five

/-- The levels equal the ordinary operator norms, expressed by their
upper bounds. This avoids any convention about a quotient at zero. -/
theorem operatorBounds (n m : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (L4 n m ≤ c ↔ ∀ X : Blocks n (Fin m),
      norm4 (bySymbol (signMatrix n) X) ≤ c * norm4 X) ∧
    (L43 n m ≤ c ↔ ∀ X : Blocks n (Fin m),
      norm43 (bySymbol (signMatrix n) X) ≤ c * norm43 X) := by
  rw [levels4, levels43]
  simp only [signs_match]
  have h4 : levelNorm n m ≤ c ↔ ∀ X : Blocks n (Fin m),
      norm4 (reflect X) ≤ c * norm4 X := by
    constructor
    · intro h X
      rcases (show 0 ≤ norm4 X from Real.sqrt_nonneg _).eq_or_lt with hz | hp
      · obtain ⟨C, _, hC⟩ := strict_level n (Fin m)
        have w := hC X
        rw [← norm4_pow_four, ← norm4_pow_four, ← hz,
          zero_pow (by decide : (4:ℕ) ≠ 0), mul_zero] at w
        rw [← hz, mul_zero]
        apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) le_rfl
        rw [zero_pow (by decide : (4:ℕ) ≠ 0)]
        exact w
      exact (div_le_iff₀ hp).1 (((level_spec n m).2 X).trans h)
    · intro h
      unfold levelNorm
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨X,rfl⟩
      change norm4 (reflect X) / norm4 X ≤ c
      rcases (show 0 ≤ norm4 X from Real.sqrt_nonneg _).eq_or_lt with hz | hp
      · rw [← hz, div_zero]
        exact hc
      exact (div_le_iff₀ hp).2 (h X)
  exact ⟨h4, h4.trans (dual_caps n m c hc)⟩

def AtLevel (v : ℕ → ℝ) (m : ℕ) : Prop :=
  0 < m ∧ v m = sSup {y : ℝ | ∃ k : ℕ, 0 < k ∧ y = v k}

theorem finiteEleven : AtLevel (L4 11) 1 ∧ AtLevel (L43 11) 1 := by
  rw [levels4, levels43, and_self]
  exact ⟨by decide, Exact.supremum_attained.1.symm⟩

theorem noLevel (n : ℕ) (hn : 12 ≤ n) (m : ℕ) :
    ¬ AtLevel (L4 n) m ∧ ¬ AtLevel (L43 n) m := by
  rw [levels4, levels43, and_self]
  rintro ⟨hm, he⟩
  exact ((fixed_symbol hn).2 m hm).ne (he.trans ((Gap.threshold n).1.mpr hn))

/-- The symbol-dependent and the uniform quantifier orders from Questions
9.1 and 9.2, at a fixed symbol size. -/
def NegativeAnswers {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ → ℕ → ℝ) : Prop :=
  (¬ ∀ A, ∃ m, AtLevel (F A) m) ∧ (¬ ∃ m, ∀ A, AtLevel (F A) m)

theorem refuteBoth {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ → ℕ → ℝ)
    (h : ∀ m, ¬ AtLevel (F (signMatrix n)) m) : NegativeAnswers F := by
  constructor
  · intro hyp
    obtain ⟨m, hm⟩ := hyp (signMatrix n)
    exact h m hm
  · rintro ⟨m, hm⟩
    exact h m (hm (signMatrix n))

theorem questions (n : ℕ) (hn : 12 ≤ n) :
    NegativeAnswers (n := n) (fun A m => amplitude A m norm4) ∧
    NegativeAnswers (n := n) (fun A m => amplitude A m norm43) := by
  constructor
  · apply refuteBoth
    exact fun m => (noLevel n hn m).1
  · apply refuteBoth
    exact fun m => (noLevel n hn m).2

/-- Scalar expansion used to motivate the strictness argument in the notes. -/
theorem scalarIdentity (o d s : ℝ) (hs : s^2=2) :
    ((1+s)*(o+d)^4+(1-s)*(o-d)^4)/2 =
      (o^2-d^2+2*s*o*d)^2+8*s*o*d^3 := by
  linear_combination -4*o^2*d^2*hs

theorem weightedIdentity {ι : Type} [Fintype ι] (w o d : ι → ℝ)
    (s : ℝ) (hs : s^2=2) (ht : ∑ i, w i * o i * d i^3 = 0) :
    (∑ i, w i * (((1+s)*(o i+d i)^4+(1-s)*(o i-d i)^4)/2)) =
      ∑ i, w i * (o i^2-d i^2+2*s*o i*d i)^2 := by
  calc
    _ = ∑ i, (w i * (o i^2-d i^2+2*s*o i*d i)^2 +
        (8*s)*(w i * o i * d i^3)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [scalarIdentity _ _ s hs]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ht, mul_zero, add_zero]

end LEMA.EditionTwo

#print axioms LEMA.EditionTwo.signs_match
#print axioms LEMA.EditionTwo.fourthMoment
#print axioms LEMA.EditionTwo.dualMoment
#print axioms LEMA.EditionTwo.levels4
#print axioms LEMA.EditionTwo.levels43
#print axioms LEMA.EditionTwo.conclusions4
#print axioms LEMA.EditionTwo.positiveRoot
#print axioms LEMA.EditionTwo.article
#print axioms LEMA.EditionTwo.jumps
#print axioms LEMA.EditionTwo.five
#print axioms LEMA.EditionTwo.operatorBounds
#print axioms LEMA.EditionTwo.finiteEleven
#print axioms LEMA.EditionTwo.noLevel
#print axioms LEMA.EditionTwo.refuteBoth
#print axioms LEMA.EditionTwo.questions
#print axioms LEMA.EditionTwo.scalarIdentity
#print axioms LEMA.EditionTwo.weightedIdentity
