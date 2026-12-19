import Compatibility.SchurTransition

open Matrix
open scoped Matrix BigOperators ComplexConjugate
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection
open LEMA.Schur.SchattenFour.Reflection.Twelve
noncomputable section
namespace LEMA.EditionTwo
set_option maxHeartbeats 3200000

/- The two characterizations are the inputs from Pisier. We prove the
comparison of the induced norms and the bimodule identity separately. -/

variable {E F W : Type}

structure NormFormulas (N : W → ℝ) (act : W → E → W → E) (S M₀ : E → ℝ) : Prop where
  factor : ∀ x, IsGLB {t : ℝ | ∃ a y b, act a y b=x ∧ t=N a * M₀ y * N b} (S x)
  test : ∀ y, IsLUB {t : ℝ | ∃ a b, N a ≤ 1 ∧ N b ≤ 1 ∧ t=S (act a y b)} (M₀ y)

def boundedBy (A : E → ℝ) (B : F → ℝ) (T : E → F) (C : ℝ) :=
  ∀ x, B (T x) ≤ C * A x

theorem sameBounds {N : W → ℝ} (hn : ∀ a, 0 ≤ N a)
    {actE : W → E → W → E} {actF : W → F → W → F}
    {S M₀ : E → ℝ} {S' M₁ : F → ℝ} (e : NormFormulas N actE S M₀)
    (f : NormFormulas N actF S' M₁)
    {T : E → F} (commute : ∀ a y b, T (actE a y b) = actF a (T y) b)
    {C : ℝ} (hc : 0 < C) :
    boundedBy S S' T C ↔ boundedBy M₀ M₁ T C := by
  constructor
  · intro h y
    apply (f.test (T y)).2
    rintro _ ⟨a,b,ha,hb,rfl⟩
    rw [← commute]
    exact (h _).trans (mul_le_mul_of_nonneg_left
      ((e.test y).1 ⟨a,b,ha,hb,rfl⟩) hc.le)
  · intro h x
    rw [mul_comm,← div_le_iff₀ hc]
    apply (e.factor x).2
    rintro _ ⟨a,y,b,rfl,rfl⟩
    rw [div_le_iff₀ hc,commute]
    calc
      _ ≤ N a * M₁ (T y) * N b := (f.factor _).1 ⟨a,T y,b,rfl,rfl⟩
      _ ≤ N a * (C * M₀ y) * N b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h y) (hn a)) (hn b)
      _ = _ := by ring

def induced (A : E → ℝ) (B : F → ℝ) (T : E → F) :=
  sInf {C : ℝ | 0 < C ∧ boundedBy A B T C}

theorem sameInduced {N : W → ℝ} (hn : ∀ a, 0 ≤ N a)
    {actE : W → E → W → E} {actF : W → F → W → F}
    {S M₀ : E → ℝ} {S' M₁ : F → ℝ} (e : NormFormulas N actE S M₀)
    (f : NormFormulas N actF S' M₁)
    {T : E → F} (commute : ∀ a y b, T (actE a y b) = actF a (T y) b) :
    induced S S' T = induced M₀ M₁ T := by
  unfold induced
  congr 1
  ext C
  exact and_congr_right (fun hc => sameBounds hn e f commute hc)

variable {m n : ℕ}

def sandwich (a : M (Fin m)) (X : Blocks n (Fin m)) (b : M (Fin m)) :=
  bd (fun _ => a) * X * bd (fun _ => b)

theorem sandwichSign (a : M (Fin m)) (X : Blocks n (Fin m)) (b : M (Fin m)) :
    reflect (sandwich a X b) = sandwich a (reflect X) b := by
  apply by_blocks
  intro i j
  rw [sandwich,sandwich,bd_right,bd_left,reflect,block_of,bd_right,bd_left,reflect,block_of]
  split <;> simp

theorem operatorLevel {N : M (Fin m) → ℝ} (hn : ∀ a, 0 ≤ N a)
    {S M₀ : Blocks n (Fin m) → ℝ} (h : NormFormulas N sandwich S M₀) :
    induced S S reflect = induced M₀ M₀ reflect :=
  sameInduced hn h h sandwichSign

end LEMA.EditionTwo

#print axioms LEMA.EditionTwo.sameBounds
#print axioms LEMA.EditionTwo.sameInduced
#print axioms LEMA.EditionTwo.sandwichSign
#print axioms LEMA.EditionTwo.operatorLevel
