import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
noncomputable section
namespace LEMA.PathEnergy

set_option maxHeartbeats 1000000 in
/-- Weighted inequality for one path, with weights determined by the
number of times its edges occur in the sum over ordered pairs. -/
theorem path_square (N t W x a b c : ℝ) (hn : 2≤N) (nn : 0≤W)
    (bound : W≤x+t*(a+b+c)) :
    2*(N-1)*W^2 ≤ (N-1+2*t^2)*(2*x^2+2*N*a^2+N*(N-1)*b^2+2*N*c^2) := by
  have hp : 0<N-1 := by linarith
  have hN : 0<N := by linarith
  have sq := pow_le_pow_left₀ nn bound 2
  have cert : (N-1+2*t^2)*(2*x^2+2*N*a^2+N*(N-1)*b^2+2*N*c^2) -
      2*(N-1)*(x+t*(a+b+c))^2 = (2*t*x-(N-1)*(a+b+c))^2 +
      (N-1+2*t^2)*(N*(a-c)^2+((a+c)-(N-1)*b)^2) := by ring
  have h : 0 ≤ (N-1+2*t^2)*(2*x^2+2*N*a^2+N*(N-1)*b^2+2*N*c^2) -
      2*(N-1)*(x+t*(a+b+c))^2 := by
    rw [cert]
    positivity
  linarith only [h, mul_le_mul_of_nonneg_left sq (show 0≤2*(N-1) by positivity)]

variable {ι : Type*}

/-- Remove the diagonal from the common term and both endpoint costs.
Only nonnegativity is required for the unused middle diagonal. -/
theorem off_diagonal_sum (F : Finset ι) (N : ℝ) (card : (F.card:ℝ)=N)
    (x : ℝ) (a c : ι → ℝ) (b : ι → ι → ℝ) (diag : ∀ i, 0≤b i i)
    (cell : ∀ k ∈ F, ∀ l ∈ F, l≠k → x≤a k+b k l+c l) :
    N*(N-1)*x ≤ (N-1)*(∑ k ∈ F,a k)+(∑ k ∈ F,∑ l ∈ F,b k l)+(N-1)*(∑ l ∈ F,c l) := by
  classical
  let y (k l : ι) := x-a k-c l
  have step (k : ι) (hk : k∈F) (l : ι) (hl : l∈F) :
      y k l-(if l=k then y k k else 0)≤b k l := by
    by_cases eq : l=k
    · subst l
      rw [if_pos rfl,sub_self]
      exact diag k
    rw [if_neg eq,sub_zero]
    dsimp only [y]
    linarith only [cell k hk l hl eq]
  have line (k : ι) (hk : k∈F) :
      (N-1)*x-(N-1)*a k+c k-(∑ l ∈ F,c l)≤∑ l ∈ F,b k l := by
    have d := Finset.sum_le_sum (s:=F) (step k hk)
    simp [y,Finset.sum_sub_distrib,hk,card] at d
    linarith only [d]
  have total := Finset.sum_le_sum (s:=F) line
  simp [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,card] at total
  linarith only [total]

set_option maxHeartbeats 1400000 in
/-- For N auxiliary sites the coefficient of E is 1/2 + t²/(N-1).
Here W can already include the separation of the marked edge. -/
theorem path_energy_bound (F : Finset ι) (N : ℝ) (card : (F.card:ℝ)=N)
    (hn : 2≤N) (t W x : ℝ) (a c : ι → ℝ) (b : ι → ι → ℝ) (E : ℝ)
    (nn : 0≤W) (paths : ∀ k ∈ F, ∀ l ∈ F, l≠k → W≤x+t*(a k+b k l+c l))
    (budget : 2*x^2+2*(∑ k ∈ F,(a k)^2)+(∑ k ∈ F,∑ l ∈ F,(b k l)^2)+
      2*(∑ l ∈ F,(c l)^2)≤E) :
    2*(N-1)*W^2 ≤ (N-1+2*t^2)*E := by
  have hp : 0<N-1 := by linarith
  have hN : 0<N := by linarith
  let H := N-1+2*t^2
  have hH : 0<H := by dsimp only [H]; positivity
  let z := 2*(N-1)*W^2-H*(2*x^2)
  have total := off_diagonal_sum F N card z
    (fun k => H*(2*N)*(a k)^2) (fun l => H*(2*N)*(c l)^2)
    (fun k l => H*(N*(N-1))*(b k l)^2) (fun _ => by positivity) (by
      intro k hk l hl ne
      have pay := path_square N t W x (a k) (b k l) (c l) hn nn (paths k hk l hl ne)
      dsimp only [z,H]
      linarith only [pay])
  simp only [← Finset.mul_sum] at total
  apply le_of_mul_le_mul_left _ (show 0<N*(N-1) by positivity)
  have scale := mul_le_mul_of_nonneg_left budget (show 0≤H*(N*(N-1)) by positivity)
  dsimp only [z,H] at total scale
  linarith only [total,scale]

set_option maxHeartbeats 1200000 in
/-- Sharpness in the scalar model for every finite set of size at least
two. The data need not be residuals of any single Schur multiplier. -/
theorem path_energy_attained (F : Finset ι) (N : ℝ) (card : (F.card:ℝ)=N)
    (hn : 2≤N) (t : ℝ) (ht : 0≤t) :
    ∃ (W x E : ℝ) (a c : ι → ℝ) (b : ι → ι → ℝ),
      0<W ∧ 0≤x ∧ 0<E ∧ (∀ i, 0≤a i ∧ 0≤c i) ∧ (∀ i j, 0≤b i j) ∧
      (∀ k ∈ F, ∀ l ∈ F, l≠k → W=x+t*(a k+b k l+c l)) ∧
      2*x^2+2*(∑ k ∈ F,(a k)^2)+(∑ k ∈ F,∑ l ∈ F,(b k l)^2)+
        2*(∑ l ∈ F,(c l)^2)=E ∧
      2*(N-1)*W^2=(N-1+2*t^2)*E := by
  classical
  have hp : 0<N-1 := by linarith
  have hN : 0<N := by linarith
  let b (k l : ι) := if l=k then 0 else 2*t
  have line (k : ι) (hk : k∈F) : (∑ l ∈ F,(b k l)^2)=(N-1)*(2*t)^2 := by
    have cell (l : ι) : (b k l)^2=(2*t)^2-(if l=k then (2*t)^2 else 0) := by
      by_cases e : l=k <;> simp [b,e]
    simp only [cell,Finset.sum_sub_distrib]
    simp [card,hk]
    ring
  have mid : (∑ k ∈ F,∑ l ∈ F,(b k l)^2)=N*((N-1)*(2*t)^2) := by
    rw [Finset.sum_congr rfl line]
    simp [card]
  refine ⟨N*(N-1+2*t^2),N*(N-1),2*N^2*(N-1)*(N-1+2*t^2),
    fun _ => (N-1)*t,fun _ => (N-1)*t,b,by positivity,by positivity,by positivity,
    fun _ => ⟨by positivity,by positivity⟩,?_,?_,?_,?_⟩
  · intro i j
    dsimp only [b]
    split <;> positivity
  · intro k _ l _ ne
    rw [show b k l=2*t by simp [b,ne]]
    ring
  · rw [mid]
    simp only [Finset.sum_const,nsmul_eq_mul,card]
    ring
  · ring

end LEMA.PathEnergy
