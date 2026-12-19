import Compatibility.SchurHollowDefs
import Compatibility.SchurReflection

open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.SchurSmall
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection

variable {d : ℕ}

private theorem conj_self (z : ℂ) : conj z*z = (mag z : ℂ) := by
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, mag] <;> ring

private theorem moment_entries (X : Sq d) :
    moment X = ∑ i, ∑ j, mag ((Xᴴ*X) i j) := by
  let G := Xᴴ*X
  have herm : Gᴴ=G := isHermitian_conjTranspose_mul_self X
  have h (i j : Fin d) : conj (G j i)=G i j :=
    congrArg (fun M : Sq d => M i j) herm
  have prod (i j : Fin d) : (G i j * G j i).re = mag (G i j) := by
    rw [← h j i, mul_comm, conj_self, Complex.ofReal_re]
  change (G^2).trace.re=∑ i, ∑ j, mag (G i j)
  simp [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, prod]

theorem adj_moment (X : Sq d) : moment Xᴴ = moment X := by
  have cycle : ((X*Xᴴ)^2).trace = ((Xᴴ*X)^2).trace := by
    calc
      _ = (X*(Xᴴ*(X*Xᴴ))).trace := by simp only [pow_two, Matrix.mul_assoc]
      _ = ((Xᴴ*(X*Xᴴ))*X).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [pow_two, Matrix.mul_assoc]
  simp [moment, cycle]

private def mix (A : Sq d) (w : Fin d → ℂ) (i j : Fin d) :=
  conj (w i)*A i j + conj (A j i)*w j

def joined (A : Sq d) (w : Fin d → ℂ) := A + Matrix.diagonal w

private theorem gram_entry (A : Sq d) (w : Fin d → ℂ) (ha : ∀ i, A i i=0) (i j : Fin d) :
    ((joined A w)ᴴ*(joined A w)) i j =
      if i=j then ((col A i+mag (w i) : ℝ) : ℂ) else off A i j + mix A w i j := by
  have diag_gram (v : Fin d) : (Aᴴ*A) v v = ((col A v : ℝ) : ℂ) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, col, conj_self, Complex.ofReal_sum]
  unfold joined
  rw [Matrix.conjTranspose_add, Matrix.diagonal_conjTranspose, add_mul, mul_add, mul_add,
    Matrix.diagonal_mul_diagonal]
  by_cases e : i=j
  · subst j
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply, ha,
      diag_gram, conj_self, Pi.star_apply]
  · simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply, off, mix, e,
      Pi.star_apply]; ring

/-- Diagonal column energies and the remaining Gram entries for a hollow exterior. -/
theorem joined_moment_split (A : Sq d) (w : Fin d → ℂ) (ha : ∀ i,A i i=0) :
    moment (joined A w)=(∑ i,(col A i+mag (w i))^2)+
      ∑ i,∑ j,mag (off A i j+(conj (w i)*A i j+conj (A j i)*w j)) := by
  have castMag (r : ℝ) : mag (r:ℂ)=r^2 := by simp only [mag,Complex.ofReal_re,Complex.ofReal_im,zero_pow (by decide : 2≠0),add_zero]
  rw [moment_entries]
  have entry (i j : Fin d) : mag (((joined A w)ᴴ*(joined A w)) i j)=
      (if j=i then (col A i+mag (w i))^2 else 0)+
        mag (off A i j+(conj (w i)*A i j+conj (A j i)*w j)) := by
    rw [gram_entry A w ha]
    by_cases h : i=j
    · subst j; rw [if_pos rfl,castMag]; simp [off,ha]
    · simp [h,Ne.symm h,mix]
  simp_rw [entry]
  simp [Finset.sum_add_distrib]

private theorem mag_pair (b v : ℂ) (u K : ℝ) (hK : 0≤K) :
    (1-K*u^2)*mag b+(1-K)*mag v ≤
      ((1+K*u)*mag (b+v)+(1-K*u)*mag (b-v))/2 := by
  simp only [mag, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  nlinarith only [mul_nonneg hK (sq_nonneg (u*b.re+v.re)),
    mul_nonneg hK (sq_nonneg (u*b.im+v.im))]

/-- Squared loss in the parallelogram identity for the two terms of the mixed Gram entry. -/
def edgeLoss (A : Sq d) (w : Fin d → ℂ) (i j : Fin d) : ℝ :=
  mag (conj (w i)*A i j-conj (A j i)*w j)

def edgeLossTotal (A : Sq d) (w : Fin d → ℂ) : ℝ := ∑ i,∑ j,edgeLoss A w i j

theorem edgeLoss_nonneg (A : Sq d) (w : Fin d → ℂ) (i j : Fin d) : 0≤edgeLoss A w i j :=
  mag_nonneg _

theorem edgeLossTotal_nonneg (A : Sq d) (w : Fin d → ℂ) : 0≤edgeLossTotal A w :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => edgeLoss_nonneg A w i j

theorem edgeLoss_le_total (A : Sq d) (w : Fin d → ℂ) (p q : Fin d) :
    edgeLoss A w p q≤edgeLossTotal A w := by
  calc
    _ ≤ ∑ j,edgeLoss A w p j := Finset.single_le_sum (fun j _ => edgeLoss_nonneg A w p j) (Finset.mem_univ q)
    _ ≤ ∑ i,∑ j,edgeLoss A w i j := Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg fun j _ => edgeLoss_nonneg A w i j) (Finset.mem_univ p)

def gramMass (A : Sq d) := ∑ i, ∑ j, mag (off A i j)
def rowEnergy (A : Sq d) := ∑ i, (row A i)^2
def rowWeight (A : Sq d) (w : Fin d → ℂ) := ∑ i, mag (w i)*row A i
def diagEnergy (A : Sq d) (w : Fin d → ℂ) := ∑ i, (col A i+mag (w i))^2

private theorem mix_exact (A : Sq d) (w : Fin d → ℂ) :
    (∑ i,∑ j,mag (mix A w i j))+edgeLossTotal A w = 4*rowWeight A w := by
  let f := fun i j => mag (w i)*mag (A i j)
  have parallelogram (a b : ℂ) : mag (a+b)+mag (a-b)=2*(mag a+mag b) := by
    simp only [mag,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    ring
  have term (i j : Fin d) : mag (mix A w i j)+edgeLoss A w i j=2*(f i j+f j i) := by
    simpa [mix,edgeLoss,f,mul_comm] using parallelogram (conj (w i)*A i j) (conj (A j i)*w j)
  have hf : (∑ i,∑ j,f i j)=rowWeight A w := by simp [f,rowWeight,row,Finset.mul_sum]
  calc
    _ = ∑ i,∑ j,(mag (mix A w i j)+edgeLoss A w i j) := by simp only [edgeLossTotal, Finset.sum_add_distrib]
    _ = ∑ i,∑ j,2*(f i j+f j i) := by simp only [term]
    _ = 2*((∑ i,∑ j,f i j)+(∑ i,∑ j,f j i)) := by
      simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add]
    _ = _ := by rw [Finset.sum_comm (f := fun i j => f j i),hf]; ring

private theorem orient_retained (A : Sq d) (w : Fin d → ℂ) (ha : ∀ i, A i i=0)
    (K u : ℝ) (hK : 1≤K) :
    diagEnergy A w+(1-K*u^2)*gramMass A-4*(K-1)*rowWeight A w+(K-1)*edgeLossTotal A w ≤
      ((1+K*u)*moment (joined A w)+(1-K*u)*moment (joined A (-w)))/2 := by
  let g := fun (w' : Fin d → ℂ) i j => mag (((joined A w')ᴴ*(joined A w')) i j)
  let diagTerm := fun (i j : Fin d) => if i=j then (col A i+mag (w i))^2 else 0
  have pt (i j : Fin d) :
      diagTerm i j+(1-K*u^2)*mag (off A i j)+(1-K)*mag (mix A w i j) ≤
      ((1+K*u)*g w i j+(1-K*u)*g (-w) i j)/2 := by
    by_cases e : i=j
    · subst j
      have mr (a : ℝ) : mag (a:ℂ)=a^2 := by simp only [mag,Complex.ofReal_re,Complex.ofReal_im]; ring
      have mn (z : ℂ) : mag (-z)=mag z := by simp [mag]
      simp only [diagTerm, if_pos rfl, g, gram_entry A _ ha, off, mix, ha,
        map_zero, zero_mul, mul_zero, add_zero, mag_zero, Pi.neg_apply, mn, mr, ite_true, eq_self]
      ring_nf; exact le_rfl
    · have hn : mix A (-w) i j = -(mix A w i j) := by
        simp [mix, add_comm]
      simpa [g, gram_entry, ha, diagTerm, e, hn, sub_eq_add_neg] using
        mag_pair (off A i j) (mix A w i j) u K (by linarith)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => pt i j
  have hs (v : Fin d → ℂ) : (∑ i, ∑ j, g v i j)=moment (joined A v) :=
    (moment_entries _).symm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at h
  rw [hs, hs] at h
  have hh : (∑ i, ∑ j, diagTerm i j)=diagEnergy A w := by simp [diagTerm, diagEnergy]
  rw [hh] at h
  unfold gramMass
  have bal := congrArg (fun z : ℝ => (K-1)*z) (mix_exact A w)
  dsimp only at bal
  linarith only [h,bal]

private theorem orient (A : Sq d) (w : Fin d → ℂ) (ha : ∀ i,A i i=0)
    (K u : ℝ) (hK : 1≤K) :
    diagEnergy A w+(1-K*u^2)*gramMass A-4*(K-1)*rowWeight A w ≤
      ((1+K*u)*moment (joined A w)+(1-K*u)*moment (joined A (-w)))/2 := by
  linarith only [orient_retained A w ha K u hK,
    mul_nonneg (sub_nonneg.mpr hK) (edgeLossTotal_nonneg A w)]

/-- At the dual parameter t=1, both squared deviations and both mixed Gram losses
remain available in full for any parameter u. -/
theorem dual_slack_bound (A : Sq d) (w : Fin d → ℂ) (ha : ∀ i,A i i=0) (u : ℝ) :
    (∑ i,(mag (w i)-row A i)^2)+(∑ i,(mag (w i)-col A i)^2)+
      edgeLossTotal A w+edgeLossTotal Aᴴ (fun i => conj (w i))-
      (2*u^2-1)*(gramMass A+gramMass Aᴴ) ≤
      (1+2*u)*moment (joined A w)+(1-2*u)*moment (joined A (-w)) := by
  have hadj (v : Fin d → ℂ) : (joined A v)ᴴ=joined Aᴴ (fun i => conj (v i)) := by
    simp [joined,Matrix.diagonal_conjTranspose]
  have hadjn : (joined A (-w))ᴴ=joined Aᴴ (-(fun i => conj (w i))) := by
    rw [hadj]; congr 1
  have h₁ := orient_retained A w ha 2 u (by norm_num)
  have h₂ := orient_retained Aᴴ (fun i => conj (w i)) (by simp [Matrix.conjTranspose_apply,ha]) 2 u (by norm_num)
  rw [← hadj,← hadjn,adj_moment,adj_moment] at h₂
  have hc (i : Fin d) : col Aᴴ i = row A i := by simp [col,row,Matrix.conjTranspose_apply]
  have hr (i : Fin d) : row Aᴴ i = col A i := by simp [col,row,Matrix.conjTranspose_apply]
  have bal : diagEnergy A w+diagEnergy Aᴴ (fun i => conj (w i))-
      4*(rowWeight A w+rowWeight Aᴴ (fun i => conj (w i))) =
      (∑ i,(mag (w i)-row A i)^2)+(∑ i,(mag (w i)-col A i)^2) := by
    dsimp only [diagEnergy,rowWeight]
    simp only [hc,hr,mag_conj]
    rw [mul_add]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith only [bal,h₁,h₂]

/-- The symmetrized estimate keeps the *actual* off-diagonal Gram mass on each side. -/
theorem dual_bound (A : Sq d) (w : Fin d → ℂ) (ha : ∀ i, A i i=0)
    (t u : ℝ) (ht : 0≤t) :
    (1-t^2)*(rowEnergy A+rowEnergy Aᴴ) -
        (((t+3)/2)*u^2-1)*(gramMass A+gramMass Aᴴ) ≤
      (1+((t+3)/2)*u)*moment (joined A w)+(1-((t+3)/2)*u)*moment (joined A (-w)) := by
  let K := (t+3)/2
  have hK : 1≤K := by dsimp [K]; linarith
  have hadj (v : Fin d → ℂ) : (joined A v)ᴴ = joined Aᴴ (fun i => conj (v i)) := by
    simp [joined, Matrix.diagonal_conjTranspose]
  have hadjn : (joined A (-w))ᴴ = joined Aᴴ (-(fun i => conj (w i))) := by
    rw [hadj]; congr 1
  have h₁ := orient A w ha K u hK
  have h₂ := orient Aᴴ (fun i => conj (w i)) (by simp [Matrix.conjTranspose_apply, ha]) K u hK
  rw [← hadj, ← hadjn, adj_moment, adj_moment] at h₂
  have hc (i : Fin d) : col Aᴴ i = row A i := by simp [col, row, Matrix.conjTranspose_apply]
  have hr (i : Fin d) : row Aᴴ i = col A i := by simp [col, row, Matrix.conjTranspose_apply]
  have bal : (1-t^2)*(rowEnergy A+rowEnergy Aᴴ) ≤
      diagEnergy A w+diagEnergy Aᴴ (fun i => conj (w i))-
      4*(K-1)*(rowWeight A w+rowWeight Aᴴ (fun i => conj (w i))) := by
    dsimp only [K, rowEnergy, diagEnergy, rowWeight]
    simp only [hc, hr, mag_conj]
    rw [mul_add, mul_add]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [sq_nonneg (mag (w i)-t*col A i), sq_nonneg (mag (w i)-t*row A i)]
  change _ ≤ (1+K*u)*_+(1-K*u)*_
  change (1-t^2)*_-(K*u^2-1)*_ ≤ _
  linarith only [bal, h₁, h₂]

end LEMA.SchurSmall
