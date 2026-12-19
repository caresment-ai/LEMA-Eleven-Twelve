import Compatibility.SchurHollowDual

open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.SchurSmall
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection

variable {d : ℕ}

/-! A tunable dual certificate. Rescale just the diagonal and retain both
diagonal deviations and the two mixed losses. The comparison on the right
always concerns the original matrix. -/

def diagonalCost (A : Sq d) (w : Fin d → ℂ) : ℝ :=
  (∑ i,(mag (w i)-row A i)^2)+(∑ i,(mag (w i)-col A i)^2)+
    edgeLossTotal A w+edgeLossTotal Aᴴ (fun i => conj (w i))

def dilate (c : ℝ) (w : Fin d → ℂ) := fun i => (c:ℂ)*w i

private theorem scale_mag (c : ℝ) (z : ℂ) : mag ((c:ℂ)*z)=c^2*mag z := by
  rw [mag_mul]
  have e : mag (c:ℂ)=c^2 := by simp [mag]
  rw [e]

theorem edge_scale (A : Sq d) (w : Fin d → ℂ) (c : ℝ) :
    edgeLossTotal A (dilate c w)=c^2*edgeLossTotal A w := by
  have cell (i j : Fin d) : edgeLoss A (dilate c w) i j=c^2*edgeLoss A w i j := by
    unfold edgeLoss
    rw [← scale_mag]
    simp only [dilate,map_mul,Complex.conj_ofReal]
    congr 1
    ring
  simp only [edgeLossTotal,cell,Finset.mul_sum]

private def mixed159 (A : Sq d) (w : Fin d → ℂ) (i j : Fin d) :=
  conj (w i)*A i j + conj (A j i)*w j

private theorem mixed_exact159 (A : Sq d) (w : Fin d → ℂ) :
    (∑ i,∑ j,mag (mixed159 A w i j))+edgeLossTotal A w = 4*rowWeight A w := by
  let f := fun i j => mag (w i)*mag (A i j)
  have parallelogram (a b : ℂ) : mag (a+b)+mag (a-b)=2*(mag a+mag b) := by
    simp only [mag,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    ring
  have term (i j : Fin d) : mag (mixed159 A w i j)+edgeLoss A w i j=2*(f i j+f j i) := by
    simpa [mixed159,edgeLoss,f,mul_comm] using parallelogram (conj (w i)*A i j) (conj (A j i)*w j)
  have hf : (∑ i,∑ j,f i j)=rowWeight A w := by simp [f,rowWeight,row,Finset.mul_sum]
  calc
    _ = ∑ i,∑ j,(mag (mixed159 A w i j)+edgeLoss A w i j) := by simp only [edgeLossTotal, Finset.sum_add_distrib]
    _ = ∑ i,∑ j,2*(f i j+f j i) := by simp only [term]
    _ = 2*((∑ i,∑ j,f i j)+(∑ i,∑ j,f j i)) := by
      simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add]
    _ = _ := by rw [Finset.sum_comm (f := fun i j => f j i),hf]; ring


private theorem oriented159 (A : Sq d) (w : Fin d → ℂ) (ha : ∀ i,A i i=0)
    (K u : ℝ) (hK : 1≤K) :
    diagEnergy A w+(1-K*u^2)*gramMass A-4*(K-1)*rowWeight A w+(K-1)*edgeLossTotal A w ≤
      ((1+K*u)*moment (joined A w)+(1-K*u)*moment (joined A (-w)))/2 := by
  let g (v : Fin d → ℂ) (i j : Fin d) := mag (off A i j+mixed159 A v i j)
  have pair (x y : ℂ) : (1-K*u^2)*mag x+(1-K)*mag y ≤
      ((1+K*u)*mag (x+y)+(1-K*u)*mag (x-y))/2 := by
    have kn : 0≤K := by linarith
    simp only [mag,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    nlinarith only [mul_nonneg kn (sq_nonneg (u*x.re+y.re)),
      mul_nonneg kn (sq_nonneg (u*x.im+y.im))]
  have cell (i j : Fin d) :
      (1-K*u^2)*mag (off A i j)+(1-K)*mag (mixed159 A w i j)≤
      ((1+K*u)*g w i j+(1-K*u)*g (-w) i j)/2 := by
    have hn : mixed159 A (-w) i j = -(mixed159 A w i j) := by simp [mixed159,add_comm]
    simpa only [g,hn,sub_eq_add_neg] using pair (off A i j) (mixed159 A w i j)
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => cell i j
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div] at h
  have split (v : Fin d → ℂ) : moment (joined A v)=diagEnergy A v+∑ i,∑ j,g v i j :=
    joined_moment_split A v ha
  have neg : diagEnergy A (-w)=diagEnergy A w := by
    have m (z : ℂ) : mag (-z)=mag z := by simp [mag]
    simp only [diagEnergy,Pi.neg_apply,m]
  have bal := congrArg (fun z : ℝ => (K-1)*z) (mixed_exact159 A w)
  dsimp only at bal
  rw [split,split,neg]
  unfold gramMass
  linarith only [h,bal]

set_option maxHeartbeats 2400000 in
/-- For t c² = 1 and 0 < t ≤ 1, all costs for the rescaled diagonal
are retained with coefficient t². No improvement assumption on that
auxiliary diagonal is needed. -/
theorem rescaled_dual (A : Sq d) (w : Fin d → ℂ) (ha : ∀ i,A i i=0)
    (t c u : ℝ) (lo : 0<t) (hi : t≤1) (scale : t*c^2=1) :
    let K := (t+3)/2
    t^2*diagonalCost A (dilate c w) + (1-t^2)*(rowEnergy A+rowEnergy Aᴴ) -
      (K*u^2-1)*(gramMass A+gramMass Aᴴ) ≤
      (1+K*u)*moment (joined A w)+(1-K*u)*moment (joined A (-w)) := by
  let K := (t+3)/2
  have hK : 1≤K := by dsimp only [K]; linarith
  have hadj (v : Fin d → ℂ) : (joined A v)ᴴ=joined Aᴴ (fun i => conj (v i)) := by
    simp [joined, Matrix.diagonal_conjTranspose]
  have hadjn : (joined A (-w))ᴴ=joined Aᴴ (-(fun i => conj (w i))) := by
    rw [hadj]; congr 1
  have h₁ := oriented159 A w ha K u hK
  have h₂ := oriented159 Aᴴ (fun i => conj (w i)) (by simp [Matrix.conjTranspose_apply,ha]) K u hK
  rw [← hadj,← hadjn,adj_moment,adj_moment] at h₂
  have hc (i : Fin d) : col Aᴴ i = row A i := by simp [col,row,Matrix.conjTranspose_apply]
  have hr (i : Fin d) : row Aᴴ i = col A i := by simp [col,row,Matrix.conjTranspose_apply]
  have one (i : Fin d) (a : ℝ) :
      t^2*(mag (dilate c w i)-a)^2=(mag (w i)-t*a)^2 := by
    rw [← mul_pow,dilate,scale_mag,mul_sub,← mul_assoc,scale,one_mul]
  have bal : diagEnergy A w+diagEnergy Aᴴ (fun i => conj (w i))-
      4*(K-1)*(rowWeight A w+rowWeight Aᴴ (fun i => conj (w i))) =
      (1-t^2)*(rowEnergy A+rowEnergy Aᴴ)+
      t^2*((∑ i,(mag (dilate c w i)-row A i)^2)+(∑ i,(mag (dilate c w i)-col A i)^2)) := by
    dsimp only [diagEnergy,rowWeight,rowEnergy,K]
    simp only [hc,hr,mag_conj]
    rw [mul_add (4*((t+3)/2-1)),mul_add (1-t^2),mul_add (t^2)]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [one,one]
    ring
  have adjScale : (fun i => conj (dilate c w i))=dilate c (fun i => conj (w i)) := by
    funext i; simp [dilate]
  have k : t^2*c^2≤K-1 := by
    rw [sq,mul_assoc,scale,mul_one]
    dsimp only [K]; linarith
  have loss (B : Sq d) (v : Fin d → ℂ) := mul_le_mul_of_nonneg_right k (edgeLossTotal_nonneg B v)
  change t^2*diagonalCost A (dilate c w) + (1-t^2)*(rowEnergy A+rowEnergy Aᴴ) -
      (K*u^2-1)*(gramMass A+gramMass Aᴴ) ≤
      (1+K*u)*moment (joined A w)+(1-K*u)*moment (joined A (-w))
  unfold diagonalCost
  rw [adjScale,edge_scale,edge_scale]
  linarith only [bal,h₁,h₂,loss A w,loss Aᴴ (fun i => conj (w i))]

end LEMA.SchurSmall
