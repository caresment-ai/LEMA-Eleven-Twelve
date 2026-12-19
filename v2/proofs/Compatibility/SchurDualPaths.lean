import Compatibility.SchurRescaledDual
import Compatibility.SchurSmall
import Compatibility.SchurPathEnergy

open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.SchurSmall.DualPaths
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection

variable {d : ℕ}
set_option maxHeartbeats 2000000

def mixed (A : Sq d) (w : Fin d → ℂ) (i j : Fin d) :=
  conj (w i)*A i j + conj (A j i)*w j

private theorem mixed_exact (A : Sq d) (w : Fin d → ℂ) :
    (∑ i,∑ j,mag (mixed A w i j))+edgeLossTotal A w = 4*rowWeight A w := by
  let f := fun i j => mag (w i)*mag (A i j)
  have parallelogram (a b : ℂ) : mag (a+b)+mag (a-b)=2*(mag a+mag b) := by
    simp only [mag,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    ring
  have term (i j : Fin d) : mag (mixed A w i j)+edgeLoss A w i j=2*(f i j+f j i) := by
    simpa [mixed,edgeLoss,f,mul_comm] using parallelogram (conj (w i)*A i j) (conj (A j i)*w j)
  have hf : (∑ i,∑ j,f i j)=rowWeight A w := by simp [f,rowWeight,row,Finset.mul_sum]
  calc
    _ = ∑ i,∑ j,(mag (mixed A w i j)+edgeLoss A w i j) := by simp only [edgeLossTotal, Finset.sum_add_distrib]
    _ = ∑ i,∑ j,2*(f i j+f j i) := by simp only [term]
    _ = 2*((∑ i,∑ j,f i j)+(∑ i,∑ j,f j i)) := by
      simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add]
    _ = _ := by rw [Finset.sum_comm (f := fun i j => f j i),hf]; ring


def residue (A : Sq d) (w : Fin d → ℂ) (u : ℝ) (i j : Fin d) : ℂ :=
  (u:ℂ)*off A i j+mixed A w i j

def squares (A : Sq d) (w : Fin d → ℂ) (u : ℝ) :=
  ∑ i,∑ j,mag (residue A w u i j)

private theorem oriented (A : Sq d) (w : Fin d → ℂ) (ha : ∀ i,A i i=0)
    (K u : ℝ) :
    diagEnergy A w+(1-K*u^2)*gramMass A-4*(K-1)*rowWeight A w+(K-1)*edgeLossTotal A w+K*squares A w u =
      ((1+K*u)*moment (joined A w)+(1-K*u)*moment (joined A (-w)))/2 := by
  let g (v : Fin d → ℂ) (i j : Fin d) := mag (off A i j+mixed A v i j)
  have pair (x y : ℂ) : (1-K*u^2)*mag x+(1-K)*mag y+K*mag ((u:ℂ)*x+y) =
      ((1+K*u)*mag (x+y)+(1-K*u)*mag (x-y))/2 := by
    simp only [mag,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have cell (i j : Fin d) :
      (1-K*u^2)*mag (off A i j)+(1-K)*mag (mixed A w i j)+K*mag (residue A w u i j)=
      ((1+K*u)*g w i j+(1-K*u)*g (-w) i j)/2 := by
    have hn : mixed A (-w) i j = -(mixed A w i j) := by simp [mixed,add_comm]
    simpa only [g,hn,sub_eq_add_neg,residue] using pair (off A i j) (mixed A w i j)
  have h := congrArg (fun f : Fin d → Fin d → ℝ => ∑ i,∑ j,f i j)
    (funext fun i => funext fun j => cell i j)
  dsimp only at h
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div] at h
  have split (v : Fin d → ℂ) : moment (joined A v)=diagEnergy A v+∑ i,∑ j,g v i j :=
    joined_moment_split A v ha
  have neg : diagEnergy A (-w)=diagEnergy A w := by
    have m (z : ℂ) : mag (-z)=mag z := by simp [mag]
    simp only [diagEnergy,Pi.neg_apply,m]
  have bal := congrArg (fun z : ℝ => (K-1)*z) (mixed_exact A w)
  dsimp only at bal
  rw [split,split,neg]
  unfold gramMass squares
  linarith only [h,bal]

def deviation (A : Sq d) (w : Fin d → ℂ) (t : ℝ) :=
  (∑ i,(mag (w i)-t*row A i)^2)+(∑ i,(mag (w i)-t*col A i)^2)

def links (A : Sq d) (w : Fin d → ℂ) :=
  edgeLossTotal A w+edgeLossTotal Aᴴ (fun i => conj (w i))

def remainder (A : Sq d) (w : Fin d → ℂ) (u : ℝ) :=
  squares A w u+squares Aᴴ (fun i => conj (w i)) u

def cost (A : Sq d) (w : Fin d → ℂ) (t u : ℝ) :=
  deviation A w t+(t+1)/2*links A w+(t+3)/2*remainder A w u

def margin (A : Sq d) (w : Fin d → ℂ) (t u : ℝ) :=
  let K := (t+3)/2
  (1+K*u)*moment (joined A w)+(1-K*u)*moment (joined A (-w)) -
  ((1-t^2)*(rowEnergy A+rowEnergy Aᴴ) - (K*u^2-1)*(gramMass A+gramMass Aᴴ))

set_option maxHeartbeats 2400000 in
/-- Exact defect before any choice of scale, also for t > 1. -/
theorem dual_identity (A : Sq d) (w : Fin d → ℂ) (ha : ∀ i,A i i=0)
    (t u : ℝ) : margin A w t u = cost A w t u := by
  let K := (t+3)/2
  have hadj (v : Fin d → ℂ) : (joined A v)ᴴ=joined Aᴴ (fun i => conj (v i)) := by
    simp [joined, Matrix.diagonal_conjTranspose]
  have hadjn : (joined A (-w))ᴴ=joined Aᴴ (-(fun i => conj (w i))) := by
    rw [hadj]; congr 1
  have h₁ := oriented A w ha K u
  have h₂ := oriented Aᴴ (fun i => conj (w i)) (by simp [Matrix.conjTranspose_apply,ha]) K u
  rw [← hadj,← hadjn,adj_moment,adj_moment] at h₂
  have hc (i : Fin d) : col Aᴴ i = row A i := by simp [col,row,Matrix.conjTranspose_apply]
  have hr (i : Fin d) : row Aᴴ i = col A i := by simp [col,row,Matrix.conjTranspose_apply]
  have bal : diagEnergy A w+diagEnergy Aᴴ (fun i => conj (w i))-
      4*(K-1)*(rowWeight A w+rowWeight Aᴴ (fun i => conj (w i))) =
      (1-t^2)*(rowEnergy A+rowEnergy Aᴴ)+
      deviation A w t := by
    dsimp only [deviation,diagEnergy,rowWeight,rowEnergy,K]
    simp only [hc,hr,mag_conj]
    rw [mul_add (4*((t+3)/2-1)),mul_add (1-t^2)]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold margin cost links remainder
  dsimp only [K] at h₁ h₂ bal ⊢
  linarith only [bal,h₁,h₂]

theorem links_nn (A : Sq d) (w : Fin d → ℂ) : 0≤links A w :=
  add_nonneg (edgeLossTotal_nonneg _ _) (edgeLossTotal_nonneg _ _)

theorem deviation_nn (A : Sq d) (w : Fin d → ℂ) (t : ℝ) : 0≤deviation A w t :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem squares_nn (A : Sq d) (w : Fin d → ℂ) (u : ℝ) : 0≤squares A w u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mag_nonneg _

theorem remainder_nn (A : Sq d) (w : Fin d → ℂ) (u : ℝ) : 0≤remainder A w u :=
  add_nonneg (squares_nn _ _ _) (squares_nn _ _ _)

theorem cost_nn (A : Sq d) (w : Fin d → ℂ) (t u : ℝ) (ht : 0≤t) : 0≤cost A w t u := by
  exact add_nonneg (add_nonneg (deviation_nn _ _ _) (mul_nonneg (by positivity) (links_nn A w)))
    (mul_nonneg (by positivity) (remainder_nn A w u))

private theorem mag_vanish (z : ℂ) : mag z=0 ↔ z=0 := by
  have E : mag z=‖z‖^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; unfold mag; ring
  rw [E,sq_eq_zero_iff,norm_eq_zero]

private theorem sum_zero (f : Fin d → ℝ) (hf : ∀ i,0≤f i) :
    (∑ i,f i)=0 ↔ ∀ i,f i=0 := by
  constructor
  · intro h i
    exact le_antisymm ((Finset.single_le_sum (f:=f) (fun k _ => hf k) (Finset.mem_univ i)).trans h.le) (hf i)
  · intro h; exact Finset.sum_eq_zero fun i _ => h i

private theorem double_zero (f : Fin d → Fin d → ℝ) (hf : ∀ i j,0≤f i j) :
    (∑ i,∑ j,f i j)=0 ↔ ∀ i j,f i j=0 := by
  rw [sum_zero _ (fun i => Finset.sum_nonneg fun j _ => hf i j)]
  exact forall_congr' fun i => sum_zero _ (hf i)


theorem squares_zero (A : Sq d) (w : Fin d → ℂ) (u : ℝ) :
    squares A w u=0 ↔ ∀ i j,residue A w u i j=0 := by
  unfold squares
  rw [double_zero _ (fun _ _ => mag_nonneg _)]
  simp only [mag_vanish]

theorem remainder_zero (A : Sq d) (w : Fin d → ℂ) (u : ℝ) :
    remainder A w u=0 ↔ (∀ i j,residue A w u i j=0) ∧
      (∀ i j,residue Aᴴ (fun k => conj (w k)) u i j=0) := by
  rw [remainder,add_eq_zero_iff_of_nonneg (squares_nn _ _ _) (squares_nn _ _ _),
    squares_zero,squares_zero]


private theorem scale_mag (c : ℝ) (z : ℂ) : mag ((c:ℂ)*z)=c^2*mag z := by
  rw [mag_mul]
  have e : mag (c:ℂ)=c^2 := by simp [mag]
  rw [e]


theorem dilated_identity (A : Sq d) (w : Fin d → ℂ) (ha : ∀ i,A i i=0)
    (t c u : ℝ) (scale : t*c^2=1) :
    margin A w t u = t^2*deviation A (dilate c w) 1 +
      (t*(t+1)/2)*links A (dilate c w)+(t+3)/2*remainder A w u := by
  have one (i : Fin d) (a : ℝ) :
      t^2*(mag (dilate c w i)-1*a)^2=(mag (w i)-t*a)^2 := by
    rw [one_mul,← mul_pow,dilate,scale_mag,mul_sub,← mul_assoc,scale,one_mul]
  have dev : t^2*deviation A (dilate c w) 1=deviation A w t := by
    unfold deviation
    rw [mul_add]
    simp only [Finset.mul_sum,one]
  have adjScale : (fun i => conj (dilate c w i))=dilate c (fun i => conj (w i)) := by
    funext i; simp [dilate]
  rw [dev,dual_identity A w ha]
  unfold cost links
  rw [adjScale,edge_scale,edge_scale,← mul_add (c^2),← mul_assoc (t*(t+1)/2)]
  have he : t*(t+1)/2*c^2=(t+1)/2 := by
    calc
      _ = (t+1)/2*(t*c^2) := by ring
      _ = _ := by rw [scale,mul_one]
  rw [he]

theorem split_bound (A : Sq d) (w : Fin d → ℂ) (ha : ∀ i,A i i=0)
    (t c u : ℝ) (ht : 0<t) (scale : t*c^2=1) :
    t^2*deviation A (dilate c w) 1 + (t*(t+1)/2)*links A (dilate c w) ≤
      margin A w t u := by
  rw [dilated_identity A w ha t c u scale]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (remainder_nn _ _ _))

theorem equality_split (A : Sq d) (w : Fin d → ℂ) (ha : ∀ i,A i i=0)
    (t c u : ℝ) (ht : 0<t) (scale : t*c^2=1) :
    margin A w t u = t^2*deviation A (dilate c w) 1 +
      (t*(t+1)/2)*links A (dilate c w) ↔ remainder A w u=0 := by
  rw [dilated_identity A w ha t c u scale,add_eq_left,mul_eq_zero]
  have hk : (t+3)/2≠0 := by positivity
  simp only [hk,false_or]

theorem equality_l159 (A : Sq d) (w : Fin d → ℂ) (ha : ∀ i,A i i=0)
    (t c u : ℝ) (ht : 0<t) (hi : t≤1) (scale : t*c^2=1) :
    margin A w t u=t^2*diagonalCost A (dilate c w) ↔
      (t=1 ∨ links A (dilate c w)=0) ∧ remainder A w u=0 := by
  have form : diagonalCost A (dilate c w)=
      deviation A (dilate c w) 1+links A (dilate c w) := by
    simp only [diagonalCost,deviation,links,one_mul,add_assoc]
  have kb : 0≤t*(1-t)/2 := by
    have : 0≤1-t := by linarith
    positivity
  have hk : 0<(t+3)/2 := by positivity
  rw [dilated_identity A w ha t c u scale,form]
  constructor
  · intro h
    have e : t*(1-t)/2*links A (dilate c w)+(t+3)/2*remainder A w u=0 := by
      linarith only [h]
    obtain ⟨hl,hr⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg kb (links_nn _ _))
      (mul_nonneg hk.le (remainder_nn _ _ _))).mp e
    refine ⟨?_,(mul_eq_zero.mp hr).resolve_left hk.ne'⟩
    rcases mul_eq_zero.mp hl with he|he
    · left
      have z : t*(1-t)=0 := by linarith only [he]
      linarith only [(mul_eq_zero.mp z).resolve_left ht.ne']
    · exact Or.inr he
  · rintro ⟨h,hr⟩
    rw [hr]
    rcases h with e|e <;> rw [e] <;> ring

/-- Two sites suffice to force the edge coefficient. -/
def skew (c : ℝ) : Sq 2 := Matrix.of fun i j =>
  if i=j then 0 else if i=0 then (c:ℂ) else -(c:ℂ)

set_option maxHeartbeats 1500000 in
theorem skew_witness (c u : ℝ) :
    deviation (skew c) (dilate c (fun _ => 1)) 1=0 ∧
    links (skew c) (dilate c (fun _ => 1))=16*c^4 ∧
    remainder (skew c) (fun _ => 1) u=0 := by
  norm_num [deviation,links,remainder,squares,residue,off,mixed,edgeLossTotal,edgeLoss,
    Matrix.mul_apply,Matrix.conjTranspose_apply,row,col,Fin.sum_univ_two,skew,dilate,
    mag,Complex.mul_re,Complex.mul_im]; ring

/-- Necessary and sufficient conditions for one pair of coefficients to work
in all dimensions. The two tests separate the two costs. -/
theorem sharp_region (a b t c u : ℝ) (ht : 0<t) (scale : t*c^2=1) :
    (∀ (n : ℕ) (A : Sq n) (w : Fin n → ℂ), (∀ i,A i i=0) →
      a*deviation A (dilate c w) 1+b*links A (dilate c w)≤margin A w t u) ↔
      a≤t^2 ∧ b≤t*(t+1)/2 := by
  have hc : c≠0 := by intro h; rw [h] at scale; norm_num at scale
  constructor
  · intro all
    constructor
    · let A : Sq 1 := 0
      let w : Fin 1 → ℂ := fun _ => 1
      have h := all 1 A w (by simp [A])
      rw [dilated_identity A w (by simp [A]) t c u scale] at h
      have he : deviation A (dilate c w) 1=2*c^4 ∧ links A (dilate c w)=0 ∧
          remainder A w u=0 := by
        norm_num [deviation,A,w,dilate,links,edgeLossTotal,edgeLoss,remainder,squares,
          residue,mixed,off,row,col,mag]; ring
      rw [he.1,he.2.1,he.2.2] at h
      apply (mul_le_mul_iff_of_pos_right (show 0<2*c^4 by positivity)).mp
      linarith only [h]
    · have ha : ∀ i,skew c i i=0 := by simp [skew]
      have h := all 2 (skew c) (fun _ => 1) ha
      obtain ⟨e,f,g⟩ := skew_witness c u
      rw [dilated_identity _ _ ha t c u scale,e,f,g] at h
      apply (mul_le_mul_iff_of_pos_right (show 0<16*c^4 by positivity)).mp
      linarith only [h]
  · rintro ⟨ha,hb⟩ n A w hz
    exact (add_le_add (mul_le_mul_of_nonneg_right ha (deviation_nn _ _ _))
      (mul_le_mul_of_nonneg_right hb (links_nn _ _))).trans (split_bound A w hz t c u ht scale)



/-- Any path family with a verified budget can be inserted directly
in the exact defect. No division at a zero-energy endpoint. -/
theorem path_dual (A : Sq d) (w : Fin d → ℂ) (ha : ∀ i,A i i=0)
    (t u : ℝ) (ht : 0≤t) (F : Finset (Fin d)) (n : ℝ) (card : (F.card:ℝ)=n)
    (hn : 2≤n) (h W x : ℝ) (a c : Fin d → ℝ) (b : Fin d → Fin d → ℝ)
    (nn : 0≤W) (paths : ∀ k ∈ F, ∀ l ∈ F, l≠k → W≤x+h*(a k+b k l+c l))
    (budget : 2*x^2+2*(∑ k ∈ F,(a k)^2)+(∑ k ∈ F,∑ l ∈ F,(b k l)^2)+
      2*(∑ l ∈ F,(c l)^2)≤links A w) :
    (t+1)*(n-1)*W^2 ≤
      (n-1+2*h^2)*(margin A w t u-deviation A w t-(t+3)/2*remainder A w u) := by
  have e := LEMA.PathEnergy.path_energy_bound F n card hn h W x a c b (links A w) nn paths budget
  rw [dual_identity A w ha]
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left e (show 0≤(t+1)/2 by positivity)]

/-- Exact loss from using another scale t in the scalar lower bound
(1-t²)E + (1-2v²/(t+3))M + (t+1)H/2. -/
def scalarBound (t E M H v : ℝ) :=
  (1-t^2)*E + (1-2*v^2/(t+3))*M + (t+1)*H/2

theorem optimal_scale (s t E M H v : ℝ) (hs : 0≤s) (ht : 0≤t)
    (balance : v^2*M=(s*E-H/4)*(s+3)^2) :
    scalarBound s E M H v-scalarBound t E M H v =
      (t-s)^2*(E+2*(s*E-H/4)/(t+3)) := by
  have ns : 0<s+3 := by positivity
  have nt : 0<t+3 := by positivity
  unfold scalarBound
  field_simp
  nlinarith only [congrArg (fun r : ℝ => r*s) balance,congrArg (fun r : ℝ => r*t) balance,balance]





namespace Eleven

def scaleT := (optimalParameter 11)^2/10
def scaleU := 2*optimalParameter 11/9
def defect (X : Sq 11) := 81/10*hollowEnergy X-hollowMass X
def budget (X : Sq 11) := cost (hollow X) (fun i => X i i) scaleT scaleU

theorem parameters :
    1<scaleT ∧ scaleT<100833/100000 ∧
    0<1-(scaleT+3)/2*scaleU^2 ∧ 1-(scaleT+3)/2*scaleU^2<21/10000 ∧
    1-scaleT^2+81/10*(1-(scaleT+3)/2*scaleU^2)=0 := by
  obtain ⟨_,hs⟩ := parameter_spec 11 (by decide)
  norm_num at hs
  have eq : 3*scaleT^2+6*scaleT=91/10 := by
    unfold scaleT; nlinarith only [hs]
  have nn : 0≤scaleT := by unfold scaleT; positivity
  have lo : 1<scaleT := by nlinarith
  have hi : scaleT<100833/100000 := by nlinarith
  have idn : 1-scaleT^2+81/10*(1-(scaleT+3)/2*scaleU^2)=0 := by
    unfold scaleT scaleU; nlinarith only [hs]
  exact ⟨lo,hi,by nlinarith,by nlinarith,idn⟩

set_option maxHeartbeats 1300000 in
/-- Matrix statement with the true optimal parameter, without a rational
replacement for the test matrix and without support or integrality conditions. -/
theorem benchmark_identity (X : Sq 11) :
    energy 11 (optimalParameter 11) 0*norm4 X^4 -
      energy 11 (-(optimalParameter 11)) 0*norm4 (flip 11 X)^4 =
    360*optimalParameter 11*
      (budget X-(1-(scaleT+3)/2*scaleU^2)*defect X) := by
  let a := optimalParameter 11
  let w := fun i => X i i
  let v := (scaleT+3)/2*scaleU
  obtain ⟨_,hs⟩ := parameter_spec 11 (by decide)
  norm_num at hs
  have plus : joined (hollow X) w=X := by simp [joined,hollow,w]
  have minus : joined (hollow X) (-w)=flip 11 X := by
    ext i j
    by_cases e : i=j
    · subst j; simp [joined,w,hollow,flip_apply]
    · simp [joined,w,hollow,flip_apply,e]
  have e₁ : energy 11 (-a) 0=360*a*(v-1) := by
    unfold energy; dsimp only [v,a,scaleT,scaleU]; nlinarith only [hs]
  have e₂ : energy 11 a 0=360*a*(1+v) := by
    unfold energy; dsimp only [v,a,scaleT,scaleU]; nlinarith only [hs]
  have h := dual_identity (hollow X) w (by simp [hollow]) scaleT scaleU
  unfold margin at h
  rw [plus,minus] at h
  have bal : (1-scaleT^2)*hollowEnergy X -
      ((scaleT+3)/2*scaleU^2-1)*hollowMass X =
       -(1-(scaleT+3)/2*scaleU^2)*defect X := by
    unfold defect
    have e := parameters.2.2.2.2
    linarith only [congrArg (fun r : ℝ => r*hollowEnergy X) e]
  change (1+v)*moment X+(1-v)*moment (flip 11 X)-
    ((1-scaleT^2)*hollowEnergy X-((scaleT+3)/2*scaleU^2-1)*hollowMass X) = budget X at h
  rw [bal] at h
  change energy 11 a 0*_ - energy 11 (-a) 0*_ = 360*a*_
  rw [e₁,e₂,norm4_pow_four,norm4_pow_four,← h]
  ring

theorem necessary (X : Sq 11)
    (hx : energy 11 (optimalParameter 11) 0*norm4 X^4 <
      energy 11 (-(optimalParameter 11)) 0*norm4 (flip 11 X)^4) :
    79/10*hollowEnergy X<hollowMass X ∧
    0≤budget X ∧ budget X<21/10000*defect X := by
  have h := sub_neg.mpr hx
  rw [benchmark_identity] at h
  have ha := (parameter_spec 11 (by decide)).1
  have he : budget X-(1-(scaleT+3)/2*scaleU^2)*defect X<0 := by
    by_contra! hle
    exact (not_lt_of_ge (mul_nonneg (by positivity : 0≤360*optimalParameter 11) hle)) h
  obtain ⟨l,r⟩ := eleven_necessary_band X hx
  refine ⟨l,cost_nn _ _ _ _ (by linarith [parameters.1]),?_⟩
  have hp : 0<defect X := sub_pos.mpr r
  exact (sub_neg.mp he).trans (mul_lt_mul_of_pos_right parameters.2.2.2.1 hp)

/-- Variance of the ten remaining eigenvalues about their mean is
controlled by a quadratic residual, including multiplicities. -/
def poly (b x : ℝ) := x^2-b*x-1

theorem tail_variance (m b : ℝ) (x : Fin 10 → ℝ)
    (hb : 14/5≤b) (bound : ∀ i,x i≤1/10) (mean : ∑ i,x i=10*m) :
    169/25*(∑ i,(x i-m)^2)≤∑ i,(poly b (x i))^2 := by
  have cell (i k : Fin 10) :
      169/25*(x i-x k)^2 ≤ (poly b (x i)-poly b (x k))^2 := by
    have l : 13/5≤b-x i-x k := by linarith [bound i,bound k]
    have a : 169/25≤(b-x i-x k)^2 := by nlinarith
    calc
      _ ≤ (b-x i-x k)^2*(x i-x k)^2 := mul_le_mul_of_nonneg_right a (sq_nonneg _)
      _ = _ := by unfold poly; ring
  have idn (z : Fin 10 → ℝ) :
      (∑ i,∑ k,(z i-z k)^2)=20*(∑ i,(z i)^2)-2*(∑ i,z i)^2 := by
    have expand (i k) : (z i-z k)^2=(z i)^2-2*z i*z k+(z k)^2 := by ring
    simp only [expand,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,
      ← Finset.sum_mul]
    norm_num; ring
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun k _ => cell i k
  have idf := idn (fun i => poly b (x i))
  simp only [← Finset.mul_sum] at h
  rw [idn x,idf,mean] at h
  have exp (i) : (x i-m)^2=(x i)^2-2*m*x i+m^2 := by ring
  simp only [exp,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,mean]
  norm_num
  nlinarith only [h,sq_nonneg (∑ i,poly b (x i))]


/-- The diagonal of the squared Hermitian part, after separating one
eigenvector. The cross term is eliminated using the zero diagonal. -/
theorem coordinate_identity (a p z r s j : ℝ)
    (diag : 11/10*a*p-a/10+z=0)
    (sq : s-j=99/100*a^2*p+a^2/100-a/5*z+r) :
    s-j=121/100*a^2*p-a^2/100+r := by
  nlinarith only [sq,congrArg (fun x : ℝ => a*x) diag]

def spread (a : ℝ) (x : Fin 10 → ℝ) := ∑ i,(x i-(-a/10))^2

theorem spread_eq (a j : ℝ) (x : Fin 10 → ℝ)
    (tr : ∑ i,x i= -a) (sq : a^2+(∑ i,(x i)^2)=11-j) :
    spread a x=11/10*(10-a^2)-j := by
  have ee (i) : (x i-(-a/10))^2=(x i)^2+(a/5)*x i+a^2/100 := by ring
  simp only [spread,ee,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,tr]
  norm_num
  linarith only [sq]

theorem near_mean (a : ℝ) (x : Fin 10 → ℝ) (i : Fin 10) :
    (x i-(-a/10))^2≤spread a x :=
  Finset.single_le_sum (f:=fun k => (x k-(-a/10))^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/- A fourth-moment lower bound and trace zero isolate a single
eigenvalue, with a quantitative gap to all ten remaining ones. -/
set_option maxHeartbeats 2400000 in
theorem isolate (a j : ℝ) (x : Fin 10 → ℝ) (hj : 0≤j)
    (tr : ∑ i,x i= -a) (sq : a^2+(∑ i,(x i)^2)=11-j)
    (big : ∀ i,(x i)^2≤a^2) (four : 9765/100<a^4+∑ i,(x i)^4) :
    985/100<a^2 ∧ a^2≤10 ∧ ∀ i,9≤(a-x i)^2 := by
  have sp := spread_eq a j x tr sq
  have nn : 0≤spread a x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have top : a^2≤10 := by linarith only [hj,sp,nn]
  have lift := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (big i) (sq_nonneg (x i))
  have red (i) : (x i)^2*(x i)^2=(x i)^4 := by ring
  simp only [red,← Finset.sum_mul] at lift
  have base : 8<a^2 := by
    nlinarith only [lift,four,mul_nonneg hj (sq_nonneg a),congrArg (fun t : ℝ => t*a^2) sq]
  have l (i) : (x i)^2≤11-a^2 := by
    have e := Finset.single_le_sum (f:=fun k => (x k)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    linarith only [e,sq,hj]
  have rest := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (l i) (sq_nonneg (x i))
  simp only [red,← Finset.sum_mul] at rest
  have lim : (∑ i,(x i)^4)≤(11-a^2)^2 := by
    nlinarith only [rest,mul_nonneg hj (show 0≤11-a^2 by linarith),
      congrArg (fun t : ℝ => t*(11-a^2)) sq]
  have step : 98/10<a^2 := by
    by_contra! h
    nlinarith only [four,lim,mul_nonneg (sub_nonneg.mpr base.le) (sub_nonneg.mpr h)]
  let m := -a/10
  have mm : m^2≤1/10 := by dsimp [m]; nlinarith only [top]
  have cell (i) : (x i)^4 ≤ m^4+(4*m^3)*(x i-m)+2*(x i-m)^2 := by
    have close : (x i-m)^2≤22/100 := by
      change (x i-(-a/10))^2≤_
      linarith only [near_mean a x i,sp,hj,step]
    have f : (x i)^2≤64/100 := by nlinarith only [mm,close,sq_nonneg (x i-2*m)]
    have g : (x i)^2+2*x i*m+3*m^2≤2 := by nlinarith only [f,mm,sq_nonneg (x i-m)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr g) (sq_nonneg (x i-m))]
  have z : (∑ i,(x i-m))=0 := by
    rw [Finset.sum_sub_distrib,tr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp [m]; ring
  have bound := Finset.sum_le_sum (s:=Finset.univ) fun i _ => cell i
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,z,mul_zero,add_zero] at bound
  norm_num at bound
  have diff : (∑ i,(x i-m)^2)=spread a x := rfl
  have t4 : m^4≤1/100 := by nlinarith only [mm,sq_nonneg m]
  have sharp : 985/100<a^2 := by
    by_contra! h
    nlinarith only [bound,diff,t4,step,sp,hj,four,
      mul_nonneg (sub_nonneg.mpr h) (show 0≤985/100+a^2 by positivity)]
  refine ⟨sharp,top,fun i => ?_⟩
  have e : (x i+a/10)^2≤165/1000 := by
    linarith only [near_mean a x i,sp,hj,sharp]
  nlinarith only [sharp,e,sq_nonneg ((a-x i)-8*(x i+a/10))]

theorem tail_jensen (a : ℝ) (x : Fin 10 → ℝ) (tr : ∑ i,x i= -a) :
    a^4/1000≤∑ i,(x i)^4 := by
  let m := -a/10
  have cell (i) : m^4+4*m^3*(x i-m)≤(x i)^4 := by
    nlinarith only [mul_nonneg (sq_nonneg (x i-m))
      (add_nonneg (sq_nonneg (x i+m)) (show 0≤2*m^2 by positivity))]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => cell i
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,tr] at h
  dsimp only [m] at h
  norm_num at h
  linarith only [h]


/-- Scalar data used by the spectral reduction, after fixing the exterior
mass to 11. The correspondence with arbitrary complex matrices is proved
in the accompanying manuscript, not assumed as a Lean axiom. -/
structure Frame (E M C : ℝ) where
  a : ℝ
  x : Fin 10 → ℝ
  j : ℝ
  b : ℝ
  s : Fin 11 → ℝ
  y : Fin 11 → ℝ
  p : Fin 11 → ℝ
  mean : ℝ
  mu : ℝ
  enn : 22≤E
  gram : M≤891/5+3*C
  central : ∀ i, 11*(s i-1)^2≤5*(E-22)
  yn : ∀ i,0≤y i
  close : ∀ i,2*(s i-(y i)^2)^2≤C
  jnn : 0≤j
  skew : (∀ i,64/100≤y i) → 3*j≤C
  traceZero : ∑ i,x i= -a
  mass : a^2+(∑ i,(x i)^2)=11-j
  dominant : ∀ i,(x i)^2≤a^2
  lower : (E+M)/2≤a^4+(∑ i,(x i)^4)+66*j+j^2
  upper : a^4+(∑ i,(x i)^4)≤(E+M)/2
  coordinate : ∀ i,s i≤121/100*a^2*p i-a^2/100+spread a x+j
  commutator : (∀ i,9≤(a-x i)^2) → 36*(∑ i,p i*(y i-mu)^2)≤C
  average : 11*mean=∑ i,y i
  shift : (∑ i,(y i-mean)^2)+11*(mean^2-1)= (∑ i,(y i)^2)-11
  bias : 2*((∑ i,(y i)^2)-11)^2≤11*C
  displacement : (∑ i,(y i-1)^2)=(∑ i,(y i-mean)^2)+11*(mean-1)^2
  ev : (∀ i,y i≤126/100) → E-22≤4*C+14*(∑ i,(y i-1)^2)
  slope : 14/5≤b
  residual : (∀ i,s i≤151/100) →
    (poly b a)^2+(∑ i,(poly b (x i))^2)≤
      11/20*(E-22)+41*j^2+31/10*C+31/2*(∑ i,(y i-1)^2)

theorem first_bounds {E M C : ℝ} (f : Frame E M C)
    (band : 79/10*E<M) (_hc : 0≤C) (budget0 : C≤21/10000*(81/10*E-M)) :
    C<1/100 ∧ E-22<561/1000 ∧
    (∀ i,49/100≤f.s i ∧ f.s i≤151/100) ∧ (∀ i,64/100≤f.y i ∧ f.y i≤126/100) := by
  have cap := f.gram
  have lim : C<1/100 := by linarith
  have var : E-22<561/1000 := by linarith
  have sc (i) : 49/100≤f.s i ∧ f.s i≤151/100 := by
    have e := f.central i
    constructor <;> nlinarith
  refine ⟨lim,var,sc,fun i => ?_⟩
  have h := f.close i
  have sy := sc i
  have y0 := f.yn i
  have s1 : 41/100≤(f.y i)^2 := by nlinarith only [sy.1,h,lim,sq_nonneg (f.s i-(f.y i)^2-8/100)]
  have s2 : (f.y i)^2≤1585/1000 := by nlinarith only [sy.2,h,lim,sq_nonneg ((f.y i)^2-f.s i-75/1000)]
  constructor <;> nlinarith

set_option maxHeartbeats 2400000 in
theorem diagonal_control {E M C : ℝ} (f : Frame E M C) (hc : 0≤C) (lim : C<1/100)
    (sy : ∀ i,64/100≤f.y i ∧ f.y i≤126/100)
    (p : ∀ i,35/1000≤f.p i) (gap : ∀ i,9≤(f.a-f.x i)^2) :
    (∑ i,(f.y i-1)^2)≤11/10*C ∧ E-22≤20*C := by
  let W := ∑ i,(f.y i-f.mean)^2
  have wn : 0≤W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have al := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (sy i).1
  norm_num at al
  have avg := f.average
  have lo : 64/100≤f.mean := by linarith only [al,avg]
  have growth : W≤∑ i,(f.y i-f.mu)^2 := by
    have cell (i) : (f.y i-f.mu)^2=(f.y i-f.mean)^2+
        (2*(f.mean-f.mu))*(f.y i-f.mean)+(f.mean-f.mu)^2 := by ring
    have zero : (∑ i,(f.y i-f.mean))=0 := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num; linarith only [avg]
    calc
      W ≤ W+11*(f.mean-f.mu)^2 := le_add_of_nonneg_right (by positivity)
      _ = _ := by
        conv_rhs => arg 2; ext i; rw [cell]
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,zero]
        simp [W]
  have lp := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_right (p i) (sq_nonneg (f.y i-f.mu))
  rw [← Finset.mul_sum] at lp
  have small : W≤4/5*C := by linarith only [growth,lp,f.commutator gap,hc]
  have ws : W^2≤1/100*C := by
    nlinarith only [wn,hc,small,lim,mul_nonneg (sub_nonneg.mpr small) wn]
  have bias := f.bias
  rw [← f.shift] at bias
  change 2*(W+11*(f.mean^2-1))^2≤_ at bias
  have sq : (11*(f.mean^2-1))^2≤7*C := by
    nlinarith only [bias,ws,hc,sq_nonneg (11*(f.mean^2-1)+6*W)]
  have mul := mul_le_mul_of_nonneg_right
    (show (16/10:ℝ)^2≤(f.mean+1)^2 by nlinarith only [lo]) (sq_nonneg (f.mean-1))
  have dev := f.displacement
  change _=W+_ at dev
  have norm : (∑ i,(f.y i-1)^2)≤11/10*C := by linarith only [dev,small,sq,mul,hc]
  exact ⟨norm,by linarith only [f.ev (fun i => (sy i).2),hc,norm]⟩

set_option maxHeartbeats 3600000 in
/-- The normalized inequalities imply a strict quantitative gain over
the coefficient required by the benchmark. This also handles C = 0. -/
theorem spectral_stability {E M C : ℝ} (f : Frame E M C)
    (band : 79/10*E<M) (hc : 0≤C) (budget0 : C≤21/10000*(81/10*E-M)) :
    81/10*E-M≤387*C ∧ C=0 ∧ E=22 ∧ M=891/5 ∧ f.a^2=10 ∧ f.j=0 := by
  obtain ⟨lim,_,sc,sy⟩ := first_bounds f band hc budget0
  have j := f.skew fun i => (sy i).1
  have j0 := f.jnn
  have j2 : f.j^2≤C/900 := by
    nlinarith only [j,j0,lim,mul_nonneg (sub_nonneg.mpr j) j0]
  have four : 9765/100<f.a^4+∑ i,(f.x i)^4 := by
    linarith only [band,f.enn,lim,j,j2,f.lower]
  obtain ⟨high,top,gap⟩ := isolate _ _ _ j0 f.traceZero f.mass f.dominant four
  have sp := spread_eq _ _ _ f.traceZero f.mass
  have p (i) : 35/1000≤f.p i := by
    have e : 121/100*f.a^2*f.p i≥4235/10000 := by
      linarith only [f.coordinate i,sp,(sc i).1,high]
    by_contra! h
    nlinarith only [e,top,mul_nonneg (sq_nonneg f.a) (sub_nonneg.mpr h.le),
      high,mul_pos (show 0<f.a^2 by linarith) (sub_pos.mpr h)]
  obtain ⟨n,v⟩ := diagonal_control f hc lim sy p gap
  have e := f.residual (fun i => (sc i).2)
  have bound : (poly f.b f.a)^2+(∑ i,(poly f.b (f.x i))^2)≤32*C := by
    linarith only [n,v,j2,e,hc]
  have nn : 0≤∑ i,(poly f.b (f.x i))^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have pos : 0<f.a := by
    by_contra! neg
    have big : 8<poly f.b f.a := by
      unfold poly
      nlinarith only [high,mul_nonpos_of_nonneg_of_nonpos (by linarith [f.slope] : 0≤f.b) neg]
    nlinarith only [big,lim,bound,nn,sq_nonneg (poly f.b f.a-8)]
  have tail (i) : f.x i≤1/10 := by
    have ea : 31/10<f.a := by nlinarith only [pos,high]
    have close : (f.x i+f.a/10)^2≤165/1000 := by
      linarith only [sp,j0,high,near_mean f.a f.x i]
    nlinarith only [ea,close,sq_nonneg (f.x i+f.a/10-41/100)]
  have spreadBound := tail_variance (-f.a/10) _ f.x f.slope tail (by rw [f.traceZero]; ring)
  change 169/25*spread f.a f.x≤_ at spreadBound
  have h : 10-f.a^2≤5*C := by
    linarith only [spreadBound,sp,j,hc,bound,sq_nonneg (poly f.b f.a)]
  have z : 81/10*E-M≤387*C := by
    nlinarith only [h,v,tail_jensen _ _ f.traceZero,f.upper,sq_nonneg (10-f.a^2),hc]
  exact ⟨z,by linarith,by linarith [f.enn],by linarith [f.enn],by linarith,by linarith⟩

/-- Sufficient spectral test applied to the original matrix, invariant
under a common positive change of scale of its fourth-order data. -/
theorem comparison_from_frame (X : Sq 11) (r : ℝ) (hr : 0<r)
    (frame : Frame (r*hollowEnergy X) (r*hollowMass X) (r*budget X)) :
    energy 11 (-(optimalParameter 11)) 0*norm4 (flip 11 X)^4 ≤
      energy 11 (optimalParameter 11) 0*norm4 X^4 := by
  by_contra! imp
  obtain ⟨band,nn,need⟩ := necessary X imp
  unfold defect at need
  have a : 79/10*(r*hollowEnergy X)<r*hollowMass X := by
    linarith only [mul_lt_mul_of_pos_left band hr]
  have e : r*budget X<21/10000*(81/10*(r*hollowEnergy X)-r*hollowMass X) := by
    linarith only [mul_lt_mul_of_pos_left need hr]
  have s := (spectral_stability frame a (mul_nonneg hr.le nn) e.le).1
  linarith only [e,s,mul_nonneg hr.le nn]

end Eleven
end LEMA.SchurSmall.DualPaths
