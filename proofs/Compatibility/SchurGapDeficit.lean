import Compatibility.SchurGapSpectral

/-! From the residual to the fourth-moment deficit. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Gap

set_option maxHeartbeats 2400000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def s := Real.sqrt 2
def u := Real.sqrt 3
def c := (3-u*s)/6
def b := u/6
def alpha := 6+2*(u*s)
def aux (A P : M ι) := (c:ℂ) • P - (b:ℂ) • A
theorem ss : s^2=2 := Real.sq_sqrt (by norm_num)
theorem uu : u^2=3 := Real.sq_sqrt (by norm_num)
theorem us : (u*s)^2=6 := by rw [mul_pow,uu,ss]; norm_num
theorem inv : alpha*c=1 := by unfold alpha c; linear_combination -us/3
theorem scale_bounds : 10898/1000 ≤ alpha ∧ alpha ≤ 109/10 := by
  have n : 0 ≤ u*s := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  unfold alpha
  constructor <;> nlinarith only [n,us]

omit [Fintype ι] [DecidableEq ι] in
theorem aux_adj (A P : M ι) (hA : Aᴴ=A) (hP : Pᴴ=P) :
    (aux A P)ᴴ=aux A P := by
  simp only [aux,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,hA,hP]

omit [DecidableEq ι] in
theorem residual (A P : M ι) :
    ((12:ℝ):ℂ) • (aux A P*aux A P-aux A P*P) =
    (A*A-P*P+(s:ℂ) • (A*P+P*A))+(u:ℂ) • (A*P-P*A) := by
  have e1 : 12*c*c-12*c+1=0 := by unfold c; linear_combination us/3
  have e2 : 12*b*b-1=0 := by unfold b; linear_combination uu/3
  have e3 : 12*b*c-u+s=0 := by unfold b c; linear_combination -s*uu/3
  have e4 : 12*b-2*u=0 := by unfold b; ring
  have h1 : (12:ℂ)*c*c-12*c+1=0 := by exact_mod_cast e1
  have h2 : (12:ℂ)*b*b-1=0 := by exact_mod_cast e2
  have h3 : (12:ℂ)*b*c-u+s=0 := by exact_mod_cast e3
  have h4 : (12:ℂ)*b-2*u=0 := by exact_mod_cast e4
  ext i j
  simp only [aux,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,smul_eq_mul,Complex.ofReal_ofNat]
  linear_combination (P*P) i j*h1 + (A*A) i j*h2 -
    ((A*P) i j+(P*A) i j)*h3 + (A*P) i j*h4

theorem hmoment (X : M ι) (h : Xᴴ=X) : moment X=(X^4).trace.re := by
  rw [moment,h,show (4:ℕ)=2*2 by decide,pow_mul,← pow_two X]

theorem defect (A P : M ι) (hA : Aᴴ=A) (hP : Pᴴ=P)
    (h0 : (A*(P*(P*P))).trace.re=0) :
    72*sqN (aux A P*aux A P-aux A P*P) ≤
      (s-1)*((3+2*s)*moment (A+P)-moment (A-P)) := by
  let r := Real.sqrt 2
  have hr : r^2=2 := Real.sq_sqrt (by norm_num)
  let S := A*A-P*P+(r : ℂ) • (A*P+P*A)
  let C := A*P-P*A
  have hs : Sᴴ=S := by simp [S, Matrix.conjTranspose_mul,hA,hP,add_comm]
  have hc : Cᴴ= -C := by simp [C, Matrix.conjTranspose_mul,hA,hP,neg_sub]
  have h2 : (r : ℂ)^2=2 := by exact_mod_cast hr
  have h := trace_certificate A P (r : ℂ)
  rw [h2,sub_self,mul_zero,zero_mul,sub_zero] at h
  change (1+(r:ℂ))*((A+P)^4).trace+(1-(r:ℂ))*((A-P)^4).trace =
    2*((S^2).trace-(C^2).trace)+16*(r:ℂ)*(A*(P*(P*P))).trace at h
  have hh := congrArg Complex.re h
  norm_num [Complex.mul_re,Complex.mul_im,h0] at hh
  have cert : (s-1)*((3+2*s)*moment (A+P)-moment (A-P))=2*(sqN S+sqN C) := by
    have es : sqN S = (S^2).trace.re := by rw [sqN,pairing,hs,pow_two]
    have ec : sqN C = -(C^2).trace.re := by simp [sqN,pairing,hc,pow_two]
    rw [hmoment (A+P) (by rw [Matrix.conjTranspose_add,hA,hP]),
      hmoment (A-P) (by rw [Matrix.conjTranspose_sub,hA,hP]),es,ec]
    change (r-1)*((3+2*r)*((A+P)^4).trace.re-((A-P)^4).trace.re)=_
    linear_combination hh + 2*((A+P)^4).trace.re*hr
  have ortho : pairing S C = 0 := by
    have e := pairing_symm S C
    unfold pairing at e ⊢
    rw [hs,hc,Matrix.neg_mul,Matrix.trace_neg,Complex.neg_re,Matrix.trace_mul_comm C S] at e
    rw [hs]
    linarith
  have e := congrArg sqN (residual A P)
  change sqN (((12:ℝ):ℂ) • _) = sqN (S + (u:ℂ) • C) at e
  have add (X Y : M ι) : sqN (X+Y)=sqN X+sqN Y+2*pairing X Y := by
    unfold sqN
    rw [pair_add,pairing_symm _ X,pairing_symm (X+Y) Y,pair_add,pair_add,pairing_symm Y X]
    ring
  rw [sq_scale,add,sq_scale,pair_scale,ortho,uu] at e
  rw [cert]
  linarith only [e,sq_nn S,sq_nn C]

theorem hs_moment (X : M ι) (h : Xᴴ=X) : norm4 X ^ 2 = hs (X*X) := by
  rw [norm4,Real.sq_sqrt (Real.sqrt_nonneg _),hs,sqN,pairing,
    Matrix.conjTranspose_mul,h,moment,h,pow_two]

theorem input_bound (A P : M ι) (hA : Aᴴ=A) (hP : Pᴴ=P)
    (h0 : (A*(P*(P*P))).trace.re=0) :
    moment (A+P) ≤ 4096*(hs (aux A P*aux A P)+hs (aux A P*aux A P-aux A P*P))^2 := by
  let H := aux A P
  let X := A+P
  let a := hs (H*H)+hs (H*H-H*P)
  have an : 0 ≤ a := add_nonneg (hs_nn _) (hs_nn _)
  have hn := aux_adj A P hA hP
  have t : pairing (P*P) (A*P) = 0 := by
    rw [pairing,Matrix.conjTranspose_mul,hP,Matrix.trace_mul_comm (P*P),
      Matrix.mul_assoc]
    exact h0
  have cs : c * hs (P*P) ≤ hs (H*P) := by
    rcases (hs_nn (P*P)).eq_or_lt with hz | hp
    · rw [← hz,mul_zero]; exact hs_nn _
    apply le_of_mul_le_mul_right _ hp
    have e : pairing (P*P) (H*P)=c*sqN (P*P) := by
      unfold H aux
      rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,pair_sub,pair_scale,pair_scale,
        t,mul_zero,sub_zero,sqN]
    have w := hs_pair (P*P) (H*P)
    rw [e,← hs_sq] at w
    linarith only [w]
  have z : hs (H*P) ≤ a := by
    have e := hs_add (H*H) (-(H*H-H*P))
    rw [show H*H + -(H*H-H*P) = H*P by abel] at e
    simpa only [a,hs,sqN,pairing,Matrix.conjTranspose_neg,neg_mul,mul_neg,neg_neg] using e
  have pa : hs (P*P) ≤ alpha*a := by
    have w := mul_le_mul_of_nonneg_left (cs.trans z)
      (show 0 ≤ alpha by linarith [scale_bounds.1])
    rwa [← mul_assoc,inv,one_mul] at w
  have h1 : norm4 P ≤ 10/3 * Real.sqrt a := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
    rw [hs_moment _ hP,mul_pow,Real.sq_sqrt an]
    exact pa.trans (mul_le_mul_of_nonneg_right (by linarith [scale_bounds.2]) an)
  have h2 : norm4 H ≤ Real.sqrt a := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Real.sqrt_nonneg _)
    rw [hs_moment _ hn,Real.sq_sqrt an]
    exact le_add_of_nonneg_right (hs_nn _)
  have lin : X = ((1+u-s:ℝ):ℂ) • P + ((2*u:ℝ):ℂ) • (-H) := by
    have e : 2*u*b=1 := by unfold b; linear_combination uu/3
    have f : 2*u*c=u-s := by unfold c; linear_combination -s*uu/3
    unfold X H aux
    rw [smul_neg,smul_sub,smul_smul,smul_smul,← Complex.ofReal_mul,
      ← Complex.ofReal_mul,e,f,Complex.ofReal_one,one_smul,
      show 1+u-s=1+(u-s) by ring,Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul]
    abel
  have usmall : 0 ≤ 1+u-s ∧ 1+u-s ≤ 4/3 ∧ 0 ≤ 2*u ∧ 2*u ≤ 7/2 := by
    have hu : 173/100 ≤ u ∧ u ≤ 174/100 := by
      constructor <;> nlinarith [uu,show 0≤u from Real.sqrt_nonneg _]
    have hh : 141/100 ≤ s ∧ s ≤ 142/100 := by
      constructor <;> nlinarith [ss,show 0≤s from Real.sqrt_nonneg _]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [hu.1,hu.2,hh.1,hh.2]
  have neg : norm4 (-H) = norm4 H := by
    simp only [norm4,moment,Matrix.conjTranspose_neg,neg_mul,mul_neg,neg_neg]
  have bd : norm4 X ≤ 8*Real.sqrt a := by
    rcases (show 0 ≤ norm4 X from Real.sqrt_nonneg _).eq_or_lt with hz|pos
    · rw [← hz]; positivity
    have norming := cube_pairing X
    have de (Z : M ι) : pairing Z X =
        (1+u-s)*pairing Z P+(2*u)*pairing Z (-H) := by
      rw [lin,pair_add,pair_scale,pair_scale]
    rw [de] at norming
    have first := mul_le_mul_of_nonneg_left (cube_bound X P) usmall.1
    have second := mul_le_mul_of_nonneg_left (cube_bound X (-H)) usmall.2.2.1
    rw [neg] at second
    have bd1 : (1+u-s)*norm4 P ≤ 4/3*(10/3*Real.sqrt a) :=
      mul_le_mul usmall.2.1 h1 (Real.sqrt_nonneg _) (by norm_num)
    have bd2 : (2*u)*norm4 H ≤ 7/2*Real.sqrt a :=
      mul_le_mul usmall.2.2.2 h2 (Real.sqrt_nonneg _) (by norm_num)
    apply le_of_mul_le_mul_left _ (pow_pos pos 3)
    have pp := pow_nonneg pos.le 3
    linarith only [first,second,norming,mul_le_mul_of_nonneg_left bd1 pp,
      mul_le_mul_of_nonneg_left bd2 pp,mul_nonneg pp (Real.sqrt_nonneg a)]
  have out := pow_le_pow_left₀ (show 0 ≤ norm4 X from Real.sqrt_nonneg _) bd 4
  rw [norm4_pow_four,mul_pow,show (Real.sqrt a)^4=a^2 by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt an]] at out
  change moment X ≤ 4096*a^2
  linarith only [out]

theorem conclude (A P : M ι) (hA : Aᴴ=A) (hP : Pᴴ=P)
    (h0 : (A*(P*(P*P))).trace.re=0)
    (ob : sqN (aux A P*aux A P) ≤ 3168000*sqN (aux A P*aux A P-aux A P*P)) :
    moment (A-P) ≤ (3+2*Real.sqrt 2-1/100000000)*moment (A+P) := by
  let H := aux A P
  let a := hs (H*H)
  let e := hs (H*H-H*P)
  have aa : a^2 ≤ 3168000*e^2 := by
    unfold a e H
    rw [hs_sq,hs_sq]
    exact ob
  have sm : a ≤ 1800*e := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0)
      (mul_nonneg (by norm_num) (hs_nn _))
    linarith only [aa,sq_nonneg e]
  have x : moment (A+P) ≤ 14000000000*e^2 := by
    have w := pow_le_pow_left₀ (show 0 ≤ a+e from add_nonneg (hs_nn _) (hs_nn _))
      (show a+e ≤ 1801*e by linarith) 2
    have bound : moment (A+P) ≤ 4096*(a+e)^2 := input_bound A P hA hP h0
    linarith only [w,bound,sq_nonneg e]
  have bnd := defect A P hA hP h0
  rw [← hs_sq] at bnd
  have s1 : 0 < s-1 := by nlinarith [ss,show 0≤s from Real.sqrt_nonneg _]
  have s2 : s-1 ≤ 1/2 := by nlinarith [ss]
  change moment (A-P) ≤ (3+2*s-1/100000000)*moment (A+P)
  apply le_of_mul_le_mul_left _ s1
  change 72*e^2 ≤ _ at bnd
  linarith only [bnd,x,mul_le_mul_of_nonneg_right s2 (moment_nonneg (A+P)),sq_nonneg e]

end LEMA.Schur.SchattenFour.Reflection.Twelve.Gap
