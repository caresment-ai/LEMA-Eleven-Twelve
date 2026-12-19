import Compatibility.SchurSpectralBasis

open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.SchurSmall.DualPaths.Eleven
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection
open LEMA.Schur.SchattenFour.Reflection.Exterior.HollowSupport (total)
set_option maxHeartbeats 1800000


def move (u v : Idx → ℂ) (X : Mat) : Mat := Matrix.of fun i j => u i*X i j*v j

def test : Mat := family 11 ((-optimalParameter 11:ℝ):ℂ) 1

def score (X : Mat) : ℝ :=
  energy 11 (optimalParameter 11) 0*norm4 X^4 -
    energy 11 (-(optimalParameter 11)) 0*norm4 (flip 11 X)^4

/-- Both phase vectors have constant modulus. The overall scale is absorbed
into the first one. This describes the orbit in the direction X → test. -/
def InOrbit (X : Mat) : Prop :=
  ∃ (R : ℝ) (u v : Idx → ℂ), 0<R ∧ (∀ i,mag (u i)=R) ∧ (∀ i,mag (v i)=1) ∧
    move u v X=test

theorem move_moment (R : ℝ) (u v : Idx → ℂ) (hu : ∀ i,mag (u i)=R)
    (hv : ∀ i,mag (v i)=1) (X : Mat) : norm4 (move u v X)^4=R^2*norm4 X^4 := by
  let Y := move u v X
  have gram (i j) : (Yᴴ*Y) i j=(R:ℂ)*conj (v i)*v j*(Xᴴ*X) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have unit : conj (u k)*u k=(R:ℂ) := by rw [conj_prod,hu]
    simp only [Y,move,Matrix.of_apply,Matrix.conjTranspose_apply,Complex.star_def,map_mul]
    rw [← unit]; ring
  rw [norm4_pow_four,norm4_pow_four,← fro_gram,← fro_gram]
  change fro (Yᴴ*Y)=_
  simp only [fro,gram,mag_mul,mag_conj,mag_scalar,hv,mul_one,Finset.mul_sum]

theorem move_score (R : ℝ) (u v : Idx → ℂ) (hu : ∀ i,mag (u i)=R)
    (hv : ∀ i,mag (v i)=1) (X : Mat) : score (move u v X)=R^2*score X := by
  have commute : flip 11 (move u v X)=move u v (flip 11 X) := by
    apply Matrix.ext; intro i j
    by_cases h : i=j <;> simp [move,flip_apply,h]
  unfold score
  rw [commute,move_moment R u v hu hv,move_moment R u v hu hv]
  ring

theorem move_exterior (R : ℝ) (u : Idx → ℂ) (hu : ∀ i,mag (u i)=R) (X : Mat) :
    fro (hollow (move u (fun _ => 1) X))=R*fro (hollow X) := by
  have e (i j) : mag (hollow (move u (fun _ => 1) X) i j)=R*mag (hollow X i j) := by
    by_cases h : i=j
    · subst j; simp [hollow]
    · simp [hollow,h,move,hu]
  simp only [fro,e,Finset.mul_sum]

theorem normalize (X : Mat) (hp : 0<fro (hollow X)) :
    ∃ (R g : ℝ) (u : Idx → ℂ) (y : Idx → ℝ),
      0<R ∧ (∀ i,mag (u i)=R) ∧ (∀ i,0≤y i) ∧ 0<g ∧ g^2=scaleT ∧
      fro (hollow (move u (fun _ => 1) X))=11 ∧
      ∀ i,move u (fun _ => 1) X i i=negDiag g y i := by
  let R := 11/fro (hollow X)
  let r := Real.sqrt R
  let g := Real.sqrt scaleT
  let u := fun i => if X i i=0 then (r:ℂ) else ((-(r*‖X i i‖):ℝ):ℂ)/(X i i)
  let y := fun i => r*‖X i i‖/g
  have rp : 0<R := by unfold R; positivity
  have hr : r^2=R := Real.sq_sqrt rp.le
  have pos : 0<scaleT := by linarith [scales.1]
  have gp : 0<g := Real.sqrt_pos.mpr pos
  have r0 : 0<r := Real.sqrt_pos.mpr rp
  have unit (i) : mag (u i)=R := by
    by_cases h : X i i=0
    · simp [u,h,mag_scalar,hr]
    have hn := norm_ne_zero_iff.mpr h
    rw [mag_eq]
    dsimp only [u]
    rw [if_neg h,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_neg,
      abs_of_nonneg (by positivity),mul_div_cancel_right₀ _ hn,hr]
  refine ⟨R,g,u,y,rp,unit,fun i => div_nonneg (by positivity) gp.le,
    gp,Real.sq_sqrt pos.le,?_,?_⟩
  · rw [move_exterior R u unit]
    exact div_mul_cancel₀ _ hp.ne'
  · intro i
    have e : g*y i=r*‖X i i‖ := by dsimp only [y]; field_simp
    by_cases h : X i i=0
    · simp [move,negDiag,e,h]
    · simp [move,negDiag,e,u,h,div_mul_cancel₀ _ h]

theorem diagonal_case (X : Mat) (h : fro (hollow X)=0) :
    score X=720*optimalParameter 11*norm4 X^4 := by
  have z := fro_zero _ h
  have eq : flip 11 X= -X := by
    apply Matrix.ext; intro i j
    by_cases e : i=j
    · simp [flip_apply,e]
    · have h0 := congrArg (fun M : Mat => M i j) z
      simp [hollow,e] at h0
      simp [flip_apply,e,h0]
  have m : norm4 (-X)^4=norm4 X^4 := by
    rw [norm4_pow_four,norm4_pow_four]
    simp [moment]
  unfold score; rw [eq,m]
  unfold energy; ring

/-- Unconditional upper bound on the entire space of complex matrices of order 11. -/
theorem eleven_bound (X : Mat) :
    energy 11 (-(optimalParameter 11)) 0*norm4 (flip 11 X)^4 ≤
      energy 11 (optimalParameter 11) 0*norm4 X^4 := by
  apply sub_nonneg.mp
  change 0≤score X
  rcases (fro_nn (hollow X)).eq_or_lt with h|h
  · rw [diagonal_case X h.symm]
    have a := (parameter_spec 11 (by decide)).1
    positivity
  obtain ⟨R,g,u,y,rp,hu,yn,gp,hg,n,d⟩ := normalize X h
  have z : 0≤score (move u (fun _ => 1) X) := sub_nonneg.mpr (normalized_bound _ n g hg gp y yn d)
  rw [move_score R u _ hu (by simp [mag])] at z
  exact nonneg_of_mul_nonneg_right z (sq_pos_of_pos rp)

/-- The supremum is attained, and its fourth power agrees with the exact
two-value answer. No external spectral data occur in this statement. -/
theorem eleven_maximum :
    IsGreatest {r : ℝ | ∃ X : Mat,0<norm4 X^4 ∧ r=norm4 (flip 11 X)^4/norm4 X^4}
      (energy 11 (optimalParameter 11) 0/energy 11 (-(optimalParameter 11)) 0) := by
  obtain ⟨⟨x,y,hxy,he⟩,_⟩ := restricted_maximum 11 (by decide)
  refine ⟨⟨family 11 x y,hxy,?_⟩,?_⟩
  · simpa using he
  rintro _ ⟨X,hX,rfl⟩
  have hp : 0<energy 11 (-(optimalParameter 11)) 0 := by
    have h : 0< (-(optimalParameter 11))^2+0^2+11-1 := by nlinarith [sq_nonneg (optimalParameter 11)]
    unfold energy; positivity
  apply (div_le_div_iff₀ hX hp).2
  simpa only [mul_comm] using eleven_bound X

theorem test_score : score test=0 ∧ 0<norm4 test^4 := by
  let a := optimalParameter 11
  have val (z : ℝ) : norm4 (family 11 (z:ℂ) 1)^4=11*energy 11 z 0 := by
    simpa [norm4_pow_four] using moment_family_scaled 11 (z:ℂ) 1
  unfold score test
  rw [flip_family,← Complex.ofReal_neg,neg_neg,val,val]
  constructor
  · ring
  · have h : 0< (-(optimalParameter 11))^2+0^2+11-1 := by nlinarith [sq_nonneg (optimalParameter 11)]
    unfold energy; positivity

def slopeV := (scaleT+3)/2*scaleU

theorem slope_interval : 2≤slopeV^2 ∧ slopeV^2≤2000026/1000000 := by
  obtain ⟨_,hs⟩ := parameter_spec 11 (by decide)
  norm_num at hs
  have eq : 3*scaleT^2+6*scaleT=91/10 := by
    unfold scaleT; nlinarith only [hs]
  have z : slopeV^2=(121*scaleT+364)/243 := by
    unfold slopeV; rw [mul_pow,scales.2.2]
    nlinarith only [eq,congrArg (fun r : ℝ => r*scaleT) eq]
  have nn := scales.1
  have a : 1008316/1000000 < scaleT := by nlinarith
  have b : scaleT<10083161/10000000 := by nlinarith
  constructor <;> linarith

theorem tie_band (X : Mat) (hx : score X=0) (he : 0<hollowEnergy X) :
    79/10*hollowEnergy X<hollowMass X := by
  let a := optimalParameter 11
  obtain ⟨ha,hs⟩ := parameter_spec 11 (by decide)
  norm_num at hs
  have e₁ : energy 11 (-a) 0=360*a*(slopeV-1) := by
    unfold energy; dsimp only [slopeV,a,scaleT,scaleU]; nlinarith only [hs]
  have e₂ : energy 11 a 0=360*a*(1+slopeV) := by
    unfold energy; dsimp only [slopeV,a,scaleT,scaleU]; nlinarith only [hs]
  have zero : (1+slopeV)*norm4 X^4+(1-slopeV)*norm4 (flip 11 X)^4=0 := by
    apply mul_left_cancel₀ (show 360*a≠0 by dsimp [a]; positivity)
    change energy 11 a 0*_ - energy 11 (-a) 0*_=0 at hx
    rw [e₁,e₂] at hx
    linarith only [hx]
  let t : ℝ := 99165/100000
  let K := (t+3)/2
  let u := slopeV/K
  have ku : K*u=slopeV := by dsimp [u]; rw [mul_div_cancel₀ _ (by norm_num [K,t])]
  have mul : K*u^2=slopeV^2/K := by dsimp [u]; field_simp [show K≠0 by norm_num [K,t]]
  have kp : 0<K := by norm_num [K,t]
  have lo : 0≤K*u^2-1 := by
    rw [mul,sub_nonneg,le_div_iff₀ kp]
    exact le_trans (by norm_num [K,t] : (1:ℝ)*K≤2) slope_interval.1
  have hi : (K*u^2-1)*(79/10)<1-t^2 := by
    rw [mul]
    have hb := div_le_div_of_nonneg_right slope_interval.2 kp.le
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub_right hb 1)
      (by norm_num : (0:ℝ)≤79/10)) (by norm_num [K,t])
  have h := hollow_dual_bound X t u (by norm_num [t])
  change (1-t^2)*hollowEnergy X-(K*u^2-1)*hollowMass X≤(1+K*u)*_+(1-K*u)*_ at h
  rw [ku,zero] at h
  by_contra! hle
  exact (not_lt_of_ge (sub_nonpos.mp h)) (calc
    (K*u^2-1)*hollowMass X ≤ (K*u^2-1)*(79/10*hollowEnergy X) :=
      mul_le_mul_of_nonneg_left hle lo
    _ = (K*u^2-1)*(79/10)*hollowEnergy X := (mul_assoc _ _ _).symm
    _ < (1-t^2)*hollowEnergy X := mul_lt_mul_of_pos_right hi he)

theorem tie_frame (X : Mat) (f : Frame (hollowEnergy X) (hollowMass X) (budget X))
    (hx : score X=0) :
    budget X=0 ∧ hollowEnergy X=22 ∧ f.a^2=10 ∧ f.j=0 ∧
      0<f.a ∧ (∀ i,f.x i= -f.a/10) ∧ (∀ i,f.y i=1) := by
  have hc : 0≤budget X := cost_nn _ _ _ _ (by linarith [scales.1])
  have band := tie_band X hx (by linarith [f.enn])
  unfold score at hx
  rw [benchmark_identity] at hx
  have ha := (parameter_spec 11 (by decide)).1
  have b := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (by positivity))
  have dn : 0≤defect X := by
    by_contra! neg
    linarith only [b,hc,mul_neg_of_pos_of_neg parameters.2.2.1 neg]
  have bound : budget X≤21/10000*(81/10*hollowEnergy X-hollowMass X) :=
    b.le.trans (mul_le_mul_of_nonneg_right parameters.2.2.2.1.le dn)
  obtain ⟨_,zero,e,_,a,j⟩ := spectral_stability f band hc bound
  have s (i) : f.s i=1 := by nlinarith only [f.central i,e,sq_nonneg (f.s i-1)]
  have y (i) : f.y i=1 := by
    have q := f.close i
    rw [s] at q
    have h : 1-(f.y i)^2=0 := by nlinarith only [q,zero,sq_nonneg (1-(f.y i)^2)]
    nlinarith only [h,f.yn i]
  have z : spread f.a f.x=0 := by
    rw [spread_eq _ _ _ f.traceZero f.mass,a,j]; norm_num
  have tail (i) : f.x i= -f.a/10 := by
    have h := near_mean f.a f.x i
    rw [z] at h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
  have res := f.residual (fun i => by rw [s];norm_num)
  rw [j] at res
  simp only [y,sub_self,zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero] at res
  have pos : 0<f.a := by
    have nn : 0≤∑ i,(poly f.b (f.x i))^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_contra! hn
    have l : 8<poly f.b f.a := by
      unfold poly; nlinarith only [a,mul_nonpos_of_nonneg_of_nonpos (by linarith [f.slope] : 0≤f.b) hn]
    nlinarith only [e,zero,l,res,nn,sq_nonneg (poly f.b f.a-8)]
  exact ⟨zero,e,a,j,pos,tail,y⟩

theorem tie_flex (X : Mat) (C : ℝ) (hc : C=budget X)
    (f : Frame (hollowEnergy X) (hollowMass X) C) (hx : score X=0) :
    f.a^2=10 ∧ f.j=0 ∧ 0<f.a ∧ (∀ i,f.x i= -f.a/10) ∧ (∀ i,f.y i=1) := by
  subst C
  exact (tie_frame X f hx).2.2

theorem BasisData.rigid {H : Mat} (d : BasisData H) (h : ∀ i,H i i=0)
    (pos : 0<d.lead) (tail : ∀ j,d.tail j= -d.lead/10) :
    ∃ z : Idx → ℂ, (∀ i,mag (z i)=1) ∧
      ∀ i j,i≠j → H i j=((d.lead/10:ℝ):ℂ)*z i*conj (z j) := by
  let a := d.lead
  let w := fun i => d.U i d.k
  have spectrum (l) : d.r l=(if l=d.k then 11*a/10 else 0)-a/10 := by
    by_cases e : l=d.k
    · subst l; rw [if_pos rfl]; change a=_; ring
    · rw [if_neg e,zero_sub]
      obtain ⟨j,rfl⟩ := d.nonlead l e
      rw [← neg_div]; exact tail j
  have cell (i j) : H i j=((11*a/10:ℝ):ℂ)*w i*conj (w j)-
      ((a/10:ℝ):ℂ)*(1:Mat) i j := by
    have e : H i j=(d.U*diagR d.r*d.Uᴴ) i j := congrArg (fun M : Mat => M i j) d.diag
    have u : (1:Mat) i j=(d.U*d.Uᴴ) i j := congrArg (fun M : Mat => M i j) d.inv.symm
    rw [e,u,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    have push (l) : (d.U*diagR d.r) i l*d.Uᴴ l j=
        (if l=d.k then ((11*a/10:ℝ):ℂ)*w i*conj (w j) else 0)-
          ((a/10:ℝ):ℂ)*(d.U i l*d.Uᴴ l j) := by
      simp only [diagR,Matrix.mul_diagonal,spectrum l,Complex.ofReal_sub,Matrix.conjTranspose_apply,
        Complex.star_def]
      by_cases hl : l=d.k
      · subst l; simp [w]; ring
      · simp [hl]; ring
    simp only [push,Finset.sum_sub_distrib]
    simp
  have wp (i) : 11*mag (w i)=1 := by
    have e := cell i i
    rw [h,Matrix.one_apply_eq,mul_one,mul_assoc,mul_comm (w i),conj_prod,
      ← Complex.ofReal_mul,← Complex.ofReal_sub] at e
    have r : 0=11*a/10*mag (w i)-a/10 := by exact_mod_cast e
    apply mul_left_cancel₀ (show a≠0 from pos.ne')
    linarith only [r]
  let z := fun i => ((Real.sqrt 11:ℝ):ℂ)*w i
  have sq : ((Real.sqrt 11:ℝ):ℂ)*((Real.sqrt 11:ℝ):ℂ)=((11:ℝ):ℂ) := by
    rw [← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (by norm_num)]
  refine ⟨z,fun i => ?_,fun i j ne => ?_⟩
  · dsimp only [z]; rw [mag_mul,mag_scalar,Real.sq_sqrt (by norm_num)]; exact wp i
  · rw [cell,Matrix.one_apply,if_neg ne,mul_zero,sub_zero]
    change _ = ((a/10:ℝ):ℂ)*z i*conj (z j)
    dsimp only [z]; rw [map_mul,Complex.conj_ofReal]
    have f : ((11*a/10:ℝ):ℂ)=((11:ℝ):ℂ)*((a/10:ℝ):ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; ring
    rw [f,← sq]; ring

theorem normalized_tie (X : Mat) (n : fro (hollow X)=11) (g : ℝ)
    (hg : g^2=scaleT) (gp : 0<g) (y : Idx → ℝ) (yn : ∀ i,0≤y i)
    (diag : ∀ i,X i i=negDiag g y i) (hx : score X=0) :
    ∃ (r : ℝ) (z : Idx → ℂ), 0<r ∧ (∀ i,mag (z i)=1) ∧
      ∀ i j,X i j=(r:ℂ)*z i*test i j*conj (z j) := by
  have hz : ∀ i,hollow X i i=0 := by simp [hollow]
  obtain ⟨H,J,s⟩ := decompose (hollow X) hz
  let d := basisFor H s.herm
  have be : Bcost (hollow X) g y=budget X := by
    unfold Bcost budget
    have eq : (fun i => X i i)=negDiag g y := funext diag
    rw [eq]
  let f := buildFrame _ _ _ s hz n g hg gp y yn d
  have res := tie_flex X _ be f hx
  change d.lead^2=10 ∧ fro J=0 ∧ 0<d.lead ∧
    (∀ i,d.tail i= -d.lead/10) ∧ (∀ i,y i=1) at res
  obtain ⟨sq,zero,pos,tail,one⟩ := res
  have ex : hollow X=H := by rw [s.plus,fro_zero J zero,add_zero]
  let r := d.lead/10
  have rp : 0<r := div_pos pos (by norm_num)
  have gr : g=r*optimalParameter 11 := by
    have pa := (parameter_spec 11 (by decide)).1
    have ee : g^2=(r*optimalParameter 11)^2 := by
      rw [hg,mul_pow,show r^2=1/10 by dsimp [r]; nlinarith only [sq]]
      unfold scaleT; ring
    exact (sq_eq_sq₀ gp.le (mul_pos rp pa).le).mp ee
  obtain ⟨z,unit,flat⟩ := d.rigid s.zero pos tail
  refine ⟨r,z,rp,unit,fun i j => ?_⟩
  unfold test; rw [family_apply]
  by_cases ij : i=j
  · subst j
    have u : z i*conj (z i)=1 := by rw [mul_comm,conj_prod,unit,Complex.ofReal_one]
    rw [diag,if_pos rfl]
    dsimp only [negDiag]; rw [one,mul_one,gr,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_neg]
    linear_combination (r:ℂ)*(optimalParameter 11:ℂ)*u
  · have eq := congrArg (fun M : Mat => M i j) ex
    simp [hollow,ij] at eq
    rw [eq,flat i j ij,if_neg ij,mul_one]

theorem orbit_of_tie (X : Mat) (hn : 0<norm4 X^4) (hx : score X=0) : InOrbit X := by
  have hp : 0<fro (hollow X) := by
    rcases (fro_nn (hollow X)).eq_or_lt with h|h
    · have a := (parameter_spec 11 (by decide)).1
      rw [diagonal_case X h.symm] at hx
      exact False.elim ((show 0<720*optimalParameter 11*norm4 X^4 by positivity).ne' hx)
    · exact h
  obtain ⟨R,g,u,y,rp,hu,yn,gp,hg,n,d⟩ := normalize X hp
  have et : score (move u (fun _ => 1) X)=0 := by
    rw [move_score R u _ hu (by simp [mag]),hx,mul_zero]
  obtain ⟨r,z,pr,hz,eq⟩ := normalized_tie _ n g hg gp y yn d et
  let v := fun i => ((r⁻¹:ℝ):ℂ)*conj (z i)*u i
  refine ⟨(r⁻¹)^2*R,v,z,by positivity,?_,hz,?_⟩
  · intro i
    dsimp only [v]; rw [mag_mul,mag_mul,mag_scalar,mag_conj,hz,hu,mul_one]
  · apply Matrix.ext; intro i j
    have unit (k) : conj (z k)*z k=1 := by rw [conj_prod,hz,Complex.ofReal_one]
    have cancel : ((r⁻¹:ℝ):ℂ)*(r:ℂ)=1 := by rw [← Complex.ofReal_mul,inv_mul_cancel₀ pr.ne',Complex.ofReal_one]
    have el : u i*X i j=(r:ℂ)*z i*test i j*conj (z j) := by simpa [move] using eq i j
    calc
      _ = ((r⁻¹:ℝ):ℂ)*conj (z i)*(u i*X i j)*z j := by simp only [move,v,Matrix.of_apply]; ring
      _ = (((r⁻¹:ℝ):ℂ)*(r:ℂ))*(conj (z i)*z i)*(conj (z j)*z j)*test i j := by rw [el]; ring
      _ = _ := by rw [cancel,unit,unit]; ring

/-- All extremizers of positive fourth moment, with both directions
of the classification including the test matrix and its entire orbit. -/
theorem eleven_extremizers (X : Mat) :
    (0<norm4 X^4 ∧ energy 11 (optimalParameter 11) 0*norm4 X^4 =
      energy 11 (-(optimalParameter 11)) 0*norm4 (flip 11 X)^4) ↔ InOrbit X := by
  constructor
  · rintro ⟨h,e⟩; exact orbit_of_tie X h (sub_eq_zero.mpr e)
  · rintro ⟨R,u,v,rp,hu,hv,eq⟩
    have h := move_score R u v hu hv X
    have e := move_moment R u v hu hv X
    rw [eq,test_score.1] at h
    rw [eq] at e
    constructor
    · by_contra! neg
      linarith only [e,test_score.2,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R) neg]
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (sq_pos_of_pos rp).ne')

/-- Closed form for the fourth power of the ordinary induced norm. -/
theorem eleven_formula :
    let a := optimalParameter 11
    IsGreatest {r : ℝ | ∃ X : Mat,0<norm4 X^4 ∧ r=norm4 (flip 11 X)^4/norm4 X^4}
      ((a*(a^2+30)+90)/(a*(a^2+30)-90)) := by
  have eq := optimal_ratio_formula 11 (by decide)
  norm_num at eq
  have h := eleven_maximum
  rw [eq] at h
  exact h

end LEMA.SchurSmall.DualPaths.Eleven
