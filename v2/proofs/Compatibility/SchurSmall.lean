import Compatibility.SchurHollowGram
import Compatibility.SchurHollowDual
import Compatibility.SchurRestrictedOptimum

open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection
open LEMA.SchurSmall

def hollow {d : ℕ} (X : Sq d) := X - Matrix.diagonal (fun i => X i i)

private theorem hollow_diag {d : ℕ} (X : Sq d) (i : Fin d) : hollow X i i=0 := by simp [hollow]

/-- Column and row fourth energies of the hollow part, summed over both orientations. -/
def hollowEnergy {d : ℕ} (X : Sq d) := rowEnergy (hollow X)+rowEnergy (hollow X)ᴴ

/-- Off-diagonal squared Gram masses of the hollow part and its adjoint. -/
def hollowMass {d : ℕ} (X : Sq d) := gramMass (hollow X)+gramMass (hollow X)ᴴ

private theorem mass_le {d : ℕ} (hd : 3≤d) (X : Sq d) :
    hollowMass X ≤ (((d:ℝ)-2)^2/((d:ℝ)-1))*hollowEnergy X := by
  have h := gram_bound (A := hollow X) hd (hollow_diag X)
  have h' := gram_bound (A := (hollow X)ᴴ) hd
    (by simp [Matrix.conjTranspose_apply, hollow_diag])
  unfold hollowMass gramMass hollowEnergy rowEnergy
  rw [mul_add]
  exact add_le_add h h'

/-- Dual inequality in terms of the hollow energy and Gram mass of a square matrix. -/
theorem hollow_dual_bound {d : ℕ} (X : Sq d) (t u : ℝ) (ht : 0≤t) :
    (1-t^2)*hollowEnergy X-(((t+3)/2)*u^2-1)*hollowMass X ≤
      (1+((t+3)/2)*u)*norm4 X^4+(1-((t+3)/2)*u)*norm4 (flip d X)^4 := by
  let w := fun i => X i i
  have plus : joined (hollow X) w=X := by simp [joined, hollow, w]
  have minus : joined (hollow X) (-w)=flip d X := by
    ext i j
    by_cases e : i=j
    · subst j; simp [joined, w, hollow, flip_apply]
    · simp [joined, w, hollow, flip_apply, e]
  simpa only [norm4_pow_four, plus, minus, hollowEnergy, hollowMass] using
    dual_bound (hollow X) w (hollow_diag X) t u ht

private theorem optimal_dual {d : ℕ} (hd : 3≤d) (X : Sq d)
    (hm : let c := (d:ℝ)-1
          let t := (optimalParameter d)^2/c
          (1-t^2)*hollowMass X ≤ (1-t^2)*(((c-1)^2/c)*hollowEnergy X)) :
    energy d (-(optimalParameter d)) 0 * norm4 (flip d X)^4 ≤
      energy d (optimalParameter d) 0 * norm4 X^4 := by
  let c := (d:ℝ)-1
  let a := optimalParameter d
  let t := a^2/c
  let u := 2*a/(c-1)
  let K := (t+3)/2
  let L := (c-1)^2/c
  obtain ⟨ha, hs⟩ := parameter_spec d hd
  change 0<a at ha
  change 3*a^4+6*c*a^2=c*((c-1)^2+c) at hs
  have hn : (3:ℝ)≤(d:ℝ) := by exact_mod_cast hd
  have hc : 0<c := by dsimp [c]; linarith
  have hc' : 0<c-1 := by dsimp [c]; linarith
  have hL : 0<L := div_pos (sq_pos_of_pos hc') hc
  have ht : 0≤t := div_nonneg (sq_nonneg _) hc.le
  have ht' : 3*t^2+6*t=1+L := by
    dsimp [t,L]; field_simp [hc.ne']; nlinarith only [hs]
  have ident : (K*u^2-1)*L=1-t^2 := by
    have e : (K*u^2-1)*L=2*t*(t+3)-L := by
      dsimp [K,u,t,L]; field_simp [hc.ne',hc'.ne']
    rw [e]; nlinarith only [ht']
  change (1-t^2)*hollowMass X ≤ (1-t^2)*(L*hollowEnergy X) at hm
  have cost : (K*u^2-1)*hollowMass X ≤ (1-t^2)*hollowEnergy X := by
    apply (mul_le_mul_iff_of_pos_right hL).mp
    calc
      _ = (1-t^2)*hollowMass X := by rw [← ident]; ring
      _ ≤ _ := hm
      _ = _ := by ring
  have raw := hollow_dual_bound X t u ht
  change (1-t^2)*hollowEnergy X-(K*u^2-1)*hollowMass X ≤ (1+K*u)*_+(1-K*u)*_ at raw
  have comb : 0≤(1+K*u)*norm4 X^4+(1-K*u)*norm4 (flip d X)^4 := by
    linarith only [cost, raw]
  have dim : (d:ℝ)=c+1 := by dsimp [c]; ring
  let s := 4*a*c*(c-1)
  have hs0 : 0<s := by dsimp [s]; positivity
  have e₁ : energy d (-a) 0=s*(K*u-1) := by
    have e : s*(K*u-1)=4*a*(a*(a^2+3*c)-c*(c-1)) := by
      dsimp [s,K,u,t]; field_simp [hc.ne',hc'.ne']
    rw [e, dim]; unfold energy; nlinarith only [hs]
  have e₂ : energy d a 0=s*(1+K*u) := by
    have e : s*(1+K*u)=4*a*(a*(a^2+3*c)+c*(c-1)) := by
      dsimp [s,K,u,t]; field_simp [hc.ne',hc'.ne']; ring
    rw [e, dim]; unfold energy; nlinarith only [hs]
  change energy d (-a) 0*_ ≤ energy d a 0*_
  rw [e₁,e₂]
  nlinarith only [mul_nonneg hs0.le comb]

/-- Sharp upper bound on every complex square, including nonnormal inputs. -/
theorem small_order_bound (d : ℕ) (hd : 3≤d) (hd' : d≤10) (X : Sq d) :
    energy d (-(optimalParameter d)) 0 * norm4 (flip d X)^4 ≤
      energy d (optimalParameter d) 0 * norm4 X^4 := by
  let c := (d:ℝ)-1
  let a := optimalParameter d
  let t := a^2/c
  have hn : (3:ℝ)≤(d:ℝ) := by exact_mod_cast hd
  have hn' : (d:ℝ)≤10 := by exact_mod_cast hd'
  have hc : 0<c := by dsimp [c]; linarith
  have hc' : c≤9 := by dsimp [c]; linarith
  have hc'' : 1≤c := by dsimp [c]; linarith
  obtain ⟨_, hs⟩ := parameter_spec d hd
  change 3*a^4+6*c*a^2=c*((c-1)^2+c) at hs
  have hL : (c-1)^2/c≤8 := (div_le_iff₀ hc).2 (by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hc'')])
  have ht : 3*t^2+6*t=1+(c-1)^2/c := by
    dsimp [t]; field_simp [hc.ne']; nlinarith only [hs]
  have ht0 : 0≤t := div_nonneg (sq_nonneg _) hc.le
  have ht1 : t≤1 := by
    by_contra! hh
    nlinarith only [ht,hL,hh, mul_pos (sub_pos.mpr hh) (by linarith : 0<t+1)]
  have coeff : 0≤1-t^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht1) (by linarith : 0≤1+t)]
  apply optimal_dual hd X
  change (1-t^2)*_ ≤ (1-t^2)*_
  apply mul_le_mul_of_nonneg_left _ coeff
  simpa only [c, show (d:ℝ)-1-1=(d:ℝ)-2 by ring] using mass_le hd X

/-- The maximum of the full fourth-power quotient is realized by the complex two-value family. -/
theorem small_order_maximum (d : ℕ) (hd : 3≤d) (hd' : d≤10) :
    IsGreatest {r : ℝ | ∃ X : Sq d, 0 < norm4 X^4 ∧ r=norm4 (flip d X)^4/norm4 X^4}
      (energy d (optimalParameter d) 0/energy d (-(optimalParameter d)) 0) := by
  obtain ⟨⟨x,y,hxy,he⟩,_⟩ := restricted_maximum d hd
  refine ⟨⟨family d x y,hxy,he⟩, ?_⟩
  rintro _ ⟨X,hX,rfl⟩
  let a := optimalParameter d
  have hn : (3:ℝ)≤(d:ℝ) := by exact_mod_cast hd
  have h₁ : 0<a^2+0^2+(d:ℝ)-1 := by nlinarith [sq_nonneg a]
  have h₂ : 0≤(d:ℝ)-1 := by linarith
  have hp : 0<energy d (-a) 0 := by unfold energy; rw [neg_sq]; positivity
  apply (div_le_div_iff₀ hX hp).2
  simpa only [mul_comm] using small_order_bound d hd hd' X

/-- In order eleven, any improvement on the family must have its Gram mass strictly
between 7.9 and 8.1 times the symmetrized row energy. No division by that energy is needed. -/
theorem eleven_necessary_band (X : Sq 11)
    (hx : energy 11 (optimalParameter 11) 0*norm4 X^4 <
      energy 11 (-(optimalParameter 11)) 0*norm4 (flip 11 X)^4) :
    (79/10:ℝ)*hollowEnergy X<hollowMass X ∧ hollowMass X<(81/10:ℝ)*hollowEnergy X := by
  constructor
  · by_contra! h
    let t : ℝ := 99165/100000
    let u : ℝ := 7085906/10000000
    let K : ℝ := (t+3)/2
    have hc : 0≤K*u^2-1 := by norm_num [K,t,u]
    have hk : (K*u^2-1)*(79/10)≤1-t^2 := by norm_num [K,t,u]
    have hE : 0≤hollowEnergy X := by
      unfold hollowEnergy rowEnergy
      exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have raw := hollow_dual_bound X t u (by norm_num [t])
    change (1-t^2)*hollowEnergy X-(K*u^2-1)*hollowMass X ≤ (1+K*u)*_+(1-K*u)*_ at raw
    have h₁ := mul_le_mul_of_nonneg_left h hc
    have h₂ := mul_le_mul_of_nonneg_right hk hE
    have cert : (K*u-1)*norm4 (flip 11 X)^4 ≤ (1+K*u)*norm4 X^4 := by
      have cost : (K*u^2-1)*hollowMass X ≤ (1-t^2)*hollowEnergy X :=
        h₁.trans (by simpa only [mul_assoc] using h₂)
      have good := le_trans (sub_nonneg.mpr cost) raw
      apply sub_nonneg.mp
      convert good using 1; ring
    have hr : norm4 (flip 11 X)^4 ≤ (2536372586/435180746:ℝ)*norm4 X^4 := by
      norm_num [K,t,u] at cert
      have hX : 0≤norm4 X^4 := by positivity
      linarith only [cert,hX]
    let a := optimalParameter 11
    have val (z : ℝ) : norm4 (family 11 (z:ℂ) 1)^4=11*energy 11 z 0 := by
      simpa [norm4_pow_four] using moment_family_scaled 11 (z:ℂ) 1
    have fam := optimum_bound 11 (by decide) (((-54/17:ℝ)):ℂ) 1
    rw [flip_family, ← Complex.ofReal_neg, val, val] at fam
    have ein : energy 11 (-54/17) 0=435180746/(11*17^4) := by norm_num [energy]
    have eout : energy 11 (-(-54/17)) 0=2536372586/(11*17^4) := by norm_num [energy]
    rw [ein,eout] at fam
    have pos : 0≤energy 11 (-a) 0 := by unfold energy; norm_num; positivity
    have low : energy 11 (-a) 0*(2536372586/435180746) ≤ energy 11 a 0 := by
      dsimp only [a]; norm_num at fam; linarith only [fam]
    have hp := mul_le_mul_of_nonneg_left hr pos
    have hq := mul_le_mul_of_nonneg_right low (sq_nonneg ((norm4 X)^2))
    change energy 11 a 0*_ < energy 11 (-a) 0*_ at hx
    nlinarith only [hp,hq,hx]
  · by_contra! h
    have hh := mass_le (d:=11) (by decide) X
    norm_num at hh
    have eqn : hollowMass X=(81/10:ℝ)*hollowEnergy X := by linarith only [hh,h]
    apply (not_le_of_gt hx) (optimal_dual (d:=11) (by decide) X (by
      dsimp only
      norm_num; rw [eqn]))
/-- Any order-eleven improvement has a diffuse exterior. The symmetrized row
energy must exceed 180/11 times the sum of the fourth powers of the entries. -/
theorem eleven_diffuse_exterior (X : Sq 11)
    (hx : energy 11 (optimalParameter 11) 0*norm4 X^4 <
      energy 11 (-(optimalParameter 11)) 0*norm4 (flip 11 X)^4) :
    180*entryFourth (hollow X)<11*hollowEnergy X := by
  let O := hollow X
  have u := gram_concentration O (by decide) (hollow_diag X)
  have v := gram_concentration Oᴴ (by decide) (by simp [O,Matrix.conjTranspose_apply,hollow_diag])
  have tr : entryFourth Oᴴ=entryFourth O := by
    change (∑ i, ∑ j, mag (conj (O j i))^2)=∑ i, ∑ j, mag (O i j)^2
    simp only [mag_conj]
    rw [Finset.sum_comm]
  rw [tr] at v
  have h := (eleven_necessary_band X hx).1
  change (79/10:ℝ)*(rowEnergy O+rowEnergy Oᴴ)<gramMass O+gramMass Oᴴ at h
  change 180*entryFourth O<11*(rowEnergy O+rowEnergy Oᴴ)
  simp only [rowEnergy,gramMass] at h ⊢
  norm_num at u v
  linarith only [u,v,h]

/-- At most eight nonzero exterior entries in each row and column suffice
to exclude any strict improvement, with arbitrary complex diagonal entries. -/
theorem eleven_sparse_exclusion (X : Sq 11)
    (hr : ∀ i, (Finset.univ.filter (fun j => (hollow X) i j≠0)).card≤8)
    (hc : ∀ i, (Finset.univ.filter (fun j => (hollow X)ᴴ i j≠0)).card≤8) :
    energy 11 (-(optimalParameter 11)) 0*norm4 (flip 11 X)^4 ≤
      energy 11 (optimalParameter 11) 0*norm4 X^4 := by
  by_contra! hx
  let O := hollow X
  have bound (A : Sq 11) (ha : ∀ i, (Finset.univ.filter (fun j => A i j≠0)).card≤8) :
      rowEnergy A≤8*entryFourth A := by
    simpa only [rowEnergy,entryFourth,Finset.mul_sum] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => sparse_row_fourth A i (ha i))
  have tr : entryFourth Oᴴ=entryFourth O := by
    change (∑ i, ∑ j, mag (conj (O j i))^2)=∑ i, ∑ j, mag (O i j)^2
    simp only [mag_conj]
    rw [Finset.sum_comm]
  have p := bound O hr
  have z := bound Oᴴ hc
  have n : 0≤entryFourth O := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [tr] at z
  have h := eleven_diffuse_exterior X hx
  change 180*entryFourth O<11*(rowEnergy O+rowEnergy Oᴴ) at h
  linarith only [h,p,z,n]

end LEMA.Schur.SchattenFour.Reflection
