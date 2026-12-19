import Compatibility.SchurAmplificationBlocks

open Matrix Filter Topology
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve

set_option maxHeartbeats 1400000

/-- Fourth power bound uniform over arbitrary finite block sizes. -/
def Uniform (C : ℝ) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : B ι),
    moment (reflect X) ≤ C*moment X

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ℝ} (f : Family a ι)

def witness (x y : ℝ) : B ι := (x:ℂ) • proj f + (y:ℂ) • rest f

theorem witness_moment (ha : 1<a) (x y : ℝ) :
    moment (witness f x y) = (bd f.e).trace.re * law a⁻¹ x y := by
  have pq : proj f * rest f=0 := by rw [rest,mul_sub,proj_bd,proj_sq f ha,sub_self]
  have qp : rest f * proj f=0 := by rw [rest,sub_mul,bd_proj,proj_sq f ha,sub_self]
  have herm : (witness f x y)ᴴ=witness f x y := by simp [witness,proj_adj,rest_adj]
  have sq (u v : ℝ) : witness f u v * witness f u v=witness f (u^2) (v^2) := by
    simp only [witness,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,proj_sq f ha,
      rest_sq f ha,pq,qp,smul_zero,zero_add,add_zero,smul_smul,Complex.ofReal_mul,pow_two]
  rw [moment,herm,sq,pow_two,sq,witness,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,
    rest,Matrix.trace_sub,tr_proj]
  simp only [smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul,Complex.sub_re,law]
  ring

theorem witness_reflect (x y : ℝ) :
    reflect (witness f x y)=witness f (x-2*mean a⁻¹ x y) (y-2*mean a⁻¹ x y) := by
  have sub : witness f (x-2*mean a⁻¹ x y) (y-2*mean a⁻¹ x y) =
      witness f x y - ((2*mean a⁻¹ x y:ℝ):ℂ) • bd f.e := by
    simp only [witness,Complex.ofReal_sub,sub_smul,rest,smul_sub]
    abel
  rw [sub]
  apply by_blocks
  intro i j
  by_cases ij : i=j
  · subst j
    have d : block (witness f x y) i i=(mean a⁻¹ x y:ℂ) • f.e i := by
      simp only [witness,block_add,block_scale,rest,block_sub,bd,proj,block_of,
        if_true,f.sq,smul_sub,smul_smul,← sub_smul,← add_smul]
      push_cast [mean]
      congr 1
      ring
    rw [reflect,block_of,if_pos rfl,block_sub,d,block_scale,bd,block_of,if_pos rfl]
    rw [Complex.ofReal_mul,Complex.ofReal_ofNat,mul_smul,two_smul]
    abel
  · simp [reflect,block_sub,block_scale,bd,ij]

include f in
theorem law_bound (ha : 1<a) {C : ℝ} (hc : Uniform C) (x y : ℝ) :
    reflectedLaw a⁻¹ x y ≤ C * law a⁻¹ x y := by
  have h := hc ι (witness f x y)
  rw [witness_reflect,witness_moment f ha,witness_moment f ha,mul_left_comm C] at h
  exact le_of_mul_le_mul_left h (tr_pos f)

def target := 6+2*Real.sqrt 2*Real.sqrt 3

theorem target_spec : 10<target ∧ target<12 ∧ target^2-12*target+12=0 := by
  let z := Real.sqrt 2 * Real.sqrt 3
  have h : z^2=6 := by
    unfold z
    rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    norm_num
  have zp : 0<z := by unfold z; positivity
  rw [show target=6+2*z by unfold target z; ring]
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [h,zp]

theorem step_bound {b : ℝ} (h : target≤b) :
    target≤nextA b ∧ nextA b-target ≤ (1/2)*(b-target) := by
  have t := target_spec.1
  have e : nextA b-target=(b-target)/((b-1)*(target-1)) := by
    have b0 : 0<b := by linarith
    have bt : 0<b-1 := by linarith
    have tt : 0<target-1 := by linarith
    rw [nextA,show 1-b⁻¹=(b-1)/b by field_simp,inv_div]
    field_simp
    linear_combination (1-b)*target_spec.2.2
  have hh : 2 ≤ (b-1)*(target-1) := by nlinarith [mul_le_mul_of_nonneg_right h (show 0≤target-1 by linarith)]
  constructor
  · rw [← sub_nonneg,e]; exact div_nonneg (by linarith) (by linarith)
  · rw [e,div_le_iff₀ (by linarith : 0<(b-1)*(target-1))]
    nlinarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h)]

def level : ℕ → ℝ
  | 0 => 12
  | k+1 => nextA (level k)

theorem level_range (k : ℕ) :
    target≤level k ∧ level k≤target+(1/2)^k*(12-target) := by
  induction k with
  | zero => simp [level,target_spec.2.1.le]
  | succ k ih =>
    rw [level,pow_succ]
    exact ⟨(step_bound ih.1).1,by linarith only [ih.2,(step_bound ih.1).2]⟩

theorem level_limit : Tendsto level atTop (𝓝 target) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1:ℝ)/2<1)).mul_const (12-target)
  have w : Tendsto (fun _ : ℕ => target) atTop (𝓝 target) := tendsto_const_nhds
  have v := w.add h
  rw [zero_mul,add_zero] at v
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le w v
    (fun k => (level_range k).1) (fun k => (level_range k).2)

theorem all_levels {C : ℝ} (hc : Uniform C) (x y : ℝ) (k : ℕ) :
    reflectedLaw (level k)⁻¹ x y ≤ C * law (level k)⁻¹ x y := by
  have aux (n : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι),
      Nonempty (Family (level n) ι) := by
    induction n with
    | zero => exact ⟨Fin 1,inferInstance,inferInstance,⟨seed⟩⟩
    | succ n ih =>
      obtain ⟨τ,ft,de,⟨g⟩⟩ := ih
      have ha : 1<level n := by linarith [(level_range n).1,target_spec.1]
      have hb : 0<nextA (level n) := by linarith [(step_bound (level_range n).1).1,target_spec.1]
      exact ⟨I × τ,inferInstance,inferInstance,⟨iterate g ha hb⟩⟩
  obtain ⟨τ,ft,de,⟨g⟩⟩ := aux k
  exact law_bound g (by linarith [(level_range k).1,target_spec.1]) hc x y

theorem optimal_law :
    ∃ x y : ℝ, 0<law target⁻¹ x y ∧
      reflectedLaw target⁻¹ x y=(3+2*Real.sqrt 2)*law target⁻¹ x y := by
  let r := Real.sqrt 2
  let u := Real.sqrt 3
  have hr : r^2=2 := Real.sq_sqrt (by norm_num)
  have hu : u^2=3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0<r := Real.sqrt_pos.2 (by norm_num)
  have hu0 : 0<u := Real.sqrt_pos.2 (by norm_num)
  have hru : r<u := by
    by_contra! h
    nlinarith only [hr, hu, mul_nonneg (sub_nonneg.mpr h) (add_pos hr0 hu0).le]
  let a := r+u
  let b := r-u
  have ha : 0<a := add_pos hr0 hu0
  have hb : b<0 := sub_neg.mpr hru
  have hab : 0<a-b := by linarith
  let p := -b/(a-b)
  have hp : 0<p := div_pos (neg_pos.mpr hb) hab
  have hp' : p<1 := by dsimp [p]; apply (div_lt_iff₀ hab).2; linarith
  have hz : p*a+(1-p)*b=0 := by
    dsimp [p]; field_simp [hab.ne']; ring
  have hm : mean p (1-a) (1-b)=1 := by unfold mean; linear_combination -hz
  have ha2 : a^2=2*r*a+1 := by dsimp [a]; nlinarith only [hr, hu]
  have hb2 : b^2=2*r*b+1 := by dsimp [b]; nlinarith only [hr, hu]
  have term (v : ℝ) (hv : v^2=2*r*v+1) :
      (1+v)^4-(3+2*r)*(1-v)^4=(32+16*r)*v := by
    linear_combination ((-2-2*r)*v^2+(8+4*r)*v+(2+2*r))*hv+
      (-4*v^3+8*v^2+4*v)*hr
  have pt : target⁻¹=p := by
    have e : target*p=1 := by
      dsimp [p]; rw [← mul_div_assoc,div_eq_iff hab.ne']
      change (6+2*r*u)*(-(r-u))=1*((r+u)-(r-u))
      linear_combination (-2*u)*hr + (2*r)*hu
    exact inv_eq_of_mul_eq_one_right e
  rw [pt]
  refine ⟨1-a, 1-b, ?_, ?_⟩
  · unfold law
    have : 0 < 1-b := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg hp.le (by positivity))
      (mul_pos (sub_pos.mpr hp') (pow_pos this _))
  · unfold reflectedLaw
    rw [hm]
    unfold law
    change _ = (3+2*r)*_
    linear_combination p*term a ha2 + (1-p)*term b hb2 + (32+16*r)*hz


theorem sharp_lower {C : ℝ} (hc : Uniform C) : 3+2*Real.sqrt 2 ≤ C := by
  obtain ⟨x,y,hpos,heq⟩ := optimal_law
  have hw := level_limit.inv₀ (show target≠0 by linarith [target_spec.1])
  have hl : Continuous (fun q : ℝ => reflectedLaw q x y) := by unfold reflectedLaw law mean; fun_prop
  have hr : Continuous (fun q : ℝ => C*law q x y) := by unfold law; fun_prop
  have h : reflectedLaw target⁻¹ x y ≤ C * law target⁻¹ x y :=
    le_of_tendsto_of_tendsto (hl.continuousAt.tendsto.comp hw)
      (hr.continuousAt.tendsto.comp hw) (Eventually.of_forall (all_levels hc x y))
  rw [heq] at h
  exact le_of_mul_le_mul_right h hpos

end LEMA.Schur.SchattenFour.Reflection.Twelve
