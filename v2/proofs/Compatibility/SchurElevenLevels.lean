import Compatibility.SchurSpectralEleven
import Compatibility.SchurElevenSharp
import Compatibility.SchurElevenColumns
import Compatibility.SchurElevenContraction

/-! The exact norm at every positive level, for both dual exponents. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Exact
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap

set_option maxHeartbeats 3200000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pin (X : Blocks 11 ι) := bd (fun i => block X i i)

def proj11 (ι : Type) [DecidableEq ι] (i : J) : Blocks 11 ι :=
  Matrix.diagonal fun k => if k.1=i then (1:ℂ) else 0

omit [Fintype ι] in
theorem proj_adj11 (i : J) : (proj11 ι i)ᴴ=proj11 ι i := by
  ext x y
  by_cases h : x=y
  · subst y
    by_cases k : x.1=i <;> simp [proj11,k]
  · simp [proj11,h,Ne.symm h]

theorem proj_sq11 (i : J) : proj11 ι i * proj11 ι i=proj11 ι i := by
  ext x y
  unfold proj11
  rw [Matrix.mul_diagonal]
  by_cases h : x=y
  · subst y
    by_cases k : x.1=i <;> simp [k]
  · simp [h]

omit [Fintype ι] in
theorem proj_total : ∑ i, proj11 ι i=1 := by
  ext x y
  by_cases h : x=y
  · subst y; simp [Matrix.sum_apply,proj11]
  · simp [Matrix.sum_apply,proj11,h]

omit [Fintype ι] [DecidableEq ι] in
theorem pin_adj (X : Blocks 11 ι) (h : Xᴴ=X) : (pin X)ᴴ=pin X := by
  unfold pin
  rw [bd_adj]
  simp only [← block_adj,h]

theorem pin_comm (X : Blocks 11 ι) (i : J) :
    pin X*proj11 ι i=proj11 ι i*pin X := by
  ext ⟨j,x⟩ ⟨k,y⟩
  unfold proj11
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases jk : j=k
  · subst k; rw [mul_comm]
  · simp [pin,bd,assemble,jk]

theorem pin_col (X : Blocks 11 ι) (i : J) :
    proj11 ι i*X*proj11 ι i=pin X*proj11 ι i := by
  ext ⟨j,x⟩ ⟨k,y⟩
  unfold proj11
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases a : k=i
  · subst k
    by_cases d : j=i
    · subst j; simp [pin,bd,assemble,block]
    · simp [pin,bd,assemble,d]
  · simp [a]

omit [DecidableEq ι] in
theorem comm_prod (T W P : M ι) (t : T*P=P*T) (w : W*P=P*W) :
    T*W*P=P*(T*W) := by rw [Matrix.mul_assoc,w,← Matrix.mul_assoc,t,Matrix.mul_assoc]

theorem word_data (A Y : Blocks 11 ι) (ha : Aᴴ=A) (hy : Yᴴ=Y)
    (za : pin A=0) (cy : ∀ i, Y*proj11 ι i=proj11 ι i*Y) :
    Words A Y (pin (A*A)) := by
  let D := pin (A*A)
  have pd (i : J) : D*proj11 ι i=proj11 ι i*D := pin_comm _ _
  have py (i : J) := comm_prod Y Y (proj11 ι i) (cy i) (cy i)
  have trace (X T : Blocks 11 ι) (pt : ∀ i,T*proj11 ι i=proj11 ι i*T) :
      trR (T*X)=trR (T*pin X) :=
    congrArg Complex.re (compress_trace (proj11 ι) proj_sq11 proj_total X (pin X) T (pin_col X) pt)
  have zero (T : Blocks 11 ι) (pt : ∀ i,T*proj11 ι i=proj11 ι i*T) :
      trR (T*A)=0 := by rw [trace A T pt,za,mul_zero]; simp [trR]
  have cyclic (X T : Blocks 11 ι) : trR (X*T)=trR (T*X) :=
    congrArg Complex.re (Matrix.trace_mul_comm _ _)
  refine ⟨ha,hy,pin_adj _ (by rw [Matrix.conjTranspose_mul,ha]),?_,trace _ D pd,?_,?_,?_⟩
  · rw [cyclic]
    exact zero _ (fun i => comm_prod _ _ _ (cy i) (py i))
  · rw [cyclic,← trace (A*A) (Y*Y) py,cyclic,Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc,cyclic,← Matrix.mul_assoc]
    exact zero _ (fun i => comm_prod _ _ _ (cy i) (pd i))
  · rw [← Matrix.mul_assoc]
    exact zero _ (fun i => comm_prod _ _ _ (pd i) (cy i))

theorem high_pin (A Y : Blocks 11 ι) (za : pin A=0)
    (cy : ∀ i, Y*proj11 ι i=proj11 ι i*Y) (i : J) :
    proj11 ι i*(high A Y*high A Y)*proj11 ι i=retained Y (pin (A*A))*proj11 ι i := by
  let P := proj11 ι i
  have z : P*A*P=0 := by unfold P; rw [pin_col,za,zero_mul]
  have c : Y*P=P*Y := cy i
  have e1 : P*(Y*Y)*P=Y*Y*P := by
    rw [← comm_prod Y Y P c c,Matrix.mul_assoc,proj_sq11]
  have e2 : P*(Y*A)*P=0 := by
    rw [← Matrix.mul_assoc,← c,Matrix.mul_assoc Y P A,Matrix.mul_assoc,z,mul_zero]
  have e3 : P*(A*Y)*P=0 := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc A Y,c,← Matrix.mul_assoc A P,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,z,zero_mul]
  have e4 : P*(A*A)*P=pin (A*A)*P := pin_col _ _
  have ten : ((10:ℝ):ℂ)*((10:ℝ):ℂ)=((100:ℝ):ℂ) := by norm_num
  change P*(high A Y*high A Y)*P=retained Y (pin (A*A))*P
  simp only [high,retained,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
    e1,e2,e3,e4,smul_smul,ten,smul_zero,add_zero,zero_add]

theorem hermitian_sharp (X : Blocks 11 ι) (hx : Xᴴ=X) :
    moment (reflect X) ≤ ratio*moment X := by
  let A := X-pin X
  let Y := ((-10/par:ℝ):ℂ) • pin X
  have hp := pin_adj X hx
  have ha : Aᴴ=A := by simp only [A,Matrix.conjTranspose_sub,hx,hp]
  have hy : Yᴴ=Y := by
    simp only [Y,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,hp]
  have za : pin A=0 := by
    have e (i : J) : block A i i=0 := by simp [A,block_sub,pin,bd]
    ext ⟨i,x⟩ ⟨j,y⟩
    simp [pin,bd,assemble,e]
  have cy (i : J) : Y*proj11 ι i=proj11 ι i*Y := by
    rw [show Y=((-10/par:ℝ):ℂ) • pin X by rfl,Matrix.smul_mul,Matrix.mul_smul,pin_comm]
  have wd := word_data A Y ha hy za cy
  have hh : (high A Y)ᴴ=high A Y := by
    simp only [high,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
      Complex.star_def,Complex.conj_ofReal,ha,hy]
  have v : Variance (Fin 11 × ι) := variance_bound
  have col := column_bound v (high A Y) Y (retained Y (pin (A*A))) hh hy
    (proj11 ι) proj_adj11 proj_sq11 proj_total cy (high_pin A Y za cy)
  have h := sharp_from_variance A Y _ wd col
  have pn := quartic.1.ne'
  have before : trial A Y (-par/10)=X := by
    unfold trial Y A
    rw [smul_smul,← Complex.ofReal_mul,show -par/10*(-10/par)=1 by field_simp,
      Complex.ofReal_one,one_smul,sub_add_cancel]
  have after : trial A Y (par/10)=reflect X := by
    unfold trial Y
    rw [smul_smul,← Complex.ofReal_mul,show par/10*(-10/par)= -1 by field_simp,
      Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul,← sub_eq_add_neg]
    apply by_blocks
    intro i j
    by_cases h : i=j
    · subst j; simp [A,block_sub,pin,bd,reflect]
    · simp [A,block_sub,pin,bd,reflect,h]
  rwa [before,after] at h

theorem sharp_moment (X : Blocks 11 ι) : moment (reflect X) ≤ ratio*moment X := by
  have h := hermitian_sharp (liftHerm X) (lift_adj X)
  rw [← lift_reflect,lift_moment,lift_moment] at h
  linarith only [h]

/-- Repeat a scalar input on each of the m coordinates. -/
def repeat11 (m : ℕ) (Z : Sq 11) : Blocks 11 (Fin m) :=
  Matrix.of fun i j => if i.2=j.2 then Z i.1 j.1 else 0

theorem repeat_moment (m : ℕ) (Z : Sq 11) :
    moment (repeat11 m Z) = m*moment Z := by
  have adj : (repeat11 m Z)ᴴ=repeat11 m Zᴴ := by
    ext ⟨i,x⟩ ⟨j,y⟩
    by_cases h : x=y
    · subst y; simp [repeat11]
    · simp [repeat11,h,Ne.symm h]
  have mul (U V : Sq 11) : repeat11 m U*repeat11 m V=repeat11 m (U*V) := by
    ext ⟨i,x⟩ ⟨j,y⟩
    by_cases h : x=y
    · subst y
      simp [repeat11,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul]
    · simp [repeat11,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,h]
  have tr (M : Sq 11) : (repeat11 m M).trace.re=m*M.trace.re := by
    simp [repeat11,Matrix.trace,Matrix.diag,Fintype.sum_prod_type,Complex.re_sum,
      nsmul_eq_mul,Finset.mul_sum]
  rw [moment,adj,pow_two,mul,mul,tr,moment,pow_two]

theorem repeat_sign (m : ℕ) (Z : Sq 11) :
    reflect (repeat11 m Z)=repeat11 m (flip 11 Z) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases a : i=j <;> by_cases b : x=y <;>
    simp [reflect,assemble,block,repeat11,flip_apply,a,b]

theorem attain (m : ℕ) (hm : 0 < m) :
    ∃ X : Blocks 11 (Fin m), 0 < moment X ∧ moment (reflect X) / moment X = ratio := by
  have h := LEMA.SchurSmall.DualPaths.Eleven.eleven_formula
  obtain ⟨Z,hz,he⟩ := h.1
  rw [norm4_pow_four] at hz
  change ratio=norm4 (flip 11 Z)^4/norm4 Z^4 at he
  rw [norm4_pow_four,norm4_pow_four] at he
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  refine ⟨repeat11 m Z,by rw [repeat_moment]; exact mul_pos hp hz,?_⟩
  rw [repeat_sign,repeat_moment,repeat_moment,mul_div_mul_left _ _ hp.ne',he]

/-- Every finite positive level has the ordinary optimum. -/
theorem all_levels (m : ℕ) (hm : 0<m) :
    levelNorm 11 m ^ 4=ratio ∧ level43 11 m ^ 4=ratio := by
  rw [level_duality,and_self]
  obtain ⟨X,hx,h⟩ := attain m hm
  have nn : 0 ≤ norm4 (reflect X)/norm4 X := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have low := pow_le_pow_left₀ nn ((level_spec 11 m).2 X) 4
  rw [div_pow,norm4_pow_four,norm4_pow_four,h] at low
  have pos : 0 ≤ ratio := by rw [← h]; exact div_nonneg (moment_nonneg _) hx.le
  let q := Real.sqrt (Real.sqrt ratio)
  have hq : 0≤q := Real.sqrt_nonneg _
  have q4 : q^4=ratio := by
    unfold q
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt pos]
  have bound : levelNorm 11 m ≤ q := by
    unfold levelNorm
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨Y,rfl⟩
    change norm4 (reflect Y) / norm4 Y ≤ q
    rcases (show 0 ≤ norm4 Y from Real.sqrt_nonneg _).eq_or_lt with hz | hp
    · rw [← hz,div_zero]; exact hq
    apply (div_le_iff₀ hp).2
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (mul_nonneg hq hp.le)
    rw [mul_pow,q4,norm4_pow_four,norm4_pow_four]
    exact sharp_moment Y
  exact le_antisymm ((pow_le_pow_left₀ (nn.trans ((level_spec 11 m).2 X)) bound 4).trans_eq q4) low

theorem stable (m : ℕ) (hm : 0<m) :
    levelNorm 11 m=levelNorm 11 1 ∧ level43 11 m=level43 11 1 := by
  rw [level_duality,level_duality,and_self]
  have nonneg (k : ℕ) : 0 ≤ levelNorm 11 k :=
    (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ((level_spec 11 k).2 0)
  have w := (all_levels m hm).1.trans (all_levels 1 (by decide)).1.symm
  exact le_antisymm
    (le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (nonneg 1) w.le)
    (le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (nonneg m) w.ge)

theorem supremum_attained :
    supremum (levelNorm 11)=levelNorm 11 1 ∧ supremum (level43 11)=level43 11 1 := by
  rw [show level43 11=levelNorm 11 from funext (level_duality 11),and_self]
  let S := {v : ℝ | ∃ m : ℕ, 0 < m ∧ v = levelNorm 11 m}
  have one : levelNorm 11 1 ∈ S := ⟨1,by decide,rfl⟩
  have cap : levelNorm 11 1 ∈ upperBounds S := by
    rintro _ ⟨m,hm,rfl⟩
    exact (stable m hm).1.le
  have lub := isLUB_csSup (show S.Nonempty from ⟨_,one⟩) (show BddAbove S from ⟨_,cap⟩)
  exact le_antisymm (lub.2 cap) (lub.1 one)

/-! A concrete use of the exact bound. Start the projection construction
with six identities and six zero projections instead of twelve identities.
One complement step suffices, and all resulting ranks are at most five. -/

def halfSeed (i : I) : M (Fin 1) := if i.val < 6 then 1 else 0

theorem half_sum : ∑ i, halfSeed i = ((6:ℝ):ℂ) • (1 : M (Fin 1)) := by
  unfold halfSeed
  rw [← Finset.sum_filter (s := Finset.univ) (fun i : I => i.val < 6) (fun _ => (1 : M (Fin 1))),Finset.sum_const,
    show (Finset.univ.filter (fun i : I => i.val < 6)).card=6 by decide,
    ← Nat.cast_smul_eq_nsmul ℂ,Nat.cast_ofNat,Complex.ofReal_ofNat]

theorem half_trace : (∑ i, (halfSeed i).trace).re=6 := by
  rw [← Matrix.trace_sum,half_sum,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  norm_num [Matrix.trace,Matrix.diag]

def six : Family 6 (Fin 1) where
  e := halfSeed
  adj := by intro i; unfold halfSeed; split <;> simp
  sq := by intro i; unfold halfSeed; split <;> simp
  total := by intro i; rw [half_sum,Matrix.mul_smul,Matrix.mul_one]
  pos := by rw [half_trace]; norm_num

theorem five_ranks (i : I) : (newE six i).trace.re ≤ 5 := by
  have tr : (bd six.e).trace.re = 6 := by
    rw [trace_blocks]
    simpa [bd,six] using half_trace
  have ns : 0 ≤ (six.e i).trace.re := by
    change 0 ≤ (halfSeed i).trace.re
    unfold halfSeed
    split <;> norm_num [Matrix.trace,Matrix.diag]
  have qt : (rest six).trace.re=5 := by
    rw [rest,Matrix.trace_sub,tr_proj,Complex.sub_re,Complex.re_ofReal_mul,tr]
    norm_num
  rw [newE,Matrix.trace_sub,Matrix.trace_smul,piece_trace six (by norm_num),smul_eq_mul,
    Complex.sub_re,qt,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  rw [← mul_assoc (1-(6:ℝ)⁻¹)⁻¹ (1-(6:ℝ)⁻¹),inv_mul_cancel₀ (by norm_num),one_mul]
  exact sub_le_self _ ns

theorem witness_five :
    ∃ X : B (Fin 5), 0 < moment X ∧
      moment (reflect X) / moment X = 75730247446207/12993489345267 := by
  have ha : 1 < nextA 6 := by norm_num [nextA]
  let g := iterate six (by norm_num) (by linarith only [ha])
  have ranks (i : I) : (g.e i).trace.re ≤ (↑(5:ℕ):ℝ) := by
    rw [Nat.cast_ofNat]
    exact five_ranks i
  have pos : 0 < law (nextA 6)⁻¹ (-86) 53 := by norm_num [nextA,law]
  obtain ⟨X,hx,h⟩ := realize_law g ha (m := 5) ranks (-86) 53 pos
  refine ⟨X,hx,?_⟩
  rw [h]
  norm_num [reflectedLaw,mean,law,nextA]

theorem ratio_cut : ratio < 5828322/1000000 := by
  have lower : (31753992:ℝ)/10000000 < par := by
    by_contra! h
    have h2 := pow_le_pow_left₀ quartic.1.le h 2
    have h4 := pow_le_pow_left₀ quartic.1.le h 4
    linarith only [h2,h4,quartic.2]
  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 31753992/10000000) lower.le 3
  unfold ratio
  rw [show par*(par^2+30)=par^3+30*par by ring]
  apply (div_lt_iff₀ (by linarith only [h3,lower] : 0 < par^3+30*par-90)).2
  linarith only [h3,lower]

/-- At both exponents the level-five norm for twelve blocks already
beats the supremum of all eleven-block levels. -/
theorem separation_five :
    supremum (levelNorm 11)^4 < 5828322/1000000 ∧
    5828322/1000000 < levelNorm 12 5 ^ 4 ∧
    supremum (level43 11)^4 < 5828322/1000000 ∧
    5828322/1000000 < level43 12 5 ^ 4 := by
  have low : supremum (levelNorm 11)^4 < 5828322/1000000 := by
    rw [supremum_attained.1,(all_levels 1 (by decide)).1]
    exact ratio_cut
  obtain ⟨X,_,h⟩ := witness_five
  have hi := pow_le_pow_left₀ (show 0 ≤ norm4 (reflect X) / norm4 X from
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ((level_spec 12 5).2 X) 4
  rw [div_pow,norm4_pow_four,norm4_pow_four,h] at hi
  have hi' : (5828322:ℝ)/1000000 < 75730247446207/12993489345267 := by norm_num
  rw [show level43 11=levelNorm 11 from funext (level_duality 11),level_duality]
  exact ⟨low,hi'.trans_le hi,low,hi'.trans_le hi⟩

end LEMA.Schur.SchattenFour.Reflection.Twelve.Exact
