import Compatibility.SchurCutFour

/-! A necessary condition on the eleven-block part, uniform in the last
diagonal block. Both corners may be present and the trace may be favorable. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Cut
open LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap
open LEMA.Schur.SchattenFour.Reflection.Twelve.Exact

set_option maxHeartbeats 3200000

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def energy (A : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) :=
  pairing (Wᴴ*W) (Aᴴ*A)+pairing (Z*Zᴴ) (A*Aᴴ)

omit [DecidableEq ι] [DecidableEq κ] in
theorem loop_young (A : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B : M κ) (s : ℝ) :
    0 ≤ s^2*pairing (Z*Zᴴ) (A*Aᴴ)+pairing (W*Wᴴ) (B*Bᴴ)+2*s*loopTerm A Z W B := by
  have pos := gram_trace (((s:ℂ) • A)ᴴ*Z+Wᴴ*B)
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,off_cost] at pos
  have h : (((s:ℂ) • A)*((s:ℂ) • A)ᴴ)=((s^2:ℝ):ℂ) • (A*Aᴴ) := by
    rw [scale_left,show Complex.normSq (s:ℂ)=s^2 by simp [Complex.normSq_apply,pow_two]]
  have l : loopTerm ((s:ℂ) • A) Z W B=s*loopTerm A Z W B := by
    rw [loopTerm,loopTerm,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,
      smul_eq_mul,Complex.re_ofReal_mul]
  rw [h,pair_scale,l] at pos
  linarith only [pos]

omit [DecidableEq ι] [DecidableEq κ] in
theorem energy_young (A : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B : M κ) (s : ℝ) :
    0 ≤ s^2*energy A Z W+energy B W Z+4*s*loopTerm A Z W B := by
  have e : loopTerm Aᴴ Wᴴ Zᴴ Bᴴ=loopTerm A Z W B := by
    have d := Matrix.trace_conjTranspose ((Zᴴ*A)*(Wᴴ*B))
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at d
    unfold loopTerm
    rw [Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc (W*Aᴴ),Matrix.trace_mul_comm _ Bᴴ]
    simp only [Matrix.mul_assoc] at d ⊢
    rw [d]; rfl
  have h := loop_young Aᴴ Wᴴ Zᴴ Bᴴ s
  rw [e] at h
  simp only [Matrix.conjTranspose_conjTranspose] at h
  unfold energy
  linarith only [loop_young A Z W B s,h]

omit [DecidableEq ι] in
theorem gram_young (B : M κ) (Z : Matrix ι κ ℂ) :
    pairing (Zᴴ*Z) (Bᴴ*B) ≤ moment B/3+3*moment Z/4 := by
  have h := sq_nn (Bᴴ*B-((3/2:ℝ):ℂ) • (Zᴴ*Z))
  rw [sq_sub,sq_scale,pair_scale,gram_sq,gram_sq,pairing_symm] at h
  linarith only [h]

theorem energy_upper (B : M κ) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) :
    energy B W Z ≤ 2*moment B/3+3*(moment Z+moment W)/4 := by
  have h := gram_young Bᴴ Wᴴ
  simp only [Matrix.conjTranspose_conjTranspose,adj_four] at h
  unfold energy
  linarith only [h,gram_young B Z]

theorem ratio_low : 23/4 < ratio := by
  obtain ⟨l,_,_,r⟩ := Small.ranges
  unfold Small.b at l
  unfold Small.w at r
  have p : 317/100 < par := by nlinarith only [l,quartic.1]
  have w : weight < 27/19 := by nlinarith only [r,p,coefficients.1]
  rw [exact_ratio]
  apply (lt_div_iff₀ (sub_pos.mpr coefficients.1)).2
  linarith only [w]

theorem local_bound (A A' : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (B : M κ) :
    excess A A' Z W B (-B) ≤
      moment A'-ratio*moment A+9/4*energy A' Z W-3/2*ratio*energy A Z W-
      (ratio-5)*moment B-(ratio-11/2)*(moment Z+moment W) := by
  have h := mul_le_mul_of_nonneg_left (energy_young A Z W B (1/2))
    (show 0 ≤ ratio by linarith [ratio_low])
  have e (U : M ι) (V : M κ) : cost U Z W V=2*(energy U Z W+energy V W Z) := by
    unfold cost energy
    ring
  have neg : moment (-B)=moment B := by
    rw [moment,Matrix.conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg,moment]
  have en : energy (-B) W Z=energy B W Z := by
    simp [energy]
  have pathneg : (path A' Z W (-B)).re= -loopTerm A' Z W B := by
    simp [path,loopTerm]
  rw [excess,expand_four,expand_four,e,e,neg,en,pathneg,
    show (path A Z W B).re=loopTerm A Z W B by rfl]
  linarith only [h,energy_young A' Z W B (1/4),energy_upper B Z W]

/-- A necessary energy amplification on the other eleven blocks.
There is no assumption on the omitted block, the trace sign or the ranks. -/
theorem required_energy {m : ℕ} (A : Blocks 11 (Fin m)) (Z : Matrix (Left m) (Right m) ℂ)
    (W : Matrix (Right m) (Left m) ℂ) (B : M (Right m))
    (h : 0 < excess A (reflect A) Z W B (-B)) :
    2*ratio*energy A Z W < 3*energy (reflect A) Z W := by
  have hb := mul_nonneg (show 0 ≤ ratio-5 by linarith [ratio_low]) (moment_nonneg B)
  have hc := mul_nonneg (show 0 ≤ ratio-11/2 by linarith [ratio_low]) (add_nonneg (moment_nonneg Z) (moment_nonneg W))
  linarith only [local_bound A (reflect A) Z W B,h,sharp_moment A,hb,hc]

end LEMA.Schur.SchattenFour.Reflection.Twelve.Cut

/-! No extension of the repeated two-value optimizer, with arbitrary
last row and column of blocks, can give a strict gain. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Cut
open LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap
open LEMA.Schur.SchattenFour.Reflection.Twelve.Exact

set_option maxHeartbeats 3200000

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def pairInput (P Q : M ι) (s : ℝ) :=
  (((10+s:ℝ):ℂ) • P)+(((s-1:ℝ):ℂ) • Q)

omit [DecidableEq ι] in
theorem pair_square (P Q : M ι) (h : Pᴴ*Q=0) (s : ℝ) :
    (pairInput P Q s)ᴴ*pairInput P Q s =
      (((10+s)^2:ℝ):ℂ) • (Pᴴ*P)+(((s-1)^2:ℝ):ℂ) • (Qᴴ*Q) := by
  have g : Qᴴ*P=0 := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose h
  simp only [pairInput,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,h,g,smul_zero,zero_add,add_zero,pow_two,Complex.ofReal_mul]

omit [DecidableEq ι] [DecidableEq κ] in
theorem pair_energy (P Q : M ι) (h : Pᴴ*Q=0) (g : P*Qᴴ=0)
    (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (s : ℝ) :
    energy (pairInput P Q s) Z W=(10+s)^2*energy P Z W+(s-1)^2*energy Q Z W := by
  have rev := pair_square Pᴴ Qᴴ (by rw [Matrix.conjTranspose_conjTranspose,g]) s
  have e : pairInput Pᴴ Qᴴ s=(pairInput P Q s)ᴴ := by
    simp [pairInput]
  rw [e] at rev
  simp only [Matrix.conjTranspose_conjTranspose] at rev
  rw [energy,pair_square P Q h,rev,pair_add,pair_add]
  simp only [pair_scale,energy]
  ring

omit [DecidableEq ι] [DecidableEq κ] in
theorem energy_nonneg (A : M ι) (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) :
    0 ≤ energy A Z W := by
  apply add_nonneg (mixed_pos W A)
  simpa only [Matrix.conjTranspose_conjTranspose] using mixed_pos Zᴴ Aᴴ

omit [DecidableEq ι] [DecidableEq κ] in
theorem pair_shield (P Q : M ι) (h : Pᴴ*Q=0) (g : P*Qᴴ=0)
    (Z : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) :
    4*energy (pairInput P Q par) Z W ≤ 15*energy (pairInput P Q (-par)) Z W := by
  have l := Small.ranges.2.1
  unfold Small.b at l
  have hi : par < 318/100 := by nlinarith only [l,quartic.1]
  have u : 4*(10+par)^2 ≤ 15*(10+(-par))^2 := by
    nlinarith only [hi,sq_nonneg (par-318/100)]
  have v : 4*(par-1)^2 ≤ 15*(-par-1)^2 := by nlinarith only [quartic.1,sq_nonneg par]
  rw [pair_energy P Q h g,pair_energy P Q h g]
  linarith only [mul_le_mul_of_nonneg_right u (energy_nonneg P Z W),
    mul_le_mul_of_nonneg_right v (energy_nonneg Q Z W)]

variable {m : ℕ}

theorem shield (A : Blocks 11 (Fin m)) (Z : Matrix (Left m) (Right m) ℂ)
    (W : Matrix (Right m) (Left m) ℂ) (B : M (Right m))
    (h : 4*energy (reflect A) Z W ≤ 15*energy A Z W) :
    moment (Matrix.fromBlocks (reflect A) Z W (-B)) ≤ ratio*moment (Matrix.fromBlocks A Z W B) := by
  by_contra! hh
  have g := required_energy A Z W B (sub_pos.mpr hh)
  linarith only [h,g,mul_le_mul_of_nonneg_right ratio_low.le (energy_nonneg A Z W),
    energy_nonneg A Z W]

theorem fixed_pair (P Q : M (Left m)) (h : Pᴴ*Q=0) (g : P*Qᴴ=0)
    (hr : reflect (pairInput P Q (-par))=pairInput P Q par)
    (Z : Matrix (Left m) (Right m) ℂ) (W : Matrix (Right m) (Left m) ℂ) (B : M (Right m)) :
    moment (Matrix.fromBlocks (pairInput P Q par) Z W (-B)) ≤
      ratio*moment (Matrix.fromBlocks (pairInput P Q (-par)) Z W B) := by
  have e := shield (pairInput P Q (-par)) Z W B (by rw [hr]; exact pair_shield P Q h g Z W)
  rwa [hr] at e

def average (k : ℕ) : M (Left k) :=
  Matrix.of fun i j => if i.2=j.2 then 1/11 else 0

def core (k : ℕ) (s : ℝ) := pairInput (average k) (1-average k) s

theorem core_entry (s : ℝ) (i j : Fin 11) (x y : Fin m) :
    core m s (i,x) (j,y) = if x=y then (if i=j then (s:ℂ) else 1) else 0 := by
  by_cases a : i=j <;> by_cases b : x=y <;>
    simp [core,pairInput,average,a,b] <;> ring

theorem core_extension (Z : Matrix (Left m) (Right m) ℂ)
    (W : Matrix (Right m) (Left m) ℂ) (B : M (Right m)) :
    moment (Matrix.fromBlocks (core m par) Z W (-B)) ≤
      ratio*moment (Matrix.fromBlocks (core m (-par)) Z W B) := by
  have adj : (average m)ᴴ=average m := by
    ext ⟨i,x⟩ ⟨j,y⟩
    by_cases h : x=y
    · subst y; simp [average]
    · simp [average,h,Ne.symm h]
  have proj : average m * average m=average m := by
    ext ⟨i,x⟩ ⟨j,y⟩
    by_cases h : x=y
    · subst y
      simp [average,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul]
    · simp [average,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,h]
  have hr : reflect (core m (-par))=core m par := by
    ext ⟨i,x⟩ ⟨j,y⟩
    rw [sign_entry,core_entry,core_entry]
    by_cases a : i=j <;> by_cases b : x=y <;> simp [a,b]
  exact fixed_pair (average m) (1-average m)
    (by rw [adj,Matrix.mul_sub,Matrix.mul_one,proj,sub_self])
    (by rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,adj,Matrix.mul_sub,
      Matrix.mul_one,proj,sub_self]) hr Z W B

end LEMA.Schur.SchattenFour.Reflection.Twelve.Cut
