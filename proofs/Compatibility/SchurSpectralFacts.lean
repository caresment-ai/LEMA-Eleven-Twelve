import Compatibility.SchurDualPaths
import Compatibility.SchurGramStability

open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.SchurSmall.DualPaths.Eleven
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection
open LEMA.Schur.SchattenFour.Reflection.Exterior.HollowSupport (total)
set_option maxHeartbeats 1800000

abbrev Idx := Fin 11
abbrev Mat := Sq 11

def fro (A : Mat) : ℝ := ∑ i,∑ j,mag (A i j)
def diagR (y : Idx → ℝ) : Mat := Matrix.diagonal fun i => (y i:ℂ)
def mid (A : Mat) (i : Idx) := (row A i+col A i)/2
def en (A : Mat) := rowEnergy A+rowEnergy Aᴴ
def gm (A : Mat) := gramMass A+gramMass Aᴴ
def negDiag (g : ℝ) (y : Idx → ℝ) := fun i => ((-(g*y i) : ℝ):ℂ)
def Bcost (A : Mat) (g : ℝ) (y : Idx → ℝ) :=
  cost A (negDiag g y) scaleT scaleU

theorem mag_eq (z : ℂ) : mag z=‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]; unfold mag; ring

private theorem complex_cs (x y : Idx → ℂ) :
    mag (∑ k,conj (x k)*y k)≤(∑ k,mag (x k))*(∑ k,mag (y k)) := by
  have bound : ‖∑ k,conj (x k)*y k‖ ≤ ∑ k,‖x k‖*‖y k‖ := by
    simpa [norm_mul] using norm_sum_le Finset.univ (fun k => conj (x k)*y k)
  simp only [mag_eq]
  exact (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖x k‖) (fun k => ‖y k‖))


theorem mag_scalar (z : ℝ) : mag (z:ℂ)=z^2 := by simp [mag]

theorem mag_negate (z : ℂ) : mag (-z)=mag z := by simp [mag]

theorem mag_par (x y : ℂ) : mag (x+y)+mag (x-y)=2*(mag x+mag y) := by
  simp only [mag,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]; ring

theorem mag_two (x y : ℂ) : mag (x+y)≤2*(mag x+mag y) := by
  linarith only [mag_par x y,mag_nonneg (x-y)]

theorem fro_nn (A : Mat) : 0≤fro A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mag_nonneg _

theorem fro_col (A : Mat) : (∑ i,col A i)=fro A := Finset.sum_comm

theorem cell_col (A : Mat) (i k : Idx) : mag (A i k)≤col A k :=
  Finset.single_le_sum (f:=fun r => mag (A r k)) (fun _ _ => mag_nonneg _) (Finset.mem_univ _)

theorem one_col (A : Mat) (i : Idx) : col A i≤fro A := by
  rw [← fro_col]
  exact Finset.single_le_sum (f:=col A) (fun _ _ => Finset.sum_nonneg fun _ _ => mag_nonneg _)
    (Finset.mem_univ i)

theorem fro_zero (A : Mat) (h : fro A=0) : A=0 := by
  ext i j
  have v := le_antisymm (((cell_col A i j).trans (one_col A j)).trans h.le) (mag_nonneg _)
  rw [mag_eq,sq_eq_zero_iff,norm_eq_zero] at v
  exact v

theorem adj_c (A : Mat) (i) : col Aᴴ i=row A i := by
  simp [col,row,Matrix.conjTranspose_apply]

theorem adj_r (A : Mat) (i) : row Aᴴ i=col A i := by
  simp [col,row,Matrix.conjTranspose_apply]

theorem fro_adj (A : Mat) : fro Aᴴ=fro A := by
  rw [← fro_col]; simp only [adj_c]; rfl

theorem conj_prod (z : ℂ) : conj z*z=(mag z:ℂ) := by
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,mag] <;> ring

theorem gd (A : Mat) (i : Idx) : (Aᴴ*A) i i=(col A i:ℂ) := by
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,col,conj_prod]

theorem fro_trace (A : Mat) : fro A=(Aᴴ*A).trace.re := by
  rw [← fro_col]
  simp [Matrix.trace,Matrix.diag,gd,Complex.re_sum]

theorem fro_left (U A : Mat) (hu : Uᴴ*U=1) : fro (U*A)=fro A := by
  rw [fro_trace,fro_trace,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,
    hu,Matrix.one_mul]

theorem col_left (U A : Mat) (hu : Uᴴ*U=1) (k : Idx) : col (U*A) k=col A k := by
  have h : (U*A)ᴴ*(U*A)=Aᴴ*A := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul]
  have e := congrArg (fun M : Mat => (M k k).re) h
  simpa only [gd,Complex.ofReal_re] using e

theorem fro_right (A U : Mat) (hu : U*Uᴴ=1) : fro (A*U)=fro A := by
  rw [← fro_adj,Matrix.conjTranspose_mul,fro_left _ _ (by simpa only [Matrix.conjTranspose_conjTranspose] using hu),fro_adj]

theorem fro_product (A B : Mat) : fro (Aᴴ*B)≤fro A*fro B := by
  have cell (i j : Idx) : mag ((Aᴴ*B) i j)≤col A i*col B j := by
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,col] using
      complex_cs (fun k => A k i) (fun k => B k j)
  calc
    _ ≤ ∑ i,∑ j,col A i*col B j := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => cell i j
    _ = _ := by simp only [← Finset.mul_sum,← Finset.sum_mul,fro_col]

theorem fro_pair (A B : Mat) : fro (A+B)+fro (A-B)=2*(fro A+fro B) := by
  simp only [fro,Matrix.add_apply,Matrix.sub_apply,Finset.mul_sum,
    ← Finset.sum_add_distrib,mag_par]

theorem fro_triangle (A B : Mat) : fro (A+B)≤2*(fro A+fro B) := by
  linarith only [fro_pair A B,fro_nn (A-B)]

theorem fro_gram (A : Mat) : fro (Aᴴ*A)=moment A := by
  rw [fro_trace]
  simp only [moment,sq,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

theorem fro_sum_gram (A B : Mat) :
    fro (Aᴴ*A+Bᴴ*B)=moment A+moment B+2*fro (A*Bᴴ) := by
  have cross : ((Aᴴ*A)*(Bᴴ*B)).trace=((A*Bᴴ)ᴴ*(A*Bᴴ)).trace := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = ((Aᴴ*A*Bᴴ)*B).trace := by simp only [Matrix.mul_assoc]
      _ = (B*(Aᴴ*A*Bᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have swap : ((Bᴴ*B)*(Aᴴ*A)).trace=((Aᴴ*A)*(Bᴴ*B)).trace := Matrix.trace_mul_comm _ _
  rw [fro_trace,fro_trace]
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.add_mul,Matrix.mul_add,Matrix.trace_add,Complex.add_re,moment,sq]
  rw [swap,cross,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]; ring

theorem split_moment (A : Mat) : moment A=rowEnergy Aᴴ+gramMass A := by
  rw [← fro_gram]
  have cell (i j : Idx) : mag ((Aᴴ*A) i j)=(if i=j then (col A i)^2 else 0)+mag (off A i j) := by
    by_cases h : i=j
    · subst j; simp [off,gd,mag_scalar]
    · simp [off,h]
  simp [fro,cell,rowEnergy,adj_r,gramMass,Finset.sum_add_distrib]

theorem moment_average (A : Mat) : (en A+gm A)/2=moment A := by
  have h := split_moment Aᴴ
  rw [adj_moment,Matrix.conjTranspose_conjTranspose] at h
  unfold en gm
  linarith only [split_moment A,h]

def discrepancy (A : Mat) (y : Idx → ℝ) :=
  ∑ i,((row A i-(y i)^2)^2+(col A i-(y i)^2)^2)

theorem scales : 1<scaleT ∧ 0<scaleU ∧ scaleU^2=40*scaleT/81 := by
  have ha := (parameter_spec 11 (by decide)).1
  refine ⟨parameters.1,?_,?_⟩
  · unfold scaleU; positivity
  · unfold scaleT scaleU; ring

theorem charges (A : Mat) (g : ℝ) (y : Idx → ℝ) (hg : g^2=scaleT) :
    discrepancy A y + links A (negDiag g y) + 2*remainder A (negDiag g y) scaleU ≤
      Bcost A g y := by
  let w := negDiag g y
  have eq : deviation A w scaleT=scaleT^2*discrepancy A y := by
    unfold deviation discrepancy
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have mass : mag (w i)=scaleT*(y i)^2 := by
      dsimp only [w,negDiag]; rw [mag_scalar,neg_sq,mul_pow,hg]
    rw [mass]; ring
  have a : 0≤discrepancy A y := Finset.sum_nonneg fun _ _ => by positivity
  have ht := scales.1
  change discrepancy A y+links A w+2*remainder A w scaleU≤cost A w scaleT scaleU
  unfold cost
  rw [eq]
  nlinarith only [mul_nonneg (show 0≤scaleT^2-1 by nlinarith) a,
    mul_nonneg (sub_nonneg.mpr ht.le) (links_nn A w),
    mul_nonneg (sub_nonneg.mpr ht.le) (remainder_nn A w scaleU)]

theorem basic (A : Mat) (g : ℝ) (y : Idx → ℝ) (hg : g^2=scaleT) :
    discrepancy A y≤Bcost A g y ∧ links A (negDiag g y)≤Bcost A g y ∧
    2*remainder A (negDiag g y) scaleU≤Bcost A g y := by
  have a : 0≤discrepancy A y := Finset.sum_nonneg fun _ _ => by positivity
  have q := charges A g y hg
  have l := links_nn A (negDiag g y)
  have r := remainder_nn A (negDiag g y) scaleU
  exact ⟨by linarith,by linarith,by linarith⟩

theorem mid_sum (A : Mat) (n : fro A=11) : (∑ i,mid A i)=11 := by
  unfold mid
  rw [← Finset.sum_div,Finset.sum_add_distrib,fro_col]
  change (fro A+fro A)/2=11; rw [n]; norm_num

theorem variation (A : Mat) (n : fro A=11) :
    (∑ i,((row A i-1)^2+(col A i-1)^2))=en A-22 := by
  have cell (i) : (row A i-1)^2+(col A i-1)^2=
      (row A i)^2+(col A i)^2-4*mid A i+2 := by unfold mid; ring
  simp only [cell,en,rowEnergy,adj_r,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,mid_sum A n,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num; ring

theorem mid_dev (A : Mat) (i : Idx) (z : ℝ) :
    2*(mid A i-z)^2≤(row A i-z)^2+(col A i-z)^2 := by
  unfold mid; nlinarith only [sq_nonneg (row A i-col A i)]

theorem coord_dev (A : Mat) (n : fro A=11) :
    2*(∑ i,(mid A i-1)^2)≤en A-22 := by
  rw [← variation A n,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mid_dev A i 1

theorem coord_bound (A : Mat) (n : fro A=11) (i : Idx) :
    11*(mid A i-1)^2≤5*(en A-22) := by
  let v := fun j => mid A j-1
  have zero : ∑ j,v j=0 := by
    dsimp only [v]; rw [Finset.sum_sub_distrib,mid_sum A n]
    norm_num [Idx]
  let S := Finset.univ.erase i
  have card : S.card=10 := by
    dsimp [S]; rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [Idx]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq S v (fun _ => (1:ℝ))
  have a : (∑ j ∈ S,v j)+v i=0 :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).trans zero
  have b : (∑ j ∈ S,(v j)^2)+(v i)^2=∑ j,(v j)^2 :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have e : (∑ j ∈ S,v j)= -v i := by linarith
  simp only [mul_one,one_pow,Finset.sum_const,card,nsmul_eq_mul,e,neg_sq] at cs
  norm_num at cs
  have d : 2*(∑ j,(v j)^2)≤en A-22 := coord_dev A n
  change 11*(v i)^2≤_
  linarith only [d,b,cs]

theorem near_y (A : Mat) (y : Idx → ℝ) :
    2*(∑ i,(mid A i-(y i)^2)^2)≤discrepancy A y := by
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mid_dev A i _

theorem center_bias (A : Mat) (y : Idx → ℝ) (n : fro A=11) :
    2*((∑ i,(y i)^2)-11)^2≤11*discrepancy A y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => (y i)^2-mid A i) (fun _ => (1:ℝ))
  have card : (Finset.univ : Finset Idx).card=11 := by simp [Idx]
  have e (i) : ((y i)^2-mid A i)^2=(mid A i-(y i)^2)^2 := by ring
  simp only [mul_one,one_pow,Finset.sum_const,card,nsmul_eq_mul,e,Finset.sum_sub_distrib,
    mid_sum A n] at h
  norm_num at h
  linarith only [h,near_y A y]

theorem variation_bound (A : Mat) (y : Idx → ℝ) (n : fro A=11)
    (yn : ∀ i,0≤y i) (yu : ∀ i,y i≤126/100) :
    en A-22≤4*discrepancy A y+14*(∑ i,(y i-1)^2) := by
  have cell (i) (z : ℝ) : (z-1)^2≤4*(z-(y i)^2)^2+7*(y i-1)^2 := by
    have e : 4*(y i+1)^2≤21 := by nlinarith [yn i,yu i]
    nlinarith only [sq_nonneg (3*(z-(y i)^2)-((y i)^2-1)),
      mul_nonneg (sub_nonneg.mpr e) (sq_nonneg (y i-1))]
  rw [← variation A n]
  unfold discrepancy
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by linarith only [cell i (row A i),cell i (col A i)]

open LEMA.Schur.SchattenFour.Reflection.Exterior.GramGeneral
  (with_imbalance variance leading mass penalty imbalance)

theorem gram_estimate (A : Mat) (hz : ∀ i,A i i=0) (n : fro A=11) (y : Idx → ℝ) :
    gm A≤891/5+3*discrepancy A y := by
  have v : 0≤variance A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have imp : imbalance A≤2*discrepancy A y := by
    unfold imbalance discrepancy
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (row A i+col A i-2*(y i)^2)]
  have he : total A=11 := (fro_col A).trans n
  have bound := with_imbalance (by decide : 3≤11) A hz
  rw [he,show leading 11=81/55 by norm_num [leading],show penalty 11=3 by norm_num [penalty]] at bound
  norm_num at bound
  change mass A≤_
  linarith only [bound,v,imp]

theorem shifts (y : Idx → ℝ) (m : ℝ) (hm : 11*m=∑ i,y i) :
    (∑ i,(y i-m)^2)+11*(m^2-1)=(∑ i,(y i)^2)-11 ∧
    (∑ i,(y i-1)^2)=(∑ i,(y i-m)^2)+11*(m-1)^2 := by
  have e (i) (t : ℝ) : (y i-t)^2=(y i)^2-2*t*y i+t^2 := by ring
  have a (t : ℝ) : (∑ i,(y i-t)^2)=(∑ i,(y i)^2)-2*t*(11*m)+11*t^2 := by
    simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← hm,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Idx,Fintype.card_fin]
    norm_num
  rw [a m,a 1]; constructor <;> ring

end LEMA.SchurSmall.DualPaths.Eleven
