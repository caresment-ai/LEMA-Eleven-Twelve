import Mathlib.Tactic.LinearCombination
import Compatibility.SchurSpectralFacts

open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.SchurSmall.DualPaths.Eleven
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection
open LEMA.Schur.SchattenFour.Reflection.Exterior.HollowSupport (total)
set_option maxHeartbeats 1800000


/-- The skew component J here is i times the Hermitian J of the manuscript. -/
structure Parts (A H J : Mat) : Prop where
  plus : A=H+J
  minus : Aᴴ=H-J
  herm : Hᴴ=H
  skew : Jᴴ= -J
  zero : ∀ i,H i i=0

theorem decompose (A : Mat) (h : ∀ i,A i i=0) :
    ∃ H J : Mat,Parts A H J := by
  let H : Mat := Matrix.of fun i j => (A i j + conj (A j i))/2
  let J : Mat := Matrix.of fun i j => (A i j - conj (A j i))/2
  refine ⟨H,J,⟨?_,?_,?_,?_,?_⟩⟩
  · apply Matrix.ext; intro i j; simp [H,J]; ring
  · apply Matrix.ext; intro i j; simp [H,J,Matrix.conjTranspose_apply]; ring
  · apply Matrix.ext; intro i j; simp [H,Matrix.conjTranspose_apply]; ring
  · apply Matrix.ext; intro i j; simp [J,Matrix.conjTranspose_apply]; ring
  · simp [H,h]

variable {A H J : Mat}

theorem Parts.bal (s : Parts A H J) : fro H+fro J=fro A := by
  have e := fro_pair H J
  rw [← s.plus,← s.minus,fro_adj] at e
  linarith

theorem Parts.gram (s : Parts A H J) :
    Aᴴ*A + A*Aᴴ=(Hᴴ*H+Jᴴ*J)+(Hᴴ*H+Jᴴ*J) := by
  have p := congrArg (fun M : Mat => Mᴴ*M) s.plus
  have m := congrArg (fun M : Mat => Mᴴ*M) s.minus
  dsimp only at p m
  rw [Matrix.conjTranspose_conjTranspose] at m
  rw [p,m]
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub]
  abel

theorem Parts.coordinate (s : Parts A H J) (i : Idx) :
    mid A i=col H i+col J i := by
  have eq : (A*Aᴴ) i i=(row A i:ℂ) := by
    simpa only [Matrix.conjTranspose_conjTranspose,adj_c] using gd Aᴴ i
  have h := congrArg (fun M : Mat => (M i i).re) s.gram
  simp only [Matrix.add_apply,Complex.add_re,eq,gd,Complex.ofReal_re] at h
  unfold mid
  linarith

theorem Parts.moments (s : Parts A H J) (n : fro A=11) :
    moment H≤moment A ∧ moment A≤moment H+66*fro J+(fro J)^2 := by
  let G := Hᴴ*H+Jᴴ*J
  let D := Hᴴ*J+Jᴴ*H
  have plus : Aᴴ*A=G+D := by
    rw [s.plus,Matrix.conjTranspose_add]
    dsimp only [G,D]
    simp only [Matrix.add_mul,Matrix.mul_add]
    abel
  have minus : A*Aᴴ=G-D := by
    have e := congrArg (fun M : Mat => Mᴴ*M) s.minus
    dsimp only at e
    rw [Matrix.conjTranspose_conjTranspose] at e
    rw [e,Matrix.conjTranspose_sub]
    dsimp only [G,D]
    simp only [Matrix.sub_mul,Matrix.mul_sub]
    abel
  have rev : fro (A*Aᴴ)=moment A := by
    simpa only [Matrix.conjTranspose_conjTranspose,adj_moment] using fro_gram Aᴴ
  have e := fro_pair G D
  rw [← plus,← minus,rev,fro_gram] at e
  have sum : moment A=moment H+moment J+2*fro (H*Jᴴ)+fro D := by
    dsimp only [G] at e
    rw [fro_sum_gram] at e
    linarith
  have d : fro D≤4*(fro H*fro J) := by
    dsimp only [D]
    nlinarith only [fro_triangle (Hᴴ*J) (Jᴴ*H),fro_product H J,fro_product J H]
  have z : fro (H*Jᴴ)≤fro H*fro J := by
    simpa only [Matrix.conjTranspose_conjTranspose,fro_adj] using fro_product Hᴴ Jᴴ
  have p : moment J≤(fro J)^2 := by
    rw [← fro_gram,sq]; exact fro_product J J
  have prod := mul_le_mul_of_nonneg_right
    (show fro H≤11 by linarith only [s.bal,n,fro_nn J]) (fro_nn J)
  constructor
  · linarith only [sum,moment_nonneg J,fro_nn (H*Jᴴ),fro_nn D]
  · linarith only [sum,d,z,p,prod]

def comm (H : Mat) (y : Idx → ℝ) := diagR y*H-H*diagR y

theorem comm_entry (H : Mat) (y : Idx → ℝ) (i k) :
    comm H y i k=((y i-y k:ℝ):ℂ)*H i k := by
  simp [comm,diagR,Matrix.diagonal_mul,Matrix.mul_diagonal]; ring

theorem Parts.link_formula (s : Parts A H J) (g : ℝ) (y : Idx → ℝ) (hg : g^2=scaleT) :
    links A (negDiag g y)=2*scaleT*(fro (comm H y)+
      ∑ i,∑ k,(y i+y k)^2*mag (J i k)) := by
  let w := negDiag g y
  have cw (i) : conj (w i)=w i := by simp [w,negDiag]
  have cell (i k) :
      edgeLoss A w i k + edgeLoss Aᴴ (fun i => conj (w i)) i k=
      2*scaleT*(mag (comm H y i k)+(y i+y k)^2*mag (J i k)) := by
    let x := ((-g:ℝ):ℂ)*comm H y i k
    let z := ((-g:ℝ):ℂ)*((y i+y k:ℝ):ℂ)*J i k
    have ap : A i k=H i k+J i k := by rw [s.plus]; rfl
    have am : Aᴴ i k=H i k-J i k := by rw [s.minus]; rfl
    have e1 : conj (w i)*A i k-conj (A k i)*w k=x+z := by
      change conj (w i)*A i k-Aᴴ i k*w k=_
      rw [ap,am,cw]
      simp only [x,z,comm_entry,w,negDiag,Complex.ofReal_neg,Complex.ofReal_mul,
        Complex.ofReal_add,Complex.ofReal_sub]; ring
    have e2 : conj (conj (w i))*Aᴴ i k-conj (Aᴴ k i)*conj (w k)=x-z := by
      have c : conj (Aᴴ k i)=A i k := by simp [Matrix.conjTranspose_apply]
      rw [c,ap,am]; simp only [cw]
      simp only [x,z,comm_entry,w,negDiag,Complex.ofReal_neg,Complex.ofReal_mul,
        Complex.ofReal_add,Complex.ofReal_sub]; ring
    unfold edgeLoss
    rw [e1,e2,mag_par]
    simp only [x,z,mag_mul,mag_scalar,neg_sq,hg]
    ring
  change edgeLossTotal A w+edgeLossTotal Aᴴ (fun i => conj (w i))=_
  unfold edgeLossTotal fro
  simp only [← Finset.sum_add_distrib,cell,Finset.mul_sum]

theorem Parts.link_bounds (s : Parts A H J) (g : ℝ) (y : Idx → ℝ) (hg : g^2=scaleT) :
    2*fro (comm H y)≤Bcost A g y ∧
    ((∀ i,64/100≤y i) → 3*fro J≤Bcost A g y) := by
  have a := (basic A g y hg).2.1
  rw [s.link_formula g y hg] at a
  let z := ∑ i,∑ k,(y i+y k)^2*mag (J i k)
  have nn : 0≤z := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (mag_nonneg _)
  have l := mul_le_mul_of_nonneg_right scales.1.le (add_nonneg (fro_nn (comm H y)) nn)
  have h : 2*(fro (comm H y)+z)≤Bcost A g y := by
    change 2*scaleT*(fro (comm H y)+z)≤_ at a
    linarith only [a,l]
  refine ⟨by linarith only [h,nn],fun yd => ?_⟩
  have j : 3/2*fro J≤z := by
    dsimp [fro,z]; simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
    apply mul_le_mul_of_nonneg_right _ (mag_nonneg _)
    nlinarith only [yd i,yd k,sq_nonneg (y i+y k-128/100)]
  linarith only [j,h,fro_nn (comm H y)]

def curve (b : ℝ) (H : Mat) : Mat :=
  Hᴴ*H-diagR (fun _ => b)*H-1

theorem curve_cell (b : ℝ) (H : Mat) (i k) :
    curve b H i k=(Hᴴ*H) i k-(b:ℂ)*H i k-(if i=k then 1 else 0) := by
  simp [curve,diagR,Matrix.diagonal_mul,Matrix.one_apply]

private theorem weighted (a c z : ℂ) :
    mag (a-c+z)≤6*mag a+30*mag c+5/4*mag z := by
  have real (x y v : ℝ) : (x-y+v)^2≤6*x^2+30*y^2+5/4*v^2 := by
    nlinarith only [sq_nonneg (6*x+30*y),sq_nonneg (6*x-5/4*v),sq_nonneg (30*y+5/4*v)]
  simp only [mag,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  linarith only [real a.re c.re z.re,real a.im c.im z.im]

private theorem pair_control (r s z : ℂ) (e : r+s=(2:ℂ)*(scaleU:ℂ)*z) :
    6*mag z ≤ 31/5*(mag r+mag s) := by
  have h := mag_two r s
  rw [e,mag_mul,mag_mul,mag_scalar,show mag 2=4 by norm_num [mag],scales.2.2] at h
  nlinarith only [h,mul_nonneg (sub_nonneg.mpr scales.1.le) (mag_nonneg z),mag_nonneg z]

private theorem mismatch (y z b : ℝ) (x : ℂ) (hb : b^2=81/10) :
    5/4*mag (((b/2*(y+z-2):ℝ):ℂ)*x) ≤ 81/16*((y-1)^2*mag x+(z-1)^2*mag x) := by
  rw [mag_mul,mag_scalar]
  have e : 5/4*(b/2*(y+z-2))^2≤81/16*((y-1)^2+(z-1)^2) := by
    rw [mul_pow,div_pow,hb]
    nlinarith only [sq_nonneg (y-z)]
  linarith only [mul_le_mul_of_nonneg_right e (mag_nonneg x)]

def cellError (A : Mat) (w : Idx → ℂ) (i k : Idx) :=
  mag (residue A w scaleU i k)+mag (residue Aᴴ (fun i => conj (w i)) scaleU i k)

def noise (H : Mat) (y : Idx → ℝ) (i k : Idx) :=
  (y i-1)^2*mag (H i k)+(y k-1)^2*mag (H i k)

theorem Parts.cell_estimate (s : Parts A H J) (g b : ℝ) (y : Idx → ℝ)
    (bg : b*scaleU=2*g) (hb : b^2=81/10) (i k : Idx) :
    mag (curve b H i k) ≤ (if i=k then 11/10*(mid A i-1)^2 else 0) +
      41*mag ((Jᴴ*J) i k)+31/5*cellError A (negDiag g y) i k+81/16*noise H y i k := by
  have cn : 0≤cellError A (negDiag g y) i k := add_nonneg (mag_nonneg _) (mag_nonneg _)
  have no : 0≤noise H y i k :=
    add_nonneg (mul_nonneg (sq_nonneg _) (mag_nonneg _)) (mul_nonneg (sq_nonneg _) (mag_nonneg _))
  rw [curve_cell]
  by_cases ik : i=k
  · subst k
    rw [if_pos rfl,if_pos rfl,gd,gd,s.zero,mul_zero,sub_zero,mag_scalar,
      ← Complex.ofReal_one,← Complex.ofReal_sub,mag_scalar,s.coordinate]
    nlinarith only [no,cn,sq_nonneg (col H i-1+11*col J i),sq_nonneg (col J i)]
  rw [if_neg ik,if_neg ik,sub_zero]
  let w := negDiag g y
  let r := residue A w scaleU i k
  let t := residue Aᴴ (fun i => conj (w i)) scaleU i k
  let z := (Hᴴ*H) i k+(Jᴴ*J) i k-((b/2*(y i+y k):ℝ):ℂ)*H i k
  have ap : A i k=H i k+J i k := by rw [s.plus]; rfl
  have am : Aᴴ i k=H i k-J i k := by rw [s.minus]; rfl
  have cp : conj (A k i)=H i k-J i k := am
  have cm : conj (Aᴴ k i)=H i k+J i k := by simpa [Matrix.conjTranspose_apply] using ap
  have gram : (Aᴴ*A) i k+(A*Aᴴ) i k =
      ((Hᴴ*H) i k+(Jᴴ*J) i k)+((Hᴴ*H) i k+(Jᴴ*J) i k) :=
    congrArg (fun M : Mat => M i k) s.gram
  have cast : (b:ℂ)*(scaleU:ℂ)=2*(g:ℂ) := by
    exact_mod_cast bg
  have e : r+t=(2:ℂ)*(scaleU:ℂ)*z := by
    dsimp only [r,t,residue,mixed,off,z]
    rw [if_neg ik,if_neg ik,Matrix.conjTranspose_conjTranspose,cp,cm,ap,am]
    simp only [w,negDiag,map_mul,map_neg,Complex.conj_ofReal,Complex.ofReal_neg,Complex.ofReal_mul,
      Complex.ofReal_add,Complex.ofReal_div,show ((2:ℝ):ℂ)=2 by norm_num]
    linear_combination (scaleU:ℂ)*gram + ((y i:ℂ)+(y k:ℂ))*H i k*cast
  let d := ((b/2*(y i+y k-2):ℝ):ℂ)*H i k
  have eq : (Hᴴ*H) i k-(b:ℂ)*H i k=z-(Jᴴ*J) i k+d := by
    dsimp only [z,d]
    simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,show ((2:ℝ):ℂ)=2 by norm_num]; ring
  have pair : 6*mag z≤31/5*cellError A (negDiag g y) i k := pair_control r t z e
  have err : 5/4*mag d≤81/16*noise H y i k := mismatch _ _ _ _ hb
  rw [eq]
  linarith only [weighted z ((Jᴴ*J) i k) d,pair,err,mag_nonneg ((Jᴴ*J) i k)]

theorem Parts.noise_sum (s : Parts A H J) (y : Idx → ℝ) (bound : ∀ i,mid A i≤151/100) :
    (∑ i,∑ k,noise H y i k)≤2*(151/100)*(∑ i,(y i-1)^2) := by
  have same (i) : row H i=col H i := by
    have e := adj_r H i
    rw [s.herm] at e; exact e
  have h (i) : (y i-1)^2*col H i ≤ 151/100*(y i-1)^2 := by
    have nn : 0≤col J i := Finset.sum_nonneg fun _ _ => mag_nonneg _
    have c : col H i≤151/100 := by linarith only [s.coordinate i,bound i,nn]
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right c (sq_nonneg _)
  have le := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i
  rw [← Finset.mul_sum] at le
  unfold noise
  rw [show (∑ i,∑ k,((y i-1)^2*mag (H i k)+(y k-1)^2*mag (H i k)))=
        (∑ i,∑ k,(y i-1)^2*mag (H i k))+(∑ i,∑ k,(y k-1)^2*mag (H i k)) by
        simp only [Finset.sum_add_distrib]]
  rw [Finset.sum_comm (f:=fun i k => (y k-1)^2*mag (H i k))]
  simp only [← Finset.mul_sum]
  change (∑ i,(y i-1)^2*row H i)+(∑ i,(y i-1)^2*col H i)≤_
  simp only [same]
  linarith only [le]

theorem Parts.curve_bound (s : Parts A H J) (n : fro A=11) (g b : ℝ) (y : Idx → ℝ)
    (hg : g^2=scaleT) (bg : b*scaleU=2*g) (hb : b^2=81/10)
    (bound : ∀ i,mid A i≤151/100) :
    fro (curve b H)≤11/20*(en A-22)+41*(fro J)^2+31/10*Bcost A g y+
      31/2*(∑ i,(y i-1)^2) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun k _ => s.cell_estimate g b y bg hb i k
  have ce : (∑ i,∑ k,cellError A (negDiag g y) i k)=remainder A (negDiag g y) scaleU := by
    simp only [cellError,Finset.sum_add_distrib,remainder,squares]
  have diag (i : Idx) :
      (∑ k : Idx,if i=k then 11/10*(mid A i-1)^2 else 0)=11/10*(mid A i-1)^2 := by simp
  simp only [Finset.sum_add_distrib,diag,← Finset.mul_sum,ce] at h
  have e : fro (Jᴴ*J)≤(fro J)^2 := by rw [sq]; exact fro_product J J
  have nn : 0≤∑ i,(y i-1)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold fro at e ⊢
  linarith only [h,e,nn,s.noise_sum y bound,(basic A g y hg).2.2,coord_dev A n]

end LEMA.SchurSmall.DualPaths.Eleven
