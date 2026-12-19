import Compatibility.SchurGapSpectral

/-! Quadratic estimates for a partition into eleven projections.
Zero projections are allowed. All constants are uniform in the ranks. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Gap

set_option maxHeartbeats 2400000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev J := Fin 11

omit [DecidableEq ι] in
theorem pair_sum (X : M ι) (Y : J → M ι) :
    pairing X (∑ i, Y i) = ∑ i, pairing X (Y i) := by
  simp only [pairing,Finset.mul_sum,Matrix.trace_sum,Complex.re_sum]

theorem sq_sum (Y : J → M ι) : sqN (∑ i, Y i) ≤ 11 * ∑ i, sqN (Y i) := by
  have one (i j : J) : 2*pairing (Y i) (Y j) ≤ sqN (Y i)+sqN (Y j) := by
    have t := sq_nn (Y i-Y j)
    rw [sq_sub] at t
    linarith
  have rows (i : J) :
      2*pairing (Y i) (∑ j, Y j) ≤ 11*sqN (Y i)+∑ j, sqN (Y j) := by
    rw [pair_sum,Finset.mul_sum]
    simpa [Finset.sum_add_distrib,J] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => one i j)
  have both := Finset.sum_le_sum (s := Finset.univ) (fun i _ => rows i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    J,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at both
  have e : sqN (∑ i, Y i) = ∑ i, pairing (Y i) (∑ j, Y j) := by
    rw [sqN,pair_sum]
    exact Finset.sum_congr rfl fun _ _ => pairing_symm _ _
  rw [e]
  linarith only [both]

omit [DecidableEq ι] in
theorem psd_sum (T : J → M ι) (h : ∀ i j, 0 ≤ pairing (T i) (T j)) :
    ∑ i, sqN (T i) ≤ sqN (∑ i, T i) := by
  rw [sqN,pair_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [pairing_symm,pair_sum]
  exact Finset.single_le_sum (f := fun j => pairing (T i) (T j))
    (fun j _ => h i j) (Finset.mem_univ i)

theorem low_one (A R W : M ι) (h : pairing A R = sqN W) :
    400*sqN A - 401*pairing A R ≤ 400*sqN (A-R)+159600*sqN (W-R) := by
  have z := sq_nn (((400:ℝ):ℂ) • R - ((399:ℝ):ℂ) • W)
  rw [sq_sub,sq_scale,sq_scale,pair_scale,pairing_symm,pair_scale] at z
  rw [sq_sub,sq_sub,h]
  linarith only [z]

theorem direct_sum (L : M ι) (C : J → M ι) (hL : Lᴴ=L) (hc : ∀ i, (C i)ᴴ=C i)
    (α : ℝ) (al : 10898/1000 ≤ α) (au : α ≤ 109/10)
    (total : ∑ i, C i*C i=(α:ℂ) • (L*L)) :
    sqN (L*L) ≤ 12000 * ∑ i, sqN (L*C i-C i*C i) := by
  let A := L*L
  let R (i : J) := C i*C i
  let W (i : J) := L*C i
  let S (i : J) := A-R i
  let T (i : J) := (L-C i)*(L-C i)
  let Y (i : J) := S i-T i
  let E := ∑ i, sqN (W i-R i)
  have nn : 0 ≤ E := Finset.sum_nonneg fun i _ => sq_nn _
  have g (i : J) : pairing A (R i) = sqN (W i) := by
    simpa only [hL,hc,A,R,W,sqN] using (mixed L (C i)).symm
  have pos (i j : J) : 0 ≤ pairing (T i) (T j) := by
    have z := sq_nn ((L-C i)ᴴ*(L-C j))
    rw [sqN,mixed] at z
    simpa only [T,Matrix.conjTranspose_sub,hL,hc] using z
  have err (i : J) : sqN (Y i) ≤ 4*sqN (W i-R i) := by
    have eq : Y i = W i-R i+(W i-R i)ᴴ := by
      simp only [Y,T,S,A,W,R,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
        hL,hc,Matrix.sub_mul,Matrix.mul_sub]
      abel
    rw [eq]
    have w := sq_add (W i-R i) (W i-R i)ᴴ
    rw [sq_star] at w
    linarith only [w]
  have ey : ∑ i, sqN (Y i) ≤ 4*E := by
    rw [show 4*E=∑ i, 4*sqN (W i-R i) by unfold E; rw [Finset.mul_sum]]
    exact Finset.sum_le_sum fun i _ => err i
  have sa : ∑ i, S i = ((↑(11-α : ℝ)):ℂ) • A := by
    unfold S R
    rw [Finset.sum_sub_distrib,total,Finset.sum_const,Finset.card_univ,
      show Fintype.card J=11 from Fintype.card_fin _,Complex.ofReal_sub,sub_smul,
      ← Nat.cast_smul_eq_nsmul ℂ]
    rw [Complex.ofReal_ofNat,Nat.cast_ofNat]
  have st : sqN (∑ i, S i) ≤ (102/1000)^2*sqN A := by
    rw [sa,sq_scale]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nn A)
  have yt : sqN (∑ i, T i) ≤ 2*sqN (∑ i, S i)+2*sqN (∑ i, Y i) := by
    have eq : (∑ i, T i) = (∑ i, S i) + -(∑ i, Y i) := by
      have ys : (∑ i, Y i) = (∑ i, S i) - ∑ i, T i :=
        Finset.sum_sub_distrib S T
      rw [ys]
      abel
    rw [eq]
    have add := sq_add (∑ i, S i) (-(∑ i, Y i))
    simpa only [sqN,pairing,Matrix.conjTranspose_neg,neg_mul,mul_neg,neg_neg] using add
  have split (i : J) : 4*sqN (S i) ≤ 5*sqN (T i)+20*sqN (Y i) := by
    have w : T i + Y i = S i := by unfold Y; abel
    simpa only [w] using sq_split (T i) (Y i)
  have top := Finset.sum_le_sum (s := Finset.univ) (fun i _ => split i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at top
  have low (i : J) : 400*sqN A - 401*pairing A (R i) ≤
      400*sqN (S i)+159600*sqN (W i-R i) := low_one A (R i) (W i) (g i)
  have bottom := Finset.sum_le_sum (s := Finset.univ) (fun i _ => low i)
  have ps : ∑ i, pairing A (R i)=α*sqN A := by
    rw [← pair_sum,show (∑ i, R i)=(α:ℂ) • A from total,pair_scale,sqN]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    ← Finset.mul_sum,ps,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at bottom
  have card : Fintype.card J=11 := Fintype.card_fin _
  rw [card,nsmul_eq_mul,Nat.cast_ofNat] at bottom
  change _ ≤ 400*(∑ i, sqN (S i))+159600*E at bottom
  change sqN A ≤ 12000*E
  linarith only [bottom,top,psd_sum T pos,ey,yt,st,sq_sum Y,nn,
    mul_le_mul_of_nonneg_right au (sq_nn A),sq_nn A]

theorem part_sq (P : J → M ι) (hp : ∀ i, (P i)ᴴ=P i)
    (pp : ∀ i, P i*P i=P i) (sum : ∑ i, P i=1) (Z : M ι) :
    (∑ i, sqN (Z*P i)) = sqN Z ∧ (∑ i, sqN (P i*(Z*P i))) ≤ sqN Z := by
  have right (X : M ι) : (∑ i, sqN (X*P i)) = sqN X := by
    have e (i : J) : sqN (X*P i) = pairing X (X*P i) := by
      rw [sqN,pairing,Matrix.conjTranspose_mul,hp,Matrix.mul_assoc,Matrix.trace_mul_comm (P i)]
      simp only [Matrix.mul_assoc,pp,pairing]
    have w : (∑ i, sqN (X*P i)) = ∑ i, pairing X (X*P i) :=
      Finset.sum_congr rfl fun i _ => e i
    rw [w,← pair_sum X (fun i => X*P i),← Finset.mul_sum,sum,mul_one,sqN]
  refine ⟨right Z,?_⟩
  have one (i : J) : sqN (P i*(Z*P i)) ≤ sqN (Z*P i) := by
    rw [← sq_star,Matrix.conjTranspose_mul,hp]
    exact (Finset.single_le_sum (f := fun j => sqN ((Z*P i)ᴴ*P j))
      (fun j _ => sq_nn _) (Finset.mem_univ i)).trans_eq (by rw [right,sq_star])
  exact (Finset.sum_le_sum (fun i _ => one i)).trans_eq (right Z)

theorem obstruction (H D : M ι) (hh : Hᴴ=H) (hd : Dᴴ=D) (P : J → M ι)
    (hp : ∀ i, (P i)ᴴ=P i) (pp : ∀ i, P i*P i=P i) (sum : ∑ i, P i=1)
    (pd : ∀ i, D*P i=P i*D)
    (α : ℝ) (al : 10898/1000 ≤ α) (au : α ≤ 109/10)
    (diag : ∀ i, (α:ℂ) • (P i*H*P i) = D*P i) :
    sqN (H*H) ≤ 3168000*sqN (H*H-H*D) := by
  let t := Real.sqrt α
  have ht : t^2=α := Real.sq_sqrt (by linarith)
  have he : (t:ℂ)*(t:ℂ)=(α:ℂ) := by
    rw [← Complex.ofReal_mul,← pow_two,ht]
  let X (i : J) := (t:ℂ) • (H*P i)
  let K (i : J) := D*P i
  have hk (i : J) : (K i)ᴴ=K i := by rw [show K i = D*P i from rfl,Matrix.conjTranspose_mul,hp,hd,pd]
  have px (i : J) : X i*(X i)ᴴ=(α:ℂ) • (H*P i*H) := by
    simp only [X,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,hp,hh,Complex.star_def,
      Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,he,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P i),pp]
  let Z := H*H-H*D
  have hx (i : J) : H*X i-X i*K i=(t:ℂ) • (Z*P i) := by
    have pk : P i*(D*P i)=D*P i := by
      rw [← Matrix.mul_assoc,← pd,Matrix.mul_assoc,pp]
    simp only [X,K,Matrix.mul_smul,Matrix.smul_mul,Z,Matrix.sub_mul,Matrix.mul_assoc,pk,smul_sub]
  have gx (i : J) : (X i)ᴴ*X i-K i*K i=(α:ℂ) • (P i*(Z*P i)) := by
    have w : P i*(H*D*P i) = P i*H*P i*D := by
      simp only [Matrix.mul_assoc,pd]
    have factor : (α:ℂ) • (P i*(H*D*P i))=K i*K i := by
      rw [w,← Matrix.smul_mul,diag]
      unfold K
      have pk : P i*(D*P i)=D*P i := by
        rw [← Matrix.mul_assoc,← pd,Matrix.mul_assoc,pp]
      rw [Matrix.mul_assoc D (P i) D,Matrix.mul_assoc D (P i) (D*P i),pk,pd]
    rw [show P i*(Z*P i) = P i*(H*H*P i)-P i*(H*D*P i) by
      simp only [Z,Matrix.sub_mul,Matrix.mul_sub],smul_sub,factor]
    simp only [X,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,hp,hh,Complex.star_def,
      Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,he,Matrix.mul_assoc]
  obtain ⟨L,hl,hl2,rr⟩ := common_root H hh
  choose C adj prod err using fun i => rr (X i) (K i) (hk i)
  have total : ∑ i, C i*C i=(α:ℂ) • (L*L) := by
    simp only [prod,px,← Finset.smul_sum,← Finset.sum_mul,← Finset.mul_sum,sum,
      Matrix.mul_one,hl2]
  have r := direct_sum L C hl adj α al au total
  rw [hl2] at r
  have point (i : J) : sqN (L*C i-C i*C i) ≤
      22*sqN (Z*P i)+242*sqN (P i*(Z*P i)) := by
    have u := err i
    rw [hx,gx,sq_scale,sq_scale,ht] at u
    have ha : α^2 ≤ 121 := by nlinarith
    linarith only [u,mul_le_mul_of_nonneg_right (show α ≤ 11 by linarith) (sq_nn (Z*P i)),
      mul_le_mul_of_nonneg_right ha (sq_nn (P i*(Z*P i)))]
  have et := Finset.sum_le_sum (s := Finset.univ) fun i _ => point i
  obtain ⟨p1,p2⟩ := part_sq P hp pp sum Z
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,p1] at et
  change _ ≤ 3168000*sqN Z
  linarith only [r,et,p2]

end LEMA.Schur.SchattenFour.Reflection.Twelve.Gap
