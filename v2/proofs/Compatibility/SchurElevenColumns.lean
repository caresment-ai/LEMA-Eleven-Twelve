import Compatibility.SchurGap

/-! Block-column identities for an eleven-piece partition. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Exact
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap

set_option maxHeartbeats 3200000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Variance (ι : Type) [Fintype ι] : Prop :=
  ∀ (H : M ι) (B K : J → M ι), Hᴴ=H → (∀ i,(K i)ᴴ=K i) →
    (∑ i, (B i*(B i)ᴴ-H*H))=0 →
    (∑ i, sqN (B i*(B i)ᴴ-H*H)) ≤
      12*(3*(∑ i, sqN ((B i)ᴴ*B i-K i*K i))+12*∑ i, sqN (H*B i-B i*K i))

theorem column_bound (bound : Variance ι)
    (H Y R : M ι) (hh : Hᴴ=H) (hy : Yᴴ=Y) (P : J → M ι)
    (hp : ∀ i, (P i)ᴴ=P i) (pp : ∀ i, P i*P i=P i) (sum : ∑ i, P i=1)
    (pd : ∀ i, Y*P i=P i*Y) (diag : ∀ i, P i*(H*H)*P i = R*P i) :
    121*sqN R-11*sqN (H*H) ≤ 12*(363*sqN (R-((11:ℝ):ℂ) • (Y*Y))+
      132*sqN (H*H-((11:ℝ):ℂ) • (H*Y))) := by
  let t := Real.sqrt 11
  have ht : t^2=11 := Real.sq_sqrt (by norm_num)
  have he : (t:ℂ)*(t:ℂ)=((11:ℝ):ℂ) := by
    rw [← Complex.ofReal_mul,← pow_two,ht]
  let X (i : J) := (t:ℂ) • (H*P i)
  let K (i : J) := ((11:ℝ):ℂ) • (Y*P i)
  have hk (i : J) : (K i)ᴴ=K i := by
    simp only [K,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,hp,hy,
      Complex.star_def,Complex.conj_ofReal,pd]
  have px (i : J) : X i*(X i)ᴴ=((11:ℝ):ℂ) • (H*P i*H) := by
    simp only [X,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,hp,hh,Complex.star_def,
      Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,he,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P i),pp]
  have gram (i : J) : (X i)ᴴ*X i=((11:ℝ):ℂ) • (R*P i) := by
    rw [← diag]
    simp only [X,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,hp,hh,Complex.star_def,
      Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,he,Matrix.mul_assoc]
  have pk (i : J) : P i*(Y*P i)=Y*P i := by
    rw [← Matrix.mul_assoc,← pd,Matrix.mul_assoc,pp]
  let U := H*H-((11:ℝ):ℂ) • (H*Y)
  let W := R-((11:ℝ):ℂ) • (Y*Y)
  have hx (i : J) : H*X i-X i*K i=(t:ℂ) • (U*P i) := by
    simp only [X,K,U,Matrix.mul_smul,Matrix.smul_mul,Matrix.sub_mul,Matrix.mul_assoc,pk,smul_sub]
    rw [smul_comm ((11:ℝ):ℂ) (t:ℂ)]
  have gx (i : J) : (X i)ᴴ*X i-K i*K i=((11:ℝ):ℂ) • (W*P i) := by
    rw [gram]
    simp only [K,W,Matrix.mul_smul,Matrix.smul_mul,Matrix.sub_mul,Matrix.mul_assoc,pk,smul_sub]
  have total : ∑ i, X i*(X i)ᴴ=((11:ℝ):ℂ) • (H*H) := by
    simp only [px,← Finset.smul_sum,← Finset.sum_mul,← Finset.mul_sum,sum,Matrix.mul_one]
  have zero : ∑ i, (X i*(X i)ᴴ-H*H)=0 := by
    rw [Finset.sum_sub_distrib,total,Finset.sum_const,Finset.card_univ,
      show Fintype.card J=11 from Fintype.card_fin _,← Nat.cast_smul_eq_nsmul ℂ,
      Nat.cast_ofNat,Complex.ofReal_ofNat,sub_self]
  have both (i : J) : sqN (X i*(X i)ᴴ-H*H) =
      (11:ℝ)^2*sqN (R*P i)+sqN (H*H)-2*pairing (H*H) (X i*(X i)ᴴ) := by
    rw [sq_sub,pairing_symm (X i*(X i)ᴴ),sqN,pair_other,← pair_gram,gram,← sqN,sq_scale]
  have left : ∑ i, sqN (X i*(X i)ᴴ-H*H) = 121*sqN R-11*sqN (H*H) := by
    have e : ∑ i, pairing (H*H) (X i*(X i)ᴴ) = 11*sqN (H*H) := by
      rw [← pair_sum,total,pair_scale,sqN]
    have w := (part_sq P hp pp sum R).1
    simp only [both,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,show Fintype.card J=11 from Fintype.card_fin _,
      nsmul_eq_mul,Nat.cast_ofNat,e,w]
    ring
  have h := bound H X K hh hk zero
  rw [left] at h
  have f := (part_sq P hp pp sum U).1
  have g := (part_sq P hp pp sum W).1
  simp only [hx,gx,sq_scale,← Finset.mul_sum,ht,f,g] at h
  change _ ≤ 12*(363*sqN W+132*sqN U)
  linarith only [h]

/-- Test the compression of an operator against a block diagonal matrix. -/
theorem compress_trace (P : J → M ι) (pp : ∀ i,P i*P i=P i) (sum : ∑ i,P i=1)
    (A R T : M ι) (h : ∀ i,P i*A*P i=R*P i) (ht : ∀ i,T*P i=P i*T) :
    (T*A).trace=(T*R).trace := by
  have piece (i : J) : (T*A*P i).trace=(T*R*P i).trace := by
    calc
      _ = (P i*T*A*P i).trace := by
        rw [Matrix.mul_assoc (P i) T A,Matrix.mul_assoc (P i) (T*A) (P i),
          Matrix.trace_mul_comm (P i),Matrix.mul_assoc (T*A),pp]
      _ = _ := by
        rw [← ht,Matrix.mul_assoc T (P i) A,Matrix.mul_assoc T (P i*A) (P i),h,
          Matrix.mul_assoc]
  have w := congrArg (fun F : J → ℂ => ∑ i, F i) (funext piece)
  simpa only [← Matrix.trace_sum,← Finset.mul_sum,sum,mul_one] using w

end LEMA.Schur.SchattenFour.Reflection.Twelve.Exact
