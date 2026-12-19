import Compatibility.SchurGapObstruction

/-! A one-sided estimate for columns, including a common kernel. Work in
the ambient square matrix algebra, extending a column by zero. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Exact
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap

set_option maxHeartbeats 3200000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Positive and negative parts, given as Hermitian squares. -/
theorem split_parts (G : M ι) (hg : Gᴴ=G) :
    ∃ C D : M ι, Cᴴ=C ∧ Dᴴ=D ∧ G=C*C-D*D ∧ pairing (C*C) (D*D)=0 := by
  obtain ⟨U,v,hu,_,he⟩ := decomp G hg
  let p := fun i => Real.sqrt (max (v i) 0)
  let q := fun i => Real.sqrt (max (-v i) 0)
  have ep (i : ι) : p i*p i=max (v i) 0 := Real.mul_self_sqrt (le_max_right _ _)
  have eq (i : ι) : q i*q i=max (-v i) 0 := Real.mul_self_sqrt (le_max_right _ _)
  have diff (f g : ι → ℝ) :
      spec U f-spec U g=spec U (fun i => f i-g i) := by
    have d : diagR f - diagR g=diagR (fun i => f i-g i) := by
      ext i j
      by_cases h : i=j
      · subst j; simp [diagR]
      · simp [diagR,h]
    unfold spec
    rw [← d,Matrix.mul_sub,Matrix.sub_mul]
  refine ⟨spec U p,spec U q,spec_adj _ _,spec_adj _ _,?_,?_⟩
  · rw [he,spec_mul U hu,spec_mul U hu,diff]
    congr 1
    funext i
    rw [ep,eq]
    rcases le_total (v i) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  · have zero (i : ι) : p i*p i*(q i*q i)=0 := by
      rw [ep,eq]
      rcases le_total (v i) 0 with h|h
      · rw [max_eq_right h,zero_mul]
      · rw [max_eq_right (neg_nonpos.mpr h),mul_zero]
    rw [pairing,spec_mul U hu,spec_mul U hu,spec_adj,spec_mul U hu]
    simp [zero,spec,diagR]

theorem gram_split (G : M ι) (hg : Gᴴ=G) :
    ∃ C D : M ι, Cᴴ=C ∧ Dᴴ=D ∧ G=C*C-D*D ∧
      sqN G=sqN (C*C)+sqN (D*D) ∧ pairing (C*C) G=sqN (C*C) := by
  obtain ⟨C,D,hc,hd,h,ortho⟩ := split_parts G hg
  refine ⟨C,D,hc,hd,h,?_,?_⟩
  · rw [h,sq_sub,ortho]; ring
  · rw [h,pair_sub,ortho,sub_zero,sqN]

theorem generalized_inverse (N : M ι) (hn : Nᴴ=N) :
    ∃ R : M ι, Rᴴ=R ∧ N*R*N=N ∧ R*N*R=R := by
  obtain ⟨U,v,hu,_,he⟩ := decomp N hn
  refine ⟨spec U (fun i => (v i)⁻¹),spec_adj _ _,?_,?_⟩
  · rw [he,spec_mul U hu,spec_mul U hu]
    congr 1
    funext i
    by_cases h : v i = 0 <;> simp [h]
  · rw [he,spec_mul U hu,spec_mul U hu]
    congr 1
    funext i
    by_cases h : v i = 0 <;> simp [h]

omit [DecidableEq ι] in
theorem energy_sum (A B Z : M ι) :
    sqN (A*Z)+sqN (B*Z)=pairing Z ((Aᴴ*A+Bᴴ*B)*Z) := by
  simp only [sqN,pairing,Matrix.conjTranspose_mul,Matrix.add_mul,Matrix.mul_add,
    Matrix.trace_add,Complex.add_re,Matrix.mul_assoc]

/-- Factor the column through the sum of two squares. The contraction is
proved on arbitrary matrix inputs with the Hilbert–Schmidt norm. -/
theorem joint_contraction (B K C D : M ι) (hk : Kᴴ=K) (hc : Cᴴ=C) (hd : Dᴴ=D)
    (balance : Bᴴ*B-K*K=C*C-D*D) :
    ∃ V W : M ι, Bᴴ=K*V+C*W ∧ ∀ Z : M ι, sqN (V*Z)+sqN (W*Z) ≤ sqN Z := by
  let N := K*K+C*C
  have n1 : Kᴴ*K+Cᴴ*C=N := by rw [hk,hc]
  have n2 : Bᴴ*B+Dᴴ*D=N := by
    rw [hd]
    unfold N
    have e := sub_eq_sub_iff_add_eq_add.mp balance
    rw [e,add_comm]
  have nh : Nᴴ=N := by simp only [N,Matrix.conjTranspose_add,Matrix.conjTranspose_mul,hc,hk]
  obtain ⟨R,hr,nrn,rnr⟩ := generalized_inverse N nh
  have ker : B*(1-R*N)=0 := by
    have e := energy_sum B D (1-R*N)
    have null : N*(1-R*N)=0 := by
      rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc N R,nrn,sub_self]
    rw [n2,null] at e
    have w : pairing (1-R*N) 0 = 0 := by simp [pairing]
    rw [w] at e
    apply gram_trace_zero
    change sqN (B*(1-R*N))=0
    linarith only [e,sq_nn (B*(1-R*N)),sq_nn (D*(1-R*N))]
  rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at ker
  have proj : Bᴴ=N*(R*Bᴴ) := by
    have e := congrArg Matrix.conjTranspose ker
    simp only [Matrix.conjTranspose_mul,nh,hr,Matrix.mul_assoc] at e
    exact e
  refine ⟨K*(R*Bᴴ),C*(R*Bᴴ),?_,?_⟩
  · simpa only [N,Matrix.add_mul,Matrix.mul_assoc] using proj
  · intro Z
    let L := R*(Bᴴ*Z)
    have e : sqN (K*L)+sqN (C*L)=pairing L (N*L) := by rw [energy_sum,n1]
    have f : sqN (B*L)+sqN (D*L)=pairing L (N*L) := by rw [energy_sum,n2]
    have p : pairing L (N*L)=pairing Z (B*L) := by
      have g : R*(N*(R*(Bᴴ*Z)))=R*(Bᴴ*Z) := by
        rw [← Matrix.mul_assoc R N,← Matrix.mul_assoc (R*N),rnr]
      simp only [pairing,L,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
        hr,Matrix.mul_assoc,g]
    have w := sq_nn (Z-B*L)
    rw [sq_sub] at w
    simp only [Matrix.mul_assoc]
    change sqN (K*L)+sqN (C*L) ≤ sqN Z
    linarith only [w,p,e,f,sq_nn (D*L)]

omit [DecidableEq ι] in
theorem push_test (Y V G : M ι) : pairing Y (Vᴴ*G*V)=pairing (V*Y*Vᴴ) G := by
  simp only [pairing,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm V]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem pair_star (Y X : M ι) (hy : Yᴴ=Y) : pairing Y Xᴴ = pairing Y X := by
  rw [pairing_symm Y Xᴴ,pairing_symm Y X,pairing,pairing,
    Matrix.conjTranspose_conjTranspose]
  have e := Matrix.trace_conjTranspose (X*Y)
  rw [Matrix.conjTranspose_mul,hy,Matrix.trace_mul_comm Y Xᴴ] at e
  exact (congrArg Complex.re e).symm

theorem positive_gram (A B : M ι) : 0 ≤ pairing (Aᴴ*A) (Bᴴ*B) := by
  have p := sq_nn ((Aᴴ)ᴴ*Bᴴ)
  rw [sqN,mixed] at p
  simpa only [Matrix.conjTranspose_conjTranspose] using p

omit [DecidableEq ι] in
theorem expansion (H K B V W C : M ι) (hh : Hᴴ=H) (hk : Kᴴ=K) (hc : Cᴴ=C)
    (h : Bᴴ=K*V+C*W) :
    B*Bᴴ-H*H+(H-B*V)ᴴ*(H-B*V) =
      Wᴴ*(C*C)*W+Vᴴ*(Bᴴ*B-K*K)*V-(H*B-B*K)*V-((H*B-B*K)*V)ᴴ := by
  have e : Wᴴ*(C*C)*W=(Bᴴ-K*V)ᴴ*(Bᴴ-K*V) := by
    rw [h,add_sub_cancel_left,Matrix.conjTranspose_mul,hc]
    simp only [Matrix.mul_assoc]
  rw [e]
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,hh,hk,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  abel

theorem young (X Y : M ι) : 12*pairing X Y ≤ 4*sqN X+9*sqN Y := by
  have e := hs_pair X Y
  rw [← hs_sq,← hs_sq]
  linarith only [e,sq_nonneg (2*hs X-3*hs Y)]

theorem error_pair (F V Y : M ι) (hy : Yᴴ=Y) :
    -12*pairing Y (F*V) ≤ sqN (V*Y)+36*sqN F := by
  have e : pairing Y (F*V) = pairing F (Y*Vᴴ) := by
    rw [pairing_symm,pairing,pairing,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      Matrix.trace_mul_comm Vᴴ,Matrix.mul_assoc]
  have w := hs_pair F (-(Y*Vᴴ))
  have p : pairing F (-(Y*Vᴴ)) = -pairing F (Y*Vᴴ) := by simp [pairing]
  have q : sqN (-(Y*Vᴴ))=sqN (V*Y) := by
    have t := sq_star (V*Y)
    rw [Matrix.conjTranspose_mul,hy] at t
    simpa only [sqN,pairing,Matrix.conjTranspose_neg,neg_mul,mul_neg,neg_neg] using t
  rw [p] at w
  rw [e,← q,← hs_sq,← hs_sq]
  linarith only [w,sq_nonneg (6*hs F-hs (-(Y*Vᴴ)))]

/-- Squared form of the one-sided estimate, tested on the positive part. -/
theorem one_sided (B H K A : M ι) (hh : Hᴴ=H) (hk : Kᴴ=K) (ha : Aᴴ=A)
    (touch : pairing (A*A) (B*Bᴴ-H*H) = sqN (A*A)) :
    sqN (A*A) ≤ 3*sqN (Bᴴ*B-K*K)+12*sqN (H*B-B*K) := by
  let G := Bᴴ*B-K*K
  let F := H*B-B*K
  let Y := A*A
  have hy : Yᴴ=Y := by simp only [Y,Matrix.conjTranspose_mul,ha]
  have hg : Gᴴ=G := by simp only [G,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,hk]
  obtain ⟨C,D,hc,hd,bal,parts,_⟩ := gram_split G hg
  obtain ⟨V,W,hvw,con⟩ := joint_contraction B K C D hk hc hd bal
  have cv (Z : M ι) : sqN (V*Z) ≤ sqN Z := by linarith only [con Z,sq_nn (W*Z)]
  have cw (Z : M ι) : sqN (W*Z) ≤ sqN Z := by linarith only [con Z,sq_nn (V*Z)]
  have shrink (L : M ι) (h : ∀ Z : M ι, sqN (L*Z) ≤ sqN Z) :
      sqN (L*Y*Lᴴ) ≤ sqN (L*Y) := by
    rw [Matrix.mul_assoc]
    have w := h (Y*Lᴴ)
    have t := sq_star (L*Y)
    rw [Matrix.conjTranspose_mul,hy] at t
    exact w.trans_eq t
  have exp := congrArg (pairing Y) (expansion H K B V W C hh hk hc hvw)
  rw [pair_add,pair_sub Y _ ((H*B-B*K)*V)ᴴ,pair_sub Y _ ((H*B-B*K)*V),
    pair_add,push_test,push_test,pair_star Y _ hy] at exp
  have pos : 0 ≤ pairing Y ((H-B*V)ᴴ*(H-B*V)) := by
    simpa only [ha,Y] using positive_gram A (H-B*V)
  change pairing Y (B*Bᴴ-H*H) = sqN Y at touch
  change sqN Y ≤ 3*sqN G+12*sqN F
  change pairing Y (B*Bᴴ-H*H) + _ =
    pairing (W*Y*Wᴴ) (C*C)+pairing (V*Y*Vᴴ) G-pairing Y (F*V)-pairing Y (F*V) at exp
  linarith only [exp,touch,pos,parts,sq_nn (D*D),sq_nn (W*Y),con Y,
    shrink V cv,shrink W cw,young (W*Y*Wᴴ) (C*C),young (V*Y*Vᴴ) G,error_pair F V Y hy]

theorem variance_bound (H : M ι) (B K : J → M ι) (hh : Hᴴ=H) (hk : ∀ i,(K i)ᴴ=K i)
    (zero : ∑ i, (B i*(B i)ᴴ-H*H)=0) :
    (∑ i, sqN (B i*(B i)ᴴ-H*H)) ≤
      12*(3*(∑ i, sqN ((B i)ᴴ*B i-K i*K i))+12*∑ i, sqN (H*B i-B i*K i)) := by
  let S (i : J) := B i*(B i)ᴴ-H*H
  have he (i : J) : (S i)ᴴ=S i := by
    simp only [S,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,hh]
  choose C D hc hd bal parts ht using fun i => gram_split (S i) (he i)
  have ps (i j : J) : 0 ≤ pairing (D i*D i) (D j*D j) := by
    simpa only [hd] using positive_gram (D i) (D j)
  have sum : (∑ i, C i*C i)=∑ i, D i*D i := by
    change ∑ i, S i=0 at zero
    simp only [bal,Finset.sum_sub_distrib] at zero
    exact sub_eq_zero.mp zero
  have neg := psd_sum (fun i => D i*D i) ps
  rw [← sum] at neg
  have bound := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    one_sided (B i) H (K i) (C i) hh (hk i) (hc i) (ht i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at bound
  have eq : ∑ i, sqN (S i) = (∑ i, sqN (C i*C i)) + ∑ i, sqN (D i*D i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => parts i
  change ∑ i, sqN (S i) ≤ _
  linarith only [eq,bound,neg,sq_sum (fun i => C i*C i)]

end LEMA.Schur.SchattenFour.Reflection.Twelve.Exact
