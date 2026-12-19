import Compatibility.SchurAmplificationRate

/-! Spectral estimates in two independent eigenbases. Block columns are
extended by zero on the orthogonal complement of the source block. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Gap

set_option maxHeartbeats 2400000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def sqN (X : M ι) := pairing X X
def hs (X : M ι) := Real.sqrt (sqN X)

theorem sq_nn (X : M ι) : 0 ≤ sqN X := pairing_pos X
theorem hs_sq (X : M ι) : hs X ^ 2 = sqN X := Real.sq_sqrt (sq_nn X)
omit [DecidableEq ι] in
theorem hs_nn (X : M ι) : 0 ≤ hs X := Real.sqrt_nonneg _

omit [DecidableEq ι] in
theorem pair_add (X Y Z : M ι) : pairing X (Y+Z) = pairing X Y + pairing X Z := by
  simp only [pairing,Matrix.mul_add,Matrix.trace_add,Complex.add_re]

omit [DecidableEq ι] in
theorem pair_sub (X Y Z : M ι) : pairing X (Y-Z) = pairing X Y - pairing X Z := by
  simp only [pairing,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]

omit [DecidableEq ι] in
theorem pair_scale (x : ℝ) (X Y : M ι) :
    pairing X ((x:ℂ) • Y) = x * pairing X Y := by
  simp only [pairing,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]

omit [DecidableEq ι] in
theorem sq_scale (x : ℝ) (X : M ι) : sqN ((x:ℂ) • X) = x^2 * sqN X := by
  rw [sqN,pair_scale,pairing_symm,pair_scale,sqN,pow_two,mul_assoc]

omit [DecidableEq ι] in
theorem sq_star (X : M ι) : sqN Xᴴ = sqN X := by
  rw [sqN,pairing,Matrix.conjTranspose_conjTranspose,Matrix.trace_mul_comm]
  rfl

omit [DecidableEq ι] in
theorem sq_sub (X Y : M ι) :
    sqN (X-Y) = sqN X + sqN Y - 2*pairing X Y := by
  rw [sqN,pair_sub,pairing_symm _ X,pairing_symm (X-Y) Y,pair_sub,pair_sub,pairing_symm Y X]
  unfold sqN
  ring

theorem hs_pair (X Y : M ι) : pairing X Y ≤ hs X * hs Y := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (mul_nonneg (hs_nn X) (hs_nn Y))
  rw [mul_pow,hs_sq,hs_sq]
  exact trace_cs X Y

theorem hs_add (X Y : M ι) : hs (X+Y) ≤ hs X + hs Y := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (add_nonneg (hs_nn X) (hs_nn Y))
  rw [hs_sq,add_sq,hs_sq,hs_sq]
  unfold sqN
  rw [pair_add,pairing_symm _ X,pairing_symm (X+Y) Y,pair_add,pair_add,pairing_symm Y X]
  linarith only [hs_pair X Y]

theorem sq_add (X Y : M ι) : sqN (X+Y) ≤ 2*sqN X+2*sqN Y := by
  have h := pow_le_pow_left₀ (hs_nn _) (hs_add X Y) 2
  rw [← hs_sq,← hs_sq X,← hs_sq Y]
  linarith only [h,sq_nonneg (hs X-hs Y)]

theorem sq_split (X Y : M ι) : 4*sqN (X+Y) ≤ 5*sqN X+20*sqN Y := by
  have h := pow_le_pow_left₀ (hs_nn _) (hs_add X Y) 2
  rw [← hs_sq,← hs_sq X,← hs_sq Y]
  linarith only [h,sq_nonneg (hs X-4*hs Y)]

def diagR (v : ι → ℝ) : M ι := Matrix.diagonal fun i => (v i : ℂ)
def spec (U : M ι) (v : ι → ℝ) := U * diagR v * Uᴴ

theorem decomp (X : M ι) (h : Xᴴ=X) :
    ∃ (U : M ι) (v : ι → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ X = spec U v := by
  have e : X.IsHermitian := h
  refine ⟨e.eigenvectorUnitary,e.eigenvalues,Unitary.coe_star_mul_self _,
    Unitary.coe_mul_star_self _,?_⟩
  have t := e.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at t
  exact t

theorem spec_adj (U : M ι) (v : ι → ℝ) : (spec U v)ᴴ = spec U v := by
  have d : (diagR v)ᴴ = diagR v := by
    ext i j
    by_cases he : i=j
    · subst j; simp [diagR]
    · simp [diagR,he,Ne.symm he]
  simp only [spec,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,d,Matrix.mul_assoc]

theorem spec_mul (U : M ι) (h : Uᴴ*U=1) (v w : ι → ℝ) :
    spec U v * spec U w = spec U (fun i => v i*w i) := by
  have d : diagR v * diagR w = diagR (fun i => v i*w i) := by
    simp only [diagR,Matrix.diagonal_mul_diagonal,Complex.ofReal_mul]
  unfold spec
  rw [← d]
  simp only [Matrix.mul_assoc,show Uᴴ * (U * (diagR w * Uᴴ))=diagR w * Uᴴ by
    rw [← Matrix.mul_assoc,h,one_mul]]

theorem root_data (X : M ι) :
    ∃ (U : M ι) (v : ι → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ i, 0 ≤ v i) ∧ spec U v * spec U v = Xᴴ*X := by
  let h := isHermitian_conjTranspose_mul_self X
  let U : M ι := h.eigenvectorUnitary
  have hu : Uᴴ*U=1 := Unitary.coe_star_mul_self _
  let v := fun i => Real.sqrt (h.eigenvalues i)
  refine ⟨U,v,hu,Unitary.coe_mul_star_self h.eigenvectorUnitary,
    fun _ => Real.sqrt_nonneg _,?_⟩
  have hv : (fun i => v i*v i) = h.eigenvalues := by
    funext i
    exact Real.mul_self_sqrt (eigenvalues_conjTranspose_mul_self_nonneg X i)
  rw [spec_mul U hu,hv]
  have e := h.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at e
  exact e.symm

theorem turn (U V : M ι) (hu : U*Uᴴ=1) (hv : V*Vᴴ=1) (X : M ι) :
    sqN (Uᴴ*X*V) = sqN X := by
  simp only [sqN,pairing,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ,hu,one_mul,Matrix.trace_mul_comm Vᴴ]
  simp only [Matrix.mul_assoc,hv,mul_one]

theorem entry (U V : M ι) (hu : Uᴴ*U=1) (hv : Vᴴ*V=1) (v w : ι → ℝ)
    (X : M ι) (i j : ι) :
    (Uᴴ*(spec U v * X - X * spec V w)*V) i j =
      ((v i-w j : ℝ):ℂ) * (Uᴴ*X*V) i j := by
  have e : Uᴴ*(spec U v * X - X * spec V w)*V =
      diagR v * (Uᴴ*X*V) - (Uᴴ*X*V) * diagR w := by
    simp only [spec,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,
      show Vᴴ * V = 1 from hv,Matrix.mul_one]
    rw [← Matrix.mul_assoc Uᴴ U,hu,one_mul]
  rw [e,Matrix.sub_apply,diagR,diagR,Matrix.diagonal_mul,Matrix.mul_diagonal,Complex.ofReal_sub]
  ring

omit [DecidableEq ι] in
theorem sq_entries (X : M ι) : sqN X = ∑ j, ∑ i, Complex.normSq (X i j) := by
  simp [sqN,pairing,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.mul_re,Complex.normSq_apply]

theorem compare_entries (U V : M ι) (hu : U*Uᴴ=1) (hv : V*Vᴴ=1) (X Y Z : M ι)
    (f g : ι → ι → ℝ) (hx : ∀ i j, (Uᴴ*X*V) i j = (f i j:ℂ)*Z i j)
    (hy : ∀ i j, (Uᴴ*Y*V) i j = (g i j:ℂ)*Z i j)
    (le : ∀ i j, f i j ^ 2 ≤ g i j ^ 2) : sqN X ≤ sqN Y := by
  rw [← turn U V hu hv X,← turn U V hu hv Y,sq_entries,sq_entries]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  rw [hx,hy,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_ofReal]
  simpa only [pow_two] using mul_le_mul_of_nonneg_right (le i j) (Complex.normSq_nonneg (Z i j))

theorem root_commute (U V : M ι) (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    (hv : Vᴴ*V=1) (hv' : V*Vᴴ=1) (v w : ι → ℝ) (hp : ∀ i, 0 ≤ v i)
    (hq : ∀ j, 0 ≤ w j) (X : M ι)
    (h : spec U v * spec U v * X = X * (spec V w * spec V w)) :
    spec U v * X = X * spec V w := by
  rw [spec_mul U hu,spec_mul V hv] at h
  have hx : Uᴴ*(spec U v * X - X * spec V w)*V = 0 := by
    ext i j
    rw [entry U V hu hv,Matrix.zero_apply]
    have z := entry U V hu hv (fun i => v i*v i) (fun j => w j*w j) X i j
    rw [h,sub_self,mul_zero,zero_mul,Matrix.zero_apply] at z
    rcases mul_eq_zero.mp z.symm with hz|hz
    · have h2 : v i*v i-w j*w j=0 := by exact_mod_cast hz
      have hh : v i=w j := by nlinarith [hp i,hq j]
      simp [hh]
    · rw [hz,mul_zero]
  have y := congrArg (fun A : M ι => U*A*Vᴴ) hx
  dsimp only at y
  rw [← Matrix.mul_assoc U,← Matrix.mul_assoc U,hu',one_mul,Matrix.mul_assoc,hv',
    mul_one,mul_zero,zero_mul] at y
  exact sub_eq_zero.mp y

/-- The two differences in the rectangular estimate. -/
theorem rectangular (H L : M ι)
    (hl : ∀ (X K : M ι), Kᴴ=K → ∃ T : M ι, T*T=K*K ∧
      sqN (L*X-X*T) ≤ sqN (H*X-X*K) ∧
      ∀ (V : M ι) (w : ι → ℝ), Vᴴ*V=1 → V*Vᴴ=1 → (∀ j, 0≤w j) →
        sqN (spec V w*(spec V w-T)) ≤ sqN (spec V w*spec V w-T*T))
    (X K : M ι) (hk : Kᴴ=K) :
    ∃ C : M ι, Cᴴ=C ∧ C*C=X*Xᴴ ∧
      sqN (L*C-C*C) ≤ 2*sqN (H*X-X*K)+2*sqN (Xᴴ*X-K*K) := by
  obtain ⟨U,v,hu,hu',hv,hc⟩ := root_data Xᴴ
  rw [Matrix.conjTranspose_conjTranspose] at hc
  obtain ⟨V,w,hv1,hv2,hw,hr⟩ := root_data X
  obtain ⟨T,ht,h1,h2⟩ := hl X K hk
  let C := spec U v
  let R := spec V w
  have hc' : Cᴴ=C := spec_adj _ _
  have hr' : Rᴴ=R := spec_adj _ _
  have hc2 : C*C=X*Xᴴ := hc
  have hr2 : R*R=Xᴴ*X := hr
  have comm : C*X=X*R := root_commute U V hu hu' hv1 hv2 v w hv hw X
    (by rw [hc,hr,Matrix.mul_assoc])
  have left (Z : M ι) : sqN (Z*C)=sqN (Z*X) := by
    change pairing (Z*C) (Z*C) = pairing (Z*X) (Z*X)
    rw [← Matrix.conjTranspose_conjTranspose Z,mixed,mixed,hc',hc2]
  have right (Z : M ι) : sqN (X*Z) = sqN (R*Z) := by
    simp only [sqN,pairing,Matrix.conjTranspose_mul,hr',Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Xᴴ X,← Matrix.mul_assoc R R,hr2]
  have h3 := h2 V w hv1 hv2 hw
  change sqN (R*(R-T)) ≤ sqN (R*R-T*T) at h3
  rw [hr2,ht,← right] at h3
  refine ⟨C,hc',hc2,?_⟩
  rw [← Matrix.sub_mul,left,Matrix.sub_mul,comm]
  have e : L*X-X*R = (L*X-X*T)+X*(T-R) := by rw [Matrix.mul_sub]; abel
  have ne : sqN (X*(T-R))=sqN (X*(R-T)) := by
    rw [Matrix.mul_sub,Matrix.mul_sub,sq_sub,sq_sub,pairing_symm (X*T) (X*R)]
    ring
  rw [e]
  have t := sq_add (L*X-X*T) (X*(T-R))
  rw [ne] at t
  linarith only [t,h1,h3]

/-- A common left factor works for every column, even at zero eigenvalues. -/
theorem common_root (H : M ι) (hh : Hᴴ=H) :
    ∃ L : M ι, Lᴴ=L ∧ L*L=H*H ∧ ∀ (X K : M ι), Kᴴ=K →
    ∃ C : M ι, Cᴴ=C ∧ C*C=X*Xᴴ ∧
      sqN (L*C-C*C) ≤ 2*sqN (H*X-X*K)+2*sqN (Xᴴ*X-K*K) := by
  obtain ⟨U,v,hu,hu',he⟩ := decomp H hh
  let a := fun i => |v i|
  have prod (W : M ι) (hw : Wᴴ*W=1) (f : ι → ℝ) :
      spec W (fun i => |f i|) * spec W (fun i => |f i|) = spec W f * spec W f := by
    rw [spec_mul W hw,spec_mul W hw]
    simp only [← sq, sq_abs]
  refine ⟨spec U a,spec_adj _ _,by rw [he]; exact prod U hu v,?_⟩
  refine rectangular H (spec U a) ?_
  intro X K hk
  obtain ⟨V,w,hv,hv',hk'⟩ := decomp K hk
  let b := fun i => |w i|
  refine ⟨spec V b,by rw [hk']; exact prod V hv w,?_,?_⟩
  · rw [he,hk']
    apply compare_entries U V hu' hv' _ _ (Uᴴ*X*V) (fun i j => a i-b j) (fun i j => v i-w j)
      (entry U V hu hv a b X) (entry U V hu hv v w X)
    intro i j
    dsimp [a,b]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (v i) (w j)) 2
  · intro W t ht ht' nn
    rw [spec_mul W ht,spec_mul V hv]
    apply compare_entries W V ht' hv' _ _ (Wᴴ*V)
      (fun i j => t i*(t i-b j)) (fun i j => t i*t i-b j*b j)
    · intro i j
      have e := entry W V ht hv t b 1 i j
      simp only [mul_one,one_mul] at e
      rw [← Matrix.mul_assoc Wᴴ,show Wᴴ*spec W t=diagR t*Wᴴ by
        rw [spec,← Matrix.mul_assoc Wᴴ,← Matrix.mul_assoc,ht,one_mul]]
      simp only [Matrix.mul_assoc] at e ⊢
      rw [diagR,Matrix.diagonal_mul,e,Complex.ofReal_mul,mul_assoc]
    · intro i j
      simpa only [mul_one,one_mul] using
        entry W V ht hv (fun i => t i*t i) (fun j => b j*b j) 1 i j
    · intro i j
      simpa only [pow_two] using rectangular_scalar (t i) (b j) (nn i) (abs_nonneg _)

end LEMA.Schur.SchattenFour.Reflection.Twelve.Gap
