import Compatibility.SchurMixingUpper

/-! Spectral slices. The right singular basis is enough. All matrices
remain rectangular until compression. No inverse at the zero value. -/
open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
open LEMA.Schur.SchattenFour.Reflection.Twelve.Small
open LEMA.Schur.SchattenFour.Reflection.Twelve.Gap hiding b c
open LEMA.Schur.SchattenFour.Reflection.Twelve.Exact

set_option maxHeartbeats 3200000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Band (v : ι → ℝ) (t : ℝ) := {i // v i=t}

def part (v : ι → ℝ) (t : ℝ) (X : M ι) : M (Band v t) :=
  X.submatrix Subtype.val Subtype.val

def cols (v : ι → ℝ) (t : ℝ) (X : M ι) : Matrix ι (Band v t) ℂ :=
  X.submatrix id Subtype.val

omit [DecidableEq ι] in
theorem part_gram (v : ι → ℝ) (t : ℝ) (X Y : M ι) :
    (cols v t X)ᴴ * cols v t Y = part v t (Xᴴ*Y) := by
  ext i j
  simp [cols,part,Matrix.mul_apply,Matrix.conjTranspose_apply]

omit [DecidableEq ι] in
theorem part_mul (v : ι → ℝ) (t : ℝ) (F G : M ι)
    (out : ∀ i j, v i≠v j → G i j=0) :
    part v t F * part v t G = part v t (F*G) := by
  ext i j
  let f := fun k => F i.val k*G k j.val
  let S := Finset.univ.filter fun k => v k=t
  rw [Matrix.mul_apply]
  change (∑ k : Band v t,f k.val)=(F*G) i.val j.val
  rw [Matrix.mul_apply]
  calc
    _ = ∑ k ∈ S,f k := (Finset.sum_subtype S (by simp [S]) f).symm
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ h
      have ne : v k≠t := by simpa [S] using h
      simp [f,out k j.val (by rw [j.property]; exact ne)]

theorem bands_sum (v : ι → ℝ) (X : M ι) (h : ∀ i j, v i≠v j → (Xᴴ*X) i j=0) :
    ∑ t ∈ Finset.univ.image v, moment (cols v t X)=moment X := by
  let f := fun i => (((Xᴴ*X)^2) i i).re
  have item (t : ℝ) : moment (cols v t X)=∑ i ∈ Finset.univ.filter (fun i => v i=t), f i := by
    rw [moment,part_gram,pow_two,part_mul v t _ _ h,← pow_two,Matrix.trace,Complex.re_sum]
    change (∑ i : Band v t,f i.val)=_
    exact (Finset.sum_subtype (Finset.univ.filter fun i => v i=t) (by simp) f).symm
  simp only [item]
  rw [Finset.sum_fiberwise_of_maps_to (g:=v) (fun i hi => Finset.mem_image_of_mem v hi) f]
  rw [moment,Matrix.trace,Complex.re_sum]
  rfl

theorem unmix (v : ι → ℝ) (P Y Z : M ι)
    (hy : P*Pᴴ*Y=Y*diagR v) (hz : P*Pᴴ*Z=Z*diagR v)
    (i j : ι) (ne : v i≠v j) : (Yᴴ*Z) i j=0 := by
  have adj := congrArg Matrix.conjTranspose hy
  have dd : (diagR v)ᴴ=diagR v := by
    ext k l
    by_cases h : k=l
    · subst l; simp [diagR]
    · simp [diagR,h,Ne.symm h]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,dd] at adj
  have comm : diagR v*(Yᴴ*Z)=(Yᴴ*Z)*diagR v := by
    rw [← Matrix.mul_assoc,← adj,Matrix.mul_assoc,hz,Matrix.mul_assoc]
  have e := congrArg (fun A : M ι => A i j) comm
  change (diagR v*(Yᴴ*Z)) i j=((Yᴴ*Z)*diagR v) i j at e
  rw [diagR,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm _ (v j:ℂ)] at e
  have p : (v i:ℂ)≠(v j:ℂ) := by exact_mod_cast ne
  exact (mul_eq_zero.mp (show ((v i:ℂ)-v j)*(Yᴴ*Z) i j=0 by rw [sub_mul,e,sub_self])).resolve_left
    (sub_ne_zero.mpr p)

theorem part_moment (v : ι → ℝ) (t : ℝ) (P Y : M ι) (hp : Pᴴ*P=diagR v)
    (hy : P*Pᴴ*Y=Y*diagR v) :
    moment (part v t (Pᴴ*Y))=t^2*moment (cols v t Y) := by
  have own : P*Pᴴ*P=P*diagR v := by rw [Matrix.mul_assoc,hp]
  have gram : (part v t (Pᴴ*Y))ᴴ*part v t (Pᴴ*Y)=
      (t:ℂ) • ((cols v t Y)ᴴ*cols v t Y) := by
    have adj (T : M ι) : (part v t T)ᴴ=part v t Tᴴ := rfl
    rw [adj,part_mul v t _ _ (unmix v P P Y own hy),Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc Yᴴ,← Matrix.mul_assoc P Pᴴ,hy,
      ← Matrix.mul_assoc,part_gram]
    ext i j
    change ((Yᴴ*Y)*diagR v) i.val j.val=(t:ℂ)*(Yᴴ*Y) i.val j.val
    rw [diagR,Matrix.mul_diagonal,j.property,mul_comm]
  rw [moment,gram,pow_two,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,
    Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul,moment]
  simp only [pow_two]

theorem band_bound (v : ι → ℝ) (t : ℝ) (P Y : M ι)
    (hn : Fintype.card (Band v t) ≤ 53) (hp : Pᴴ*P=diagR v)
    (hy : P*Pᴴ*Y=Y*diagR v) (he : ∀ i,(Pᴴ*Y) i i=(v i:ℂ)) :
    moment (cols v t (Y-(2:ℂ) • P)) ≤ ratio*moment (cols v t Y) := by
  by_cases ht : t=0
  · have zero (i : Band v t) (k : ι) : P k i.val=0 := by
      have d : ((Pᴴ*P) i.val i.val).re=0 := by
        rw [hp,diagR,Matrix.diagonal_apply_eq,i.property,ht,Complex.ofReal_zero,Complex.zero_re]
      have e : ∑ j, Complex.normSq (P j i.val)=0 := by
        simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,
          Complex.mul_re,Complex.normSq_apply] using d
      have le := Finset.single_le_sum (f:=fun j => Complex.normSq (P j i.val))
        (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ k)
      rw [e] at le
      exact Complex.normSq_eq_zero.mp (le_antisymm le (Complex.normSq_nonneg _))
    have same : cols v t (Y-(2:ℂ) • P)=cols v t Y := by
      ext k i
      simp [cols,zero i k]
    rw [same]
    apply le_mul_of_one_le_left (moment_nonneg _)
    rw [exact_ratio]
    apply (le_div_iff₀ (sub_pos.mpr coefficients.1)).2
    linarith
  have tr : (part v t (Pᴴ*Y)).trace=(t:ℂ)*(Fintype.card (Band v t):ℂ) := by
    rw [Matrix.trace]
    have d (i : Band v t) : (part v t (Pᴴ*Y)).diag i=(t:ℂ) := by
      change (Pᴴ*Y) i.val i.val=(t:ℂ)
      rw [he,i.property]
    simp only [d,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
  have alt : P*Pᴴ*(Y-(2:ℂ) • P)=(Y-(2:ℂ) • P)*diagR v := by
    rw [Matrix.mul_sub,Matrix.mul_smul,hy,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc P,hp]
  have diff : part v t (Pᴴ*(Y-(2:ℂ) • P))=
      part v t (Pᴴ*Y)-(2*(t:ℂ)) • (1 : M (Band v t)) := by
    rw [Matrix.mul_sub,Matrix.mul_smul,hp]
    ext i j
    by_cases h : i=j
    · subst j; simp [part,diagR,i.property]
    · have h' : i.val ≠ j.val := fun e => h (Subtype.ext e)
      simp [part,diagR,h,h']
  have cmp := trace_bound _ hn _ tr
  rw [← diff,part_moment v t P _ hp alt,part_moment v t P _ hp hy,
    ← mul_assoc,mul_comm ratio,mul_assoc] at cmp
  exact le_of_mul_le_mul_left cmp (sq_pos_of_ne_zero ht)

end LEMA.Schur.SchattenFour.Reflection.Twelve.Mixing
