import Compatibility.SchurRigidSpectrum
import Compatibility.SchurReflectionUniform

open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection

private theorem no_active_level {n : ℕ} (v : Fin n → ℂ) (O : Sq n)
    (hdiag : ∀ j,O j j=0)
    (h₁ : O*(Matrix.diagonal v)ᴴ=Matrix.diagonal v*Oᴴ)
    (h₂ : Oᴴ*Matrix.diagonal v=(Matrix.diagonal v)ᴴ*O)
    (h₃ : O*Oᴴ-Matrix.diagonal v*(Matrix.diagonal v)ᴴ+
      (2*(Real.sqrt 2:ℂ)) • (O*(Matrix.diagonal v)ᴴ)=0)
    (i : Fin n) (hi : v i≠0) : False := by
  classical
  let e := Complex.normSq (v i)
  let S := {j : Fin n // Complex.normSq (v j)=e}
  letI : Nonempty S := ⟨⟨i,rfl⟩⟩
  let H := O*(Matrix.diagonal v)ᴴ
  let u : ℂ := 2*(Real.sqrt 2:ℂ)
  have heR : e≠0 := (Complex.normSq_pos.mpr hi).ne'
  have he : (e:ℂ)≠0 := by exact_mod_cast heR
  have h₁e (j k : Fin n) : O j k*conj (v k)=v j*conj (O k j) := by
    simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Sq n => M j k) h₁
  have h₂e (j k : Fin n) : conj (O k j)*v k=conj (v j)*O j k := by
    simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Sq n => M j k) h₂
  have hzero (j k : Fin n) (hne : Complex.normSq (v j)≠Complex.normSq (v k)) : O j k=0 := by
    have hc : (Complex.normSq (v k):ℂ)≠(Complex.normSq (v j):ℂ) := by exact_mod_cast hne.symm
    have h : O j k*((Complex.normSq (v k):ℂ)-(Complex.normSq (v j):ℂ))=0 := by
      rw [← Complex.mul_conj (v k),← Complex.mul_conj (v j)]
      linear_combination (v k)*h₁e j k + (v j)*h₂e j k
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hc)
  have hem (j k : Fin n) : H j k=O j k*conj (v k) := by simp [H]
  have hH : H.IsHermitian := by
    change Hᴴ=H
    simpa [H,Matrix.conjTranspose_mul] using h₁.symm
  let B : Matrix S S ℂ := fun a b => H a.1 b.1 / (e:ℂ)
  have hB : B.IsHermitian := by
    change Bᴴ=B
    ext a b
    have h := congrArg (fun M : Sq n => M a.1 b.1) hH.eq
    simpa [B,Matrix.conjTranspose_apply] using congrArg (fun z : ℂ => z/(e:ℂ)) h
  have entry (a b k : S) :
      B a k*B k b=O a.1 k.1*conj (O b.1 k.1)/(e:ℂ) := by
    have hk : v k.1*conj (v k.1)=(e:ℂ) := by rw [Complex.mul_conj,k.2]
    dsimp only [B]
    rw [hem,hem,h₁e k.1 b.1]
    field_simp [he]
    linear_combination (O a.1 k.1)*(conj (O b.1 k.1))*hk
  have hBB (a b : S) : (B*B) a b=(O*Oᴴ) a.1 b.1/(e:ℂ) := by
    rw [Matrix.mul_apply];simp_rw [entry];rw [← Finset.sum_div,Matrix.mul_apply]
    congr 1
    let F := fun k : Fin n => O a.1 k*conj (O b.1 k)
    let A : Finset (Fin n) := Finset.univ.filter fun k => Complex.normSq (v k)=e
    change (∑ k : S,F k.1)=∑ k,F k
    calc
      _ = ∑ k ∈ A,F k := (Finset.sum_subtype A (by simp [A]) F).symm
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hn
        have hh : Complex.normSq (v k)≠e := by simpa [A] using hn
        simp [F,hzero a.1 k (by rw [a.2];exact Ne.symm hh)]
  have bq : B*B+u • B=1 := by
    ext a b
    have hab := congrArg (fun M : Sq n => M a.1 b.1) h₃
    change (O*Oᴴ) a.1 b.1-(Matrix.diagonal v*(Matrix.diagonal v)ᴴ) a.1 b.1+u*H a.1 b.1=0 at hab
    change (B*B) a b+u*(H a.1 b.1/(e:ℂ))=_
    rw [hBB,← mul_div_assoc,← add_div]
    rw [show (O*Oᴴ) a.1 b.1+u*H a.1 b.1=(Matrix.diagonal v*(Matrix.diagonal v)ᴴ) a.1 b.1 by linear_combination hab]
    by_cases h : a=b
    · subst b; simp [Matrix.diagonal_conjTranspose,Complex.mul_conj,a.2,he]
    · have h' : a.1≠b.1 := fun q => h (Subtype.ext q)
      simp [Matrix.diagonal_conjTranspose,h,h']
  let Z : Matrix S S ℂ := B+1
  apply no_quadratic_block Z (hB.add Matrix.isHermitian_one)
  · intro a; simp [Z,B,hem,hdiag]
  · have bb : B*B=1-u • B := eq_sub_of_add_eq bq
    change (B+1)*(B+1)=(2-u) • (B+1)+u • (1:Matrix S S ℂ)
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,bb]
    ext a b
    simp [sub_mul]
    ring

/-- No nonzero finite complex matrix attains the sharp dimension-free bound. -/
theorem finite_strict (d : ℕ) (X : Sq d) (hn : 0<norm4 X^4) :
    norm4 (flip d X)^4 < (3+2*Real.sqrt 2)*norm4 X^4 := by
  apply lt_of_le_of_ne (universal_upper d X)
  intro eq
  obtain ⟨hc,hd,hs⟩ := equality_grams d X eq
  by_cases h : ∃ i,X i i≠0
  · obtain ⟨i,hi⟩ := h
    exact no_active_level (fun j => X j j) (X-Matrix.diagonal fun j => X j j)
      (fun j => by simp) hc hd hs i hi
  push Not at h
  have e : flip d X=X := by
    ext i j; by_cases eh : i=j
    · subst j; simp [flip_apply,h]
    · simp [flip_apply,eh]
  rw [e] at eq
  nlinarith only [hn,eq,mul_nonneg (Real.sqrt_nonneg 2) hn.le]

end LEMA.Schur.SchattenFour.Reflection
