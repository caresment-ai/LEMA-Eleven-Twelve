import Fourier
import Compatibility.SchurSpectralEleven

open Matrix
open scoped Matrix BigOperators ComplexConjugate
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection
open LEMA.Schur.SchattenFour.Reflection.Twelve
noncomputable section
namespace LEMA.EditionTwo
set_option maxHeartbeats 3200000

open Exact LEMA.SchurSmall LEMA.SchurSmall.DualPaths.Eleven

abbrev Vec := Fin 11 → ℂ

def circ (x : Vec) : M (Fin 11) := ft 11 * diagonal x * (ft 11)ᴴ
def vMean (x : Vec) : ℂ := (11:ℂ)⁻¹ * ∑ i, x i
def vSign (x : Vec) : Vec := fun i => x i - 2*vMean x
def vCost (x : Vec) : ℝ := ∑ i, ‖x i‖ ^ 4

theorem circCell (x : Vec) (i j : Fin 11) :
    circ x i j = ∑ k, (ft 11 i k * conj (ft 11 j k)) * x k := by
  rw [circ,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  change ft 11 i k*x k*conj (ft 11 j k)=_
  ring

theorem circDiag (x : Vec) (i : Fin 11) : circ x i i = vMean x := by
  simp only [circCell,ftFlat,← Finset.mul_sum,vMean,Nat.cast_ofNat]

theorem circSign (x : Vec) : circ (vSign x) = Reflection.flip 11 (circ x) := by
  have unit : ft 11 * (ft 11)ᴴ=1 := mul_eq_one_comm.mp (ftUnitary 11)
  ext i j
  have e : ∑ k, ft 11 i k * conj (ft 11 j k) = if i=j then 1 else 0 := by
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using
      congrArg (fun A : M (Fin 11) => A i j) unit
  rw [circCell,flip_apply]
  simp only [vSign,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,e,← circCell]
  by_cases h : i=j
  · subst j
    rw [if_pos rfl,if_pos rfl,circDiag]
    ring
  · simp [h]

theorem circCost (x : Vec) : norm4 (circ x)^4 = vCost x := by
  rw [norm4_pow_four,circ,Small.embed_moment _ _ (ftUnitary _) (ftUnitary _)]
  have adj : (diagonal x)ᴴ = diagonal fun i => conj (x i) := by
    ext i j
    by_cases h : i=j
    · subst j; simp
    · simp [Matrix.conjTranspose_apply,h,Ne.symm h]
  rw [moment,adj,Matrix.diagonal_mul_diagonal,pow_two,Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (conj _),Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re,← Complex.sq_norm]
  ring

theorem vRatio : energy 11 par 0 / energy 11 (-par) 0 = ratio := by
  have e := optimal_ratio_formula 11 (by decide)
  norm_num at e
  exact e

theorem vDen : 0 < energy 11 (-par) 0 := by
  have h : 0 < (-par)^2+0^2+11-1 := by nlinarith [sq_nonneg par]
  unfold energy
  positivity

theorem vectorBound (x : Vec) : vCost (vSign x) ≤ ratio * vCost x := by
  rw [← circCost,← circCost,circSign,← vRatio,div_mul_eq_mul_div,le_div_iff₀ vDen,mul_comm]
  exact eleven_bound _

theorem vectorTie (x : Vec) :
    (0 < vCost x ∧ vCost (vSign x) = ratio * vCost x) ↔ InOrbit (circ x) := by
  rw [← circCost,← circCost,circSign,← vRatio,div_mul_eq_mul_div,eq_div_iff vDen.ne',
    mul_comm (norm4 (Reflection.flip _ _) ^ 4),eq_comm]
  exact eleven_extremizers _

def spike (k : Fin 11) (c : ℂ) : Vec :=
  fun i => (if i=k then 11*c else 0) - (1+(par:ℂ))*c

theorem spikeMean (k : Fin 11) (c : ℂ) : vMean (spike k c) = -(par:ℂ)*c := by
  simp [vMean,spike,Finset.sum_sub_distrib]
  ring

theorem spikeCell (k i j : Fin 11) (c : ℂ) :
    circ (spike k c) i j =
      (chi i k * conj (chi j k)) * c * test i j := by
  by_cases h : i=j
  · subst j
    rw [circDiag,spikeMean,chiSelf,test,family_apply,if_pos rfl]
    push_cast
    unfold par
    ring
  have unit : ft 11 * (ft 11)ᴴ=1 := mul_eq_one_comm.mp (ftUnitary 11)
  have e : ∑ l, ft 11 i l * conj (ft 11 j l) = 0 := by
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,if_neg h] using
      congrArg (fun A : M (Fin 11) => A i j) unit
  rw [circCell,test,family_apply,if_neg h]
  simp only [spike,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,e,
    mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [ftCell,Nat.cast_ofNat]
  ring

theorem spikeTie (k : Fin 11) (c : ℂ) (hc : c ≠ 0) :
    InOrbit (circ (spike k c)) := by
  have hn (i : Fin 11) : mag (chi i k) = 1 := by
    have e := chiSelf i k
    rw [Complex.mul_conj] at e
    have e' : Complex.normSq (chi i k) = 1 := by exact_mod_cast e
    simpa [mag,Complex.normSq_apply,pow_two] using e'
  refine ⟨mag c⁻¹,fun i => c⁻¹ * conj (chi i k),fun i => chi i k,?_,?_,hn,?_⟩
  · have e := Complex.normSq_pos.mpr (inv_ne_zero hc)
    simpa only [mag,Complex.normSq_apply,pow_two] using e
  · intro i
    rw [mag_mul,mag_conj,hn,mul_one]
  ext i j
  rw [move,Matrix.of_apply,spikeCell]
  calc
    _ = (c⁻¹*c)*(chi i k*conj (chi i k))*(chi j k*conj (chi j k))*test i j := by ring
    _ = _ := by rw [inv_mul_cancel₀ hc,chiSelf,chiSelf,one_mul,one_mul,one_mul]

/-- Fourier inversion of a rank-one perturbation of a scalar matrix.
A diagonal outer product can be supported at only one index. -/
theorem oneCoordinate (x u v : Vec) (z : ℂ)
    (h : ∀ i j, circ x i j + z * (1 : M (Fin 11)) i j = u i * v j) :
    ∀ i j, i ≠ j → (x i + z)*(x j + z) = 0 := by
  let A : Matrix (Fin 11) Unit ℂ := Matrix.of fun i _ => u i
  let B : Matrix Unit (Fin 11) ℂ := Matrix.of fun _ j => v j
  have he : circ x + z • (1 : M (Fin 11)) = A*B := by
    ext i j
    simpa [A,B,Matrix.mul_apply] using h i j
  let F := ft 11
  have hf : Fᴴ * F = 1 := ftUnitary 11
  have inv : Fᴴ * circ x * F = diagonal x := by
    change Fᴴ * (F * diagonal x * Fᴴ) * F = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hf,one_mul,Matrix.mul_assoc,hf,mul_one]
  have e : diagonal x + z • (1 : M (Fin 11)) = (Fᴴ*A)*(B*F) := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc Fᴴ A,← he,mul_add,add_mul,inv,
      Matrix.mul_smul,Matrix.smul_mul,mul_one,hf]
  have cell (i j : Fin 11) : (if i=j then x i + z else 0) =
      (Fᴴ*A) i () * (B*F) () j := by
    have q := congrArg (fun G : M (Fin 11) => G i j) e
    by_cases ij : i=j <;> simpa [ij,diagonal_apply,Matrix.one_apply,Matrix.mul_apply] using q
  intro i j hij
  have ii := cell i i
  have jj := cell j j
  have ij := cell i j
  rw [if_pos rfl] at ii jj
  rw [if_neg hij] at ij
  rw [ii,jj]
  calc
    _ = ((Fᴴ*A) i () * (B*F) () j) * ((Fᴴ*A) j () * (B*F) () i) := by ring
    _ = 0 := by rw [← ij,zero_mul]

theorem orbitSpike (x : Vec) (hx : InOrbit (circ x)) :
    ∃ (k : Fin 11) (c : ℂ), c ≠ 0 ∧ x = spike k c := by
  obtain ⟨R,u,v,hr,hu,hv,he⟩ := hx
  have un (i : Fin 11) : u i ≠ 0 := by
    intro e
    have g := hu i
    rw [e,mag_zero] at g
    exact hr.ne g
  have vn (i : Fin 11) : v i ≠ 0 := by
    intro e
    have g := hv i
    rw [e,mag_zero] at g
    exact zero_ne_one g
  let c := (u 0)⁻¹*(v 0)⁻¹
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero (un 0)) (inv_ne_zero (vn 0))
  have entry (i j : Fin 11) : circ x i j = (u i)⁻¹ * (v j)⁻¹ * test i j := by
    rw [← he,move,Matrix.of_apply]
    have a := un i
    have b := vn j
    field_simp
  have diag (i : Fin 11) : vMean x = (u i)⁻¹*(v i)⁻¹*(-(par:ℂ)) := by
    rw [← circDiag x i,entry,test,family_apply,if_pos rfl,Complex.ofReal_neg]
    rfl
  have hmu : vMean x = c*(-(par:ℂ)) := diag 0
  have ci (i : Fin 11) : (u i)⁻¹*(v i)⁻¹ = c := by
    have hp : (par:ℂ) ≠ 0 := by exact_mod_cast quartic.1.ne'
    exact mul_right_cancel₀ (neg_ne_zero.mpr hp) ((diag i).symm.trans hmu)
  let z := (1+(par:ℂ))*c
  have he' (i j : Fin 11) : circ x i j + z * (1 : M (Fin 11)) i j = (u i)⁻¹ * (v j)⁻¹ := by
    by_cases e : i=j
    · subst j
      rw [circDiag,hmu,ci,Matrix.one_apply_eq]
      unfold z
      ring
    rw [entry,test,family_apply,if_neg e,Matrix.one_apply_ne e]
    ring
  have van := oneCoordinate x (fun i => (u i)⁻¹) (fun j => (v j)⁻¹) z he'
  have sum : ∑ i, (x i + z) = 11*c := by
    have h : ∑ i, x i = 11*(c*(-(par:ℂ))) := by
      unfold vMean at hmu
      linear_combination 11*hmu
    rw [Finset.sum_add_distrib,h]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,z]
    ring
  have ex : ∃ k, x k + z ≠ 0 := by
    by_contra! h
    rw [Finset.sum_eq_zero (fun i _ => h i)] at sum
    exact (mul_ne_zero (by norm_num : (11:ℂ) ≠ 0) hc) sum.symm
  obtain ⟨k,hk⟩ := ex
  have other (i : Fin 11) (e : i ≠ k) : x i + z = 0 :=
    (mul_eq_zero.mp (van i k e)).resolve_right hk
  rw [Finset.sum_eq_single k (fun i _ hi => other i hi) (by simp)] at sum
  refine ⟨k,c,hc,?_⟩
  funext i
  change x i = (if i=k then 11*c else 0)-z
  rw [eq_sub_iff_add_eq]
  by_cases e : i=k
  · subst i; simpa using sum
  · rw [if_neg e,other i e]

theorem vectorExtremizers (x : Vec) :
    (0 < vCost x ∧ vCost (vSign x) = ratio * vCost x) ↔
      ∃ (k : Fin 11) (c : ℂ), c ≠ 0 ∧ x = spike k c := by
  rw [vectorTie]
  refine ⟨orbitSpike x,?_⟩
  rintro ⟨k,c,hc,rfl⟩
  exact spikeTie k c hc

theorem vectorMaximum :
    IsGreatest {r : ℝ | ∃ x : Vec, 0 < vCost x ∧ r=vCost (vSign x)/vCost x} ratio := by
  have h := (vectorTie _).mpr (spikeTie 0 1 one_ne_zero)
  refine ⟨⟨_,h.1,((div_eq_iff h.1.ne').mpr h.2).symm⟩,?_⟩
  rintro r ⟨x,hx,rfl⟩
  exact (div_le_iff₀ hx).mpr (vectorBound x)

end LEMA.EditionTwo

#print axioms LEMA.EditionTwo.circCell
#print axioms LEMA.EditionTwo.circDiag
#print axioms LEMA.EditionTwo.circSign
#print axioms LEMA.EditionTwo.circCost
#print axioms LEMA.EditionTwo.vRatio
#print axioms LEMA.EditionTwo.vDen
#print axioms LEMA.EditionTwo.vectorBound
#print axioms LEMA.EditionTwo.vectorTie
#print axioms LEMA.EditionTwo.spikeMean
#print axioms LEMA.EditionTwo.spikeCell
#print axioms LEMA.EditionTwo.spikeTie
#print axioms LEMA.EditionTwo.oneCoordinate
#print axioms LEMA.EditionTwo.orbitSpike
#print axioms LEMA.EditionTwo.vectorExtremizers
#print axioms LEMA.EditionTwo.vectorMaximum
