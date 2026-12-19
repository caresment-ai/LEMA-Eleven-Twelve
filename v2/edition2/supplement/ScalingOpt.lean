import Scaling

open Matrix
open scoped Matrix BigOperators ComplexConjugate
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection
open LEMA.Schur.SchattenFour.Reflection.Twelve
noncomputable section
namespace LEMA.EditionTwo
set_option maxHeartbeats 10000000

def q₀ : ℝ := 75730247446207/12993489345267
def q₁ : ℝ := 678881892386467255588224853/116479805951137342008328533
def optimum : ℝ := 22421046151087/22407394986025
def value (t : ℝ) := cornerPolynomial (-86) 53 t
def image (t : ℝ) := cornerPolynomial (-86-2*(2167/54)) (53-2*(2167/54)) t

theorem cornerValues (f : FiveFrame) (t : ℝ) :
    let X := changeCorner (pencil f (-86) 53) t
    moment X = value t ∧ moment (reflect X) = image t := by
  dsimp only
  constructor
  · simpa only [Complex.ofReal_neg,Complex.ofReal_ofNat,value] using
      cornerExpansion f (-86) 53 t
  · rw [cornerSign,pencilSign]
    have h : mean54 (-86) 53 = (2167/54:ℂ) := by norm_num [mean54]
    rw [h]
    simpa only [Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_ofNat,image] using cornerExpansion f (-86-2*(2167/54)) (53-2*(2167/54)) t

theorem cornerImprovement :
    let t := Real.sqrt optimum
    q₀ < q₁ ∧ image 1 / value 1 = q₀ ∧ 0 < value t ∧ image t / value t = q₁ ∧
      ∀ r : ℝ, image r - q₀*value r ≤ image t - q₀*value t := by
  let t := Real.sqrt optimum
  have ht : t^2=optimum := Real.sq_sqrt (by norm_num [optimum])
  have fourth : t^4=optimum^2 := by rw [← ht]; ring
  have v (s : ℝ) : value s = value 0 + (value 1-value 0-10*((-86-2167/54)*(2167/54-53))^2)*s^2 +
      10*((-86-2167/54)*(2167/54-53))^2*s^4 := by
    unfold value cornerPolynomial metric rate
    dsimp only
    ring
  have w (s : ℝ) : image s = image 0 + (image 1-image 0-10*((-86-2167/54)*(2167/54-53))^2)*s^2 +
      10*((-86-2167/54)*(2167/54-53))^2*s^4 := by
    unfold image cornerPolynomial metric rate
    dsimp only
    ring
  dsimp only
  refine ⟨by norm_num [q₀,q₁],by norm_num [image,value,cornerPolynomial,metric,rate,q₀],?_,?_,?_⟩
  · rw [v t,ht,fourth]
    norm_num [value,cornerPolynomial,metric,rate,optimum]
  · rw [v t,w t,ht,fourth]
    norm_num [value,image,cornerPolynomial,metric,rate,optimum,q₁]
  · intro r
    rw [v t,w t,ht,fourth,v r,w r]
    have nn := mul_nonneg (show 0 ≤ (q₀-1)*10*((-86-2167/54)*(2167/54-53))^2 by norm_num [q₀])
      (sq_nonneg (r^2-optimum))
    norm_num [value,image,cornerPolynomial,metric,rate,optimum,q₀] at nn ⊢
    linarith only [nn]

end LEMA.EditionTwo

#print axioms LEMA.EditionTwo.cornerValues
#print axioms LEMA.EditionTwo.cornerImprovement
