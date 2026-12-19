import Compatibility.SchurHollowSupport
import Mathlib.Tactic.FieldSimp

open Matrix LEMA.SchurSmall
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.Schur.SchattenFour.Reflection.Exterior.GramGeneral
open HollowSupport (total punctured_gram)

variable {n : ℕ}

set_option maxHeartbeats 1200000

/-! Quantitative Gram bounds on the off-diagonal part in every dimension.
Use a hollow matrix O as input. Taking O = hollow X removes any diagonal.
The two equalities below generalize the ordered sums in the order-11 proof. -/

def Balanced (O : Sq n) : Prop :=
  ∀ i, LEMA.SchurSmall.row O i = LEMA.SchurSmall.col O i

def mass (O : Sq n) := gramMass O + gramMass Oᴴ

def imbalance (O : Sq n) :=
  ∑ i, (LEMA.SchurSmall.row O i - LEMA.SchurSmall.col O i)^2

def leading (n : ℕ) : ℝ := 2*((n:ℝ)-2)^2 / ((n:ℝ)*((n:ℝ)-1))
def penalty (n : ℕ) : ℝ := 4*((n:ℝ)-2)/((n:ℝ)+1)

def variance (O : Sq n) : ℝ :=
  ∑ i, ∑ j, (mag (O i j) - (if i=j then 0 else total O / ((n:ℝ)*((n:ℝ)-1))))^2

def good (p k q l : Fin n) : Prop :=
  p≠k ∧ q≠l ∧ p≠q ∧ p≠l ∧ k≠q ∧ k≠l

instance (p k q l : Fin n) : Decidable (good p k q l) := by unfold good; infer_instance

def quad (f : Fin n → Fin n → Fin n → Fin n → ℝ) :=
  ∑ p, ∑ k, ∑ q, ∑ l, f p k q l

def gramDifference (O : Sq n) (p k q l : Fin n) : ℝ :=
  if good p k q l then mag (conj (O p q)*O p l-conj (O k q)*O k l) else 0

private theorem transpose_sum (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    quad (fun p k q l => f q l p k)=quad f := by
  calc
    _ = ∑ x : Fin n × Fin n,∑ y : Fin n × Fin n,f y.1 y.2 x.1 x.2 := by simp [quad,Fintype.sum_prod_type]
    _ = ∑ y : Fin n × Fin n,∑ x : Fin n × Fin n,f y.1 y.2 x.1 x.2 := Finset.sum_comm
    _ = _ := by simp [quad,Fintype.sum_prod_type]

private theorem pair_variance (s : Finset (Fin n)) (f : Fin n → ℂ) :
    (∑ k∈s,∑ l∈s,mag (f k-f l))=2*((s.card:ℝ)*(∑ k∈s,mag (f k))-mag (∑ k∈s,f k)) := by
  have per (k l : Fin n) : mag (f k-f l)=mag (f k)+mag (f l)-
      2*((f k).re*(f l).re+(f k).im*(f l).im) := by
    simp only [mag,Complex.sub_re,Complex.sub_im]; ring
  simp_rw [per]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,Finset.sum_const,nsmul_eq_mul,mag,Complex.re_sum,Complex.im_sum]
  ring

private def pairs (A : Sq n) (k i j : Fin n) : ℝ := if i=j then 0 else mag (A k i)*mag (A k j)

private theorem pair_exact (hn : 3≤n) (A : Sq n) (hz : ∀ i,A i i=0) (i j : Fin n) :
    (∑ p,∑ k,gramDifference A p k i j)+2*mag (off A i j)=2*((n:ℝ)-2)*∑ k,pairs A k i j := by
  by_cases ij : i=j
  · subst j; simp [gramDifference,good,off,pairs]
  let s := (Finset.univ.erase i).erase j
  let f := fun k => conj (A k i)*A k j
  have mem (k : Fin n) : k∈s ↔ k≠i ∧ k≠j := by simp [s,and_comm]
  have hj : j∈Finset.univ.erase i := by simp [Ne.symm ij]
  have sz : (s.card:ℝ)=(n:ℝ)-2 := by
    dsimp only [s]
    rw [Finset.card_erase_of_mem hj,Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp only [Finset.card_univ,Fintype.card_fin]
    rw [Nat.cast_sub (by omega : 1≤n-1),Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    ring
  have out (k : Fin n) (hk : k∉s) : f k=0 := by
    by_cases ki : k=i
    · simp [f,ki,hz]
    by_cases kj : k=j
    · simp [f,kj,hz]
    exact (hk ((mem k).2 ⟨ki,kj⟩)).elim
  have m : (∑ k∈s,mag (f k))=∑ k,mag (f k) := Finset.sum_subset (Finset.subset_univ _)
    (fun k _ hk => by simp [out k hk])
  have t : (∑ k∈s,f k)=∑ k,f k := Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => out k hk)
  have cut (p k : Fin n) : gramDifference A p k i j=
      (if p∈s then (if k∈s then mag (f p-f k) else 0) else 0) := by
    by_cases pk : p=k
    · subst k; simp [gramDifference,good,f]
    · have equiv : good p k i j ↔ p∈s ∧ k∈s := by rw [mem,mem]; unfold good; grind
      by_cases ps : p∈s <;> by_cases ks : k∈s <;> simp [gramDifference,equiv,ps,ks,f]
  have mask (v : Fin n → ℝ) : (∑ k,if k∈s then v k else 0)=∑ k∈s,v k := by
    classical
    rw [← Finset.sum_filter]
    simp
  have sumD : (∑ p,∑ k,gramDifference A p k i j)=∑ p∈s,∑ k∈s,mag (f p-f k) := by
    simp_rw [cut]
    simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,mask]
  have h := pair_variance s f
  rw [sz,m,t] at h
  have ofe : off A i j=∑ k,f k := by simp [off,ij,Matrix.mul_apply,Matrix.conjTranspose_apply,f]
  have weights (k : Fin n) : pairs A k i j=mag (f k) := by simp [pairs,ij,f]
  rw [sumD,ofe]
  simp_rw [weights]
  linarith only [h]

/-- An exact form of the hollow Gram concentration inequality for n ≥ 3. -/
theorem gram_concentration_exact (hn : 3≤n) (O : Sq n) (hz : ∀ i,O i i=0) :
    quad (gramDifference O)+2*gramMass O=2*((n:ℝ)-2)*(LEMA.SchurSmall.rowEnergy O-entryFourth O) := by
  have summed := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ =>
    Finset.sum_congr (s₁:=Finset.univ) rfl fun j _ => pair_exact hn O hz i j
  have order : (∑ i,∑ j,∑ k,pairs O k i j)=∑ k,∑ i,∑ j,pairs O k i j := by
    calc
      _ = ∑ i,∑ k,∑ j,pairs O k i j := by apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  have per (k : Fin n) : (∑ i,∑ j,pairs O k i j)=(LEMA.SchurSmall.row O k)^2-∑ i,mag (O k i)^2 := by
    have elem (i j : Fin n) : pairs O k i j=mag (O k i)*mag (O k j)-(if i=j then (mag (O k i))^2 else 0) := by
      by_cases e : i=j <;> simp [pairs,e,pow_two]
    simp [elem,LEMA.SchurSmall.row,pow_two,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
    exact Finset.sum_comm
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,order,per,Finset.sum_sub_distrib] at summed
  have tr := transpose_sum (gramDifference O)
  dsimp only [quad] at tr
  rw [tr] at summed
  exact summed

/-- Squared asymmetry of the profile of squared moduli. -/
def asymmetry (O : Sq n) := ∑ i,∑ j,(mag (O i j)-mag (O j i))^2

/-- Gap in the Cauchy–Schwarz inequality on the two punctured columns. -/
def defect (O : Sq n) (i j : Fin n) := if i=j then 0 else
  (LEMA.SchurSmall.col O i-mag (O j i))*(LEMA.SchurSmall.col O j-mag (O i j))-mag (off O i j)

def defects (O : Sq n) := ∑ i,∑ j,defect O i j

theorem defects_nonneg (O : Sq n) (hz : ∀ i,O i i=0) : 0≤defects O := by
  apply Finset.sum_nonneg;intro i _;apply Finset.sum_nonneg;intro j _
  by_cases e : i=j
  · simp [defect,e]
  · exact (show 0≤_ from by simpa [defect,e] using sub_nonneg.mpr (punctured_gram O hz i j e))

private theorem adj_row (O : Sq n) (i) : LEMA.SchurSmall.row Oᴴ i=LEMA.SchurSmall.col O i := by
  apply Finset.sum_congr rfl;intro k _;exact mag_conj _
private theorem adj_col (O : Sq n) (i) : LEMA.SchurSmall.col Oᴴ i=LEMA.SchurSmall.row O i := by
  apply Finset.sum_congr rfl;intro k _;exact mag_conj _

private theorem orient (O : Sq n) (hz : ∀ i,O i i=0) :
    2*(gramMass O+defects O)+asymmetry O=
    2*(total O)^2-4*(∑ i,LEMA.SchurSmall.col O i*LEMA.SchurSmall.row O i)+
      2*entryFourth O-2*∑ i,(LEMA.SchurSmall.col O i)^2 := by
  let c := LEMA.SchurSmall.col O
  let a := fun i j => mag (O i j)
  let b := fun i j => c i*c j-2*c i*a i j+(a i j)^2
  have pt (i j) : 2*(mag (off O i j)+defect O i j)+(a i j-a j i)^2=
      b i j+b j i-(if j=i then 2*(c i)^2 else 0) := by
    by_cases e : i=j
    · subst j;simp [off,defect,b,a,hz];ring
    · simp [defect,b,a,c,e,Ne.symm e];ring
  have row (i) : (∑ j,b i j)=c i*(∑ j,c j)-2*(c i*LEMA.SchurSmall.row O i)+∑ j,(a i j)^2 := by
    simp only [b,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    unfold LEMA.SchurSmall.row;dsimp only [a];ring
  have bs : (∑ i,∑ j,b i j)=(total O)^2-2*(∑ i,c i*LEMA.SchurSmall.row O i)+entryFourth O := by
    simp_rw [row]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum]
    dsimp only [total,c,entryFourth,a];ring
  have sw : (∑ i,∑ j,b j i)=∑ i,∑ j,b i j := Finset.sum_comm
  have eqn := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ =>
    Finset.sum_congr (s₁:=Finset.univ) rfl fun j _ => pt i j
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    if_true,← Finset.mul_sum,sw,bs] at eqn
  change 2*((∑ i,∑ j,mag (off O i j))+(∑ i,∑ j,defect O i j))+
    (∑ i,∑ j,(a i j-a j i)^2)=_
  dsimp only [c] at eqn
  linarith only [eqn]

/-- Both orientations retain the asymmetry and the punctured Gram deficits. -/
theorem gram_identity (O : Sq n) (hz : ∀ i,O i i=0) :
    mass O+defects O+defects Oᴴ+asymmetry O =
    2*(total O)^2-(LEMA.SchurSmall.rowEnergy O+LEMA.SchurSmall.rowEnergy Oᴴ)-4*(∑ i,LEMA.SchurSmall.col O i*LEMA.SchurSmall.row O i)+2*entryFourth O := by
  have a := orient O hz
  have b := orient Oᴴ (fun i => by simp [Matrix.conjTranspose_apply,hz])
  have rt : (∑ i,LEMA.SchurSmall.row O i)=total O := Finset.sum_comm
  have tot : total Oᴴ=total O := by simp only [total,adj_col];exact rt
  have fourth : entryFourth Oᴴ=entryFourth O := by
    change (∑ i,∑ j,mag (conj (O j i))^2)=∑ i,∑ j,mag (O i j)^2
    simp only [mag_conj];exact Finset.sum_comm
  have asym : asymmetry Oᴴ=asymmetry O := by
    change (∑ i,∑ j,(mag (conj (O j i))-mag (conj (O i j)))^2)=_
    simp only [mag_conj];exact Finset.sum_comm
  have prod : (∑ i,LEMA.SchurSmall.row O i*LEMA.SchurSmall.col O i)=∑ i,LEMA.SchurSmall.col O i*LEMA.SchurSmall.row O i := by
    simp only [mul_comm]
  simp only [tot,fourth,asym,adj_col,adj_row,prod] at b
  change gramMass O+gramMass Oᴴ+defects O+defects Oᴴ+asymmetry O=2*(total O)^2-
    ((∑ i,(LEMA.SchurSmall.row O i)^2)+(∑ i,(LEMA.SchurSmall.row Oᴴ i)^2))-4*_+2*entryFourth O
  simp only [adj_row]
  linarith only [a,b]

def puncture (O : Sq n) := defects O + defects Oᴴ + asymmetry O
def scatter (O : Sq n) := quad (gramDifference O) + quad (gramDifference Oᴴ)
def loss (O : Sq n) := ((n:ℝ)-2)*puncture O + (3/2)*scatter O

private theorem adj_zero (O : Sq n) (hz : ∀ i,O i i=0) : ∀ i,Oᴴ i i=0 :=
  fun i => by simp [Matrix.conjTranspose_apply,hz]

private theorem diff_nonneg (O : Sq n) (p k i j : Fin n) : 0≤gramDifference O p k i j := by
  unfold gramDifference
  split
  · exact mag_nonneg _
  · exact le_rfl

private theorem quad_nonneg (O : Sq n) : 0≤quad (gramDifference O) :=
  Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => diff_nonneg O p k i j

theorem scatter_nonneg (O : Sq n) : 0≤scatter O :=
  add_nonneg (quad_nonneg O) (quad_nonneg Oᴴ)

theorem puncture_nonneg (O : Sq n) (hz : ∀ i,O i i=0) : 0≤puncture O :=
  add_nonneg (add_nonneg (defects_nonneg O hz) (defects_nonneg Oᴴ (adj_zero O hz)))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem loss_nonneg (hn : 3≤n) (O : Sq n) (hz : ∀ i,O i i=0) : 0≤loss O := by
  have h : (3:ℝ)≤n := by exact_mod_cast hn
  exact add_nonneg (mul_nonneg (by linarith) (puncture_nonneg O hz))
    (mul_nonneg (by norm_num) (scatter_nonneg O))

theorem variance_nonneg (O : Sq n) : 0≤variance O :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem imbalance_zero (O : Sq n) (hb : Balanced O) : imbalance O=0 := by
  unfold Balanced at hb
  simp [imbalance,hb]

/-- Polynomial identity before centering. The two orientations count ordered pairs. -/
theorem quartic_identity (hn : 3≤n) (O : Sq n) (hz : ∀ i,O i i=0) :
    ((n:ℝ)+1)*mass O + 4*((n:ℝ)-2)*entryFourth O + loss O =
      2*((n:ℝ)-2)*((total O)^2 + imbalance O) := by
  have idn := gram_identity O hz
  have a := gram_concentration_exact hn O hz
  have b := gram_concentration_exact hn Oᴴ (adj_zero O hz)
  have tf : entryFourth Oᴴ=entryFourth O := by
    change (∑ i,∑ j,mag (conj (O j i))^2)=∑ i,∑ j,mag (O i j)^2
    simp only [mag_conj]; exact Finset.sum_comm
  rw [tf] at b
  have mm : imbalance O=LEMA.SchurSmall.rowEnergy O+LEMA.SchurSmall.rowEnergy Oᴴ-
      2*(∑ i,LEMA.SchurSmall.col O i*LEMA.SchurSmall.row O i) := by
    have cell (x y : ℝ) : (x-y)^2=x^2+y^2-2*(y*x) := by ring
    simp only [imbalance,cell,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      LEMA.SchurSmall.rowEnergy,adj_row]
  rw [mm]
  unfold loss puncture scatter
  unfold mass at idn ⊢
  have c := congrArg (fun x : ℝ => ((n:ℝ)-2)*x) idn
  dsimp only at c
  linarith only [c,a,b]

theorem variance_identity (hn : 3≤n) (O : Sq n) (hz : ∀ i,O i i=0) :
    variance O=entryFourth O-(total O)^2/((n:ℝ)*((n:ℝ)-1)) := by
  let u := total O/((n:ℝ)*((n:ℝ)-1))
  have pt (i j : Fin n) :
      (mag (O i j)-(if i=j then 0 else u))^2=
      (mag (O i j))^2-2*u*mag (O i j)+u^2-(if i=j then u^2 else 0) := by
    by_cases h : i=j
    · subst j
      simp [hz]
    rw [if_neg h,if_neg h]
    ring
  have tot : (∑ i,∑ j,mag (O i j))=total O := Finset.sum_comm
  change (∑ i,∑ j,(mag (O i j)-(if i=j then 0 else u))^2)=_
  simp only [pt,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,tot]
  unfold entryFourth
  dsimp only [u]
  have h : (3:ℝ)≤n := by exact_mod_cast hn
  have h0 : (n:ℝ)≠0 := by linarith
  have h1 : (n:ℝ)-1≠0 := by linarith
  field_simp
  ring

/-- Exact stability formula, also for unbalanced matrices. -/
theorem stability_identity (hn : 3≤n) (O : Sq n) (hz : ∀ i,O i i=0) :
    ((n:ℝ)+1)*(mass O + penalty n*variance O - leading n*(total O)^2) + loss O =
      2*((n:ℝ)-2)*imbalance O := by
  have h : (3:ℝ)≤n := by exact_mod_cast hn
  have h0 : (n:ℝ)≠0 := by linarith
  have h1 : (n:ℝ)-1≠0 := by linarith
  have hp : (n:ℝ)+1≠0 := by linarith
  rw [variance_identity hn O hz]
  calc
    _ = ((n:ℝ)+1)*mass O + 4*((n:ℝ)-2)*entryFourth O + loss O -
        2*((n:ℝ)-2)*(total O)^2 := by
      unfold penalty leading
      field_simp
      ring
    _ = _ := by linarith only [quartic_identity hn O hz]

theorem with_imbalance (hn : 3≤n) (O : Sq n) (hz : ∀ i,O i i=0) :
    mass O + penalty n*variance O ≤
    leading n*(total O)^2 + 2*((n:ℝ)-2)*imbalance O/((n:ℝ)+1) := by
  rw [add_comm (leading n*(total O)^2), ← sub_le_iff_le_add, le_div_iff₀ (by positivity : 0<(n:ℝ)+1)]
  linarith only [stability_identity hn O hz,loss_nonneg hn O hz]

theorem gram_stability (hn : 3≤n) (O : Sq n) (hz : ∀ i,O i i=0) (hb : Balanced O) :
    mass O + penalty n*variance O ≤ leading n*(total O)^2 := by
  simpa only [imbalance_zero O hb,mul_zero,zero_div,add_zero] using with_imbalance hn O hz

theorem equality_iff (hn : 3≤n) (O : Sq n) (hz : ∀ i,O i i=0) (hb : Balanced O) :
    mass O + penalty n*variance O = leading n*(total O)^2 ↔
      puncture O=0 ∧ scatter O=0 := by
  have h : (3:ℝ)≤n := by exact_mod_cast hn
  have eqn := stability_identity hn O hz
  rw [imbalance_zero O hb,mul_zero] at eqn
  unfold loss at eqn
  constructor
  · intro hit
    rw [hit,sub_self,mul_zero,zero_add] at eqn
    have a := mul_nonneg (by linarith : 0≤(n:ℝ)-2) (puncture_nonneg O hz)
    have b := scatter_nonneg O
    have z : ((n:ℝ)-2)*puncture O=0 := by linarith only [eqn,a,b]
    exact ⟨(mul_eq_zero.mp z).resolve_left (by linarith),by linarith only [eqn,z]⟩
  · rintro ⟨a,b⟩
    rw [a,b,mul_zero,mul_zero,add_zero,add_zero] at eqn
    exact sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_left (by linarith))

theorem leading_equality_iff (hn : 3≤n) (O : Sq n) (hz : ∀ i,O i i=0) (hb : Balanced O) :
    mass O = leading n*(total O)^2 ↔ variance O=0 ∧ puncture O=0 ∧ scatter O=0 := by
  have h : (3:ℝ)≤n := by exact_mod_cast hn
  have hp : 0<penalty n := by unfold penalty; exact div_pos (by linarith) (by positivity)
  constructor
  · intro hit
    have small : penalty n*variance O ≤ 0 := by linarith only [gram_stability hn O hz hb,hit]
    have z := le_antisymm small (mul_nonneg hp.le (variance_nonneg O))
    exact ⟨(mul_eq_zero.mp z).resolve_left hp.ne', (equality_iff hn O hz hb).mp
      (by rw [z,add_zero,hit])⟩
  · rintro ⟨v,a,b⟩
    have e := (equality_iff hn O hz hb).mpr ⟨a,b⟩
    rwa [v,mul_zero,add_zero] at e

theorem order_eleven (O : Sq 11) (hz : ∀ i,O i i=0) (hb : Balanced O) :
    mass O + 3*variance O ≤ (81/55)*(total O)^2 := by
  have a : penalty 11=3 := by norm_num [penalty]
  have b : leading 11=81/55 := by norm_num [leading]
  simpa only [a,b] using gram_stability (by decide : 3≤11) O hz hb

/-! Two extremizers with different supports. -/

def flat (n : ℕ) : Sq n := fun i j => if i=j then 0 else 1

private theorem flat_adj (n : ℕ) : (flat n)ᴴ=flat n := by
  apply Matrix.ext
  intro i j
  by_cases h : i=j
  · subst j; simp [Matrix.conjTranspose_apply,flat]
  · simp [Matrix.conjTranspose_apply,flat,h,Ne.symm h]

private theorem balanced_of_adj (O : Sq n) (ha : Oᴴ=O) : Balanced O := by
  intro i
  have v := adj_row O i
  rwa [ha] at v

private theorem flat_total (n : ℕ) : total (flat n)=(n:ℝ)*((n:ℝ)-1) := by
  have val (i j : Fin n) : mag (flat n i j)=1-(if i=j then 1 else 0) := by
    by_cases h : i=j <;> simp [flat,h,mag]
  simp [total,LEMA.SchurSmall.col,val,Finset.sum_sub_distrib]
  ring

private theorem flat_off (i j : Fin n) (ij : i≠j) : off (flat n) i j=(n:ℂ)-2 := by
  have prod (k : Fin n) : conj (flat n k i)*flat n k j=
      (1:ℂ)-(if k=i then 1 else 0)-(if k=j then 1 else 0) := by
    by_cases ki : k=i
    · subst k; simp [flat,ij]
    by_cases kj : k=j
    · subst k; simp [flat,Ne.symm ij]
    simp [flat,ki,kj]
  rw [off,if_neg ij]
  change (∑ k,conj (flat n k i)*flat n k j)=_
  simp only [prod,Finset.sum_sub_distrib]
  simp
  ring

private theorem flat_mass (n : ℕ) : mass (flat n)=2*(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)^2 := by
  have m (i j : Fin n) : mag (off (flat n) i j)=
      ((n:ℝ)-2)^2 - (if i=j then ((n:ℝ)-2)^2 else 0) := by
    by_cases ij : i=j
    · subst j; simp [off]
    · rw [flat_off i j ij,if_neg ij]
      norm_num [mag]
  unfold mass
  rw [flat_adj]
  unfold gramMass
  simp only [m,Finset.sum_sub_distrib]
  simp
  ring

theorem flat_witness (hn : 3≤n) :
    (∀ i,flat n i i=0) ∧ Balanced (flat n) ∧ 0<total (flat n) ∧
    variance (flat n)=0 ∧ mass (flat n)=leading n*(total (flat n))^2 := by
  have h : (3:ℝ)≤n := by exact_mod_cast hn
  have h0 : (n:ℝ)≠0 := by linarith
  have h1 : (n:ℝ)-1≠0 := by linarith
  have ht : 0<(n:ℝ)*((n:ℝ)-1) := mul_pos (by linarith) (by linarith)
  refine ⟨by intro i; simp [flat],balanced_of_adj _ (flat_adj n),by rwa [flat_total],?_,?_⟩
  · unfold variance
    rw [flat_total,div_self ht.ne']
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases e : i=j <;> simp [flat,mag,e]
  · rw [flat_total,flat_mass]
    unfold leading
    field_simp

def edge (p q : Fin n) : Sq n := fun i j =>
  if (i=p ∧ j=q) ∨ (i=q ∧ j=p) then 1 else 0

private theorem edge_adj (p q : Fin n) : (edge p q)ᴴ=edge p q := by
  apply Matrix.ext
  intro i j
  have e : (j=p ∧ i=q ∨ j=q ∧ i=p) ↔ (i=p ∧ j=q ∨ i=q ∧ j=p) := by tauto
  simp [Matrix.conjTranspose_apply,edge,e]

private theorem edge_zero (p q : Fin n) (pq : p≠q) : ∀ i,edge p q i i=0 := by
  intro i
  have no : ¬ (i=p ∧ i=q ∨ i=q ∧ i=p) := by grind
  simp [edge,no]

private theorem edge_off (p q : Fin n) (pq : p≠q) (i j : Fin n) : off (edge p q) i j=0 := by
  by_cases ij : i=j
  · simp [off,ij]
  rw [off,if_neg ij]
  change (∑ k,conj (edge p q k i)*edge p q k j)=0
  apply Finset.sum_eq_zero
  intro k _
  by_cases kp : k=p
  · subst k
    by_cases iq : i=q
    · subst i; simp [edge,pq,Ne.symm ij]
    · simp [edge,pq,iq]
  by_cases kq : k=q
  · subst k
    by_cases ip : i=p
    · subst i; simp [edge,Ne.symm pq,Ne.symm ij]
    · simp [edge,Ne.symm pq,ip]
  simp [edge,kp,kq]

private theorem edge_moments (p q : Fin n) (pq : p≠q) :
    total (edge p q)=2 ∧ entryFourth (edge p q)=2 := by
  have a (i j : Fin n) : mag (edge p q i j)=
      (if j=q then (if i=p then 1 else 0) else 0)+
      (if j=p then (if i=q then 1 else 0) else 0) := by
    by_cases jp : j=p
    · subst j; by_cases iq : i=q <;> simp [edge,pq,iq,mag]
    by_cases jq : j=q
    · subst j; by_cases ip : i=p <;> simp [edge,Ne.symm pq,ip,mag]
    simp [edge,jp,jq]
  have b (i j : Fin n) : mag (edge p q i j)^2=mag (edge p q i j) := by
    unfold edge
    split <;> simp [mag]
  have t : total (edge p q)=2 := by
    simp [total,LEMA.SchurSmall.col,a,Finset.sum_add_distrib,Finset.sum_ite_irrel]
    norm_num
  refine ⟨t,?_⟩
  unfold entryFourth
  simp_rw [b]
  rw [Finset.sum_comm]
  exact t

theorem edge_witness (hn : 3≤n) (p q : Fin n) (pq : p≠q) :
    (∀ i,edge p q i i=0) ∧ Balanced (edge p q) ∧ total (edge p q)=2 ∧
    mass (edge p q)=0 ∧ 0<variance (edge p q) ∧
    penalty n*variance (edge p q)=leading n*(total (edge p q))^2 := by
  have h : (3:ℝ)≤n := by exact_mod_cast hn
  have h0 : 0<(n:ℝ) := by linarith
  have h1 : 0<(n:ℝ)-1 := by linarith
  have hp : 0<(n:ℝ)+1 := by linarith
  have hz := edge_zero p q pq
  obtain ⟨t,f⟩ := edge_moments p q pq
  refine ⟨hz,balanced_of_adj _ (edge_adj p q),t,?_,?_,?_⟩
  · unfold mass
    rw [edge_adj]
    simp [gramMass,edge_off p q pq]
  · rw [variance_identity hn _ hz,t,f,sub_pos,div_lt_iff₀ (mul_pos h0 h1)]
    nlinarith only [h,sq_nonneg ((n:ℝ)-3)]
  · rw [variance_identity hn _ hz,t,f]
    unfold penalty leading
    field_simp
    ring

/-- Even allowing any coefficient B on the variance cannot lower the leading constant. -/
theorem leading_optimal (hn : 3≤n) (K B : ℝ)
    (bound : ∀ O : Sq n, (∀ i,O i i=0) → Balanced O →
      mass O+B*variance O≤K*(total O)^2) : leading n≤K := by
  obtain ⟨hz,hb,ht,hv,hm⟩ := flat_witness hn
  have h := bound _ hz hb
  rw [hm,hv,mul_zero,add_zero] at h
  exact le_of_mul_le_mul_right h (pow_pos ht 2)

/-- With optimal leading constant, the coefficient on variance cannot be increased. -/
theorem penalty_optimal (hn : 3≤n) (B : ℝ)
    (bound : ∀ O : Sq n, (∀ i,O i i=0) → Balanced O →
      mass O+B*variance O≤leading n*(total O)^2) : B≤penalty n := by
  let p : Fin n := ⟨0,by omega⟩
  let q : Fin n := ⟨1,by omega⟩
  have pq : p≠q := by simp [p,q]
  obtain ⟨hz,hb,_,hm,hv,he⟩ := edge_witness hn p q pq
  have h := bound _ hz hb
  rw [hm,zero_add,← he] at h
  exact le_of_mul_le_mul_right h hv

/-! Equality in local coordinates. Disjoint minors are indexed by four distinct indices. -/

private theorem wedge (a b c d : ℂ) :
    mag (a*d-b*c)=mag a*mag d+mag b*mag c-2*((conj a*c)*conj (conj b*d)).re := by
  simp [mag,Complex.mul_re,Complex.mul_im];ring

/-- The complex Lagrange identity counts both orders of the row pair. -/
theorem sum_minors (x y : Fin n → ℂ) :
    (∑ k,∑ l,mag (x k*y l-x l*y k))=
    2*((∑ k,mag (x k))*(∑ k,mag (y k))-mag (∑ k,conj (x k)*y k)) := by
  let z := fun k => conj (x k)*y k
  have ct : (∑ k,∑ l,(z k*conj (z l)).re)=mag (∑ k,z k) := by
    simp only [← Complex.re_sum,← Finset.mul_sum,← Finset.sum_mul,← map_sum]
    simp [mag,Complex.mul_re];ring
  have s1 : (∑ k,∑ l,mag (x k)*mag (y l))=(∑ k,mag (x k))*(∑ k,mag (y k)) := by
    simp only [← Finset.mul_sum,← Finset.sum_mul]
  have s2 : (∑ k,∑ l,mag (x l)*mag (y k))=(∑ k,mag (x k))*(∑ k,mag (y k)) := by rw [Finset.sum_comm];exact s1
  simp only [wedge,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [s1,s2]
  simp only [← Finset.mul_sum]
  change ((∑ k,mag (x k))*(∑ k,mag (y k)))+((∑ k,mag (x k))*(∑ k,mag (y k)))-
    2*(∑ k,∑ l,(z k*conj (z l)).re)=_
  rw [ct];dsimp only [z];ring

private def omitEntry (O : Sq n) (i j k : Fin n) := if k=j then (0:ℂ) else O k i
private theorem omit_mass (O : Sq n) (i j : Fin n) :
    (∑ k,mag (omitEntry O i j k))=LEMA.SchurSmall.col O i-mag (O j i) := by
  have e (k) : mag (omitEntry O i j k)=mag (O k i)-(if k=j then mag (O j i) else 0) := by
    by_cases h : k=j <;> simp [omitEntry,h]
  simp [e,LEMA.SchurSmall.col,Finset.sum_sub_distrib]

/-- Each punctured Gram deficit is half the sum of squared disjoint exterior minors.
When the row indices coincide the determinant vanishes automatically. -/
theorem defect_minors (O : Sq n) (hz : ∀ i,O i i=0) (i j : Fin n) (ij : i≠j) :
    2*defect O i j=∑ k,∑ l, if k=i ∨ k=j ∨ l=i ∨ l=j then 0 else
      mag (O k i*O l j-O l i*O k j) := by
  let x := omitEntry O i j
  let y := omitEntry O j i
  have prod (k) : conj (x k)*y k=conj (O k i)*O k j := by
    by_cases a : k=i
    · subst k;simp [x,y,omitEntry,hz]
    · by_cases b : k=j
      · subst k;simp [x,y,omitEntry,hz]
      · simp [x,y,omitEntry,a,b]
  have gram : (∑ k,conj (x k)*y k)=off O i j := by
    simp only [prod,off,if_neg ij,Matrix.mul_apply,Matrix.conjTranspose_apply]
    rfl
  have cell (k l) : mag (x k*y l-x l*y k)=
      (if k=i ∨ k=j ∨ l=i ∨ l=j then 0 else mag (O k i*O l j-O l i*O k j)) := by
    by_cases a : k=i
    · subst k;simp [x,y,omitEntry,hz,ij]
    by_cases b : k=j
    · subst k;simp [x,y,omitEntry,hz,Ne.symm ij]
    by_cases c : l=i
    · subst l;simp [x,y,omitEntry,hz,ij]
    by_cases d : l=j
    · subst l;simp [x,y,omitEntry,hz,Ne.symm ij]
    simp [x,y,omitEntry,a,b,c,d]
  have q := sum_minors x y
  rw [gram] at q
  simp only [cell,x,y,omit_mass] at q
  simpa only [defect,if_neg ij] using q.symm

def SymmetricEnergy (O : Sq n) : Prop := ∀ i j, mag (O i j)=mag (O j i)

def MinorsVanish (O : Sq n) : Prop :=
  ∀ p k i j, good p k i j → O p i*O k j=O k i*O p j

def ParallelProducts (O : Sq n) : Prop :=
  ∀ p k i j, good p k i j → conj (O p i)*O p j=conj (O k i)*O k j

def Uniform (O : Sq n) : Prop :=
  ∃ t : ℝ, ∀ i j, i≠j → mag (O i j)=t

def SinglePair (O : Sq n) : Prop :=
  ∀ a b c d, O a b≠0 → O c d≠0 → (a=c ∧ b=d) ∨ (a=d ∧ b=c)

private theorem mag_vanish (z : ℂ) : mag z=0 ↔ z=0 := by
  have E : mag z=‖z‖^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; unfold mag; ring
  rw [E,sq_eq_zero_iff,norm_eq_zero]

private theorem sum_zero (f : Fin n → ℝ) (hf : ∀ i,0≤f i) :
    (∑ i,f i)=0 ↔ ∀ i,f i=0 := by
  constructor
  · intro h i
    exact le_antisymm ((Finset.single_le_sum (f:=f) (fun k _ => hf k) (Finset.mem_univ i)).trans h.le) (hf i)
  · intro h; exact Finset.sum_eq_zero fun i _ => h i

private theorem double_zero (f : Fin n → Fin n → ℝ) (hf : ∀ i j,0≤f i j) :
    (∑ i,∑ j,f i j)=0 ↔ ∀ i j,f i j=0 := by
  rw [sum_zero _ (fun i => Finset.sum_nonneg fun j _ => hf i j)]
  exact forall_congr' fun i => sum_zero _ (hf i)

private theorem defect_nonneg (O : Sq n) (hz : ∀ i,O i i=0) (i j : Fin n) : 0≤defect O i j := by
  by_cases ij : i=j
  · simp [defect,ij]
  simpa [defect,ij] using sub_nonneg.mpr (punctured_gram O hz i j ij)

theorem defects_iff (O : Sq n) (hz : ∀ i,O i i=0) : defects O=0 ↔ MinorsVanish O := by
  unfold defects
  rw [double_zero _ (defect_nonneg O hz)]
  constructor
  · intro h p k i j ok
    obtain ⟨_,ij,pi,pj,ki,kj⟩ := ok
    have d := (defect_minors O hz i j ij).symm
    rw [h i j,mul_zero] at d
    have v := (double_zero (fun r s => if r=i ∨ r=j ∨ s=i ∨ s=j then 0 else
        mag (O r i*O s j-O s i*O r j)) (by intros; dsimp only; split; exact le_rfl; exact mag_nonneg _)).mp d p k
    simpa [pi,pj,ki,kj,mag_vanish,sub_eq_zero] using v
  · intro h i j
    by_cases ij : i=j
    · simp [defect,ij]
    have d := defect_minors O hz i j ij
    have z : 2*defect O i j=0 := by
      rw [d]
      apply Finset.sum_eq_zero; intro p _
      apply Finset.sum_eq_zero; intro k _
      split
      · rfl
      · rename_i ok
        by_cases pk : p=k
        · subst k; simp
        · rw [h p k i j (by unfold good; grind),sub_self,mag_zero]
    linarith

private theorem minors_adj (O : Sq n) (h : MinorsVanish O) : MinorsVanish Oᴴ := by
  intro p k i j ok
  have m := h i j p k (by unfold good at ok ⊢; grind)
  have e := congrArg (fun z : ℂ => conj z) m
  change conj (O i p)*conj (O j k)=conj (O i k)*conj (O j p)
  simpa only [map_mul,mul_comm] using e

private theorem zero_two {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    a+b=0 ↔ a=0 ∧ b=0 := by
  constructor
  · intro e; constructor <;> linarith
  · rintro ⟨rfl,rfl⟩; ring

theorem puncture_iff (O : Sq n) (hz : ∀ i,O i i=0) :
    puncture O=0 ↔ SymmetricEnergy O ∧ MinorsVanish O := by
  have a : 0≤asymmetry O := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : asymmetry O=0 ↔ SymmetricEnergy O := by
    unfold asymmetry SymmetricEnergy
    rw [double_zero _ (fun _ _ => sq_nonneg _)]
    simp only [sq_eq_zero_iff,sub_eq_zero]
  have u := defects_nonneg O hz
  have v := defects_nonneg Oᴴ (adj_zero O hz)
  rw [puncture,zero_two (add_nonneg u v) a,zero_two u v,e,
    defects_iff O hz,defects_iff Oᴴ (adj_zero O hz)]
  exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,minors_adj O h.2⟩,h.1⟩⟩

private theorem quad_iff (O : Sq n) : quad (gramDifference O)=0 ↔ ParallelProducts O := by
  unfold quad
  rw [double_zero _ (fun p k => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => diff_nonneg O p k i j)]
  constructor
  · intro h p k i j ok
    have v := (double_zero _ (diff_nonneg O p k)).mp (h p k) i j
    rw [gramDifference,if_pos ok,mag_vanish,sub_eq_zero] at v
    exact v
  · intro h p k
    apply (double_zero _ (diff_nonneg O p k)).mpr
    intro i j
    unfold gramDifference
    split
    · rename_i ok; rw [h p k i j ok,sub_self,mag_zero]
    · rfl

theorem local_equality_iff (hn : 3≤n) (O : Sq n) (hz : ∀ i,O i i=0) (hb : Balanced O) :
    mass O + penalty n*variance O = leading n*(total O)^2 ↔
      (SymmetricEnergy O ∧ MinorsVanish O) ∧ (ParallelProducts O ∧ ParallelProducts Oᴴ) := by
  rw [equality_iff hn O hz hb,puncture_iff O hz,scatter,
    zero_two (quad_nonneg O) (quad_nonneg Oᴴ),quad_iff,quad_iff]

/-- At order three there are no disjoint rectangles. -/
theorem equality_three (O : Sq 3) (hz : ∀ i,O i i=0) (hb : Balanced O) :
    mass O + penalty 3*variance O = leading 3*(total O)^2 ↔ SymmetricEnergy O := by
  have none (a b c d : Fin 3) : ¬good a b c d := by
    unfold good
    omega
  rw [local_equality_iff (by decide : 3≤3) O hz hb]
  simp [MinorsVanish,ParallelProducts,none]

private theorem conj_self_mag (z : ℂ) : conj z*z=(mag z : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    simp [Complex.mul_re,mag]
    ring
  · rw [Complex.ofReal_im]
    simp [Complex.mul_im]
    ring

private theorem symm_ne {O : Sq n} (hs : SymmetricEnergy O) {a b : Fin n} (h : O a b≠0) :
    O b a≠0 := by
  intro z
  apply h
  apply (mag_vanish _).mp
  rw [hs a b,z,mag_zero]

private theorem uniform_adj {O : Sq n} (hu : Uniform O) : Uniform Oᴴ := by
  obtain ⟨t,h⟩ := hu
  refine ⟨t,fun i j ij => ?_⟩
  change mag (conj (O j i))=t
  rw [mag_conj,h j i (Ne.symm ij)]

private theorem uniform_symm {O : Sq n} (hu : Uniform O) : SymmetricEnergy O := by
  obtain ⟨t,h⟩ := hu
  intro i j
  by_cases ij : i=j
  · subst j; rfl
  rw [h i j ij,h j i (Ne.symm ij)]

private theorem uniform_parallel {O : Sq n} (hu : Uniform O) (hm : MinorsVanish O) :
    ParallelProducts O := by
  obtain ⟨t,h⟩ := hu
  intro p k i j ok
  have m := hm p k i j ok
  obtain ⟨_,_,pi,_,ki,_⟩ := ok
  by_cases x : O p i=0
  · have y : O k i=0 := (mag_vanish _).mp (by rw [h k i ki,← h p i pi,x,mag_zero])
    simp [x,y]
  apply mul_left_cancel₀ x
  calc
    _ = conj (O p i)*O p i*O p j := by ring
    _ = conj (O k i)*O k i*O p j := by rw [conj_self_mag,conj_self_mag,h p i pi,h k i ki]
    _ = conj (O k i)*(O p i*O k j) := by rw [m]; ring
    _ = _ := by ring

private theorem single_adj {O : Sq n} (he : SinglePair O) : SinglePair Oᴴ := by
  intro a b c d x y
  have u : O b a≠0 := by intro e; exact x (by simp [Matrix.conjTranspose_apply,e])
  have v : O d c≠0 := by intro e; exact y (by simp [Matrix.conjTranspose_apply,e])
  rcases he b a d c u v with h | h <;> grind

private theorem single_parallel {O : Sq n} (he : SinglePair O) : ParallelProducts O := by
  have z (p i j : Fin n) (ij : i≠j) : conj (O p i)*O p j=0 := by
    by_cases h : O p i=0
    · simp [h]
    have w : O p j=0 := by
      by_contra v
      rcases he p i p j h v with e | e <;> grind
    rw [w,mul_zero]
  intro p k i j ok
  rw [z p i j ok.2.1,z k i j ok.2.1]

private theorem single_minors {O : Sq n} (he : SinglePair O) : MinorsVanish O := by
  have z (p k i j : Fin n) (ok : good p k i j) : O p i*O k j=0 := by
    by_cases h : O p i=0
    · rw [h,zero_mul]
    have w : O k j=0 := by
      by_contra v
      unfold good at ok
      rcases he p i k j h v with e | e <;> grind
    rw [w,mul_zero]
  intro p k i j ok
  rw [z p k i j ok,z k p i j (by unfold good at ok ⊢; grind)]

private theorem spare (hn : 4≤n) (a b c : Fin n) : ∃ d : Fin n, d≠a ∧ d≠b ∧ d≠c := by
  by_contra h
  have sub : (Finset.univ : Finset (Fin n)) ⊆ {a,b,c} := by
    intro i _
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_contra v
    exact h ⟨i,by tauto⟩
  have small := Finset.card_le_card sub
  have big : ({a,b,c} : Finset (Fin n)).card≤3 := by
    calc
      _ ≤ ({b,c} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({c} : Finset (Fin n)).card + 1)+1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  simp only [Finset.card_univ,Fintype.card_fin] at small
  omega

private theorem other_row {O : Sq n} (hg : ParallelProducts O) (a d b c : Fin n)
    (ok : good a d b c) (x : O a b≠0) (y : O a c≠0) : O d b≠0 ∧ O d c≠0 := by
  have h := mul_ne_zero (show conj (O a b)≠0 by simpa using x) y
  rw [hg a d b c ok] at h
  constructor
  · intro v; apply h; simp [v]
  · intro v; apply h; simp [v]

private theorem full_of_fork (hn : 4≤n) {O : Sq n} (hz : ∀ i,O i i=0)
    (hs : SymmetricEnergy O) (hm : MinorsVanish O) (hg : ParallelProducts O)
    (a b c : Fin n) (bc : b≠c) (x : O a b≠0) (y : O a c≠0) :
    ∀ i j, i≠j → O i j≠0 := by
  have ab : a≠b := by intro e; subst b; exact x (hz a)
  have ac : a≠c := by intro e; subst c; exact y (hz a)
  have line (d : Fin n) (da : d≠a) : O a d≠0 := by
    by_cases db : d=b
    · rwa [db]
    by_cases dc : d=c
    · rwa [dc]
    have dc' := (other_row hg a d b c (by unfold good; grind) x y).2
    have u := mul_ne_zero x (symm_ne hs dc')
    rw [hm a c b d (by unfold good; grind)] at u
    intro e; apply u; rw [e,mul_zero]
  intro i j ij
  by_cases ia : i=a
  · subst i; exact line j (Ne.symm ij)
  by_cases ja : j=a
  · subst j; exact symm_ne hs (line i ia)
  obtain ⟨d,da,di,dj⟩ := spare hn a i j
  exact (other_row hg a i j d (by unfold good; grind) (line j ja) (line d da)).1

private theorem uniform_of_full (hn : 4≤n) {O : Sq n} (hs : SymmetricEnergy O)
    (hm : MinorsVanish O) (hg : ParallelProducts O)
    (full : ∀ i j, i≠j → O i j≠0) : Uniform O := by
  have col_eq (p k i : Fin n) (pi : p≠i) (ki : k≠i) : mag (O p i)=mag (O k i) := by
    by_cases pk : p=k
    · subst k; rfl
    obtain ⟨j,jp,jk,ji⟩ := spare hn p k i
    have ok : good p k i j := by unfold good; grind
    have v : (mag (O p i):ℂ)=(mag (O k i):ℂ) := by
      apply mul_right_cancel₀ (full p j (Ne.symm jp))
      calc
        _ = O p i*(conj (O p i)*O p j) := by rw [← conj_self_mag]; ring
        _ = conj (O k i)*(O p i*O k j) := by rw [hg p k i j ok]; ring
        _ = _ := by rw [hm p k i j ok,← conj_self_mag]; ring
    exact Complex.ofReal_injective v
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have ba : b≠a := by simp [a,b]
  refine ⟨mag (O b a),fun i j ij => ?_⟩
  by_cases ja : j=a
  · subst j; exact col_eq i b a ij ba
  rw [col_eq i a j ij (Ne.symm ja),hs a j,col_eq j b a ja ba]

private theorem single_of_no_fork {O : Sq n} (hz : ∀ i,O i i=0)
    (hs : SymmetricEnergy O) (hm : MinorsVanish O)
    (single : ∀ a b c, O a b≠0 → O a c≠0 → b=c) : SinglePair O := by
  intro a b c d x y
  have ab : a≠b := by intro e; subst b; exact x (hz a)
  have cd : c≠d := by intro e; subst d; exact y (hz c)
  by_cases ac : a=c
  · subst c; exact Or.inl ⟨rfl,single a b d x y⟩
  by_cases ad : a=d
  · subst d; exact Or.inr ⟨rfl,single a b c x (symm_ne hs y)⟩
  by_cases bc : b=c
  · subst c; exact Or.inr ⟨single b a d (symm_ne hs x) y,rfl⟩
  by_cases bd : b=d
  · subst d; exact Or.inl ⟨single b a c (symm_ne hs x) (symm_ne hs y),rfl⟩
  have h := mul_ne_zero x y
  rw [hm a c b d (by unfold good; grind)] at h
  have e : O a d≠0 := by intro e; apply h; rw [e,mul_zero]
  exact (bd (single a b d x e)).elim

/-- At n ≥ 4, equality means one unordered pair (possibly empty), or
constant exterior modulus with all disjoint minors zero. -/
theorem classify_equality (hn : 4≤n) (O : Sq n) (hz : ∀ i,O i i=0) (hb : Balanced O) :
    mass O + penalty n*variance O = leading n*(total O)^2 ↔
      (SymmetricEnergy O ∧ SinglePair O) ∨ (Uniform O ∧ MinorsVanish O) := by
  rw [local_equality_iff (by omega : 3≤n) O hz hb]
  constructor
  · rintro ⟨⟨hs,hm⟩,hg,_⟩
    by_cases s : ∀ a b c, O a b≠0 → O a c≠0 → b=c
    · exact Or.inl ⟨hs,single_of_no_fork hz hs hm s⟩
    have fork : ∃ a b c, O a b≠0 ∧ O a c≠0 ∧ b≠c := by
      by_contra v
      apply s; intro a b c x y; by_contra bc; exact v ⟨a,b,c,x,y,bc⟩
    obtain ⟨a,b,c,x,y,bc⟩ := fork
    exact Or.inr ⟨uniform_of_full hn hs hm hg (full_of_fork hn hz hs hm hg a b c bc x y),hm⟩
  · rintro (⟨hs,he⟩ | ⟨hu,hm⟩)
    · exact ⟨⟨hs,single_minors he⟩,single_parallel he,single_parallel (single_adj he)⟩
    · exact ⟨⟨uniform_symm hu,hm⟩,uniform_parallel hu hm,
        uniform_parallel (uniform_adj hu) (minors_adj O hm)⟩

theorem variance_zero_iff (hn : 3≤n) (O : Sq n) (hz : ∀ i,O i i=0) :
    variance O=0 ↔ Uniform O := by
  unfold variance
  rw [double_zero _ (fun _ _ => sq_nonneg _)]
  constructor
  · intro h
    refine ⟨total O / ((n:ℝ)*((n:ℝ)-1)),fun i j ij => ?_⟩
    have e := h i j
    rw [if_neg ij,sq_eq_zero_iff,sub_eq_zero] at e
    exact e
  · rintro ⟨t,h⟩
    have val (i j : Fin n) : mag (O i j)=t-(if i=j then t else 0) := by
      by_cases ij : i=j
      · subst j; simp [hz]
      rw [h i j ij,if_neg ij,sub_zero]
    have tot : total O=t*((n:ℝ)*((n:ℝ)-1)) := by
      simp [total,LEMA.SchurSmall.col,val,Finset.sum_sub_distrib]
      ring
    have h3 : (3:ℝ)≤n := by exact_mod_cast hn
    have ht : (n:ℝ)*((n:ℝ)-1)≠0 := (mul_pos (by linarith : 0<(n:ℝ)) (by linarith : 0<(n:ℝ)-1)).ne'
    intro i j
    by_cases ij : i=j
    · subst j; simp [hz]
    rw [h i j ij,if_neg ij,tot,mul_div_cancel_right₀ _ ht,sub_self]
    norm_num

/-- The unpenalized maximum requires uniform squared moduli, even in dimension three. -/
theorem classify_leading (hn : 3≤n) (O : Sq n) (hz : ∀ i,O i i=0) (hb : Balanced O) :
    mass O = leading n*(total O)^2 ↔ Uniform O ∧ MinorsVanish O := by
  rw [leading_equality_iff hn O hz hb,variance_zero_iff hn O hz,puncture_iff O hz,
    scatter,zero_two (quad_nonneg O) (quad_nonneg Oᴴ),quad_iff,quad_iff]
  constructor
  · exact fun h => ⟨h.1,h.2.1.2⟩
  · rintro ⟨hu,hm⟩
    exact ⟨hu,⟨uniform_symm hu,hm⟩,uniform_parallel hu hm,
      uniform_parallel (uniform_adj hu) (minors_adj O hm)⟩

end LEMA.Schur.SchattenFour.Reflection.Exterior.GramGeneral
