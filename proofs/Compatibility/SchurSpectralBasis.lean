import Compatibility.SchurSpectralCartesian

open Matrix
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LEMA.SchurSmall.DualPaths.Eleven
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection
open LEMA.Schur.SchattenFour.Reflection.Exterior.HollowSupport (total)
set_option maxHeartbeats 1800000


/-- A unitary eigenbasis, with a distinguished eigenvalue of maximum modulus. -/
structure BasisData (H : Mat) where
  U : Mat
  r : Idx → ℝ
  k : Idx
  unit : Uᴴ*U=1
  inv : U*Uᴴ=1
  diag : H=U*diagR r*Uᴴ
  largest : ∀ i,(r i)^2≤(r k)^2

variable {H : Mat}

def basisFor (H : Mat) (h : Hᴴ=H) : BasisData H := by
  have hh : H.IsHermitian := h
  let r := hh.eigenvalues
  have m := Finset.exists_max_image (Finset.univ : Finset Idx) (fun i => (r i)^2) Finset.univ_nonempty
  exact ⟨hh.eigenvectorUnitary,r,Classical.choose m,Unitary.coe_star_mul_self _,
    Unitary.coe_mul_star_self _,hh.spectral_theorem,
    fun i => (Classical.choose_spec m).2 i (Finset.mem_univ _)⟩

namespace BasisData
variable (d : BasisData H)

def idx (j : Fin 10) : Idx := Equiv.swap (0:Idx) d.k j.succ
def lead := d.r d.k
def tail (j : Fin 10) := d.r (d.idx j)
def weight (i : Idx) := mag (d.U i d.k)

theorem split_sum (f : Idx → ℝ) :
    (∑ i,f i)=f d.k+∑ j,f (d.idx j) := by
  rw [← Equiv.sum_comp (Equiv.swap (0:Idx) d.k) f,Fin.sum_univ_succ]
  simp only [idx,Equiv.swap_apply_left]

theorem nonlead (i : Idx) (h : i≠d.k) : ∃ j : Fin 10,d.idx j=i := by
  let P := Equiv.swap (0:Idx) d.k
  obtain ⟨v,hv⟩ := P.surjective i
  have zero : P 0=d.k := Equiv.swap_apply_left _ _
  refine Fin.cases (motive:=fun u : Fin 11 => P u=i → ∃ j : Fin 10,d.idx j=i)
    (fun e => False.elim (h (e.symm.trans zero))) (fun j e => ⟨j,e⟩) v hv

theorem col_one (i : Idx) : col d.U i=1 := by
  have h := gd d.U i
  rw [d.unit,Matrix.one_apply_eq] at h
  exact_mod_cast h.symm

theorem row_one (i : Idx) : row d.U i=1 := by
  have h := gd d.Uᴴ i
  rw [Matrix.conjTranspose_conjTranspose,d.inv,Matrix.one_apply_eq,adj_c] at h
  exact_mod_cast h.symm

theorem average_entry (z : Idx → ℝ) (i : Idx) :
    (d.U*diagR z*d.Uᴴ) i i=((∑ k,z k*mag (d.U i k) : ℝ):ℂ) := by
  rw [Matrix.mul_apply,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.ofReal_mul,← conj_prod]
  simp [diagR,Matrix.mul_diagonal,Matrix.conjTranspose_apply]; ring

theorem column_entry (z : Idx → ℝ) (i : Idx) :
    (d.Uᴴ*diagR z*d.U) i i=((∑ k,z k*mag (d.U k i) : ℝ):ℂ) := by
  rw [Matrix.mul_apply,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.ofReal_mul,← conj_prod]
  simp [diagR,Matrix.mul_diagonal,Matrix.conjTranspose_apply]; ring

theorem coord_zero (hz : ∀ i,H i i=0) (i : Idx) :
    (∑ l,d.r l*mag (d.U i l))=0 := by
  have h := hz i
  rw [d.diag,d.average_entry] at h
  exact_mod_cast h

theorem sum_zero (hz : ∀ i,H i i=0) : ∑ j,d.tail j= -d.lead := by
  have h : H.trace=0 := by simp [Matrix.trace,Matrix.diag,hz]
  rw [d.diag,Matrix.trace_mul_cycle,d.unit,Matrix.one_mul] at h
  have real := congrArg Complex.re h
  simp [diagR,Matrix.trace_diagonal,Complex.re_sum] at real
  rw [d.split_sum] at real
  unfold tail lead; linarith

theorem power (e : Hᴴ=H) :
    Hᴴ*H=d.U*diagR (fun i => (d.r i)^2)*d.Uᴴ := by
  conv_lhs => rw [e,d.diag]
  have b : diagR d.r*diagR d.r=diagR (fun i => (d.r i)^2) := by
    unfold diagR; rw [Matrix.diagonal_mul_diagonal]
    simp [sq]
  calc
    _ = d.U*diagR d.r*(d.Uᴴ*d.U)*diagR d.r*d.Uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [d.unit,Matrix.mul_one,Matrix.mul_assoc d.U (diagR d.r),b]

theorem second (e : Hᴴ=H) :
    d.lead^2+(∑ i,(d.tail i)^2)=fro H := by
  have h := fro_trace H
  rw [d.power e,Matrix.trace_mul_cycle,d.unit,Matrix.one_mul] at h
  simp only [diagR,Matrix.trace_diagonal,Complex.re_sum,Complex.ofReal_re] at h
  rw [d.split_sum] at h
  exact h.symm

theorem fourth (e : Hᴴ=H) :
    d.lead^4+(∑ i,(d.tail i)^4)=moment H := by
  rw [← fro_gram,d.power e,fro_right _ _ (by simpa using d.unit),fro_left _ _ d.unit]
  have h : fro (diagR (fun i => (d.r i)^2))=∑ i,(d.r i)^4 := by
    have r (i : Idx) : (∑ k,mag ((diagR fun i => (d.r i)^2) i k))=(d.r i)^4 := by
      have p (k : Idx) : mag ((diagR fun i => (d.r i)^2) i k) =
          if i=k then (d.r i)^4 else 0 := by
        by_cases z : i=k
        · subst k; simp only [diagR,Matrix.diagonal_apply_eq,mag_scalar,if_true]; ring
        · simp [diagR,z]
      simp [p]
    unfold fro; simp only [r]
  rw [h,d.split_sum]; rfl

theorem transform (M : Mat) : fro (d.Uᴴ*M*d.U)=fro M := by
  rw [fro_right _ _ d.inv,fro_left _ _ (by simpa using d.inv)]

theorem act : H*d.U=d.U*diagR d.r := by
  conv_lhs => lhs; rw [d.diag]
  rw [Matrix.mul_assoc _ d.Uᴴ,d.unit,Matrix.mul_one]

theorem act' : d.Uᴴ*H=diagR d.r*d.Uᴴ := by
  conv_lhs => rhs; rw [d.diag]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,d.unit,Matrix.one_mul]

theorem polynomial (e : Hᴴ=H) (b : ℝ) :
    (poly b d.lead)^2+(∑ i,(poly b (d.tail i))^2)=fro (curve b H) := by
  let S := diagR (fun _ => b)
  have scalar : S*d.U=d.U*S := by
    apply Matrix.ext; intro i j
    simp [S,diagR,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]
  have scale : d.Uᴴ*(S*H)*d.U=S*diagR d.r := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc S,d.act,← Matrix.mul_assoc S,scalar]
    simp only [← Matrix.mul_assoc,d.unit,Matrix.one_mul]
  have shift : d.Uᴴ*(Hᴴ*H)*d.U=diagR (fun i => (d.r i)^2) := by
    rw [d.power e,Matrix.mul_assoc,Matrix.mul_assoc _ d.Uᴴ,d.unit,Matrix.mul_one,
      ← Matrix.mul_assoc,d.unit,Matrix.one_mul]
  have op : d.Uᴴ*curve b H*d.U=diagR (fun i => poly b (d.r i)) := by
    change d.Uᴴ*(Hᴴ*H-S*H-1)*d.U=_
    rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,shift,scale,Matrix.mul_one,d.unit]
    apply Matrix.ext; intro i j
    by_cases h : i=j
    · subst j; simp [S,diagR,poly]
    · simp [S,diagR,h]
  have f (v : Idx → ℝ) : fro (diagR v)=∑ i,(v i)^2 := by
    have cell (i k) : mag (diagR v i k)=if i=k then (v i)^2 else 0 := by
      by_cases h : i=k
      · subst k; simp [diagR,mag_scalar]
      · simp [diagR,h]
    simp [fro,cell]
  rw [← d.transform (curve b H),op,f,d.split_sum (fun i => (poly b (d.r i))^2)]
  rfl

theorem projected (e : Hᴴ=H) (zero : ∀ i,H i i=0) (i : Idx) :
    col H i≤121/100*d.lead^2*d.weight i-d.lead^2/100+spread d.lead d.tail := by
  let p := fun l => mag (d.U i l)
  have ps : (∑ l,p l)=1 := d.row_one i
  have pz : (∑ l,d.r l*p l)=0 := d.coord_zero zero i
  have pc : (∑ l,(d.r l)^2*p l)=col H i := by
    have h := gd H i
    rw [d.power e,d.average_entry] at h
    exact_mod_cast h
  have bd (l) : p l≤1 := (cell_col d.U i l).trans (d.col_one l).le
  let m := -d.lead/10
  have budget (l) : (d.r l-m)^2*p l≤(d.r l-m)^2 :=
    mul_le_of_le_one_right (sq_nonneg _) (bd l)
  have h := Finset.sum_le_sum (s:=Finset.univ) fun j _ => budget (d.idx j)
  have total : (∑ l,(d.r l-m)^2*p l)=col H i+m^2 := by
    have expand (l) : (d.r l-m)^2*p l=(d.r l)^2*p l-2*m*(d.r l*p l)+m^2*p l := by ring
    simp only [expand,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      pc,pz,ps,mul_zero,sub_zero,mul_one]
  rw [d.split_sum] at total
  change (d.lead-m)^2*d.weight i+(∑ j,(d.r (d.idx j)-m)^2*p (d.idx j))=col H i+m^2 at total
  change (∑ j,(d.r (d.idx j)-m)^2*p (d.idx j))≤spread d.lead d.tail at h
  dsimp only [m] at total
  linarith only [h,total]

def meanY (y : Idx → ℝ) := ∑ i,y i*d.weight i

theorem action_center (y : Idx → ℝ) :
    let N := d.Uᴴ*diagR y*d.U
    (∑ i,d.weight i*(y i-d.meanY y)^2) =
      ∑ i,if i=d.k then 0 else mag (N i d.k) := by
  let N := d.Uᴴ*diagR y*d.U
  let mu := d.meanY y
  let V := diagR y*d.U-d.U*diagR (fun _ => mu)
  have lhs : col V d.k=(∑ i,d.weight i*(y i-mu)^2) := by
    apply Finset.sum_congr rfl
    intro i _
    have e : V i d.k=d.U i d.k*((y i-mu:ℝ):ℂ) := by
      simp [V,diagR,Matrix.diagonal_mul,Matrix.mul_diagonal]; ring
    rw [e,mag_mul,mag_scalar]; rfl
  have center : d.Uᴴ*V=N-diagR (fun _ => mu) := by
    unfold V N
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,d.unit,Matrix.one_mul]
  have nk : N d.k d.k=(mu:ℂ) := d.column_entry y d.k
  have h := col_left d.Uᴴ V (by simpa using d.inv) d.k
  rw [center,lhs] at h
  change (∑ i,d.weight i*(y i-mu)^2)=∑ i,if i=d.k then 0 else mag (N i d.k)
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ik : i=d.k
  · subst i; simp [diagR,nk]
  · simp [diagR,ik]

theorem spread_control (y : Idx → ℝ) (gap : ∀ i,9≤(d.lead-d.tail i)^2) :
    18*(∑ i,d.weight i*(y i-d.meanY y)^2)≤fro (comm H y) := by
  let N := d.Uᴴ*diagR y*d.U
  let C := d.Uᴴ*comm H y*d.U
  let f := fun i => if i=d.k then (0:ℝ) else mag (N i d.k)
  have hn : Nᴴ=N := by
    have e : (diagR y)ᴴ=diagR y := by
      simp [diagR,Matrix.diagonal_conjTranspose]
    unfold N
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,e,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have ne (i j) : mag (N j i)=mag (N i j) := by
    have h : conj (N j i)=N i j := congrArg (fun M : Mat => M i j) hn
    rw [← mag_conj (N j i),h]
  have tr : C=N*diagR d.r-diagR d.r*N := by
    dsimp only [C,N,comm]
    rw [Matrix.mul_sub,Matrix.sub_mul]
    congr 1
    · simp only [Matrix.mul_assoc,d.act]
    · simp only [← Matrix.mul_assoc,d.act']
  have cell (i j) : mag (C i j)=(d.r j-d.r i)^2*mag (N i j) := by
    have e : C i j=((d.r j-d.r i:ℝ):ℂ)*N i j := by
      rw [tr]; simp [diagR,Matrix.mul_diagonal,Matrix.diagonal_mul]; ring
    rw [e,mag_mul,mag_scalar]
  have sym (i) : mag (C d.k i)=mag (C i d.k) := by
    rw [cell,cell,ne i d.k]; ring
  have one (i) : 9*f i≤mag (C i d.k) := by
    by_cases h : i=d.k
    · simpa [f,h] using mag_nonneg (C d.k d.k)
    have g : 9≤(d.r d.k-d.r i)^2 := by
      obtain ⟨j,rfl⟩ := d.nonlead i h
      exact gap j
    rw [cell]
    simpa [f,h] using mul_le_mul_of_nonneg_right g (mag_nonneg (N i d.k))
  have side (i) : 9*f i+(if i=d.k then 9*(∑ j,f j) else 0)≤∑ j,mag (C i j) := by
    by_cases h : i=d.k
    · subst i
      have l := Finset.sum_le_sum (s:=Finset.univ) fun j _ => (one j).trans (sym j).ge
      rw [← Finset.mul_sum] at l
      rw [if_pos rfl,show f d.k=0 by simp [f],mul_zero,zero_add]; exact l
    · rw [if_neg h,add_zero]
      exact (one i).trans (Finset.single_le_sum (f:=fun j => mag (C i j))
        (fun _ _ => mag_nonneg _) (Finset.mem_univ _))
  have payment := Finset.sum_le_sum (s:=Finset.univ) fun i _ => side i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] at payment
  have h : (∑ i,d.weight i*(y i-d.meanY y)^2)=∑ i,f i := d.action_center y
  rw [h,← d.transform (comm H y)]
  change 18*(∑ i,f i)≤∑ i,∑ j,mag (C i j)
  linarith only [payment]

end BasisData

/-- Every normalized matrix supplies the scalar data, with no extremality,
nonzero entry, or integrality assumptions. -/
def buildFrame (A H J : Mat) (s : Parts A H J) (hz : ∀ i,A i i=0)
    (n : fro A=11) (g : ℝ) (hg : g^2=scaleT) (gp : 0<g)
    (y : Idx → ℝ) (yn : ∀ i,0≤y i) (d : BasisData H) :
    Frame (en A) (gm A) (Bcost A g y) := by
  let m := (∑ i,y i)/11
  let b := 2*g/scaleU
  have av : 11*m=∑ i,y i := by dsimp only [m]; ring
  have cost0 := (basic A g y hg).1
  have bg : b*scaleU=2*g := div_mul_cancel₀ _ scales.2.1.ne'
  have hb : b^2=81/10 := by
    have e : b^2*scaleU^2=4*scaleT := by rw [← mul_pow,bg,mul_pow,hg]; ring
    apply (mul_right_cancel₀ (sq_pos_of_pos scales.2.1).ne')
    rw [e,scales.2.2]; ring
  have bp : 0<b := div_pos (by positivity) scales.2.1
  have ab := s.moments n
  have l := s.link_bounds g y hg
  refine {
    a := d.lead
    x := d.tail
    j := fro J
    b := b
    s := mid A
    y := y
    p := d.weight
    mean := m
    mu := d.meanY y
    enn := ?_
    gram := ?_
    central := coord_bound A n
    yn := yn
    close := ?_
    jnn := fro_nn J
    skew := l.2
    traceZero := d.sum_zero s.zero
    mass := ?_
    dominant := fun i => d.largest (d.idx i)
    lower := ?_
    upper := ?_
    coordinate := ?_
    commutator := ?_
    average := av
    shift := (shifts y m av).1
    bias := ?_
    displacement := (shifts y m av).2
    ev := ?_
    slope := ?_
    residual := ?_ }
  · have h : 0≤∑ i,(mid A i-1)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h,coord_dev A n]
  · linarith only [gram_estimate A hz n y,cost0]
  · intro i
    have a := Finset.single_le_sum (f:=fun i => (mid A i-(y i)^2)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    linarith only [a,near_y A y,cost0]
  · rw [d.second s.herm]; linarith only [s.bal,n]
  · rw [moment_average,d.fourth s.herm]; exact ab.2
  · rw [moment_average,d.fourth s.herm]; exact ab.1
  · intro i
    rw [s.coordinate]
    exact add_le_add (d.projected s.herm s.zero i) (one_col J i)
  · intro gap
    linarith only [d.spread_control y gap,l.1]
  · linarith only [center_bias A y n,cost0]
  · intro u; linarith only [variation_bound A y n yn u,cost0]
  · nlinarith only [hb,bp]
  · intro u
    rw [d.polynomial s.herm]
    exact s.curve_bound n g b y hg bg hb u

theorem normalized_bound (X : Mat) (n : fro (hollow X)=11) (g : ℝ)
    (hg : g^2=scaleT) (gp : 0<g) (y : Idx → ℝ) (yn : ∀ i,0≤y i)
    (diag : ∀ i,X i i=negDiag g y i) :
    energy 11 (-(optimalParameter 11)) 0*norm4 (flip 11 X)^4 ≤
      energy 11 (optimalParameter 11) 0*norm4 X^4 := by
  have hz : ∀ i,hollow X i i=0 := by simp [hollow]
  obtain ⟨H,J,s⟩ := decompose (hollow X) hz
  let d := basisFor H s.herm
  let data := buildFrame _ _ _ s hz n g hg gp y yn d
  apply comparison_from_frame X 1 (by norm_num)
  rw [one_mul,one_mul,one_mul]
  have e : budget X=Bcost (hollow X) g y := by unfold budget Bcost; rw [funext diag]
  rw [e]; exact data

end LEMA.SchurSmall.DualPaths.Eleven
