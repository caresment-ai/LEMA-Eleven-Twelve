import Five

open Matrix
open scoped Matrix BigOperators ComplexConjugate
open LEMA.Schur.SchattenFour LEMA.Schur.SchattenFour.Reflection
open LEMA.Schur.SchattenFour.Reflection.Twelve
noncomputable section
namespace LEMA.EditionTwo
set_option maxHeartbeats 10000000

variable (f : FiveFrame)

def lastBlock : B (Fin 5) := bd (fun i => if i=11 then 1 else 0)

def changeCorner (X : B (Fin 5)) (t : ℝ) :=
  X + ((t-1:ℝ):ℂ) • (lastBlock*X+X*lastBlock-(2:ℂ) • (lastBlock*X*lastBlock))

theorem cornerCell (X : B (Fin 5)) (t : ℝ) (i j : I) :
    block (changeCorner X t) i j =
      if i=11 then (if j=11 then block X i j else (t:ℂ) • block X i j)
      else (if j=11 then (t:ℂ) • block X i j else block X i j) := by
  simp only [changeCorner,block_add,block_scale,block_sub,lastBlock,bd_right,bd_left]
  by_cases hi : i=11 <;> by_cases hj : j=11 <;>
    simp [hi,hj,two_smul,sub_smul]

theorem cornerSign (X : B (Fin 5)) (t : ℝ) :
    reflect (changeCorner X t) = changeCorner (reflect X) t := by
  apply by_blocks
  intro i j
  rw [reflect,block_of,cornerCell,cornerCell,reflect,block_of]
  by_cases e : i=j
  · subst j; by_cases h : i=11 <;> simp [h]
  · simp [e]

theorem cornerRelations :
    f.D*lastBlock=lastBlock ∧ lastBlock*f.D=lastBlock ∧
    lastBlock*lastBlock=lastBlock ∧ lastBlock*f.P*lastBlock=(5/54:ℂ) • lastBlock ∧
    lastBlockᴴ=lastBlock ∧ lastBlock.trace.re=5 := by
  have adj : lastBlockᴴ=lastBlock := by
    rw [lastBlock,bd_adj]
    congr 1
    funext i
    split <;> simp
  have dj : f.D*lastBlock=lastBlock := by
    apply by_blocks
    intro i j
    rw [lastBlock,bd_right,bd,block_of]
    by_cases h : i=j
    · subst j
      by_cases e : i=11 <;> simp [e,f.last]
    · simp [f.off i j h,h]
  refine ⟨dj,?_,?_,?_,adj,?_⟩
  · simpa only [Matrix.conjTranspose_mul,adj,f.ds] using congrArg Matrix.conjTranspose dj
  · apply by_blocks
    intro i j
    rw [lastBlock,bd_right,bd,block_of]
    by_cases e : i=j
    · subst j; by_cases h : i=11 <;> simp [h]
    · simp [e]
  · apply by_blocks
    intro i j
    rw [lastBlock,bd_right,bd_left,block_scale,bd,block_of]
    by_cases e : i=j
    · subst j; by_cases h : i=11 <;> simp [h,f.avg,f.last]
    · by_cases hi : i=11
      · subst i; simp [e,Ne.symm e]
      · simp [hi,e]
  · rw [trace_blocks]
    simp only [lastBlock,bd,block_of,if_true]
    rw [Finset.sum_eq_single (11 : I)]
    · norm_num
    · intro i _ h; simp [h]
    · simp

def mix (d p j u v : ℝ) :=
  (d:ℂ) • f.D + (p:ℂ) • f.P + (j:ℂ) • lastBlock +
  (u:ℂ) • (lastBlock*f.P + f.P*lastBlock) + (v:ℂ) • (f.P*lastBlock*f.P)

def rate : ℝ := 5/54

theorem mixSquare (d p j u : ℝ) :
    mix f d p j u 0 * mix f d p j u 0 =
      mix f (d^2) (p^2+2*d*p) (j^2+2*d*j+2*rate*j*u+rate*u^2)
        (2*d*u+p*j+p*u+j*u+rate*u^2) (2*p*u+u^2) := by
  obtain ⟨dj,jd,jj,jpj,_,_⟩ := cornerRelations f
  rw [Matrix.mul_assoc] at jpj
  have red (A : B (Fin 5)) : lastBlock*(f.P*(lastBlock*A)) = (5/54:ℂ) • (lastBlock*A) := by
    rw [← Matrix.mul_assoc f.P,← Matrix.mul_assoc,jpj,Matrix.smul_mul]
  simp only [mix,Complex.ofReal_zero,zero_smul,add_zero,add_mul,mul_add,smul_add,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_assoc,f.dd,f.pp,f.dp,f.pd,dj,jd,jj,
    red,jpj,show f.D*(lastBlock*f.P)=lastBlock*f.P by rw [← Matrix.mul_assoc,dj],
    show f.D*(f.P*lastBlock)=f.P*lastBlock by rw [← Matrix.mul_assoc,f.dp],
    show f.P*(f.P*lastBlock)=f.P*lastBlock by rw [← Matrix.mul_assoc,f.pp],
    show lastBlock*(lastBlock*f.P)=lastBlock*f.P by rw [← Matrix.mul_assoc,jj]]
  unfold rate
  push_cast
  module

def metric (d p j u v : ℝ) : ℝ :=
  54*d^2 + 5*p^2 + 5*j^2 + 10*(d*p+d*j+rate*p*j) +
  10*rate*(d+p)*(2*u+v) + 10*rate*j*(2*u+rate*v) +
  10*rate*(1+rate)*u^2 + 20*rate^2*u*v + 5*rate^2*v^2

theorem mixMetric (d p j u v : ℝ) :
    (mix f d p j u v * mix f d p j u v).trace.re = metric d p j u v := by
  obtain ⟨dj,jd,jj,jpj,_,tj⟩ := cornerRelations f
  have tjp : (lastBlock*f.P).trace = (rate:ℂ)*lastBlock.trace := by
    have e := congrArg Matrix.trace jpj
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,jj,Matrix.trace_smul,smul_eq_mul] at e
    simpa only [rate,Complex.ofReal_div,Complex.ofReal_ofNat] using e
  have tpj : (f.P*lastBlock).trace = (rate:ℂ)*lastBlock.trace :=
    (Matrix.trace_mul_comm _ _).trans tjp
  have tpjp : (f.P*(lastBlock*f.P)).trace = (rate:ℂ)*lastBlock.trace := by
    rw [Matrix.trace_mul_comm,Matrix.mul_assoc,f.pp,tjp]
  rw [Matrix.mul_assoc] at jpj
  have red (A : B (Fin 5)) : lastBlock*(f.P*(lastBlock*A)) = (5/54:ℂ) • (lastBlock*A) := by
    rw [← Matrix.mul_assoc f.P,← Matrix.mul_assoc,jpj,Matrix.smul_mul]
  have dp (A : B (Fin 5)) : f.D*(f.P*A) = f.P*A := by rw [← Matrix.mul_assoc,f.dp]
  have pp (A : B (Fin 5)) : f.P*(f.P*A) = f.P*A := by rw [← Matrix.mul_assoc,f.pp]
  have j2 (A : B (Fin 5)) : lastBlock*(lastBlock*A) = lastBlock*A := by rw [← Matrix.mul_assoc,jj]
  have dj' (A : B (Fin 5)) : f.D*(lastBlock*A) = lastBlock*A := by rw [← Matrix.mul_assoc,dj]
  simp only [mix,add_mul,mul_add,smul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.mul_assoc,f.dd,f.pp,f.dp,f.pd,dj,jd,jj,red,jpj,dp,pp,j2,dj',
    Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,tjp,tpj,tpjp]
  simp only [show (5/54:ℂ) = (rate:ℂ) by norm_num [rate],Complex.add_re,← Complex.ofReal_mul,
    Complex.re_ofReal_mul,f.td,f.tp,tj]
  unfold metric
  ring

def cornerPolynomial (x y t : ℝ) :=
  let d := y
  let p := x-y
  let u := (t-1)*p
  let j := -2*rate*u
  metric (d^2) (p^2+2*d*p) (j^2+2*d*j+2*rate*j*u+rate*u^2)
    (2*d*u+p*j+p*u+j*u+rate*u^2) (2*p*u+u^2)

theorem cornerExpansion (x y t : ℝ) :
    moment (changeCorner (pencil f x y) t) = cornerPolynomial x y t := by
  obtain ⟨dj,jd,jj,jpj,adj,_⟩ := cornerRelations f
  let u := (t-1)*(x-y)
  have e : changeCorner (pencil f x y) t = mix f y (x-y) (-2*rate*u) u 0 := by
    have e' : pencil f x y = (y:ℂ) • f.D + ((x-y:ℝ):ℂ) • f.P := by
      simp only [pencil,complement,smul_sub,Complex.ofReal_sub,sub_smul]
      abel
    rw [changeCorner,e']
    simp only [mix,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,dj,jd,jj,jpj,Complex.ofReal_zero,
      zero_smul,add_zero]
    unfold rate u
    push_cast
    module
  have herm : (changeCorner (pencil f x y) t)ᴴ = changeCorner (pencil f x y) t := by
    have h : (pencil f x y)ᴴ = pencil f x y := by
      simp [pencil,complement,f.ds,f.ps]
    simp only [changeCorner,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,adj,h,Matrix.mul_assoc]
    simp [add_comm]
  rw [moment,herm,e,mixSquare,pow_two,mixMetric]
  rfl

end LEMA.EditionTwo

#print axioms LEMA.EditionTwo.cornerCell
#print axioms LEMA.EditionTwo.cornerSign
#print axioms LEMA.EditionTwo.cornerRelations
#print axioms LEMA.EditionTwo.mixSquare
#print axioms LEMA.EditionTwo.mixMetric
#print axioms LEMA.EditionTwo.cornerExpansion
