module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.BaxterKernels
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # Uniform exponential envelopes for real Givental propagation

Each new vertex has an edge on either side to the given row. Their two
exponentials absorb any given linear growth in this vertex, uniformly on
bounded sets of spectral parameters. The majorant separates into the
boundary growth and an integrable product in all free variables. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

def logSize (x:Fin n→ℝ):ℝ:=∑i:Fin n,|x i|
theorem logSize_nonneg (x:Fin n→ℝ):0≤logSize x:=Finset.sum_nonneg (fun i _=>abs_nonneg _)

theorem logDecay_integrable (n:ℕ):Integrable (fun v:Fin n→ℝ=>Real.exp (-logSize v)):=by
  have h:Integrable (fun t:ℝ=>Real.exp (-|t|)):=by
    have h₁:IntegrableOn (fun t:ℝ=>Real.exp (-|t|)) (Iic 0):=by
      apply (integrableOn_exp_Iic 0).congr_fun _ measurableSet_Iic
      intro t ht
      change Real.exp t=Real.exp (-|t|)
      rw [abs_of_nonpos ht,neg_neg]
    have h₂:IntegrableOn (fun t:ℝ=>Real.exp (-|t|)) (Ioi 0):=by
      apply (integrableOn_exp_neg_Ioi 0).congr_fun _ measurableSet_Ioi
      intro t ht
      change Real.exp (-t)=Real.exp (-|t|)
      rw [abs_of_pos ht]
    exact integrableOn_univ.mp (by simpa only [Iic_union_Ioi] using h₁.union h₂)
  have H:=Integrable.fintype_prod (μ:=fun _:Fin n=>(volume:Measure ℝ))
    (f:=fun (_:Fin n)(t:ℝ)=>Real.exp (-|t|)) (fun _=>h)
  apply H.congr
  apply Filter.Eventually.of_forall;intro v
  change (∏i:Fin n,Real.exp (-|v i|))=Real.exp (-logSize v)
  rw [←Real.exp_sum,Finset.sum_neg_distrib];rfl

private theorem linear_absorbed {δ:ℝ}(hδ:0<δ):
    ∃C:ℝ,0≤C ∧ ∀t:ℝ,t≤C+δ*Real.exp (2*t):=by
  let c:ℝ:= -(Real.log (2*δ))/2
  have h:Real.exp (-(2*c))=2*δ:=by
    dsimp only [c];rw [show -(2*(-Real.log (2*δ)/2))=Real.log (2*δ) by ring,Real.exp_log (by positivity)]
  refine ⟨|c|,abs_nonneg _,?_⟩;intro t
  have z:=Real.add_one_le_exp (2*(t-c))
  rw [show 2*(t-c)=2*t+(-(2*c)) by ring,Real.exp_add,h] at z
  nlinarith [le_abs_self c]

private theorem row_size_estimate (δ:ℝ)(hδ:0<δ):
    ∃C:ℝ,0≤C ∧ ∀(x:Fin (n+1)→ℝ)(v:Fin n→ℝ),
      logSize v≤2*logSize x+n*C+δ*rankEnergy x v:=by
  obtain ⟨C,hC,H⟩:=linear_absorbed hδ
  refine ⟨C,hC,?_⟩
  intro x v
  have vertex (i:Fin n):|v i|≤|x i.castSucc| + |x i.succ|+C+
      δ*(logEdge (x i.castSucc) (v i)+logEdge (v i) (x i.succ)):=by
    have L:=H (x i.castSucc-v i)
    have R:=H (v i-x i.succ)
    unfold logEdge
    apply abs_le.mpr
    constructor
    · nlinarith [neg_abs_le (x i.castSucc),abs_nonneg (x i.succ),
        mul_nonneg hδ.le (Real.exp_pos (2*(v i-x i.succ))).le]
    · nlinarith [le_abs_self (x i.succ),abs_nonneg (x i.castSucc),
        mul_nonneg hδ.le (Real.exp_pos (2*(x i.castSucc-v i))).le]
  have lo:(∑i:Fin n,|x i.castSucc|)≤logSize x:=by
    unfold logSize;rw [Fin.sum_univ_castSucc];linarith [abs_nonneg (x (Fin.last n))]
  have hi:(∑i:Fin n,|x i.succ|)≤logSize x:=by
    unfold logSize;rw [Fin.sum_univ_succ];linarith [abs_nonneg (x 0)]
  have V:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>vertex i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at V
  change (∑i:Fin n,|v i|)≤_
  unfold rankEnergy;linarith

/-- A single product-Lebesgue majorant works for every spectral parameter
with bounded real part, and for any prescribed exponential growth of the
lower-rank function. -/
theorem rankToda_uniform_bound (n:ℕ) {R K:ℝ}(hR:0≤R)(hK:0≤K):
    ∃P D:ℝ,0<P ∧ 0≤D ∧ ∀(a:ℂ),|a.re|≤R → ∀(x:Fin (n+1)→ℝ)(v:Fin n→ℝ),
      ‖rankTodaKernel a x v‖*Real.exp (K*logSize v)≤
        P*Real.exp (D*logSize x)*Real.exp (-logSize v):=by
  let L:=R+K+1
  have hL:0<L:=by dsimp only [L];linarith
  obtain ⟨C,hC,size⟩:=row_size_estimate (n:=n) (Real.pi/L) (div_pos Real.pi_pos hL)
  refine ⟨2^n*Real.exp (L*(n:ℝ)*C),R+2*L,by positivity,by positivity,?_⟩
  intro a ha x v
  have X:|∑i:Fin (n+1),x i|≤logSize x:=Finset.abs_sum_le_sum_abs _ _
  have V:|∑i:Fin n,v i|≤logSize v:=Finset.abs_sum_le_sum_abs _ _
  have total:|(∑i:Fin (n+1),x i)-(∑i:Fin n,v i)|≤logSize x+logSize v:=
    (abs_sub _ _).trans (add_le_add X V)
  have ht:((∑i:Fin (n+1),x i)-(∑i:Fin n,v i))*a.re≤R*(logSize x+logSize v):=by
    calc
      _≤|((∑i:Fin (n+1),x i)-(∑i:Fin n,v i))*a.re|:=le_abs_self _
      _≤(logSize x+logSize v)*R:=by rw [abs_mul];exact mul_le_mul total ha (abs_nonneg _) (by positivity [logSize_nonneg x,logSize_nonneg v])
      _=_:=mul_comm _ _
  have bound:=mul_le_mul_of_nonneg_left (size x v) hL.le
  have cancel:L*(Real.pi/L)=Real.pi:=by field_simp
  have E:((∑i:Fin (n+1),x i)-(∑i:Fin n,v i))*a.re+(-Real.pi*rankEnergy x v)+K*logSize v≤
      L*(n:ℝ)*C+(R+2*L)*logSize x+(-logSize v):=by
    simp only [mul_add,←mul_assoc,cancel] at bound
    dsimp only [L] at bound ⊢
    linarith
  unfold rankTodaKernel
  simp only [norm_mul,norm_pow,Complex.norm_two,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have e:=Real.exp_le_exp.mpr E
  simp only [Real.exp_add] at e
  nlinarith [mul_le_mul_of_nonneg_left e (by positivity:(0:ℝ)≤2^n)]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.rankToda_uniform_bound
