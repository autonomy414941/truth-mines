module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.BaxterKernels
/-! # The all-rank real Baxter--Givental kernel intertwiner

For arbitrary real boundary configurations, the two compositions of the
square and rectangular integral operators differ by exactly one real gamma
factor. Both original integrals converge in the indicated half-plane. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

private theorem row_negative_integrable {s:ℂ}(hs:0<s.re){A B:ℝ}(hA:0<A)(hB:0<B):
    Integrable (baxterRow (-s) A B):=by
  apply ((baxterRow_integrable hs hB hA.le).comp_neg).congr
  apply Filter.Eventually.of_forall;intro x
  simp only [baxterRow,Complex.ofReal_neg,mul_neg,neg_mul,neg_neg,add_comm]

private theorem neg_row_family {k:ℕ}(s:ℂ)(A B:Fin k→ℝ)(hs:0<s.re)
    (hA:∀i,0<A i)(hB:∀i,0<B i):
    Integrable (fun v:Fin k→ℝ=>∏i:Fin k,baxterRow (-s) (A i) (B i) (v i)):=by
  have ri (i:Fin k):Integrable (baxterRow (-s) (A i) (B i)):=
    @row_negative_integrable s hs (A i) (B i) (hA i) (hB i)
  exact Integrable.fintype_prod (μ:=fun _:Fin k=>(volume:Measure ℝ))
    (f:=fun i:Fin k=>baxterRow (-s) (A i) (B i)) ri

set_option maxHeartbeats 350000 in
theorem baxter_kernel_intertwining {lam mu:ℂ}(h:0<(lam+mu).re)
    (z:Fin (n+1)→ℝ)(y:Fin n→ℝ):
    Integrable (fun x:Fin (n+1)→ℝ=>squareTodaKernel lam z x*rankTodaKernel mu x y) ∧
    Integrable (fun v:Fin n→ℝ=>rankTodaKernel mu z v*squareTodaKernel lam v y) ∧
    (∫x:Fin (n+1)→ℝ,squareTodaKernel lam z x*rankTodaKernel mu x y)=
      Complex.Gammaℝ (lam+mu)*(∫v:Fin n→ℝ,rankTodaKernel mu z v*squareTodaKernel lam v y):=by
  let s:=lam+mu
  let Z:ℂ:=((∑i,z i:ℝ):ℂ)
  let Y:ℂ:=((∑i,y i:ℝ):ℂ)
  let A:=chainA z y
  let B:=chainB z y
  let R:=(fun (x:Fin (n+1)→ℝ)=>∏i:Fin (n+1),baxterRow s (A i) (B i) (x i))
  let S:=(fun (v:Fin n→ℝ)=>∏i:Fin n,baxterRow (-s) (A i.succ) (B i.succ) (v i))
  have hr:Integrable R:=Integrable.fintype_prod_dep (μ:=fun _:Fin (n+1)=>(volume:Measure ℝ))
    (f:=fun i=>baxterRow s (A i) (B i)) (fun i=>baxterRow_integrable h (chainA_pos z y i)
      (by induction i using Fin.cases with
          | zero=>exact le_rfl
          | succ j=>exact (chainB_pos z y j).le))
  have hs:Integrable S:=neg_row_family s (fun i:Fin n=>A i.succ) (fun i:Fin n=>B i.succ)
    h (fun i=>chainA_pos z y i.succ) (chainB_pos z y)
  let c:ℂ:=Complex.exp (-Z*lam-Y*mu)
  let d:ℂ:=Complex.exp (Z*mu+Y*lam)
  have top (x:Fin (n+1)→ℝ):squareTodaKernel lam z x*rankTodaKernel mu x y=
      (2^(n+1)*2^n*c)*R x:=square_rank_pointwise lam mu z x y
  have bottom (v:Fin n→ℝ):rankTodaKernel mu z v*squareTodaKernel lam v y=
      (2^n*2^n*d)*S v:=rank_square_pointwise lam mu z v y
  rw [funext top,funext bottom]
  refine ⟨hr.const_mul _,hs.const_mul _,?_⟩
  rw [integral_const_mul,integral_const_mul]
  have H:2^(n+1)*(∫x:Fin (n+1)→ℝ,R x)=
      Complex.Gammaℝ s*Complex.exp ((Z+Y)*s)*(2^n*(∫v:Fin n→ℝ,S v)):=by
    simpa only [Z,Y,Complex.ofReal_add] using baxter_chain_exchange h z y
  have E:c*Complex.exp ((Z+Y)*s)=d:=by
    dsimp only [c,d,s];rw [←Complex.exp_add];congr 1;ring
  calc
    _=2^n*c*(2^(n+1)*(∫x:Fin (n+1)→ℝ,R x)):=by ring
    _=(Complex.Gammaℝ s*(2^n*2^n)*(c*Complex.exp ((Z+Y)*s)))*(∫v:Fin n→ℝ,S v):=by rw [H];ring
    _=_:=by rw [E];ring

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.baxter_kernel_intertwining
