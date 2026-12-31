/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Analyticity.EllipticStep
public import TruthMines.Core.Analysis.AnalyticJetBounds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith

/-! # Interior analytic regularity for analytic semilinear elliptic systems

The principal operator is the actual componentwise Euclidean Laplacian:
the analytic lower-order term may depend jointly on the solution and its
first derivative. This is the constant-principal semilinear case of the
classical analytic regularity theorem of Morrey. The proof uses a
cutoff-weighted Schauder estimate, the ordered-partition chain rule, an
analytic scalar majorant, and Taylor's theorem.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric Function
open scoped NNReal ContDiff Laplacian Topology
namespace TruthMines.Core.Analysis.EllipticRegularity.Analyticity

section Norm
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem multilinear_norm_le_of_unit {n:ℕ} {T:E [×n]→L[ℝ] F} {C:ℝ}
    (hC:0≤C) (h:∀ v:Fin n→E,(∀ i,‖v i‖≤1)→‖T v‖≤C) : ‖T‖≤C := by
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro v
  let w (i:Fin n) := ‖v i‖⁻¹ • v i
  have hw : ∀ i,‖w i‖≤1 := by
    intro i
    by_cases hv:v i=0
    · simp [w,hv]
    · have hp:=norm_pos_iff.2 hv
      rw [show w i=‖v i‖⁻¹ • v i by rfl,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hp.ne']
  have hvec : v=fun i=>‖v i‖ • w i := by
    funext i
    by_cases hv:v i=0
    · simp [w,hv]
    · have hp:=norm_pos_iff.2 hv
      simp [w,smul_smul,mul_inv_cancel₀ hp.ne']
  nth_rw 1 [hvec]
  rw [ContinuousMultilinearMap.map_smul_univ,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (h w hw) (by positivity)).trans_eq (mul_comm _ _)

end Norm

variable {d:ℕ} {Z:Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
local notation "X" => EuclideanSpace ℝ (Fin d)

/-- A smooth solution of an autonomous analytic semilinear elliptic system with
constant principal part is analytic at every interior point. The
nonlinearity is only required to be analytic in a neighborhood of every point in a set containing
the actual first-order jet of the solution. -/
theorem autonomous_semilinear_laplace_analyticAt
    {U:Set X} (hU:IsOpen U) {u:X→Z} (hu:ContDiffOn ℝ ∞ u U)
    {V:Set (Z×(X→L[ℝ]Z))} {F:Z×(X→L[ℝ]Z)→Z}
    (hF:AnalyticOnNhd ℝ F V) (hRange:∀ x∈U,(u x,fderiv ℝ u x)∈V)
    (hEq:∀ x∈U,(Δ u) x=F (u x,fderiv ℝ u x))
    {p:X} (hp:p∈U) : AnalyticAt ℝ u p := by
  let raw:=fun x=>(u x,fderiv ℝ u x)
  have hraw:ContDiffOn ℝ ∞ raw U:=hu.prodMk (hu.fderiv_of_isOpen hU (by simp))
  have hFp:AnalyticAt ℝ F (raw p):=hF _ (hRange p hp)
  obtain ⟨R,hR,A,hA,B,hB,hFa⟩:=analyticAt_uniform_factorial hFp
  have hrawp:ContinuousAt raw p:=(hraw.contDiffAt (hU.mem_nhds hp)).continuousAt
  have hnear : {x|x∈U ∧ raw x∈Metric.ball (raw p) R}∈𝓝 p := by
    filter_upwards [hU.mem_nhds hp,hrawp (Metric.ball_mem_nhds _ hR)] with x hx hy
    exact ⟨hx,hy⟩
  obtain ⟨s,hs,hsball⟩:=Metric.mem_nhds_iff.1 hnear
  let χ:ContDiffBump p:={rIn:=s/2,rOut:=3*s/4,rIn_pos:=by positivity,rIn_lt_rOut:=by linarith}
  let ρ:ContDiffBump p:={rIn:=s/8,rOut:=s/4,rIn_pos:=by positivity,rIn_lt_rOut:=by linarith}
  let W:=Metric.ball p (s/2)
  have hW:IsOpen W:=Metric.isOpen_ball
  have hχsub:tsupport (χ:X→ℝ)⊆Metric.ball p s := by
    rw [χ.tsupport_eq]
    intro x hx
    exact Metric.mem_ball.2 ((Metric.mem_closedBall.1 hx).trans_lt (by dsimp [χ];linarith))
  have hρsub:tsupport (ρ:X→ℝ)⊆W := by
    rw [ρ.tsupport_eq]
    intro x hx
    exact Metric.mem_ball.2 ((Metric.mem_closedBall.1 hx).trans_lt (by dsimp [ρ];linarith))
  have hχone : ∀ x∈W,χ x=1 := fun x hx=>χ.one_of_mem_closedBall (Metric.mem_closedBall.2 (Metric.mem_ball.1 hx).le)
  have hWU : W⊆U := fun x hx=>(hsball (Metric.mem_ball.2 ((Metric.mem_ball.1 hx).trans (by linarith)))).1
  let ext:=fun x=>χ x • (raw x-raw p)
  have hextc:HasCompactSupport ext := by
    apply χ.hasCompactSupport.mono'
    intro x hx
    by_contra hno
    have hzero:χ x=0:=notMem_support.mp (fun h=>hno (subset_tsupport _ h))
    apply hx
    rw [show ext x=χ x • (raw x-raw p) from rfl,hzero]
    exact zero_smul ℝ (raw x-raw p)
  have hexts:ContDiff ℝ ∞ ext:=by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx:x∈U
    · have h := hraw.contDiffAt (hU.mem_nhds hx)
      exact χ.contDiffAt.smul (h.sub contDiffAt_const)
    · have hzero : (χ:X→ℝ)=ᶠ[𝓝 x] fun _=>0 :=
        notMem_tsupport_iff_eventuallyEq.1 (fun hh=>hx (hsball (hχsub hh)).1)
      have he : ext=ᶠ[𝓝 x] fun _=>0 := by
        filter_upwards [hzero] with y hy
        rw [show ext y=χ y • (raw y-raw p) from rfl,hy]
        exact zero_smul ℝ (raw y-raw p)
      exact contDiffAt_const.congr_of_eventuallyEq he
  let g:=fun x=>raw p+ext x
  have hgs:ContDiff ℝ ∞ g:=contDiff_const.add hexts
  have hgraw:∀ x∈W,g x=raw x:=by
    intro x hx
    simp [g,ext,hχone x hx]
  have hgrange:∀ x,g x∈Metric.closedBall (raw p) R := by
    intro x
    rw [Metric.mem_closedBall,dist_eq_norm]
    have hh:g x-raw p=ext x:=by dsimp [g];abel
    rw [hh]
    by_cases hx:x∈tsupport (χ:X→ℝ)
    · have hy:‖raw x-raw p‖<R:=by simpa [Metric.mem_ball,dist_eq_norm] using (hsball (hχsub hx)).2
      rw [show ext x=χ x • (raw x-raw p) by rfl,norm_smul,Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans hy.le
    · have hzero:χ x=0:=notMem_support.mp (fun h=>hx (subset_tsupport _ h))
      have hz : ext x=0 := by
        rw [show ext x=χ x • (raw x-raw p) from rfl,hzero]
        exact zero_smul ℝ (raw x-raw p)
      rw [hz,norm_zero]
      exact hR.le
  obtain ⟨M,hM,hJ⟩:=compactJet_HBound hextc hexts 0
  have hExt : HBound ext M := by
    have he: HBound (plainJet ext 0 (fun _=>0)) M:=(hJ 0 le_rfl).evalFixed _ (fun i=>Fin.elim0 i)
    rwa [plainJet_zero] at he
  let M₀:=‖raw p‖+M
  have hg0:HBound g M₀:=(HBound.constant (E:=X) (raw p)).add hExt
  let u₀:=fun x=>(g x).1
  have hu₀:ContDiff ℝ ∞ u₀:=hgs.fst
  have hu₀eq:EqOn u₀ u W:=fun x hx=>congrArg Prod.fst (hgraw x hx)
  have hfderiv_eq (x:X) (hx:x∈W) : fderiv ℝ u₀ x=fderiv ℝ u x := by
    have he:u₀=ᶠ[𝓝 x]u:=by
      filter_upwards [hW.mem_nhds hx] with y hy
      exact hu₀eq hy
    exact he.fderiv_eq
  let P:LocalizedJets (ρ:X→ℝ) u₀ g:={
    U:=W
    open_U:=hW
    support_sub:=hρsub
    smooth_u:=hu₀
    smooth_g:=hgs
    fst_eq:=fun _=>rfl
    snd_eq:=fun x hx=>by rw [hgraw x hx,hfderiv_eq x hx]}
  have hpde:EqOn (Δ u₀) (F∘g) W:=by
    intro x hx
    have he:u₀=ᶠ[𝓝 x]u:=by
      filter_upwards [hW.mem_nhds hx] with y hy
      exact hu₀eq hy
    have hd:(Δ u₀) x=(Δ u) x:=by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u₀ (EuclideanSpace.basisFun (Fin d) ℝ),
        InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin d) ℝ)]
      dsimp only
      rw [(he.iteratedFDeriv ℝ 2).eq_of_nhds]
    rw [hd,hEq x (hWU hx)]
    simp only [Function.comp_apply,hgraw x hx,raw]
  obtain ⟨K,hK,D,hD,hcoeff⟩:=analytic_coefficient_holder hA hB hFa hg0 hgrange
  obtain ⟨L,hL,hstep⟩:=P.exists_weighted_elliptic_step ρ.contDiff ρ.hasCompactSupport hpde
  obtain ⟨a,ha0,ha,hrec,C,hC,Q,hQ,hfac⟩:=exists_ellipticMajorant hK.le
    (by positivity : 0≤2*D) hL.le hg0.1
  have hall (n:ℕ) : WeightedJetBound (ρ:X→ℝ) g n (a n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => rw [ha0,weightedJetBound_zero_iff];exact hg0
      | succ n =>
        have hsmall:∀ j≤n,WeightedJetBound (ρ:X→ℝ) g j (a j):=fun j hj=>ih j (by omega)
        have hComp := weightedJetBound_comp hgs (fun x=>(hFa _ (hgrange x)).1.contDiffAt)
          hK.le hD.le hcoeff (fun j _=>ha j) hsmall
        have hb:=bellMajorant_nonneg hK.le (by positivity : 0≤2*D) (m:=a) (n:=n) (fun j _=>ha j)
        rw [hrec n]
        simpa only [Nat.cast_add,Nat.cast_one] using hstep n a _ ha hb hsmall hComp
  have hfinal (x:X) (hx:x∈Metric.ball p (s/8)) (n:ℕ):
      ‖iteratedFDeriv ℝ n u₀ x‖≤C*Q^n*(n.factorial:ℝ) := by
    have hρone:ρ x=1:=ρ.one_of_mem_closedBall (Metric.mem_closedBall.2 (Metric.mem_ball.1 hx).le)
    apply multilinear_norm_le_of_unit (by positivity)
    intro v hv
    have hh:=((P.fstBound (hall n) v hv).2.1 x).trans (hfac n)
    simpa [pw,plainJet,hρone] using hh
  have hout := TruthMines.Core.Analysis.AnalyticJetBounds.analyticOnNhd_of_local_jet_bound
    (U:=Metric.ball p (s/8)) Metric.isOpen_ball hu₀.contDiffOn hC.le hQ
    (fun n x hx=>hfinal x hx n) p (Metric.mem_ball_self (by positivity))
  have he:u=ᶠ[𝓝 p]u₀:=by
    filter_upwards [Metric.ball_mem_nhds p (by positivity : 0<s/2)] with x hx
    exact (hu₀eq hx).symm
  exact hout.congr he.symm

/-- The finite-dimensional Euclidean codomain special case. -/
theorem semilinear_laplace_analyticAt {m:ℕ}
    {U:Set X} (hU:IsOpen U) {u:X→EuclideanSpace ℝ (Fin m)} (hu:ContDiffOn ℝ ∞ u U)
    {V:Set (EuclideanSpace ℝ (Fin m)×(X→L[ℝ]EuclideanSpace ℝ (Fin m)))}
    {F:EuclideanSpace ℝ (Fin m)×(X→L[ℝ]EuclideanSpace ℝ (Fin m))→EuclideanSpace ℝ (Fin m)}
    (hF:AnalyticOnNhd ℝ F V) (hRange:∀ x∈U,(u x,fderiv ℝ u x)∈V)
    (hEq:∀ x∈U,(Δ u) x=F (u x,fderiv ℝ u x)) {p:X} (hp:p∈U) :
    AnalyticAt ℝ u p :=
  autonomous_semilinear_laplace_analyticAt hU hu hF hRange hEq hp

end TruthMines.Core.Analysis.EllipticRegularity.Analyticity
