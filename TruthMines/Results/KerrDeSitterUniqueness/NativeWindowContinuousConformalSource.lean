/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisWindowAxialFourthSources
import all TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalWeakSchauder
import Mathlib.Tactic

/-! The true local complementary logarithm and the continuous
conformal source. The actual smooth quotients replace the divided
terms only after their genuine factor identities are known. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function MeasureTheory
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem normalizedComplementaryLog_partial {q v:E₂→ℝ}
    (qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v)(hq0:0<q 0){x:E₂}(hq:0<q x)(i:Fin 2):
    let qN:=densityNormalizedAt q 0
    let ell:=fun y=>Real.log (qN y)-v y
    partialDeriv i ell x=partialDeriv i (fun y=>Real.log (q y)-v y) x∧
      partialDeriv i ell x=partialDeriv i qN x/qN x-partialDeriv i v x:=by
  intro qN ell
  have qNs:ContDiff ℝ ∞ qN:=qs.div_const _
  have hN:0<qN x:=div_pos hq hq0
  have heN:DifferentiableAt ℝ (fun y=>Real.log (qN y)) x:=
    ((qNs.differentiable (by simp) x).hasFDerivAt.log hN.ne').differentiableAt
  have he:DifferentiableAt ℝ (fun y=>Real.log (q y)) x:=
    ((qs.differentiable (by simp) x).hasFDerivAt.log hq.ne').differentiableAt
  have hV:=vs.differentiable (by simp) x
  refine ⟨?_,?_⟩
  · change fderiv ℝ ((fun y=>Real.log (qN y))-v) x (stdBasis i)=
      fderiv ℝ ((fun y=>Real.log (q y))-v) x (stdBasis i)
    rw [(heN.hasFDerivAt.sub hV.hasFDerivAt).fderiv,(he.hasFDerivAt.sub hV.hasFDerivAt).fderiv]
    rw [densityNormalizedAt_log_derivative (qs.differentiable (by simp) x) hq0 hq]
  · change fderiv ℝ ((fun y=>Real.log (qN y))-v) x (stdBasis i)=
      fderiv ℝ qN x (stdBasis i)/qN x-fderiv ℝ v x (stdBasis i)
    rw [(((qNs.differentiable (by simp) x).hasFDerivAt.log hN.ne').sub hV.hasFDerivAt).fderiv,
      sub_apply,smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

private theorem windowConformalSource_continuousOn {R:ℝ}{q v T F G:E₂→ℝ}
    (qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v)
    (hq:∀x∈ball (0:E₂) R,0<q x)(Tc:ContinuousOn T (ball 0 R))
    (Fc:ContinuousOn F (ball 0 R))(Gc:ContinuousOn G (ball 0 R)):
    ContinuousOn (unitWindowConformalSource v (fun x=>Real.log (q x)-v x) T F G) (ball 0 R):=by
  let ell:=fun x=>Real.log (q x)-v x
  have hl:ContDiffOn ℝ 1 ell (ball 0 R):=
    ((qs.contDiffOn.log (fun x hx=>(hq x hx).ne')).sub vs.contDiffOn).of_le (by simp)
  have hv:ContDiffOn ℝ 1 v (ball (0:E₂) R):=vs.contDiffOn.of_le (by simp)
  have hD(i:Fin 2):ContinuousOn (partialDeriv i ell) (ball 0 R):=
    (hl.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const
  have hV(i:Fin 2):ContinuousOn (partialDeriv i v) (ball 0 R):=
    (hv.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const
  change ContinuousOn (unitWindowConformalSource v ell T F G) (ball 0 R)
  have hd:ContinuousOn (unitWindowJetDot ell v) (ball 0 R):=by
    have E:unitWindowJetDot ell v=fun x=>partialDeriv 0 ell x*partialDeriv 0 v x+
        partialDeriv 1 ell x*partialDeriv 1 v x:=by funext x;simp [unitWindowJetDot,Fin.sum_univ_two]
    rw [E]
    exact ((hD 0).mul (hV 0)).add ((hD 1).mul (hV 1))
  exact ((Tc.add Fc).add Gc).add hd

/-- The signed equation is used only away from its active axes.
Actual continuous quotient sources then extend that identity to
every point on the true open signed ball. -/
theorem normalizedWindowSigma_source {R:ℝ}(hR:0<R)(swap:Bool)
    {q v u T F G:E₂→ℝ}(qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v)(hq0:0<q 0)
    (us:ContDiff ℝ ∞ u)(Tc:ContinuousOn T (ball 0 R))
    (Fc:ContinuousOn F (ball 0 R))(Gc:ContinuousOn G (ball 0 R))
    (H:UnitPhysicalSignedPackedData R true (!swap) q
      (if swap then (fun x=>Real.log (q x)-v x) else v)
      (if swap then v else (fun x=>Real.log (q x)-v x)) u T):
    let qN:=densityNormalizedAt q 0
    let ell:=fun x=>Real.log (qN x)-v x
    (∀x∈ball 0 R,partialDeriv 0 (if swap then ell else v) x=x 0*F x)→
    (∀x∈ball 0 R,if swap then G x=0 else partialDeriv 1 ell x=x 1*G x)→
    ∀x∈ball 0 R,Δ u x=unitWindowConformalSource v ell T F G x:=by
  intro qN ell hF hG
  have qNs:ContDiff ℝ ∞ qN:=qs.div_const _
  have hq(x:E₂)(hx:x∈ball 0 R):0<q x:=H.density_positive x (ball_subset_ball (by linarith) hx)
  have hqN(x:E₂)(hx:x∈ball 0 R):0<qN x:=div_pos (hq x hx) hq0
  have hE:∀ᵐ x ∂volume.restrict (ball (0:E₂) R),Δ u x=unitWindowConformalSource v ell T F G x:=by
    filter_upwards [H.equation,ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (euclidean_coordinate_ae_ne_zero_all (0:Fin 2)),
      ae_restrict_of_ae (euclidean_coordinate_ae_ne_zero_all (1:Fin 2))] with x hEq hx hx0 hx1
    have hP(i:Fin 2):partialDeriv i (fun y=>Real.log (q y)-v y) x=partialDeriv i ell x:=
      (normalizedComplementaryLog_partial qs vs hq0 (hq x hx) i).1.symm
    cases swap
    · have h0:partialDeriv 0 v x/x 0=F x:=(div_eq_iff hx0).mpr (by simpa [mul_comm] using hF x hx)
      have h1:partialDeriv 1 ell x/x 1=G x:=(div_eq_iff hx1).mpr (by simpa [mul_comm] using hG x hx)
      change Δ u x=planarSignedSigmaSource true true v (fun y=>Real.log (q y)-v y) T x at hEq
      rw [hEq]
      unfold planarSignedSigmaSource unitWindowConformalSource unitWindowJetDot
      simp only [ite_true,Fin.sum_univ_two,hP,h0,h1]
      ring
    · have h0:partialDeriv 0 ell x/x 0=F x:=(div_eq_iff hx0).mpr (by simpa [mul_comm] using hF x hx)
      have h1:G x=0:=hG x hx
      change Δ u x=planarSignedSigmaSource true false (fun y=>Real.log (q y)-v y) v T x at hEq
      rw [hEq]
      unfold planarSignedSigmaSource unitWindowConformalSource unitWindowJetDot
      simp only [ite_true,Bool.false_eq_true,ite_false,Fin.sum_univ_two,hP,h0,h1]
      ring
  have hUc:Continuous (Δ u):=euclideanWeakSchauder_laplacian_continuous (us.of_le (by simp))
  have hFc:ContinuousOn (unitWindowConformalSource v ell T F G) (ball 0 R):=
    windowConformalSource_continuousOn qNs vs hqN Tc Fc Gc
  exact fun x hx=>Measure.eqOn_open_of_ae_eq hE isOpen_ball hUc.continuousOn hFc hx

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
