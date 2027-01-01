/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TwoSeamInteractionTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The precise boundary-area estimate of Theorem 9.1, with
the actual two-replica terminal partition from the seam theorem.
The row and mixed-interaction estimates are the explicit input;
the separate weighted interaction lemma proves an available
mixed-term estimate for consistent local actions. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
namespace TruthMines.Results.YangMills4DMassGap.TwoSeam

variable {ι κ:Type*}[Fintype ι][Fintype κ]

theorem actual_boundaryArea_estimate
    (L:ℕ)(K:Fin 3→ℕ)[NeZero L][NeZero (2*L)]
    [∀ i,NeZero (shortLengths L K i)][∀ i,NeZero (shortLengths (2*L) K i)]
    (Hs:GaugeConfig 2 (shortLengths L K)→ℝ)(Hd:GaugeConfig 2 (shortLengths (2*L) K)→ℝ)
    (hs:Measurable Hs)(hd:Measurable Hd){M:ℝ}(hM:0≤M)
    (hbs:∀ q,‖Hs q‖≤M)(hbd:∀ q,‖Hd q‖≤M)
    {cSigma Cbd Cw xi r kappa nu:ℝ}(hcbd:0≤Cbd) :
    let p:=replicaCoefficients L K Hs Hd
    let μ:=replicaMeasure L K
    let d:=((L/2:ℕ):ℝ)
    ∀ (X:ι→ℝ×ℝ→Replicas L K→ℝ)(Y:κ→ℝ×ℝ→Replicas L K→ℝ),
      (∀ uv q,seamX uv.2 (p q)=∑ i,X i uv q)→
      (∀ uv q,seamY uv.1 (p q)=∑ j,Y j uv q)→
      (∀ uv i,Integrable (fun q=>X i uv q*weight uv (p q)) μ)→
      (∀ uv j,Integrable (fun q=>Y j uv q*weight uv (p q)) μ)→
      (∀ uv i j,Integrable (fun q=>X i uv q*Y j uv q*weight uv (p q)) μ)→
      (∀ i j,Integrable (fun uv=>covariance μ p uv.1 uv.2 (X i uv) (Y j uv)) squareMeasure)→
      (Fintype.card ι:ℝ)≤cSigma*(L:ℝ)^3→
      (∀ i,(∑ j,∫ uv,|covariance μ p uv.1 uv.2 (X i uv) (Y j uv)| ∂squareMeasure)
        ≤Cbd*Real.exp (-(d-2*r)/xi))→
      (∫ uv,|expectation μ p uv.1 uv.2 (fun q=>(p q).2.2.2)| ∂squareMeasure)
        ≤Cw*(L:ℝ)^nu*Real.exp (-kappa*d)→
      |2*Real.log (smallPartition L K Hs)-Real.log (doublePartition L K Hd)|
        ≤cSigma*Cbd/2*(L:ℝ)^3*Real.exp (-(d-2*r)/xi)
          +(Cw/2)*(L:ℝ)^nu*Real.exp (-kappa*d):=by
  dsimp only
  intro X Y hX hY hXI hYI hXYI hCov hcard hrows hRem
  let p:=replicaCoefficients L K Hs Hd
  let μ:=replicaMeasure L K
  let d:=((L/2:ℕ):ℝ)
  have hp:=replicaCoefficients_measurable L K hs hd
  have hb:∀ᵐ q∂μ,‖p q‖≤6*M:=Eventually.of_forall (replicaCoefficients_bound L K hM hbs hbd)
  have H:=integrated_response_row_bound μ p hp hb X Y hX hY hXI hYI hXYI hCov hrows hRem
  have hExact:=twoSeam_identity L K Hs Hd hs hd hM hbs hbd
  change (∫ u in (0:ℝ)..1,∫ v in (0:ℝ)..1,response μ p u v)=
    2*(2*Real.log (smallPartition L K Hs)-Real.log (doublePartition L K Hd)) at hExact
  rw [hExact,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))] at H
  have hc:=mul_le_mul_of_nonneg_right hcard
    (show 0≤Cbd*Real.exp (-(d-2*r)/xi) by positivity)
  dsimp [d] at hc
  linarith only [H,hc]

end TruthMines.Results.YangMills4DMassGap.TwoSeam
end
