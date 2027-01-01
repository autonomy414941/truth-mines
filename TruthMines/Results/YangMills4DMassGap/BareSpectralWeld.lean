/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.BareSpectralWilson
public import TruthMines.Results.YangMills4DMassGap.TerminalWeldResponse
import Mathlib.Tactic

/-! # Conditional links from spectral excess to the verified weld

The exact finite-volume comparison supplies the strict terminal
response criterion if the original densities have the stated
simultaneous compactness and representatives. It also gives a
last-step RG bound when the actual endpoint partitions and errors
really match, without asserting that the physical RG meets them.
-/

@[expose] public noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge
open TruthMines.Results.YangMills4DMassGap.TwoTrajectory
open TruthMines.Results.YangMills4DMassGap.TwoSeam
namespace TruthMines.Results.YangMills4DMassGap.SpectralExcess

variable {ι:Type*}{beta:ℕ→ℝ}{hbeta:∀ n,0≤beta n}

theorem actual_excess_boundary_response (W:RetainedWilsonTrajectory beta hbeta)
    (p N0:ℕ){betaEff:ℝ}(hbEff:0≤betaEff)
    (eW:(transfer 2 (twoBoxStage (dyadicSide p) 0) hbEff).Index↪ι)
    (eB:∀ n,(transfer 2 (twoBoxStage (dyadicSide (n+p)) 0) (hbeta n)).Index↪ι)
    {a D:ℝ}(hW:wilsonTwoBoxAlpha 2 (dyadicSide p) hbEff≤a)(ha:a<3/50)
    (hE:∀ n≥N0,excess (actualBareWeights n p (eB n)) (wilsonWeights (dyadicSide p) hbEff eW)≤D)
    (hbudget:D<Real.exp (3/100:ℝ)-Real.exp (a/2))
    [∀ i,NeZero (shortLengths (dyadicSide p) (twoBoxStage (dyadicSide p) 0) i)]
    [∀ i,NeZero (shortLengths (2*dyadicSide p) (twoBoxStage (dyadicSide p) 0) i)]
    (F:ℕ→ActualDensityPair (dyadicSide p) (twoBoxStage (dyadicSide p) 0))
    (hF:SimultaneousPrecompact F)
    (hRep:∀ Q,SimultaneousLimit F Q→
      Nonempty (BoundedDensityRepresentatives (dyadicSide p) (twoBoxStage (dyadicSide p) 0) Q))
    (hidentity:∀ n,(F n).defect=W.defect n p):
    ∃ b:ℝ,IsGreatest {a:ℝ|∃ Q,SimultaneousLimit F Q ∧
      IsBoundaryResponse (dyadicSide p) (twoBoxStage (dyadicSide p) 0) Q a} b ∧ b<(3/25:ℝ):=by
  apply (strict_weld_actual_maximum_iff (dyadicSide p) (twoBoxStage (dyadicSide p) 0) F hF hRep).mp
  refine ⟨N0,?_⟩
  simpa only [hidentity,tailSup] using actual_wilson_excess_bridge W p N0 hbEff eW eB hW ha hE hbudget

theorem spectral_excess_finite_rg_budget (W:RetainedWilsonTrajectory beta hbeta)
    (n p:ℕ){betaEff:ℝ}(hbEff:0≤betaEff)
    (eW:(transfer 2 (twoBoxStage (dyadicSide p) 0) hbEff).Index↪ι)
    (eB:(transfer 2 (twoBoxStage (dyadicSide (n+p)) 0) (hbeta n)).Index↪ι)
    {a D:ℝ}(hW:wilsonTwoBoxAlpha 2 (dyadicSide p) hbEff≤a)(ha:a<3/50)
    (hE:excess (actualBareWeights n p eB) (wilsonWeights (dyadicSide p) hbEff eW)≤D)
    (hbudget:D<Real.exp (3/100:ℝ)-Real.exp (a/2))
    (Zs Zd:ℕ→ℝ)(L ratio:ℕ→ℕ)(c es ed:ℕ→ℝ)(J:ℕ)
    (hcompat:∀ j<J,L j=ratio j*L (j+1))(hL:L J=dyadicSide p)
    (hZs:∀ j≤J,0<Zs j)(hZd:∀ j≤J,0<Zd j)
    (hs:∀ j<J,Zs j=Real.exp (c j*shortVolume (L j))*Zs (j+1)*Real.exp (es j))
    (hd:∀ j<J,Zd j=Real.exp (c j*doubleVolume (L j))*Zd (j+1)*Real.exp (ed j))
    (hfinalS:Zs J=W.short n p)(hfinalD:Zd J=W.double n p):
    L 0=(∏ j∈range J,ratio j)*dyadicSide p ∧
    |rgDefect Zs Zd 0|≤2*Real.log (Real.exp (a/2)+D)+∑ j∈range J,|rgError es ed j|:=by
  have hw:(wilsonWeights (dyadicSide p) hbEff eW).defect≤a:=by rwa [wilsonWeights_defect]
  have h:=excess_threshold _ _ hw ha hE hbudget
  rw [actualBareWeights_defect W] at h
  have hlast:|rgDefect Zs Zd J|≤2*Real.log (Real.exp (a/2)+D):=by
    unfold rgDefect
    rw [hfinalS,hfinalD]
    change |W.defect n p|≤_
    simpa only [abs_of_nonneg (W.defect_nonneg n p)] using h.1
  exact ⟨by rw [←hL];exact rg_length_product L ratio J hcompat,
    finite_rg_budget Zs Zd L c es ed J hZs hZd hs hd hlast⟩

end TruthMines.Results.YangMills4DMassGap.SpectralExcess
end
