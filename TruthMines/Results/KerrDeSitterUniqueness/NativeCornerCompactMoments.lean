/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerDiskCoverIntegral
import Mathlib.Tactic

/-! # Local corner data on every compact subset of either patch

The finite subcover transfers the ordinary positive moments and both
actual gradient-defect limits. The common gradient convergence also
transfers to every compact subset of either strip.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem cornerLocalDiskInputs_compact_moments {l u:ℝ}
    (D:NativeCornerStripDiskCover l u)(q sigma:ℕ→E₂→ℝ)
    (hlocal:∀j,NativeCornerLocalDiskInputs q sigma (D.center j) (D.radius j))
    {K:Set E₂}(hK:IsCompact K)(hKD:K⊆nativeCornerStrip l u):
    ∃A N B:ℝ,0≤A∧0≤N∧0≤B∧∀ᶠ n in atTop,
      (IntegrableOn (fun z=>|Laplacian.laplacian (q n) z|) K ∧
        (∫z in K,|Laplacian.laplacian (q n) z|)≤A)∧
      (IntegrableOn (fun z=>‖planarGradient (q n) z‖) K ∧
        (∫z in K,‖planarGradient (q n) z‖)≤N)∧
      (IntegrableOn (fun z=>‖planarGradient (q n) z‖^(3/2:ℝ)) K ∧
        (∫z in K,‖planarGradient (q n) z‖^(3/2:ℝ))≤B):=by
  obtain ⟨A,hA,hS⟩:=D.eventually_integral_bound hK hKD
    (fun n z=>|Laplacian.laplacian (q n) z|) (fun _ _=>abs_nonneg _) (fun j=>(hlocal j).sourceMoment)
  obtain ⟨N,hN,hG⟩:=D.eventually_integral_bound hK hKD
    (fun n z=>‖planarGradient (q n) z‖) (fun _ _=>norm_nonneg _) (fun j=>(hlocal j).gradientMass)
  obtain ⟨B,hB,hP⟩:=D.eventually_integral_bound hK hKD
    (fun n z=>‖planarGradient (q n) z‖^(3/2:ℝ))
    (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _) (fun j=>(hlocal j).gradientMoment)
  exact ⟨A,N,B,hA,hN,hB,hS.and (hG.and hP)⟩

theorem cornerLocalDiskInputs_compact_defect {l u:ℝ}
    (D:NativeCornerStripDiskCover l u)(q sigma:ℕ→E₂→ℝ)
    (hlocal:∀j,NativeCornerLocalDiskInputs q sigma (D.center j) (D.radius j))
    {K:Set E₂}(hK:IsCompact K)(hKD:K⊆nativeCornerStrip l u):
    let f:=fun n z=>‖planarGradient (q n) z-planarGradient (sigma n) z‖
    ((∀ᶠ n in atTop,IntegrableOn (f n) K)∧Tendsto (fun n=>∫z in K,f n z) atTop (𝓝 0))∧
    ((∀ᶠ n in atTop,IntegrableOn (fun z=>f n z^2) K)∧
      Tendsto (fun n=>∫z in K,f n z^2) atTop (𝓝 0)):=by
  dsimp only
  exact ⟨D.eventually_integrable_tendsto_zero hK hKD _ (fun _ _=>norm_nonneg _)
    (fun j=>(hlocal j).defectIntegrable) (fun j=>(hlocal j).defectLimit),
    D.eventually_integrable_tendsto_zero hK hKD _ (fun _ _=>sq_nonneg _)
      (fun j=>(hlocal j).defectSquareIntegrable) (fun j=>(hlocal j).defectSquareLimit)⟩

theorem cornerCommonGradient_compact {l u:ℝ}
    (D:NativeCornerStripDiskCover l u)(q sigma:ℕ→E₂→ℝ)(ψ:ℕ→ℕ)(g:E₂→E₂)
    (hlocal:∀j,CommonGradientDiskLimit q sigma ψ g (D.center j) (D.radius j))
    {K:Set E₂}(hK:IsCompact K)(hKD:K⊆nativeCornerStrip l u):
    let f:=fun n z=>‖planarGradient (sigma (ψ n)) z-g z‖
    (∀ᶠ n in atTop,IntegrableOn (f n) K)∧Tendsto (fun n=>∫z in K,f n z) atTop (𝓝 0):=by
  dsimp only
  exact D.eventually_integrable_tendsto_zero hK hKD _ (fun _ _=>norm_nonneg _)
    (fun j=>Eventually.of_forall (hlocal j).commonIntegrable) (fun j=>(hlocal j).commonLimit)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
