/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskCommonGradientWeakLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-! # Vanishing compact gradient limits in the nonescaping cases

On a genuine compact set, a strong vector L¹ limit and an a.e.
pointwise zero limit agree in measure. The actual gradient mass
therefore vanishes. The existing compact test identity then gives
vanishing nonnegative source mass from vanishing local gradient
mass, without an assumption on the unnormalized scalar values.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem vector_L1_zero_of_ae_pointwise_zero_finite {K:Set Plane}(hK:volume K≠⊤)
    (f:ℕ→Plane→Plane)(g:Plane→Plane)(hf:∀n,IntegrableOn (f n) K)
    (hg:IntegrableOn g K)
    (hL:Tendsto (fun n=>∫z in K,‖f n z-g z‖) atTop (𝓝 0))
    (hpt:∀ᵐ z ∂volume.restrict K,Tendsto (fun n=>f n z) atTop (𝓝 (0:Plane))):
    g=ᵐ[volume.restrict K] (fun _=>0) ∧
      Tendsto (fun n=>∫z in K,‖f n z‖) atTop (𝓝 0):=by
  let μ:Measure Plane:=volume.restrict K
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr hK
  have h0:TendstoInMeasure μ f atTop (fun _=>0):=
    tendstoInMeasure_of_tendsto_ae (fun n=>(hf n).aestronglyMeasurable) hpt
  have h1:TendstoInMeasure μ f atTop g:=by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
    have E(n:ℕ):eLpNorm (f n-g) 1 μ=ENNReal.ofReal (∫z in K,‖f n z-g z‖):=by
      have I:Integrable (f n-g) μ:=(hf n).sub hg
      rw [eLpNorm_one_eq_lintegral_enorm I.aestronglyMeasurable,
        ←ofReal_integral_norm_eq_lintegral_enorm I]
      rfl
    simp_rw [E]
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL
  have hz:g=ᵐ[μ] fun _=>0:=tendstoInMeasure_ae_unique h1 h0
  exact ⟨hz,hL.congr fun n=>integral_congr_ae (by filter_upwards [hz] with z hz;rw [hz,sub_zero])⟩

theorem vector_L1_zero_of_ae_pointwise_zero {K:Set Plane}(hK:IsCompact K)
    (f:ℕ→Plane→Plane)(g:Plane→Plane)(hf:∀n,IntegrableOn (f n) K)
    (hg:IntegrableOn g K)
    (hL:Tendsto (fun n=>∫z in K,‖f n z-g z‖) atTop (𝓝 0))
    (hpt:∀ᵐ z ∂volume.restrict K,Tendsto (fun n=>f n z) atTop (𝓝 (0:Plane))):
    g=ᵐ[volume.restrict K] (fun _=>0) ∧
      Tendsto (fun n=>∫z in K,‖f n z‖) atTop (𝓝 0):=
  vector_L1_zero_of_ae_pointwise_zero_finite hK.measure_ne_top f g hf hg hL hpt

theorem compact_source_mass_vanish_of_gradient_L1 {U:Set Plane}(hU:IsOpen U)
    (q:ℕ→Plane→ℝ)
    (hq:∀K:Set Plane,IsCompact K→K⊆U→∀ᶠ n in atTop,
      ∀z∈K,ContDiffAt ℝ ∞ (q n) z∧Laplacian.laplacian (q n) z≤0)
    (hi:∀K:Set Plane,IsCompact K→K⊆U→∀ᶠ n in atTop,
      IntegrableOn (fun z=>‖planarGradient (q n) z‖) K)
    (hL:∀K:Set Plane,IsCompact K→K⊆U→
      Tendsto (fun n=>∫z in K,‖planarGradient (q n) z‖) atTop (𝓝 0))
    {K:Set Plane}(hK:IsCompact K)(hKU:K⊆U):
    Tendsto (fun n=>∫z in K,-Laplacian.laplacian (q n) z) atTop (𝓝 0):=by
  have hzero(z:Plane):planarGradient (fun _=>0) z=0:=by
    ext i
    simp [planarGradient,partialDeriv]
  apply compact_source_mass_vanish_of_common_gradient_L1 hU (fun _ _=>0) q (fun _=>0)
    (fun _=>contDiff_const) hq
    (fun L hLc _=>integrableOn_zero (s:=L))
    (fun _ _ _=>by simp)
  · intro L hLc hLU
    simpa only [hzero,sub_zero] using hi L hLc hLU
  · intro L hLc hLU
    simpa only [hzero,sub_zero] using hL L hLc hLU
  · exact EventuallyEq.rfl
  · exact hK
  · exact hKU

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
