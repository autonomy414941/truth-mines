/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenCornerDiskCover
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPointwiseGradientZero
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskCommonGradient
import Mathlib.Tactic

/-! # Compact decay on a fixed reflected chart

A local Poisson gradient subsequence and the true integral defect
identify the common gradient. Its almost-everywhere pointwise
zero limit removes any need to identify additive constants.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem fixed_reflectedChart_gradient_source_decay {U:Set E₂}(hU:IsOpen U)
    (D:NativeOpenCornerDiskCover U)(q sigma:ℕ→E₂→ℝ)
    (hs:∀n,ContDiff ℝ ∞ (sigma n))
    (hlocal:∀j,NativeCornerLocalDiskInputs q sigma (D.center j) (D.radius j))
    (hq:∀K:Set E₂,IsCompact K→K⊆U→∀ᶠ n in atTop,
      ∀z∈K,ContDiffAt ℝ ∞ (q n) z∧Laplacian.laplacian (q n) z≤0)
    (hpt:∀z∈U,z 1≠0→Tendsto (fun n=>planarGradient (sigma n) z) atTop (𝓝 0)):
    ∃ψ:ℕ→ℕ,StrictMono ψ ∧ ∀K:Set E₂,IsCompact K→K⊆U→
      Tendsto (fun n=>∫z in K,‖planarGradient (sigma (ψ n)) z‖) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫z in K,‖planarGradient (q (ψ n)) z‖) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫z in K,-Laplacian.laplacian (q (ψ n)) z) atTop (𝓝 0):=by
  obtain ⟨ψ,hψ,g,hgm,hg⟩:=exists_gradient_L1_disk_exhaustion q D.center D.radius D.positive
    (fun j=>(hlocal j).bounds)
  have hψT:Tendsto ψ atTop atTop:=hψ.tendsto_atTop
  let Q:=q∘ψ
  let S:=sigma∘ψ
  have hSs(n:ℕ):ContDiff ℝ ∞ (S n):=hs (ψ n)
  have hDisk(j:ℕ):
      (∀ᶠ n in atTop,IntegrableOn (fun z=>‖planarGradient (Q n) z‖) (ball (D.center j) (D.radius j))) ∧
      Tendsto (fun n=>∫z in ball (D.center j) (D.radius j),‖planarGradient (Q n) z‖) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫z in ball (D.center j) (D.radius j),‖planarGradient (S n) z‖) atTop (𝓝 0):=by
    let V:=ball (D.center j) (D.radius j)
    have hVU:V⊆U:=(ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [D.positive j]))).trans (D.enlarged j)
    obtain ⟨hgi,hqi,hqL⟩:=hg j
    obtain ⟨_,hSL⟩:=commonGradient_L1_limit_on Q S hSs (D.center j) (D.radius j) hgi hqi hqL
      (hψT.eventually (hlocal j).defectIntegrable) ((hlocal j).defectLimit.comp hψT)
    have hSi(n:ℕ):IntegrableOn (planarGradient (S n)) V:=
      (((planarGradient_smooth (hSs n)).continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall (D.center j) (D.radius j)))).mono_set ball_subset_closedBall
    have hSp:∀ᵐ z ∂volume.restrict V,Tendsto (fun n=>planarGradient (S n) z) atTop (𝓝 0):=by
      filter_upwards [ae_restrict_of_ae ae_euclidean_off_axis,
        ae_restrict_mem (show MeasurableSet V from measurableSet_ball)] with z hz hV
      exact (hpt z (hVU hV) hz).comp hψT
    obtain ⟨hz,hST⟩:=vector_L1_zero_of_ae_pointwise_zero_finite
      (show volume V≠⊤ from measure_ball_lt_top.ne) (fun n=>planarGradient (S n)) g hSi hgi hSL hSp
    have hErr(n:ℕ):(fun z=>‖planarGradient (Q n) z-g z‖)=ᵐ[volume.restrict V]
        (fun z=>‖planarGradient (Q n) z‖):=by
      filter_upwards [hz] with z hz
      rw [hz,sub_zero]
    exact ⟨hqi.mono fun n hn=>hn.congr (hErr n),
      hqL.congr fun n=>integral_congr_ae (hErr n),hST⟩
  have hQ(K:Set E₂)(hK:IsCompact K)(hKU:K⊆U):=
    D.eventually_integrable_tendsto_zero hK hKU (fun n z=>‖planarGradient (Q n) z‖)
      (fun _ _=>norm_nonneg _) (fun j=>(hDisk j).1) (fun j=>(hDisk j).2.1)
  have hS(K:Set E₂)(hK:IsCompact K)(hKU:K⊆U):=
    D.eventually_integrable_tendsto_zero hK hKU (fun n z=>‖planarGradient (S n) z‖)
      (fun _ _=>norm_nonneg _) (fun j=>Eventually.of_forall fun n=>by
        have hi:IntegrableOn (planarGradient (S n)) (ball (D.center j) (D.radius j)):=
          (((planarGradient_smooth (hSs n)).continuous.continuousOn.integrableOn_compact
            (isCompact_closedBall (D.center j) (D.radius j)))).mono_set ball_subset_closedBall
        exact hi.norm)
      (fun j=>(hDisk j).2.2)
  refine ⟨ψ,hψ,fun K hK hKU=>⟨(hS K hK hKU).2,(hQ K hK hKU).2,?_⟩⟩
  exact compact_source_mass_vanish_of_gradient_L1 hU Q
    (fun L hL hLU=>hψT.eventually (hq L hL hLU))
    (fun L hL hLU=>(hQ L hL hLU).1) (fun L hL hLU=>(hQ L hL hLU).2) hK hKU

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
