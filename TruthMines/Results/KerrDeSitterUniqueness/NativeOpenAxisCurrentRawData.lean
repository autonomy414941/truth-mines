/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisCurrentGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisRegularEnergy

/-! # Raw actual current inputs on an ordinary-axis half disk

The previously proved signed-disk regular energy estimate controls
the true matched lapse gradient and physical twist energy on the
smaller positive half disk. The reference logarithm is an arbitrary
constant here: subtracting its half leaves the scalar gradient
unchanged. Smoothness of the current on the larger reflected disk
uses the actual geometric margins. No bound for the density or its
gradient, nor for an integral of the entire current, is assumed or
deduced in this module.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped ContDiff Topology BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The matching scale is constant in this fixed chart. -/
theorem nativeOpenAxisMatchedLogLapse_gradient (S : Space) (north : Bool)
    (c m : ℝ) (z : E₂) :
    planarGradient (nativeOpenAxisMatchedLogLapse S north c m) z=
      planarGradient (nativeAxisLogLapse S∘nativeOpenAxisChart S north c) z := by
  have E : nativeOpenAxisMatchedLogLapse S north c m=
      fun w=>(nativeAxisLogLapse S∘nativeOpenAxisChart S north c) w-m/2 := rfl
  rw [E]
  unfold planarGradient
  congr 1
  funext i
  unfold partialDeriv
  rw [fderiv_sub_const]

/-- Actual raw half-disk inputs for the matched ordinary-axis current.
All geometric and family normalization conditions are explicit. The
constant is uniform even with respect to the real reference log m. -/
theorem nativeOpenAxis_matched_current_raw_data {r0 δ B Mmax : ℝ}
    (hr : 0<r0) (hry : r0≤Real.pi/2) (hrδ : r0≤δ) (hδ : 0<δ)
    (hδπ : δ<Real.pi) (hB : 0≤B) (hMmax : 0≤Mmax) :
    ∃N≥0, ∀ (S : Space) (T : GlobalTwist S) (north : Bool) (c m : ℝ),
      r0≤S.μ*Real.pi/2 →
      r0/4≤c → c≤S.μ*Real.pi-r0/4 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B (r0/4)≤Mmax →
      let R:=r0/2048
      let G:=nativeOpenAxisMatchedCurrent S T north c m
      let a:=nativeOpenAxisMatchedLogLapse S north c m
      let V:=targetTwistEnergy S.μ (actualTargetBackground S T)∘nativeOpenAxisChart S north c
      let A:=ball (0:E₂) (2*R) ∩ {z:E₂|0<z 1}
      ContDiffOn ℝ ∞ G (ball 0 (3*R)) ∧
      (IntegrableOn (fun z=>‖planarGradient a z‖^2) A ∧
        (∫z in A,‖planarGradient a z‖^2)≤N) ∧
      (IntegrableOn V A ∧ (∫z in A,V z)≤N) := by
  obtain ⟨N,hN,Hreg⟩:=nativeOpenAxis_regular_disk_energy_bounds hr hry hrδ hδ hδπ hB hMmax
  refine ⟨N,hN,?_⟩
  intro S T north c m hrx hc hc' hb hMM
  let R:=r0/2048
  let R₀:=r0/128
  let K:=ball (0:E₂) (3*R₀)
  let A:=ball (0:E₂) (2*R) ∩ {z:E₂|0<z 1}
  let a₀:=nativeAxisLogLapse S∘nativeOpenAxisChart S north c
  let a:=nativeOpenAxisMatchedLogLapse S north c m
  let V:=targetTwistEnergy S.μ (actualTargetBackground S T)∘nativeOpenAxisChart S north c
  obtain ⟨_,_,_,ia,_,iV,_,ba,_,bV⟩:=Hreg S T north c hrx hc hc' hb hMM
  change IntegrableOn (fun z=>‖planarGradient a₀ z‖^2) K at ia
  change IntegrableOn V K at iV
  change (∫z in K,‖planarGradient a₀ z‖^2)≤N at ba
  change (∫z in K,V z)≤N at bV
  have hsub:A⊆K:=fun z hz=>(ball_subset_ball (by dsimp [R,R₀];linarith [hr])) hz.1
  have ha : (fun z=>‖planarGradient a z‖^2)=(fun z=>‖planarGradient a₀ z‖^2) := by
    funext z
    rw [nativeOpenAxisMatchedLogLapse_gradient S north c m z]
  have hV0(z:E₂):0≤V z:=by
    change 0≤targetTwistEnergy S.μ (actualTargetBackground S T) (nativeOpenAxisChart S north c z)
    rw [targetTwistEnergy_eq_sum_B]
    exact Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hdom:ball (0:E₂) (3*R)⊆nativeOpenAxisChartDomain S c Real.pi:=by
    intro z hz
    have hn:‖z‖<3*R:=by simpa only [mem_ball,dist_zero_right] using hz
    have hx:=abs_lt.mp ((microscopic_coordinate_abs_le z 0).trans_lt hn)
    have hy:|z 1|<3*R:=(microscopic_coordinate_abs_le z 1).trans_lt hn
    change 0<c+z 0∧c+z 0<S.μ*Real.pi∧|z 1|<Real.pi
    dsimp [R] at hx hy
    exact ⟨by linarith [hc,hr],by linarith [hc',hr],by linarith [hry,hr]⟩
  change ContDiffOn ℝ ∞ (nativeOpenAxisMatchedCurrent S T north c m) (ball 0 (3*R))∧
    (IntegrableOn (fun z=>‖planarGradient a z‖^2) A∧
      (∫z in A,‖planarGradient a z‖^2)≤N)∧
    (IntegrableOn V A∧(∫z in A,V z)≤N)
  refine ⟨fun z hz=>(nativeOpenAxisMatchedCurrent_smoothAt S T north c m (hdom hz)).contDiffWithinAt,?_,?_⟩
  · rw [ha]
    exact ⟨ia.mono_set hsub,
      (setIntegral_mono_set ia (Eventually.of_forall (fun z=>sq_nonneg ‖planarGradient a₀ z‖))
        hsub.eventuallySubset).trans ba⟩
  · exact ⟨iV.mono_set hsub,(setIntegral_mono_set iV (Eventually.of_forall hV0)
      hsub.eventuallySubset).trans bV⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
