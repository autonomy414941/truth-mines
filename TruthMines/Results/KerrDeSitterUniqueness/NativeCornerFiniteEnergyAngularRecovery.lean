/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerLegendreCompleteness
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0StaticPLimit
import Mathlib.Tactic

/-! # Recovery of angular constancy without boundary smoothness

A smooth interior field whose actual angular derivatives have
integrable slices almost everywhere admits continuous representatives
on those angular intervals. Vanishing positive Legendre modes then
give angular constancy, first almost everywhere in time and then at
every interior point by continuity. No boundary derivatives or
smooth reflected extension are required.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff Interval
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem cornerInterior_sliceY_hasDeriv {h:OrbitPlane→ℝ}
    (hs:ContDiffOn ℝ ∞ h ((univ:Set ℝ)×ˢIoo 0 (Real.pi/2)))
    (s θ:ℝ)(hθ:θ∈Ioo 0 (Real.pi/2)):
    HasDerivAt (fun y=>h (s,y)) (orbD 1 h (s,θ)) θ:=by
  have hu:IsOpen ((univ:Set ℝ)×ˢIoo 0 (Real.pi/2)):=isOpen_univ.prod isOpen_Ioo
  have hmem:(s,θ)∈((univ:Set ℝ)×ˢIoo 0 (Real.pi/2)):=⟨mem_univ s,hθ⟩
  have hD:=((hs.contDiffAt (hu.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
  have H:=hD.comp_hasDerivAt θ ((hasDerivAt_const θ s).prodMk (hasDerivAt_id θ))
  exact H

/-- The actual interior slice is continuously extended using the
ordinary primitive of its integrable derivative, not by assuming
pointwise boundary values. -/
theorem cornerInterior_slice_continuous_extension {h:OrbitPlane→ℝ}
    (hs:ContDiffOn ℝ ∞ h ((univ:Set ℝ)×ˢIoo 0 (Real.pi/2)))
    (s:ℝ)(hi:IntervalIntegrable (fun θ=>orbD 1 h (s,θ)) volume 0 (Real.pi/2)):
    ∃f:ℝ→ℝ,Continuous f∧∀θ∈Ioo 0 (Real.pi/2),f θ=h (s,θ):=by
  let ℓ:=Real.pi/2
  let θ₀:=Real.pi/4
  have hθ₀:θ₀∈Ioo 0 ℓ:=⟨by dsimp [θ₀];positivity,by dsimp [θ₀,ℓ];linarith [Real.pi_pos]⟩
  let g:ℝ→ℝ:=fun θ=>orbD 1 h (s,θ)
  let g₀:ℝ→ℝ:=(Ioc 0 ℓ).indicator g
  have hgi:Integrable g₀:=(integrable_indicator_iff measurableSet_Ioc).mpr hi.1
  let f:ℝ→ℝ:=fun θ=>h (s,θ₀)+∫y in θ₀..θ,g₀ y
  have hsF:Continuous f:=continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b=>hgi.intervalIntegrable) θ₀)
  refine ⟨f,hsF,?_⟩
  intro θ hθ
  have hsub:uIcc θ₀ θ⊆Ioo 0 ℓ:=by
    intro y hy
    exact ⟨(lt_min hθ₀.1 hθ.1).trans_le hy.1,hy.2.trans_lt (max_lt hθ₀.2 hθ.2)⟩
  have hd(y:ℝ)(hy:y∈uIcc θ₀ θ):HasDerivAt (fun y=>h (s,y)) (g₀ y) y:=by
    have hy':y∈Ioo 0 ℓ:=hsub hy
    rw [show g₀ y=g y from indicator_of_mem (show y∈Ioc 0 ℓ from ⟨hy'.1,hy'.2.le⟩) _]
    exact cornerInterior_sliceY_hasDeriv hs s y hy'
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hgi.intervalIntegrable (a:=θ₀) (b:=θ))
  change h (s,θ₀)+(∫y in θ₀..θ,g₀ y)=h (s,θ)
  rw [H]
  ring

/-- Positive Legendre modes vanishing for almost every time
determine angular constancy everywhere on the open strip. -/
theorem cornerLegendre_angular_constant_of_ae_modes {h:OrbitPlane→ℝ}
    (hs:ContDiffOn ℝ ∞ h ((univ:Set ℝ)×ˢIoo 0 (Real.pi/2)))
    (hInt:∀ᵐ s:ℝ ∂volume,IntervalIntegrable (fun θ=>orbD 1 h (s,θ)) volume 0 (Real.pi/2))
    (hmode:∀j:ℕ,0<j→cornerLegendreMode h j=ᵐ[volume] fun _=>0):
    ∀s θ₁ θ₂:ℝ,θ₁∈Ioo 0 (Real.pi/2)→θ₂∈Ioo 0 (Real.pi/2)→h (s,θ₁)=h (s,θ₂):=by
  have hzero:∀ᵐ s:ℝ ∂volume,∀j:ℕ,0<j→cornerLegendreMode h j s=0:=by
    apply ae_all_iff.mpr
    intro j
    by_cases hj:0<j
    · exact (hmode j hj).mono fun s hz _=>hz
    · exact Eventually.of_forall (fun _ h=>False.elim (hj h))
  intro s θ₁ θ₂ h₁ h₂
  have hAE:(fun t=>h (t,θ₁))=ᵐ[volume]fun t=>h (t,θ₂):=by
    filter_upwards [hInt,hzero] with t ht hz
    obtain ⟨f,hf,he⟩:=cornerInterior_slice_continuous_extension hs t ht
    have H(j:ℕ)(hj:0<j):(∫θ in (0:ℝ)..Real.pi/2,Real.sin (2*θ)*cornerLegendreProfile j θ*f θ)=0:=by
      calc
        _=cornerLegendreMode h j t:=by
          unfold cornerLegendreMode
          simp only [intervalIntegral.integral_of_le (by positivity:0≤Real.pi/2),integral_Ioc_eq_integral_Ioo]
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioo (a:=0) (b:=Real.pi/2))] with θ hθ
          rw [he θ hθ]
        _=0:=hz j hj
    have HC:=cornerLegendre_slice_constant_of_positive_modes_zero hf.continuousOn H
    exact (he θ₁ h₁).symm.trans ((HC (Ioo_subset_Icc_self h₁)).trans
      ((HC (Ioo_subset_Icc_self h₂)).symm.trans (he θ₂ h₂)))
  have hcont(θ:ℝ)(hθ:θ∈Ioo 0 (Real.pi/2)):Continuous (fun t=>h (t,θ)):=by
    have H:MapsTo (fun t:ℝ=>(t,θ)) univ ((univ:Set ℝ)×ˢIoo 0 (Real.pi/2)):=
      fun t _=>⟨mem_univ t,hθ⟩
    exact continuousOn_univ.mp (hs.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn H)
  exact congrFun (Measure.eq_of_ae_eq hAE (hcont θ₁ h₁) (hcont θ₂ h₂)) s

theorem cornerLegendre_angular_derivative_zero_of_ae_modes {h:OrbitPlane→ℝ}
    (hs:ContDiffOn ℝ ∞ h ((univ:Set ℝ)×ˢIoo 0 (Real.pi/2)))
    (hInt:∀ᵐ s:ℝ ∂volume,IntervalIntegrable (fun θ=>orbD 1 h (s,θ)) volume 0 (Real.pi/2))
    (hmode:∀j:ℕ,0<j→cornerLegendreMode h j=ᵐ[volume] fun _=>0):
    ∀s θ:ℝ,θ∈Ioo 0 (Real.pi/2) → orbD 1 h (s,θ)=0:=by
  intro s θ hθ
  have he:(fun y=>h (s,y))=ᶠ[𝓝 θ] fun _=>h (s,θ):=by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with y hy
    exact cornerLegendre_angular_constant_of_ae_modes hs hInt hmode s y θ hy hθ
  rw [←(cornerInterior_sliceY_hasDeriv hs s θ hθ).deriv,he.deriv_eq,deriv_const]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
