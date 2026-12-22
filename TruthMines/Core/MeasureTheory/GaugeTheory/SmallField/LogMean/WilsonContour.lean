/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.LogMean.Equivariance
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockSpin.Holonomy
import Mathlib.Tactic.Group

/-!
# Small-field averaged contours for the native periodic Wilson lattice

The actual rectangular detours have common endpoints. The explicit
non-Abelian Stokes theorem and the small-curvature product chart give
the inputs for the intrinsic mean; endpoint gauge covariance holds
for the genuine lattice gauge transformation.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.LogMean

open scoped Matrix.Norms.L2Operator Real Matrix BigOperators ContinuousFunctionalCalculus
open NormedSpace Set Matrix

local notation "Mat" => (fun N : ℕ => Matrix (Fin N) (Fin N) ℂ)


/-- The actual Wilson detour from x to x+aμ, first moving bν, then aμ,
and finally returning along the reverse ν-path. -/
def wilsonDetourHolonomy {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x : Site4D L) (μ ν : Fin 4) (a b : ℕ) : SUN N :=
  straightHolonomy U ν b x *
    straightHolonomy U μ a (shiftSiteN x ν b) *
    (straightHolonomy U ν b (shiftSiteN x μ a))⁻¹

theorem wilsonDetourHolonomy_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (U : GaugeConfig N L) (x : Site4D L)
    (μ ν : Fin 4) (a b : ℕ) :
    wilsonDetourHolonomy (gaugeTransform g U) x μ ν a b =
      g x * wilsonDetourHolonomy U x μ ν a b * (g (shiftSiteN x μ a))⁻¹ := by
  simp only [wilsonDetourHolonomy,straightHolonomy_gaugeTransform,_root_.mul_inv_rev,inv_inv]
  rw [shiftSiteN_comm x ν μ b a]
  group

theorem rectangleHolonomy_eq_straight_mul_detour_inv {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x : Site4D L) (μ ν : Fin 4) (a b : ℕ) :
    rectangleHolonomy U x μ ν a b =
      straightHolonomy U μ a x * (wilsonDetourHolonomy U x μ ν a b)⁻¹ := by
  unfold rectangleHolonomy wilsonDetourHolonomy
  group

private theorem rectangleHolonomy_swap {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x : Site4D L) (μ ν : Fin 4) (a b : ℕ) :
    rectangleHolonomy U x μ ν a b = (rectangleHolonomy U x ν μ b a)⁻¹ := by
  unfold rectangleHolonomy
  group

private theorem sunLogWithin_rectangle_of_fine_curvature_lt {N : ℕ} {L : Fin 4 → ℕ}
    {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128) (hε : 0 ≤ ε) (hεs : ε ≤ 1/16)
    (U : GaugeConfig N L) (x : Site4D L) {μ ν : Fin 4} (hmn : μ < ν) (a b : ℕ)
    (hp : ∀ p : Plaquette4D L, sunLogWithin ε 1 (plaquetteHolonomy U p))
    (harea : ((a*b : ℕ) : ℝ)*ε ≤ ρ/2) :
    sunLogWithin ρ 1 (rectangleHolonomy U x μ ν a b) := by
  rw [rectangleHolonomy_eq_ordered_surface_product U x hmn a b]
  refine sunLogWithin_product hρ hsmall hε hεs _ ?_ ?_
  · intro u hu
    obtain ⟨i,hi,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
    let z := shiftSiteN x μ i
    let G := straightHolonomy U μ i x * straightHolonomy U ν j z
    let p : Plaquette4D L := ⟨(shiftSiteN z ν j, μ, ν), hmn⟩
    simpa only [G,p,z,mul_one,mul_inv_cancel] using sunLogWithin_mul_mul G G⁻¹ (hp p)
  · simpa [List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm] using harea

/-- The explicit non-Abelian Stokes word puts the rectangle in the small
trace sector whenever its area times the input plaquette radius is small. -/
theorem sunLogWithin_rectangle_of_fine_curvature {N : ℕ} {L : Fin 4 → ℕ}
    {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128) (hε : 0 ≤ ε) (hεs : ε ≤ 1/16)
    (U : GaugeConfig N L) (x : Site4D L) {μ ν : Fin 4} (hmn : μ ≠ ν) (a b : ℕ)
    (hp : ∀ p : Plaquette4D L, sunLogWithin ε 1 (plaquetteHolonomy U p))
    (harea : ((a*b : ℕ) : ℝ)*ε ≤ ρ/2) :
    sunLogWithin ρ 1 (rectangleHolonomy U x μ ν a b) := by
  rcases lt_or_gt_of_ne hmn with h | h
  · exact sunLogWithin_rectangle_of_fine_curvature_lt hρ hsmall hε hεs U x h a b hp harea
  · rw [rectangleHolonomy_swap U x μ ν a b]
    simpa only [inv_one] using sunLogWithin_inv
      (sunLogWithin_rectangle_of_fine_curvature_lt hρ hsmall hε hεs U x h b a hp
        (by rw [Nat.mul_comm b a]; exact harea))

theorem sunLogWithin_wilsonDetour {N : ℕ} {L : Fin 4 → ℕ} {ρ : ℝ}
    (U : GaugeConfig N L) (x : Site4D L) (μ ν : Fin 4) (a b : ℕ)
    (h : sunLogWithin ρ 1 (rectangleHolonomy U x μ ν a b)) :
    sunLogWithin ρ (straightHolonomy U μ a x) (wilsonDetourHolonomy U x μ ν a b) := by
  rw [rectangleHolonomy_eq_straight_mul_detour_inv] at h
  have h' := sunLogWithin_mul_mul (1 : SUN N) (straightHolonomy U μ a x) (sunLogWithin_inv h)
  simpa only [inv_one,one_mul,_root_.mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one] using h'

/-- The actual local Wilson averaged contour for a finite rectangular-detour
family with common endpoints. The radius assumptions follow from the
native plaquette criterion, not from an assumption that the mean exists. -/
noncomputable def wilsonDetourMean {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (U : GaugeConfig N L) (x : Site4D L) (μ : Fin 4) (a : ℕ)
    (ν : ι → Fin 4) (b : ι → ℕ)
    (hR : ∀ i, sunLogWithin ρ 1 (rectangleHolonomy U x μ (ν i) a (b i))) : SUN N :=
  sunLogMean hρ hsmall w hw hwsum (straightHolonomy U μ a x)
    (fun i => wilsonDetourHolonomy U x μ (ν i) a (b i))
    (fun i => sunLogWithin_wilsonDetour U x μ (ν i) a (b i) (hR i))

theorem rectangleHolonomy_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (U : GaugeConfig N L) (x : Site4D L)
    (μ ν : Fin 4) (a b : ℕ) :
    rectangleHolonomy (gaugeTransform g U) x μ ν a b =
      g x * rectangleHolonomy U x μ ν a b * (g x)⁻¹ := by
  simp only [rectangleHolonomy_eq_straight_mul_detour_inv,straightHolonomy_gaugeTransform,
    wilsonDetourHolonomy_gaugeTransform]
  group

theorem sunLogWithin_rectangle_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} {ρ : ℝ}
    (g : Site4D L → SUN N) (U : GaugeConfig N L) (x : Site4D L)
    (μ ν : Fin 4) (a b : ℕ) (hR : sunLogWithin ρ 1 (rectangleHolonomy U x μ ν a b)) :
    sunLogWithin ρ 1 (rectangleHolonomy (gaugeTransform g U) x μ ν a b) := by
  rw [rectangleHolonomy_gaugeTransform]
  simpa only [mul_one,mul_inv_cancel] using sunLogWithin_mul_mul (g x) (g x)⁻¹ hR

theorem wilsonDetourMean_gaugeTransform {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (g : Site4D L → SUN N) (U : GaugeConfig N L) (x : Site4D L) (μ : Fin 4) (a : ℕ)
    (ν : ι → Fin 4) (b : ι → ℕ)
    (hR : ∀ i, sunLogWithin ρ 1 (rectangleHolonomy U x μ (ν i) a (b i))) :
    wilsonDetourMean hρ hsmall w hw hwsum (gaugeTransform g U) x μ a ν b
      (fun i => sunLogWithin_rectangle_gaugeTransform g U x μ (ν i) a (b i) (hR i)) =
      g x * wilsonDetourMean hρ hsmall w hw hwsum U x μ a ν b hR * (g (shiftSiteN x μ a))⁻¹ := by
  let T := gaugeTransform g U
  let C := straightHolonomy U μ a x
  let D := straightHolonomy T μ a x
  let u (i : ι) := wilsonDetourHolonomy U x μ (ν i) a (b i)
  let v (i : ι) := wilsonDetourHolonomy T x μ (ν i) a (b i)
  let h := (g (shiftSiteN x μ a))⁻¹
  have hC : D = g x*C*h := straightHolonomy_gaugeTransform g U μ a x
  have hU (i : ι) : v i = g x*u i*h := wilsonDetourHolonomy_gaugeTransform g U x μ (ν i) a (b i)
  have hu i : sunLogWithin ρ C (u i) := sunLogWithin_wilsonDetour U x μ (ν i) a (b i) (hR i)
  have hv i : sunLogWithin ρ D (v i) := sunLogWithin_wilsonDetour T x μ (ν i) a (b i)
    (sunLogWithin_rectangle_gaugeTransform g U x μ (ν i) a (b i) (hR i))
  change sunLogMean hρ hsmall w hw hwsum D v hv =
    g x * sunLogMean hρ hsmall w hw hwsum C u hu * h
  have huSpec := sunLogMean_spec hρ hsmall w hw hwsum C u hu
  have hvSpec := sunLogMean_spec hρ hsmall w hw hwsum D v hv
  let M := sunLogMean hρ hsmall w hw hwsum C u hu
  have hNear : sunLogWithin (4*ρ) C M := sunLogWithin_mono (by linarith) huSpec.1
  symm
  refine hvSpec.2.2.2 _ ?_ ?_
  · rw [hC]
    exact sunLogWithin_mul_mul (g x) h hNear
  · have hv' : v = fun i => g x * u i * h := funext hU
    rw [hv',sunFederbushResidual_mul_mul hρ hsmall u w hu hNear (g x) h]
    have hz : sunFederbushResidual w u M = 0 := huSpec.2.1
    rw [hz,mul_zero,zero_mul]

/-- A directly callable averaged contour on native Wilson inputs.
The radius requirement is the sum bound from the actual elementary
plaquette chart and the area of the detour rectangle. -/
noncomputable def wilsonDetourMeanSmallField {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    {ι : Type*} [Fintype ι] {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128)
    (hε : 0 ≤ ε) (hεs : ε ≤ 1/16)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (U : GaugeConfig N L) (x : Site4D L) (μ : Fin 4) (a : ℕ)
    (ν : ι → Fin 4) (b : ι → ℕ) (hne : ∀ i, μ ≠ ν i)
    (hp : ∀ p : Plaquette4D L, sunLogWithin ε 1 (plaquetteHolonomy U p))
    (harea : ∀ i, ((a*b i : ℕ) : ℝ)*ε ≤ ρ/2) : SUN N :=
  wilsonDetourMean hρ hsmall w hw hwsum U x μ a ν b
    (fun i => sunLogWithin_rectangle_of_fine_curvature hρ hsmall hε hεs U x (hne i) a (b i) hp (harea i))

/-- The small-field condition on the native Wilson curvature survives
an arbitrary site gauge change, with its original radius. -/
theorem sunLogWithin_plaquette_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} {ε : ℝ}
    (g : Site4D L → SUN N) (U : GaugeConfig N L) (p : Plaquette4D L)
    (hp : sunLogWithin ε 1 (plaquetteHolonomy U p)) :
    sunLogWithin ε 1 (plaquetteHolonomy (gaugeTransform g U) p) := by
  rw [plaquetteHolonomy_gaugeTransform]
  simpa only [mul_one,mul_inv_cancel] using sunLogWithin_mul_mul (g p.1.1) (g p.1.1)⁻¹ hp

/-- Gauge covariance of the actual averaged contour under the directly
checkable small-curvature input condition. -/
theorem wilsonDetourMeanSmallField_gaugeTransform {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    {ι : Type*} [Fintype ι] {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128)
    (hε : 0 ≤ ε) (hεs : ε ≤ 1/16) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hwsum : ∑ i, w i = 1) (g : Site4D L → SUN N)
    (U : GaugeConfig N L) (x : Site4D L) (μ : Fin 4) (a : ℕ)
    (ν : ι → Fin 4) (b : ι → ℕ) (hne : ∀ i, μ ≠ ν i)
    (hp : ∀ p : Plaquette4D L, sunLogWithin ε 1 (plaquetteHolonomy U p))
    (harea : ∀ i, ((a*b i : ℕ) : ℝ)*ε ≤ ρ/2) :
    wilsonDetourMeanSmallField hρ hsmall hε hεs w hw hwsum (gaugeTransform g U) x μ a ν b hne
        (fun p => sunLogWithin_plaquette_gaugeTransform g U p (hp p)) harea =
      g x * wilsonDetourMeanSmallField hρ hsmall hε hεs w hw hwsum U x μ a ν b hne hp harea *
        (g (shiftSiteN x μ a))⁻¹ := by
  unfold wilsonDetourMeanSmallField
  exact wilsonDetourMean_gaugeTransform hρ hsmall w hw hwsum g U x μ a ν b
    (fun i => sunLogWithin_rectangle_of_fine_curvature hρ hsmall hε hεs U x (hne i) a (b i) hp (harea i))

end TruthMines.Core.MeasureTheory.GaugeTheory.LogMean
