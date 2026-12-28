-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.MeasureTheory.RestrictedWeilCutoff

/-! # The exact Weil measure from a full-measure product chart and shell

The exceptional complement is treated with the existing normalized cutoff,
so no quotient nullity is assumed. On the full-measure chart the shell
indicator has its true constant subgroup mass. -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical ENNReal
open TruthMines.Core.MeasureTheory.Weil
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Results.GL4BeyondEndoscopy

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]

/-- An equivariantly selected subgroup coordinate on an ambient full-measure
chart gives the actual normalized Weil quotient by restricting to a shell.
The cutoff on its invariant exceptional complement is harmless because that
complement is genuinely null for the ambient measure. -/
theorem quotientMeasureLCSC_eq_shell_restriction_mem4 (H : Subgroup G)
    (hH : IsClosed (H : Set G)) (μ : Measure G) [SigmaFinite μ] [IsMulLeftInvariant μ]
    (η : Measure H) [η.IsHaarMeasure] [η.IsMulRightInvariant]
    (D : Set G) (hD : MeasurableSet D) (hfull : ∀ᵐ g ∂μ, g ∈ D)
    (hstable : ∀ (u : H) (g : G), u.val*g ∈ D ↔ g ∈ D)
    (χ : G → H) (hχ : Measurable χ)
    (B : Set H) (hB : MeasurableSet B)
    (heq : ∀ (u : H) (g : G), g ∈ D → (χ (u.val*g) ∈ B ↔ u*χ g ∈ B)) (hB₀ : η B ≠ 0) (hBtop : η B ≠ ∞) :
    quotientMeasureLCSC H μ η hH =
      (η B)⁻¹ • ((μ.restrict (χ ⁻¹' B)).map (inverseCoset H)) := by
  let : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology H :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : H → G)).secondCountableTopology
  let : BorelSpace H := Subtype.borelSpace _
  obtain ⟨c,hc,hfin,hc1⟩ := exists_finite_normalizedCutoff H η hH
  let a := (η B)⁻¹
  let E : Set G := χ ⁻¹' B
  have hE : MeasurableSet E := hχ hB
  let k : G → ℝ≥0∞ := fun g => if g ∈ D then E.indicator (fun _ => a) g else c g
  have hk : Measurable k := Measurable.ite hD (measurable_const.indicator hE) hc
  have hk1 (g : G) : ∫⁻ u : H, k (u.val*g) ∂η = 1 := by
    by_cases hg : g ∈ D
    · have hpoint (u : H) : k (u.val*g) = B.indicator (fun _ => a) (u*χ g) := by
        rw [show k (u.val*g) = E.indicator (fun _ => a) (u.val*g) by simp [k,(hstable u g).mpr hg]]
        by_cases hu : u*χ g ∈ B
        · have hu' : u.val*g ∈ E := by exact (heq u g hg).mpr hu
          rw [Set.indicator_of_mem hu',Set.indicator_of_mem hu]
        · have hu' : u.val*g ∉ E := by exact mt (heq u g hg).mp hu
          rw [Set.indicator_of_notMem hu',Set.indicator_of_notMem hu]
      calc
        _ = ∫⁻ u : H, B.indicator (fun _ => a) (u*χ g) ∂η := lintegral_congr hpoint
        _ = ∫⁻ u : H, B.indicator (fun _ => a) u ∂η :=
          (measurePreserving_mul_right η (χ g)).lintegral_comp (measurable_const.indicator hB)
        _ = a * η B := by rw [lintegral_indicator_const hB]
        _ = 1 := ENNReal.inv_mul_cancel hB₀ hBtop
    · have hpoint (u : H) : k (u.val*g) = c (u.val*g) := by simp [k,mt (hstable u g).mp hg]
      exact (lintegral_congr hpoint).trans (hc1 g)
  have hkae : k =ᵐ[μ] E.indicator (fun _ => a) := by
    filter_upwards [hfull] with g hg
    simp [k,hg]
  have Hq := quotientMeasureLCSC_eq_cutoff H μ η hH hk hk1
  rw [withDensity_congr_ae hkae,withDensity_indicator hE,withDensity_const,
    Measure.map_smul] at Hq
  · exact Hq.symm
  · exact (measurable_inverseCoset H).aemeasurable


/-- Exact shell-cutoff theorem for a genuinely equivariant subgroup coordinate. -/
theorem quotientMeasureLCSC_eq_shell_restriction4 (H : Subgroup G)
    (hH : IsClosed (H : Set G)) (μ : Measure G) [SigmaFinite μ] [IsMulLeftInvariant μ]
    (η : Measure H) [η.IsHaarMeasure] [η.IsMulRightInvariant]
    (D : Set G) (hD : MeasurableSet D) (hfull : ∀ᵐ g ∂μ, g ∈ D)
    (hstable : ∀ (u : H) (g : G), u.val*g ∈ D ↔ g ∈ D)
    (χ : G → H) (hχ : Measurable χ)
    (heq : ∀ (u : H) (g : G), g ∈ D → χ (u.val*g) = u*χ g)
    (B : Set H) (hB : MeasurableSet B) (hB₀ : η B ≠ 0) (hBtop : η B ≠ ∞) :
    quotientMeasureLCSC H μ η hH =
      (η B)⁻¹ • ((μ.restrict (χ ⁻¹' B)).map (inverseCoset H)) :=
  quotientMeasureLCSC_eq_shell_restriction_mem4 H hH μ η D hD hfull hstable χ hχ B hB
    (fun u g hg => by rw [heq u g hg]) hB₀ hBtop

end TruthMines.Results.GL4BeyondEndoscopy
