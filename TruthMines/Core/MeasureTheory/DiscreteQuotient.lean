/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.WeilIntegration
public import TruthMines.Core.NumberTheory.Arith.Thesis.Unfold

/-!
# Exact Borel domains for discrete homogeneous spaces

A discrete subgroup of a locally compact second-countable group has a
measurable exact left fundamental domain by the existing tiling theorem.
Use the common left fiber average with counting measure. This permits a genuine
quotient measure induced by Haar on an adelic group even though its
archimedean factors do not admit compact open subgroups.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function MeasureTheory Topology
open scoped ENNReal
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.CompactOpenWeil

namespace TruthMines.Core.MeasureTheory.DiscreteQuotient

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) [DiscreteTopology H]

/-- A discrete subgroup has a Borel transversal with exactly one point
in each left coset, not merely an almost-everywhere fundamental domain. -/
theorem exists_exactDomain :
    ∃ D : Set G, MeasurableSet D ∧ ∀ g : G, ∃! u : H, (u : G)*g ∈ D := by
  obtain ⟨D,_,hD,huniq⟩ := TruthMines.Core.NumberTheory.Arith.Thesis.tile H
    (Set.univ : Set G) MeasurableSet.univ (fun _ => ⟨1,Set.mem_univ _⟩)
  exact ⟨D,hD,huniq⟩

/-- Chosen exact measurable fundamental domain for a discrete subgroup. -/
def exactDomain : Set G := (exists_exactDomain H).choose

theorem measurableSet_exactDomain : MeasurableSet (exactDomain H) :=
  (exists_exactDomain H).choose_spec.1

theorem exactDomain_unique (g : G) : ∃! u : H, (u : G)*g ∈ exactDomain H :=
  (exists_exactDomain H).choose_spec.2 g

theorem isFundamentalDomain_exactDomain (μ : Measure G) :
    IsFundamentalDomain H (exactDomain H) μ :=
  IsFundamentalDomain.mk' (measurableSet_exactDomain H).nullMeasurableSet (exactDomain_unique H)

/-- The quotient measure with counting measure along the discrete
subgroup, obtained by restricting ambient measure to an exact domain. -/
def leftQuotientMeasure (μ : Measure G) : Measure (G ⧸ H) :=
  (μ.restrict (exactDomain H)).map (inverseCoset H)

/-- The measure does not depend on the choice of measurable fundamental
domain. This is the inverse-coset presentation of Mathlib's
`IsFundamentalDomain.quotientMeasure_eq`; the actual inverse-coset
projection is used on both sides. -/
theorem leftQuotientMeasure_eq_map_restrict (μ : Measure G) [Countable H]
    [SMulInvariantMeasure H G μ] [MeasurableInv G] {D : Set G}
    (hD : IsFundamentalDomain H D μ) :
    leftQuotientMeasure H μ = (μ.restrict D).map (inverseCoset H) := by
  apply Measure.ext
  intro A hA
  have hπ : Measurable (inverseCoset H) := measurable_inverseCoset H
  rw [leftQuotientMeasure,Measure.map_apply hπ hA,Measure.map_apply hπ hA,
    Measure.restrict_apply (hπ hA),Measure.restrict_apply (hπ hA)]
  exact (isFundamentalDomain_exactDomain H μ).measure_set_eq hD (hπ hA)
    (fun u => Set.ext fun g => by
      change inverseCoset H ((u : G)*g) ∈ A ↔ inverseCoset H g ∈ A
      rw [inverseCoset_subgroup_mul H u])

/-- Weil integration on the discrete homogeneous space, using the common
left fiber average specialized to counting measure. -/
theorem lintegral_count_leftAverage [Countable H] [MeasurableMul G] [MeasurableInv G]
    (μ : Measure G) [SMulInvariantMeasure H G μ] {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q,leftAverage H Measure.count f q ∂leftQuotientMeasure H μ) = ∫⁻ g,f g ∂μ := by
  rw [leftQuotientMeasure,lintegral_map (measurable_leftAverage (H:=H) Measure.count hf)
    (measurable_inverseCoset H)]
  simp_rw [leftAverage_projection (H:=H) Measure.count hf,lintegral_count]
  rw [lintegral_tsum (f:=fun (u : H) g => f ((u : G)*g))
    (μ:=μ.restrict (exactDomain H))
    (fun u => (hf.comp (measurable_const_mul (u : G))).aemeasurable)]
  exact ((isFundamentalDomain_exactDomain H μ).lintegral_eq_tsum'' f).symm

end TruthMines.Core.MeasureTheory.DiscreteQuotient
