/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.InverseCoset
public import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Exact Borel domains for discrete homogeneous spaces

A discrete subgroup of a second-countable topological group has a
measurable exact left fundamental domain. Use the local injectivity of the
existing quotient covering, a countable cover by injective open patches,
and take the first patch meeting each orbit. This permits a genuine
quotient measure induced by Haar on an adelic group even though its
archimedean factors do not admit compact open subgroups.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function MeasureTheory Topology
open scoped ENNReal
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Core.MeasureTheory.DiscreteQuotient

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) [DiscreteTopology H]

/-- A discrete subgroup has a Borel transversal with exactly one point
in each left coset, not merely an almost-everywhere fundamental domain. -/
theorem exists_exactDomain :
    ∃ D : Set G, MeasurableSet D ∧ ∀ g : G, ∃! u : H, (u : G)*g ∈ D := by
  classical
  let π := inverseCoset H
  have hi : IsLocallyInjective (QuotientGroup.mk (s:=H)) :=
    (H.isQuotientCoveringMap (isDiscrete_iff_discreteTopology.mpr inferInstance)).isLocalHomeomorph.isLocallyInjective
  have hπ : IsLocallyInjective π := by
    intro g
    obtain ⟨U,ho,hg,hInj⟩ := hi g⁻¹
    refine ⟨Inv.inv ⁻¹' U,ho.preimage continuous_inv,hg,?_⟩
    intro a ha b hb he
    exact inv_injective (hInj ha hb he)
  choose U hUo hUx hUi using hπ
  have hcov : (univ : Set G) ⊆ ⋃ g, U g := fun g _ => mem_iUnion.mpr ⟨g,hUx g⟩
  obtain ⟨s,hs⟩ := isLindelof_univ.indexed_countable_subcover U hUo hcov
  let V (i : ℕ) := U (s i)
  let T (i : ℕ) : Set G := V i \ ⋃ j : ℕ, ⋃ _ : j < i, π ⁻¹' (π '' V j)
  let D : Set G := ⋃ i, T i
  have hT (i : ℕ) (x : G) : x ∈ T i ↔ x ∈ V i ∧ ∀ j < i, π x ∉ π '' V j := by
    simp [T]
  have hmeas : MeasurableSet D := by
    apply MeasurableSet.iUnion
    intro i
    apply (hUo (s i)).measurableSet.diff
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      (((isOpenMap_inverseCoset H) _ (hUo (s j))).preimage
        (continuous_inverseCoset H)).measurableSet
  have hinj : D.InjOn π := by
    intro x hx y hy he
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    have hx' := (hT i x).mp hi
    have hy' := (hT j y).mp hj
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hy'.2 i hij ⟨x,hx'.1,he⟩).elim
    · exact hUi (s i) hx'.1 hy'.1 he
    · exact (hx'.2 j hji ⟨y,hy'.1,he.symm⟩).elim
  refine ⟨D,hmeas,fun g => ?_⟩
  have hP : ∃ i : ℕ, π g ∈ π '' V i := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs (mem_univ g))
    exact ⟨i,g,hi,rfl⟩
  let i := Nat.find hP
  obtain ⟨x,hx,he⟩ := Nat.find_spec hP
  have hd : x ∈ D := mem_iUnion.mpr ⟨i,(hT i x).mpr ⟨hx,fun j hj h => by
    apply Nat.find_min hP hj
    rwa [he] at h⟩⟩
  obtain ⟨u,hu⟩ := (inverseCoset_eq_iff H g x).mp he.symm
  have huD : (u : G)*g ∈ D := by rw [← hu]; exact hd
  refine ⟨u,huD,?_⟩
  intro v hv
  apply Subtype.ext
  have hh : (v : G)*g = (u : G)*g := by
    refine hinj hv huD ?_
    change inverseCoset H ((v : G)*g) = inverseCoset H ((u : G)*g)
    rw [inverseCoset_subgroup_mul H v,inverseCoset_subgroup_mul H u]
  exact mul_right_cancel hh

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
domain. The actual inverse-coset projection is used on both sides. -/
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

/-- Sum a nonnegative function over an actual left coset, using exactly
counting measure on its discrete fiber. -/
def orbitSum (f : G → ℝ≥0∞) : G ⧸ H → ℝ≥0∞ :=
  descend H (fun g => ∑' u : H, f ((u : G)*g)) (by
    intro u g
    calc
      _ = ∑' v : H, f (((v*u : H) : G)*g) := tsum_congr fun v => by
        rw [Subgroup.coe_mul,mul_assoc]
      _ = _ := (Equiv.mulRight u).tsum_eq (fun v : H => f ((v : G)*g)))

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [DiscreteTopology H] in
@[simp] theorem orbitSum_apply (f : G → ℝ≥0∞) (g : G) :
    orbitSum H f (inverseCoset H g) = ∑' u : H, f ((u : G)*g) :=
  descend_inverseCoset H _ _ _

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [BorelSpace G] [DiscreteTopology H] in
theorem measurable_orbitSum [Countable H] [MeasurableMul G] [MeasurableInv G]
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    Measurable (orbitSum H f) :=
  measurable_descend H
    (Measurable.tsum fun u : H => hf.comp (measurable_const_mul (u : G))) _

/-- Weil integration on the genuine discrete homogeneous space: summing
over the fibers and then integrating the quotient is exactly integration
against the original measure. -/
theorem lintegral_orbitSum [Countable H] [MeasurableMul G] [MeasurableInv G]
    (μ : Measure G) [SMulInvariantMeasure H G μ] {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q,orbitSum H f q ∂leftQuotientMeasure H μ) = ∫⁻ g,f g ∂μ := by
  rw [leftQuotientMeasure,lintegral_map (measurable_orbitSum H hf) (measurable_inverseCoset H)]
  simp_rw [orbitSum_apply]
  rw [lintegral_tsum (f:=fun (u : H) g => f ((u : G)*g))
    (μ:=μ.restrict (exactDomain H))
    (fun u => (hf.comp (measurable_const_mul (u : G))).aemeasurable)]
  exact ((isFundamentalDomain_exactDomain H μ).lintegral_eq_tsum'' f).symm

end TruthMines.Core.MeasureTheory.DiscreteQuotient
