module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraphCumulants
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.ForestGeometry
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.CharacterExpansion

/-! # Forest-cut vanishing of periodic Wilson Haar cumulants

Arbitrary continuous class functions of the actual periodic plaquette
holonomies have factorizing mixed Haar moments and zero joint cumulant
across a shared-link forest. In particular a cut of at most three links
always suffices at periods at least four. This concerns the underlying
product Haar measure, not the interacting Wilson Gibbs measure.
-/

@[expose] public section

noncomputable section
open MeasureTheory Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient
open TruthMines.Core.Probability.FreeProbability

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {L : Fin 4 → ℕ} {G : Type*} [Group G]

/-- Plaquette holonomy on the existing oriented periodic link and
plaquette types, for any group; the SUN instance is definitionally the
existing Wilson plaquette holonomy. -/
def groupPlaquetteHolonomy (U : Link4D L → G) (p : Plaquette4D L) : G :=
  U (p.1.1,p.1.2.1) * U (shiftSite p.1.1 p.1.2.1,p.1.2.2) *
    (U (shiftSite p.1.1 p.1.2.2,p.1.2.1))⁻¹ * (U (p.1.1,p.1.2.2))⁻¹

@[simp] theorem groupPlaquetteHolonomy_sun {N : ℕ}
    (U : GaugeConfig N L) (p : Plaquette4D L) :
    groupPlaquetteHolonomy U p = plaquetteHolonomy U p := rfl

theorem groupPlaquetteHolonomy_covariant (a : Site4D L → G) (U : Link4D L → G)
    (p : Plaquette4D L) :
    groupPlaquetteHolonomy (edgeAction Prod.fst (fun e => shiftSite e.1 e.2) a U) p =
      a p.1.1 * groupPlaquetteHolonomy U p * (a p.1.1)⁻¹ := by
  unfold groupPlaquetteHolonomy edgeAction
  dsimp only
  rw [shiftSite_comm p.1.1 p.1.2.2 p.1.2.1]
  group

section Measure

variable [∀ i,NeZero (L i)]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Local continuous observable given by a class function of the genuine
group plaquette holonomy. Conjugation invariance is the separate
hypothesis in the factorization theorems. -/
def plaquetteClassObservable (φ : C(G,ℂ)) (p : Plaquette4D L) :
    C(Link4D L → G,ℂ) :=
  φ.comp ⟨fun U => groupPlaquetteHolonomy U p,by
    unfold groupPlaquetteHolonomy
    fun_prop⟩

omit [∀ i : Fin 4,NeZero (L i)] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem plaquetteClassObservable_dependsOn (φ : C(G,ℂ)) (p : Plaquette4D L) :
    DependsOn (plaquetteClassObservable φ p)
      ((Finset.univ.image (plaquetteEdge p) : Finset (Link4D L)) : Set (Link4D L)) := by
  intro U V h
  have hi (i : Fin 4) : U (plaquetteEdge p i) = V (plaquetteEdge p i) :=
    h _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  have h3 := hi 3
  simp [plaquetteEdge] at h0 h1 h2 h3
  change φ (groupPlaquetteHolonomy U p) = φ (groupPlaquetteHolonomy V p)
  rw [groupPlaquetteHolonomy,groupPlaquetteHolonomy,h0,h1,h2,h3]

omit [∀ i : Fin 4,NeZero (L i)] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem plaquetteClassObservable_invariant (φ : C(G,ℂ)) (p : Plaquette4D L)
    (hφ : ∀ a u : G, φ (a*u*a⁻¹) = φ u)
    (a : Site4D L → G) (U : Link4D L → G) :
    plaquetteClassObservable φ p (edgeAction Prod.fst (fun e => shiftSite e.1 e.2) a U) =
      plaquetteClassObservable φ p U := by
  change φ (groupPlaquetteHolonomy (edgeAction _ _ a U) p) = φ (groupPlaquetteHolonomy U p)
  rw [groupPlaquetteHolonomy_covariant,hφ]

variable (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
  [Measure.IsMulRightInvariant μ]

local notation "LinkHaar" => Measure.pi (fun _ : Link4D L => μ)

/-- Mixed submoments across the shared plaquette-link forest, under the original product Haar measure. -/
theorem forest_cut_plaquette_submoments
    (hL : ∀ i,4 ≤ L i) (S T : Finset (Plaquette4D L))
    (φ : Plaquette4D L → C(G,ℂ)) (hφ : ∀ p,∀ a u : G, φ p (a*u*a⁻¹) = φ p u)
    (hforest : (periodicLinkGraph (occupiedLinks S ∩ occupiedLinks T)).IsAcyclic)
    {B C : Finset (Plaquette4D L)} (hB : B ⊆ S) (hC : C ⊆ T) :
    (∫ U, (∏ p ∈ B,φ p (groupPlaquetteHolonomy U p)) *
      (∏ p ∈ C,φ p (groupPlaquetteHolonomy U p)) ∂LinkHaar) =
    (∫ U, ∏ p ∈ B,φ p (groupPlaquetteHolonomy U p) ∂LinkHaar) *
    (∫ U, ∏ p ∈ C,φ p (groupPlaquetteHolonomy U p) ∂LinkHaar) := by
  classical
  have hh := forest_cut_submoments μ Prod.fst (fun e => shiftSite e.1 e.2)
    S T (fun p => Finset.univ.image (plaquetteEdge p)) (fun p => plaquetteClassObservable (φ p) p)
    (fun e _ => periodicLink_noLoop hL e)
    (periodicLink_endpoints_injective hL).injOn hforest
    (fun p _ => plaquetteClassObservable_dependsOn (φ p) p)
    (fun p _ => plaquetteClassObservable_invariant (φ p) p (hφ p)) hB hC
  simpa only [graphHaarMoment_apply,ContinuousMap.mul_apply,ContinuousMap.prod_apply,
    plaquetteClassObservable,ContinuousMap.comp_apply,ContinuousMap.coe_mk] using hh

/-- The original plaquette cumulant (native partition Möbius formula)
under the actual product Haar law is zero across a forest cut. -/
theorem forest_cut_plaquette_cumulant_zero
    (hL : ∀ i,4 ≤ L i) (S T : Finset (Plaquette4D L))
    (φ : Plaquette4D L → C(G,ℂ)) (hφ : ∀ p,∀ a u : G, φ p (a*u*a⁻¹) = φ p u)
    (hS : S.Nonempty) (hT : T.Nonempty) (hd : Disjoint S T)
    (hforest : (periodicLinkGraph (occupiedLinks S ∩ occupiedLinks T)).IsAcyclic) :
    classicalCumulant (graphHaarMoment μ)
      (fun p => plaquetteClassObservable (φ p) p) (S ∪ T) = 0 :=
  forest_cut_cumulant_zero μ Prod.fst (fun e => shiftSite e.1 e.2)
    S T (fun p => Finset.univ.image (plaquetteEdge p)) (fun p => plaquetteClassObservable (φ p) p)
    hS hT hd (fun e _ => periodicLink_noLoop hL e)
    (periodicLink_endpoints_injective hL).injOn hforest
    (fun p _ => plaquetteClassObservable_dependsOn (φ p) p)
    (fun p _ => plaquetteClassObservable_invariant (φ p) p (hφ p))

/-- A cut of at most three actual shared links implies zero cumulant. -/
theorem forest_cut_plaquette_cumulant_zero_of_card_le_three
    (hL : ∀ i,4 ≤ L i) (S T : Finset (Plaquette4D L))
    (φ : Plaquette4D L → C(G,ℂ)) (hφ : ∀ p,∀ a u : G, φ p (a*u*a⁻¹) = φ p u)
    (hS : S.Nonempty) (hT : T.Nonempty) (hd : Disjoint S T)
    (hcut : (occupiedLinks S ∩ occupiedLinks T).card ≤ 3) :
    classicalCumulant (graphHaarMoment μ)
      (fun p => plaquetteClassObservable (φ p) p) (S ∪ T) = 0 :=
  forest_cut_plaquette_cumulant_zero μ hL S T φ hφ hS hT hd
    (periodicLink_acyclic_of_card_le_three hL _ hcut)

end Measure

section Fundamental

variable [∀ i,NeZero (L i)]

open SU2WilsonBessel

/-- The actual fundamental normalized Wilson character factor:
(2 q_1(b) chi_1(U)), where the coefficient is the native Haar
coefficient divided by dimension and trivial coefficient. -/
def fundamentalCharacterFactor (β : ℝ) : C(SUN 2,ℂ) :=
  (⟨Complex.ofReal,Complex.continuous_ofReal⟩ : C(ℝ,ℂ)).comp
    (wilsonNormalizedCharacterTermContinuous β 1)

@[simp] theorem fundamentalCharacterFactor_apply (β : ℝ) (u : SUN 2) :
    fundamentalCharacterFactor β u =
      ((2*wilsonNormalizedCoeff 1 β*u.val.trace.re : ℝ) : ℂ) := by
  simp [fundamentalCharacterFactor,wilsonNormalizedCharacterTermContinuous,spinCharacter_one]

theorem fundamentalCharacterFactor_class (β : ℝ) (a u : SUN 2) :
    fundamentalCharacterFactor β (a*u*a⁻¹) = fundamentalCharacterFactor β u := by
  have ht : (a*u*a⁻¹).val.trace = u.val.trace := by
    change (a.val*u.val*(a⁻¹).val).trace = u.val.trace
    rw [Matrix.trace_mul_cycle]
    have hinv : (a⁻¹).val*a.val = 1 := by
      change ((a⁻¹*a : SUN 2)).val = _
      simp
    rw [hinv,one_mul]
  rw [fundamentalCharacterFactor_apply,fundamentalCharacterFactor_apply,ht]

/-- The ordinary joint cumulant of the normalized fundamental Wilson
character terms on distinct plaquettes. The measure is the native product
Haar law, not the Gibbs law. This is the squarefree cumulant, not a claim
about repeated-polymer terms of the full logarithmic expansion. -/
def fundamentalCumulant (β : ℝ) (A : Finset (Plaquette4D L)) : ℂ :=
  classicalCumulant (graphHaarMoment (sunHaar 2))
    (fun p => plaquetteClassObservable (fundamentalCharacterFactor β) p) A

/-- Nonzero fundamental cumulants have no bipartition separated by a
forest of actual shared links. -/
theorem fundamentalCumulant_shared_cycle (hL : ∀ i,4 ≤ L i) (β : ℝ)
    (S T : Finset (Plaquette4D L)) (hS : S.Nonempty) (hT : T.Nonempty)
    (hd : Disjoint S T) (hne : fundamentalCumulant β (S ∪ T) ≠ 0) :
    ¬ (periodicLinkGraph (occupiedLinks S ∩ occupiedLinks T)).IsAcyclic := by
  intro hforest
  exact hne (forest_cut_plaquette_cumulant_zero (sunHaar 2) hL S T
    (fun _ => fundamentalCharacterFactor β) (fun _ => fundamentalCharacterFactor_class β)
    hS hT hd hforest)

/-- In particular any nonzero fundamental cumulant needs at least four
shared links across every nonempty disjoint bipartition. -/
theorem fundamentalCumulant_cut_card_ge_four (hL : ∀ i,4 ≤ L i) (β : ℝ)
    (S T : Finset (Plaquette4D L)) (hS : S.Nonempty) (hT : T.Nonempty)
    (hd : Disjoint S T) (hne : fundamentalCumulant β (S ∪ T) ≠ 0) :
    4 ≤ (occupiedLinks S ∩ occupiedLinks T).card := by
  by_contra hn
  exact fundamentalCumulant_shared_cycle hL β S T hS hT hd hne
    (periodicLink_acyclic_of_card_le_three hL _ (by omega))

end Fundamental

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
