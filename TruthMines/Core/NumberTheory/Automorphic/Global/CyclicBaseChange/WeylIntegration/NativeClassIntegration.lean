/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.ClassIntegration
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.TorusClasses
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedUnitOrbital

@[expose] public section
noncomputable section

open Set Matrix NumberField MeasureTheory MeasureTheory.Measure Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedUnit
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open scoped ENNReal Classical

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
variable {v : FinPlace K} {w : FinPlace L}
variable (hw : w.place.comap (algebraMap K L)=v.place)
variable {n : ℕ}
local notation "Fv" => v.place.Completion
local notation "Ew" => w.place.Completion
local notation "B" => FinitePlaceGL n v
local notation "G" => FinitePlaceGL n w
local notation "D" => MulAction.stabilizer Gal(L/K) w.place
local notation "φ" => GeneralLinearGroup.map (Place.map (algebraMap K L) hw)

/-- The genuine twisted orbit quotient measure with stabilizer Haar
transported from the rational torus. -/
def nativeWeylQuotient (u : B) (K₀ : Subgroup G) (μ : Measure G) (τ : Measure (rationalTorus u)) :
    Measure (G⧸(rationalTorus u).map φ) :=
  let e := subgroupImageContinuousMulEquiv φ (baseGLMap_isEmbedding hw) (rationalTorus u)
  quotientMeasure ((rationalTorus u).map φ) K₀ μ (τ.map e)

/-- The actual Haar product on the rational torus and its twisted orbit
quotient, weighted by the ordinary discriminant. The two stabilizer
Haar measures are compatible via the scalar-extension embedding. -/
def nativeWeylSource (u : B) (K₀ : Subgroup G) (μ : Measure G) (τ : Measure (rationalTorus u)) :
    Measure (rationalTorus u × (G⧸(rationalTorus u).map φ)) :=
  (τ.prod (nativeWeylQuotient hw u K₀ μ τ)).withDensity
    (weylWeight v u ∘ Prod.fst)

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- The complete measure formula on one rational norm torus image in
the actual finite local extension. All stabilizer, Haar and topology
hypotheses of the local chart theorem follow from the native groups. -/
theorem nativeClassWeyl_measure (s : D) (hs : Subgroup.zpowers s=⊤) (u : B)
    (hu : u.val.charpoly.Separable) (K₀ : Subgroup G)
    (hKo : IsOpen (K₀:Set G)) (hKc : IsCompact (K₀:Set G))
    (μ : Measure G) [IsHaarMeasure μ] [IsMulRightInvariant μ]
    (τ : Measure (rationalTorus u)) [IsHaarMeasure τ]
    (hne : letI := Place.mapAlgebra (algebraMap K L) hw
      Nonempty (normImageTorus (Place.stabilizerEquiv hw s) u)) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let σ := Place.stabilizerEquiv hw s
    ∃ l : rationalTorus u→G, Measurable l ∧
      (∀ t∈torusNormSet σ u, cyclicNorm σ n (l t)=φ t.val) ∧
      ∃ f : rationalTorus u×(G⧸(rationalTorus u).map φ)→G, Measurable f ∧
      (∀ x, x.1∈torusNormSet σ u → f x=twistedOrbitValue σ (l x.1) x.2.out) ∧
      f '' (torusNormSet σ u×ˢ univ)=range (normOrbitMap σ u) ∧
      IsOpen (range (normOrbitMap σ u)) ∧
      (Measure.map f (Measure.restrict (nativeWeylSource hw u K₀ μ τ)
        (torusNormSet σ u×ˢ univ))) =
        (Nat.card (rationalWeylGroup u):ℝ≥0∞) • μ.restrict (range (normOrbitMap σ u)) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let : FiniteDimensional Fv Ew := Place.mapAlgebra_finite _ hw
  let : IsGalois Fv Ew := Place.mapAlgebra_isGalois hw
  let σ := Place.stabilizerEquiv hw s
  let H := (rationalTorus u).map φ
  let e := subgroupImageContinuousMulEquiv φ (baseGLMap_isEmbedding hw) (rationalTorus u)
  let η := τ.map e
  have hC (t : NormTorus σ u) (δ : G) (hδ : cyclicNorm σ n δ=φ t.val.val) :
      twistedCentralizer σ n δ=H := by
    change twistedCentralizer σ n δ=(rationalTorus u).map φ
    rw [← rationalTorus_eq_of_mem hu t.prop.1 t.val.prop]
    exact regularCentralizer_eq_baseMap hw s hs t.val.val δ t.prop.1 hδ
  obtain ⟨t⟩ := hne
  have hclosed : IsClosed (H:Set G) := (hC ((normTorusEquiv σ u).symm t) _ (normLift_spec t)) ▸
    twistedCentralizer_isClosed hw s (normLift t)
  let : IsClosed (H:Set G) := hclosed
  let : LocallyCompactSpace G := (finitePlaceIntegralPositiveCompact n w).locallyCompactSpace_of_group
  let : SecondCountableTopology G := generalLinearGroup_secondCountable n
  let : PolishSpace G := polish_of_lcsc_group G
  let : BorelSpace (G⧸H) := CosetSpace.borelSpace
  let : LocallyCompactSpace B := (finitePlaceIntegralPositiveCompact n v).locallyCompactSpace_of_group
  let : SecondCountableTopology B := generalLinearGroup_secondCountable n
  have htclosed : IsClosed (rationalTorus u:Set B) := Set.isClosed_centralizer _
  let : LocallyCompactSpace (rationalTorus u) := htclosed.locallyCompactSpace
  let : SecondCountableTopology (rationalTorus u) := IsEmbedding.subtypeVal.secondCountableTopology
  let : SigmaCompactSpace (rationalTorus u) := inferInstance
  let : SigmaFinite τ := IsHaarMeasure.sigmaFinite τ
  let : SigmaCompactSpace G := inferInstance
  let : SigmaFinite μ := IsHaarMeasure.sigmaFinite μ
  let : IsMulRightInvariant τ := regularCentralizer_haar_rightInvariant u hu τ
  let : IsHaarMeasure η := e.isHaarMeasure_map τ
  let : IsMulRightInvariant η := map_isMulRightInvariant e τ
  let : SigmaFinite η := e.toHomeomorph.toMeasurableEquiv.sigmaFinite_map
  have he (a : rationalTorus u) : (e a).val=φ a.val := subgroupImageContinuousMulEquiv_apply _ _ _ _
  exact classWeyl_measure v σ (completionGenerator hw s hs) u hu K₀ hclosed hKo hKc
    hC e he μ τ η rfl

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
