/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.Integration
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section
noncomputable section

open Set Matrix NumberField MeasureTheory MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.Shintani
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

/-- The weighted product measure is exactly the ordinary-discriminant
weighted iterated torus and twisted orbital integral. -/
theorem lintegral_nativeWeylSource (s : D) (u : B) (hu : u.val.charpoly.Separable)
    (K₀ : Subgroup G) (μ : Measure G) [μ.IsHaarMeasure]
    (τ : Measure (rationalTorus u)) [τ.IsHaarMeasure]
    (a : rationalTorus u×(G⧸(rationalTorus u).map φ)→ℝ≥0∞) (ha : Measurable a) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let σ := Place.stabilizerEquiv hw s
    (∫⁻ x in torusNormSet σ u×ˢ univ, a x ∂nativeWeylSource hw u K₀ μ τ) =
      ∫⁻ t in torusNormSet σ u, ENNReal.ofReal (v.place.moduleCharacter (ordinaryWeylDiscriminant t.val)) *
        (∫⁻ q, a (t,q) ∂nativeWeylQuotient hw u K₀ μ τ) ∂τ := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let : FiniteDimensional Fv Ew := Place.mapAlgebra_finite _ hw
  let σ := Place.stabilizerEquiv hw s
  let H := (rationalTorus u).map φ
  let Ω := torusNormSet σ u
  let q := nativeWeylQuotient hw u K₀ μ τ
  have hΩ : MeasurableSet Ω := (isOpen_torusNormSet σ u hu).measurableSet
  let : LocallyCompactSpace G := (finitePlaceIntegralPositiveCompact n w).locallyCompactSpace_of_group
  let : SecondCountableTopology G := generalLinearGroup_secondCountable n
  let : SigmaCompactSpace G := inferInstance
  let : SigmaFinite μ := IsHaarMeasure.sigmaFinite μ
  let : LocallyCompactSpace B := (finitePlaceIntegralPositiveCompact n v).locallyCompactSpace_of_group
  let : SecondCountableTopology B := generalLinearGroup_secondCountable n
  have htclosed : IsClosed (rationalTorus u:Set B) := Set.isClosed_centralizer _
  let : LocallyCompactSpace (rationalTorus u) := htclosed.locallyCompactSpace
  let : SecondCountableTopology (rationalTorus u) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SigmaCompactSpace (rationalTorus u) := inferInstance
  let : SigmaFinite τ := IsHaarMeasure.sigmaFinite τ
  let : SFinite q := by unfold q nativeWeylQuotient quotientMeasure; dsimp only; infer_instance
  have hwm : Measurable (weylWeight v u ∘ (Prod.fst : rationalTorus u×(G⧸H)→_)) :=
    (measurable_weylWeight v u).comp measurable_fst
  change (∫⁻ x in Ω×ˢ univ, a x ∂(τ.prod q).withDensity (weylWeight v u ∘ Prod.fst)) = _
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hwm ha (hΩ.prod MeasurableSet.univ),
    ← Measure.restrict_prod_eq_prod_univ,lintegral_prod _ (hwm.mul ha).aemeasurable]
  apply setLIntegral_congr_fun hΩ
  intro t ht
  change (∫⁻ z, weylWeight v u t * a (t,z) ∂q)=_
  have hat : Measurable (fun z=>a (t,z)) := ha.comp measurable_prodMk_left
  rw [lintegral_const_mul _ hat,weylWeight_eq v u hu t ht.1]

/-- Arthur--Clozel I §4.1 in its nonnegative iterated-integral form, with
a Borel exact norm lift on each genuine rational conjugacy class. -/
theorem native_cyclicTwistedWeyl_lintegral (s : D) (hs : Subgroup.zpowers s=⊤)
    (K₀ : Subgroup G) (hKo : IsOpen (K₀:Set G)) (hKc : IsCompact (K₀:Set G))
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (τ : ∀ i : RationalTorusClass Fv n, Measure (rationalTorus (torusClassGenerator i).val))
    (hτ : ∀ i, (τ i).IsHaarMeasure) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let σ := Place.stabilizerEquiv hw s
    let I := nativeNormClasses (n:=n) hw s
    let u (i : I) := (torusClassGenerator i.val).val
    ∃ l : ∀ i : I, rationalTorus (u i)→G,
      Countable I ∧
      (∀ i : I, Measurable (l i) ∧ (∀ t∈torusNormSet σ (u i),
        cyclicNorm σ n (l i t)=φ t.val ∧ l i t∈rationalTorus (φ (u i)) ∧
        ∀ δ : G, cyclicNorm σ n δ=φ t.val ↔
          ∃ g∈rationalTorus (φ (u i)), δ=l i t*(g*(glCoefficients n σ g)⁻¹))) ∧
      ∀ a : G→ℝ≥0∞, Measurable a →
      (∫⁻ x, a x ∂μ) = ∑' i : I, (Nat.card (rationalWeylGroup (u i)):ℝ≥0∞)⁻¹ *
        (∫⁻ t in torusNormSet σ (u i), ENNReal.ofReal (v.place.moduleCharacter (ordinaryWeylDiscriminant t.val)) *
          (∫⁻ q, a (twistedOrbitValue σ (l i t) q.out) ∂nativeWeylQuotient hw (u i) K₀ μ (τ i.val)) ∂τ i.val) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let : FiniteDimensional Fv Ew := Place.mapAlgebra_finite _ hw
  let σ := Place.stabilizerEquiv hw s
  let I := nativeNormClasses (n:=n) hw s
  let u (i : I) := (torusClassGenerator i.val).val
  obtain ⟨l,f,hcount,hf,hμ⟩ := native_cyclicTwistedWeyl_measure hw s hs K₀ hKo hKc μ τ hτ
  refine ⟨l,hcount,?_,?_⟩
  · intro i
    refine ⟨(hf i).1,?_⟩
    intro t ht
    let t' := (normTorusEquiv σ (u i)) ⟨t,ht⟩
    have he := (hf i).2.1 t ht
    exact ⟨he,regularNormLift_mem_scalarTorus σ (u i) (torusClassGenerator i.val).prop t' _ he,
      fun δ=>regularNormLift_fiber σ (u i) (torusClassGenerator i.val).prop t' _ δ he⟩

  · intro a ha
    calc
      _ = ∫⁻ x, a x ∂Measure.sum (fun i : I => (Nat.card (rationalWeylGroup (u i)):ℝ≥0∞)⁻¹ •
          Measure.map (f i) (Measure.restrict (nativeWeylSource hw (u i) K₀ μ (τ i.val))
            (torusNormSet σ (u i)×ˢ univ))) := congrArg (fun m : Measure G=>∫⁻ x,a x ∂m) hμ
      _ = _ := by
        rw [lintegral_sum_measure]
        congr 1
        funext i
        let : IsHaarMeasure (τ i.val) := hτ i.val
        have hfm : Measurable (f i) := (hf i).2.2.1
        rw [lintegral_smul_measure,lintegral_map ha hfm,smul_eq_mul]
        change (Nat.card (rationalWeylGroup (u i)):ℝ≥0∞)⁻¹ *
          (∫⁻ x in torusNormSet (Place.stabilizerEquiv hw s) (u i)×ˢ univ, (a ∘ f i) x
            ∂nativeWeylSource hw (u i) K₀ μ (τ i.val)) = _
        rw [lintegral_nativeWeylSource hw s (u i) (torusClassGenerator i.val).prop K₀ μ (τ i.val)
            (a ∘ f i) (ha.comp hfm)]
        congr 1
        apply setLIntegral_congr_fun (isOpen_torusNormSet σ (u i) (torusClassGenerator i.val).prop).measurableSet
        intro t ht
        change ENNReal.ofReal (v.place.moduleCharacter (ordinaryWeylDiscriminant t.val)) *
          (∫⁻ q, a (f i (t,q)) ∂nativeWeylQuotient hw (u i) K₀ μ (τ i.val)) = _
        apply congrArg (ENNReal.ofReal (v.place.moduleCharacter (ordinaryWeylDiscriminant t.val)) * ·)
        apply lintegral_congr
        intro q
        exact congrArg a ((hf i).2.2.2.1 (t,q) ht)

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
