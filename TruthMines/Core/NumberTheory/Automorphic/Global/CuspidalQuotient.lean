/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.NormOne
public import TruthMines.Core.NumberTheory.Automorphic.Global.ModularKernel
public import TruthMines.Core.MeasureTheory.DiscreteQuotient
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-! # The invariant measure of the norm-one automorphic quotient -/
@[expose] public section
set_option autoImplicit false
noncomputable section

open NumberField Matrix Set Topology MeasureTheory Measure
open scoped NNReal ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.MeasureTheory.DiscreteQuotient
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K]

instance locallyCompact_normOneGL (n : ℕ) : LocallyCompactSpace (normOneGL n K) :=
  (isClosed_normOneGL (K := K) n).locallyCompactSpace

instance secondCountable_normOneGL (n : ℕ) : SecondCountableTopology (normOneGL n K) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

instance normOneRationalDiscrete (n : ℕ) : DiscreteTopology (rationalNormOneGL n K).range := by
  let f : (rationalNormOneGL n K).range → (rationalGL n K).range := fun x =>
    ⟨x.val.val, by obtain ⟨g, hg⟩ := x.property; exact ⟨g, congrArg Subtype.val hg⟩⟩
  have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hI : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : (rationalGL n K).range => z.val) h
  apply discreteTopology_of_isOpen_singleton_one
  have h : f ⁻¹' {f 1} = ({1} : Set (rationalNormOneGL n K).range) := by
    ext x
    exact ⟨fun hx => hI hx, fun hx => congrArg f hx⟩
  rw [← h]
  exact (isOpen_discrete _).preimage hf

private def logModular {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] : G →* Multiplicative ℝ where
  toFun g := Multiplicative.ofAdd (Real.log ((modularCharacter g : ℝ≥0) : ℝ))
  map_one' := by simp
  map_mul' g h := by
    change Real.log _ = Real.log _ + Real.log _
    rw [map_mul, NNReal.coe_mul, Real.log_mul]
    · exact_mod_cast (modularCharacterFun_pos g).ne'
    · exact_mod_cast (modularCharacterFun_pos h).ne'

private theorem logModular_central {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (z : G) (hz : ∀ x : G, x*z = z*x) : logModular z = 1 := by
  change Real.log (modularCharacterFun z : ℝ) = 0
  let μ := Measure.haar (G := G)
  have he : μ.map (· * z) = μ := by rw [funext hz, map_mul_left_eq_self]
  have hsf (ν : Measure G) [ν.IsHaarMeasure] (h : ν = μ) : haarScalarFactor ν μ = 1 := by
    subst ν
    exact haarScalarFactor_self μ
  rw [modularCharacterFun_eq_haarScalarFactor μ, hsf _ he]
  simp

private theorem rational_scalar_central (n : ℕ) (u : Kˣ) (x : normOneGL n K) :
    x * rationalNormOneGL n K (GeneralLinearGroup.scalar (Fin n) u) =
      rationalNormOneGL n K (GeneralLinearGroup.scalar (Fin n) u) * x := by
  apply Subtype.ext
  change x.val * GeneralLinearGroup.map (algebraMap K (Adele K))
      (GeneralLinearGroup.scalar (Fin n) u) = _
  have he : GeneralLinearGroup.map (algebraMap K (Adele K)) (GeneralLinearGroup.scalar (Fin n) u) =
      GeneralLinearGroup.scalar (Fin n) (Units.map (algebraMap K (Adele K)).toMonoidHom u) := by
    apply Units.ext
    ext i j
    by_cases h : i = j <;> simp [GeneralLinearGroup.map, GeneralLinearGroup.scalar, h]
  change x.val * _ = GeneralLinearGroup.map (algebraMap K (Adele K))
    (GeneralLinearGroup.scalar (Fin n) u) * x.val
  rw [he]
  exact (GeneralLinearGroup.scalar_commute _ _).symm

/-- The modular function of the norm-one adelic group restricts to one
on its rational diagonal. No global lattice volume is assumed here. -/
theorem modularCharacter_rationalNormOneGL (n : ℕ) (g : GeneralLinearGroup (Fin n) K) :
    modularCharacterFun (rationalNormOneGL n K g) = 1 := by
  let φ := (logModular (G := normOneGL n K)).comp (rationalNormOneGL n K)
  have hs : ∀ u, φ (GeneralLinearGroup.scalar (Fin n) u) = 1 :=
    fun u => logModular_central _ (rational_scalar_central n u)
  have e := character_trivial_of_scalar φ hs g
  change Real.log (modularCharacterFun (rationalNormOneGL n K g) : ℝ) = 0 at e
  apply NNReal.coe_injective
  rw [← Real.exp_log (show (0:ℝ) < (modularCharacterFun (rationalNormOneGL n K g) : ℝ)
    by exact_mod_cast modularCharacterFun_pos _), e]
  simp

private theorem rational_preserves_rightHaar (n : ℕ) (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    (g : GeneralLinearGroup (Fin n) K) :
    μ.inv.map (rationalNormOneGL n K g * ·) = μ.inv := by
  let z := rationalNormOneGL n K g
  have hz : modularCharacterFun z⁻¹ = 1 := by
    change modularCharacterFun (rationalNormOneGL n K g)⁻¹ = 1
    rw [← map_inv]
    exact modularCharacter_rationalNormOneGL _ _
  have hm : μ.map (· * z⁻¹) = μ := by
    rw [map_right_mul_eq_modularCharacterFun_smul, hz, one_smul]
  change (μ.map Inv.inv).map (z * ·) = μ.map Inv.inv
  have e : (z * ·) ∘ Inv.inv = Inv.inv ∘ (· * z⁻¹) := by
    ext x
    simp
  rw [Measure.map_map (measurable_const_mul z) measurable_inv, e,
    ← Measure.map_map measurable_inv (measurable_mul_const _), hm]

private instance rational_smulInvariant_rightHaar (n : ℕ) (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure] :
    SMulInvariantMeasure (rationalNormOneGL n K).range (normOneGL n K) μ.inv := by
  constructor
  intro z A hA
  obtain ⟨g, hg⟩ := z.property
  apply measure_preimage_of_map_eq_self _ (measurable_const_mul z.val).aemeasurable hA.nullMeasurableSet
  change μ.inv.map (z.val * ·) = μ.inv
  rw [← hg]
  exact rational_preserves_rightHaar n μ g

/-- The ordinary automorphic quotient with the split central real line removed.
The orientation is the same inverse-coset convention as the cyclic trace module. -/
abbrev normOneAutomorphicQuotient (n : ℕ) (K : Type*) [Field K] [NumberField K] :=
  (normOneGL n K) ⧸ (rationalNormOneGL n K).range

instance rationalNormOneClosed (n : ℕ) : IsClosed ((rationalNormOneGL n K).range : Set (normOneGL n K)) :=
  (rationalNormOneGL n K).range.isClosed_of_discreteTopology

private theorem polish_of_lcsc_group (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] : PolishSpace G := by
  let := IsTopologicalGroup.leftUniformSpace G
  let : IsLeftUniformGroup G := ⟨rfl⟩
  let : CompleteSpace G := IsLeftUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G
  have : (_root_.uniformity G).IsCountablyGenerated := by
    change (Filter.comap (fun p : G × G => p.1⁻¹ * p.2) (nhds (1:G))).IsCountablyGenerated
    infer_instance
  infer_instance

instance normOneQuotientBorel (n : ℕ) : BorelSpace (normOneAutomorphicQuotient n K) :=
  by
    let : PolishSpace (normOneGL n K) := polish_of_lcsc_group _
    exact CosetSpace.borelSpace

/-- Counting-fiber Weil measure on the rational norm-one quotient.
Using right Haar before applying the inverse-coset map makes the residual
right regular action a true isometry, not just quasi-invariant. -/
def normOneAutomorphicMeasure (n : ℕ) (μ : Measure (normOneGL n K)) :
    Measure (normOneAutomorphicQuotient n K) :=
  leftQuotientMeasure (rationalNormOneGL n K).range μ.inv

private instance rationalNormOneCountable (n : ℕ) : Countable (rationalNormOneGL n K).range := by
  let H := (rationalNormOneGL n K).range
  let : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact countable_of_Lindelof_of_discrete

open TruthMines.Core.MeasureTheory.CompactOpenWeil

theorem normOneAutomorphicMeasure_Weil (n : ℕ) (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    {f : normOneGL n K → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, leftAverage (rationalNormOneGL n K).range Measure.count f q
      ∂normOneAutomorphicMeasure n μ) = ∫⁻ g, f g ∂μ.inv :=
  lintegral_count_leftAverage _ _ hf

/-- Every actual norm-one adelic right translation preserves the quotient measure;
the sign in the inverse-coset model is part of the statement. -/
theorem normOneAutomorphicMeasure_smul (n : ℕ) (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    (g : normOneGL n K) :
    (normOneAutomorphicMeasure n μ).map (g • ·) = normOneAutomorphicMeasure n μ := by
  let H := (rationalNormOneGL n K).range
  let D := exactDomain H
  let em := MeasurableEquiv.mulRight g⁻¹
  have hm : MeasurePreserving em μ.inv μ.inv := measurePreserving_mul_right _ _
  have hD : IsFundamentalDomain H (em '' D) μ.inv :=
    (isFundamentalDomain_exactDomain H μ.inv).image_of_equiv em.toEquiv
      (hm.symm em).quasiMeasurePreserving (Equiv.refl _) (by
        intro u x
        change (u.val * x) * g⁻¹ = u.val * (x * g⁻¹)
        exact mul_assoc _ _ _)
  have hmap := em.restrict_map μ.inv (em '' D)
  rw [hm.map_eq, preimage_image_eq _ em.injective] at hmap
  change ((μ.inv.restrict D).map (inverseCoset H)).map (g • ·) = _
  have hg : (g • ·) ∘ inverseCoset H = inverseCoset H ∘ em := by
    funext x
    change g • inverseCoset H x = inverseCoset H (x * g⁻¹)
    rw [inverseCoset_mul, inv_inv]
  rw [Measure.map_map (measurable_const_smul g) (measurable_inverseCoset H),
    hg, ← Measure.map_map (measurable_inverseCoset H) em.measurable, ← hmap]
  exact (leftQuotientMeasure_eq_map_restrict H μ.inv hD).symm

instance normOneAutomorphicMeasure_invariant (n : ℕ) (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure] :
    SMulInvariantMeasure (normOneGL n K) (normOneAutomorphicQuotient n K) (normOneAutomorphicMeasure n μ) :=
  ⟨fun g _ h => measure_preimage_of_map_eq_self (normOneAutomorphicMeasure_smul n μ g)
    (measurable_const_smul g).aemeasurable h.nullMeasurableSet⟩

/-- A compact set upstairs bounds the volume of its entire image downstairs,
not just the restriction to one arbitrarily selected fundamental region. -/
theorem normOneAutomorphicMeasure_image_compact_le (n : ℕ) (μ : Measure (normOneGL n K))
    [μ.IsHaarMeasure] {C : Set (normOneGL n K)} (hC : IsCompact C) :
    normOneAutomorphicMeasure n μ (inverseCoset (rationalNormOneGL n K).range '' C) ≤ μ.inv C := by
  classical
  let H := (rationalNormOneGL n K).range
  let π := inverseCoset H
  have hπ : Continuous π := QuotientGroup.continuous_mk.comp continuous_inv
  have hD : MeasurableSet (π '' C) := (hC.image hπ).measurableSet
  let f : normOneGL n K → ℝ≥0∞ := C.indicator fun _ => 1
  have hf : Measurable f := measurable_const.indicator hC.measurableSet
  have hle : (π '' C).indicator (fun _ => (1 : ℝ≥0∞)) ≤ leftAverage H Measure.count f := by
    intro q
    by_cases h : q ∈ π '' C
    · rw [Set.indicator_of_mem h]
      obtain ⟨x,hx,rfl⟩ := h
      rw [show π x = inverseCoset H x from rfl, leftAverage_projection (H:=H) Measure.count hf,lintegral_count]
      have he := ENNReal.le_tsum (f := fun u : H => f ((u : normOneGL n K)*x)) (1:H)
      simpa [f,hx] using he
    · rw [Set.indicator_of_notMem h]
      exact bot_le
  calc
    _ = ∫⁻ q, (π '' C).indicator (fun _ => (1 : ℝ≥0∞)) q ∂normOneAutomorphicMeasure n μ :=
      (lintegral_indicator_one hD).symm
    _ ≤ _ := lintegral_mono hle
    _ = ∫⁻ x, f x ∂μ.inv := normOneAutomorphicMeasure_Weil n μ hf
    _ = _ := lintegral_indicator_one hC.measurableSet

instance normOneAutomorphicMeasure_locallyFinite (n : ℕ) (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure] :
    IsLocallyFiniteMeasure (normOneAutomorphicMeasure n μ) := by
  classical
  let H := (rationalNormOneGL n K).range
  constructor
  intro q
  obtain ⟨x,rfl⟩ := inverseCoset_surj H q
  obtain ⟨C,hC,hx⟩ := exists_compact_mem_nhds x
  have hop : IsOpenMap (inverseCoset H) := QuotientGroup.isOpenMap_coe.comp (isOpenMap_inv _)
  refine ⟨inverseCoset H '' C, hop.image_mem_nhds hx, (normOneAutomorphicMeasure_image_compact_le n μ hC).trans_lt ?_⟩
  rw [Measure.inv_apply μ C]
  exact hC.inv.measure_lt_top

end TruthMines.Core.NumberTheory.Automorphic.Global
