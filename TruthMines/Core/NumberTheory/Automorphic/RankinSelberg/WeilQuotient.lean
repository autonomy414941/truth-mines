/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GeneralWeilIntegration
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.UnipotentLevels
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.GLMeasureBridge
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Metrizable.Urysohn
import TruthMines.Core.MeasureTheory.FactorizationHaar

/-!
# Normalized Weil integration on finite-place Whittaker quotients

Use the existing longest-inversion measure on the canonical unitriangular
subgroup, with right invariance proved by its compact-open exhaustion.
The two volume-one normalizations determine the Weil measure on the
actual quotient. Its hyperspecial restriction is the actual Haar
pushforward used by the standard compact local tests.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open _root_.MeasureTheory _root_.MeasureTheory.Measure Topology TopologicalSpace Filter
open scoped Matrix.Norms.Operator
open scoped ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.CompactOpenWeil TruthMines.Core.MeasureTheory.InverseCoset

noncomputable section

variable {F : Type*} [Field F] [NumberField F]
variable {n : ℕ} (v : FinPlace F)

local notation "F[" v "]" => Place.Completion (Place.fin v)
local notation "G[" n ", " v "]" => FinitePlaceGL n v
local notation "N[" n ", " v "]" => Gn.N n F[v]
local notation "N₀[" n ", " v "]" => inversionUnipotent F[v] (Fin.revPerm (n := n))
local notation "K₀[" n ", " v "]" => finitePlaceIntegralSubgroup n v
local notation "η₀[" n ", " v "]" => inversionUnipotentHaar v (Fin.revPerm (n := n))

private theorem inversionUnipotentHaar_longest_rightInvariant : IsMulRightInvariant η₀[n, v] := by
  constructor
  intro u
  obtain ⟨m, hm⟩ := (Exhaustion.eventually_mem_unipotentLevel v u).exists
  exact TruthMines.Core.HaarFactorization.map_compactSubgroup_mul_right η₀[n, v]
    (Exhaustion.unipotentLevel (n := n) v m) (Exhaustion.unipotentLevel_isCompact v m)
    (inversionUnipotentPositiveCompact v (Fin.revPerm (n := n))) ⟨u, hm⟩

/-- The measurable equivalence between equal matrix subgroups is
the identity on the ambient matrices. -/
private def subgroupMeasurableEquiv {G : Type*} [Group G] [MeasurableSpace G]
    {A B : Subgroup G} (e : A = B) : A ≃ᵐ B := e ▸ MeasurableEquiv.refl A

private theorem subgroupMeasurableEquiv_apply {G : Type*} [Group G] [MeasurableSpace G]
    {A B : Subgroup G} (e : A = B) (u : A) :
    subgroupMeasurableEquiv e u = Subgroup.inclusion e.le u := by
  subst B
  rfl

/-- Transport a measure without changing the underlying matrices. -/
private def changeSubgroup {G : Type*} [Group G] [MeasurableSpace G]
    {A B : Subgroup G} (e : A = B) (μ : Measure A) : Measure B := μ.map (subgroupMeasurableEquiv e)

private theorem changeSubgroup_rfl {G : Type*} [Group G] [MeasurableSpace G]
    {A : Subgroup G} (μ : Measure A) : changeSubgroup rfl μ = μ := by
  change μ.map id = μ
  exact Measure.map_id

private theorem changeSubgroup_matched {G : Type*} [Group G] [MeasurableSpace G]
    {A B : Subgroup G} (e : A = B) (μ : Measure A) (C : Subgroup G) :
    changeSubgroup e μ (C.comap B.subtype : Set B) = μ (C.comap A.subtype : Set A) := by
  subst B
  rw [changeSubgroup_rfl]

private theorem changeSubgroup_isHaar {G : Type*} [Group G] [MeasurableSpace G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    {A B : Subgroup G} (e : A = B) (μ : Measure A) [IsHaarMeasure μ] :
    IsHaarMeasure (changeSubgroup e μ) := by
  subst B
  simpa only [changeSubgroup_rfl] using (inferInstance : IsHaarMeasure μ)

private theorem changeSubgroup_rightInvariant {G : Type*} [Group G] [MeasurableSpace G]
    {A B : Subgroup G} (e : A = B) (μ : Measure A) [IsMulRightInvariant μ] :
    IsMulRightInvariant (changeSubgroup e μ) := by
  subst B
  simpa only [changeSubgroup_rfl] using (inferInstance : IsMulRightInvariant μ)

/-- The existing intertwining measure for the longest Weyl element,
transported to the canonical upper-unitriangular subgroup. -/
def finitePlaceUnipotentHaar (n : ℕ) (v : FinPlace F) : Measure (Gn.N n F[v]) :=
  let e : N₀[n, v] = N[n, v] := Exhaustion.longestInversion_eq_upperUnipotent
  η₀[n, v].map (e ▸ MeasurableEquiv.refl N₀[n, v] : N₀[n, v] ≃ᵐ N[n, v])

private theorem finitePlaceUnipotentHaar_eq_transport :
    finitePlaceUnipotentHaar n v =
      changeSubgroup Exhaustion.longestInversion_eq_upperUnipotent η₀[n, v] := rfl

/-- Transport integration to the same longest-inversion Haar measure
used by the Jacquet and Whittaker constructions. -/
theorem integral_finitePlaceUnipotentHaar {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : N[n, v] → E) :
    (∫ u, f u ∂finitePlaceUnipotentHaar n v) =
      ∫ u : N₀[n, v], f (Subgroup.inclusion
        (Exhaustion.longestInversion_eq_upperUnipotent (F := F[v]) (n := n)).le u) ∂η₀[n, v] := by
  rw [finitePlaceUnipotentHaar_eq_transport, changeSubgroup, integral_map_equiv]
  simp only [subgroupMeasurableEquiv_apply]

instance finitePlaceUnipotentHaar_isHaar :
    IsHaarMeasure (finitePlaceUnipotentHaar n v) := by
  rw [finitePlaceUnipotentHaar_eq_transport]
  exact changeSubgroup_isHaar _ _

instance finitePlaceUnipotentHaar_rightInvariant :
    IsMulRightInvariant (finitePlaceUnipotentHaar n v) := by
  let _ := inversionUnipotentHaar_longest_rightInvariant (n := n) v
  rw [finitePlaceUnipotentHaar_eq_transport]
  exact changeSubgroup_rightInvariant _ _

theorem finitePlaceUnipotentHaar_unitMass :
    finitePlaceUnipotentHaar n v ((K₀[n, v]).comap (N[n, v]).subtype : Set N[n, v]) = 1 := by
  rw [finitePlaceUnipotentHaar_eq_transport, changeSubgroup_matched]
  exact inversionUnipotentHaar_integers v (Fin.revPerm (n := n))

theorem finitePlaceUnipotent_isClosed : IsClosed (N[n, v] : Set G[n, v]) := by
  change IsClosed ((Gn.N n F[v]) : Set (Gn n F[v]))
  rw [← Exhaustion.longestInversion_eq_upperUnipotent]
  exact inversionUnipotent_isClosed v (Fin.revPerm (n := n))

/-- The existing hyperspecial subgroup as a compact positive set. -/
def finitePlaceIntegralPositiveCompact (n : ℕ) (v : FinPlace F) :
    PositiveCompacts G[n, v] :=
  ⟨⟨K₀[n, v], finitePlaceIntegralSubgroup_isCompact n v⟩, by
    rw [(finitePlaceIntegralSubgroup_isOpen n v).interior_eq]
    exact ⟨1, (K₀[n, v]).one_mem⟩⟩

local instance placeGL_secondCountable : SecondCountableTopology G[n, v] :=
  generalLinearGroup_secondCountable n

local instance placeGL_locallyCompact : LocallyCompactSpace G[n, v] :=
  (finitePlaceIntegralPositiveCompact n v).locallyCompactSpace_of_group

theorem finitePlaceUnipotent_subtypeClosedEmbedding :
    IsClosedEmbedding (fun u : N[n, v] => (u : G[n, v])) :=
  IsClosedEmbedding.subtypeVal (finitePlaceUnipotent_isClosed (n := n) v)

local instance placeUnipotent_secondCountable : SecondCountableTopology (↥(N[n, v])) :=
  (finitePlaceUnipotent_subtypeClosedEmbedding (n := n) v).isEmbedding.secondCountableTopology

local instance placeUnipotent_locallyCompact : LocallyCompactSpace (↥(N[n, v])) :=
  (finitePlaceUnipotent_subtypeClosedEmbedding (n := n) v).locallyCompactSpace

/-- The actual local group Haar measure with unit mass on the hyperspecial. -/
def finitePlaceSphericalHaar (n : ℕ) (v : FinPlace F) : Measure (FinitePlaceGL n v) :=
  Measure.haarMeasure (finitePlaceIntegralPositiveCompact n v)

instance finitePlaceSphericalHaar_isHaar :
    IsHaarMeasure (finitePlaceSphericalHaar n v) := by
  unfold finitePlaceSphericalHaar
  infer_instance

theorem finitePlaceSphericalHaar_unitMass : finitePlaceSphericalHaar n v K₀[n, v] = 1 := by
  exact Measure.haarMeasure_self

instance finitePlaceSphericalHaar_rightInvariant :
    IsMulRightInvariant (finitePlaceSphericalHaar n v) :=
  GodementJacquet.finitePlaceGL_haar_isMulRightInvariant v _

abbrev LeftUnipotentQuotient (n : ℕ) (v : FinPlace F) := FinitePlaceGL n v ⧸ Gn.N n F[v]

/-- The canonical quotient measurable structure is the Borel structure of the
actual Hausdorff finite-place homogeneous space. -/
instance leftUnipotentQuotient_borelSpace : BorelSpace (LeftUnipotentQuotient n v) := by
  let f : G[n, v] → Matrix (Fin n) (Fin n) F[v] := fun g => g.val
  have he : IsOpenEmbedding f := GodementJacquet.matrixVal_isOpenEmbedding v n
  let _ : PolishSpace (Matrix (Fin n) (Fin n) F[v]) :=
    inferInstanceAs (PolishSpace (Fin n → Fin n → F[v]))
  have hf : IsOpen (Set.range f) := by
    rw [← Set.image_univ]
    exact he.isOpenMap _ isOpen_univ
  let _ : PolishSpace (Set.range f) := hf.polishSpace
  let _ : PolishSpace G[n, v] := he.isEmbedding.toHomeomorph.isClosedEmbedding.polishSpace
  let _ : IsClosed (N[n, v] : Set G[n, v]) := finitePlaceUnipotent_isClosed v
  exact CosetSpace.borelSpace

/-- Left quotient projection to the actual space of unipotent cosets. -/
abbrev leftUnipotentProjection : G[n, v] → LeftUnipotentQuotient n v := inverseCoset N[n, v]

/-- Finite-place Whittaker quotient with the two standard Haar normalizations. -/
def leftUnipotentQuotientMeasure (n : ℕ) (v : FinPlace F) : Measure (LeftUnipotentQuotient n v) :=
  quotientMeasure N[n, v] K₀[n, v] (finitePlaceSphericalHaar n v) (finitePlaceUnipotentHaar n v)

/-- The established compact-open Whittaker measure is the general
closed-subgroup Weil measure, with unchanged normalizations. -/
theorem leftUnipotentQuotientMeasure_eq_generalWeil :
    leftUnipotentQuotientMeasure n v =
      TruthMines.Core.MeasureTheory.Weil.quotientMeasureLCSC N[n, v]
        (finitePlaceSphericalHaar n v) (finitePlaceUnipotentHaar n v)
        (finitePlaceUnipotent_isClosed v) :=
  (TruthMines.Core.MeasureTheory.Weil.quotientMeasureLCSC_eq_compactOpen _ _
    _ _ (finitePlaceUnipotent_isClosed v) (finitePlaceIntegralSubgroup_isOpen n v)
      (finitePlaceIntegralSubgroup_isCompact n v)).symm

abbrev leftUnipotentAverage (f : G[n, v] → ℝ≥0∞) : LeftUnipotentQuotient n v → ℝ≥0∞ :=
  leftAverage N[n, v] (finitePlaceUnipotentHaar n v) f

theorem lintegral_unipotentWeil {f : G[n, v] → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, leftUnipotentAverage v f q ∂leftUnipotentQuotientMeasure n v) =
      ∫⁻ g, f g ∂finitePlaceSphericalHaar n v := by
  rw [leftUnipotentQuotientMeasure_eq_generalWeil]
  exact TruthMines.Core.MeasureTheory.Weil.lintegral_quotientMeasureLCSC _ _ _
    (finitePlaceUnipotent_isClosed v) hf

theorem leftUnipotentQuotientMeasure_restrict_integralGroup :
    (leftUnipotentQuotientMeasure n v).restrict (leftUnipotentProjection v '' (K₀[n, v] : Set G[n, v])) =
      ((finitePlaceSphericalHaar n v).restrict (K₀[n, v] : Set G[n, v])).map (leftUnipotentProjection v) := by
  exact quotientMeasure_restrict_image _ _ (finitePlaceUnipotent_isClosed v)
    (finitePlaceIntegralSubgroup_isOpen n v) (finitePlaceIntegralSubgroup_isCompact n v)
    (finitePlaceUnipotentHaar_unitMass v)

/-- Restriction of the actual unipotent quotient to an arbitrary
hyperspecial orbit, with the stabilizer normalization. -/
theorem leftUnipotentQuotientMeasure_restrict_hyperspecialOrbit (a : G[n, v]) :
    let S := compactSlice K₀[n, v] a
    let d := finitePlaceUnipotentHaar n v (compactStabilizer (N[n, v]) K₀[n, v] a)
    (leftUnipotentQuotientMeasure n v).restrict (leftUnipotentProjection v '' S) =
      d⁻¹ • ((finitePlaceSphericalHaar n v).restrict S).map (leftUnipotentProjection v) :=
  quotientMeasure_restrict_compactSlice _ _ (finitePlaceUnipotent_isClosed v)
    (finitePlaceIntegralSubgroup_isOpen n v) (finitePlaceIntegralSubgroup_isCompact n v) a

/-- Express the orbit restriction directly as the weighted pushforward of
Haar on the hyperspecial. The same equality serves both integration kinds. -/
theorem leftUnipotentQuotientMeasure_restrict_hyperspecialOrbit_map_mul (a : G[n, v]) :
    let d := finitePlaceUnipotentHaar n v (compactStabilizer (N[n, v]) K₀[n, v] a)
    (leftUnipotentQuotientMeasure n v).restrict
        (leftUnipotentProjection v '' compactSlice K₀[n, v] a) =
      d⁻¹ • ((finitePlaceSphericalHaar n v).restrict (K₀[n, v] : Set G[n, v])).map
        (fun k => leftUnipotentProjection v (a * k)) := by
  dsimp only
  rw [leftUnipotentQuotientMeasure_restrict_hyperspecialOrbit]
  congr 1
  let μ := finitePlaceSphericalHaar n v
  let l := MeasurableEquiv.mulLeft a
  have hl : μ.map l = μ := (measurePreserving_mul_left μ a).map_eq
  have hpre : l ⁻¹' (compactSlice K₀[n, v] a) = (K₀[n, v] : Set G[n, v]) := by
    ext k
    change a⁻¹ * (a * k) ∈ K₀[n, v] ↔ k ∈ K₀[n, v]
    rw [inv_mul_cancel_left]
  have hm : (μ.restrict (K₀[n, v] : Set G[n, v])).map l =
      μ.restrict (compactSlice K₀[n, v] a) := by
    rw [← hpre, ← Measure.restrict_map l.measurable
      (isOpen_compactSlice a (finitePlaceIntegralSubgroup_isOpen n v)).measurableSet, hl]
  have hcomp : (leftUnipotentProjection v ∘ l) = fun k : G[n, v] =>
      leftUnipotentProjection v (a * k) := rfl
  rw [← hm, Measure.map_map (measurable_inverseCoset (N[n, v])) l.measurable, hcomp]

/-- The actual compact averaging formula for non-right-fixed complex tests
on a hyperspecial orbit. No spherical invariance of the integrand is used. -/
theorem integral_leftUnipotentQuotient_hyperspecialOrbit (a : G[n, v])
    {f : LeftUnipotentQuotient n v → ℂ} (hf : Measurable f) :
    let d := finitePlaceUnipotentHaar n v (compactStabilizer (N[n, v]) K₀[n, v] a)
    (∫ q in (leftUnipotentProjection v '' compactSlice K₀[n, v] a),
      f q ∂leftUnipotentQuotientMeasure n v) =
      (d⁻¹).toReal • ∫ k in K₀[n, v], f (leftUnipotentProjection v (a * k)) ∂finitePlaceSphericalHaar n v := by
  dsimp only
  have hP : Measurable (fun k : G[n, v] => leftUnipotentProjection v (a * k)) :=
    (measurable_inverseCoset (N[n, v])).comp (measurable_const_mul a)
  rw [leftUnipotentQuotientMeasure_restrict_hyperspecialOrbit_map_mul, integral_smul_measure,
    integral_map hP.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable]

/-- The hyperspecial image has mass one in the actual quotient measure. -/
theorem leftUnipotentQuotientMeasure_integralGroup :
    leftUnipotentQuotientMeasure n v (leftUnipotentProjection v '' (K₀[n, v] : Set G[n, v])) = 1 := by
  have h := congrArg (fun μ : Measure (LeftUnipotentQuotient n v) => μ Set.univ)
    (leftUnipotentQuotientMeasure_restrict_integralGroup (n := n) v)
  rwa [Measure.restrict_apply_univ,
    Measure.map_apply (measurable_inverseCoset (N[n, v])) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, finitePlaceSphericalHaar_unitMass] at h

/-- Agreement with the determinant-density normalization used by
Godement–Jacquet integration. -/
theorem finitePlaceSphericalHaar_eq_matrixDensity :
    finitePlaceSphericalHaar n v =
      (GodementJacquet.matrixMeasure v n
        ((fun g : G[n, v] => g.val) '' (K₀[n, v] : Set G[n, v])))⁻¹ •
        GodementJacquet.determinantWeightedMatrixMeasure v n :=
  GodementJacquet.normalizedHaar_eq_matrixDensity v (finitePlaceSphericalHaar n v)
    (finitePlaceSphericalHaar_unitMass v)

/-- The actual normalized finite-place quotient measure is right GL-invariant. -/
theorem leftUnipotentQuotient_rightTranslation (g : G[n, v]) :
    Measure.map (g⁻¹ • ·) (leftUnipotentQuotientMeasure n v) = leftUnipotentQuotientMeasure n v := by
  exact quotientMeasure_rightTranslation _ _ (finitePlaceUnipotent_isClosed v)
    (finitePlaceIntegralSubgroup_isOpen n v) (finitePlaceIntegralSubgroup_isCompact n v) g

/-- The actual right-invariant quotient measure, expressed using the
native left action on inverse cosets. -/
instance leftUnipotentQuotientMeasure_smulInvariant :
    SMulInvariantMeasure G[n, v] (LeftUnipotentQuotient n v)
      (leftUnipotentQuotientMeasure n v) := by
  let _ : BorelSpace (LeftUnipotentQuotient n v) := leftUnipotentQuotient_borelSpace v
  constructor
  intro g S hS
  rw [← Measure.map_apply (continuous_const_smul g).measurable hS]
  simpa only [inv_inv] using congrArg (fun μ : Measure (LeftUnipotentQuotient n v) => μ S)
    (leftUnipotentQuotient_rightTranslation v g⁻¹)

/-- The same normalized Haar and quotient measure for the integrable,
complex-valued local Rankin–Selberg test. -/
theorem integral_unipotentWeil {f : G[n, v] → ℂ}
    (hf : Measurable f) (hfi : Integrable f (finitePlaceSphericalHaar n v)) :
    (∫ q, leftBochnerAverage (N[n, v]) (finitePlaceUnipotentHaar n v) f q
      ∂leftUnipotentQuotientMeasure n v) = ∫ g, f g ∂finitePlaceSphericalHaar n v := by
  exact integral_quotientMeasure_leftBochnerAverage _ _ (finitePlaceUnipotent_isClosed v)
    (finitePlaceIntegralSubgroup_isOpen n v) (finitePlaceIntegralSubgroup_isCompact n v) hf hfi

/-- Every point has a right translate of the hyperspecial image as an open
neighborhood of measure one. -/
instance leftUnipotentQuotientMeasure_locallyFinite :
    IsLocallyFiniteMeasure (leftUnipotentQuotientMeasure n v) := by
  let _ : BorelSpace (LeftUnipotentQuotient n v) := leftUnipotentQuotient_borelSpace v
  let S := leftUnipotentProjection v '' (K₀[n, v] : Set G[n, v])
  let μ := leftUnipotentQuotientMeasure n v
  have hS : IsOpen S := isOpenMap_inverseCoset (N[n, v]) _
    (finitePlaceIntegralSubgroup_isOpen n v)
  constructor
  intro q
  obtain ⟨g, rfl⟩ := inverseCoset_surj (N[n, v]) q
  have hg : g • leftUnipotentProjection v g = leftUnipotentProjection v 1 := by
    simpa using (inverseCoset_mul (N[n, v]) g g⁻¹).symm
  let T : LeftUnipotentQuotient n v → LeftUnipotentQuotient n v := (g • ·)
  have hT : Continuous T := continuous_const_smul g
  have hm : μ.map T = μ := by
    simpa [μ, T] using leftUnipotentQuotient_rightTranslation v g⁻¹
  have he : μ (T ⁻¹' S) = 1 := by
    rw [← Measure.map_apply hT.measurable hS.measurableSet, hm]
    exact leftUnipotentQuotientMeasure_integralGroup v
  refine ⟨T ⁻¹' S, (hS.preimage hT).mem_nhds ?_, he.trans_lt ENNReal.one_lt_top⟩
  change g • leftUnipotentProjection v g ∈ S
  rw [hg]
  exact ⟨1, (K₀[n, v]).one_mem, rfl⟩

/-- The normalized quotient measure on the concrete finite-place quotient
is regular, not just a measure on the quotient sigma algebra. -/
instance leftUnipotentQuotientMeasure_regular :
    (leftUnipotentQuotientMeasure n v).Regular := by
  let _ : BorelSpace (LeftUnipotentQuotient n v) := leftUnipotentQuotient_borelSpace v
  let _ : IsClosed (N[n, v] : Set G[n, v]) := finitePlaceUnipotent_isClosed v
  infer_instance


end

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
