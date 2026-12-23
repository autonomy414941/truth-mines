/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.WeilIntegration
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.UnipotentLevels
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.GLMeasureBridge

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
open scoped ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.TotallyDisconnectedWeil

noncomputable section

variable {F : Type*} [Field F] [NumberField F]
variable {n : ℕ} (v : FinPlace F)

local notation "F[" v "]" => Place.Completion (Place.fin v)
local notation "G[" n ", " v "]" => FinitePlaceGL n v
/-- The canonical matrix unitriangular subgroup at a finite place. -/
abbrev finitePlaceUpperUnipotent (n : ℕ) (v : FinPlace F) :
    Subgroup (FinitePlaceGL n v) := Gn.N n F[v]

local notation "N[" n ", " v "]" => finitePlaceUpperUnipotent n v
local notation "N₀[" n ", " v "]" => inversionUnipotent F[v] (Fin.revPerm (n := n))
local notation "K₀[" n ", " v "]" => finitePlaceIntegralSubgroup n v
local notation "η₀[" n ", " v "]" => inversionUnipotentHaar v (Fin.revPerm (n := n))

private theorem inversionUnipotentHaar_longest_rightInvariant : IsMulRightInvariant η₀[n, v] := by
  constructor
  intro u
  let e := MeasurableEquiv.mulRight u
  let ν := (η₀[n, v]).map e
  let _ : IsMulLeftInvariant ν := isMulLeftInvariant_map_mul_right (μ := η₀[n, v]) u
  let _ : SigmaFinite ν := e.sigmaFinite_map
  obtain ⟨m, hm⟩ := (Exhaustion.eventually_mem_unipotentLevel v u).exists
  let S := Exhaustion.unipotentLevel (n := n) v m
  let C : PositiveCompacts (↥N₀[n, v]) :=
    ⟨⟨S, Exhaustion.unipotentLevel_isCompact v m⟩,
      by rw [S.isOpen.interior_eq]; exact ⟨1, S.one_mem⟩⟩
  have hC : ν C = η₀[n, v] C := by
    change (η₀[n, v]).map e (S : Set N₀[n, v]) = η₀[n, v] S
    rw [Measure.map_apply e.measurable S.isOpen.measurableSet]
    congr 1
    ext w
    change w * u ∈ S ↔ w ∈ S
    exact ⟨fun hw => by simpa [mul_assoc] using S.mul_mem hw (S.inv_mem hm),
      fun hw => S.mul_mem hw hm⟩
  change ν = η₀[n, v]
  rw [haarMeasure_unique ν C, hC, ← haarMeasure_unique η₀[n, v] C]

private theorem inversionUnipotentHaar_longest_invInvariant : IsInvInvariant η₀[n, v] := by
  let _ := inversionUnipotentHaar_longest_rightInvariant (n := n) v
  let _ : SigmaFinite ((η₀[n, v]).inv) := (MeasurableEquiv.inv N₀[n, v]).sigmaFinite_map
  let C := inversionUnipotentPositiveCompact v (Fin.revPerm (n := n))
  constructor
  rw [haarMeasure_unique (η₀[n, v]).inv C, inv_apply]
  have he : (C : Set N₀[n, v])⁻¹ = C := by
    ext u
    exact (inversionUnipotentIntegers v (Fin.revPerm (n := n))).inv_mem_iff
  rw [he, ← haarMeasure_unique η₀[n, v] C]

/-- Transport a measure without changing the underlying matrices. -/
def changeSubgroup {G : Type*} [Group G] [MeasurableSpace G]
    {A B : Subgroup G} (e : A = B) (μ : Measure A) : Measure B := e ▸ μ

private theorem changeSubgroup_matched {G : Type*} [Group G] [MeasurableSpace G]
    {A B : Subgroup G} (e : A = B) (μ : Measure A) (C : Subgroup G) :
    changeSubgroup e μ (C.comap B.subtype : Set B) = μ (C.comap A.subtype : Set A) := by
  subst B
  rfl

private theorem changeSubgroup_isHaar {G : Type*} [Group G] [MeasurableSpace G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    {A B : Subgroup G} (e : A = B) (μ : Measure A) [IsHaarMeasure μ] :
    IsHaarMeasure (changeSubgroup e μ) := by subst B; exact inferInstanceAs (IsHaarMeasure μ)

private theorem changeSubgroup_rightInvariant {G : Type*} [Group G] [MeasurableSpace G]
    {A B : Subgroup G} (e : A = B) (μ : Measure A) [IsMulRightInvariant μ] :
    IsMulRightInvariant (changeSubgroup e μ) := by
  subst B
  exact inferInstanceAs (IsMulRightInvariant μ)

private theorem changeSubgroup_invInvariant {G : Type*} [Group G] [MeasurableSpace G]
    {A B : Subgroup G} (e : A = B) (μ : Measure A) [IsInvInvariant μ] :
    IsInvInvariant (changeSubgroup e μ) := by
  subst B
  exact inferInstanceAs (IsInvInvariant μ)

/-- The existing intertwining measure for the longest Weyl element,
transported to the canonical upper-unitriangular subgroup. -/
def finitePlaceUnipotentHaar (n : ℕ) (v : FinPlace F) : Measure (Gn.N n F[v]) :=
  changeSubgroup Exhaustion.longestInversion_eq_upperUnipotent η₀[n, v]

instance finitePlaceUnipotentHaar_isHaar :
    IsHaarMeasure (finitePlaceUnipotentHaar n v) :=
  changeSubgroup_isHaar _ _

instance finitePlaceUnipotentHaar_rightInvariant :
    IsMulRightInvariant (finitePlaceUnipotentHaar n v) := by
  let _ := inversionUnipotentHaar_longest_rightInvariant (n := n) v
  exact changeSubgroup_rightInvariant _ _

instance finitePlaceUnipotentHaar_invInvariant :
    IsInvInvariant (finitePlaceUnipotentHaar n v) := by
  let _ := inversionUnipotentHaar_longest_invInvariant (n := n) v
  exact changeSubgroup_invInvariant _ _

theorem finitePlaceUnipotentHaar_unitMass :
    finitePlaceUnipotentHaar n v ((K₀[n, v]).comap (N[n, v]).subtype : Set N[n, v]) = 1 := by
  rw [finitePlaceUnipotentHaar, changeSubgroup_matched]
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

private theorem finitePlaceUnipotent_subtypeClosedEmbedding :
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

abbrev LeftUnipotentQuotient (n : ℕ) (v : FinPlace F) := FinitePlaceGL n v ⧸ Gn.N n F[v]

/-- Left quotient projection to the actual space of unipotent cosets. -/
abbrev leftUnipotentProjection : G[n, v] → LeftUnipotentQuotient n v := leftProjection N[n, v]

/-- Finite-place Whittaker quotient with the two standard Haar normalizations. -/
def leftUnipotentQuotientMeasure (n : ℕ) (v : FinPlace F) : Measure (LeftUnipotentQuotient n v) :=
  quotientMeasure N[n, v] K₀[n, v] (finitePlaceSphericalHaar n v) (finitePlaceUnipotentHaar n v)

abbrev leftUnipotentAverage (f : G[n, v] → ℝ≥0∞) : LeftUnipotentQuotient n v → ℝ≥0∞ :=
  leftAverage N[n, v] (finitePlaceUnipotentHaar n v) f

theorem lintegral_unipotentWeil {f : G[n, v] → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, leftUnipotentAverage v f q ∂leftUnipotentQuotientMeasure n v) =
      ∫⁻ g, f g ∂finitePlaceSphericalHaar n v := by
  exact lintegral_quotientMeasure_leftAverage _ _ (finitePlaceUnipotent_isClosed v)
    (finitePlaceIntegralSubgroup_isOpen n v) (finitePlaceIntegralSubgroup_isCompact n v) hf

theorem leftUnipotentQuotientMeasure_restrict_integralGroup :
    (leftUnipotentQuotientMeasure n v).restrict (leftUnipotentProjection v '' (K₀[n, v] : Set G[n, v])) =
      ((finitePlaceSphericalHaar n v).restrict (K₀[n, v] : Set G[n, v])).map (leftUnipotentProjection v) := by
  exact quotientMeasure_restrict_image _ _ (finitePlaceUnipotent_isClosed v)
    (finitePlaceIntegralSubgroup_isOpen n v) (finitePlaceIntegralSubgroup_isCompact n v)
    (finitePlaceUnipotentHaar_unitMass v)

/-- The hyperspecial image has mass one in the actual quotient measure. -/
theorem leftUnipotentQuotientMeasure_integralGroup :
    leftUnipotentQuotientMeasure n v (leftUnipotentProjection v '' (K₀[n, v] : Set G[n, v])) = 1 := by
  have h := congrArg (fun μ : Measure (LeftUnipotentQuotient n v) => μ Set.univ)
    (leftUnipotentQuotientMeasure_restrict_integralGroup (n := n) v)
  rwa [Measure.restrict_apply_univ,
    Measure.map_apply (measurable_leftProjection (N[n, v])) MeasurableSet.univ,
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

theorem leftUnipotentQuotient_rightTranslation [IsMulRightInvariant (finitePlaceSphericalHaar n v)]
    (g : G[n, v]) :
    Measure.map (g⁻¹ • ·) (leftUnipotentQuotientMeasure n v) = leftUnipotentQuotientMeasure n v := by
  exact quotientMeasure_rightTranslation _ _ (finitePlaceUnipotent_isClosed v)
    (finitePlaceIntegralSubgroup_isOpen n v) (finitePlaceIntegralSubgroup_isCompact n v) g

end

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
