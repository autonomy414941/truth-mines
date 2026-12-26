/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.AdelicGroup.Measure
public import TruthMines.Core.NumberTheory.Automorphic.LocalHaarTransport
public import TruthMines.Core.NumberTheory.Arith.Thesis.Integration

/-! # Product-normalized Haar measure on the actual adelic linear group -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Filter Set Topology _root_.MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open scoped Classical RestrictedProduct Matrix.Norms.Operator

namespace TruthMines.Core.NumberTheory.Automorphic

variable {K : Type*} [Field K] [NumberField K]

instance restrictedAdelicGLMeasurableSpace (n : ℕ) :
    MeasurableSpace (RestrictedAdelicGL n K) := borel _

instance restrictedAdelicGLBorel (n : ℕ) :
    BorelSpace (RestrictedAdelicGL n K) := ⟨rfl⟩

theorem placeGL_secondCountable (n : ℕ) (v : Place K) : SecondCountableTopology (PlaceGL n v) :=
  generalLinearGroup_secondCountable n

theorem placeGL_locallyCompact (n : ℕ) (v : Place K) : LocallyCompactSpace (PlaceGL n v) := by
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) v.Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → v.Completion))
  exact inferInstanceAs (LocallyCompactSpace (Matrix (Fin n) (Fin n) v.Completion)ˣ)

attribute [local instance] placeGL_secondCountable placeGL_locallyCompact

local instance (n : ℕ) : Fact (∀ v : Place K,
    IsOpen (placeGLSubgroup n v : Set (PlaceGL n v))) :=
  ⟨placeGLSubgroup_isOpen n⟩

/-- The Haar product for the actual local reference subgroups, with the
native real and finite normalization and a freely chosen complex Haar. -/
theorem exists_restrictedAdelicGLHaar (n : ℕ)
    (μC : Measure (GeneralLinearGroup (Fin n) ℂ)) [μC.IsHaarMeasure] :
    ∃ μ : Measure (RestrictedAdelicGL n K), μ.IsHaarMeasure ∧
      RProd.Projective μ (placeGLHaar (K:=K) n μC) := by
  letI : ∀ v : Place K, (placeGLHaar n μC v).IsHaarMeasure :=
    placeGLHaar_isHaar n μC
  have hc : ∀ᶠ v : Place K in cofinite,
      IsCompact (placeGLSubgroup n v : Set (PlaceGL n v)) := by
    apply Place.eventually_iff_fin.mpr
    exact Eventually.of_forall fun v => finitePlaceIntegralSubgroup_isCompact n v
  have hmass : ∀ᶠ v : Place K in cofinite,
      placeGLHaar n μC v (placeGLSubgroup n v) = 1 := by
    apply Place.eventually_iff_fin.mpr
    exact Eventually.of_forall fun v => finitePlaceSphericalHaar_unitMass (n:=n) v
  obtain ⟨μ,hμ,hN⟩ := RProd.exists_normalized_haar
    (A:=fun v : Place K => placeGLSubgroup n v) hc (placeGLHaar n μC)
  exact ⟨μ,hμ,RProd.projective_of_haar μ _ hmass hN⟩

def restrictedAdelicGLHaar (n : ℕ)
    (μC : Measure (GeneralLinearGroup (Fin n) ℂ)) [μC.IsHaarMeasure] :
    Measure (RestrictedAdelicGL n K) :=
  (exists_restrictedAdelicGLHaar (K:=K) n μC).choose

instance (n : ℕ) (μC : Measure (GeneralLinearGroup (Fin n) ℂ)) [μC.IsHaarMeasure] :
    (restrictedAdelicGLHaar (K:=K) n μC).IsHaarMeasure :=
  (exists_restrictedAdelicGLHaar (K:=K) n μC).choose_spec.1

theorem restrictedAdelicGLHaar_projective (n : ℕ)
    (μC : Measure (GeneralLinearGroup (Fin n) ℂ)) [μC.IsHaarMeasure] :
    RProd.Projective (restrictedAdelicGLHaar (K:=K) n μC) (placeGLHaar n μC) :=
  (exists_restrictedAdelicGLHaar (K:=K) n μC).choose_spec.2

/-- Transport the local product to the literal invertible adelic matrices. -/
def adelicGLProductHaar (n : ℕ)
    (μC : Measure (GeneralLinearGroup (Fin n) ℂ)) [μC.IsHaarMeasure] :
    Measure (AdelicGL n K) :=
  (restrictedAdelicGLHaar n μC).map (adelicGLRestrictedProductEquiv n K).symm

instance (n : ℕ) (μC : Measure (GeneralLinearGroup (Fin n) ℂ)) [μC.IsHaarMeasure] :
    (adelicGLProductHaar (K:=K) n μC).IsHaarMeasure :=
  (adelicGLRestrictedProductEquiv n K).symm.isHaarMeasure_map _

theorem measurePreserving_adelicGLRestrictedProductEquiv (n : ℕ)
    (μC : Measure (GeneralLinearGroup (Fin n) ℂ)) [μC.IsHaarMeasure] :
    MeasurePreserving (adelicGLRestrictedProductEquiv n K)
      (adelicGLProductHaar n μC) (restrictedAdelicGLHaar n μC) := by
  let e := adelicGLRestrictedProductEquiv n K
  refine ⟨e.continuous.measurable,?_⟩
  change ((restrictedAdelicGLHaar n μC).map e.symm).map e=_
  have hm : Measurable (e : AdelicGL n K → RestrictedAdelicGL n K) := e.continuous.measurable
  have hmi : Measurable (e.symm : RestrictedAdelicGL n K → AdelicGL n K) := e.symm.continuous.measurable
  rw [Measure.map_map hm hmi]
  have he : (e : AdelicGL n K → RestrictedAdelicGL n K) ∘ e.symm = id :=
    funext e.apply_symm_apply
  rw [he,Measure.map_id]

end TruthMines.Core.NumberTheory.Automorphic
end
