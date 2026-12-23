module

public import TruthMines.Core.NumberTheory.Arith.Place.Defs
public import TruthMines.Core.NumberTheory.Arith.Local.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Topology.Algebra.UniformRing

/-!
# Norm and adic completions at the same finite place

The two completions of a number field use norms differing by the positive
local-degree power. The identity on the dense number field therefore
extends to an algebra equivalence, and the unit balls correspond. This
connects the native arithmetic completion with Mathlib's adic completion
without changing either normalization. This is the completion equivalence
formerly implemented in the cyclic-cubic class-group development. The
construction stays opaque; downstream uses the algebra-equiv interface or
the explicit norm and valuation-ring compatibility lemmas.
-/

public section

noncomputable section

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Set
open TruthMines.Core.NumberTheory.Arith.Local
open scoped Classical Topology

namespace TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K] (z : FinPlace K)

private def rawEmbedding :
    WithAbs z.abv →+* z.adicCompletion K :=
  (NumberField.FinitePlace.embedding z).comp (WithAbs.equiv z.abv).toRingHom

private theorem norm_rawEmbedding (a : WithAbs z.abv) :
    ‖rawEmbedding z a‖ = ‖a‖ ^ z.deg :=
  (NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply z a.ofAbs).symm.trans
    (z.abv_pow_deg a.ofAbs).symm

private theorem rawEmbedding_uniformContinuous : UniformContinuous (rawEmbedding z) := by
  refine Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_
  have hc : ContinuousAt (fun r : ℝ ↦ r ^ z.deg) 0 := (continuous_pow z.deg).continuousAt
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ, hδ, fun {a b} hab ↦ ?_⟩
  have hm := h (x := dist a b) (by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hab)
  rw [dist_eq_norm, ← map_sub, norm_rawEmbedding, ← dist_eq_norm]
  simpa only [zero_pow z.deg_pos.ne', Real.dist_eq, sub_zero,
    abs_of_nonneg (pow_nonneg dist_nonneg _)] using hm

private def completionToAdic : z.place.Completion →+* z.adicCompletion K :=
  (UniformSpace.Completion.extensionHom (rawEmbedding z)
    (rawEmbedding_uniformContinuous z).continuous).comp z.place.completionEquiv.toRingHom

private theorem completionToAdic_algebraMap (a : K) :
    completionToAdic z (algebraMap K z.place.Completion a) = algebraMap K (z.adicCompletion K) a :=
  UniformSpace.Completion.extensionHom_coe (rawEmbedding z)
    (rawEmbedding_uniformContinuous z).continuous (WithAbs.toAbs z.abv a)

private theorem completionToAdic_continuous : Continuous (completionToAdic z) :=
  UniformSpace.Completion.continuous_extension.comp z.place.completionEquiv_isometry.continuous

private theorem completionToAdic_norm (a : z.place.Completion) :
    ‖completionToAdic z a‖ = ‖a‖ ^ z.deg := by
  refine z.place.denseRange_algebraMap.induction_on a ?_ ?_
  · exact isClosed_eq (continuous_norm.comp (completionToAdic_continuous z))
      (continuous_norm.pow _)
  · intro x
    rw [completionToAdic_algebraMap, z.place.norm_algebraMap]
    exact (NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply z x).symm.trans
      (z.abv_pow_deg x).symm

private theorem completionToAdic_uniformEmbedding : IsUniformEmbedding (completionToAdic z) := by
  refine Metric.isUniformEmbedding_iff.mpr ⟨(completionToAdic z).injective, ?_, ?_⟩
  · exact uniformContinuous_addMonoidHom_of_continuous (f := (completionToAdic z).toAddMonoidHom)
      (completionToAdic_continuous z)
  · intro δ hδ
    refine ⟨δ ^ z.deg, pow_pos hδ _, fun {a b} h ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub, completionToAdic_norm, ← dist_eq_norm] at h
    exact lt_of_pow_lt_pow_left₀ _ hδ.le h

private theorem completionToAdic_surjective : Function.Surjective (completionToAdic z) := by
  have hd : DenseRange (completionToAdic z) := by
    change Dense (range (completionToAdic z))
    have h0 : Dense (range (algebraMap K (z.adicCompletion K))) :=
      HeightOneSpectrum.denseRange_algebraMap K z
    apply h0.mono
    rintro _ ⟨a, rfl⟩
    exact ⟨algebraMap K z.place.Completion a, completionToAdic_algebraMap z a⟩
  have hc := (completionToAdic_uniformEmbedding z).isClosedEmbedding.isClosed_range
  exact Set.range_eq_univ.mp (by simpa only [hc.closure_eq] using hd.closure_eq)

/-- The norm-completed field and the adic-completed field, over the same number field. -/
def adicCompletionAlgEquivPlaceCompletion :
    z.place.Completion ≃ₐ[K] z.adicCompletion K where
  __ := RingEquiv.ofBijective (completionToAdic z)
    ⟨(completionToAdic z).injective, completionToAdic_surjective z⟩
  commutes' := completionToAdic_algebraMap z


/-- The adic norm uses the residue-field normalization, rather than the
rational p-adic normalization used by the native finite-place norm. -/
theorem norm_adicCompletionAlgEquivPlaceCompletion (x : z.place.Completion) :
    ‖adicCompletionAlgEquivPlaceCompletion z x‖ = ‖x‖ ^ z.deg :=
  completionToAdic_norm z x

private theorem completionToAdic_mem_integers_iff (x : z.place.Completion) :
    adicCompletionAlgEquivPlaceCompletion z x ∈ z.adicCompletionIntegers K ↔ x ∈ integers z.place.Completion := by
  change Valued.v (adicCompletionAlgEquivPlaceCompletion z x) ≤ 1 ↔ _
  rw [← Valued.toNormedField.norm_le_one_iff, norm_adicCompletionAlgEquivPlaceCompletion, mem_integers]
  refine ⟨fun h ↦ ?_, pow_le_one₀ (norm_nonneg _)⟩
  rw [← one_pow z.deg] at h
  exact le_of_pow_le_pow_left₀ z.deg_pos.ne' zero_le_one h

/-- Integral subrings on either side of the same finite completion. -/
def completionAdicIntegersEquiv :
    integers z.place.Completion ≃+* z.adicCompletionIntegers K := by
  let e := adicCompletionAlgEquivPlaceCompletion z
  refine
    { toFun := fun x ↦ ⟨e x.val, (completionToAdic_mem_integers_iff z x.val).mpr x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val, ?_⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e x.val y.val)
      map_add' := fun x y ↦ Subtype.ext (map_add e x.val y.val) }
  apply (completionToAdic_mem_integers_iff z (e.symm y.val)).mp
  change e (e.symm y.val) ∈ _
  rw [e.apply_symm_apply]
  exact y.property

/-- The finite-completion field equivalence restricts to the indicated integer ring equivalence. -/
theorem completionAdicIntegersEquiv_compat (x : integers z.place.Completion) :
    algebraMap (z.adicCompletionIntegers K) (z.adicCompletion K) (completionAdicIntegersEquiv z x) =
      adicCompletionAlgEquivPlaceCompletion z (algebraMap (integers z.place.Completion) z.place.Completion x) := by
  change (adicCompletionAlgEquivPlaceCompletion z) x.val = (adicCompletionAlgEquivPlaceCompletion z) x.val
  exact Eq.refl _

end TruthMines.Core.NumberTheory.Arith
