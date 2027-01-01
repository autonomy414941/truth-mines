module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CycleEmbedding
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Closed pushforward on integral cycles

The extension formula used for Chow localization agrees with the library
pushforward: for a closed immersion every nonempty fibre is a singleton and
its residue-field degree is one, including at non-closed points.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Set
open scoped BigOperators

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u v

variable {X Y : Scheme.{u}}

/-- A stalk-surjective morphism induces an isomorphism on residue fields. -/
theorem residueFieldMap_bijective (f : X ⟶ Y) [SurjectiveOnStalks f] (x : X) :
    Function.Bijective (f.residueFieldMap x) := by
  refine ⟨(f.residueFieldMap x).hom.injective, ?_⟩
  intro a
  obtain ⟨b, rfl⟩ := X.residue_surjective x a
  obtain ⟨d, rfl⟩ := f.stalkMap_surjective x b
  exact ⟨Y.residue (f x) d, congr($(CommRingCat.hom_ext_iff.mp (Scheme.residue_residueFieldMap f x)) d)⟩

/-- The corresponding residue-field extension has degree one. -/
theorem residueDegree_of_surjective_stalk (f : X ⟶ Y) [SurjectiveOnStalks f] (x : X) :
    f.residueDegree x = 1 := by
  let := (f.residueFieldMap x).hom.toAlgebra
  exact Module.finrank_of_bijective_algebraMap (residueFieldMap_bijective f x)

/-- The closed inclusion has extension by zero as its genuine algebraic-cycle
pushforward for any compatible grading. -/
theorem closedCyclePush_eq_extend [CompactSpace X] [CompactSpace Y]
    (i : X ⟶ Y) [IsClosedImmersion i] {G : Type v} [DecidableEq G]
    (δ : Y → G) (c : AlgebraicCycle X ℤ) :
    AlgebraicCycle.map i (δ ∘ i) δ c = cycleExtend ⟨i, i.isClosedEmbedding.injective⟩ c := by
  classical
  ext y
  change (∑ᶠ x ∈ i ⁻¹' {y}, c x * ((AlgebraicCycle.mapCoeff i (δ ∘ i) δ x : ℕ) : ℤ)) = _
  by_cases hy : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := hy
    have hs : i ⁻¹' {i x} = {x} := by
      ext x'
      exact i.isClosedEmbedding.injective.eq_iff
    rw [hs, finsum_mem_singleton]
    simp only [AlgebraicCycle.mapCoeff, Function.comp_apply, ite_true,
      residueDegree_of_surjective_stalk, Nat.cast_one, mul_one]
    exact (cycleExtend_apply_image (X := X) (Y := Y) ⟨i, i.isClosedEmbedding.injective⟩ c x).symm
  · have hs : i ⁻¹' {y} = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr fun x hx => hy ⟨x, hx⟩
    rw [hs, finsum_mem_empty, cycleExtend_apply_outside _ _ hy]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
