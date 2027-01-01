/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatPullCycles
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # Base change of cycle pullback through a closed immersion

The actual fibres of the two morphisms are canonically isomorphic because
a closed immersion does not change residue fields. This proves compatibility
at every coefficient, not only after ignoring scheme-theoretic lengths.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order Algebra Cardinal
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {T X Z P : Scheme.{u}}

private theorem changeField_iso {K L : Type u} [Field K] [Field L]
    (φ : CommRingCat.of K ⟶ .of L) (hφ : Function.Surjective φ) {S : Scheme.{u}}
    (g : S ⟶ Spec (.of L)) (z : S) :
    pointTranscendenceDegree (g ≫ Spec.map φ) z = pointTranscendenceDegree g z := by
  let := φ.hom.toAlgebra
  have : Module.Finite K L := Module.Finite.of_surjective (Algebra.linearMap K L) hφ
  have he := pointTranscendenceDegree_restrictBase φ g z
  exact he.trans (by rw [trdeg_eq_zero (R := K) (A := L),zero_add])

set_option backward.isDefEq.respectTransparency.types false in
/-- Residue-field degree on corresponding point fibres, including
nonclosed points and transports of the scalar structures. -/
theorem fieldDimension_fiber_square {l : P ⟶ T} {s : P ⟶ Z} {j : T ⟶ X} {i : Z ⟶ X}
    (sq : IsPullback l s j i) [SurjectiveOnStalks i] [LocallyOfFiniteType j] [LocallyOfFiniteType s]
    (z : Z) (w : s.fiber z) :
    (@CycleDimensionFunction.ofField (X.residueField (i z)) _ _ (j.fiberToSpecResidueField (i z))
      (fiber_locallyOfFiniteType j (i z))).dim (fiberComparison sq z w) =
    (@CycleDimensionFunction.ofField (Z.residueField z) _ _ (s.fiberToSpecResidueField z)
      (fiber_locallyOfFiniteType s z)).dim w := by
  let F := fiberComparison sq z
  have hF : IsIso F := fiberComparison_isIso sq z
  let a := s.fiberToSpecResidueField z
  let b := j.fiberToSpecResidueField (i z)
  let φ := i.residueFieldMap z
  have hs : F ≫ b = a ≫ Spec.map φ := pullback.lift_snd ..
  have he : pointTranscendenceDegree b (F w) = pointTranscendenceDegree a w :=
    (pointTranscendenceDegree_open F b w).trans
      ((congrArg (fun g ↦ pointTranscendenceDegree g w) hs).trans
        (changeField_iso φ (residueFieldMap_bijective i z).2 a w))
  exact congrArg (fun c : Cardinal ↦ (c.toNat : ℤ)) he

set_option backward.isDefEq.respectTransparency.types false in
/-- Relative pure dimension is unchanged when the base is restricted through
a stalk-surjective morphism; in particular this applies to every closed
subscheme, including a nonreduced one. -/
theorem FibersOfPureDimension.of_closed_square {l : P ⟶ T} {s : P ⟶ Z} {j : T ⟶ X} {i : Z ⟶ X}
    (sq : IsPullback l s j i) [SurjectiveOnStalks i] [LocallyOfFiniteType j] [LocallyOfFiniteType s]
    {r : ℕ} (hr : FibersOfPureDimension j r) : FibersOfPureDimension s r := by
  intro z w
  let F := fiberComparison sq z
  have hF : IsIso F := fiberComparison_isIso sq z
  have hg : F w.val ∈ genericPoints _ :=
    (mem_genericPoints_iff_coheight_zero _).mpr ((coheight_zero_image_iff F w.val).mpr
      (coheight_eq_zero_of_component_generic w.prop))
  exact (fieldDimension_fiber_square sq z w.val).symm.trans (hr (i z) ⟨_,hg⟩)

set_option backward.isDefEq.respectTransparency.types false in
theorem fiberPointCycle_square {l : P ⟶ T} {s : P ⟶ Z} {j : T ⟶ X} {i : Z ⟶ X}
    (sq : IsPullback l s j i) [SurjectiveOnStalks i] [LocallyOfFiniteType j] [QuasiCompact j]
    [LocallyOfFiniteType s] [QuasiCompact s] [CompactSpace T] [CompactSpace P] (z : Z) (w : s.fiber z) :
    fiberPointCycle s z (s.fiberι z w) = fiberPointCycle j (i z) (l (s.fiberι z w)) := by
  let F := fiberComparison sq z
  have hF : IsIso F := fiberComparison_isIso sq z
  have hh : F ≫ j.fiberι (i z) = s.fiberι z ≫ l := pullback.lift_fst ..
  have hp : j.fiberι (i z) (F w) = l (s.fiberι z w) :=
    congrArg (fun b : s.fiber z ⟶ T ↦ b w) hh
  rw [← hp, fiberPointCycle_at, fiberPointCycle_at]
  exact congrArg (fun n : ℕ∞ ↦ (n.toNat : ℤ))
    (length_of_ringEquiv (asIso (F.stalkMap w)).commRingCatIsoToRingEquiv).symm

/-- The projection of any Cartesian square of schemes has the same point
image as the inverse image of the opposite projection's range. -/
theorem range_of_pullback_square {l : P ⟶ T} {s : P ⟶ Z} {j : T ⟶ X} {i : Z ⟶ X}
    (sq : IsPullback l s j i) : Set.range l = j ⁻¹' Set.range i := by
  rw [← sq.isoPullback_hom_fst]
  change Set.range (((pullback.fst j i) : _ → _) ∘ (sq.isoPullback.hom : _ → _)) = _
  rw [Set.range_comp,sq.isoPullback.hom.surjective.range_eq,Set.image_univ,Scheme.Pullback.range_fst]

/-- Flat-cycle base change through any Cartesian presentation with closed
immersions. This also applies to the natural squares of affine bundles. -/
theorem fiberPullCycle_closed_square {l : P ⟶ T} {s : P ⟶ Z} {j : T ⟶ X} {i : Z ⟶ X}
    (sq : IsPullback l s j i) [IsClosedImmersion i] [IsClosedImmersion l]
    [LocallyOfFiniteType j] [QuasiCompact j] [LocallyOfFiniteType s] [QuasiCompact s]
    [CompactSpace X] [CompactSpace T] [CompactSpace Z] [CompactSpace P] (a : AlgebraicCycle Z ℤ) :
    fiberPullCycle j (cycleExtend (X := Z) (Y := X) ⟨i,i.isClosedEmbedding.injective⟩ a) =
      cycleExtend (X := P) (Y := T) ⟨l,l.isClosedEmbedding.injective⟩ (fiberPullCycle s a) := by
  ext t
  by_cases ht : t ∈ Set.range l
  · obtain ⟨u,rfl⟩ := ht
    have hv : j (l u) = i (s u) := congrArg (fun b : P ⟶ X ↦ b u) sq.w
    let e : Z ↪ X := ⟨i,i.isClosedEmbedding.injective⟩
    let e' : P ↪ T := ⟨l,l.isClosedEmbedding.injective⟩
    calc
      _ = (cycleExtend e a) (j (l u)) * fiberPointCycle j (j (l u)) (l u) := fiberPullCycle_at j _ _
      _ = a (s u) * fiberPointCycle s (s u) u := by
        rw [hv]
        have he := fiberPointCycle_square sq (s u) (s.asFiber u)
        have he' : fiberPointCycle j (i (s u)) (l u) = fiberPointCycle s (s u) u :=
          (congrArg (fun t ↦ fiberPointCycle j (i (s u)) (l t) = fiberPointCycle s (s u) t)
            (s.fiberι_asFiber u)).mp he.symm
        exact congrArg₂ (·*·) (cycleExtend_apply_image (X := Z) (Y := X) e a (s u)) he'
      _ = fiberPullCycle s a u := (fiberPullCycle_at s a u).symm
      _ = _ := (cycleExtend_apply_image (X := P) (Y := T) e' (fiberPullCycle s a) u).symm
  · have hji : j t ∉ Set.range i := by
      rwa [range_of_pullback_square sq] at ht
    rw [cycleExtend_apply_outside (X := P) (Y := T) _ _ ht, fiberPullCycle_at,
      cycleExtend_apply_outside (X := Z) (Y := X) _ _ hji,zero_mul]


/-- Exact closed-immersion base change on ordinary integer cycles, including
multiplicities at nonsmooth and inseparable fibres. -/
theorem fiberPullCycle_closed (j : T ⟶ X) (i : Z ⟶ X) [IsClosedImmersion i]
    [LocallyOfFiniteType j] [QuasiCompact j] [CompactSpace X] [CompactSpace T] [CompactSpace Z]
    [CompactSpace (pullback j i : Scheme.{u})] (a : AlgebraicCycle Z ℤ) :
    fiberPullCycle j (cycleExtend (X := Z) (Y := X) ⟨i,i.isClosedEmbedding.injective⟩ a) =
      cycleExtend (X := pullback j i) (Y := T)
        ⟨pullback.fst j i,(pullback.fst j i).isClosedEmbedding.injective⟩ (fiberPullCycle (pullback.snd j i) a) :=
  fiberPullCycle_closed_square (IsPullback.of_hasPullback j i) a

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
