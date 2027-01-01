module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowGroups

/-!
# Closed and open maps on graded cycles

These maps act on the same subgroup of the native cycle group used to
define rational equivalence. An elementary splitting on cycles is used only
before passage to the quotient.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Set

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u

variable {X Y : Scheme.{u}}

section CompactMaps

variable [CompactSpace X] [CompactSpace Y]
    (δX : CycleDimensionFunction X) (δY : CycleDimensionFunction Y) (k : ℤ)

/-- Extension along a grading-compatible injection at the cycle level. -/
def extendGraded (e : X ↪ Y) (he : ∀ x, δY.dim (e x) = δX.dim x) :
    degreeCycles δX k →+ degreeCycles δY k where
  toFun c := ⟨cycleExtend e c.1, by
    intro y hy
    obtain ⟨x, rfl⟩ : y ∈ Set.range e :=
      by_contra fun h => hy (cycleExtend_apply_outside _ _ h)
    exact (he x).trans (c.2 (show c.1 x ≠ 0 from fun hz =>
      hy ((cycleExtend_apply_image e c.1 x).trans hz)))⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.1 b.1)

/-- Restriction along a grading-compatible injection at the cycle level. -/
def restrictGraded (e : X ↪ Y) (he : ∀ x, δY.dim (e x) = δX.dim x) :
    degreeCycles δY k →+ degreeCycles δX k where
  toFun c := ⟨cycleRestrict e c.1, fun x hx => (he x).symm.trans (c.2 hx)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.1 b.1)

variable {δX δY k}

@[simp] theorem restrictGraded_extendGraded (e : X ↪ Y)
    (he : ∀ x, δY.dim (e x) = δX.dim x) (c : degreeCycles δX k) :
    restrictGraded δX δY k e he (extendGraded δX δY k e he c) = c :=
  Subtype.ext (cycleRestrict_extend e c.1)

/-- The closed pushforward on cycles homogeneous of degree `k`. -/
def closedGradedPush (i : X ⟶ Y) [IsClosedImmersion i] (δ : CycleDimensionFunction Y) (k : ℤ) :
    degreeCycles (δ.onClosed i) k →+ degreeCycles δ k :=
  extendGraded _ _ _ ⟨i, i.isClosedEmbedding.injective⟩ (fun _ => rfl)

/-- The closed pushforward on graded cycles is the existing geometric
pushforward weighted by actual residue-field degrees. -/
theorem closedGradedPush_eq_nativeMap (i : X ⟶ Y) [IsClosedImmersion i]
    (δ : CycleDimensionFunction Y) (k : ℤ) (c : degreeCycles (δ.onClosed i) k) :
    (closedGradedPush i δ k c).1 = AlgebraicCycle.map i (δ.dim ∘ i) δ.dim c.1 :=
  (closedCyclePush_eq_extend i δ.dim c.1).symm

/-- The open restriction on cycles homogeneous of degree `k`. -/
def openGradedRestrict (j : X ⟶ Y) [IsOpenImmersion j] (δ : CycleDimensionFunction Y) (k : ℤ) :
    degreeCycles δ k →+ degreeCycles (δ.onOpen j) k :=
  restrictGraded _ _ _ ⟨j, j.isOpenEmbedding.injective⟩ (fun _ => rfl)

/-- Every homogeneous cycle on the open extends to the ambient scheme. -/
theorem openGradedRestrict_surjective (j : X ⟶ Y) [IsOpenImmersion j]
    (δ : CycleDimensionFunction Y) (k : ℤ) : Function.Surjective (openGradedRestrict j δ k) := by
  intro c
  let e : X ↪ Y := ⟨j, j.isOpenEmbedding.injective⟩
  exact ⟨extendGraded (δ.onOpen j) δ k e (fun _ => rfl) c,
    restrictGraded_extendGraded e (fun _ => rfl) c⟩

end CompactMaps

/-- Compose an integral closed subscheme with a closed immersion. -/
def IntegralSubscheme.compClosed (W : IntegralSubscheme X) (i : X ⟶ Y) [IsClosedImmersion i] :
    IntegralSubscheme Y where
  carrier := W.carrier
  inclusion := W.inclusion ≫ i

theorem IntegralSubscheme.extend_divisor_compClosed
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (W : IntegralSubscheme X) (i : X ⟶ Y) [IsClosedImmersion i] (f : W.carrier.functionField) :
    cycleExtend ⟨i, i.isClosedEmbedding.injective⟩ (W.divisor f) = (W.compClosed i).divisor f :=
  cycleExtend_comp ⟨W.inclusion, W.inclusion.isClosedEmbedding.injective⟩
    ⟨i, i.isClosedEmbedding.injective⟩ (principalCycle f)

/-- Closed pushforward maps each geometric generator to a geometric generator. -/
theorem closedGradedPush_generator
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (i : X ⟶ Y) [IsClosedImmersion i] (δ : CycleDimensionFunction Y) (k : ℤ)
    {c : degreeCycles (δ.onClosed i) k} (hc : IsRationalGenerator (δ.onClosed i) k c) :
    IsRationalGenerator δ k (closedGradedPush i δ k c) := by
  obtain ⟨W, h, f, hf, rfl⟩ := hc
  exact ⟨W.compClosed i, h, f, hf, Subtype.ext (W.extend_divisor_compClosed i f)⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
