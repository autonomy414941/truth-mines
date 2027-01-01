module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricDivisorSquare
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Descent of cycle maps to rational equivalence

Intersecting a closed integral subscheme with an open gives either the empty
subscheme or a nonempty integral open in the original. In the first case
the restricted divisor vanishes. In the second it is again a full principal
divisor. Conversely each relation on the open lifts by schematic closure.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u

variable {U X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian U] [_root_.AlgebraicGeometry.IsNoetherian X]
    (j : U ⟶ X) [IsOpenImmersion j]

/-- The nonempty pullback of an integral closed subscheme to an open. -/
def IntegralSubscheme.intersectOpen (B : IntegralSubscheme X)
    (hne : Nonempty ↥(pullback j B.inclusion)) : IntegralSubscheme U where
  carrier := pullback j B.inclusion
  inclusion := pullback.fst j B.inclusion
  integral := isIntegral_of_isOpenImmersion (pullback.snd j B.inclusion)

/-- Restricting a principal relation either kills it or produces a geometric
generator in exactly the original degree. -/
theorem openGradedRestrict_generator (δ : CycleDimensionFunction X) (k : ℤ)
    {d : degreeCycles δ k} (hd : IsRationalGenerator δ k d) :
    openGradedRestrict j δ k d = 0 ∨
    IsRationalGenerator (δ.onOpen j) k (openGradedRestrict j δ k d) := by
  obtain ⟨B, h, f, hf, rfl⟩ := hd
  by_cases hne : Nonempty ↥(pullback j B.inclusion)
  · right
    let A := B.intersectOpen j hne
    let t : A.carrier ⟶ B.carrier := pullback.snd j B.inclusion
    have : IsOpenImmersion t := by
      change IsOpenImmersion (pullback.snd j B.inclusion)
      infer_instance
    have sq : A.inclusion ≫ j = t ≫ B.inclusion := pullback.condition
    have hr : j ⁻¹' Set.range B.inclusion = Set.range A.inclusion :=
      (Scheme.Pullback.range_fst j B.inclusion).symm
    have hdeg : (δ.onOpen j).dim (A.inclusion (genericPoint A.carrier)) = k + 1 := by
      change δ.dim (j (A.inclusion (genericPoint A.carrier))) = _
      rw [genericPoint_divisor_square j A B t sq]
      exact h
    exact ⟨A, hdeg, (openFunctionFieldIso t).hom f,
      ((map_ne_zero (openFunctionFieldIso t).hom.hom).2 hf),
      Subtype.ext (restrict_divisor_square j A B t sq hr f)⟩
  · left
    apply Subtype.ext
    ext u
    change B.divisor f (j u) = 0
    apply cycleExtend_apply_outside
    intro hu
    have hh : u ∈ Set.range (pullback.fst j B.inclusion) :=
      (Scheme.Pullback.range_fst j B.inclusion).symm ▸ hu
    exact hne ⟨hh.choose⟩

/-- Closed pushforward respects rational equivalence. -/
theorem closedGradedPush_preserves {Z : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian Z]
    (i : Z ⟶ X) [IsClosedImmersion i] (δ : CycleDimensionFunction X) (k : ℤ) :
    rationalEquivalences (δ.onClosed i) k ≤
      (rationalEquivalences δ k).comap (closedGradedPush i δ k) := by
  apply (AddSubgroup.closure_le _).2
  intro c hc
  exact AddSubgroup.subset_closure (closedGradedPush_generator i δ k hc)

/-- Open restriction preserves rational equivalence on all cycles. -/
theorem openGradedRestrict_preserves (δ : CycleDimensionFunction X) (k : ℤ) :
    rationalEquivalences δ k ≤
      (rationalEquivalences (δ.onOpen j) k).comap (openGradedRestrict j δ k) := by
  apply (AddSubgroup.closure_le _).2
  intro d hd
  rcases openGradedRestrict_generator j δ k hd with h | h
  · exact (show openGradedRestrict j δ k d ∈ rationalEquivalences (δ.onOpen j) k from
      h ▸ (rationalEquivalences _ _).zero_mem)
  · exact AddSubgroup.subset_closure h

/-- Lifting the full set of geometric generators gives precisely the
rational-equivalence subgroup on the open. -/
theorem openGradedRestrict_relations_image (δ : CycleDimensionFunction X) (k : ℤ) :
    (rationalEquivalences δ k).map (openGradedRestrict j δ k) =
      rationalEquivalences (δ.onOpen j) k := by
  apply le_antisymm (AddSubgroup.map_le_iff_le_comap.2 (openGradedRestrict_preserves j δ k))
  apply (AddSubgroup.closure_le _).2
  intro c hc
  obtain ⟨d, hd, hdc⟩ := openGradedRestrict_lift_generator j δ k hc
  exact ⟨d, AddSubgroup.subset_closure hd, hdc⟩

/-- Pushforward between independently graded Chow groups; the cycle map
is the native closed pushforward (`closedGradedPush_eq_nativeMap`). -/
def closedChowPushCompatible {Z : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian Z]
    (i : Z ⟶ X) [IsClosedImmersion i] (δZ : CycleDimensionFunction Z)
    (δ : CycleDimensionFunction X) (k : ℤ) (h : ∀ z, δ.dim (i z) = δZ.dim z) :
    ChowGroup δZ k →+ ChowGroup δ k :=
  QuotientAddGroup.map _ _ (extendGraded δZ δ k ⟨i, i.isClosedEmbedding.injective⟩ h) (by
    have he : δ.onClosed i = δZ := CycleDimensionFunction.ext h
    subst δZ
    exact closedGradedPush_preserves i δ k)

/-- Restriction between independently graded Chow groups. -/
def openChowRestrictCompatible (δ : CycleDimensionFunction X) (δU : CycleDimensionFunction U)
    (k : ℤ) (h : ∀ u, δ.dim (j u) = δU.dim u) : ChowGroup δ k →+ ChowGroup δU k :=
  QuotientAddGroup.map _ _ (restrictGraded δU δ k ⟨j, j.isOpenEmbedding.injective⟩ h) (by
    have he : δ.onOpen j = δU := CycleDimensionFunction.ext h
    subst δU
    exact openGradedRestrict_preserves j δ k)

/-- Closed pushforward with the induced dimension function; its underlying
cycle operation is `AlgebraicCycle.map` by `closedGradedPush_eq_nativeMap`. -/
def closedChowPush {Z : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian Z]
    (i : Z ⟶ X) [IsClosedImmersion i] (δ : CycleDimensionFunction X) (k : ℤ) :
    ChowGroup (δ.onClosed i) k →+ ChowGroup δ k :=
  closedChowPushCompatible i _ δ k (fun _ => rfl)

/-- Open restriction with the induced dimension function. -/
def openChowRestrict (δ : CycleDimensionFunction X) (k : ℤ) :
    ChowGroup δ k →+ ChowGroup (δ.onOpen j) k :=
  openChowRestrictCompatible j δ _ k (fun _ => rfl)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
