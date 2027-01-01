module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowRestriction
public import Mathlib.Algebra.Exact.Basic

/-!
# The localization sequence for Chow groups

Let a closed subscheme and an open subscheme of a Noetherian scheme have
complementary point sets. For any dimension function and any integer degree,
the closed pushforward and open restriction form an exact sequence ending in
zero. No regularity, irreducibility, or normality of the ambient scheme is
needed. No injectivity is asserted at the closed end.

References: Fulton, *Intersection Theory*, Proposition 1.8; Stacks Project,
Tag 02RX (compare its version for locally Noetherian schemes under the Stacks
dimension hypotheses; here the general variant assumes a Noetherian scheme with a dimension function).
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Set

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u

variable {Z U X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian Z] [_root_.AlgebraicGeometry.IsNoetherian U]
  [_root_.AlgebraicGeometry.IsNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X)
  [IsOpenImmersion j] (hc : Set.range i = (Set.range j)ᶜ) (δ : CycleDimensionFunction X) (k : ℤ)

include hc in
/-- A closed pushforward restricts to zero on its complementary open. -/
theorem restrict_closedPush_zero (c : degreeCycles (δ.onClosed i) k) :
    openGradedRestrict j δ k (closedGradedPush i δ k c) = 0 := by
  apply Subtype.ext
  ext u
  apply cycleExtend_apply_outside
  change j u ∉ Set.range i
  rw [hc]
  exact fun h => h ⟨u, rfl⟩

include hc in
/-- A homogeneous cycle vanishing on the open is a closed pushforward. -/
theorem closedCycleLiftOfZero {c : degreeCycles δ k} (h : openGradedRestrict j δ k c = 0) :
    ∃ z : degreeCycles (δ.onClosed i) k, closedGradedPush i δ k z = c := by
  let e : Z ↪ X := ⟨i, i.isClosedEmbedding.injective⟩
  have hs : c.1.support ⊆ Set.range i := by
    rw [hc]
    intro x hx
    rintro ⟨u, rfl⟩
    exact hx (congrArg (fun q : degreeCycles (δ.onOpen j) k => q.1 u) h)
  exact ⟨restrictGraded (δ.onClosed i) δ k e (fun _ => rfl) c,
    Subtype.ext (cycleExtend_restrict_of_support e c.1 hs)⟩

include hc in
/-- The cycle-level localization statement: a rational equivalence on the
open lifts to the ambient scheme, up to a cycle on the closed complement. -/
theorem lift_open_rational_relation (a : degreeCycles δ k)
    (ha : openGradedRestrict j δ k a ∈ rationalEquivalences (δ.onOpen j) k) :
    ∃ z : degreeCycles (δ.onClosed i) k,
      a - closedGradedPush i δ k z ∈ rationalEquivalences δ k := by
  rw [← openGradedRestrict_relations_image j δ k] at ha
  obtain ⟨b, hb, hba⟩ := ha
  have hz : openGradedRestrict j δ k (a - b) = 0 := by rw [map_sub, hba, sub_self]
  obtain ⟨z, hzc⟩ := closedCycleLiftOfZero i j hc δ k hz
  exact ⟨z, by rwa [hzc, sub_sub_cancel]⟩

/-- Open restriction is surjective on Chow groups. -/
theorem openChowRestrict_surjective : Function.Surjective (openChowRestrict j δ k) := by
  intro c
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective _ c
  obtain ⟨x, hx⟩ := openGradedRestrict_surjective j δ k u
  exact ⟨QuotientAddGroup.mk' _ x, congrArg (QuotientAddGroup.mk' _) hx⟩

include hc in
/-- **Localization for integral Chow groups.** Closed pushforward followed by
open restriction is exact in the middle, and the open restriction is onto. -/
theorem chow_localization :
    Function.Exact (closedChowPush i δ k) (openChowRestrict j δ k) ∧
      Function.Surjective (openChowRestrict j δ k) := by
  refine ⟨?_, openChowRestrict_surjective j δ k⟩
  intro q
  constructor
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    intro hz
    have ha : openGradedRestrict j δ k a ∈ rationalEquivalences (δ.onOpen j) k :=
      (QuotientAddGroup.eq_zero_iff _).1 hz
    obtain ⟨z, hza⟩ := lift_open_rational_relation i j hc δ k a ha
    refine ⟨QuotientAddGroup.mk' _ z, ?_⟩
    exact ((QuotientAddGroup.eq_iff_sub_mem).2 hza).symm
  · rintro ⟨z, rfl⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
    change QuotientAddGroup.mk' _ (openGradedRestrict j δ k (closedGradedPush i δ k a)) = 0
    rw [restrict_closedPush_zero i j hc δ k a, map_zero]

include hc in
/-- The same exact sequence on separately constructed point-compatible
gradings; its statement contains no type transports. -/
theorem chow_localization_compatible (δZ : CycleDimensionFunction Z) (δU : CycleDimensionFunction U)
    (hi : ∀ z, δ.dim (i z) = δZ.dim z) (hj : ∀ u, δ.dim (j u) = δU.dim u) :
    Function.Exact (closedChowPushCompatible i δZ δ k hi) (openChowRestrictCompatible j δ δU k hj) ∧
      Function.Surjective (openChowRestrictCompatible j δ δU k hj) := by
  have ei : δ.onClosed i = δZ := CycleDimensionFunction.ext hi
  have ej : δ.onOpen j = δU := CycleDimensionFunction.ext hj
  subst δZ δU
  exact chow_localization i j hc δ k

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
