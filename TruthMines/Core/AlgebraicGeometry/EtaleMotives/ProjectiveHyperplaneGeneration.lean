/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveHyperplaneLocalization
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineChowGeneration
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatChowLocalizationLadder

/-! # The hyperplane step in the projective bundle formula

A class on projective space over an arbitrary finite-type base is the sum of
a pullback from the base and the pushforward of a class on the true hyperplane.
No injectivity of the closed pushforward is used. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace

universe u
section
variable {k : Type u} [Field k] {U P X : Scheme.{u}}
  [_root_.AlgebraicGeometry.IsNoetherian U] [_root_.AlgebraicGeometry.IsNoetherian P] [_root_.AlgebraicGeometry.IsNoetherian X]
  (π : P ⟶ X) [LocallyOfFiniteType π] [QuasiCompact π] [Flat π] (j : U ⟶ P) [IsOpenImmersion j]
  (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] {r : ℕ} (hr : FibersOfPureDimension π r)
  (hc : FibersOfPureDimension (j ≫ π) r) (p : ℤ)

private theorem surj_restrict_flat_of_composite
    (h : Function.Surjective (chowFlatPull (j ≫ π) s hc p)) :
    Function.Surjective ((fieldOpenChowRestrict (π ≫ s) j (p+r)).comp (chowFlatPull π s hr p)) := by
  let J := fieldFlatChowPull (j ≫ π) s (j ≫ π ≫ s) (Category.assoc ..) hc p (p+r) rfl
  have he : J = (fieldOpenChowRestrict (π ≫ s) j (p+r)).comp (chowFlatPull π s hr p) := by
    apply AddMonoidHom.ext; intro x
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    apply congrArg (QuotientAddGroup.mk' _)
    apply Subtype.ext
    ext w
    change fiberPullCycle (j ≫ π) a.val w = fiberPullCycle π a.val (j w)
    rw [fiberPullCycle_comp,fiberPullCycle_apply_open]
  rw [← he]
  exact (fieldFlatChowPull_surjective_iff (j := j ≫ π) s (j ≫ π ≫ s) _ hc p _ rfl).mpr h

end
variable (ι k : Type u) [Fintype ι] [DecidableEq ι] [Field k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]

omit [DecidableEq ι] in
private theorem rank_affineIndices : Nat.card (affineIndices ι) = Fintype.card (Option ι)-1 := by
  classical
  rw [Nat.card_eq_fintype_card]
  simp [affineIndices]

omit [DecidableEq ι] [QuasiCompact s] in
private theorem surj_of_is_affine_projection
    (q : 𝔸(affineIndices ι; X) ⟶ X) [LocallyOfFiniteType q] [QuasiCompact q] [Flat q]
    (eq : q = 𝔸(affineIndices ι; X) ↘ X) (r : ℕ) (er : r = Nat.card (affineIndices ι)) (p : ℤ)
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian 𝔸(affineIndices ι; X)] :
    ∃ hq : FibersOfPureDimension q r, Function.Surjective (chowFlatPull q s hq p) := by
  subst q; subst r
  exact ⟨affineBundle_pureDimension _ _,chowAffinePull_surjective (affineIndices ι) s p⟩

/-- Projective-space Chow generation in one hyperplane step, over any finite-type base. -/
theorem affine_hyperplane_generation (p : ℤ) :
    let π := overProjection (Option ι) k s
    let F := π ≫ s
    let i := overHyperplane ι k s
    let r := Fintype.card (Option ι)-1
    letI := noetherianOverField s
    letI := noetherianOverField F
    letI := noetherian_of_immersion i
    ∀ z : ChowGroup (.ofField F) (p+r), ∃ (a : ChowGroup (.ofField s) p)
      (b : ChowGroup (.ofField (i ≫ F)) (p+r)),
      z = chowFlatPull π s (overPureDimension _ k s) p a + fieldClosedChowPush F i (p+r) b := by
  dsimp only
  let π := overProjection (Option ι) k s
  let F := π ≫ s
  let i := overHyperplane ι k s
  let j := overAffinePiece ι k s
  let r := Fintype.card (Option ι)-1
  have := noetherianOverField s
  have := noetherianOverField F
  have := noetherian_of_immersion i
  have := noetherian_of_immersion j
  let hr := overPureDimension (Option ι) k s
  have ej : j ≫ π = 𝔸(affineIndices ι; X) ↘ X := overAffinePiece_projection ι k s
  obtain ⟨hc,hs⟩ := surj_of_is_affine_projection ι k s (j ≫ π) ej r (rank_affineIndices ι).symm p
  have hu := surj_restrict_flat_of_composite π j s hr hc p hs
  have hloc := (chowHyperplaneLocalization ι k s (p+r)).1
  intro z
  obtain ⟨a,ha⟩ := hu (fieldOpenChowRestrict F j (p+r) z)
  have hzero : fieldOpenChowRestrict F j (p+r) (z-chowFlatPull π s hr p a) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr ha.symm
  obtain ⟨b,hb⟩ := (hloc (z-chowFlatPull π s hr p a)).mp hzero
  exact ⟨a,b,by rw [hb]; abel⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
