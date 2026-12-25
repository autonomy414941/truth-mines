/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.AffineLineChowHomotopy
public import TruthMines.Core.Geometry.EtaleMotives.AffineChowGeneration

/-! # Integral Chow homotopy invariance for affine space of arbitrary finite rank -/
open AlgebraicGeometry CategoryTheory Limits
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {K : Type u} [Field K] {T X Y : Scheme.{u}}
variable [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]

private def ReflectsRelations (j : T ⟶ X) [LocallyOfFiniteType j] [QuasiCompact j]
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (r : ℕ) : Prop :=
  ∀ (p : ℤ) (a : degreeCycles (.ofField s) p),
    fiberPullCycle j a.val ∈ relationCycles (.ofField (j ≫ s)) (p+r) →
      a.val ∈ relationCycles (.ofField s) p

private theorem reflects_iff (j : T ⟶ X) [LocallyOfFiniteType j] [QuasiCompact j] [AlgebraicGeometry.Flat j]
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] {r : ℕ} (hr : FibersOfPureDimension j r) :
    ReflectsRelations j s r ↔ ∀ p, Function.Injective (chowFlatPull j s hr p) := by
  constructor
  · intro h p
    apply (injective_iff_map_eq_zero _).mpr
    rintro a ha
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    apply (mem_relationCycles_iff _ _ _).mp
    apply h p c
    exact (mem_relationCycles_iff _ _ _).mpr ((QuotientAddGroup.eq_zero_iff _).mp ha)
  · intro h p c hc
    have hz : chowFlatPull j s hr p ((QuotientAddGroup.mk' _) c) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ((mem_relationCycles_iff _ _ _).mp hc)
    have h0 : (QuotientAddGroup.mk' _) c = (0 : ChowGroup (.ofField s) p) :=
      (h p) (hz.trans (map_zero _).symm)
    exact (mem_relationCycles_iff _ _ _).mpr ((QuotientAddGroup.eq_zero_iff _).mp h0)

private theorem reflects_iso (e : T ≅ X) (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] :
    ReflectsRelations e.hom s 0 := by
  intro p a ha
  have h := fiberPullCycle_relation e.inv (e.hom ≫ s) (pureDimension_openOverField e.inv (e.hom ≫ s)) (p+0) ha
  have eq : fiberPullCycle e.inv (fiberPullCycle e.hom a.val) = a.val := by
    ext x
    rw [fiberPullCycle_apply_open,fiberPullCycle_apply_open]
    simp
  rw [eq,ofField_congr (e.inv_hom_id_assoc s)] at h
  simpa only [Nat.cast_zero,add_zero] using h

private theorem reflects_comp (i : T ⟶ Y) (j : Y ⟶ X) [LocallyOfFiniteType i] [QuasiCompact i]
    [AlgebraicGeometry.Flat i] [LocallyOfFiniteType j] [QuasiCompact j]
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] {r q : ℕ}
    (hr : FibersOfPureDimension j r) (hi : ReflectsRelations i (j ≫ s) q) (hj : ReflectsRelations j s r) :
    ReflectsRelations (i ≫ j) s (r+q) := by
  intro p a ha
  apply hj p a
  let b := fiberPullGraded j s hr p a
  apply hi (p+r) b
  change fiberPullCycle i (fiberPullCycle j a.val) ∈ _
  rw [← fiberPullCycle_comp,← ofField_congr (Category.assoc i j s)]
  simpa only [Nat.cast_add,add_assoc] using ha

private theorem reflects_congr {i j : T ⟶ X} [LocallyOfFiniteType i] [QuasiCompact i]
    [LocallyOfFiniteType j] [QuasiCompact j] (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s]
    {r q : ℕ} (e : i = j) (er : r = q) (h : ReflectsRelations i s r) : ReflectsRelations j s q := by
  subst j; subst q; exact h

theorem chowAffinePull_injective (n : Type u) [Finite n] (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s]
    (hX : HasFiniteAffineNeighborhoods X) (p : ℤ) :
    letI := noetherian_affineSpace n X
    Function.Injective (chowAffinePull n s p) := by
  haveI := noetherian_affineSpace n X
  apply (reflects_iff _ s (affineBundle_pureDimension n X)).mp _ p
  let Q (m : Type u) := ∀ [Finite m], letI := noetherian_affineSpace m X
    ReflectsRelations (𝔸(m; X) ↘ X) s (Nat.card m)
  suffices H : Q n from H
  apply Finite.induction_empty_option (P := Q)
  · intro a b e H hb
    have : Finite a := Finite.of_equiv b e.symm
    haveI := noetherian_affineSpace a X
    haveI := noetherian_affineSpace b X
    let E := affineReindexIso X a e
    have h := reflects_comp E.hom (𝔸(a; X) ↘ X) s (affineBundle_pureDimension a X)
      (reflects_iso E _) (H : ReflectsRelations _ s _)
    exact reflects_congr (i := E.hom ≫ (𝔸(a; X) ↘ X)) s (AffineSpace.reindex_over _ _) (by simpa using Nat.card_congr e) h
  · intro hp
    haveI := noetherian_affineSpace PEmpty.{u+1} X
    exact reflects_congr s rfl (by simp) (reflects_iso (affineEmptyIso X PEmpty.{u+1}) s)
  · intro a ha H hO
    haveI := noetherian_affineSpace a X
    haveI := noetherian_affineSpace (Option a) X
    let A := 𝔸(a; X)
    let g := A ↘ X
    let j := 𝔸(PUnit.{u+1}; A) ↘ A
    haveI := noetherian_affineSpace PUnit.{u+1} A
    have hj := (reflects_iff j (g ≫ s) (affineLine_pureOne _ A)).mpr
      (chowAffineLinePull_injective _ (g ≫ s) (finiteAffineNeighborhoods_of_affineMap g hX))
    have h := reflects_comp j g s (affineBundle_pureDimension a X) hj (H : ReflectsRelations g s (Nat.card a))
    let e := affineOptionIso X a
    have hc := reflects_comp e.hom (j ≫ g) s
      (FibersOfPureDimension.comp j g (affineBundle_pureDimension a X) (affineLine_pureOne _ A))
      (reflects_iso e _) h
    exact reflects_congr s (affineOptionIso_over X a) (by simp [Nat.card_eq_fintype_card]) hc

/-- For any finite rank, flat pullback along the native projection of the
trivial affine-space bundle is an integral isomorphism, in every degree. -/
def chowAffineSpaceHomotopyEquiv (n : Type u) [Finite n] (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s]
    (hX : HasFiniteAffineNeighborhoods X) (p : ℤ) :
    letI := noetherian_affineSpace n X
    ChowGroup (.ofField s) p ≃+ ChowGroup (.ofField ((𝔸(n; X) ↘ X) ≫ s)) (p+Nat.card n) := by
  haveI := noetherian_affineSpace n X
  exact AddEquiv.ofBijective _ ⟨chowAffinePull_injective n s hX p,chowAffinePull_surjective n s p⟩

end TruthMines.Core.Geometry.EtaleMotives

