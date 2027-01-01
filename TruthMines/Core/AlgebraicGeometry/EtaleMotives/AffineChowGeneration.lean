/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPullGeneration
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineLineChowPullback
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineSpaceLineTower

/-! # Integral Chow classes on relative affine space, in every finite rank -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- Finite-dimensional affine space over a Noetherian scheme is Noetherian. -/
theorem noetherian_affineSpace (n : Type u) [Finite n] (X : Scheme.{u}) [_root_.AlgebraicGeometry.IsNoetherian X] :
    _root_.AlgebraicGeometry.IsNoetherian 𝔸(n; X) := by
  let j := 𝔸(n; X) ↘ X
  have := LocallyOfFiniteType.isLocallyNoetherian j
  have : CompactSpace 𝔸(n; X) := (quasiCompact_iff_compactSpace j).mp inferInstance
  exact {}

theorem ChowGenerated.congr {T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian T] [_root_.AlgebraicGeometry.IsNoetherian X]
    {a b : T ⟶ X} [LocallyOfFiniteType a] [QuasiCompact a] [LocallyOfFiniteType b] [QuasiCompact b]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {r s : ℕ} (he : a = b) (hd : r = s)
    (h : ChowGenerated a f r) : ChowGenerated b f s := by
  subst b; subst s; exact h

/-- Flat pullback to relative affine space generates all Chow classes in
the shifted dimension. The induction uses real isomorphisms of schemes over
the base and the integral affine-line result, not an induction on coordinates
inside the definition of Chow groups. -/
theorem chowGenerated_affineSpace (n : Type u) [Finite n] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [_root_.AlgebraicGeometry.IsNoetherian X] :
    letI := noetherian_affineSpace n X
    ChowGenerated (𝔸(n; X) ↘ X) f (Nat.card n) := by
  let Q (m : Type u) : Prop := ∀ [h : Finite m], letI := noetherian_affineSpace m X
    ChowGenerated (𝔸(m; X) ↘ X) f (Nat.card m)
  suffices h : Q n from h
  apply Finite.induction_empty_option (P := Q)
  · intro a b e H hb
    have : Finite a := Finite.of_equiv b e.symm
    haveI := noetherian_affineSpace a X
    haveI := noetherian_affineSpace b X
    have h := ChowGenerated.iso_comp (affineReindexIso X a e) (𝔸(a; X) ↘ X) f H
    exact ChowGenerated.congr (a := (affineReindexIso X a e).hom ≫ (𝔸(a; X) ↘ X))
      f (AffineSpace.reindex_over _ _) (Nat.card_congr e) h
  · intro h
    haveI := noetherian_affineSpace PEmpty.{u+1} X
    exact (ChowGenerated.iso (affineEmptyIso X PEmpty.{u+1}) f).congr f rfl (by simp)
  · intro a ha H hO
    haveI := noetherian_affineSpace a X
    haveI := noetherian_affineSpace (Option a) X
    let A := 𝔸(a; X)
    let g := A ↘ X
    let j := 𝔸(PUnit.{u+1}; A) ↘ A
    haveI := noetherian_affineSpace PUnit.{u+1} A
    have hj : ChowGenerated j (g ≫ f) 1 :=
      (chowGenerated_iff_surjective j (g ≫ f) (affineLine_pureOne _ A)).mpr
        (chowAffineLinePull_surjective _ (g ≫ f))
    have h := ChowGenerated.comp j g f (affineLine_pureOne _ A) (H : ChowGenerated g f (Nat.card a)) hj
    have ht := ChowGenerated.iso_comp (affineOptionIso X a) (j ≫ g) f h
    exact ht.congr f (affineOptionIso_over X a) (by simp [Nat.card_eq_fintype_card])

/-- All integral Chow classes on the relative affine scheme of arbitrary
finite rank come from classes over the base field in the correct dimension. -/
theorem chowAffinePull_surjective (n : Type u) [Finite n] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [_root_.AlgebraicGeometry.IsNoetherian X] (p : ℤ) :
    letI := noetherian_affineSpace n X
    Function.Surjective (chowAffinePull n f p) := by
  haveI := noetherian_affineSpace n X
  exact (chowGenerated_iff_surjective _ f (affineBundle_pureDimension n X)).mp (chowGenerated_affineSpace n f) p

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
