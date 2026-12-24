module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences

/-!
# Small étale site and étale sheaf cohomology

This file connects Mathlib's small étale site `AlgebraicGeometry.Scheme.smallEtaleTopology`
with its `Ext`-based sheaf cohomology `CategoryTheory.Sheaf.H` and long exact sequence
`CategoryTheory.Sheaf.H.longSequence`.

It establishes:
- `etaleTopology_le_fppfTopology` and subcanonicity of the big étale topology
  (`Scheme.etaleTopology.Subcanonical`),
- the terminal object `terminalEtale X` of `X.Etale`,
- continuity of `Scheme.Etale.forget X` (and hence `Scheme.Etale.forget X ⋙ Over.forget X`)
  from the small étale site to the big étale site,
- the degree-`q` étale sheaf cohomology `etaleH X F q : Type u` (via `IsGrothendieckAbelian`).

References:
- J. S. Milne, *Étale Cohomology*, Ch. II, §§1–3 and Ch. III, §1.
- The Stacks Project, Tag 021L (Section 34.7), Tag 023Q (Lemma 35.13.7), Tag 03O4 (Remark 59.15.9), Tag 03PH (Lemma 59.27.2), Tag 03PI (Definition 59.27.3).
-/

@[expose] public section

universe u

open CategoryTheory Opposite Limits AlgebraicGeometry

namespace TruthMines.Core.Geometry.EtaleMotives

/-- The big étale precoverage is coarser than (contained in) the fppf precoverage (Tag 021L). -/
lemma etalePrecoverage_le_fppfPrecoverage :
    Scheme.etalePrecoverage.{u} ≤ Scheme.fppfPrecoverage.{u} :=
  Scheme.precoverage_mono fun _ _ _ _ ↦ ⟨inferInstance, inferInstance⟩

/-- The big étale Grothendieck topology is coarser than (contained in) the fppf topology
(Tag 021L). -/
lemma etaleTopology_le_fppfTopology :
    Scheme.etaleTopology.{u} ≤ Scheme.fppfTopology.{u} :=
  Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage

/-- The big étale topology on `Scheme.{u}` is subcanonical (Milne Ch. II, §1 / Tag 023Q, Tag 03O4, Tag 03PH). -/
instance : Scheme.etaleTopology.{u}.Subcanonical :=
  .of_le etaleTopology_le_fppfTopology

/-- The terminal object `(id : X ⟶ X)` of the small étale site `X.Etale`. -/
abbrev terminalEtale (X : Scheme.{u}) : X.Etale :=
  Scheme.Etale.mk (𝟙 X)

/-- `(id : X ⟶ X)` is terminal in `X.Etale`. -/
def isTerminalEtale (X : Scheme.{u}) : IsTerminal (terminalEtale X) :=
  IsTerminal.ofUniqueHom
    (fun U ↦ MorphismProperty.Over.homMk U.hom (by change U.hom ≫ 𝟙 X = U.hom; simp))
    (fun U f ↦ by
      apply MorphismProperty.Over.Hom.ext
      have hw : f.left ≫ 𝟙 X = U.hom := f.w
      exact (Category.comp_id f.left).symm.trans hw)

/-- A single surjective étale morphism generates a covering sieve in `X.smallEtaleTopology`. -/
lemma ofArrows_singleton_mem_smallEtaleTopology {X : Scheme.{u}} {Z W : X.Etale}
    (f : Z ⟶ W) [Surjective f.left] :
    Sieve.ofArrows (fun _ : PUnit.{1} ↦ Z) (fun _ ↦ f) ∈ X.smallEtaleTopology W := by
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  ext w
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  exact ⟨PUnit.unit, f.left.surjective w⟩

private lemma coverPreserving_smallForget {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] [P.IsMultiplicative] (X : Scheme.{u}) :
    CoverPreserving (X.smallGrothendieckTopology P) (X.overGrothendieckTopology P)
      (MorphismProperty.Over.forget P ⊤ X) := by
  refine ⟨fun {U} {R} hR ↦ ?_⟩
  obtain ⟨𝒰, h𝒰, hP, hle⟩ := (Scheme.mem_smallGrothendieckTopology U R).1 hR
  refine (Scheme.mem_overGrothendieckTopology P _ _).2 ⟨𝒰, h𝒰, ?_⟩
  rintro _ _ ⟨i⟩
  exact Sieve.image_mem_functorPushforward _ _ (hle _ _ ⟨i⟩)

/-- The inclusion `X.Etale ⥤ Over X` is continuous from the small étale site to the over étale
site. -/
instance isContinuous_etaleForget (X : Scheme.{u}) :
    (Scheme.Etale.forget X).IsContinuous
      X.smallEtaleTopology (X.overGrothendieckTopology @Etale) := by
  have : RepresentablyFlat (Scheme.Etale.forget X) :=
    flat_of_preservesFiniteLimits (Scheme.Etale.forget X)
  exact Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
    (coverPreserving_smallForget (P := @Etale) X)

/-- Degree-`q` étale sheaf cohomology `H^q_{\text{ét}}(X, F)` on the small étale site of `X`,
defined as `CategoryTheory.Sheaf.H F q` (an `Ext`-group in the Grothendieck abelian category
`Sheaf X.smallEtaleTopology AddCommGrpCat.{u}`). -/
abbrev etaleH (X : Scheme.{u}) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    Type u :=
  CategoryTheory.Sheaf.H F q

end TruthMines.Core.Geometry.EtaleMotives
