/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.ProjectiveEnvelope
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.RegularExceptionalCharts
public import TruthMines.Core.Geometry.EtaleMotives.ChowEnvelopeDescent
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.ProperBlowupDegree

/-! # Integral envelopes for blowups in positive-codimension regular centres

Above a point of the centre use a split point of the genuine exceptional
projective bundle. Off the centre use the genuine open isomorphism.
The pointwise residue fields, not just arithmetic degrees in a quotient
or topological surjectivity, are preserved. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.Geometry.EtaleMotives ChowPush NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup.Chow
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem split_under_immersion {X Y Z W : Scheme.{u}} {p : Y ⟶ X} {i : Z ⟶ X}
    {j : W ⟶ Y} {q : W ⟶ Z} [SurjectiveOnStalks i] [SurjectiveOnStalks j]
    (sq : j ≫ p = q ≫ i) (hq : IsCompletelyDecomposed q) (z : Z) :
    ∃ y : Y, p y = i z ∧ IsIso (p.residueFieldMap y) := by
  obtain ⟨w,e,hd⟩ := hq z
  have hc := congrArg (fun a : W ⟶ X ↦ a.residueDegree w) sq
  have hq1 := (residueDegree_eq_one_iff q w).mpr hd
  simp only [scheme_residueDegree_comp,residueDegree_of_surjective_stalk j,
    residueDegree_of_surjective_stalk i,hq1,mul_one,one_mul] at hc
  exact ⟨j w,(congrArg (fun a : W ⟶ X ↦ a w) sq).trans (congrArg i e),
    (residueDegree_eq_one_iff p (j w)).mp hc⟩

theorem regularBlowup_completelyDecomposed {k : Type u} [Field k] {X : Scheme.{u}}
    (I : X.IdealSheafData) (n : ℕ) (h : LocallyRegularSequence I (n+1))
    (s : X ⟶ Spec (.of k)) [IsSeparated s] : IsCompletelyDecomposed (projection I) := by
  intro x
  by_cases hx : x ∈ I.support
  · obtain ⟨z,ez⟩ := I.range_subschemeι.ge hx
    rw [←ez]
    exact split_under_immersion (pullback.condition (f := projection I) (g := I.subschemeι))
      (completelyDecomposed_of_polarized (exceptional_isPolarizedBundle I n h (I.subschemeι ≫ s))) z
  · let U : X.Opens := ⟨(I.support : Set X)ᶜ,I.support.isClosed.isOpen_compl⟩
    let w := pullback.snd (projection I) U.ι
    letI : IsIso w := isIso_off_center I U (fun t ↦ t.property)
    apply split_under_immersion (pullback.condition (f := projection I) (g := U.ι)) _ (⟨x,hx⟩ : U)
    intro t
    exact ⟨inv w t,congrArg (fun m : U.toScheme ⟶ U.toScheme ↦ m t) (IsIso.inv_hom_id w),
      (residueDegree_eq_one_iff w _).mp (residueDegree_of_surjective_stalk w _)⟩

/-- For a regular centre of positive codimension, every integral Chow class
on the ambient scheme lifts through the blowup, including classes supported
entirely inside the centre. No smoothness assumption or rational
coefficients are used. -/
theorem regularBlowup_push_surjective {k : Type u} [Field k] {X : Scheme.{u}}
    (I : X.IdealSheafData) (n : ℕ) (h : LocallyRegularSequence I (n+1))
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] (p : ℤ) :
    letI := noetherianOverField s
    letI := AtInfinity.noetherianProjectionProper I
    letI := noetherianOverField (projection I ≫ s)
    Function.Surjective (properChowPush (projection I) s p) := by
  letI := noetherianOverField s
  letI := AtInfinity.noetherianProjectionProper I
  letI := noetherianOverField (projection I ≫ s)
  exact (chow_envelope_exact (projection I) s (regularBlowup_completelyDecomposed I n h s) p).2
end TruthMines.Core.AlgebraicGeometry.Blowup.Chow
end
