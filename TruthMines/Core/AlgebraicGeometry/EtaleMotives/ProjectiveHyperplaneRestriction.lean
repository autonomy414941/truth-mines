/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveTwistIsomorphism
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveChowHyperplane

/-! # Hyperplane restriction of the universal quotient and its Chow action

The line on the hyperplane is the actual pullback of the ambient positive
twist, by degree-preserving functoriality of homogeneous localization. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
universe u
section
variable (ι R : Type u) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Restriction of the positive quotient line to the coordinate hyperplane. -/
def hyperplaneTwistIso : (Scheme.Modules.pullback (hyperplane ι R)).obj (twistOne (Option ι) R) ≅
    twistOne ι R := by
  let f := cutCoordinate ι R
  let hf := quotient_irrelevant f (cutCoordinate_surjective ι R)
  let a (i : ι) := coordinate (Option ι) R (some i)
  have hc : ⨆ i : ι, Proj.basicOpen (homogeneous R ι) (f (a i).val) = ⊤ := by
    change ⨆ i : ι, Proj.basicOpen (homogeneous R ι) (cutCoordinate ι R (MvPolynomial.X (some i))) = ⊤
    simp only [cutCoordinate_some]
    exact cover R
  exact @asIso (scheme ι R).Modules _ _ _ (ProjTwist.mapPullback f hf 1) (ProjTwist.isIso_mapPullback_of_cover f hf 1 a hc)

end

variable (ι k : Type u) [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))

abbrev relativeTwist := (Scheme.Modules.pullback (pullback.fst (projection ι k) s)).obj (twistOne ι k)

theorem relativeTwist_rankOne : IsRankOneSchemeModule (relativeTwist ι k s) :=
  isRankOneSchemeModule_pullback _ (twistOne_rankOne ι k)

/-- The same genuine restriction isomorphism after arbitrary base change. -/
def relativeHyperplaneTwistIso :
    (Scheme.Modules.pullback (overHyperplane ι k s)).obj (relativeTwist (Option ι) k s) ≅ relativeTwist ι k s :=
  (Scheme.Modules.pullbackComp _ _).app _ ≪≫
    (Scheme.Modules.pullbackCongr (overHyperplane_fst ι k s)).app _ ≪≫
    ((Scheme.Modules.pullbackComp _ _).app _).symm ≪≫
    (Scheme.Modules.pullback _).mapIso (hyperplaneTwistIso ι k)

section
variable {Z Y : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian Z] [_root_.AlgebraicGeometry.IsNoetherian Y]
private theorem closed_cap_compatible (l : Z ⟶ Y) [IsClosedImmersion l] (δ : CycleDimensionFunction Y)
    (ε : CycleDimensionFunction Z) (he : δ.onClosed l = ε) (p : ℤ)
    {M : Y.Modules} (hM : IsRankOneSchemeModule M) {N : Z.Modules} (hN : IsRankOneSchemeModule N)
    (e : (Scheme.Modules.pullback l).obj M ≅ N) (a : degreeCycles ε (p+1)) :
    let z : Z ↪ Y := ⟨l,l.isClosedEmbedding.injective⟩
    let h : ∀ x, δ.dim (l x) = ε.dim x := fun x ↦ congrArg (fun d ↦ CycleDimensionFunction.dim d x) he
    lineBundleCapCycles δ p hM (extendGraded ε δ (p+1) z h a) =
      closedChowPushCompatible l ε δ p h (lineBundleCapCycles ε p hN a) := by
  subst ε
  change lineBundleCapCycles δ p hM (closedGradedPush l δ (p+1) a) = _
  rw [lineBundleCapCycles_closedGradedPush,ChowPush.lineBundleCapCycles_iso _ _ e _ hN]
  rfl
end

variable [Fintype ι] [LocallyOfFiniteType s] [_root_.AlgebraicGeometry.IsNoetherian X]
local instance noethProjective (I : Type u) [Fintype I] :
    _root_.AlgebraicGeometry.IsNoetherian (over I k s) := noetherianOverField (overProjection I k s ≫ s)

/-- Capping commutes with pushing an arbitrary class on the relative
hyperplane, with its own intrinsic quotient line, in all degrees. -/
theorem cap_hyperplanePush [IsSeparated s] (p : ℤ) (a : ChowGroup (.ofField (baseStructure ι k s)) (p+1)) :
    separatedChowCap (baseStructure (Option ι) k s) p (relativeTwist_rankOne (Option ι) k s)
      (hyperplanePush ι k s (p+1) a) =
    hyperplanePush ι k s p (separatedChowCap (baseStructure ι k s) p (relativeTwist_rankOne ι k s) a) := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  exact closed_cap_compatible _ _ _ (hyperplane_dimensions ι k s) p (relativeTwist_rankOne (Option ι) k s)
    (relativeTwist_rankOne ι k s) (relativeHyperplaneTwistIso ι k s) c

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
