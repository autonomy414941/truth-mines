/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleChowProperRestriction
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundlePullbackFrames

/-! # Flat naturality of the first Chow class of an invertible sheaf
The rational divisors of a line bundle and its ordinary sheaf pullback agree
up to one global principal factor. For flat morphisms of pure relative
dimension this gives naturality with the integral, multiplicity-weighted
pullback on the actual Chow groups (Stacks Project, 42.24.3).
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] {M : Y.Modules}

theorem pullCartierDivisor_frame (f : X ⟶ Y) (hf : f (genericPoint X) = genericPoint Y)
    (hM : IsRankOneSchemeModule M) (e₀ : RationalFrame M)
    (b₀ : RationalFrame ((Scheme.Modules.pullback f).obj M)) :
    pullCartierDivisor f hf (frameSectionCartier hM e₀) =
      frameSectionCartier (isRankOneSchemeModule_pullback f hM) b₀ *
        principalCartier X (rationalPullFrameUnit f b₀ e₀ (sourceGenericPreimage f hf e₀.U e₀.nonempty)) := by
  let hη := sourceGenericPreimage f hf e₀.U e₀.nonempty
  rw [dominantCartier_eq_properRestriction f hf _ (frameSectionCartier_on_frame hM e₀ hη),
    cartierProperRestriction_frame f hM e₀ hη b₀]

/-- The first Chow class commutes with flat pullback, for the actual
scheme-module pullback and the canonical cycle-dimension function over a field. -/
theorem lineBundleChowClass_flat (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
    {k : Type u} [Field k] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    {r : ℕ} (hr : FibersOfPureDimension f r) (hM : IsRankOneSchemeModule M) :
    fieldFlatChowPull f s (f ≫ s) rfl hr _ _ (flatCartier_degree_shift f s hr)
        (lineBundleChowClass (.ofField s) hM) =
      lineBundleChowClass (.ofField (f ≫ s)) (isRankOneSchemeModule_pullback f hM) := by
  let e := pointFrame hM (genericPoint Y)
  let b := pointFrame (isRankOneSchemeModule_pullback f hM) (genericPoint X)
  rw [lineBundleChowClass_eq_frame _ hM e,cartierChow_flat,
      lineBundleChowClass_eq_frame _ _ b,pullCartierDivisor_frame f _ hM e b,cartierChow_mul_principal]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
