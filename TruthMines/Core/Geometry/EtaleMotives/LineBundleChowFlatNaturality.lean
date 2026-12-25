/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.LineBundlePullbackCoordinates
public import TruthMines.Core.Geometry.EtaleMotives.LineBundlePullbackFrames

/-! # Flat naturality of the first Chow class of an invertible sheaf
The rational divisors of a line bundle and its ordinary sheaf pullback agree
up to one global principal factor. For flat morphisms of pure relative
dimension this gives naturality with the integral, multiplicity-weighted
pullback on the actual Chow groups (Stacks Project, 42.24.3).
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.Geometry.EtaleMotives

universe u
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] {M : Y.Modules}

theorem pullCartierDivisor_frame (f : X ⟶ Y) (hf : f (genericPoint X) = genericPoint Y)
    (hM : IsRankOneSchemeModule M) (e₀ : RationalFrame M)
    (b₀ : RationalFrame ((Scheme.Modules.pullback f).obj M)) :
    pullCartierDivisor f hf (frameSectionCartier hM e₀) =
      frameSectionCartier (isRankOneSchemeModule_pullback f hM) b₀ *
        principalCartier X (rationalPullFrameUnit f hf b₀ e₀) := by
  let hN := isRankOneSchemeModule_pullback f hM
  apply Subtype.ext
  funext x
  let e := pointFrame hM (f x)
  let b := pointFrame hN x
  have he : f x ∈ e.U := mem_pointFrame hM (f x)
  have hb : x ∈ b.U := mem_pointFrame hN x
  change cartierGermPull f hf x ((frameSectionCartier hM e₀).val (f x)) =
    (frameSectionCartier hN b₀).val x * principalCartierGerm X x _
  rw [frameSectionCartier_eval hM e e₀ he,cartierGermPull_principal,
      frameSectionCartier_eval hN b b₀ hb]
  let g := principalCartierGerm X x
  have hl : g (rationalPullFrameUnit f hf b e) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (rationalPullFrameUnit_local f hf b e hb he)
  have h₁ := congrArg g (rationalPullFrameUnit_target_change f hf b e e₀)
  have h₂ := congrArg g (rationalPullFrameUnit_source_change f hf b b₀ e₀)
  simp only [map_mul,hl] at h₁ h₂
  exact (mul_one (g (rationalUnitPull f hf (rationalFrameRatio e e₀)))).symm.trans (h₁.symm.trans h₂)

/-- The first Chow class commutes with flat pullback, for the actual
scheme-module pullback and the canonical cycle-dimension function over a field. -/
theorem lineBundleChowClass_flat (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
    {k : Type u} [Field k] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    {r : ℕ} (hr : FibersOfPureDimension f r) (hM : IsRankOneSchemeModule M) :
    fieldFlatChowPull f s (f ≫ s) rfl hr _ _ (flatCartier_degree_shift f s hr)
        (lineBundleChowClass (.ofField s) hM) =
      lineBundleChowClass (.ofField (f ≫ s)) (isRankOneSchemeModule_pullback f hM) := by
  let e := pointFrame hM (genericPoint Y)
  let b := pointFrame (isRankOneSchemeModule_pullback f hM) (genericPoint X)
  rw [lineBundleChowClass_eq_frame _ hM e,cartierChow_flat,
      lineBundleChowClass_eq_frame _ _ b,pullCartierDivisor_frame f _ hM e b,cartierChow_mul_principal]

end TruthMines.Core.Geometry.EtaleMotives
