/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeProjectiveBundle
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeTautologicalEpimorphism
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NativeVectorFrames
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundlePullbackFrames
public import Mathlib.RingTheory.PicardGroup

/-! # The tautological quotient of a line bundle is an isomorphism

On each standard projective open the quotient is surjective even on
sections over its subopens. On simultaneous frame opens, those sections
are invertible modules; a surjection between them is an isomorphism.
-/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
universe u
variable {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem isoFromLineSurjections {M N : X.Modules} (q : M ⟶ N)
    (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N)
    (hs : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ ∀ W : X.Opens, W ≤ V → Function.Surjective (q.app W)) :
    IsIso q := by
  choose U hxU u using hM
  choose V hxV v using hN
  choose T hxT t using hs
  let O (x : X) := (U x ⊓ V x) ⊓ T x
  apply iso_on_module_cover q O
  · exact top_unique (fun x _ ↦ Opens.mem_iSup.mpr ⟨x,⟨⟨hxU x,hxV x⟩,hxT x⟩⟩)
  intro x W hW
  let b := openFrameEquiv (u x).some (hW.trans (inf_le_left.trans inf_le_left))
  let c := openFrameEquiv (v x).some (hW.trans (inf_le_left.trans inf_le_right))
  let : Module.Invertible Γ(X,W) Γ(M,W) := Module.Invertible.congr b
  let : Module.Invertible Γ(X,W) Γ(N,W) := Module.Invertible.congr c
  let l : Γ(M,W) →ₗ[Γ(X,W)] Γ(N,W) := {
    toFun := q.app W
    map_add' := map_add (q.app W).hom
    map_smul' := fun r z ↦ q.app_smul r z }
  exact Module.Invertible.bijective_of_surjective (R := ↑Γ(X,W)) (f := l) (t x W (hW.trans inf_le_right))

variable (E : X.Modules) (he : HasLocalFrames E 1)
  [IsAffineHom (pullback.diagonal (terminal.from X))]

/-- For a rank-one sheaf, the universal quotient is the actual isomorphism
from its inverse image to the positive twisting sheaf. -/
instance iso_tautologicalQuotient_one : IsIso (tautologicalQuotient E 1 he) := by
  apply isoFromLineSurjections _ (isRankOneSchemeModule_pullback _ ((hasLocalFrames_one E).mp he))
    (twist_isLine E 1 he 1)
  intro x
  obtain ⟨U,v,hx⟩ := standardGeneratorCovers E 1 he x
  exact ⟨_,hx,standardGeneratorSurjective E 1 he U v⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
