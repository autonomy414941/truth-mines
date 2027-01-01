/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LocallySplitBundleExact
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorPullbackFrames

/-! # Genuine filtrations of scheme modules by invertible quotients

Each nonempty step is an actual locally split short exact sequence of
sheaves on the same scheme. It does not assert the sequence splits
globally. The native kernel and cokernel interpretation is furnished by
`LocallySplit.shortExact`. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
universe u
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Finite filtration with actual line-bundle subquotients. -/
inductive HasLineFiltration {X : Scheme.{u}} : ℕ → X.Modules → Prop where
  | empty {E : X.Modules} (zero : IsZero E) : HasLineFiltration 0 E
  | line {E : X.Modules} (rankOne : IsRankOneSchemeModule E) : HasLineFiltration 1 E
  | extend {n : ℕ} {K E L : X.Modules} (ι : K ⟶ E) (π : E ⟶ L) (w : ι ≫ π = 0)
      (previous : HasLineFiltration n K) (lineQuotient : IsRankOneSchemeModule L)
      (sequence : LocallySplit (ShortComplex.mk ι π w)) : HasLineFiltration (n+1) E

theorem HasLineFiltration.ofIso {X : Scheme.{u}} {n : ℕ} {E F : X.Modules}
    (h : HasLineFiltration n E) (e : E ≅ F) : HasLineFiltration n F := by
  cases h with
  | empty z => exact .empty (z.of_iso e.symm)
  | line l => exact .line (isRankOneSchemeModule_iso e l)
  | extend i p w flag hL hs =>
    let i' := i ≫ e.hom
    let p' := e.inv ≫ p
    have w' : i' ≫ p' = 0 := by simp [i',p',w]
    apply HasLineFiltration.extend i' p' w' flag hL
    exact hs.ofIso (ShortComplex.isoMk (Iso.refl _) e (Iso.refl _)
      (by simp [i']) (by simp [p']))

theorem HasLineFiltration.pullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    {n : ℕ} {E : Y.Modules} (h : HasLineFiltration n E) :
    HasLineFiltration n ((Scheme.Modules.pullback f).obj E) := by
  induction h with
  | empty z => exact .empty ((Scheme.Modules.pullback f).map_isZero z)
  | line l => exact .line (isRankOneSchemeModule_pullback f l)
  | extend i p w flag hL hs ih =>
    let F := Scheme.Modules.pullback f
    exact .extend (F.map i) (F.map p) (by rw [← F.map_comp,w,F.map_zero])
      ih (isRankOneSchemeModule_pullback f hL) (hs.pullback f)

/-- A section of a genuinely rank-zero module vanishes on a frame
cover, so a zero-length flag has the actual categorical zero endpoint. -/
theorem isZero_of_rankZero {X : Scheme.{u}} {E : X.Modules} (he : HasLocalFrames E 0) :
    IsZero E := by
  rw [IsZero.iff_id_eq_zero]
  apply Scheme.Modules.hom_ext
  intro V
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro y
  choose U hx f using he
  let W (x : X) := V ⊓ U x
  let j (x : X) := TopologicalSpace.Opens.infLELeft V (U x)
  let A : TopCat.Sheaf Ab X := ⟨E.presheaf,E.isSheaf⟩
  apply A.eq_of_locally_eq' W V j (fun x hV ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hV,hx x⟩)
  intro x
  apply (frameCoordinates (f x).some (V := W x) inf_le_right).injective
  ext i
  exact Fin.elim0 i
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
