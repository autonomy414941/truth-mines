/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.BundleQuotientFrameCover
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineQuotientKernelFrame
public import TruthMines.Core.NumberTheory.Transcendence.Shared.Compound

/-! # Invertible-minor neighborhoods for a quotient of vector bundles
On each simultaneous affine frame, a surjection splits on sections.
The Cauchy–Binet identity then makes at least one maximal minor a unit
at every stalk, over arbitrary residue characteristics and nilpotents. -/
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open TruthMines.Core.NumberTheory.Transcendence
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Quotient
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {X : Scheme.{u}} {E F : X.Modules} {m n : ℕ}

def frameMatrix (q : E ⟶ F) {U W : X.Opens} (e : OpenVectorFrame E U m)
    (c : OpenVectorFrame F U n) (h : W ≤ U) : Matrix (Fin n) (Fin m) Γ(X,W) :=
  LinearMap.toMatrix (sectionBasis e h) (sectionBasis c h) (q.val.app (op W)).hom

theorem frameMatrix_entry (q : E ⟶ F) {U W : X.Opens} (e : OpenVectorFrame E U m)
    (c : OpenVectorFrame F U n) (h : W ≤ U) (i : Fin n) (j : Fin m) :
    frameMatrix q e c h i j = frameCoordinates c h (q.app W (sectionBasis e h j)) i := by
  rw [frameMatrix, LinearMap.toMatrix_apply]
  simp [sectionBasis]
  rfl

theorem frameMatrix_restrict (q : E ⟶ F) {U W V : X.Opens} (e : OpenVectorFrame E U m)
    (c : OpenVectorFrame F U n) (h : W ≤ U) (g : V ≤ W) :
    (frameMatrix q e c h).map (X.presheaf.map (homOfLE g).op).hom = frameMatrix q e c (g.trans h) := by
  ext i j
  rw [Matrix.map_apply,frameMatrix_entry,frameMatrix_entry,coordinates_apply,coordinates_apply]
  let t := c.inv ≫ biproduct.π _ i
  let k : Over.mk (homOfLE (g.trans h)) ⟶ Over.mk (homOfLE h) :=
    Over.homMk (homOfLE g) (by subsingleton)
  have eq := PresheafOfModules.naturality_apply t.val k.op (q.app W (sectionBasis e h j))
  change _ = X.presheaf.map (homOfLE g).op _ at eq
  refine eq.symm.trans ?_
  apply congrArg (fun v : Γ(F,V) ↦ t.val.app (op (Over.mk (homOfLE (g.trans h)))) v)
  change F.val.map (homOfLE g).op (q.val.app (op W) (sectionBasis e h j)) = _
  rw [← PresheafOfModules.naturality_apply]
  exact congrArg (q.app V) (sectionBasis_restrict e h g j)

/-- A maximal minor invertible at the given point. -/
theorem exists_unit_minor (q : E ⟶ F) {U : X.Opens} (e : OpenVectorFrame E U m)
    (c : OpenVectorFrame F U n) (hs : Function.Surjective (q.app U)) (x : X) (hx : x ∈ U) :
    ∃ T : Set.powersetCard (Fin m) n,
      x ∈ X.basicOpen (((frameMatrix q e c (le_refl U)).submatrix id (enumSub T)).det) := by
  classical
  let a := sectionBasis e (le_refl U)
  let b := sectionBasis c (le_refl U)
  let l : Γ(E,U) →ₗ[Γ(X,U)] Γ(F,U) := (q.val.app (op U)).hom
  let A := frameMatrix q e c (le_refl U)
  choose v hv using fun i ↦ hs (b i)
  let s := b.constr Γ(X,U) v
  have hs' : l.comp s = LinearMap.id := b.ext fun i ↦ by
    change l (b.constr Γ(X,U) v (b i)) = b i
    rw [b.constr_basis]
    exact hv i
  let B := LinearMap.toMatrix b a s
  have hab : A * B = 1 := by
    change LinearMap.toMatrix a b l * LinearMap.toMatrix b a s = 1
    rw [← LinearMap.toMatrix_comp b a b,hs',LinearMap.toMatrix_id]
  let g := (X.presheaf.germ U x hx).hom
  have H := congrArg g ((Matrix.cauchyBinet A B).symm.trans (by rw [hab,Matrix.det_one]))
  simp only [map_sum,map_mul,map_one] at H
  obtain ⟨T,_,hT⟩ := IsLocalRing.exists_of_isUnit_sum (H ▸ isUnit_one)
  exact ⟨T,(X.mem_basicOpen _ x hx).2 (isUnit_of_mul_isUnit_left hT)⟩

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Quotient
