/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorFrameCover
public import Mathlib.RingTheory.LocalRing.Basic

/-! # Unit-coordinate neighborhoods of a line quotient

A sectionwise surjection need only hold on the current frame open. Its
coordinate row generates the unit ideal there, so at every point one
coefficient is a unit germ, even in the presence of nilpotents. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
universe u
variable {X : Scheme.{u}} {E L : X.Modules} (q : E ⟶ L) {n : ℕ}
  {U V W : X.Opens} (e : OpenVectorFrame E U n) (l : OpenModuleFrame L V)
  (hu : W ≤ U) (hv : W ≤ V)

def quotientCoordinate (i : Fin n) : Γ(X,W) :=
  (openFrameEquiv l hv).symm (q.app W (sectionBasis e hu i))

theorem quotientCoordinate_restrict {T : X.Opens} (ht : T ≤ W) (i : Fin n) :
    X.presheaf.map (homOfLE ht).op (quotientCoordinate q e l hu hv i) =
      quotientCoordinate q e l (ht.trans hu) (ht.trans hv) i := by
  have hc : L.presheaf.map (homOfLE ht).op (q.app W (sectionBasis e hu i)) =
      q.app T (E.presheaf.map (homOfLE ht).op (sectionBasis e hu i)) :=
    (PresheafOfModules.naturality_apply q.val (homOfLE ht).op _).symm
  rw [quotientCoordinate, openFrameEquiv_inv_restrict,hc,sectionBasis_restrict]
  rfl

/-- A locally lifted generator forces an invertible coordinate near each point. -/
theorem exists_mem_quotientCoordinate (lift : Function.Surjective (q.app W))
    (x : X) (hx : x ∈ W) :
    ∃ i : Fin n, x ∈ X.basicOpen (quotientCoordinate q e l hu hv i) := by
  classical
  let b := sectionBasis e hu
  let a := openFrameEquiv l hv
  obtain ⟨y,hy⟩ := lift (a 1)
  have h : ∑ i, b.repr y i * quotientCoordinate q e l hu hv i = 1 := by
    calc
      _ = a.symm (q.app W (∑ i, b.repr y i • b i)) := by
        let u : Γ(E,W) →ₗ[Γ(X,W)] Γ(X,W) := a.symm.toLinearMap ∘ₗ (q.val.app (op W)).hom
        change ∑ i, b.repr y i * u (b i) = u (∑ i, b.repr y i • b i)
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = 1 := by rw [b.sum_repr,hy,a.symm_apply_apply]
  let g := (X.presheaf.germ W x hx).hom
  have hs : IsUnit (∑ i, g (b.repr y i) * g (quotientCoordinate q e l hu hv i)) := by
    simpa only [map_sum,map_mul,map_one] using (show IsUnit (g (∑ i, b.repr y i * quotientCoordinate q e l hu hv i)) by rw [h,map_one]; exact isUnit_one)
  obtain ⟨i,_,hi⟩ := IsLocalRing.exists_of_isUnit_sum hs
  exact ⟨i,(X.mem_basicOpen _ x hx).2 (isUnit_of_mul_isUnit_right hi)⟩
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
