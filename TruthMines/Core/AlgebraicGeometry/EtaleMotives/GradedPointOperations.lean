/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CyclePushFunctor
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPullImage

/-! # Point tests and point pushforwards on dimension-graded cycles
These two operations concern cycles alone; neither requires a Chern operator
or a Noetherian scheme. Quasi-compactness gives finite support. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X Y : Scheme.{u}} [CompactSpace X] [CompactSpace Y]

/-- An additive map out of the dimension-graded cycle group is determined by its point cycles. -/
theorem degreeHom_ext_on_points {G : Type*} [AddCommGroup G] (δ : CycleDimensionFunction X)
    (p : ℤ) (a b : degreeCycles δ p →+ G)
    (h : ∀ x : X, ∀ hx : δ.dim x = p,
      a ⟨pointBasisOne X x,pointBasisOne_mem_degree δ p x hx⟩ =
      b ⟨pointBasisOne X x,pointBasisOne_mem_degree δ p x hx⟩) : a = b := by
  ext c
  let H := (a-b).ker.map (degreeCycles δ p).subtype
  have hc : c.val ∈ H := cycle_mem_of_pointBasisOne H c.val (by
    intro x hx
    have hd := (mem_degreeCycles _ _ _).mp c.property x hx
    refine ⟨⟨pointBasisOne X x,pointBasisOne_mem_degree δ p x hd⟩,?_,rfl⟩
    exact sub_eq_zero.mpr (h x hd))
  obtain ⟨v,hv,he⟩ := hc
  have e : v = c := Subtype.ext he
  exact sub_eq_zero.mp (show a c - b c = 0 from e ▸ hv)

namespace ChowPush

/-- Direct image of the fundamental cycle of a reduced point closure. -/
theorem push_pointBasisOne (f : X ⟶ Y) [IsProper f] (δ : CycleDimensionFunction X)
    (ε : CycleDimensionFunction Y) (x : X) :
    nativePushHom f δ.dim ε.dim (pointBasisOne X x) =
      AlgebraicCycle.mapCoeff f δ.dim ε.dim x • pointBasisOne Y (f x) := by
  rw [nativePushHom_single,one_mul]
  change (cycleFiniteEquiv Y).symm _ = _ • (cycleFiniteEquiv Y).symm _
  rw [← map_nsmul]
  simp [Finsupp.smul_single]

end ChowPush
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
