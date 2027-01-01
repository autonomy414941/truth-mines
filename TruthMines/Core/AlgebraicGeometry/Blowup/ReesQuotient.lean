/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalRestriction

/-! # Rees quotients and affine blowups along a closed base

A surjective coefficient homomorphism induces a graded surjection
onto the Rees algebra of the extended ideal; ordinary tensor base change
need not be an isomorphism. Thus the induced map of blowups is a
closed immersion for a surjection on affine coordinates. -/

@[expose] public noncomputable section
open CategoryTheory _root_.AlgebraicGeometry Polynomial
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u
variable {R T : Type u} [CommRing R] [CommRing T]
variable (f : R →+* T) (I : Ideal R) (K : Ideal T) (e : I.map f = K)

theorem mapReesPieces_surjective (hf : Function.Surjective f) :
    Function.Surjective (mapReesPieces f I K e.le) := by
  intro y
  let g := (mapReesPieces f I K e.le).toRingHom
  change y ∈ g.range
  rw [reesAlgebra.as_sum_support y]
  apply g.range.sum_mem
  intro n _
  have h : y.val.coeff n ∈ (I^n).map f := by rw [Ideal.map_pow,e]; exact y.property n
  obtain ⟨r,hr,eq⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp h
  refine ⟨reesMonomial I n r hr,Subtype.ext ?_⟩
  change (monomial n r).map f = monomial n (y.val.coeff n)
  rw [Polynomial.map_monomial,eq]

/-- The functorial comparison for a closed affine base is a closed
immersion, not in general a Cartesian square. -/
theorem compareTo_closed_of_surjective (hf : Function.Surjective f) :
    IsClosedImmersion (compareTo I f K e) := by
  rw [←reesProjMap_eq_compareTo f I K e]
  exact ProjectiveSpace.isClosedImmersion_projMap _ (mapReesPieces_surjective f I K e hf)

end TruthMines.Core.AlgebraicGeometry.Blowup
end
