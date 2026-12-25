/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveFiniteAffine
public import TruthMines.Core.Geometry.EtaleMotives.CommonAffineCartierMoving

/-! # Moving Cartier divisors on projective schemes over arbitrary fields
No general-position hyperplane or infinite residue field is required.
The avoided support tests the actual stalk unit, not only Weil order. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.Geometry.EtaleMotives
universe u v
variable {σ : Type v} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {X : Scheme.{u}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]

/-- In particular, for any integral projective subscheme, two Cartier
divisors can be moved into proper relative position at all height-one
points, including nonnormal points, by one global rational function. -/
theorem projective_cartier_moveApart (j : X ⟶ Proj 𝒜) [IsAffineHom j] (D E : cartierDivisors X) :
    ∃ q : X.functionFieldˣ, ∀ x : X, coheight x = 1 →
      (D / principalCartier X q).val x = 1 ∨ E.val x = 1 := by
  let h := finite_codimensionOne_cartierSupport E
  obtain ⟨a,d,ha,hd,hU,hS⟩ := exists_affinePreimage_finset_projective 𝒜 j h.toFinset
  exact cartier_moveApart_on_commonAffine D E hU (fun x hx hu ↦ hS x (h.mem_toFinset.mpr ⟨hx,hu⟩))

end TruthMines.Core.Geometry.EtaleMotives
