/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveFiniteAffine
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CommonAffineCartierMoving

/-! # Moving Cartier divisors on schemes with finite affine neighborhoods
No general-position hyperplane or infinite residue field is required.
The avoided support tests the actual stalk unit, not only Weil order. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u v
variable {σ : Type v} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {X : Scheme.{u}} [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]

/-- Condition (AF): every finite family of scheme points admits a common
affine open neighborhood. No smoothness or field hypothesis is involved. -/
def HasFiniteAffineNeighborhoods (T : Scheme.{u}) : Prop :=
  ∀ S : Finset T, ∃ U : T.Opens, IsAffineOpen U ∧ ∀ x ∈ S, x ∈ U

theorem finiteAffineNeighborhoods_of_affineMap {S T : Scheme.{u}} (f : S ⟶ T)
    [IsAffineHom f] (hT : HasFiniteAffineNeighborhoods T) : HasFiniteAffineNeighborhoods S := by
  classical
  intro P
  obtain ⟨U,hU,hP⟩ := hT (P.image f)
  exact ⟨f ⁻¹ᵁ U,hU.preimage f,fun x hx ↦ hP _ (Finset.mem_image_of_mem f hx)⟩

theorem finiteAffineNeighborhoods_affine_over_proj {T : Scheme.{u}} (j : T ⟶ Proj 𝒜)
    [IsAffineHom j] : HasFiniteAffineNeighborhoods T := by
  intro P
  obtain ⟨a,d,ha,hd,hU,hP⟩ := exists_affinePreimage_finset_projective 𝒜 j P
  exact ⟨_,hU,hP⟩

theorem finiteAffineNeighborhoods_quasiProjective {T : Scheme.{u}} (j : T ⟶ Proj 𝒜)
    [IsImmersion j] : HasFiniteAffineNeighborhoods T := by
  intro P
  obtain ⟨a,d,ha,hd,hU,hP⟩ := exists_affinePreimage_finset_of_immersion 𝒜 j P
  exact ⟨_,hU,hP⟩

/-- Move a single global Cartier representative off the entire height-one
Cartier support of another on an integral AF-scheme. -/
theorem cartier_moveApart_of_affineNeighborhoods (hX : HasFiniteAffineNeighborhoods X)
    (D E : cartierDivisors X) :
    ∃ q : X.functionFieldˣ, ∀ x : X, coheight x = 1 →
      (D / principalCartier X q).val x = 1 ∨ E.val x = 1 := by
  let h := finite_codimensionOne_cartierSupport E
  obtain ⟨U,hU,hS⟩ := hX h.toFinset
  exact cartier_moveApart_on_commonAffine D E hU (fun x hx hu ↦ hS x (h.mem_toFinset.mpr ⟨hx,hu⟩))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
