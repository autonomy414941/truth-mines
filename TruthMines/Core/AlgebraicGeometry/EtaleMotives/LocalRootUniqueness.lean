module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Uniqueness of prime-to-characteristic roots in local rings

In a local ring with n invertible, an n-th root of unity is determined
by its image in the residue field. This is used to compare genuine
roots-of-unity sections with constant coefficients on a geometric
scheme.
-/

@[expose] public section
open scoped BigOperators

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- An n-th root with residue one is one if n is invertible. -/
theorem local_root_eq_one (n : ℕ) (hn : IsUnit (n : R)) {x : R}
    (hx : x ^ n = 1) (hres : IsLocalRing.residue R x = 1) : x = 1 := by
  let a := ∑ i ∈ Finset.range n, x ^ i
  have ha : IsUnit a := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit a).mp
    have h : IsLocalRing.residue R a = (n : IsLocalRing.ResidueField R) := by
      simp [a, map_sum, map_pow, hres]
    rw [h]
    exact (hn.map (IsLocalRing.residue R)).ne_zero
  have h : a * (x - 1) = 0 := by
    dsimp [a]
    rw [geom_sum_mul, hx, sub_self]
  apply sub_eq_zero.mp
  exact (IsUnit.mul_left_inj ha).mp (by simpa [mul_comm] using h)

/-- Reduction to the residue field is injective on the actual subgroup
of n-th roots when n is a unit. -/
theorem local_rootsOfUnity_residue_injective (n : ℕ) (hn : IsUnit (n : R)) :
    Function.Injective (restrictRootsOfUnity (IsLocalRing.residue R) n) := by
  intro u v huv
  let w : Rˣ := (u : Rˣ) * (v : Rˣ)⁻¹
  have hu : (u : Rˣ) ^ n = 1 := (mem_rootsOfUnity n _).mp u.property
  have hv : (v : Rˣ) ^ n = 1 := (mem_rootsOfUnity n _).mp v.property
  have hw : w ^ n = 1 := by simp [w, mul_pow, inv_pow, hu, hv]
  have hmap : Units.map (IsLocalRing.residue R).toMonoidHom (u : Rˣ) =
      Units.map (IsLocalRing.residue R).toMonoidHom (v : Rˣ) :=
    congrArg Subtype.val huv
  have hmapw : Units.map (IsLocalRing.residue R).toMonoidHom w = 1 := by
    dsimp [w]
    rw [map_mul, map_inv]
    exact mul_inv_eq_one.mpr hmap
  have hwone : (w : R) = 1 := local_root_eq_one n hn
    (by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun z : Rˣ => (z : R)) hw) (congrArg Units.val hmapw)
  have hwone' : w = 1 := Units.ext hwone
  exact Subtype.ext (mul_inv_eq_one.mp hwone')

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
