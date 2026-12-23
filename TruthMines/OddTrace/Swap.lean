module

public import TruthMines.OddTrace.Product

/-!
# Transposition of the irreducible correspondence

The two ordered pairs used for the differential traces determine
transposes as cycles under the scheme isomorphism interchanging
the factors.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Graph

open AlgebraicGeometry Polynomial CategoryTheory
open scoped TensorProduct Classical

universe u

variable {k F L : Type u} [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]

def flip (P : k[X]) (j l : k) : product P j l ⟶ product P l j :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.comm k
    (CoordinateRing P l) (CoordinateRing P j)).toRingEquiv.toRingHom)

variable {P : k[X]} {j l : k} {s : F} (a : Point P j s L) (b : Point P l s L)

theorem pair_flip (z : ProductRing P l j) :
    pair a b (Algebra.TensorProduct.comm k (CoordinateRing P l)
      (CoordinateRing P j) z) = pair b a z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => rw [Algebra.TensorProduct.comm_tmul,pair_tmul,pair_tmul,mul_comm]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

theorem transpose_point : flip P j l (genericPoint a b) = genericPoint b a := by
  apply PrimeSpectrum.ext
  ext z
  change pair a b (Algebra.TensorProduct.comm k (CoordinateRing P l)
    (CoordinateRing P j) z) = 0 ↔ pair b a z = 0
  rw [pair_flip]

theorem flip_inv (z : product P j l) : flip P l j (flip P j l z) = z := by
  apply PrimeSpectrum.ext
  ext w
  change Algebra.TensorProduct.comm k (CoordinateRing P l) (CoordinateRing P j)
    (Algebra.TensorProduct.comm k (CoordinateRing P j) (CoordinateRing P l) w) ∈
    z.asIdeal ↔ w ∈ z.asIdeal
  have he : Algebra.TensorProduct.comm k (CoordinateRing P l) (CoordinateRing P j)
      (Algebra.TensorProduct.comm k (CoordinateRing P j) (CoordinateRing P l) w) = w :=
    (Algebra.TensorProduct.comm k (CoordinateRing P j)
      (CoordinateRing P l)).symm_apply_apply w
  rw [he]

theorem transpose_cycle (z : product P j l) :
    cycle b a (flip P j l z) = cycle a b z := by
  by_cases h : z = genericPoint a b
  · rw [h,transpose_point,multiplicity,multiplicity]
  have hn : flip P j l z ≠ genericPoint b a := by
    intro e
    apply h
    rw [← flip_inv z,e,transpose_point]
  simp [cycle,hn,h]

end Graph

end Twist

end

end TruthMines.OddTrace
