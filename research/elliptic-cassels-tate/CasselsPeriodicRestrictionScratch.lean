import Mathlib.Algebra.Ring.GeomSum

open Finset

set_option autoImplicit false
namespace CasselsPeriodicRestrictionScratch

variable {R : Type} [Ring R]

/-- Group-ring identity for the two cyclic norm differentials under the
embedding taking the cyclic subgroup generator to the index-th power. -/
theorem norm_blocks (x : R) (d n : ℕ) :
    (∑ j ∈ range n, (x ^ d) ^ j) * (∑ i ∈ range d, x ^ i) =
      ∑ t ∈ range (d*n), x ^ t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_mul,ih,Nat.mul_succ,sum_range_add]
    simp only [← pow_mul,mul_sum,← pow_add]

/-- The maps on even and odd periodic terms are respectively multiplication
by one and by the index-length geometric sum. These are their two
differential identities; the resolution/naturality proof is separate. -/
theorem cyclic_restriction_differential_identities (x : R) (d n : ℕ) :
    ((∑ i ∈ range d, x ^ i) * (x - 1) = x ^ d - 1) ∧
      ((∑ j ∈ range n, (x ^ d) ^ j) * (∑ i ∈ range d, x ^ i) =
        ∑ t ∈ range (d*n), x ^ t) :=
  ⟨geom_sum_mul x d,norm_blocks x d n⟩

#print axioms cyclic_restriction_differential_identities

end CasselsPeriodicRestrictionScratch
