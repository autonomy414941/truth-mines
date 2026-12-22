import CasselsCyclicBarNormScratch
import CasselsRationalCircleTorsionScratch
import Mathlib.Tactic.Ring

open CasselsRationalCircleTorsionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsBarRestrictionSumScratch

private theorem sum_blocks (a : ℕ → ℤ) (f r : ℕ) :
    (∑ j ∈ Finset.range r, ∑ k ∈ Finset.range f, a (f*j+k)) =
      ∑ i ∈ Finset.range (f*r), a i := by
  induction r with
  | zero => simp
  | succ r hr =>
    rw [Finset.sum_range_succ,hr,Nat.mul_succ,Finset.sum_range_add]

/-- For integer-valued cocycles with trivial action, restricting to the
index-f subgroup changes the raw bar coordinate only by an integral
multiple of the subgroup order. The formula does not require normalized
cocycles. -/
theorem bar_restriction_sum {G : Type} [Group G] (g : G) (f r : ℕ)
    (u : G → G → ℤ)
    (hc : ∀ x y z, u (x*y) z + u x y = u y z + u x (y*z)) :
    (∑ j ∈ Finset.range r, u (g^(f*j)) (g^f)) =
      (∑ i ∈ Finset.range (f*r), u (g^i) g) -
        (r : ℤ) * ((∑ k ∈ Finset.range f, u (g^k) g) - u 1 1) := by
  have hbase (x : G) : u x 1 = u 1 1 := by
    have h := hc x 1 1
    simp only [mul_one] at h
    omega
  have haux (i d : ℕ) : u (g^i) (g^d) =
      (∑ k ∈ Finset.range d, u (g^(i+k)) g) -
        (∑ k ∈ Finset.range d, u (g^k) g) + u 1 1 := by
    induction d with
    | zero => simp [hbase]
    | succ d hd =>
      have h := hc (g^i) (g^d) g
      rw [← pow_add,← pow_succ] at h
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      omega
  simp only [haux (f*_) f,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [sum_blocks (fun k => u (g^k) g) f r]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

/-- Forming the rational class turns the preceding integral error into
zero. The valuation scales by e and the subgroup has index f. -/
theorem rational_restriction_scale (u w d : ℤ) (e f r : ℕ) (hf : f ≠ 0) (hr : r ≠ 0)
    (h : w = u - (r : ℤ)*d) :
    rationalClass (((e : ℚ)*w) / r) =
      (e*f) • rationalClass ((u : ℚ) / (f*r : ℕ)) := by
  rw [h,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,← map_nsmul]
  have ee : (e : ℚ) * ((u : ℚ) - (r : ℚ) * d) / r =
      (e*f) • ((u : ℚ) / ((f : ℚ)*r)) - (((e : ℤ) * d : ℤ) : ℚ) := by
    simp only [nsmul_eq_mul,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
    field_simp [show (f : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hf,
      show (r : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hr]
    <;> ring
  rw [ee,map_sub]
  have hz (a : ℤ) : rationalClass (a : ℚ) = 0 :=
    (QuotientAddGroup.eq_zero_iff (a : ℚ)).2 (AddSubgroup.intCast_mem_zmultiples_one a)
  rw [hz,sub_zero]

#print axioms bar_restriction_sum
#print axioms rational_restriction_scale

end CasselsBarRestrictionSumScratch
