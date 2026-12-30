module

public import TruthMines.Results.JacobianConsecutive.Fibers
public import TruthMines.Results.JacobianDoubleGap.Fractions

/-!
# Testing one component by multiplying by its complementary factor
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v d j l a e i M N : ℤ} {k m n b : ℕ}
variable {P Q F G E R W T Y : LaurentPolyY K} {z c : K}

/-- A bounded family of remainders for G times the powers of Q gives
a relation on the prescribed factor E of the fiber E*G. -/
theorem cofactor_relation (hg : G ≠ 0)
    (hb : ∀ i : ℕ, ∃ R, E*G ∣ G*Q^i-R ∧ Regular R ∧ Bound 1 1 n R) :
    ∃ a : ℕ → K, (∃ i ≤ boxSize n, a i ≠ 0) ∧ E ∣ val (boxSize n) a Q := by
  choose R hR using hb
  obtain ⟨a,ha,he⟩ := box_relation R (fun i => (hR i).2.1) (fun i => (hR i).2.2)
  refine ⟨a,ha,?_⟩
  have hd : E*G ∣ G*val (boxSize n) a Q := by
    rw [val,Finset.mul_sum,← sub_zero (∑ i ∈ Finset.range (boxSize n+1),
      G*(C (a i)*Q^i)),← he,← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [mul_left_comm G,← mul_sub]
    exact dvd_mul_of_dvd_right (hR i).1 _
  rw [mul_comm E] at hd
  exact (mul_dvd_mul_iff_left hg).mp hd

/-- Along E, the bracket of E with Q is invertible modulo E. -/
theorem component_free [CharZero K] (hj : laurentBracket (E*G) Q=C c) (hc : c≠0)
    (hu : ¬ IsUnit E) {a : ℕ → K} (ha : ∃ i ≤ n, a i ≠ 0)
    (h : E ∣ val n a Q) : False := by
  have hc' : IsCoprime E (laurentBracket E Q) := by
    refine ⟨C c⁻¹ * laurentBracket G Q, C c⁻¹ * G, ?_⟩
    rw [laurentBracket_mul_left] at hj
    calc
      _ = C c⁻¹ * C c := by rw [← hj];ring
      _ = 1 := by rw [← C_mul,inv_mul_cancel₀ hc,C_one]
  have hd := fiber_power (P:=E) (F:=Q) (c:=0) (k:=0) ha
    (by rw [C_zero,sub_zero,pow_zero,mul_one];exact h)
  rw [C_zero,sub_zero] at hd
  exact hu ((hc'.pow_right).isUnit_of_dvd hd)

end
end TruthMines.JacobianIntermediate
