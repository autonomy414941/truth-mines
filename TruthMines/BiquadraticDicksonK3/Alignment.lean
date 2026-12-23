module

public import TruthMines.BiquadraticDicksonK3.TraceCertificate
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# A common choice of the character

Powering a primitive fortieth root by 3, 7 and 11 makes all four
sign choices on the two real quadratic subfields. This identifies
the same local embedding in the two finite-field calculations.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Sample

variable {K : Type*} [Field K] {z : K}

theorem xval_sq (hz : IsPrimitiveRoot z 40) : xval z ^ 2 = 2 := by
  rw [xval_eq hz]
  exact alpha_sq (hz.pow (by decide) (show 40 = 5 * 8 by decide))

theorem yval_sq (hz : IsPrimitiveRoot z 40) : yval z ^ 2 = 5 := by
  rw [yval_eq hz]
  exact sqrtFive_sq (hz.pow (by decide) (show 40 = 4 * 10 by decide))

private theorem cycle (hz : IsPrimitiveRoot z 40) (k i j : ℕ) (e : k*i%40 = j) :
    (z^k)^i = z^j := by
  rw [← pow_mul, ← e]
  have he := congrArg (fun n : ℕ => z^n) (Nat.mod_add_div (k*i) 40)
  rw [pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one] at he
  exact he.symm

private theorem x_other (hz : IsPrimitiveRoot z 40) : z^15 + z^25 = -xval z := by
  have he : z^20 = -1 := (hz.pow (by decide) (show 40 = 20*2 by decide)).eq_neg_one_of_two_right
  unfold xval
  linear_combination (z^5+z^15)*he

private theorem y_other (hz : IsPrimitiveRoot z 40) : 1 - 2 * (z^36 + z^4) = -yval z := by
  have he : z^20 = -1 := (hz.pow (by decide) (show 40 = 20*2 by decide)).eq_neg_one_of_two_right
  unfold yval
  linear_combination 2 * phi hz - 2*(z^16+z^8)*he

theorem align [CharZero K] [IsAlgClosed K] {x y : K} (hx : x^2 = 2) (hy : y^2 = 5) :
    ∃ z : K, IsPrimitiveRoot z 40 ∧ xval z = x ∧ yval z = y := by
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 40
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans (xval_sq hz).symm) with rfl | rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans (yval_sq hz).symm) with rfl | rfl
  · exact ⟨z,hz,rfl,rfl⟩
  · refine ⟨z^7,hz.pow_of_coprime _ (by decide),?_,?_⟩
    · rw [xval, cycle hz 7 5 35 (by decide), cycle hz 7 35 5 (by decide), add_comm, xval]
    · rw [yval, cycle hz 7 12 4 (by decide), cycle hz 7 28 36 (by decide), add_comm (z^4)]
      exact y_other hz
  · refine ⟨z^11,hz.pow_of_coprime _ (by decide),?_,?_⟩
    · rw [xval, cycle hz 11 5 15 (by decide), cycle hz 11 35 25 (by decide)]
      exact x_other hz
    · rw [yval, cycle hz 11 12 12 (by decide), cycle hz 11 28 28 (by decide), yval]
  · refine ⟨z^3,hz.pow_of_coprime _ (by decide),?_,?_⟩
    · rw [xval, cycle hz 3 5 15 (by decide), cycle hz 3 35 25 (by decide)]
      exact x_other hz
    · rw [yval, cycle hz 3 12 36 (by decide), cycle hz 3 28 4 (by decide)]
      exact y_other hz

end Sample


end TruthMines.BiquadraticDicksonK3
