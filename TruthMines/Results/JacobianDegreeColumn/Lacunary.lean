module

public import TruthMines.Results.JacobianF11.Commutation
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.FieldDivision


/-!
# Spacing on a univariate face
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeColumn

open Polynomial JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable {f : K[X]} {r : ℕ} {z : K}

theorem mult_power (hf : f ≠ 0) (z : K) (m : ℕ) :
    (f^m).rootMultiplicity z = m * f.rootMultiplicity z := by
  rw [rootMultiplicity_eq_natTrailingDegree, rootMultiplicity_eq_natTrailingDegree,
    pow_comp, trailing_power (mt comp_X_add_C_eq_zero_iff.mp hf)]

private theorem split_powers (h : ∀ j, f.coeff j ≠ 0 → r ∣ j-f.natTrailingDegree) :
    ∃ g, f = X^f.natTrailingDegree * expand K r g := by
  refine ⟨∑ j ∈ f.support, C (f.coeff j) * X^((j-f.natTrailingDegree)/r), ?_⟩
  conv_lhs => rw [as_sum_support_C_mul_X_pow f]
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hc := mem_support_iff.mp hj
  rw [map_mul,expand_C,map_pow,expand_X,← pow_mul,Nat.mul_div_cancel' (h j hc),
    mul_left_comm, ← pow_add, Nat.add_sub_of_le (natTrailingDegree_le_of_ne_zero hc)]

theorem degree_binomial (hr : 0 < r) (a : K) :
    (X^r - C a).natDegree = r := by
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hr), natDegree_X_pow]

variable [CharZero K]

private theorem simple_binomial (hr : 0 < r) (hz : z ≠ 0) :
    (X ^ r - C (z ^ r)).rootMultiplicity z = 1 := by
  let H := X ^ r - C (z ^ r)
  have hn : H ≠ 0 := ne_zero_of_natDegree_gt (n := 0)
    (by unfold H; rw [degree_binomial hr]; exact hr)
  have h : 0 < H.rootMultiplicity z := (rootMultiplicity_pos hn).mpr (by simp [H,IsRoot.def])
  have hl : ¬1 < H.rootMultiplicity z := by
    intro hm
    have hd := ((one_lt_rootMultiplicity_iff_isRoot hn).mp hm).2
    simp [H, IsRoot.def, derivative_pow, hr.ne', hz] at hd
  change H.rootMultiplicity z = 1
  omega

/-- A nonzero root costs r degrees per copy. The divisor is retained
to identify the whole face in the case of equality. -/
theorem binomial_dvd (hr : 0 < r) (hz : z ≠ 0) (hf : f ≠ 0)
    (h : ∀ j, f.coeff j ≠ 0 → r ∣ j-f.natTrailingDegree) :
    (X ^ r - C (z ^ r)) ^ f.rootMultiplicity z ∣ f := by
  obtain ⟨g,hg⟩ := split_powers h
  have hg' : g ≠ 0 := fun eq => hf (by rw [hg,eq,map_zero,mul_zero])
  obtain ⟨p,hp,hp'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hg' (z^r)
  let H := X ^ r - C (z ^ r)
  let k := g.rootMultiplicity (z^r)
  let R := X^f.natTrailingDegree * expand K r p
  have hn : H ≠ 0 := ne_zero_of_natDegree_gt (n := 0)
    (by unfold H; rw [degree_binomial hr]; exact hr)
  have fr : f = H ^ k * R := by
    calc
      _ = _ := hg
      _ = _ := by
        rw [hp,map_mul,map_pow,map_sub,expand_X,expand_C]
        unfold H R k; ring
  have hR : ¬R.IsRoot z := by
    unfold R
    rw [IsRoot.def, eval_mul,eval_pow,eval_X,expand_eval]
    exact mul_ne_zero (pow_ne_zero _ hz) fun w => hp' (dvd_iff_isRoot.mpr w)
  have hm : f.rootMultiplicity z = k := by
    rw [fr,rootMultiplicity_mul (show H^k*R ≠ 0 by rwa [← fr]),mult_power hn,
      rootMultiplicity_eq_zero hR,show H.rootMultiplicity z = 1 from simple_binomial hr hz,
      mul_one,add_zero]
  rw [hm]
  exact ⟨R,fr⟩

end
end TruthMines.JacobianDegreeColumn
