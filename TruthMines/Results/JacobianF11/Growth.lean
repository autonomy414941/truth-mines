module

public import TruthMines.Results.JacobianF11.Center


/-!
# Strict degree inequalities for the centered equations

The parity hypothesis enters through 2 deg p ≤ m. Then the derivative of
the completed-square constant term contributes degree m+1 to the cleared
equations. This strict inequality drives the contradiction.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

variable [CharZero K] {m : ℕ} {p t : K[X]} {a b d e l u : K}

theorem axis_degree (hm : 2 ≤ m) (hp : 2 * p.natDegree ≤ m)
    (ht : t.natDegree = m) : (axis p t).natDegree = m + 1 := by
  have hn : derivative t ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hh : (4 * (X ^ 2 * derivative t)).natDegree = m + 1 := by
    rw [natDegree_mul (by norm_num : (4 : K[X]) ≠ 0)
      (mul_ne_zero (pow_ne_zero _ X_ne_zero) hn), natDegree_ofNat,
      natDegree_X_pow_mul 2 hn, natDegree_derivative, ht]
    omega
  have hlo : (p ^ 2 - 2 * X * p * derivative p).natDegree ≤ m := by
    compute_degree
    all_goals omega
  rw [axis, natDegree_add_eq_left_of_natDegree_lt (by omega), hh]

theorem even6_degree (ha : a ≠ 0) (hn : even6 a l p ≠ 0) :
    (even6 a l p).natDegree = p.natDegree + 2 := by
  have hq : 4 * C l - 7 * p ≠ 0 := by
    intro he
    exact hn (by rw [even6, he, mul_zero, mul_zero])
  rw [even6, natDegree_C_mul ha, natDegree_X_pow_mul 2 hq]
  by_cases hd : p.natDegree = 0
  · have : (4 * C l - 7 * p).natDegree ≤ 0 := by
      compute_degree
      all_goals omega
    omega
  have h₇ : (7 * p).natDegree = p.natDegree := by
    rw [natDegree_mul (by norm_num : (7 : K[X]) ≠ 0)
      (ne_zero_of_natDegree_gt (n := 0) (by omega)), natDegree_ofNat, zero_add]
  have h₄ : (4 * C l).natDegree ≤ 0 := by compute_degree
  rw [natDegree_sub_eq_right_of_natDegree_lt (by omega), h₇]

omit [CharZero K] in
theorem even4_bound (a b l u : K) (p : K[X]) :
    (even4 a b l u p).natDegree ≤ max 4 (3 * p.natDegree + 2) := by
  unfold even4
  compute_degree
  all_goals omega

omit [CharZero K] in
theorem even2_bound (a b l u : K) (p : K[X]) :
    (even2 a b l u p).natDegree ≤ max 5 (5 * p.natDegree + 2) := by
  unfold even2
  compute_degree
  all_goals omega

omit [CharZero K] in
theorem even0_bound (a b d l u e : K) (p : K[X]) :
    (even0 a b d l u e p).natDegree ≤ max 7 (7 * p.natDegree + 2) := by
  unfold even0
  compute_degree
  all_goals omega

theorem zero_high {U V W : K[X]} (ha : a ≠ 0) (hm : 2 ≤ m)
    (hp : 2 * p.natDegree ≤ m) (ht : t.natDegree = m)
    (h : Ladder (axis p t) (even6 a l p) (even4 a b l u p) (even2 a b l u p)
      (even0 a b d l u e p) U V W) : even6 a l p = 0 := by
  by_contra hne
  have h₆ := even6_degree ha hne
  have h₄ := even4_bound a b l u p
  have h₂ := even2_bound a b l u p
  have h₀ := even0_bound a b d l u e p
  have hh := axis_degree hm hp ht
  exact hne (h.top_zero (by omega) (by omega) (by omega) (by omega))

theorem elim_high (ha : a ≠ 0) (hz : even6 a l p = 0) :
    ∃ x : K, p = C x ∧ 4 * l = 7 * x := by
  have he := (mul_eq_zero.mp hz).resolve_left (C_ne_zero.mpr ha)
  have e := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ X_ne_zero))
  let x := (4*l)/7
  have hx : 4*l = 7*x := (mul_div_cancel₀ _ (by norm_num : (7 : K) ≠ 0)).symm
  refine ⟨x, ?_, hx⟩
  apply mul_left_cancel₀ (by norm_num : (7 : K[X]) ≠ 0)
  rw [← e]
  have h := congrArg (C : K →+* K[X]) hx
  simpa only [map_mul, map_ofNat] using h

end
end TruthMines.JacobianF11
