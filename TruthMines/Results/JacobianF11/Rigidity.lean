module

public import TruthMines.Results.JacobianF11.Differential
public import Mathlib.Tactic.ComputeDegree


/-!
# Two rigid faces

On the degree-seven starting face a polynomial solution is unique and its
degree is forced. At a cubic face a linear solution forces a single root.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

variable [CharZero K] {t c : K} {B G : K[X]} {D : ℕ} {d e : ℤ}

/-- The first face after inverting the old second variable. -/
def initial (t : K) : K[X] := X * (X ^ 2 - C t) ^ 3

omit [CharZero K] in
theorem initial_degree (t : K) : (initial t).natDegree = 7 := by
  unfold initial
  have h : (X ^ 2 - C t).natDegree = 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  rw [natDegree_mul X_ne_zero (pow_ne_zero _ (ne_zero_of_natDegree_gt (n := 0) (by omega))),
    natDegree_X, natDegree_pow, h]

omit [CharZero K] in
theorem initial_ne (t : K) : initial t ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rw [initial_degree]; decide)

omit [CharZero K] in
theorem initial_trailing (ht : t ≠ 0) : (initial t).natTrailingDegree = 1 := by
  have hc : constantCoeff (X ^ 2 - C t) ≠ 0 := by simp [ht]
  have hn : X ^ 2 - C t ≠ 0 := fun e => hc (by rw [e, map_zero])
  rw [initial, natTrailingDegree_mul X_ne_zero (pow_ne_zero _ hn), natTrailingDegree_X,
    trailing_power hn, natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hc]

/-- A solution scaled by the denominator of its leading coefficient. -/
private def particular (t : K) : K[X] :=
  7 * X ^ 5 - 15 * C t * X ^ 3 + 8 * C t ^ 2 * X

private theorem particular_degree (t : K) : (particular t).natDegree = 5 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold particular
    compute_degree
  · rw [particular, coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow,
      show 5 = 2 + 3 by rfl, coeff_mul_X_pow, show 2 + 3 = 4 + 1 by rfl, coeff_mul_X]
    simp [coeff_ofNat_mul, ← map_pow]

omit [CharZero K] in
private theorem particular_eq (t : K) :
    C ((7 : ℤ) : K) * initial t * derivative (particular t) -
      C ((5 : ℤ) : K) * derivative (initial t) * particular t =
      (16 * C t ^ 2) * initial t := by
  simp only [initial, particular, derivative_mul, derivative_add, derivative_sub, derivative_C,
    derivative_X, derivative_pow, derivative_ofNat, Nat.reduceSub, Int.cast_ofNat,
    Nat.cast_ofNat, map_ofNat]
  ring

theorem Equation.initial_degree_forced (ht : t ≠ 0) (hc : c ≠ 0)
    (h : Equation 7 5 D (initial t) G c) : G.natDegree = 7 * D + 5 := by
  obtain ⟨R, hr, hR, heq⟩ := h.reduce (initial_ne t) hc (by decide) (by decide)
  have hzero : 16 * C t ^ 2 * R - C c * particular t = 0 := by
    by_contra hz
    have l : Linked 7 5 (initial t) (16 * C t ^ 2 * R - C c * particular t) := by
      unfold Linked
      rw [derivative_sub, derivative_C_mul, derivative_mul,
        derivative_mul, derivative_ofNat, derivative_pow, derivative_C]
      linear_combination 16 * C t ^ 2 * heq - C c * particular_eq t
    have hw := (Linked.degrees (a := 7) (b := 5) l (initial_ne t) hz).2
    rw [initial_trailing ht] at hw
    omega
  have hdeg := congrArg natDegree (sub_eq_zero.mp hzero)
  have h₁ : (16 : K[X]) ≠ 0 := by norm_num
  have h₂ := C_ne_zero.mpr ht
  rw [natDegree_mul (mul_ne_zero h₁ (pow_ne_zero _ h₂)) hr,
      natDegree_mul h₁ (pow_ne_zero _ h₂), natDegree_ofNat, natDegree_pow, natDegree_C,
      natDegree_C_mul hc, particular_degree] at hdeg
  rw [hR, natDegree_mul (pow_ne_zero _ (initial_ne t)) hr, natDegree_pow, initial_degree]
  omega

omit [CharZero K] in
theorem linear_shape (h : B.natDegree = 1) :
    ∃ a t : K, a ≠ 0 ∧ B = C a * (X - C t) := by
  obtain ⟨a, ha, b, hb⟩ := natDegree_eq_one.mp h
  refine ⟨a, -b / a, ha, ?_⟩
  rw [← hb, mul_sub, ← map_mul, mul_div_cancel₀ _ ha, map_neg]
  ring

theorem Equation.cubic (hd : 0 < d) (he : 0 < e) (hc : c ≠ 0)
    (h : Equation d e D B G c) (hB : B.natDegree = 3)
    (hg : G.natDegree ≤ 3 * D + 1) :
    ∃ a t : K, a ≠ 0 ∧ B = C a * (X - C t) ^ 3 := by
  have hb := ne_zero_of_natDegree_gt (n := 0) (by rw [hB]; decide : 0 < B.natDegree)
  obtain ⟨R, hr, hR, h₁⟩ := h.reduce hb hc hd he
  rw [hR, natDegree_mul (pow_ne_zero _ hb) hr, natDegree_pow, hB] at hg
  have hrle : R.natDegree ≤ 1 := by omega
  let a := R.coeff 1
  let b := R.coeff 0
  have hlin : R = C a * X + C b := eq_X_add_C_of_degree_le_one
    (degree_le_of_natDegree_le hrle)
  have hder : derivative R = C a := by
    conv_lhs => rw [hlin]
    simp
  rw [hder] at h₁
  have h₂ : C (e : K) * (C a * (derivative B * X) + C b * derivative B) =
      C ((d : K) * a - c) * B := by
    rw [hlin] at h₁
    rw [map_sub, map_mul]
    linear_combination -h₁
  have h₃ := congrArg (fun F : K[X] => F.coeff 3) h₂
  rw [coeff_C_mul, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    show 3 = 2 + 1 by rfl, coeff_mul_X, coeff_derivative B 2,
    coeff_eq_zero_of_natDegree_lt (p := derivative B)
      (by rw [natDegree_derivative, hB]; decide)] at h₃
  have hbn : B.coeff 3 ≠ 0 := by rw [← hB, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hb
  have eq : (d : K) * a - c = e * 3 * a := by
    apply mul_right_cancel₀ hbn
    norm_num at h₃
    linear_combination -h₃
  have link : Linked 1 3 R B := by
    unfold Linked
    rw [hder, Int.cast_one, map_one, Int.cast_ofNat]
    have eq' := congrArg (C : K →+* K[X]) eq
    rw [map_sub, map_mul, map_mul, map_mul] at eq'
    apply mul_left_cancel₀ (C_ne_zero.mpr (show (e : K) ≠ 0 by exact_mod_cast he.ne'))
    linear_combination -h₁ + B * eq'
  obtain ⟨u, hu, hu'⟩ := Linked.integral (a := 3) link hr hb
  have h1 : R.natDegree = 1 := by
    rw [hu', natDegree_C_mul hu, natDegree_pow] at hB
    omega
  obtain ⟨v, t, hv, hv'⟩ := linear_shape h1
  refine ⟨u * v ^ 3, t, mul_ne_zero hu (pow_ne_zero _ hv), ?_⟩
  rw [hu', hv', mul_pow, map_mul, map_pow, mul_assoc]

end
end TruthMines.JacobianF11
