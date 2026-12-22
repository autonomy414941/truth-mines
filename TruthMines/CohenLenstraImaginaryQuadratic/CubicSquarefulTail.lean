module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TruthMines.CohenLenstraImaginaryQuadratic.CubicLocalDensity

/-!
# Cusp-strip, box, and Type-I prime-square bounds for positive-Hessian cubic tuples

This module establishes the quantitative fiber-window upper bounds on `posHessianBoxFinset X`
needed for the Davenport–Heilbronn `C₃`-surjection asymptotic (paired with the Davenport `SL₂(ℤ)`
Type-II reduction and combined squareful tail bound in `CubicDavenportReduction.lean`):

1. **Arithmetic-progression fiber windows and three-zone `(p, q₁)` cusp/box bounds** (`Section 1`):
   proves universal residue-class interval bounds (`card_mod_in_real_Icc_le`), telescoping power-sum
   estimates, and universal `(r₁, s)` fiber windows (`posHessian_real_windows`,
   `card_fiber_fixed_p_le`), then sums across the three algebraic `(p, q₁)` zones to establish:
   - `card_posHessianCuspStrip_le`: uniform `≤ 2000 * P^{2/3} * X^{5/6} + 620 * X^{3/4}` bound on
     tuples in `posHessianBoxFinset X` with `1 ≤ p ≤ P`,
   - `card_posHessianBoxFinset_le`: uniform `≤ 2620 * X` bound on all of `posHessianBoxFinset X`.
2. **Uniform Type-I prime-square fiber bounds** (`Section 2`): proves quantitative upper bounds on
   tuples in `posHessianBoxFinset X` whose Hessian coefficients satisfy `l ∣ a` and `l ∣ b` for an
   odd prime `l ≥ 3`:
   - `card_typeI_coprime_le`: uniform `O(X / l^2 + X^{3/4} / l + X^{1/2})` bound when `l ∤ p`,
   - `card_typeI_dvd_p_le`: uniform `O(X / l^{5/3} + X^{3/4} / l + X^{1/2})` bound when `l ∣ p`
     (which also forces `l ∣ q₁` and `l ∣ c`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.CohenLenstraImaginaryQuadratic

open Filter Topology

/-! ### Section 1: Arithmetic-progression fiber windows and three-zone `(p, q₁)` bounds -/

/-- Universal count of integers in a fixed residue class modulo `m ≥ 1` inside a real closed
interval `[α, β]`: if every `x ∈ S` satisfies `α ≤ x ≤ β` and all elements of `S` are pairwise
congruent modulo `m`, then `S.card ≤ (β - α) / m + 1`. -/
theorem card_mod_in_real_Icc_le {m : ℕ} (hm : 1 ≤ m) {α β : ℝ} (hαβ : α ≤ β)
    (S : Finset ℤ)
    (hIcc : ∀ x ∈ S, α ≤ (x : ℝ) ∧ (x : ℝ) ≤ β)
    (hmod : ∀ x ∈ S, ∀ y ∈ S, (m : ℤ) ∣ (x - y)) :
    (S.card : ℝ) ≤ (β - α) / (m : ℝ) + 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  by_cases hne : S.Nonempty
  · let xmin : ℤ := S.min' hne
    let xmax : ℤ := S.max' hne
    have hmin_mem : xmin ∈ S := Finset.min'_mem S hne
    have hmax_mem : xmax ∈ S := Finset.max'_mem S hne
    -- Map each `x ∈ S` injectively to `((x - xmin) / m).toNat ∈ Finset.Icc 0 K`
    obtain ⟨K_int, hK_max⟩ := hmod xmax hmax_mem xmin hmin_mem
    have hmax_ge : xmin ≤ xmax := Finset.min'_le S xmax hmax_mem
    have hK_nn : 0 ≤ K_int := by
      have hmZ : (0 : ℤ) < (m : ℤ) := by omega
      nlinarith
    let K : ℕ := K_int.toNat
    have hK_eq : (K : ℤ) = K_int := Int.toNat_of_nonneg hK_nn
    have hcard_le : S.card ≤ K + 1 := by
      have hsub_map : ∃ f : ℤ → ℕ, Set.InjOn f (S : Set ℤ) ∧
          S.image f ⊆ Finset.range (K + 1) := by
        refine ⟨fun x => ((x - xmin) / (m : ℤ)).toNat, ?_, ?_⟩
        · intro x₁ hx₁ x₂ hx₂ hf
          dsimp only at hf
          obtain ⟨k₁, hk₁⟩ := hmod x₁ hx₁ xmin hmin_mem
          obtain ⟨k₂, hk₂⟩ := hmod x₂ hx₂ xmin hmin_mem
          have h1_ge : xmin ≤ x₁ := Finset.min'_le S x₁ hx₁
          have h2_ge : xmin ≤ x₂ := Finset.min'_le S x₂ hx₂
          have hmZ : (0 : ℤ) < (m : ℤ) := by omega
          have hk1_nn : 0 ≤ k₁ := by nlinarith
          have hk2_nn : 0 ≤ k₂ := by nlinarith
          have hd1 : (x₁ - xmin) / (m : ℤ) = k₁ := by
            rw [hk₁, Int.mul_ediv_cancel_left _ hmZ.ne']
          have hd2 : (x₂ - xmin) / (m : ℤ) = k₂ := by
            rw [hk₂, Int.mul_ediv_cancel_left _ hmZ.ne']
          rw [hd1, hd2] at hf
          have hkeq : k₁ = k₂ := by omega
          rw [hkeq] at hk₁
          linarith
        · intro n hn
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
          obtain ⟨k, hk⟩ := hmod x hx xmin hmin_mem
          have hx_ge : xmin ≤ x := Finset.min'_le S x hx
          have hx_le : x ≤ xmax := Finset.le_max' S x hx
          have hmZ : (0 : ℤ) < (m : ℤ) := by omega
          have hk_nn : 0 ≤ k := by nlinarith
          have hk_le : k ≤ K_int := by nlinarith
          have hd : (x - xmin) / (m : ℤ) = k := by
            rw [hk, Int.mul_ediv_cancel_left _ hmZ.ne']
          rw [Finset.mem_range, hd]
          omega
      obtain ⟨f, hinj, himg⟩ := hsub_map
      calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (K + 1)).card := Finset.card_le_card himg
        _ = K + 1 := Finset.card_range _
    have hK_real : (K : ℝ) * (m : ℝ) ≤ β - α := by
      have h1 : ((xmax - xmin : ℤ) : ℝ) = (K : ℝ) * (m : ℝ) := by
        have : xmax - xmin = (K : ℤ) * (m : ℤ) := by rw [hK_eq, hK_max]; ring
        exact_mod_cast this
      have hlo := (hIcc xmin hmin_mem).1
      have hhi := (hIcc xmax hmax_mem).2
      push_cast at h1
      linarith
    have hK_div : (K : ℝ) ≤ (β - α) / (m : ℝ) := (le_div_iff₀ hm_pos).mpr hK_real
    have hS_cast : (S.card : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ (β - α) / (m : ℝ) := div_nonneg (by linarith) hm_pos.le
    linarith

/-! ### Elementary telescoping power-sum inequalities (`p^{-1/2}`, `p^{-1/3}`, `p^{-2/5}`, `p^{-1/5}`) -/

private theorem rpow_cube_eq_self {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem rpow_fifth_eq_self {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 5)) ^ 5 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem sum_rpow_neg_one_third_le (P : ℕ) :
    (∑ k ∈ Finset.Icc 1 P, (k : ℝ) ^ (-(1 : ℝ) / 3)) ≤
      (3 / 2 : ℝ) * (P : ℝ) ^ ((2 : ℝ) / 3) := by
  induction P with
  | zero => simp
  | succ n ih =>
    have hsp : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    set u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
    set v : ℝ := ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
    have hu_nn : 0 ≤ u := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hv_pos : 0 < v := Real.rpow_pos_of_pos (by positivity) _
    have hu3 : u ^ 3 = (n : ℝ) := rpow_cube_eq_self (Nat.cast_nonneg n)
    have hv3 : v ^ 3 = ((n + 1 : ℕ) : ℝ) := rpow_cube_eq_self (Nat.cast_nonneg (n + 1))
    have hdiff3 : v ^ 3 - u ^ 3 = 1 := by rw [hv3, hu3]; push_cast; ring
    have hpoly : 2 ≤ 3 * v * (v ^ 2 - u ^ 2) := by
      have hid : 3 * v * (v ^ 2 - u ^ 2) - 2 * (v ^ 3 - u ^ 3) =
          (v - u) ^ 2 * (v + 2 * u) := by ring
      have hnn : 0 ≤ (v - u) ^ 2 * (v + 2 * u) := by positivity
      linarith
    have hv_inv : (((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)) = 1 / v := by
      dsimp [v]
      rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg (Nat.cast_nonneg _),
        one_div]
      norm_num
    have hu2 : (n : ℝ) ^ ((2 : ℝ) / 3) = u ^ 2 := by
      dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
    have hv2 : ((n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = v ^ 2 := by
      dsimp [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg (n + 1))]; norm_num
    have hstep : (((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3)) ≤
        (3 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - (n : ℝ) ^ ((2 : ℝ) / 3)) := by
      rw [hv_inv, hv2, hu2, div_le_iff₀ hv_pos]
      linarith
    linarith

theorem sum_rpow_neg_one_fifth_le (P : ℕ) :
    (∑ k ∈ Finset.Icc 1 P, (k : ℝ) ^ (-(1 : ℝ) / 5)) ≤
      (5 / 4 : ℝ) * (P : ℝ) ^ ((4 : ℝ) / 5) := by
  induction P with
  | zero => simp
  | succ n ih =>
    have hsp : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    set u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 5)
    set v : ℝ := ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 5)
    have hu_nn : 0 ≤ u := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hv_pos : 0 < v := Real.rpow_pos_of_pos (by positivity) _
    have hu5 : u ^ 5 = (n : ℝ) := rpow_fifth_eq_self (Nat.cast_nonneg n)
    have hv5 : v ^ 5 = ((n + 1 : ℕ) : ℝ) := rpow_fifth_eq_self (Nat.cast_nonneg (n + 1))
    have hdiff5 : v ^ 5 - u ^ 5 = 1 := by rw [hv5, hu5]; push_cast; ring
    have hpoly : 4 ≤ 5 * v * (v ^ 4 - u ^ 4) := by
      have hid : 5 * v * (v ^ 4 - u ^ 4) - 4 * (v ^ 5 - u ^ 5) =
          (v - u) ^ 2 * (v ^ 3 + 2 * v ^ 2 * u + 3 * v * u ^ 2 + 4 * u ^ 3) := by ring
      have hnn : 0 ≤ (v - u) ^ 2 * (v ^ 3 + 2 * v ^ 2 * u + 3 * v * u ^ 2 + 4 * u ^ 3) := by
        positivity
      linarith
    have hv_inv : (((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 5)) = 1 / v := by
      dsimp [v]
      rw [show (-(1 : ℝ) / 5) = -((1 : ℝ) / 5) by ring, Real.rpow_neg (Nat.cast_nonneg _),
        one_div]
      norm_num
    have hu4 : (n : ℝ) ^ ((4 : ℝ) / 5) = u ^ 4 := by
      dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
    have hv4 : ((n + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 5) = v ^ 4 := by
      dsimp [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg (n + 1))]; norm_num
    have hstep : (((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 5)) ≤
        (5 / 4 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 5) - (n : ℝ) ^ ((4 : ℝ) / 5)) := by
      rw [hv_inv, hv4, hu4, div_le_iff₀ hv_pos]
      linarith
    linarith

theorem sum_rpow_neg_two_fifths_le (P : ℕ) :
    (∑ k ∈ Finset.Icc 1 P, (k : ℝ) ^ (-(2 : ℝ) / 5)) ≤
      (5 / 3 : ℝ) * (P : ℝ) ^ ((3 : ℝ) / 5) := by
  induction P with
  | zero => simp
  | succ n ih =>
    have hsp : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    set u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 5)
    set v : ℝ := ((n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 5)
    have hu_nn : 0 ≤ u := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hv_pos : 0 < v := Real.rpow_pos_of_pos (by positivity) _
    have hu5 : u ^ 5 = (n : ℝ) := rpow_fifth_eq_self (Nat.cast_nonneg n)
    have hv5 : v ^ 5 = ((n + 1 : ℕ) : ℝ) := rpow_fifth_eq_self (Nat.cast_nonneg (n + 1))
    have hdiff5 : v ^ 5 - u ^ 5 = 1 := by rw [hv5, hu5]; push_cast; ring
    have hpoly : 3 ≤ 5 * v ^ 2 * (v ^ 3 - u ^ 3) := by
      have hid : 5 * v ^ 2 * (v ^ 3 - u ^ 3) - 3 * (v ^ 5 - u ^ 5) =
          (v - u) ^ 2 * (2 * v ^ 3 + 4 * v ^ 2 * u + 6 * v * u ^ 2 + 3 * u ^ 3) := by ring
      have hnn : 0 ≤ (v - u) ^ 2 * (2 * v ^ 3 + 4 * v ^ 2 * u + 6 * v * u ^ 2 + 3 * u ^ 3) := by
        positivity
      linarith
    have hv_inv : (((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 5)) = 1 / v ^ 2 := by
      dsimp [v]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg (n + 1)),
        show (-(2 : ℝ) / 5) = -((2 : ℝ) / 5) by ring, Real.rpow_neg (Nat.cast_nonneg _),
        one_div]
      norm_num
    have hu3 : (n : ℝ) ^ ((3 : ℝ) / 5) = u ^ 3 := by
      dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
    have hv3 : ((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 5) = v ^ 3 := by
      dsimp [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg (n + 1))]; norm_num
    have hstep : (((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 5)) ≤
        (5 / 3 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 5) - (n : ℝ) ^ ((3 : ℝ) / 5)) := by
      rw [hv_inv, hv3, hu3, div_le_iff₀ (sq_pos_of_pos hv_pos)]
      linarith
    linarith

theorem sum_inv_Icc_le_two_sqrt (Y : ℕ) :
    (∑ k ∈ Finset.Icc 1 Y, (1 : ℝ) / (k : ℝ)) ≤ 2 * Real.sqrt (Y : ℝ) := by
  induction Y with
  | zero => simp
  | succ n ih =>
    have hsp : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    set u : ℝ := Real.sqrt (n : ℝ)
    set v : ℝ := Real.sqrt ((n + 1 : ℕ) : ℝ)
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
    have hdiff2 : v ^ 2 - u ^ 2 = 1 := by
      dsimp [u, v]
      rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast; ring
    have hpoly : 1 ≤ 2 * v * (v - u) := by
      have hid : 2 * v * (v - u) - (v ^ 2 - u ^ 2) = (v - u) ^ 2 := by ring
      have hnn : 0 ≤ (v - u) ^ 2 := sq_nonneg _
      linarith
    have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 2 * (v - u) := by
      have hv2 : ((n + 1 : ℕ) : ℝ) = v ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
      rw [hv2, div_le_iff₀ (sq_pos_of_pos hv_pos)]
      nlinarith
    linarith

/-! ### Elementary tail and power-sum bounds for Zone 2a and Zone 2b -/

theorem sum_tail_inv_sq_le {K : ℕ} (hK : 1 ≤ K) (N : ℕ) :
    (∑ k ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  suffices h : ∀ n : ℕ, (∑ k ∈ Finset.Icc (K + 1) n, (1 : ℝ) / (k : ℝ) ^ 2) ≤
      1 / (K : ℝ) - 1 / ((max K n : ℕ) : ℝ) by
    have hN := h N
    have hnn : 0 ≤ 1 / ((max K N : ℕ) : ℝ) := by positivity
    linarith
  intro n
  induction n with
  | zero =>
    have hemp : Finset.Icc (K + 1) 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, Nat.max_zero, sub_self]
  | succ m ih =>
    by_cases hm : K ≤ m
    · have hsp : Finset.Icc (K + 1) (m + 1) = insert (m + 1) (Finset.Icc (K + 1) m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hmax1 : max K m = m := Nat.max_eq_right hm
      have hmax2 : max K (m + 1) = m + 1 := Nat.max_eq_right (by omega)
      rw [hmax1] at ih
      rw [hmax2]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have : 1 ≤ m := le_trans hK hm
        positivity
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [div_sub_div (1 : ℝ) (1 : ℝ) hm_pos.ne' hm1_pos.ne',
          div_le_div_iff₀ (sq_pos_of_pos hm1_pos) (mul_pos hm_pos hm1_pos)]
        push_cast; nlinarith
      linarith
    · have hemp1 : Finset.Icc (K + 1) (m + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      have hmax2 : max K (m + 1) = K := Nat.max_eq_left (by omega)
      rw [hemp1, Finset.sum_empty, hmax2, sub_self]

theorem sum_tail_inv_cube_le {K : ℕ} (hK : 1 ≤ K) (N : ℕ) :
    (∑ k ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (k : ℝ) ^ 3) ≤ 1 / (K : ℝ) ^ 2 := by
  suffices h : ∀ n : ℕ, (∑ k ∈ Finset.Icc (K + 1) n, (1 : ℝ) / (k : ℝ) ^ 3) ≤
      1 / (K : ℝ) ^ 2 - 1 / ((max K n : ℕ) : ℝ) ^ 2 by
    have hN := h N
    have hnn : 0 ≤ 1 / ((max K N : ℕ) : ℝ) ^ 2 := by positivity
    linarith
  intro n
  induction n with
  | zero =>
    have hemp : Finset.Icc (K + 1) 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, Nat.max_zero, sub_self]
  | succ m ih =>
    by_cases hm : K ≤ m
    · have hsp : Finset.Icc (K + 1) (m + 1) = insert (m + 1) (Finset.Icc (K + 1) m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hmax1 : max K m = m := Nat.max_eq_right hm
      have hmax2 : max K (m + 1) = m + 1 := Nat.max_eq_right (by omega)
      rw [hmax1] at ih
      rw [hmax2]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have : 1 ≤ m := le_trans hK hm
        positivity
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 3 ≤
          1 / (m : ℝ) ^ 2 - 1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
        rw [div_sub_div (1 : ℝ) (1 : ℝ) (sq_pos_of_pos hm_pos).ne' (sq_pos_of_pos hm1_pos).ne',
          div_le_div_iff₀ (pow_pos hm1_pos 3) (mul_pos (sq_pos_of_pos hm_pos) (sq_pos_of_pos hm1_pos))]
        push_cast; nlinarith
      linarith
    · have hemp1 : Finset.Icc (K + 1) (m + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      have hmax2 : max K (m + 1) = K := Nat.max_eq_left (by omega)
      rw [hemp1, Finset.sum_empty, hmax2, sub_self]

theorem sum_tail_inv_fourth_le {K : ℕ} (hK : 1 ≤ K) (N : ℕ) :
    (∑ k ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (k : ℝ) ^ 4) ≤ 1 / (K : ℝ) ^ 3 := by
  suffices h : ∀ n : ℕ, (∑ k ∈ Finset.Icc (K + 1) n, (1 : ℝ) / (k : ℝ) ^ 4) ≤
      1 / (K : ℝ) ^ 3 - 1 / ((max K n : ℕ) : ℝ) ^ 3 by
    have hN := h N
    have hnn : 0 ≤ 1 / ((max K N : ℕ) : ℝ) ^ 3 := by positivity
    linarith
  intro n
  induction n with
  | zero =>
    have hemp : Finset.Icc (K + 1) 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, Nat.max_zero, sub_self]
  | succ m ih =>
    by_cases hm : K ≤ m
    · have hsp : Finset.Icc (K + 1) (m + 1) = insert (m + 1) (Finset.Icc (K + 1) m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hmax1 : max K m = m := Nat.max_eq_right hm
      have hmax2 : max K (m + 1) = m + 1 := Nat.max_eq_right (by omega)
      rw [hmax1] at ih
      rw [hmax2]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have : 1 ≤ m := le_trans hK hm
        positivity
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 4 ≤
          1 / (m : ℝ) ^ 3 - 1 / ((m + 1 : ℕ) : ℝ) ^ 3 := by
        rw [div_sub_div (1 : ℝ) (1 : ℝ) (pow_pos hm_pos 3).ne' (pow_pos hm1_pos 3).ne',
          div_le_div_iff₀ (pow_pos hm1_pos 4) (mul_pos (pow_pos hm_pos 3) (pow_pos hm1_pos 3))]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans hK hm)
        push_cast
        have hid : ((1 : ℝ) * ((m : ℝ) + 1) ^ 3 - (m : ℝ) ^ 3 * 1) * ((m : ℝ) + 1) ^ 4 -
            1 * ((m : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 3) =
            ((m : ℝ) + 1) ^ 3 * (2 * (m : ℝ) ^ 3 + 6 * (m : ℝ) ^ 2 + 4 * (m : ℝ) + 1) := by ring
        have hnn : 0 ≤ ((m : ℝ) + 1) ^ 3 *
            (2 * (m : ℝ) ^ 3 + 6 * (m : ℝ) ^ 2 + 4 * (m : ℝ) + 1) := by positivity
        linarith
      linarith
    · have hemp1 : Finset.Icc (K + 1) (m + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      have hmax2 : max K (m + 1) = K := Nat.max_eq_left (by omega)
      rw [hemp1, Finset.sum_empty, hmax2, sub_self]

private theorem sum_Icc_pow_le {A B d : ℕ} (hA : 1 ≤ A) :
    (∑ k ∈ Finset.Icc A B, (k : ℝ) ^ d) ≤ (B : ℝ) ^ (d + 1) := by
  calc (∑ k ∈ Finset.Icc A B, (k : ℝ) ^ d)
      ≤ ∑ _k ∈ Finset.Icc A B, (B : ℝ) ^ d := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hle : (k : ℝ) ≤ (B : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp hk).2
        exact pow_le_pow_left₀ (Nat.cast_nonneg k) hle d
    _ = ((Finset.Icc A B).card : ℝ) * (B : ℝ) ^ d := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (B : ℝ) * (B : ℝ) ^ d := by
        have hsub : Finset.Icc A B ⊆ Finset.Icc 1 B :=
          Finset.Icc_subset_Icc hA le_rfl
        have hcard : (Finset.Icc A B).card ≤ B := by
          calc (Finset.Icc A B).card ≤ (Finset.Icc 1 B).card := Finset.card_le_card hsub
            _ = B := by rw [Nat.card_Icc]; omega
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (B : ℝ) ^ (d + 1) := by rw [pow_succ']

private theorem floor_two_mul_ge {y : ℝ} (hy : 1 ≤ y) :
    y ≤ (Nat.floor (2 * y) : ℝ) := by
  have hlt := Nat.lt_floor_add_one (2 * y)
  linarith

/-! ### Algebraic fiber window bounds on `posHessianBoxFinset X` -/

/-- Universal real inequalities for every tuple `t = (p, q₁, r₁, s) ∈ posHessianBoxFinset X`
(`X ≥ 1`):
1. `1 ≤ p ≤ X^{1/4}` and `|q₁| ≤ 2 X^{1/4}`.
2. `(max 0 (|q₁| - p / 2))^2 ≤ a ≤ (|q₁| + p / 2)^2 + (p^2 X) / (4 (|q₁| + p / 2)^4)` and
   `1 ≤ a ≤ √X`.
3. In Zone 1 (`|q₁| ≤ 2 p^{1/3} X^{1/6}`), `a ≤ 8 p^{2/3} X^{1/3}`.
4. `s` lies both in `[(q₁ r₁ - a) / p, (q₁ r₁ + a) / p]` and in one of the two `U`-sign intervals
   of width `(2 a^{3/2} - √(max 0 (4 a^3 - p^2 X))) / p^2 ≤ X / (2 a^{3/2})`. -/
theorem posHessian_real_windows {X : ℕ} (hX : 1 ≤ X) {p q₁ r₁ s : ℤ}
    (ht : (p, q₁, r₁, s) ∈ posHessianBoxFinset X) :
    let a : ℝ := ((hessianForm (p, q₁, r₁, s)).1 : ℝ)
    let m_lo : ℝ := max 0 (|(q₁ : ℝ)| - (p : ℝ) / 2)
    let M : ℝ := |(q₁ : ℝ)| + (p : ℝ) / 2
    let U : ℝ := 2 * a * (q₁ : ℝ) - ((hessianForm (p, q₁, r₁, s)).2.1 : ℝ) * (p : ℝ)
    let R_hi : ℝ := 2 * a ^ ((3 : ℝ) / 2)
    let R_lo : ℝ := Real.sqrt (max 0 (4 * a ^ 3 - (p : ℝ) ^ 2 * (X : ℝ)))
    1 ≤ p ∧
      (p : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) ∧
      |(q₁ : ℝ)| ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 4) ∧
      1 ≤ a ∧
      m_lo ^ 2 ≤ a ∧
      a ≤ M ^ 2 + ((p : ℝ) ^ 2 * (X : ℝ)) / (4 * M ^ 4) ∧
      (|(q₁ : ℝ)| ≤ 2 * (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6) →
        a ≤ 8 * (p : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3)) ∧
      ((q₁ : ℝ) * (r₁ : ℝ) - a) / (p : ℝ) ≤ (s : ℝ) ∧
      (s : ℝ) ≤ ((q₁ : ℝ) * (r₁ : ℝ) + a) / (p : ℝ) ∧
      (p : ℝ) ^ 2 * (s : ℝ) = U - (2 * a * (q₁ : ℝ) - (p : ℝ) * (q₁ : ℝ) * (r₁ : ℝ)) ∧
      R_lo ≤ |U| ∧ |U| ≤ R_hi ∧
      (R_hi - R_lo) / (p : ℝ) ^ 2 ≤ (X : ℝ) / (2 * a ^ ((3 : ℝ) / 2)) := by
  dsimp only
  rw [mem_posHessianBoxFinset_iff] at ht
  obtain ⟨hred, hD_le⟩ := ht
  obtain ⟨hsyz, hD_4a3, h3p2, h27p4⟩ := isPosHessianReduced_cusp_ineq hred
  have h3a2 := three_mul_a_sq_le_hessianAbsDiscr hred
  set aZ := (hessianForm (p, q₁, r₁, s)).1
  set bZ := (hessianForm (p, q₁, r₁, s)).2.1
  set DZ := hessianAbsDiscr (p, q₁, r₁, s)
  have hp1 : 1 ≤ p := hred.1
  have haZ1 : 1 ≤ aZ := hred.2.1
  have hb_lo : -aZ < bZ := hred.2.2.2.1
  have hb_hi : bZ ≤ aZ := hred.2.2.2.2.1
  have hD_pos : 1 ≤ DZ := hred.2.2.2.2.2.2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have ha_ge1 : (1 : ℝ) ≤ (aZ : ℝ) := by exact_mod_cast haZ1
  have ha_pos : (0 : ℝ) < (aZ : ℝ) := by linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  -- 1. `p ≤ X^{1/4}`
  have hp4_le : (p : ℝ) ^ 4 ≤ (X : ℝ) := by
    have hZ : p ^ 4 ≤ (X : ℤ) := by linarith
    exact_mod_cast hZ
  have hp_le_X14 : (p : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : ((p : ℝ) ^ 4) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) hp4_le (by norm_num)
    rw [← Real.rpow_natCast (p : ℝ) 4, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    exact h1
  -- Real syzygy and `|b| ≤ a`
  have hsyz_R : (p : ℝ) ^ 2 * (DZ : ℝ) +
      (2 * (aZ : ℝ) * (q₁ : ℝ) - (bZ : ℝ) * (p : ℝ)) ^ 2 = 4 * (aZ : ℝ) ^ 3 := by
    exact_mod_cast hsyz
  have hb_abs : |(bZ : ℝ)| ≤ (aZ : ℝ) := abs_le.mpr ⟨by exact_mod_cast hb_lo.le, by exact_mod_cast hb_hi⟩
  have hD_le_R : (DZ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hD_le
  have hD_nn : (0 : ℝ) ≤ (DZ : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ DZ by omega)
  set U : ℝ := 2 * (aZ : ℝ) * (q₁ : ℝ) - (bZ : ℝ) * (p : ℝ)
  set R_hi : ℝ := 2 * (aZ : ℝ) ^ ((3 : ℝ) / 2)
  have hR_hi_pos : 0 < R_hi := by dsimp [R_hi]; positivity
  have hR_hi_sq : R_hi ^ 2 = 4 * (aZ : ℝ) ^ 3 := by
    dsimp [R_hi]
    rw [mul_pow, ← Real.rpow_natCast ((aZ : ℝ) ^ ((3 : ℝ) / 2)) 2,
      ← Real.rpow_mul ha_pos.le]
    norm_num
  have hU_sq_le : U ^ 2 ≤ R_hi ^ 2 := by
    rw [hR_hi_sq]
    have : 0 ≤ (p : ℝ) ^ 2 * (DZ : ℝ) := by positivity
    linarith
  have hU_abs_le : |U| ≤ R_hi := abs_le.mpr (abs_le_of_sq_le_sq' hU_sq_le hR_hi_pos.le)
  -- `|q₁| - p/2 ≤ √a` and `|q₁| ≤ 2 X^{1/4}`
  have hsqrt_a_3 : (Real.sqrt (aZ : ℝ)) * (aZ : ℝ) = (aZ : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one ha_pos.ne']
    norm_num
  have hq_sub_le_sqrt : |(q₁ : ℝ)| - (p : ℝ) / 2 ≤ Real.sqrt (aZ : ℝ) := by
    have htri : 2 * (aZ : ℝ) * |(q₁ : ℝ)| ≤ |U| + |(bZ : ℝ) * (p : ℝ)| := by
      have h1 : 2 * (aZ : ℝ) * (q₁ : ℝ) = U + (bZ : ℝ) * (p : ℝ) := by dsimp [U]; ring
      have h2a_pos : (0 : ℝ) < 2 * (aZ : ℝ) := mul_pos two_pos ha_pos
      calc 2 * (aZ : ℝ) * |(q₁ : ℝ)|
          = |(2 * (aZ : ℝ)) * (q₁ : ℝ)| := by
            rw [abs_mul, abs_of_pos h2a_pos]
        _ = |U + (bZ : ℝ) * (p : ℝ)| := by rw [h1]
        _ ≤ |U| + |(bZ : ℝ) * (p : ℝ)| := abs_add_le _ _
    have hbp : |(bZ : ℝ) * (p : ℝ)| ≤ (aZ : ℝ) * (p : ℝ) := by
      rw [abs_mul, abs_of_pos hp_pos]
      exact mul_le_mul_of_nonneg_right hb_abs hp_pos.le
    have h2 : 2 * (aZ : ℝ) * |(q₁ : ℝ)| ≤
        2 * (Real.sqrt (aZ : ℝ) * (aZ : ℝ)) + (aZ : ℝ) * (p : ℝ) := by
      rw [hsqrt_a_3]; linarith
    have h3 : (aZ : ℝ) * (2 * |(q₁ : ℝ)|) ≤
        (aZ : ℝ) * (2 * Real.sqrt (aZ : ℝ) + (p : ℝ)) := by linarith
    have h4 : 2 * |(q₁ : ℝ)| ≤ 2 * Real.sqrt (aZ : ℝ) + (p : ℝ) :=
      le_of_mul_le_mul_left h3 ha_pos
    linarith
  have ha_sq_le_X : (aZ : ℝ) ^ 2 ≤ (X : ℝ) := by
    have : aZ ^ 2 ≤ (X : ℤ) := by nlinarith
    exact_mod_cast this
  have hsqrt_a_le_X14 : Real.sqrt (aZ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have ha_le_X12 : (aZ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : ((aZ : ℝ) ^ 2) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (sq_nonneg _) ha_sq_le_X (by norm_num)
      rw [← Real.rpow_natCast (aZ : ℝ) 2, ← Real.rpow_mul ha_pos.le] at h1
      norm_num at h1
      exact h1
    rw [Real.sqrt_eq_rpow]
    calc (aZ : ℝ) ^ ((1 : ℝ) / 2)
        ≤ ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow ha_pos.le ha_le_X12 (by norm_num)
      _ = (X : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_mul hX_pos.le]; norm_num
  have hq_le_2X14 : |(q₁ : ℝ)| ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have hX14_nn : 0 ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by positivity
    linarith
  -- `m_lo^2 ≤ a`
  set m_lo : ℝ := max 0 (|(q₁ : ℝ)| - (p : ℝ) / 2)
  have hm_lo_sq : m_lo ^ 2 ≤ (aZ : ℝ) := by
    have hm_le : m_lo ≤ Real.sqrt (aZ : ℝ) :=
      max_le (Real.sqrt_nonneg _) hq_sub_le_sqrt
    have hm_nn : 0 ≤ m_lo := le_max_left _ _
    calc m_lo ^ 2 ≤ (Real.sqrt (aZ : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hm_nn hm_le 2
      _ = (aZ : ℝ) := Real.sq_sqrt ha_pos.le
  -- `a ≤ M^2 + (p^2 X)/(4 M^4)`
  set M : ℝ := |(q₁ : ℝ)| + (p : ℝ) / 2
  have hM_pos : 0 < M := by
    have : 0 ≤ |(q₁ : ℝ)| := abs_nonneg _
    dsimp [M]; linarith
  have hU_le_2aM : |U| ≤ 2 * (aZ : ℝ) * M := by
    have h2a_pos : (0 : ℝ) < 2 * (aZ : ℝ) := mul_pos two_pos ha_pos
    calc |U| ≤ |(2 * (aZ : ℝ)) * (q₁ : ℝ)| + |(bZ : ℝ) * (p : ℝ)| := abs_sub _ _
      _ ≤ 2 * (aZ : ℝ) * |(q₁ : ℝ)| + (aZ : ℝ) * (p : ℝ) := by
          rw [abs_mul, abs_of_pos h2a_pos, abs_mul, abs_of_pos hp_pos]
          have := mul_le_mul_of_nonneg_right hb_abs hp_pos.le
          linarith
      _ = 2 * (aZ : ℝ) * M := by dsimp [M]; ring
  have h4a3_le : 4 * (aZ : ℝ) ^ 3 - (p : ℝ) ^ 2 * (X : ℝ) ≤ 4 * (aZ : ℝ) ^ 2 * M ^ 2 := by
    have hp2D_le : (p : ℝ) ^ 2 * (DZ : ℝ) ≤ (p : ℝ) ^ 2 * (X : ℝ) :=
      mul_le_mul_of_nonneg_left hD_le_R (sq_nonneg _)
    have hU2_le : U ^ 2 ≤ (2 * (aZ : ℝ) * M) ^ 2 := by
      rw [← sq_abs U]
      exact pow_le_pow_left₀ (abs_nonneg _) hU_le_2aM 2
    have hrew : (2 * (aZ : ℝ) * M) ^ 2 = 4 * (aZ : ℝ) ^ 2 * M ^ 2 := by ring
    linarith
  have ha_le_M : (aZ : ℝ) ≤ M ^ 2 + ((p : ℝ) ^ 2 * (X : ℝ)) / (4 * M ^ 4) := by
    by_cases hcmp : (aZ : ℝ) ≤ M ^ 2
    · have : 0 ≤ ((p : ℝ) ^ 2 * (X : ℝ)) / (4 * M ^ 4) := by positivity
      linarith
    · push Not at hcmp
      have hM4_le : M ^ 4 ≤ (aZ : ℝ) ^ 2 := by
        have h1 : (M ^ 2) ^ 2 ≤ (aZ : ℝ) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg M) hcmp.le 2
        linarith [show (M ^ 2) ^ 2 = M ^ 4 by ring]
      have hprod : 4 * M ^ 4 * ((aZ : ℝ) - M ^ 2) ≤ (p : ℝ) ^ 2 * (X : ℝ) := by
        have hsub_pos : 0 ≤ (aZ : ℝ) - M ^ 2 := by linarith
        have h4le : 4 * M ^ 4 ≤ 4 * (aZ : ℝ) ^ 2 := by linarith
        have : 4 * M ^ 4 * ((aZ : ℝ) - M ^ 2) ≤ 4 * (aZ : ℝ) ^ 2 * ((aZ : ℝ) - M ^ 2) :=
          mul_le_mul_of_nonneg_right h4le hsub_pos
        have hexp : 4 * (aZ : ℝ) ^ 2 * ((aZ : ℝ) - M ^ 2) =
            4 * (aZ : ℝ) ^ 3 - 4 * (aZ : ℝ) ^ 2 * M ^ 2 := by ring
        linarith
      have hdiv : (aZ : ℝ) - M ^ 2 ≤ ((p : ℝ) ^ 2 * (X : ℝ)) / (4 * M ^ 4) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
  -- Zone 1 bound: `|q₁| ≤ 2 p^{1/3} X^{1/6} → a ≤ 8 p^{2/3} X^{1/3}`
  have hzone1 : |(q₁ : ℝ)| ≤ 2 * (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6) →
      (aZ : ℝ) ≤ 8 * (p : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3) := by
    intro hq1
    set B : ℝ := (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6)
    have hB_pos : 0 < B := by dsimp [B]; positivity
    have hB2 : B ^ 2 = (p : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3) := by
      dsimp [B]
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hX_pos.le]
      norm_num
    have hB6 : B ^ 6 = (p : ℝ) ^ 2 * (X : ℝ) := by
      dsimp [B]
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hX_pos.le]
      norm_num
    have hp_le_B : (p : ℝ) ≤ B := by
      have hp2_le_X12 : (p : ℝ) ^ ((2 : ℝ) / 3) ≤ (X : ℝ) ^ ((1 : ℝ) / 6) := by
        calc (p : ℝ) ^ ((2 : ℝ) / 3)
            ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ ((2 : ℝ) / 3) :=
              Real.rpow_le_rpow hp_pos.le hp_le_X14 (by norm_num)
          _ = (X : ℝ) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_mul hX_pos.le]; norm_num
      calc (p : ℝ) = (p : ℝ) ^ ((1 : ℝ) / 3) * (p : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_add hp_pos]; norm_num
        _ ≤ (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6) :=
            mul_le_mul_of_nonneg_left hp2_le_X12 (by positivity)
    have hM_le_B : M ≤ (5 / 2 : ℝ) * B := by
      dsimp [M]; linarith
    have hM2_le : M ^ 2 ≤ 7 * B ^ 2 := by
      have h1 : M ^ 2 ≤ ((5 / 2 : ℝ) * B) ^ 2 :=
        pow_le_pow_left₀ hM_pos.le hM_le_B 2
      have h2 : ((5 / 2 : ℝ) * B) ^ 2 = (25 / 4 : ℝ) * B ^ 2 := by ring
      have hB2_nn : 0 ≤ B ^ 2 := sq_nonneg B
      linarith
    have h8B2 : 8 * (p : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3) = 8 * B ^ 2 := by
      rw [hB2]; ring
    rw [h8B2]
    by_contra hgt
    push Not at hgt
    have hM2_lt_a : M ^ 2 ≤ (7 / 8 : ℝ) * (aZ : ℝ) := by linarith
    have hhalf_a3 : (1 / 2 : ℝ) * (aZ : ℝ) ^ 3 ≤ B ^ 6 := by
      rw [hB6]
      have hmul_a : 4 * (aZ : ℝ) ^ 2 * M ^ 2 ≤ (7 / 2 : ℝ) * (aZ : ℝ) ^ 3 :=
        calc 4 * (aZ : ℝ) ^ 2 * M ^ 2
            ≤ 4 * (aZ : ℝ) ^ 2 * ((7 / 8 : ℝ) * (aZ : ℝ)) :=
              mul_le_mul_of_nonneg_left hM2_lt_a (by positivity)
          _ = (7 / 2 : ℝ) * (aZ : ℝ) ^ 3 := by ring
      linarith
    have ha3_gt : (8 * B ^ 2) ^ 3 < (aZ : ℝ) ^ 3 := by
      exact pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    have : 256 * B ^ 6 < B ^ 6 := by
      calc 256 * B ^ 6 = (1 / 2 : ℝ) * (8 * B ^ 2) ^ 3 := by ring
        _ < (1 / 2 : ℝ) * (aZ : ℝ) ^ 3 := by linarith
        _ ≤ B ^ 6 := hhalf_a3
    have hB6_pos : 0 < B ^ 6 := pow_pos hB_pos 6
    linarith
  -- `s` bounds from `-a ≤ b ≤ a` and `U`
  have hb_def_R : (bZ : ℝ) = (q₁ : ℝ) * (r₁ : ℝ) - (p : ℝ) * (s : ℝ) := by
    have : bZ = q₁ * r₁ - p * s := rfl
    exact_mod_cast this
  have hs_lo : ((q₁ : ℝ) * (r₁ : ℝ) - (aZ : ℝ)) / (p : ℝ) ≤ (s : ℝ) := by
    rw [div_le_iff₀ hp_pos]
    have h1 := (abs_le.mp hb_abs).2
    linarith
  have hs_hi : (s : ℝ) ≤ ((q₁ : ℝ) * (r₁ : ℝ) + (aZ : ℝ)) / (p : ℝ) := by
    rw [le_div_iff₀ hp_pos]
    have h1 := (abs_le.mp hb_abs).1
    linarith
  have hp2s : (p : ℝ) ^ 2 * (s : ℝ) =
      U - (2 * (aZ : ℝ) * (q₁ : ℝ) - (p : ℝ) * (q₁ : ℝ) * (r₁ : ℝ)) := by
    dsimp [U]
    rw [hb_def_R]
    ring
  set R_lo : ℝ := Real.sqrt (max 0 (4 * (aZ : ℝ) ^ 3 - (p : ℝ) ^ 2 * (X : ℝ)))
  have hR_lo_le : R_lo ≤ |U| := by
    dsimp [R_lo]
    rw [← Real.sqrt_sq_eq_abs U]
    apply Real.sqrt_le_sqrt
    apply max_le (sq_nonneg U)
    have : (p : ℝ) ^ 2 * (DZ : ℝ) ≤ (p : ℝ) ^ 2 * (X : ℝ) :=
      mul_le_mul_of_nonneg_left hD_le_R (sq_nonneg _)
    linarith
  have hR_diff : (R_hi - R_lo) / (p : ℝ) ^ 2 ≤
      (X : ℝ) / (2 * (aZ : ℝ) ^ ((3 : ℝ) / 2)) := by
    have hR_lo_nn : 0 ≤ R_lo := Real.sqrt_nonneg _
    have hR_lo_sq : R_lo ^ 2 = max 0 (4 * (aZ : ℝ) ^ 3 - (p : ℝ) ^ 2 * (X : ℝ)) :=
      Real.sq_sqrt (le_max_left _ _)
    have hsq_diff : R_hi ^ 2 - R_lo ^ 2 ≤ (p : ℝ) ^ 2 * (X : ℝ) := by
      rw [hR_hi_sq, hR_lo_sq]
      have : 4 * (aZ : ℝ) ^ 3 - (p : ℝ) ^ 2 * (X : ℝ) ≤
          max 0 (4 * (aZ : ℝ) ^ 3 - (p : ℝ) ^ 2 * (X : ℝ)) := le_max_right _ _
      linarith
    have hlin : (R_hi - R_lo) * R_hi ≤ (p : ℝ) ^ 2 * (X : ℝ) := by
      have hdiff_nn : 0 ≤ R_hi - R_lo := by linarith
      have hle_prod : (R_hi - R_lo) * R_hi ≤ (R_hi - R_lo) * (R_hi + R_lo) :=
        mul_le_mul_of_nonneg_left (by linarith) hdiff_nn
      have hprod_eq : (R_hi - R_lo) * (R_hi + R_lo) = R_hi ^ 2 - R_lo ^ 2 := by ring
      linarith
    have hdiv1 : R_hi - R_lo ≤ ((p : ℝ) ^ 2 * (X : ℝ)) / R_hi :=
      (le_div_iff₀ hR_hi_pos).mpr hlin
    calc (R_hi - R_lo) / (p : ℝ) ^ 2
        ≤ (((p : ℝ) ^ 2 * (X : ℝ)) / R_hi) / (p : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hdiv1 (sq_nonneg _)
      _ = (X : ℝ) / (2 * (aZ : ℝ) ^ ((3 : ℝ) / 2)) := by
          have hp2_ne : (p : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos hp_pos).ne'
          rw [div_div, mul_comm R_hi ((p : ℝ) ^ 2), ← div_div,
            mul_div_cancel_left₀ (X : ℝ) hp2_ne]
  exact ⟨hp1, hp_le_X14, hq_le_2X14, ha_ge1, hm_lo_sq, ha_le_M, hzone1,
    hs_lo, hs_hi, hp2s, hR_lo_le, hU_abs_le, hR_diff⟩

/-! ### Fiber cardinality bounds on `(r₁, s)` and the three `(p, q₁)` zones -/

/-- For a fixed `(p, q₁, r₁)` fiber of `S ⊆ posHessianBoxFinset X` with pairwise `s`-congruence
modulo `m_s ≥ 1` (`a = q₁^2 - p r₁`), the `s`-fiber satisfies both:
1. `(S_s.card : ℝ) ≤ 2 * a / (p * m_s) + 1` (from `-a < b ≤ a`), and
2. `(S_s.card : ℝ) ≤ X / (m_s * a^{3/2}) + 2` (from the two `U`-sign intervals). -/
private theorem card_s_fiber_bounds {X m_s : ℕ} (hX : 1 ≤ X) (hms : 1 ≤ m_s)
    {p q₁ r₁ : ℤ} (hp1 : 1 ≤ p) {S_s : Finset ℤ}
    (hsub : ∀ s ∈ S_s, (p, q₁, r₁, s) ∈ posHessianBoxFinset X)
    (hmod : ∀ s₁ ∈ S_s, ∀ s₂ ∈ S_s, (m_s : ℤ) ∣ (s₁ - s₂)) :
    let a : ℝ := ((q₁ ^ 2 - p * r₁ : ℤ) : ℝ)
    (0 < a → (S_s.card : ℝ) ≤ 2 * a / ((p : ℝ) * (m_s : ℝ)) + 1) ∧
      (1 ≤ a → (S_s.card : ℝ) ≤ (X : ℝ) / ((m_s : ℝ) * a ^ ((3 : ℝ) / 2)) + 2) := by
  dsimp only
  set a : ℝ := ((q₁ ^ 2 - p * r₁ : ℤ) : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hms_pos : (0 : ℝ) < (m_s : ℝ) := by positivity
  by_cases hne : S_s.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    have ha_eq : ∀ s : ℤ, ((hessianForm (p, q₁, r₁, s)).1 : ℝ) = a := fun _ => rfl
    constructor
    · intro ha_pos
      have hαβ : ((q₁ : ℝ) * (r₁ : ℝ) - a) / (p : ℝ) ≤
          ((q₁ : ℝ) * (r₁ : ℝ) + a) / (p : ℝ) := by
        apply div_le_div_of_nonneg_right _ hp_pos.le
        linarith
      have hcard := card_mod_in_real_Icc_le hms hαβ S_s
        (fun s hs => by
          have hw := posHessian_real_windows hX (hsub s hs)
          rw [← ha_eq s]
          exact ⟨hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1⟩)
        hmod
      have hwidth : (((q₁ : ℝ) * (r₁ : ℝ) + a) / (p : ℝ) -
          ((q₁ : ℝ) * (r₁ : ℝ) - a) / (p : ℝ)) / (m_s : ℝ) =
          2 * a / ((p : ℝ) * (m_s : ℝ)) := by
        rw [← sub_div, div_div]
        congr 1
        ring
      linarith
    · intro ha_ge1
      have ha_pos : 0 < a := by linarith
      set C₀ : ℝ := 2 * a * (q₁ : ℝ) - (p : ℝ) * (q₁ : ℝ) * (r₁ : ℝ)
      set R_hi : ℝ := 2 * a ^ ((3 : ℝ) / 2)
      set R_lo : ℝ := Real.sqrt (max 0 (4 * a ^ 3 - (p : ℝ) ^ 2 * (X : ℝ)))
      have hR_lo_le_hi : R_lo ≤ R_hi := by
        have hw := posHessian_real_windows hX (hsub s₀ hs₀)
        have h1 := hw.2.2.2.2.2.2.2.2.2.2.1
        have h2 := hw.2.2.2.2.2.2.2.2.2.2.2.1
        rw [ha_eq s₀] at h1 h2
        exact le_trans h1 h2
      have hR_diff : (R_hi - R_lo) / (p : ℝ) ^ 2 ≤ (X : ℝ) / (2 * a ^ ((3 : ℝ) / 2)) := by
        have hw := posHessian_real_windows hX (hsub s₀ hs₀)
        have hd := hw.2.2.2.2.2.2.2.2.2.2.2.2
        rw [ha_eq s₀] at hd
        exact hd
      let U_of : ℤ → ℝ := fun s =>
        2 * a * (q₁ : ℝ) - ((hessianForm (p, q₁, r₁, s)).2.1 : ℝ) * (p : ℝ)
      let S_pos := S_s.filter (fun s => decide (0 ≤ U_of s))
      let S_neg := S_s.filter (fun s => !decide (0 ≤ U_of s))
      have hcard_split : S_s.card = S_pos.card + S_neg.card := by
        have hu : S_pos ∪ S_neg = S_s := by
          ext s; simp only [S_pos, S_neg, Finset.mem_union, Finset.mem_filter]
          by_cases h : decide (0 ≤ U_of s) = true <;> simp [h]
        have hdisj : Disjoint S_pos S_neg := by
          rw [Finset.disjoint_left]
          intro s h1 h2
          simp only [S_pos, S_neg, Finset.mem_filter] at h1 h2
          rw [h1.2] at h2
          exact Bool.false_ne_true h2.2
        rw [← hu, Finset.card_union_of_disjoint hdisj]
      have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := sq_pos_of_pos hp_pos
      have hpos_le : (S_pos.card : ℝ) ≤
          ((X : ℝ) / (2 * a ^ ((3 : ℝ) / 2))) / (m_s : ℝ) + 1 := by
        have hαβ : (R_lo - C₀) / (p : ℝ) ^ 2 ≤ (R_hi - C₀) / (p : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) hp2_pos.le
        have hc := card_mod_in_real_Icc_le hms hαβ S_pos
          (fun s hs => by
            obtain ⟨hs_mem, hU_nn_b⟩ := Finset.mem_filter.mp hs
            have hU_nn : 0 ≤ U_of s := of_decide_eq_true hU_nn_b
            have hw := posHessian_real_windows hX (hsub s hs_mem)
            have hp2s := hw.2.2.2.2.2.2.2.2.2.1
            have hlo := hw.2.2.2.2.2.2.2.2.2.2.1
            have hhi := hw.2.2.2.2.2.2.2.2.2.2.2.1
            rw [ha_eq s] at hp2s hlo hhi
            change (p : ℝ) ^ 2 * (s : ℝ) = U_of s - C₀ at hp2s
            change R_lo ≤ |U_of s| at hlo
            change |U_of s| ≤ R_hi at hhi
            rw [abs_of_nonneg hU_nn] at hlo hhi
            constructor
            · rw [div_le_iff₀ hp2_pos, mul_comm]; linarith
            · rw [le_div_iff₀ hp2_pos, mul_comm]; linarith)
          (fun s₁ h₁ s₂ h₂ => hmod s₁ (Finset.mem_filter.mp h₁).1 s₂ (Finset.mem_filter.mp h₂).1)
        have hw_eq : ((R_hi - C₀) / (p : ℝ) ^ 2 - (R_lo - C₀) / (p : ℝ) ^ 2) =
            (R_hi - R_lo) / (p : ℝ) ^ 2 := by
          rw [← sub_div]; congr 1; ring
        rw [hw_eq] at hc
        have hdiv_le : ((R_hi - R_lo) / (p : ℝ) ^ 2) / (m_s : ℝ) ≤
            ((X : ℝ) / (2 * a ^ ((3 : ℝ) / 2))) / (m_s : ℝ) :=
          div_le_div_of_nonneg_right hR_diff hms_pos.le
        linarith
      have hneg_le : (S_neg.card : ℝ) ≤
          ((X : ℝ) / (2 * a ^ ((3 : ℝ) / 2))) / (m_s : ℝ) + 1 := by
        have hαβ : (-R_hi - C₀) / (p : ℝ) ^ 2 ≤ (-R_lo - C₀) / (p : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) hp2_pos.le
        have hc := card_mod_in_real_Icc_le hms hαβ S_neg
          (fun s hs => by
            obtain ⟨hs_mem, hU_neg_b⟩ := Finset.mem_filter.mp hs
            have hU_neg : U_of s < 0 := by
              have : ¬ (0 ≤ U_of s) := by
                intro hge
                have hb : decide (0 ≤ U_of s) = true := decide_eq_true hge
                rw [hb] at hU_neg_b
                exact Bool.false_ne_true hU_neg_b
              linarith
            have hw := posHessian_real_windows hX (hsub s hs_mem)
            have hp2s := hw.2.2.2.2.2.2.2.2.2.1
            have hlo := hw.2.2.2.2.2.2.2.2.2.2.1
            have hhi := hw.2.2.2.2.2.2.2.2.2.2.2.1
            rw [ha_eq s] at hp2s hlo hhi
            change (p : ℝ) ^ 2 * (s : ℝ) = U_of s - C₀ at hp2s
            change R_lo ≤ |U_of s| at hlo
            change |U_of s| ≤ R_hi at hhi
            rw [abs_of_neg hU_neg] at hlo hhi
            constructor
            · rw [div_le_iff₀ hp2_pos, mul_comm]; linarith
            · rw [le_div_iff₀ hp2_pos, mul_comm]; linarith)
          (fun s₁ h₁ s₂ h₂ => hmod s₁ (Finset.mem_filter.mp h₁).1 s₂ (Finset.mem_filter.mp h₂).1)
        have hw_eq : ((-R_lo - C₀) / (p : ℝ) ^ 2 - (-R_hi - C₀) / (p : ℝ) ^ 2) =
            (R_hi - R_lo) / (p : ℝ) ^ 2 := by
          rw [← sub_div]; congr 1; ring
        rw [hw_eq] at hc
        have hdiv_le : ((R_hi - R_lo) / (p : ℝ) ^ 2) / (m_s : ℝ) ≤
            ((X : ℝ) / (2 * a ^ ((3 : ℝ) / 2))) / (m_s : ℝ) :=
          div_le_div_of_nonneg_right hR_diff hms_pos.le
        linarith
      have hcast : (S_s.card : ℝ) = (S_pos.card : ℝ) + (S_neg.card : ℝ) := by
        exact_mod_cast hcard_split
      have h2div : 2 * (((X : ℝ) / (2 * a ^ ((3 : ℝ) / 2))) / (m_s : ℝ)) =
          (X : ℝ) / ((m_s : ℝ) * a ^ ((3 : ℝ) / 2)) := by
        rw [div_div]
        have h2_ne : (2 : ℝ) ≠ 0 := by norm_num
        calc 2 * ((X : ℝ) / (2 * a ^ ((3 : ℝ) / 2) * (m_s : ℝ)))
            = (2 * (X : ℝ)) / (2 * ((m_s : ℝ) * a ^ ((3 : ℝ) / 2))) := by
              rw [mul_div_assoc']; congr 1; ring
          _ = (X : ℝ) / ((m_s : ℝ) * a ^ ((3 : ℝ) / 2)) :=
              mul_div_mul_left _ _ h2_ne
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    exact ⟨fun _ => by positivity, fun _ => by positivity⟩

private theorem card_pq_fiber_le_mul {m_r : ℕ} (hmr : 1 ≤ m_r)
    {p q₁ : ℤ} {S : Finset (ℤ × ℤ × ℤ × ℤ)}
    (hS_r : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 →
      (m_r : ℤ) ∣ (t₁.2.2.1 - t₂.2.2.1))
    {α_r β_r B_s : ℝ} (hαβ : α_r ≤ β_r) (hBs : 0 ≤ B_s)
    (hr_Icc : ∀ t ∈ S, t.1 = p → t.2.1 = q₁ → α_r ≤ (t.2.2.1 : ℝ) ∧ (t.2.2.1 : ℝ) ≤ β_r)
    (hs_le : ∀ r₁ : ℤ, (∃ s : ℤ, (p, q₁, r₁, s) ∈ S) →
      (((S.filter (fun t => t.1 = p ∧ t.2.1 = q₁ ∧ t.2.2.1 = r₁)).image
        (fun t => t.2.2.2)).card : ℝ) ≤ B_s) :
    (((S.filter (fun t => t.1 = p ∧ t.2.1 = q₁)).card : ℕ) : ℝ) ≤
      ((β_r - α_r) / (m_r : ℝ) + 1) * B_s := by
  let F_pq := S.filter (fun t => t.1 = p ∧ t.2.1 = q₁)
  let R_pq := F_pq.image (fun t => t.2.2.1)
  have hfiber_eq : F_pq.card =
      ∑ r₁ ∈ R_pq, (F_pq.filter (fun t => t.2.2.1 = r₁)).card :=
    Finset.card_eq_sum_card_image (fun t => t.2.2.1) F_pq
  have hsum_le : (F_pq.card : ℝ) ≤ (R_pq.card : ℝ) * B_s := by
    rw [hfiber_eq, Nat.cast_sum]
    calc (∑ r₁ ∈ R_pq, ((F_pq.filter (fun t => t.2.2.1 = r₁)).card : ℝ))
        ≤ ∑ _r₁ ∈ R_pq, B_s := by
          refine Finset.sum_le_sum fun r₁ hr₁ => ?_
          obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp hr₁
          obtain ⟨ht₀S, hp₀, hq₀⟩ := Finset.mem_filter.mp ht₀
          rcases t₀ with ⟨p₀, q₀, r₀, s₀⟩
          dsimp only at hp₀ hq₀ ⊢
          cases hp₀; cases hq₀
          have hfilt_eq : F_pq.filter (fun t => t.2.2.1 = r₀) =
              S.filter (fun t => t.1 = p ∧ t.2.1 = q₁ ∧ t.2.2.1 = r₀) := by
            ext t; simp only [F_pq, Finset.mem_filter]; tauto
          rw [hfilt_eq]
          have hinj : Set.InjOn (fun t : ℤ × ℤ × ℤ × ℤ => t.2.2.2)
              (S.filter (fun t => t.1 = p ∧ t.2.1 = q₁ ∧ t.2.2.1 = r₀) : Set _) := by
            intro t₁ h₁ t₂ h₂ hs_eq
            have h1 := (Finset.mem_filter.mp h₁).2
            have h2 := (Finset.mem_filter.mp h₂).2
            rcases t₁ with ⟨a₁, b₁, c₁, d₁⟩
            rcases t₂ with ⟨a₂, b₂, c₂, d₂⟩
            dsimp only at h1 h2 hs_eq
            rw [h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2, h2.2.2, hs_eq]
          rw [← Finset.card_image_of_injOn hinj]
          exact hs_le r₀ ⟨s₀, ht₀S⟩
      _ = (R_pq.card : ℝ) * B_s := by rw [Finset.sum_const, nsmul_eq_mul]
  have hR_le : (R_pq.card : ℝ) ≤ (β_r - α_r) / (m_r : ℝ) + 1 := by
    refine card_mod_in_real_Icc_le hmr hαβ R_pq ?_ ?_
    · intro r₁ hr₁
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr₁
      obtain ⟨htS, hp, hq⟩ := Finset.mem_filter.mp ht
      exact hr_Icc t htS hp hq
    · intro r₁ hr₁ r₂ hr₂
      obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hr₁
      obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hr₂
      obtain ⟨ht₁S, hp₁, hq₁⟩ := Finset.mem_filter.mp ht₁
      obtain ⟨ht₂S, hp₂, hq₂⟩ := Finset.mem_filter.mp ht₂
      exact hS_r t₁ ht₁S t₂ ht₂S (hp₁.trans hp₂.symm) (hq₁.trans hq₂.symm)
  exact le_trans hsum_le (mul_le_mul_of_nonneg_right hR_le hBs)

/-- Zone 1 (`|q₁| ≤ 2 p^{1/3} X^{1/6}`) fiber bound for fixed `(p, q₁)`. -/
private theorem card_pq_zone1_le {X m_r m_s : ℕ} (hX : 1 ≤ X) (hmr : 1 ≤ m_r) (hms : 1 ≤ m_s)
    {p q₁ : ℤ} (hp1 : 1 ≤ p)
    (hq1 : |(q₁ : ℝ)| ≤ 2 * (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6))
    {S : Finset (ℤ × ℤ × ℤ × ℤ)} (hS_sub : S ⊆ posHessianBoxFinset X)
    (hS_r : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 →
      (m_r : ℤ) ∣ (t₁.2.2.1 - t₂.2.2.1))
    (hS_s : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 → t₁.2.2.1 = t₂.2.2.1 →
      (m_s : ℤ) ∣ (t₁.2.2.2 - t₂.2.2.2)) :
    (((S.filter (fun t => t.1 = p ∧ t.2.1 = q₁)).card : ℕ) : ℝ) ≤
      (8 * (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3) / (m_r : ℝ) + 1) *
        (16 * (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3) / (m_s : ℝ) + 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hms_pos : (0 : ℝ) < (m_s : ℝ) := by positivity
  set A₁ : ℝ := 8 * (p : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3)
  have hA₁_nn : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hA₁_div_p : A₁ / (p : ℝ) = 8 * (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3) := by
    dsimp [A₁]
    have hp_pow : (p : ℝ) ^ ((2 : ℝ) / 3) / (p : ℝ) = (p : ℝ) ^ (-(1 : ℝ) / 3) := by
      conv_lhs => rhs; rw [← Real.rpow_one (p : ℝ)]
      rw [← Real.rpow_sub hp_pos]
      norm_num
    calc 8 * (p : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3) / (p : ℝ)
        = 8 * ((p : ℝ) ^ ((2 : ℝ) / 3) / (p : ℝ)) * (X : ℝ) ^ ((1 : ℝ) / 3) := by ring
      _ = 8 * (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3) := by rw [hp_pow]
  set α_r : ℝ := ((q₁ : ℝ) ^ 2 - A₁) / (p : ℝ)
  set β_r : ℝ := (q₁ : ℝ) ^ 2 / (p : ℝ)
  have hdiff_r : β_r - α_r = 8 * (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3) := by
    dsimp [α_r, β_r]
    rw [← sub_div, show (q₁ : ℝ) ^ 2 - ((q₁ : ℝ) ^ 2 - A₁) = A₁ by ring, hA₁_div_p]
  have hαβ : α_r ≤ β_r := by
    have : 0 ≤ β_r - α_r := by rw [hdiff_r]; positivity
    linarith
  set B_s : ℝ := 16 * (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3) / (m_s : ℝ) + 1
  rw [← hdiff_r]
  refine card_pq_fiber_le_mul hmr hS_r hαβ (by dsimp [B_s]; positivity) ?_ ?_
  · intro t htS hp hq
    rcases t with ⟨p', q', r₁, s⟩
    dsimp only at hp hq ⊢
    cases hp; cases hq
    have hw := posHessian_real_windows hX (hS_sub htS)
    have ha_ge1 : (1 : ℝ) ≤ ((hessianForm (p, q₁, r₁, s)).1 : ℝ) := hw.2.2.2.1
    have ha_le : ((hessianForm (p, q₁, r₁, s)).1 : ℝ) ≤ A₁ := hw.2.2.2.2.2.2.1 hq1
    have ha_def : ((hessianForm (p, q₁, r₁, s)).1 : ℝ) = (q₁ : ℝ) ^ 2 - (p : ℝ) * (r₁ : ℝ) := by
      have : (hessianForm (p, q₁, r₁, s)).1 = q₁ ^ 2 - p * r₁ := rfl
      exact_mod_cast this
    rw [ha_def] at ha_ge1 ha_le
    dsimp [α_r, β_r]
    constructor
    · rw [div_le_iff₀ hp_pos, mul_comm]; linarith
    · rw [le_div_iff₀ hp_pos, mul_comm]; linarith
  · intro r₁ ⟨s₀, hs₀S⟩
    let S_s := (S.filter (fun t => t.1 = p ∧ t.2.1 = q₁ ∧ t.2.2.1 = r₁)).image (fun t => t.2.2.2)
    have hsub_s : ∀ s ∈ S_s, (p, q₁, r₁, s) ∈ posHessianBoxFinset X := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨htS, hp, hq, hr⟩ := Finset.mem_filter.mp ht
      rcases t with ⟨a₁, b₁, c₁, d₁⟩
      dsimp only at hp hq hr ⊢
      rw [← hp, ← hq, ← hr]
      exact hS_sub htS
    have hmod_s : ∀ s₁ ∈ S_s, ∀ s₂ ∈ S_s, (m_s : ℤ) ∣ (s₁ - s₂) := by
      intro s₁ h₁ s₂ h₂
      obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp h₂
      obtain ⟨ht₁S, hp₁, hq₁, hr₁⟩ := Finset.mem_filter.mp ht₁
      obtain ⟨ht₂S, hp₂, hq₂, hr₂⟩ := Finset.mem_filter.mp ht₂
      exact hS_s t₁ ht₁S t₂ ht₂S (hp₁.trans hp₂.symm) (hq₁.trans hq₂.symm) (hr₁.trans hr₂.symm)
    have hw₀ := posHessian_real_windows hX (hS_sub hs₀S)
    have ha_ge1 : (1 : ℝ) ≤ ((q₁ ^ 2 - p * r₁ : ℤ) : ℝ) := hw₀.2.2.2.1
    have ha_le : ((q₁ ^ 2 - p * r₁ : ℤ) : ℝ) ≤ A₁ := hw₀.2.2.2.2.2.2.1 hq1
    have hcs := (card_s_fiber_bounds hX hms hp1 hsub_s hmod_s).1 (by linarith)
    have h2A : 2 * ((q₁ ^ 2 - p * r₁ : ℤ) : ℝ) / ((p : ℝ) * (m_s : ℝ)) ≤
        16 * (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3) / (m_s : ℝ) := by
      calc 2 * ((q₁ ^ 2 - p * r₁ : ℤ) : ℝ) / ((p : ℝ) * (m_s : ℝ))
          ≤ (2 * A₁) / ((p : ℝ) * (m_s : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = (2 * (A₁ / (p : ℝ))) / (m_s : ℝ) := by rw [← div_div]; ring
        _ = 16 * (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3) / (m_s : ℝ) := by
            rw [hA₁_div_p]; ring
    dsimp [B_s]
    linarith


/-- Common algebraic window inequalities for Zone 2 (`|q₁| > 2 p^{1/3} X^{1/6}`, `1 ≤ p ≤ X^{1/4}`). -/
private theorem zone2_common_bounds {X : ℕ} (hX : 1 ≤ X) {p q₁ : ℤ}
    (hp1 : 1 ≤ p) (hp_hi : (p : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))
    (hq_gt : 2 * (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6) < |(q₁ : ℝ)|) :
    let k : ℝ := |(q₁ : ℝ)|
    let m_lo : ℝ := max 0 (k - (p : ℝ) / 2)
    let M : ℝ := k + (p : ℝ) / 2
    let a_lo : ℝ := m_lo ^ 2
    let a_hi : ℝ := m_lo ^ 2 + 2 * (p : ℝ) * k + ((p : ℝ) ^ 2 * (X : ℝ)) / (4 * k ^ 4)
    2 < k ∧
      M ^ 2 + ((p : ℝ) ^ 2 * (X : ℝ)) / (4 * M ^ 4) ≤ a_hi ∧
      (a_hi - a_lo) / (p : ℝ) = 2 * k + ((p : ℝ) * (X : ℝ)) / (4 * k ^ 4) ∧
      a_hi ≤ 2 * k ^ 2 ∧
      k ^ 2 / 4 ≤ a_lo := by
  dsimp only
  set k : ℝ := |(q₁ : ℝ)|
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  set B : ℝ := (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6)
  have hB_ge1 : 1 ≤ B := by
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hp_ge1 (by norm_num)
    have h2 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 6) := Real.one_le_rpow hX_ge1 (by norm_num)
    dsimp [B]
    nlinarith
  have hk_gt2 : 2 < k := by dsimp [B] at hB_ge1; linarith
  have hk_pos : 0 < k := by linarith
  have hp_le_B : (p : ℝ) ≤ B := by
    have hp2_le : (p : ℝ) ^ ((2 : ℝ) / 3) ≤ (X : ℝ) ^ ((1 : ℝ) / 6) := by
      calc (p : ℝ) ^ ((2 : ℝ) / 3)
          ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow hp_pos.le hp_hi (by norm_num)
        _ = (X : ℝ) ^ ((1 : ℝ) / 6) := by
            rw [← Real.rpow_mul hX_pos.le]; norm_num
    calc (p : ℝ) = (p : ℝ) ^ ((1 : ℝ) / 3) * (p : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_add hp_pos]; norm_num
      _ ≤ B := mul_le_mul_of_nonneg_left hp2_le (by positivity)
  have hp_lt_half_k : (p : ℝ) < k / 2 := by dsimp [B] at hp_le_B; linarith
  set m_lo : ℝ := max 0 (k - (p : ℝ) / 2)
  set M : ℝ := k + (p : ℝ) / 2
  have hm_lo_eq : m_lo = k - (p : ℝ) / 2 := max_eq_right (by linarith)
  have hM_ge_k : k ≤ M := by dsimp [M]; linarith
  have hM_le_54 : M ≤ (5 / 4 : ℝ) * k := by dsimp [M]; linarith
  have hdiff_sq : M ^ 2 - m_lo ^ 2 = 2 * (p : ℝ) * k := by
    rw [hm_lo_eq]; dsimp [M]; ring
  have hk4_le_M4 : 4 * k ^ 4 ≤ 4 * M ^ 4 := by
    have : k ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ hk_pos.le hM_ge_k 4
    linarith
  have hdiv_M4_le : ((p : ℝ) ^ 2 * (X : ℝ)) / (4 * M ^ 4) ≤
      ((p : ℝ) ^ 2 * (X : ℝ)) / (4 * k ^ 4) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hk4_le_M4
  have hhi_le : M ^ 2 + ((p : ℝ) ^ 2 * (X : ℝ)) / (4 * M ^ 4) ≤
      m_lo ^ 2 + 2 * (p : ℝ) * k + ((p : ℝ) ^ 2 * (X : ℝ)) / (4 * k ^ 4) := by linarith
  have hwidth_eq : ((m_lo ^ 2 + 2 * (p : ℝ) * k + ((p : ℝ) ^ 2 * (X : ℝ)) / (4 * k ^ 4)) -
      m_lo ^ 2) / (p : ℝ) = 2 * k + ((p : ℝ) * (X : ℝ)) / (4 * k ^ 4) := by
    have hsub : (m_lo ^ 2 + 2 * (p : ℝ) * k + ((p : ℝ) ^ 2 * (X : ℝ)) / (4 * k ^ 4)) - m_lo ^ 2 =
        (p : ℝ) * (2 * k + ((p : ℝ) * (X : ℝ)) / (4 * k ^ 4)) := by
      have hk4_ne : 4 * k ^ 4 ≠ 0 := by positivity
      field_simp [hk4_ne]
      ring
    rw [hsub, mul_div_cancel_left₀ _ hp_pos.ne']
  have hB6 : B ^ 6 = (p : ℝ) ^ 2 * (X : ℝ) := by
    dsimp [B]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hX_pos.le]
    norm_num
  have hp2X_lt_k6 : (p : ℝ) ^ 2 * (X : ℝ) ≤ k ^ 6 / 64 := by
    have h1 : (2 * B) ^ 6 ≤ k ^ 6 :=
      pow_le_pow_left₀ (by positivity) (show 2 * B ≤ k by dsimp [B]; linarith) 6
    have h2 : (2 * B) ^ 6 = 64 * ((p : ℝ) ^ 2 * (X : ℝ)) := by
      calc (2 * B) ^ 6 = 64 * B ^ 6 := by ring
        _ = 64 * ((p : ℝ) ^ 2 * (X : ℝ)) := by rw [hB6]
    linarith
  have hdiv_k2 : ((p : ℝ) ^ 2 * (X : ℝ)) / (4 * k ^ 4) ≤ k ^ 2 / 256 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (k ^ 2 / 256) * (4 * k ^ 4) = k ^ 6 / 64 := by ring
    linarith
  have ha_hi_le : m_lo ^ 2 + 2 * (p : ℝ) * k + ((p : ℝ) ^ 2 * (X : ℝ)) / (4 * k ^ 4) ≤
      2 * k ^ 2 := by
    have hM2_eq : m_lo ^ 2 + 2 * (p : ℝ) * k = M ^ 2 := by linarith
    have hM2_le : M ^ 2 ≤ (25 / 16 : ℝ) * k ^ 2 := by
      calc M ^ 2 ≤ ((5 / 4 : ℝ) * k) ^ 2 := pow_le_pow_left₀ (by positivity) hM_le_54 2
        _ = (25 / 16 : ℝ) * k ^ 2 := by ring
    have hk2_nn : 0 ≤ k ^ 2 := sq_nonneg k
    linarith
  have ha_lo_ge : k ^ 2 / 4 ≤ m_lo ^ 2 := by
    have hm_ge : k / 2 ≤ m_lo := by rw [hm_lo_eq]; linarith
    calc k ^ 2 / 4 = (k / 2) ^ 2 := by ring
      _ ≤ m_lo ^ 2 := pow_le_pow_left₀ (by positivity) hm_ge 2
  exact ⟨hk_gt2, hhi_le, hwidth_eq, ha_hi_le, ha_lo_ge⟩

/-- Zone 2a (`2 p^{1/3} X^{1/6} < |q₁|`) fiber bound for fixed `(p, q₁)`. -/
private theorem card_pq_zone2a_le {X m_r m_s : ℕ} (hX : 1 ≤ X) (hmr : 1 ≤ m_r) (hms : 1 ≤ m_s)
    {p q₁ : ℤ} (hp1 : 1 ≤ p) (hp_hi : (p : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))
    (hq_gt : 2 * (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6) < |(q₁ : ℝ)|)
    {S : Finset (ℤ × ℤ × ℤ × ℤ)} (hS_sub : S ⊆ posHessianBoxFinset X)
    (hS_r : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 →
      (m_r : ℤ) ∣ (t₁.2.2.1 - t₂.2.2.1))
    (hS_s : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 → t₁.2.2.1 = t₂.2.2.1 →
      (m_s : ℤ) ∣ (t₁.2.2.2 - t₂.2.2.2)) :
    let k : ℝ := |(q₁ : ℝ)|
    (((S.filter (fun t => t.1 = p ∧ t.2.1 = q₁)).card : ℕ) : ℝ) ≤
      ((2 * k + ((p : ℝ) * (X : ℝ)) / (4 * k ^ 4)) / (m_r : ℝ) + 1) *
        (4 * k ^ 2 / ((p : ℝ) * (m_s : ℝ)) + 1) := by
  dsimp only
  set k : ℝ := |(q₁ : ℝ)|
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  obtain ⟨hk_gt2, hhi_le, hwidth_eq, ha_hi_le, _⟩ := zone2_common_bounds hX hp1 hp_hi hq_gt
  set m_lo : ℝ := max 0 (k - (p : ℝ) / 2)
  set a_lo : ℝ := m_lo ^ 2
  set a_hi : ℝ := m_lo ^ 2 + 2 * (p : ℝ) * k + ((p : ℝ) ^ 2 * (X : ℝ)) / (4 * k ^ 4)
  set α_r : ℝ := ((q₁ : ℝ) ^ 2 - a_hi) / (p : ℝ)
  set β_r : ℝ := ((q₁ : ℝ) ^ 2 - a_lo) / (p : ℝ)
  have hdiff_r : β_r - α_r = 2 * k + ((p : ℝ) * (X : ℝ)) / (4 * k ^ 4) := by
    dsimp [α_r, β_r]
    rw [← sub_div, show ((q₁ : ℝ) ^ 2 - a_lo) - ((q₁ : ℝ) ^ 2 - a_hi) = a_hi - a_lo by ring]
    exact hwidth_eq
  have hαβ : α_r ≤ β_r := by
    have hk_pos : 0 < k := by linarith
    have : 0 ≤ β_r - α_r := by rw [hdiff_r]; positivity
    linarith
  set B_s : ℝ := 4 * k ^ 2 / ((p : ℝ) * (m_s : ℝ)) + 1
  have hk_pos : 0 < k := by linarith
  rw [← hdiff_r]
  refine card_pq_fiber_le_mul hmr hS_r hαβ (by dsimp [B_s]; positivity) ?_ ?_
  · intro t htS hp hq
    rcases t with ⟨p', q', r₁, s⟩
    dsimp only at hp hq ⊢
    cases hp; cases hq
    have hw := posHessian_real_windows hX (hS_sub htS)
    have ha_lo_le : a_lo ≤ ((hessianForm (p, q₁, r₁, s)).1 : ℝ) := hw.2.2.2.2.1
    have ha_hi_ge : ((hessianForm (p, q₁, r₁, s)).1 : ℝ) ≤ a_hi :=
      le_trans hw.2.2.2.2.2.1 hhi_le
    have ha_def : ((hessianForm (p, q₁, r₁, s)).1 : ℝ) = (q₁ : ℝ) ^ 2 - (p : ℝ) * (r₁ : ℝ) := by
      have : (hessianForm (p, q₁, r₁, s)).1 = q₁ ^ 2 - p * r₁ := rfl
      exact_mod_cast this
    rw [ha_def] at ha_lo_le ha_hi_ge
    dsimp [α_r, β_r]
    constructor
    · rw [div_le_iff₀ hp_pos, mul_comm]; linarith
    · rw [le_div_iff₀ hp_pos, mul_comm]; linarith
  · intro r₁ ⟨s₀, hs₀S⟩
    let S_s := (S.filter (fun t => t.1 = p ∧ t.2.1 = q₁ ∧ t.2.2.1 = r₁)).image (fun t => t.2.2.2)
    have hsub_s : ∀ s ∈ S_s, (p, q₁, r₁, s) ∈ posHessianBoxFinset X := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨htS, hp, hq, hr⟩ := Finset.mem_filter.mp ht
      rcases t with ⟨a₁, b₁, c₁, d₁⟩
      dsimp only at hp hq hr ⊢
      rw [← hp, ← hq, ← hr]
      exact hS_sub htS
    have hmod_s : ∀ s₁ ∈ S_s, ∀ s₂ ∈ S_s, (m_s : ℤ) ∣ (s₁ - s₂) := by
      intro s₁ h₁ s₂ h₂
      obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp h₂
      obtain ⟨ht₁S, hp₁, hq₁, hr₁⟩ := Finset.mem_filter.mp ht₁
      obtain ⟨ht₂S, hp₂, hq₂, hr₂⟩ := Finset.mem_filter.mp ht₂
      exact hS_s t₁ ht₁S t₂ ht₂S (hp₁.trans hp₂.symm) (hq₁.trans hq₂.symm) (hr₁.trans hr₂.symm)
    have hw₀ := posHessian_real_windows hX (hS_sub hs₀S)
    have ha_ge1 : (1 : ℝ) ≤ ((q₁ ^ 2 - p * r₁ : ℤ) : ℝ) := hw₀.2.2.2.1
    have ha_le_2k2 : ((q₁ ^ 2 - p * r₁ : ℤ) : ℝ) ≤ 2 * k ^ 2 :=
      le_trans (le_trans hw₀.2.2.2.2.2.1 hhi_le) ha_hi_le
    have hcs := (card_s_fiber_bounds hX hms hp1 hsub_s hmod_s).1 (by linarith)
    have h2A : 2 * ((q₁ ^ 2 - p * r₁ : ℤ) : ℝ) / ((p : ℝ) * (m_s : ℝ)) ≤
        4 * k ^ 2 / ((p : ℝ) * (m_s : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    dsimp [B_s]
    linarith

/-- Zone 2b (`2 (p X)^{1/5} < |q₁|`) fiber bound for fixed `(p, q₁)`. -/
private theorem card_pq_zone2b_le {X m_r m_s : ℕ} (hX : 1 ≤ X) (hmr : 1 ≤ m_r) (hms : 1 ≤ m_s)
    {p q₁ : ℤ} (hp1 : 1 ≤ p) (hp_hi : (p : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))
    (hq_gt5 : 2 * ((p : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 5) < |(q₁ : ℝ)|)
    {S : Finset (ℤ × ℤ × ℤ × ℤ)} (hS_sub : S ⊆ posHessianBoxFinset X)
    (hS_r : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 →
      (m_r : ℤ) ∣ (t₁.2.2.1 - t₂.2.2.1))
    (hS_s : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 → t₁.2.2.1 = t₂.2.2.1 →
      (m_s : ℤ) ∣ (t₁.2.2.2 - t₂.2.2.2)) :
    let k : ℝ := |(q₁ : ℝ)|
    (((S.filter (fun t => t.1 = p ∧ t.2.1 = q₁)).card : ℕ) : ℝ) ≤
      (3 * k / (m_r : ℝ) + 1) *
        (8 * (X : ℝ) / ((m_s : ℝ) * k ^ 3) + 2) := by
  dsimp only
  set k : ℝ := |(q₁ : ℝ)|
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hms_pos : (0 : ℝ) < (m_s : ℝ) := by positivity
  have hmr_pos : (0 : ℝ) < (m_r : ℝ) := by positivity
  -- Verify `2 p^{1/3} X^{1/6} ≤ 2 (p X)^{1/5}` from `p ≤ X^{1/4}`
  have hzone_cmp : (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6) ≤
      ((p : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 5) := by
    rw [Real.mul_rpow hp_pos.le hX_pos.le]
    have hp_part : (p : ℝ) ^ ((2 : ℝ) / 15) ≤ (X : ℝ) ^ ((1 : ℝ) / 30) := by
      calc (p : ℝ) ^ ((2 : ℝ) / 15)
          ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ ((2 : ℝ) / 15) :=
            Real.rpow_le_rpow hp_pos.le hp_hi (by norm_num)
        _ = (X : ℝ) ^ ((1 : ℝ) / 30) := by
            rw [← Real.rpow_mul hX_pos.le]; norm_num
    calc (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6)
        = (p : ℝ) ^ ((1 : ℝ) / 5) * (p : ℝ) ^ ((2 : ℝ) / 15) * (X : ℝ) ^ ((1 : ℝ) / 6) := by
          rw [← Real.rpow_add hp_pos]; norm_num
      _ ≤ (p : ℝ) ^ ((1 : ℝ) / 5) * (X : ℝ) ^ ((1 : ℝ) / 30) * (X : ℝ) ^ ((1 : ℝ) / 6) := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_left hp_part (by positivity)
          · positivity
      _ = (p : ℝ) ^ ((1 : ℝ) / 5) * (X : ℝ) ^ ((1 : ℝ) / 5) := by
          rw [mul_assoc, ← Real.rpow_add hX_pos]; norm_num
  have hq_gt : 2 * (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6) < k := by
    have : 2 * (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6) ≤
        2 * ((p : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 5) := by linarith
    linarith
  obtain ⟨hk_gt2, hhi_le, hwidth_eq, _, ha_lo_ge⟩ := zone2_common_bounds hX hp1 hp_hi hq_gt
  have hk_pos : 0 < k := by linarith
  -- `2 k + (p X) / (4 k^4) ≤ 3 k`
  have hpX_le_k5 : (p : ℝ) * (X : ℝ) ≤ k ^ 5 := by
    have h1 : (((p : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 5)) ^ 5 ≤ k ^ 5 := by
      apply pow_le_pow_left₀ (by positivity)
      have hnn : 0 ≤ ((p : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 5) := by positivity
      linarith
    rw [rpow_fifth_eq_self (by positivity)] at h1
    exact h1
  have hwidth_le_3k : 2 * k + ((p : ℝ) * (X : ℝ)) / (4 * k ^ 4) ≤ 3 * k := by
    have hdiv : ((p : ℝ) * (X : ℝ)) / (4 * k ^ 4) ≤ k := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : k * (4 * k ^ 4) = 4 * k ^ 5 := by ring
      have hk5_pos : 0 ≤ k ^ 5 := by positivity
      linarith
    linarith
  set m_lo : ℝ := max 0 (k - (p : ℝ) / 2)
  set a_lo : ℝ := m_lo ^ 2
  set a_hi : ℝ := m_lo ^ 2 + 2 * (p : ℝ) * k + ((p : ℝ) ^ 2 * (X : ℝ)) / (4 * k ^ 4)
  set α_r : ℝ := ((q₁ : ℝ) ^ 2 - a_hi) / (p : ℝ)
  set β_r : ℝ := ((q₁ : ℝ) ^ 2 - a_lo) / (p : ℝ)
  have hdiff_r : β_r - α_r = 2 * k + ((p : ℝ) * (X : ℝ)) / (4 * k ^ 4) := by
    dsimp [α_r, β_r]
    rw [← sub_div, show ((q₁ : ℝ) ^ 2 - a_lo) - ((q₁ : ℝ) ^ 2 - a_hi) = a_hi - a_lo by ring]
    exact hwidth_eq
  have hαβ : α_r ≤ β_r := by
    have : 0 ≤ β_r - α_r := by rw [hdiff_r]; positivity
    linarith
  set B_s : ℝ := 8 * (X : ℝ) / ((m_s : ℝ) * k ^ 3) + 2
  have hcard1 : (((S.filter (fun t => t.1 = p ∧ t.2.1 = q₁)).card : ℕ) : ℝ) ≤
      ((β_r - α_r) / (m_r : ℝ) + 1) * B_s := by
    refine card_pq_fiber_le_mul hmr hS_r hαβ (by dsimp [B_s]; positivity) ?_ ?_
    · intro t htS hp hq
      rcases t with ⟨p', q', r₁, s⟩
      dsimp only at hp hq ⊢
      cases hp; cases hq
      have hw := posHessian_real_windows hX (hS_sub htS)
      have ha_lo_le : a_lo ≤ ((hessianForm (p, q₁, r₁, s)).1 : ℝ) := hw.2.2.2.2.1
      have ha_hi_ge : ((hessianForm (p, q₁, r₁, s)).1 : ℝ) ≤ a_hi :=
        le_trans hw.2.2.2.2.2.1 hhi_le
      have ha_def : ((hessianForm (p, q₁, r₁, s)).1 : ℝ) = (q₁ : ℝ) ^ 2 - (p : ℝ) * (r₁ : ℝ) := by
        have : (hessianForm (p, q₁, r₁, s)).1 = q₁ ^ 2 - p * r₁ := rfl
        exact_mod_cast this
      rw [ha_def] at ha_lo_le ha_hi_ge
      dsimp [α_r, β_r]
      constructor
      · rw [div_le_iff₀ hp_pos, mul_comm]; linarith
      · rw [le_div_iff₀ hp_pos, mul_comm]; linarith
    · intro r₁ ⟨s₀, hs₀S⟩
      let S_s := (S.filter (fun t => t.1 = p ∧ t.2.1 = q₁ ∧ t.2.2.1 = r₁)).image (fun t => t.2.2.2)
      have hsub_s : ∀ s ∈ S_s, (p, q₁, r₁, s) ∈ posHessianBoxFinset X := by
        intro s hs
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨htS, hp, hq, hr⟩ := Finset.mem_filter.mp ht
        rcases t with ⟨a₁, b₁, c₁, d₁⟩
        dsimp only at hp hq hr ⊢
        rw [← hp, ← hq, ← hr]
        exact hS_sub htS
      have hmod_s : ∀ s₁ ∈ S_s, ∀ s₂ ∈ S_s, (m_s : ℤ) ∣ (s₁ - s₂) := by
        intro s₁ h₁ s₂ h₂
        obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp h₂
        obtain ⟨ht₁S, hp₁, hq₁, hr₁⟩ := Finset.mem_filter.mp ht₁
        obtain ⟨ht₂S, hp₂, hq₂, hr₂⟩ := Finset.mem_filter.mp ht₂
        exact hS_s t₁ ht₁S t₂ ht₂S (hp₁.trans hp₂.symm) (hq₁.trans hq₂.symm) (hr₁.trans hr₂.symm)
      set aR : ℝ := ((q₁ ^ 2 - p * r₁ : ℤ) : ℝ)
      have hw₀ := posHessian_real_windows hX (hS_sub hs₀S)
      have ha_ge1 : 1 ≤ aR := hw₀.2.2.2.1
      have ha_ge_k2 : k ^ 2 / 4 ≤ aR := le_trans ha_lo_ge hw₀.2.2.2.2.1
      have hcs := (card_s_fiber_bounds hX hms hp1 hsub_s hmod_s).2 ha_ge1
      have ha32_ge : k ^ 3 / 8 ≤ aR ^ ((3 : ℝ) / 2) := by
        calc k ^ 3 / 8 = ((k / 2) ^ 2) ^ ((3 : ℝ) / 2) := by
              rw [← Real.rpow_natCast (k / 2) 2, ← Real.rpow_mul (by positivity)]
              norm_num
              ring
          _ ≤ aR ^ ((3 : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) (by linarith [show (k / 2) ^ 2 = k ^ 2 / 4 by ring])
                (by norm_num)
      have hdiv_s : (X : ℝ) / ((m_s : ℝ) * aR ^ ((3 : ℝ) / 2)) ≤
          8 * (X : ℝ) / ((m_s : ℝ) * k ^ 3) := by
        have h1 : (X : ℝ) / ((m_s : ℝ) * aR ^ ((3 : ℝ) / 2)) ≤
            (X : ℝ) / ((m_s : ℝ) * (k ^ 3 / 8)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left ha32_ge hms_pos.le)
        have h2 : (X : ℝ) / ((m_s : ℝ) * (k ^ 3 / 8)) = 8 * (X : ℝ) / ((m_s : ℝ) * k ^ 3) := by
          field_simp [hms_pos.ne', hk_pos.ne']
        linarith
      dsimp [B_s]
      linarith
  have hr_le : (β_r - α_r) / (m_r : ℝ) + 1 ≤ 3 * k / (m_r : ℝ) + 1 := by
    rw [hdiff_r]
    have := div_le_div_of_nonneg_right hwidth_le_3k hmr_pos.le
    linarith
  exact le_trans hcard1 (mul_le_mul_of_nonneg_right hr_le (by dsimp [B_s]; positivity))

/-! ### Summing over `q₁` at fixed `p` and master `(d, m_r, m_s)` sum over `p` -/

private theorem sum_abs_band_le {Q₃ A B : ℕ} (hA : 1 ≤ A) {f : ℤ → ℝ} {g : ℝ → ℝ}
    (hg_nn : ∀ k ∈ Finset.Icc A B, 0 ≤ g (k : ℝ))
    (hfg : ∀ q ∈ Finset.Icc (-(Q₃ : ℤ)) (Q₃ : ℤ),
      (A : ℤ) ≤ |q| → |q| ≤ (B : ℤ) → f q ≤ g |(q : ℝ)|) :
    (∑ q ∈ (Finset.Icc (-(Q₃ : ℤ)) (Q₃ : ℤ)).filter (fun q => (A : ℤ) ≤ |q| ∧ |q| ≤ (B : ℤ)),
      f q) ≤ 2 * ∑ k ∈ Finset.Icc A B, g (k : ℝ) := by
  let S_band := (Finset.Icc (-(Q₃ : ℤ)) (Q₃ : ℤ)).filter (fun q => (A : ℤ) ≤ |q| ∧ |q| ≤ (B : ℤ))
  let I_pos := (Finset.Icc A B).image (fun k : ℕ => (k : ℤ))
  let I_neg := (Finset.Icc A B).image (fun k : ℕ => -(k : ℤ))
  have hsub : S_band ⊆ I_pos ∪ I_neg := by
    intro q hq
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hq
    rw [Finset.mem_union]
    by_cases hq0 : 0 ≤ q
    · left
      rw [abs_of_nonneg hq0] at hlo hhi
      refine Finset.mem_image.mpr ⟨q.toNat, ?_, Int.toNat_of_nonneg hq0⟩
      rw [Finset.mem_Icc]; omega
    · right
      push Not at hq0
      have hneg0 : 0 ≤ -q := by omega
      rw [abs_of_neg hq0] at hlo hhi
      refine Finset.mem_image.mpr ⟨(-q).toNat, ?_, ?_⟩
      · rw [Finset.mem_Icc]; omega
      · have h1 : ((-q).toNat : ℤ) = -q := Int.toNat_of_nonneg hneg0
        omega
  have hg_band_nn : ∀ q ∈ I_pos ∪ I_neg, 0 ≤ g |(q : ℝ)| := by
    intro q hq
    rcases Finset.mem_union.mp hq with hp | hn
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
      have habs : |((k : ℤ) : ℝ)| = (k : ℝ) := by
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
      rw [habs]
      exact hg_nn k hk
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
      have habs : |(Int.cast (-(k : ℤ)) : ℝ)| = (k : ℝ) := by
        push_cast; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
      rw [habs]
      exact hg_nn k hk
  calc (∑ q ∈ S_band, f q)
      ≤ ∑ q ∈ S_band, g |(q : ℝ)| := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hq_Icc, hlo, hhi⟩ := Finset.mem_filter.mp hq
        exact hfg q hq_Icc hlo hhi
    _ ≤ ∑ q ∈ I_pos ∪ I_neg, g |(q : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => hg_band_nn q hq)
    _ ≤ (∑ q ∈ I_pos, g |(q : ℝ)|) + (∑ q ∈ I_neg, g |(q : ℝ)|) := by
        have hdisj : Disjoint I_pos I_neg := by
          rw [Finset.disjoint_left]
          intro q hp hn
          obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨k₂, hk₂, h2⟩ := Finset.mem_image.mp hn
          have hk1_ge : 1 ≤ k₁ := le_trans hA (Finset.mem_Icc.mp hk₁).1
          omega
        rw [Finset.sum_union hdisj]
    _ = 2 * ∑ k ∈ Finset.Icc A B, g (k : ℝ) := by
        have hinj_pos : Set.InjOn (fun k : ℕ => (k : ℤ)) (Finset.Icc A B : Set ℕ) :=
          fun _ _ _ _ h => Int.ofNat.inj h
        have hinj_neg : Set.InjOn (fun k : ℕ => -(k : ℤ)) (Finset.Icc A B : Set ℕ) :=
          fun _ _ _ _ h => Int.ofNat.inj (neg_inj.mp h)
        rw [Finset.sum_image hinj_pos, Finset.sum_image hinj_neg]
        have h1 : (∑ k ∈ Finset.Icc A B, g |((k : ℤ) : ℝ)|) =
            ∑ k ∈ Finset.Icc A B, g (k : ℝ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
        have h2 : (∑ k ∈ Finset.Icc A B, g |(Int.cast (-(k : ℤ)) : ℝ)|) =
            ∑ k ∈ Finset.Icc A B, g (k : ℝ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          push_cast; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
        rw [h1, h2]
        ring

private theorem combine_three_zones_ineq {z1 z2a z2b T₁ T₂ U₁ U₂ B₃ mr ms : ℝ}
    (hT₁ : 0 ≤ T₁ / (mr * ms)) (hT₂ : 0 ≤ T₂ / (mr * ms))
    (hU₁r : 0 ≤ U₁ / mr) (hU₁s : 0 ≤ U₁ / ms)
    (hU₂r : 0 ≤ U₂ / mr) (hU₂s : 0 ≤ U₂ / ms) (hB₃ : 0 ≤ B₃)
    (h1 : z1 ≤ 640 * T₁ / (mr * ms) + 40 * U₁ / mr + 80 * U₁ / ms + 5 * B₃)
    (h2 : z2a ≤ (256 * T₂ + 2 * T₁) / (mr * ms) + 17 * U₁ / mr + 64 * U₂ / ms + 4 * B₃)
    (h3 : z2b ≤ 48 * T₂ / (mr * ms) + 48 * U₁ / mr + 16 * U₂ / ms + 8 * B₃) :
    z1 + z2a + z2b ≤
      700 * (T₁ + T₂) / (mr * ms) + 110 * (U₁ + U₂) * (1 / mr + 1 / ms) + 20 * B₃ := by
  have e1 : 640 * T₁ / (mr * ms) = 640 * (T₁ / (mr * ms)) := by ring
  have e2 : (256 * T₂ + 2 * T₁) / (mr * ms) =
      256 * (T₂ / (mr * ms)) + 2 * (T₁ / (mr * ms)) := by ring
  have e3 : 48 * T₂ / (mr * ms) = 48 * (T₂ / (mr * ms)) := by ring
  have e4 : 40 * U₁ / mr = 40 * (U₁ / mr) := by ring
  have e5 : 80 * U₁ / ms = 80 * (U₁ / ms) := by ring
  have e6 : 17 * U₁ / mr = 17 * (U₁ / mr) := by ring
  have e7 : 64 * U₂ / ms = 64 * (U₂ / ms) := by ring
  have e8 : 48 * U₁ / mr = 48 * (U₁ / mr) := by ring
  have e9 : 16 * U₂ / ms = 16 * (U₂ / ms) := by ring
  have e10 : 700 * (T₁ + T₂) / (mr * ms) =
      700 * (T₁ / (mr * ms)) + 700 * (T₂ / (mr * ms)) := by ring
  have e11 : 110 * (U₁ + U₂) * (1 / mr + 1 / ms) =
      110 * (U₁ / mr) + 110 * (U₁ / ms) + 110 * (U₂ / mr) + 110 * (U₂ / ms) := by ring
  linarith

/-- Unified fixed-`p` three-zone bound on `S.filter (fun t => t.1 = p)` for any `1 ≤ p ≤ X^{1/4}`
and moduli `m_r, m_s ≥ 1`. -/
theorem card_fiber_fixed_p_le {X m_r m_s : ℕ} (hX : 1 ≤ X) (hmr : 1 ≤ m_r) (hms : 1 ≤ m_s)
    {p : ℤ} (hp1 : 1 ≤ p) (hp_hi : (p : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))
    {S : Finset (ℤ × ℤ × ℤ × ℤ)} (hS_sub : S ⊆ posHessianBoxFinset X)
    (hS_r : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 →
      (m_r : ℤ) ∣ (t₁.2.2.1 - t₂.2.2.1))
    (hS_s : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 → t₁.2.2.1 = t₂.2.2.1 →
      (m_s : ℤ) ∣ (t₁.2.2.2 - t₂.2.2.2)) :
    (((S.filter (fun t => t.1 = p)).card : ℕ) : ℝ) ≤
      700 * ((p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) +
             (p : ℝ) ^ (-(1 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5)) / ((m_r : ℝ) * (m_s : ℝ)) +
      110 * ((X : ℝ) ^ ((1 : ℝ) / 2) + (p : ℝ) ^ (-(2 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5)) *
            (1 / (m_r : ℝ) + 1 / (m_s : ℝ)) +
      20 * (X : ℝ) ^ ((1 : ℝ) / 4) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hmr_pos : (0 : ℝ) < (m_r : ℝ) := by positivity
  have hms_pos : (0 : ℝ) < (m_s : ℝ) := by positivity
  set B₁ : ℝ := (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6)
  set B₂ : ℝ := ((p : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 5)
  set B₃ : ℝ := (X : ℝ) ^ ((1 : ℝ) / 4)
  have hB₁_ge1 : 1 ≤ B₁ := by
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hp_ge1 (by norm_num)
    have h2 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 6) := Real.one_le_rpow hX_ge1 (by norm_num)
    dsimp [B₁]
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6) :=
          mul_le_mul h1 h2 zero_le_one (by positivity)
  have hB₂_ge1 : 1 ≤ B₂ := by
    dsimp [B₂]
    exact Real.one_le_rpow (by nlinarith) (by norm_num)
  have hB₃_ge1 : 1 ≤ B₃ := Real.one_le_rpow hX_ge1 (by norm_num)
  let Q₁ : ℕ := Nat.floor (2 * B₁)
  let Q₂ : ℕ := Nat.floor (2 * B₂)
  let Q₃ : ℕ := Nat.floor (2 * B₃)
  have hQ₁_ge : B₁ ≤ (Q₁ : ℝ) := floor_two_mul_ge hB₁_ge1
  have hQ₂_ge : B₂ ≤ (Q₂ : ℝ) := floor_two_mul_ge hB₂_ge1
  have hQ₁_pos : 1 ≤ Q₁ := by
    have : (1 : ℝ) ≤ (Q₁ : ℝ) := le_trans hB₁_ge1 hQ₁_ge
    exact_mod_cast this
  have hQ₂_pos : 1 ≤ Q₂ := by
    have : (1 : ℝ) ≤ (Q₂ : ℝ) := le_trans hB₂_ge1 hQ₂_ge
    exact_mod_cast this
  have hQ₁_le : (Q₁ : ℝ) ≤ 2 * B₁ := Nat.floor_le (by positivity)
  have hQ₂_le : (Q₂ : ℝ) ≤ 2 * B₂ := Nat.floor_le (by positivity)
  have hQ₃_le : (Q₃ : ℝ) ≤ 2 * B₃ := Nat.floor_le (by positivity)
  -- Partition `S_p := S.filter (fun t => t.1 = p)` by `q₁ ∈ Finset.Icc (-Q₃) Q₃`
  let S_p := S.filter (fun t => t.1 = p)
  let f_q : ℤ → ℝ := fun q₁ => (((S.filter (fun t => t.1 = p ∧ t.2.1 = q₁)).card : ℕ) : ℝ)
  have hSp_le_Icc : (S_p.card : ℝ) ≤ ∑ q₁ ∈ Finset.Icc (-(Q₃ : ℤ)) (Q₃ : ℤ), f_q q₁ := by
    have hcard_img : S_p.card =
        ∑ q₁ ∈ S_p.image (fun t => t.2.1), (S_p.filter (fun t => t.2.1 = q₁)).card :=
      Finset.card_eq_sum_card_image (fun t => t.2.1) S_p
    have himg_sub : S_p.image (fun t => t.2.1) ⊆ Finset.Icc (-(Q₃ : ℤ)) (Q₃ : ℤ) := by
      intro q₁ hq₁
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq₁
      obtain ⟨htS, _⟩ := Finset.mem_filter.mp ht
      rcases t with ⟨p', q', r', s'⟩
      have hw := posHessian_real_windows hX (hS_sub htS)
      have hq_abs_R : |(q' : ℝ)| ≤ 2 * B₃ := hw.2.2.1
      have hlt_Q₃ : 2 * B₃ < (Q₃ : ℝ) + 1 := Nat.lt_floor_add_one (2 * B₃)
      have hq_bounds_R := abs_le.mp hq_abs_R
      have hq_hi_R : (q' : ℝ) < (((Q₃ : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
      have hq_lo_R : (-((Q₃ : ℤ) + 1) : ℝ) < (q' : ℝ) := by push_cast; linarith
      have hq_hi_Z : q' < (Q₃ : ℤ) + 1 := by exact_mod_cast hq_hi_R
      have hq_lo_Z : -((Q₃ : ℤ) + 1) < q' := by exact_mod_cast hq_lo_R
      dsimp only
      rw [Finset.mem_Icc]
      omega
    rw [hcard_img, Nat.cast_sum]
    calc (∑ q₁ ∈ S_p.image (fun t => t.2.1), ((S_p.filter (fun t => t.2.1 = q₁)).card : ℝ))
        = ∑ q₁ ∈ S_p.image (fun t => t.2.1), f_q q₁ := by
          refine Finset.sum_congr rfl fun q₁ _ => ?_
          dsimp [f_q, S_p]
          congr 2
          ext t; simp only [Finset.mem_filter, and_assoc]
      _ ≤ ∑ q₁ ∈ Finset.Icc (-(Q₃ : ℤ)) (Q₃ : ℤ), f_q q₁ :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => Nat.cast_nonneg _)
  -- Split `Finset.Icc (-Q₃) Q₃` into Zone 1 (`|q| ≤ Q₁`), Zone 2a (`Q₁ < |q| ≤ Q₂`), Zone 2b (`Q₂ < |q| ≤ Q₃`)
  let I_all := Finset.Icc (-(Q₃ : ℤ)) (Q₃ : ℤ)
  let Z₁ := I_all.filter (fun q => |q| ≤ (Q₁ : ℤ))
  let Z₂a := I_all.filter (fun q => ((Q₁ + 1 : ℕ) : ℤ) ≤ |q| ∧ |q| ≤ (Q₂ : ℤ))
  let Z₂b := I_all.filter (fun q => ((Q₂ + 1 : ℕ) : ℤ) ≤ |q| ∧ |q| ≤ (Q₃ : ℤ))
  have hcover : I_all ⊆ Z₁ ∪ (Z₂a ∪ Z₂b) := by
    intro q hq
    have hq_bounds := Finset.mem_Icc.mp hq
    have habs_Q₃ : |q| ≤ (Q₃ : ℤ) := abs_le.mpr hq_bounds
    simp only [Z₁, Z₂a, Z₂b, Finset.mem_union, Finset.mem_filter]
    push_cast
    by_cases h1 : |q| ≤ (Q₁ : ℤ)
    · exact Or.inl ⟨hq, h1⟩
    · right
      by_cases h2 : |q| ≤ (Q₂ : ℤ)
      · exact Or.inl ⟨hq, by omega, h2⟩
      · exact Or.inr ⟨hq, by omega, habs_Q₃⟩
  have hsum_split : (∑ q₁ ∈ I_all, f_q q₁) ≤
      (∑ q₁ ∈ Z₁, f_q q₁) + (∑ q₁ ∈ Z₂a, f_q q₁) + (∑ q₁ ∈ Z₂b, f_q q₁) := by
    have h1 : (∑ q₁ ∈ I_all, f_q q₁) ≤ ∑ q₁ ∈ Z₁ ∪ (Z₂a ∪ Z₂b), f_q q₁ :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => Nat.cast_nonneg _)
    have hdisj2 : Disjoint Z₂a Z₂b := by
      rw [Finset.disjoint_left]
      intro q ha hb
      have h_a := (Finset.mem_filter.mp ha).2
      have h_b := (Finset.mem_filter.mp hb).2
      omega
    have hdisj1 : Disjoint Z₁ (Z₂a ∪ Z₂b) := by
      rw [Finset.disjoint_left]
      intro q h1 h23
      have h_1 := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h23 with ha | hb
      · have h_a := (Finset.mem_filter.mp ha).2; omega
      · have h_b := (Finset.mem_filter.mp hb).2
        have : Q₁ < Q₂ + 1 := by
          -- Even if `Q₂ < Q₁`, wait: `Z₂a` and `Z₂b` might overlap with `Z₁` ONLY if `Q₂ + 1 ≤ Q₁`!
          -- Wait: `B₁ ≤ B₂` (`hzone_cmp`), so `2 * B₁ ≤ 2 * B₂`, so `Q₁ ≤ Q₂` ALWAYS!
          have hB12 : B₁ ≤ B₂ := by
            dsimp [B₁, B₂]
            rw [Real.mul_rpow hp_pos.le hX_pos.le]
            have hp_part : (p : ℝ) ^ ((2 : ℝ) / 15) ≤ (X : ℝ) ^ ((1 : ℝ) / 30) := by
              calc (p : ℝ) ^ ((2 : ℝ) / 15)
                  ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ ((2 : ℝ) / 15) :=
                    Real.rpow_le_rpow hp_pos.le hp_hi (by norm_num)
                _ = (X : ℝ) ^ ((1 : ℝ) / 30) := by
                    rw [← Real.rpow_mul hX_pos.le]; norm_num
            calc (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6)
                = (p : ℝ) ^ ((1 : ℝ) / 5) * (p : ℝ) ^ ((2 : ℝ) / 15) * (X : ℝ) ^ ((1 : ℝ) / 6) := by
                  rw [← Real.rpow_add hp_pos]; norm_num
              _ ≤ (p : ℝ) ^ ((1 : ℝ) / 5) * (X : ℝ) ^ ((1 : ℝ) / 30) * (X : ℝ) ^ ((1 : ℝ) / 6) := by
                  apply mul_le_mul_of_nonneg_right
                  · exact mul_le_mul_of_nonneg_left hp_part (by positivity)
                  · positivity
              _ = (p : ℝ) ^ ((1 : ℝ) / 5) * (X : ℝ) ^ ((1 : ℝ) / 5) := by
                  rw [mul_assoc, ← Real.rpow_add hX_pos]; norm_num
          have hQ12 : Q₁ ≤ Q₂ := Nat.floor_mono (by linarith)
          omega
        omega
    rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2] at h1
    linarith
  -- Bound Zone 1 sum
  have hZ₁_le : (∑ q₁ ∈ Z₁, f_q q₁) ≤
      640 * (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) / ((m_r : ℝ) * (m_s : ℝ)) +
      40 * (X : ℝ) ^ ((1 : ℝ) / 2) / (m_r : ℝ) +
      80 * (X : ℝ) ^ ((1 : ℝ) / 2) / (m_s : ℝ) +
      5 * B₃ := by
    have hZ₁_sub : Z₁ ⊆ Finset.Icc (-(Q₁ : ℤ)) (Q₁ : ℤ) := by
      intro q hq
      exact Finset.mem_Icc.mpr (abs_le.mp (Finset.mem_filter.mp hq).2)
    have hcard_Z₁ : (Z₁.card : ℝ) ≤ 5 * B₁ := by
      have hc : Z₁.card ≤ (Finset.Icc (-(Q₁ : ℤ)) (Q₁ : ℤ)).card := Finset.card_le_card hZ₁_sub
      have hIcc : (Finset.Icc (-(Q₁ : ℤ)) (Q₁ : ℤ)).card = 2 * Q₁ + 1 := by
        rw [Int.card_Icc]; omega
      have hcR : (Z₁.card : ℝ) ≤ 2 * (Q₁ : ℝ) + 1 := by
        rw [hIcc] at hc; exact_mod_cast hc
      linarith
    set c_z1 : ℝ := (8 * (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3) / (m_r : ℝ) + 1) *
        (16 * (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3) / (m_s : ℝ) + 1)
    have hsum1 : (∑ q₁ ∈ Z₁, f_q q₁) ≤ (Z₁.card : ℝ) * c_z1 := by
      calc (∑ q₁ ∈ Z₁, f_q q₁) ≤ ∑ _q₁ ∈ Z₁, c_z1 := by
            refine Finset.sum_le_sum fun q₁ hq₁ => ?_
            have hq_le : |(q₁ : ℝ)| ≤ 2 * (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6) := by
              have hZ : |q₁| ≤ (Q₁ : ℤ) := (Finset.mem_filter.mp hq₁).2
              have hR : |(q₁ : ℝ)| ≤ (Q₁ : ℝ) := by exact_mod_cast hZ
              have h2B : 2 * B₁ = 2 * (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6) := by
                dsimp [B₁]; ring
              linarith
            exact card_pq_zone1_le hX hmr hms hp1 hq_le hS_sub hS_r hS_s
        _ = (Z₁.card : ℝ) * c_z1 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmul_c : (Z₁.card : ℝ) * c_z1 ≤ (5 * B₁) * c_z1 :=
      mul_le_mul_of_nonneg_right hcard_Z₁ (by dsimp [c_z1]; positivity)
    -- Simplify `B₁ * p^{-1/3} * X^{1/3} = X^{1/2}` and `B₁ * p^{-2/3} * X^{2/3} = p^{-1/3} * X^{5/6}`
    have hBp1 : B₁ * ((p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3)) =
        (X : ℝ) ^ ((1 : ℝ) / 2) := by
      dsimp [B₁]
      have hp_cancel : (p : ℝ) ^ ((1 : ℝ) / 3) * (p : ℝ) ^ (-(1 : ℝ) / 3) = 1 := by
        rw [← Real.rpow_add hp_pos]; norm_num
      have hX_add : (X : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((1 : ℝ) / 3) = (X : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      calc (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6) *
            ((p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3))
          = ((p : ℝ) ^ ((1 : ℝ) / 3) * (p : ℝ) ^ (-(1 : ℝ) / 3)) *
            ((X : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [hp_cancel, hX_add, one_mul]
    have hBp2 : B₁ * ((p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3)) *
        ((p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3)) =
        (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) := by
      rw [hBp1]
      have hX_add : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 3) = (X : ℝ) ^ ((5 : ℝ) / 6) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      calc (X : ℝ) ^ ((1 : ℝ) / 2) * ((p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3))
          = (p : ℝ) ^ (-(1 : ℝ) / 3) * ((X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ = (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) := by rw [hX_add]
    have hB₁_le_B₃ : B₁ ≤ B₃ := by
      dsimp [B₁, B₃]
      calc (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6)
          ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp_pos.le hp_hi (by norm_num))
              (by positivity)
        _ = (X : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos]; norm_num
    have hexp_c : (5 * B₁) * c_z1 =
        640 * (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) / ((m_r : ℝ) * (m_s : ℝ)) +
        40 * (X : ℝ) ^ ((1 : ℝ) / 2) / (m_r : ℝ) +
        80 * (X : ℝ) ^ ((1 : ℝ) / 2) / (m_s : ℝ) +
        5 * B₁ := by
      dsimp [c_z1]
      set u := (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3)
      have h1 : B₁ * u = (X : ℝ) ^ ((1 : ℝ) / 2) := hBp1
      have h2 : B₁ * u * u = (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) := hBp2
      calc (5 * B₁) * ((8 * (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3) / (m_r : ℝ) + 1) *
            (16 * (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3) / (m_s : ℝ) + 1))
          = (5 * B₁) * ((8 * u / (m_r : ℝ) + 1) * (16 * u / (m_s : ℝ) + 1)) := by
            dsimp [u]; ring_nf
        _ = 640 * (B₁ * u * u) / ((m_r : ℝ) * (m_s : ℝ)) +
            40 * (B₁ * u) / (m_r : ℝ) + 80 * (B₁ * u) / (m_s : ℝ) + 5 * B₁ := by
            field_simp [hmr_pos.ne', hms_pos.ne']; ring
        _ = 640 * (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) / ((m_r : ℝ) * (m_s : ℝ)) +
            40 * (X : ℝ) ^ ((1 : ℝ) / 2) / (m_r : ℝ) +
            80 * (X : ℝ) ^ ((1 : ℝ) / 2) / (m_s : ℝ) +
            5 * B₁ := by rw [h2, h1]; ring
    linarith
  -- Bound Zone 2a sum
  have hZ₂a_le : (∑ q₁ ∈ Z₂a, f_q q₁) ≤
      (256 * (p : ℝ) ^ (-(1 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5) +
         2 * (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6)) / ((m_r : ℝ) * (m_s : ℝ)) +
      17 * (X : ℝ) ^ ((1 : ℝ) / 2) / (m_r : ℝ) +
      64 * (p : ℝ) ^ (-(2 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5) / (m_s : ℝ) +
      4 * B₃ := by
    let g₂a : ℝ → ℝ := fun k =>
      ((2 * k + ((p : ℝ) * (X : ℝ)) / (4 * k ^ 4)) / (m_r : ℝ) + 1) *
        (4 * k ^ 2 / ((p : ℝ) * (m_s : ℝ)) + 1)
    have hband := sum_abs_band_le (Q₃ := Q₃) (A := Q₁ + 1) (B := Q₂) (by omega)
      (f := f_q) (g := g₂a)
      (fun k hk => by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by
          have : 1 ≤ k := le_trans (by omega : 1 ≤ Q₁ + 1) (Finset.mem_Icc.mp hk).1
          positivity
        dsimp [g₂a]; positivity)
      (fun q hq hlo hhi => by
        have hgt_B₁ : 2 * (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6) < |(q : ℝ)| := by
          have hlt := Nat.lt_floor_add_one (2 * B₁)
          have hlo_R : ((Q₁ + 1 : ℕ) : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast hlo
          have h2B : 2 * B₁ = 2 * (p : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 6) := by
            dsimp [B₁]; ring
          push_cast at hlo_R
          linarith
        exact card_pq_zone2a_le hX hmr hms hp1 hp_hi hgt_B₁ hS_sub hS_r hS_s)
    -- Expand `g₂a (k : ℝ)` for `k ∈ Icc (Q₁ + 1) Q₂`
    have hg_expand : ∀ k ∈ Finset.Icc (Q₁ + 1) Q₂,
        2 * g₂a (k : ℝ) =
          (16 / (p : ℝ)) / ((m_r : ℝ) * (m_s : ℝ)) * (k : ℝ) ^ 3 +
          (2 * (X : ℝ)) / ((m_r : ℝ) * (m_s : ℝ)) * ((1 : ℝ) / (k : ℝ) ^ 2) +
          (4 / (m_r : ℝ)) * (k : ℝ) +
          (((p : ℝ) * (X : ℝ)) / (2 * (m_r : ℝ))) * ((1 : ℝ) / (k : ℝ) ^ 4) +
          (8 / ((p : ℝ) * (m_s : ℝ))) * (k : ℝ) ^ 2 + 2 := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        have : 1 ≤ k := le_trans (by omega : 1 ≤ Q₁ + 1) (Finset.mem_Icc.mp hk).1
        positivity
      dsimp [g₂a]
      field_simp [hmr_pos.ne', hms_pos.ne', hp_pos.ne', hk_pos.ne']
      ring
    have h2sum : 2 * (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, g₂a (k : ℝ)) =
        ((16 / (p : ℝ)) / ((m_r : ℝ) * (m_s : ℝ))) * (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (k : ℝ) ^ 3) +
        ((2 * (X : ℝ)) / ((m_r : ℝ) * (m_s : ℝ))) * (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (1 : ℝ) / (k : ℝ) ^ 2) +
        (4 / (m_r : ℝ)) * (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (k : ℝ)) +
        (((p : ℝ) * (X : ℝ)) / (2 * (m_r : ℝ))) * (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (1 : ℝ) / (k : ℝ) ^ 4) +
        (8 / ((p : ℝ) * (m_s : ℝ))) * (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (k : ℝ) ^ 2) +
        (∑ _k ∈ Finset.Icc (Q₁ + 1) Q₂, (2 : ℝ)) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl hg_expand]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    -- Bound each of the 6 elementary sums
    have hB₂_5 : B₂ ^ 5 = (p : ℝ) * (X : ℝ) := rpow_fifth_eq_self (by positivity)
    have hs1 : ((16 / (p : ℝ)) / ((m_r : ℝ) * (m_s : ℝ))) *
        (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (k : ℝ) ^ 3) ≤
        256 * (p : ℝ) ^ (-(1 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5) / ((m_r : ℝ) * (m_s : ℝ)) := by
      have hpow : (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (k : ℝ) ^ 3) ≤ 16 * B₂ ^ 4 := by
        calc (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (k : ℝ) ^ 3)
            ≤ (Q₂ : ℝ) ^ 4 := sum_Icc_pow_le (d := 3) (by omega)
          _ ≤ (2 * B₂) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ₂_le 4
          _ = 16 * B₂ ^ 4 := by ring
      have hB₂4_div_p : B₂ ^ 4 / (p : ℝ) =
          (p : ℝ) ^ (-(1 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5) := by
        dsimp [B₂]
        rw [Real.mul_rpow hp_pos.le hX_pos.le, mul_pow,
          ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hX_pos.le]
        have hp_sub : (p : ℝ) ^ ((4 : ℝ) / 5) / (p : ℝ) = (p : ℝ) ^ (-(1 : ℝ) / 5) := by
          conv_lhs => rhs; rw [← Real.rpow_one (p : ℝ)]
          rw [← Real.rpow_sub hp_pos]; norm_num
        calc (p : ℝ) ^ ((1 : ℝ) / 5 * (4 : ℕ)) * (X : ℝ) ^ ((1 : ℝ) / 5 * (4 : ℕ)) / (p : ℝ)
            = ((p : ℝ) ^ ((4 : ℝ) / 5) / (p : ℝ)) * (X : ℝ) ^ ((4 : ℝ) / 5) := by
              norm_num; ring
          _ = (p : ℝ) ^ (-(1 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5) := by rw [hp_sub]
      calc ((16 / (p : ℝ)) / ((m_r : ℝ) * (m_s : ℝ))) * (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (k : ℝ) ^ 3)
          ≤ ((16 / (p : ℝ)) / ((m_r : ℝ) * (m_s : ℝ))) * (16 * B₂ ^ 4) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = 256 * (B₂ ^ 4 / (p : ℝ)) / ((m_r : ℝ) * (m_s : ℝ)) := by ring
        _ = 256 * (p : ℝ) ^ (-(1 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5) / ((m_r : ℝ) * (m_s : ℝ)) := by
            rw [hB₂4_div_p]; ring
    have hs2 : ((2 * (X : ℝ)) / ((m_r : ℝ) * (m_s : ℝ))) *
        (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (1 : ℝ) / (k : ℝ) ^ 2) ≤
        2 * (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) / ((m_r : ℝ) * (m_s : ℝ)) := by
      have hinv : (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 1 / B₁ := by
        calc (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (1 : ℝ) / (k : ℝ) ^ 2)
            ≤ 1 / (Q₁ : ℝ) := sum_tail_inv_sq_le hQ₁_pos Q₂
          _ ≤ 1 / B₁ := one_div_le_one_div_of_le (by linarith) hQ₁_ge
      have hX_div_B₁ : (X : ℝ) / B₁ = (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) := by
        dsimp [B₁]
        rw [mul_comm ((p : ℝ) ^ ((1 : ℝ) / 3)), ← div_div]
        have hX_sub : (X : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 6) = (X : ℝ) ^ ((5 : ℝ) / 6) := by
          conv_lhs => lhs; rw [← Real.rpow_one (X : ℝ)]
          rw [← Real.rpow_sub hX_pos]; norm_num
        have hp_inv : ((p : ℝ) ^ ((1 : ℝ) / 3))⁻¹ = (p : ℝ) ^ (-(1 : ℝ) / 3) := by
          rw [← Real.rpow_neg hp_pos.le]; norm_num
        rw [hX_sub]
        calc (X : ℝ) ^ ((5 : ℝ) / 6) / (p : ℝ) ^ ((1 : ℝ) / 3)
            = ((p : ℝ) ^ ((1 : ℝ) / 3))⁻¹ * (X : ℝ) ^ ((5 : ℝ) / 6) := by ring
          _ = (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) := by rw [hp_inv]
      calc ((2 * (X : ℝ)) / ((m_r : ℝ) * (m_s : ℝ))) *
            (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (1 : ℝ) / (k : ℝ) ^ 2)
          ≤ ((2 * (X : ℝ)) / ((m_r : ℝ) * (m_s : ℝ))) * (1 / B₁) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 2 * ((X : ℝ) / B₁) / ((m_r : ℝ) * (m_s : ℝ)) := by ring
        _ = 2 * (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) / ((m_r : ℝ) * (m_s : ℝ)) := by
            rw [hX_div_B₁]; ring
    have hB₂_le_B₃ : B₂ ≤ B₃ := by
      dsimp [B₂, B₃]
      have hpX_le : (p : ℝ) * (X : ℝ) ≤ (X : ℝ) ^ ((5 : ℝ) / 4) := by
        calc (p : ℝ) * (X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) :=
              mul_le_mul_of_nonneg_right hp_hi hX_pos.le
          _ = (X : ℝ) ^ ((5 : ℝ) / 4) := by
              conv_lhs => rhs; rw [← Real.rpow_one (X : ℝ)]
              rw [← Real.rpow_add hX_pos]; norm_num
      calc ((p : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 5)
          ≤ ((X : ℝ) ^ ((5 : ℝ) / 4)) ^ ((1 : ℝ) / 5) :=
            Real.rpow_le_rpow (by positivity) hpX_le (by norm_num)
        _ = (X : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_mul hX_pos.le]; norm_num
    have hB₃_sq : B₃ ^ 2 = (X : ℝ) ^ ((1 : ℝ) / 2) := by
      dsimp [B₃]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    have hs3 : (4 / (m_r : ℝ)) * (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (k : ℝ)) ≤
        16 * (X : ℝ) ^ ((1 : ℝ) / 2) / (m_r : ℝ) := by
      have hk1 : (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (k : ℝ)) ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
        have hsum_k := sum_Icc_pow_le (A := Q₁ + 1) (B := Q₂) (d := 1) (by omega)
        simp only [pow_one] at hsum_k
        calc (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (k : ℝ))
            ≤ (Q₂ : ℝ) ^ 2 := hsum_k
          _ ≤ (2 * B₂) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ₂_le 2
          _ ≤ (2 * B₃) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
          _ = 4 * B₃ ^ 2 := by ring
          _ = 4 * (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [hB₃_sq]
      calc (4 / (m_r : ℝ)) * (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (k : ℝ))
          ≤ (4 / (m_r : ℝ)) * (4 * (X : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hk1 (by positivity)
        _ = 16 * (X : ℝ) ^ ((1 : ℝ) / 2) / (m_r : ℝ) := by ring
    have hs4 : (((p : ℝ) * (X : ℝ)) / (2 * (m_r : ℝ))) *
        (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (1 : ℝ) / (k : ℝ) ^ 4) ≤
        (X : ℝ) ^ ((1 : ℝ) / 2) / (m_r : ℝ) := by
      have hinv4 : (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (1 : ℝ) / (k : ℝ) ^ 4) ≤ 1 / B₁ ^ 3 := by
        calc (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (1 : ℝ) / (k : ℝ) ^ 4)
            ≤ 1 / (Q₁ : ℝ) ^ 3 := sum_tail_inv_fourth_le hQ₁_pos Q₂
          _ ≤ 1 / B₁ ^ 3 := one_div_le_one_div_of_le (pow_pos (by linarith) 3)
              (pow_le_pow_left₀ (by linarith) hQ₁_ge 3)
      have hB₁_3 : B₁ ^ 3 = (p : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
        dsimp [B₁]
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hX_pos.le]
        norm_num
      have hX_split : (X : ℝ) = (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      calc (((p : ℝ) * (X : ℝ)) / (2 * (m_r : ℝ))) *
            (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (1 : ℝ) / (k : ℝ) ^ 4)
          ≤ (((p : ℝ) * (X : ℝ)) / (2 * (m_r : ℝ))) * (1 / B₁ ^ 3) :=
            mul_le_mul_of_nonneg_left hinv4 (by positivity)
        _ = (1 / 2 : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / 2) / (m_r : ℝ)) := by
            rw [hB₁_3]
            conv_lhs => enter [1, 1, 2]; rw [hX_split]
            have hp_ne := hp_pos.ne'
            have hX12_ne : (X : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
            field_simp [hp_ne, hX12_ne, hmr_pos.ne']
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2) / (m_r : ℝ) := by
            have : 0 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) / (m_r : ℝ) := by positivity
            linarith
    have hs5 : (8 / ((p : ℝ) * (m_s : ℝ))) * (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (k : ℝ) ^ 2) ≤
        64 * (p : ℝ) ^ (-(2 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5) / (m_s : ℝ) := by
      have hk2 : (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (k : ℝ) ^ 2) ≤ 8 * B₂ ^ 3 := by
        calc (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (k : ℝ) ^ 2)
            ≤ (Q₂ : ℝ) ^ 3 := sum_Icc_pow_le (d := 2) (by omega)
          _ ≤ (2 * B₂) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ₂_le 3
          _ = 8 * B₂ ^ 3 := by ring
      have hB₂3_div_p : B₂ ^ 3 / (p : ℝ) =
          (p : ℝ) ^ (-(2 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5) := by
        dsimp [B₂]
        rw [Real.mul_rpow hp_pos.le hX_pos.le, mul_pow,
          ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hX_pos.le]
        have hp_sub : (p : ℝ) ^ ((3 : ℝ) / 5) / (p : ℝ) = (p : ℝ) ^ (-(2 : ℝ) / 5) := by
          conv_lhs => rhs; rw [← Real.rpow_one (p : ℝ)]
          rw [← Real.rpow_sub hp_pos]; norm_num
        calc (p : ℝ) ^ ((1 : ℝ) / 5 * (3 : ℕ)) * (X : ℝ) ^ ((1 : ℝ) / 5 * (3 : ℕ)) / (p : ℝ)
            = ((p : ℝ) ^ ((3 : ℝ) / 5) / (p : ℝ)) * (X : ℝ) ^ ((3 : ℝ) / 5) := by
              norm_num; ring
          _ = (p : ℝ) ^ (-(2 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5) := by rw [hp_sub]
      calc (8 / ((p : ℝ) * (m_s : ℝ))) * (∑ k ∈ Finset.Icc (Q₁ + 1) Q₂, (k : ℝ) ^ 2)
          ≤ (8 / ((p : ℝ) * (m_s : ℝ))) * (8 * B₂ ^ 3) :=
            mul_le_mul_of_nonneg_left hk2 (by positivity)
        _ = 64 * (B₂ ^ 3 / (p : ℝ)) / (m_s : ℝ) := by ring
        _ = 64 * (p : ℝ) ^ (-(2 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5) / (m_s : ℝ) := by
            rw [hB₂3_div_p]; ring
    have hs6 : (∑ _k ∈ Finset.Icc (Q₁ + 1) Q₂, (2 : ℝ)) ≤ 4 * B₃ := by
      have hsub : Finset.Icc (Q₁ + 1) Q₂ ⊆ Finset.Icc 1 Q₂ :=
        Finset.Icc_subset_Icc (by omega) le_rfl
      have hcard : (Finset.Icc (Q₁ + 1) Q₂).card ≤ Q₂ := by
        calc (Finset.Icc (Q₁ + 1) Q₂).card ≤ (Finset.Icc 1 Q₂).card := Finset.card_le_card hsub
          _ = Q₂ := by rw [Nat.card_Icc]; omega
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcR : ((Finset.Icc (Q₁ + 1) Q₂).card : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast hcard
      linarith
    have hZ₂a_eq : Z₂a = (Finset.Icc (-(Q₃ : ℤ)) (Q₃ : ℤ)).filter
        (fun q => ((Q₁ + 1 : ℕ) : ℤ) ≤ |q| ∧ |q| ≤ (Q₂ : ℤ)) := rfl
    rw [← hZ₂a_eq, h2sum] at hband
    have h16_1 : 16 * (X : ℝ) ^ ((1 : ℝ) / 2) / (m_r : ℝ) + (X : ℝ) ^ ((1 : ℝ) / 2) / (m_r : ℝ) =
        17 * (X : ℝ) ^ ((1 : ℝ) / 2) / (m_r : ℝ) := by ring
    linarith [add_div (256 * (p : ℝ) ^ (-(1 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5))
      (2 * (p : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6)) ((m_r : ℝ) * (m_s : ℝ)), h16_1]
  -- Bound Zone 2b sum
  have hZ₂b_le : (∑ q₁ ∈ Z₂b, f_q q₁) ≤
      48 * (p : ℝ) ^ (-(1 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5) / ((m_r : ℝ) * (m_s : ℝ)) +
      48 * (X : ℝ) ^ ((1 : ℝ) / 2) / (m_r : ℝ) +
      16 * (p : ℝ) ^ (-(2 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5) / (m_s : ℝ) +
      8 * B₃ := by
    let g₂b : ℝ → ℝ := fun k =>
      (3 * k / (m_r : ℝ) + 1) * (8 * (X : ℝ) / ((m_s : ℝ) * k ^ 3) + 2)
    have hband := sum_abs_band_le (Q₃ := Q₃) (A := Q₂ + 1) (B := Q₃) (by omega)
      (f := f_q) (g := g₂b)
      (fun k hk => by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by
          have : 1 ≤ k := le_trans (by omega : 1 ≤ Q₂ + 1) (Finset.mem_Icc.mp hk).1
          positivity
        dsimp [g₂b]; positivity)
      (fun q hq hlo hhi => by
        have hgt_B₂ : 2 * B₂ < |(q : ℝ)| := by
          have hlt := Nat.lt_floor_add_one (2 * B₂)
          have hlo_R : ((Q₂ + 1 : ℕ) : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast hlo
          push_cast at hlo_R
          linarith
        exact card_pq_zone2b_le hX hmr hms hp1 hp_hi hgt_B₂ hS_sub hS_r hS_s)
    have hg_expand : ∀ k ∈ Finset.Icc (Q₂ + 1) Q₃,
        2 * g₂b (k : ℝ) =
          ((48 * (X : ℝ)) / ((m_r : ℝ) * (m_s : ℝ))) * ((1 : ℝ) / (k : ℝ) ^ 2) +
          (12 / (m_r : ℝ)) * (k : ℝ) +
          ((16 * (X : ℝ)) / (m_s : ℝ)) * ((1 : ℝ) / (k : ℝ) ^ 3) + 4 := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        have : 1 ≤ k := le_trans (by omega : 1 ≤ Q₂ + 1) (Finset.mem_Icc.mp hk).1
        positivity
      dsimp [g₂b]
      field_simp [hmr_pos.ne', hms_pos.ne', hk_pos.ne']
      ring
    have h2sum : 2 * (∑ k ∈ Finset.Icc (Q₂ + 1) Q₃, g₂b (k : ℝ)) =
        ((48 * (X : ℝ)) / ((m_r : ℝ) * (m_s : ℝ))) * (∑ k ∈ Finset.Icc (Q₂ + 1) Q₃, (1 : ℝ) / (k : ℝ) ^ 2) +
        (12 / (m_r : ℝ)) * (∑ k ∈ Finset.Icc (Q₂ + 1) Q₃, (k : ℝ)) +
        ((16 * (X : ℝ)) / (m_s : ℝ)) * (∑ k ∈ Finset.Icc (Q₂ + 1) Q₃, (1 : ℝ) / (k : ℝ) ^ 3) +
        (∑ _k ∈ Finset.Icc (Q₂ + 1) Q₃, (4 : ℝ)) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl hg_expand]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have ht1 : ((48 * (X : ℝ)) / ((m_r : ℝ) * (m_s : ℝ))) *
        (∑ k ∈ Finset.Icc (Q₂ + 1) Q₃, (1 : ℝ) / (k : ℝ) ^ 2) ≤
        48 * (p : ℝ) ^ (-(1 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5) / ((m_r : ℝ) * (m_s : ℝ)) := by
      have hinv2 : (∑ k ∈ Finset.Icc (Q₂ + 1) Q₃, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 1 / B₂ := by
        calc (∑ k ∈ Finset.Icc (Q₂ + 1) Q₃, (1 : ℝ) / (k : ℝ) ^ 2)
            ≤ 1 / (Q₂ : ℝ) := sum_tail_inv_sq_le hQ₂_pos Q₃
          _ ≤ 1 / B₂ := one_div_le_one_div_of_le (by linarith) hQ₂_ge
      have hX_div_B₂ : (X : ℝ) / B₂ = (p : ℝ) ^ (-(1 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5) := by
        dsimp [B₂]
        rw [Real.mul_rpow hp_pos.le hX_pos.le, mul_comm ((p : ℝ) ^ ((1 : ℝ) / 5)), ← div_div]
        have hX_sub : (X : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 5) = (X : ℝ) ^ ((4 : ℝ) / 5) := by
          conv_lhs => lhs; rw [← Real.rpow_one (X : ℝ)]
          rw [← Real.rpow_sub hX_pos]; norm_num
        have hp_inv : ((p : ℝ) ^ ((1 : ℝ) / 5))⁻¹ = (p : ℝ) ^ (-(1 : ℝ) / 5) := by
          rw [← Real.rpow_neg hp_pos.le]; norm_num
        rw [hX_sub]
        calc (X : ℝ) ^ ((4 : ℝ) / 5) / (p : ℝ) ^ ((1 : ℝ) / 5)
            = ((p : ℝ) ^ ((1 : ℝ) / 5))⁻¹ * (X : ℝ) ^ ((4 : ℝ) / 5) := by ring
          _ = (p : ℝ) ^ (-(1 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5) := by rw [hp_inv]
      calc ((48 * (X : ℝ)) / ((m_r : ℝ) * (m_s : ℝ))) *
            (∑ k ∈ Finset.Icc (Q₂ + 1) Q₃, (1 : ℝ) / (k : ℝ) ^ 2)
          ≤ ((48 * (X : ℝ)) / ((m_r : ℝ) * (m_s : ℝ))) * (1 / B₂) :=
            mul_le_mul_of_nonneg_left hinv2 (by positivity)
        _ = 48 * ((X : ℝ) / B₂) / ((m_r : ℝ) * (m_s : ℝ)) := by ring
        _ = 48 * (p : ℝ) ^ (-(1 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5) / ((m_r : ℝ) * (m_s : ℝ)) := by
            rw [hX_div_B₂]; ring
    have hB₃_sq : B₃ ^ 2 = (X : ℝ) ^ ((1 : ℝ) / 2) := by
      dsimp [B₃]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    have ht2 : (12 / (m_r : ℝ)) * (∑ k ∈ Finset.Icc (Q₂ + 1) Q₃, (k : ℝ)) ≤
        48 * (X : ℝ) ^ ((1 : ℝ) / 2) / (m_r : ℝ) := by
      have hk1 : (∑ k ∈ Finset.Icc (Q₂ + 1) Q₃, (k : ℝ)) ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
        have hsum_k := sum_Icc_pow_le (A := Q₂ + 1) (B := Q₃) (d := 1) (by omega)
        simp only [pow_one] at hsum_k
        calc (∑ k ∈ Finset.Icc (Q₂ + 1) Q₃, (k : ℝ))
            ≤ (Q₃ : ℝ) ^ 2 := hsum_k
          _ ≤ (2 * B₃) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ₃_le 2
          _ = 4 * B₃ ^ 2 := by ring
          _ = 4 * (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [hB₃_sq]
      calc (12 / (m_r : ℝ)) * (∑ k ∈ Finset.Icc (Q₂ + 1) Q₃, (k : ℝ))
          ≤ (12 / (m_r : ℝ)) * (4 * (X : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hk1 (by positivity)
        _ = 48 * (X : ℝ) ^ ((1 : ℝ) / 2) / (m_r : ℝ) := by ring
    have ht3 : ((16 * (X : ℝ)) / (m_s : ℝ)) *
        (∑ k ∈ Finset.Icc (Q₂ + 1) Q₃, (1 : ℝ) / (k : ℝ) ^ 3) ≤
        16 * (p : ℝ) ^ (-(2 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5) / (m_s : ℝ) := by
      have hinv3 : (∑ k ∈ Finset.Icc (Q₂ + 1) Q₃, (1 : ℝ) / (k : ℝ) ^ 3) ≤ 1 / B₂ ^ 2 := by
        calc (∑ k ∈ Finset.Icc (Q₂ + 1) Q₃, (1 : ℝ) / (k : ℝ) ^ 3)
            ≤ 1 / (Q₂ : ℝ) ^ 2 := sum_tail_inv_cube_le hQ₂_pos Q₃
          _ ≤ 1 / B₂ ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos (by linarith))
              (pow_le_pow_left₀ (by linarith) hQ₂_ge 2)
      have hX_div_B₂2 : (X : ℝ) / B₂ ^ 2 = (p : ℝ) ^ (-(2 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5) := by
        dsimp [B₂]
        rw [Real.mul_rpow hp_pos.le hX_pos.le, mul_pow,
          ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hX_pos.le]
        norm_num
        rw [mul_comm ((p : ℝ) ^ ((2 : ℝ) / 5)), ← div_div]
        have hX_sub : (X : ℝ) / (X : ℝ) ^ ((2 : ℝ) / 5) = (X : ℝ) ^ ((3 : ℝ) / 5) := by
          conv_lhs => lhs; rw [← Real.rpow_one (X : ℝ)]
          rw [← Real.rpow_sub hX_pos]; norm_num
        have hp_inv : ((p : ℝ) ^ ((2 : ℝ) / 5))⁻¹ = (p : ℝ) ^ (-(2 : ℝ) / 5) := by
          rw [← Real.rpow_neg hp_pos.le]; norm_num
        rw [hX_sub]
        calc (X : ℝ) ^ ((3 : ℝ) / 5) / (p : ℝ) ^ ((2 : ℝ) / 5)
            = ((p : ℝ) ^ ((2 : ℝ) / 5))⁻¹ * (X : ℝ) ^ ((3 : ℝ) / 5) := by ring
          _ = (p : ℝ) ^ (-((2 : ℝ) / 5)) * (X : ℝ) ^ ((3 : ℝ) / 5) := by
              rw [hp_inv]; congr 1; norm_num
      calc ((16 * (X : ℝ)) / (m_s : ℝ)) *
            (∑ k ∈ Finset.Icc (Q₂ + 1) Q₃, (1 : ℝ) / (k : ℝ) ^ 3)
          ≤ ((16 * (X : ℝ)) / (m_s : ℝ)) * (1 / B₂ ^ 2) :=
            mul_le_mul_of_nonneg_left hinv3 (by positivity)
        _ = 16 * ((X : ℝ) / B₂ ^ 2) / (m_s : ℝ) := by ring
        _ = 16 * (p : ℝ) ^ (-(2 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5) / (m_s : ℝ) := by
            rw [hX_div_B₂2]; ring
    have ht4 : (∑ _k ∈ Finset.Icc (Q₂ + 1) Q₃, (4 : ℝ)) ≤ 8 * B₃ := by
      have hsub : Finset.Icc (Q₂ + 1) Q₃ ⊆ Finset.Icc 1 Q₃ :=
        Finset.Icc_subset_Icc (by omega) le_rfl
      have hcard : (Finset.Icc (Q₂ + 1) Q₃).card ≤ Q₃ := by
        calc (Finset.Icc (Q₂ + 1) Q₃).card ≤ (Finset.Icc 1 Q₃).card := Finset.card_le_card hsub
          _ = Q₃ := by rw [Nat.card_Icc]; omega
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcR : ((Finset.Icc (Q₂ + 1) Q₃).card : ℝ) ≤ (Q₃ : ℝ) := by exact_mod_cast hcard
      linarith
    have hZ₂b_eq : Z₂b = (Finset.Icc (-(Q₃ : ℤ)) (Q₃ : ℤ)).filter
        (fun q => ((Q₂ + 1 : ℕ) : ℤ) ≤ |q| ∧ |q| ≤ (Q₃ : ℤ)) := rfl
    rw [← hZ₂b_eq, h2sum] at hband
    linarith
  -- Combine Zone 1 + Zone 2a + Zone 2b via `combine_three_zones_ineq`
  rw [mul_assoc 640] at hZ₁_le
  rw [mul_assoc 256, mul_assoc 2, mul_assoc 64] at hZ₂a_le
  rw [mul_assoc 48 ((p : ℝ) ^ (-(1 : ℝ) / 5)), mul_assoc 16] at hZ₂b_le
  exact le_trans hSp_le_Icc (le_trans hsum_split
    (combine_three_zones_ineq (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      hZ₁_le hZ₂a_le hZ₂b_le))

/-- Master `(d, m_r, m_s)` sum over `p = d * p₀` (`1 ≤ p₀ ≤ P₀`, `d * P₀ ≤ X^{1/4}`): bounds any
subset `S ⊆ posHessianBoxFinset X` whose first coordinate is divisible by `d ≥ 1` and `≤ d * P₀`. -/
private theorem card_posHessianStep_master_le {X d P₀ m_r m_s : ℕ}
    (hX : 1 ≤ X) (hd : 1 ≤ d) (hmr : 1 ≤ m_r) (hms : 1 ≤ m_s)
    (hP₀_hi : (d : ℝ) * (P₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))
    {S : Finset (ℤ × ℤ × ℤ × ℤ)} (hS_sub : S ⊆ posHessianBoxFinset X)
    (hS_d : ∀ t ∈ S, (d : ℤ) ∣ t.1 ∧ t.1 ≤ (d : ℤ) * (P₀ : ℤ))
    (hS_r : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 →
      (m_r : ℤ) ∣ (t₁.2.2.1 - t₂.2.2.1))
    (hS_s : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 → t₁.2.2.1 = t₂.2.2.1 →
      (m_s : ℤ) ∣ (t₁.2.2.2 - t₂.2.2.2)) :
    (S.card : ℝ) ≤
      2000 * (((d : ℝ) * (P₀ : ℝ)) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6)) /
        ((d : ℝ) * (m_r : ℝ) * (m_s : ℝ)) +
      300 * (X : ℝ) ^ ((3 : ℝ) / 4) * (1 / ((d : ℝ) * (m_r : ℝ)) + 1 / ((d : ℝ) * (m_s : ℝ))) +
      20 * (X : ℝ) ^ ((1 : ℝ) / 2) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hmr_pos : (0 : ℝ) < (m_r : ℝ) := by positivity
  have hms_pos : (0 : ℝ) < (m_s : ℝ) := by positivity
  -- Decompose `S` by `p₀ ∈ Finset.Icc 1 P₀` with `t.1 = d * p₀`
  let f_p0 : ℕ → ℝ := fun p₀ => (((S.filter (fun t => t.1 = (d : ℤ) * (p₀ : ℤ))).card : ℕ) : ℝ)
  have hS_sum : (S.card : ℝ) ≤ ∑ p₀ ∈ Finset.Icc 1 P₀, f_p0 p₀ := by
    have hcard_img : S.card = ∑ p ∈ S.image (fun t => t.1), (S.filter (fun t => t.1 = p)).card :=
      Finset.card_eq_sum_card_image (fun t => t.1) S
    let P_img := (Finset.Icc 1 P₀).image (fun p₀ : ℕ => (d : ℤ) * (p₀ : ℤ))
    have hsub_P : S.image (fun t => t.1) ⊆ P_img := by
      intro p hp
      obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨k, hk⟩, hle⟩ := hS_d t htS
      have ht_pos : 1 ≤ t.1 := (mem_posHessianBoxFinset_iff X t |>.mp (hS_sub htS)).1.1
      have hdZ : (0 : ℤ) < (d : ℤ) := by omega
      have hk_pos : 1 ≤ k := by nlinarith
      have hk_le : k ≤ (P₀ : ℤ) := by nlinarith
      refine Finset.mem_image.mpr ⟨k.toNat, ?_, ?_⟩
      · rw [Finset.mem_Icc]; omega
      · rw [Int.toNat_of_nonneg (by omega), hk]
    have hinj_P : Set.InjOn (fun p₀ : ℕ => (d : ℤ) * (p₀ : ℤ)) (Finset.Icc 1 P₀ : Set ℕ) := by
      intro a _ b _ hab
      have hdZ : (d : ℤ) ≠ 0 := by omega
      exact Int.ofNat.inj (mul_left_cancel₀ hdZ hab)
    rw [hcard_img, Nat.cast_sum]
    calc (∑ p ∈ S.image (fun t => t.1), ((S.filter (fun t => t.1 = p)).card : ℝ))
        ≤ ∑ p ∈ P_img, ((S.filter (fun t => t.1 = p)).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_P (fun _ _ _ => Nat.cast_nonneg _)
      _ = ∑ p₀ ∈ Finset.Icc 1 P₀, f_p0 p₀ := Finset.sum_image hinj_P
  -- Apply `card_fiber_fixed_p_le` for each `p₀ ∈ Finset.Icc 1 P₀`
  have hterm_le : ∀ p₀ ∈ Finset.Icc 1 P₀,
      f_p0 p₀ ≤
        (700 * (d : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) / ((m_r : ℝ) * (m_s : ℝ))) *
          (p₀ : ℝ) ^ (-(1 : ℝ) / 3) +
        (700 * (d : ℝ) ^ (-(1 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5) / ((m_r : ℝ) * (m_s : ℝ))) *
          (p₀ : ℝ) ^ (-(1 : ℝ) / 5) +
        (110 * (X : ℝ) ^ ((1 : ℝ) / 2) * (1 / (m_r : ℝ) + 1 / (m_s : ℝ)) +
          20 * (X : ℝ) ^ ((1 : ℝ) / 4)) +
        (110 * (d : ℝ) ^ (-(2 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5) *
          (1 / (m_r : ℝ) + 1 / (m_s : ℝ))) * (p₀ : ℝ) ^ (-(2 : ℝ) / 5) := by
    intro p₀ hp₀
    obtain ⟨hp₀1, hp₀_hi⟩ := Finset.mem_Icc.mp hp₀
    have hdp1 : (1 : ℤ) ≤ (d : ℤ) * (p₀ : ℤ) := by
      have : 1 ≤ d * p₀ := Nat.mul_pos hd hp₀1
      exact_mod_cast this
    have hdp_hi : (((d : ℤ) * (p₀ : ℤ) : ℤ) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      push_cast
      calc (d : ℝ) * (p₀ : ℝ) ≤ (d : ℝ) * (P₀ : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hp₀_hi) hd_pos.le
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := hP₀_hi
    have hfp := card_fiber_fixed_p_le hX hmr hms hdp1 hdp_hi hS_sub hS_r hS_s
    have hcast_dp : (((d : ℤ) * (p₀ : ℤ) : ℤ) : ℝ) = (d : ℝ) * (p₀ : ℝ) := by push_cast; rfl
    rw [hcast_dp] at hfp
    rw [Real.mul_rpow hd_pos.le (Nat.cast_nonneg p₀),
      Real.mul_rpow hd_pos.le (Nat.cast_nonneg p₀),
      Real.mul_rpow hd_pos.le (Nat.cast_nonneg p₀)] at hfp
    linarith [show 700 * ((d : ℝ) ^ (-(1 : ℝ) / 3) * (p₀ : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) +
        (d : ℝ) ^ (-(1 : ℝ) / 5) * (p₀ : ℝ) ^ (-(1 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5)) /
          ((m_r : ℝ) * (m_s : ℝ)) +
      110 * ((X : ℝ) ^ ((1 : ℝ) / 2) +
        (d : ℝ) ^ (-(2 : ℝ) / 5) * (p₀ : ℝ) ^ (-(2 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5)) *
          (1 / (m_r : ℝ) + 1 / (m_s : ℝ)) + 20 * (X : ℝ) ^ ((1 : ℝ) / 4) =
      (700 * (d : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) / ((m_r : ℝ) * (m_s : ℝ))) *
          (p₀ : ℝ) ^ (-(1 : ℝ) / 3) +
        (700 * (d : ℝ) ^ (-(1 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5) / ((m_r : ℝ) * (m_s : ℝ))) *
          (p₀ : ℝ) ^ (-(1 : ℝ) / 5) +
        (110 * (X : ℝ) ^ ((1 : ℝ) / 2) * (1 / (m_r : ℝ) + 1 / (m_s : ℝ)) +
          20 * (X : ℝ) ^ ((1 : ℝ) / 4)) +
        (110 * (d : ℝ) ^ (-(2 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5) *
          (1 / (m_r : ℝ) + 1 / (m_s : ℝ))) * (p₀ : ℝ) ^ (-(2 : ℝ) / 5) by ring]
  have hsum_bound := Finset.sum_le_sum hterm_le
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_bound
  have hcard_Icc : ((Finset.Icc 1 P₀).card : ℝ) ≤ (P₀ : ℝ) := by
    have : (Finset.Icc 1 P₀).card ≤ P₀ := by rw [Nat.card_Icc]; omega
    exact_mod_cast this
  -- Combine powers of `d` and `P₀` into `d * P₀`
  have hd_13 : (d : ℝ) ^ (-(1 : ℝ) / 3) * (P₀ : ℝ) ^ ((2 : ℝ) / 3) =
      ((d : ℝ) * (P₀ : ℝ)) ^ ((2 : ℝ) / 3) / (d : ℝ) := by
    rw [Real.mul_rpow hd_pos.le (Nat.cast_nonneg P₀), mul_div_right_comm]
    congr 1
    conv_rhs => rhs; rw [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_sub hd_pos]; norm_num
  have hd_15 : (d : ℝ) ^ (-(1 : ℝ) / 5) * (P₀ : ℝ) ^ ((4 : ℝ) / 5) =
      ((d : ℝ) * (P₀ : ℝ)) ^ ((4 : ℝ) / 5) / (d : ℝ) := by
    rw [Real.mul_rpow hd_pos.le (Nat.cast_nonneg P₀), mul_div_right_comm]
    congr 1
    conv_rhs => rhs; rw [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_sub hd_pos]; norm_num
  have hd_25 : (d : ℝ) ^ (-(2 : ℝ) / 5) * (P₀ : ℝ) ^ ((3 : ℝ) / 5) =
      ((d : ℝ) * (P₀ : ℝ)) ^ ((3 : ℝ) / 5) / (d : ℝ) := by
    rw [Real.mul_rpow hd_pos.le (Nat.cast_nonneg P₀), mul_div_right_comm]
    congr 1
    conv_rhs => rhs; rw [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_sub hd_pos]; norm_num
  -- `(d * P₀)^{4/5} * X^{4/5} ≤ (d * P₀)^{2/3} * X^{5/6}` since `d * P₀ ≤ X^{1/4}`
  have h45_le_23 : ((d : ℝ) * (P₀ : ℝ)) ^ ((4 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5) ≤
      ((d : ℝ) * (P₀ : ℝ)) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) := by
    by_cases hP0 : P₀ = 0
    · subst hP0; simp
    · have hdP_pos : 0 < (d : ℝ) * (P₀ : ℝ) := by positivity
      have h215 : ((d : ℝ) * (P₀ : ℝ)) ^ ((2 : ℝ) / 15) ≤ (X : ℝ) ^ ((1 : ℝ) / 30) := by
        calc ((d : ℝ) * (P₀ : ℝ)) ^ ((2 : ℝ) / 15)
            ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ ((2 : ℝ) / 15) :=
              Real.rpow_le_rpow hdP_pos.le hP₀_hi (by norm_num)
          _ = (X : ℝ) ^ ((1 : ℝ) / 30) := by rw [← Real.rpow_mul hX_pos.le]; norm_num
      calc ((d : ℝ) * (P₀ : ℝ)) ^ ((4 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5)
          = ((d : ℝ) * (P₀ : ℝ)) ^ ((2 : ℝ) / 3) * ((d : ℝ) * (P₀ : ℝ)) ^ ((2 : ℝ) / 15) *
              (X : ℝ) ^ ((4 : ℝ) / 5) := by
            rw [← Real.rpow_add hdP_pos]; norm_num
        _ ≤ ((d : ℝ) * (P₀ : ℝ)) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 30) *
              (X : ℝ) ^ ((4 : ℝ) / 5) := by
            apply mul_le_mul_of_nonneg_right
            · exact mul_le_mul_of_nonneg_left h215 (by positivity)
            · positivity
        _ = ((d : ℝ) * (P₀ : ℝ)) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) := by
            rw [mul_assoc, ← Real.rpow_add hX_pos]; norm_num
  have hdP_35 : ((d : ℝ) * (P₀ : ℝ)) ^ ((3 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5) ≤
      (X : ℝ) ^ ((3 : ℝ) / 4) := by
    calc ((d : ℝ) * (P₀ : ℝ)) ^ ((3 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5)
        ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hP₀_hi (by norm_num))
            (by positivity)
      _ = (X : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos]; norm_num
  have hP0_X12 : (P₀ : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    calc (P₀ : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ)
        = ((d : ℝ) * (P₀ : ℝ)) * (X : ℝ) ^ ((1 : ℝ) / 2) := by ring
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hP₀_hi (by positivity)
      _ = (X : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hX_pos]; norm_num
  have hP0_X14 : (P₀ : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    calc (P₀ : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 4) * (d : ℝ)
        = ((d : ℝ) * (P₀ : ℝ)) * (X : ℝ) ^ ((1 : ℝ) / 4) := by ring
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hP₀_hi (by positivity)
      _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hX_pos]; norm_num
  -- Bound each of the 4 summed pieces
  have hb1 : (700 * (d : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) / ((m_r : ℝ) * (m_s : ℝ))) *
      (∑ x ∈ Finset.Icc 1 P₀, (x : ℝ) ^ (-(1 : ℝ) / 3)) ≤
      1050 * (((d : ℝ) * (P₀ : ℝ)) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6)) /
        ((d : ℝ) * (m_r : ℝ) * (m_s : ℝ)) := by
    calc (700 * (d : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) / ((m_r : ℝ) * (m_s : ℝ))) *
          (∑ x ∈ Finset.Icc 1 P₀, (x : ℝ) ^ (-(1 : ℝ) / 3))
        ≤ (700 * (d : ℝ) ^ (-(1 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) / ((m_r : ℝ) * (m_s : ℝ))) *
          ((3 / 2 : ℝ) * (P₀ : ℝ) ^ ((2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_one_third_le P₀) (by positivity)
      _ = 1050 * (((d : ℝ) ^ (-(1 : ℝ) / 3) * (P₀ : ℝ) ^ ((2 : ℝ) / 3)) * (X : ℝ) ^ ((5 : ℝ) / 6)) /
          ((m_r : ℝ) * (m_s : ℝ)) := by ring
      _ = 1050 * (((d : ℝ) * (P₀ : ℝ)) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6)) /
          ((d : ℝ) * (m_r : ℝ) * (m_s : ℝ)) := by
          rw [hd_13]; field_simp [hd_pos.ne', hmr_pos.ne', hms_pos.ne']
  have hb2 : (700 * (d : ℝ) ^ (-(1 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5) / ((m_r : ℝ) * (m_s : ℝ))) *
      (∑ x ∈ Finset.Icc 1 P₀, (x : ℝ) ^ (-(1 : ℝ) / 5)) ≤
      875 * (((d : ℝ) * (P₀ : ℝ)) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6)) /
        ((d : ℝ) * (m_r : ℝ) * (m_s : ℝ)) := by
    calc (700 * (d : ℝ) ^ (-(1 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5) / ((m_r : ℝ) * (m_s : ℝ))) *
          (∑ x ∈ Finset.Icc 1 P₀, (x : ℝ) ^ (-(1 : ℝ) / 5))
        ≤ (700 * (d : ℝ) ^ (-(1 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5) / ((m_r : ℝ) * (m_s : ℝ))) *
          ((5 / 4 : ℝ) * (P₀ : ℝ) ^ ((4 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_one_fifth_le P₀) (by positivity)
      _ = 875 * (((d : ℝ) ^ (-(1 : ℝ) / 5) * (P₀ : ℝ) ^ ((4 : ℝ) / 5)) * (X : ℝ) ^ ((4 : ℝ) / 5)) /
          ((m_r : ℝ) * (m_s : ℝ)) := by ring
      _ = 875 * (((d : ℝ) * (P₀ : ℝ)) ^ ((4 : ℝ) / 5) * (X : ℝ) ^ ((4 : ℝ) / 5)) /
          ((d : ℝ) * (m_r : ℝ) * (m_s : ℝ)) := by
          rw [hd_15]; field_simp [hd_pos.ne', hmr_pos.ne', hms_pos.ne']
      _ ≤ 875 * (((d : ℝ) * (P₀ : ℝ)) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6)) /
          ((d : ℝ) * (m_r : ℝ) * (m_s : ℝ)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith
  have hb3 : ((Finset.Icc 1 P₀).card : ℝ) *
      (110 * (X : ℝ) ^ ((1 : ℝ) / 2) * (1 / (m_r : ℝ) + 1 / (m_s : ℝ)) +
        20 * (X : ℝ) ^ ((1 : ℝ) / 4)) ≤
      110 * (X : ℝ) ^ ((3 : ℝ) / 4) * (1 / ((d : ℝ) * (m_r : ℝ)) + 1 / ((d : ℝ) * (m_s : ℝ))) +
      20 * (X : ℝ) ^ ((1 : ℝ) / 2) / (d : ℝ) := by
    calc ((Finset.Icc 1 P₀).card : ℝ) *
          (110 * (X : ℝ) ^ ((1 : ℝ) / 2) * (1 / (m_r : ℝ) + 1 / (m_s : ℝ)) +
            20 * (X : ℝ) ^ ((1 : ℝ) / 4))
        ≤ (P₀ : ℝ) * (110 * (X : ℝ) ^ ((1 : ℝ) / 2) * (1 / (m_r : ℝ) + 1 / (m_s : ℝ)) +
            20 * (X : ℝ) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
      _ = 110 * ((P₀ : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)) * (1 / (m_r : ℝ) + 1 / (m_s : ℝ)) +
          20 * ((P₀ : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ ≤ 110 * ((X : ℝ) ^ ((3 : ℝ) / 4) / (d : ℝ)) * (1 / (m_r : ℝ) + 1 / (m_s : ℝ)) +
          20 * ((X : ℝ) ^ ((1 : ℝ) / 2) / (d : ℝ)) := by
          have h1 : 110 * ((P₀ : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2)) * (1 / (m_r : ℝ) + 1 / (m_s : ℝ)) ≤
              110 * ((X : ℝ) ^ ((3 : ℝ) / 4) / (d : ℝ)) * (1 / (m_r : ℝ) + 1 / (m_s : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith
      _ = 110 * (X : ℝ) ^ ((3 : ℝ) / 4) * (1 / ((d : ℝ) * (m_r : ℝ)) + 1 / ((d : ℝ) * (m_s : ℝ))) +
          20 * (X : ℝ) ^ ((1 : ℝ) / 2) / (d : ℝ) := by
          field_simp [hd_pos.ne', hmr_pos.ne', hms_pos.ne']
  have hb4 : (110 * (d : ℝ) ^ (-(2 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5) *
      (1 / (m_r : ℝ) + 1 / (m_s : ℝ))) *
      (∑ x ∈ Finset.Icc 1 P₀, (x : ℝ) ^ (-(2 : ℝ) / 5)) ≤
      184 * (X : ℝ) ^ ((3 : ℝ) / 4) * (1 / ((d : ℝ) * (m_r : ℝ)) + 1 / ((d : ℝ) * (m_s : ℝ))) := by
    calc (110 * (d : ℝ) ^ (-(2 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5) *
          (1 / (m_r : ℝ) + 1 / (m_s : ℝ))) *
          (∑ x ∈ Finset.Icc 1 P₀, (x : ℝ) ^ (-(2 : ℝ) / 5))
        ≤ (110 * (d : ℝ) ^ (-(2 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5) *
          (1 / (m_r : ℝ) + 1 / (m_s : ℝ))) * ((5 / 3 : ℝ) * (P₀ : ℝ) ^ ((3 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_two_fifths_le P₀) (by positivity)
      _ = (550 / 3 : ℝ) * (((d : ℝ) ^ (-(2 : ℝ) / 5) * (P₀ : ℝ) ^ ((3 : ℝ) / 5)) *
          (X : ℝ) ^ ((3 : ℝ) / 5)) * (1 / (m_r : ℝ) + 1 / (m_s : ℝ)) := by ring
      _ = (550 / 3 : ℝ) * (((d : ℝ) * (P₀ : ℝ)) ^ ((3 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5)) *
          (1 / ((d : ℝ) * (m_r : ℝ)) + 1 / ((d : ℝ) * (m_s : ℝ))) := by
          rw [hd_25]; field_simp [hd_pos.ne', hmr_pos.ne', hms_pos.ne']
      _ ≤ 184 * (X : ℝ) ^ ((3 : ℝ) / 4) *
          (1 / ((d : ℝ) * (m_r : ℝ)) + 1 / ((d : ℝ) * (m_s : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hnn : 0 ≤ ((d : ℝ) * (P₀ : ℝ)) ^ ((3 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 5) := by
            positivity
          linarith
  set M_term := (((d : ℝ) * (P₀ : ℝ)) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6)) /
    ((d : ℝ) * (m_r : ℝ) * (m_s : ℝ))
  set S_term := (X : ℝ) ^ ((3 : ℝ) / 4) * (1 / ((d : ℝ) * (m_r : ℝ)) + 1 / ((d : ℝ) * (m_s : ℝ)))
  have hM_nn : 0 ≤ M_term := by dsimp [M_term]; positivity
  have hS_nn : 0 ≤ S_term := by dsimp [S_term]; positivity
  have hM_rew : ∀ c : ℝ,
      c * (((d : ℝ) * (P₀ : ℝ)) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6)) /
        ((d : ℝ) * (m_r : ℝ) * (m_s : ℝ)) = c * M_term := fun _ => by dsimp [M_term]; ring
  rw [hM_rew 1050] at hb1
  rw [hM_rew 875] at hb2
  rw [hM_rew 2000]
  linarith

/-- **Cusp-strip bound**: the number of tuples `t ∈ posHessianBoxFinset X` (`X ≥ 1`) with
`t.1 ≤ P` is at most `2000 * P^{2/3} * X^{5/6} + 620 * X^{3/4}`. -/
theorem card_posHessianCuspStrip_le {X : ℕ} (hX : 1 ≤ X) (P : ℕ) :
    ((((posHessianBoxFinset X).filter (fun t => t.1 ≤ (P : ℤ))).card : ℕ) : ℝ) ≤
      2000 * (P : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) +
      620 * (X : ℝ) ^ ((3 : ℝ) / 4) := by
  let P₀ : ℕ := min P (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)))
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hP₀_hi : ((1 : ℕ) : ℝ) * (P₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Nat.cast_one, one_mul]
    have hle : P₀ ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) := Nat.min_le_right _ _
    exact le_trans (by exact_mod_cast hle) (Nat.floor_le (by positivity))
  have hm := card_posHessianStep_master_le (d := 1) (P₀ := P₀) (m_r := 1) (m_s := 1)
    hX le_rfl le_rfl le_rfl hP₀_hi
    (S := (posHessianBoxFinset X).filter (fun t => t.1 ≤ (P : ℤ)))
    (Finset.filter_subset _ _)
    (fun t ht => by
      obtain ⟨htB, htP⟩ := Finset.mem_filter.mp ht
      refine ⟨one_dvd _, ?_⟩
      rw [Nat.cast_one, one_mul]
      rcases t with ⟨p, q₁, r₁, s⟩
      have hw := posHessian_real_windows hX htB
      have hp_nn : 0 ≤ p := by linarith [hw.1]
      have hp_fl : p.toNat ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) := by
        apply Nat.le_floor
        have : (p.toNat : ℝ) = (p : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hp_nn
        rw [this]; exact hw.2.1
      have hp_P : p.toNat ≤ P := by
        have : (p.toNat : ℤ) ≤ (P : ℤ) := by rw [Int.toNat_of_nonneg hp_nn]; exact htP
        exact_mod_cast this
      have hp_min : (p.toNat : ℤ) ≤ (P₀ : ℤ) := by exact_mod_cast Nat.le_min.mpr ⟨hp_P, hp_fl⟩
      rw [Int.toNat_of_nonneg hp_nn] at hp_min
      exact hp_min)
    (fun _ _ _ _ _ _ => one_dvd _)
    (fun _ _ _ _ _ _ _ => one_dvd _)
  simp only [Nat.cast_one, one_mul, mul_one, div_one] at hm
  have hP₀_le_P : (P₀ : ℝ) ^ ((2 : ℝ) / 3) ≤ (P : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.min_le_left P _) (by norm_num)
  have hX12_le_34 : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have hmul_P : 2000 * ((P₀ : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6)) ≤
      2000 * (P : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) := by
    calc 2000 * ((P₀ : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6))
        ≤ 2000 * ((P : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP₀_le_P (by positivity))
            (by norm_num)
      _ = 2000 * (P : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) := by ring
  linarith

/-- **Global `O(X)` bound**: `#(posHessianBoxFinset X) ≤ 2620 * X` for every `X : ℕ`. -/
theorem card_posHessianBoxFinset_le (X : ℕ) :
    ((posHessianBoxFinset X).card : ℝ) ≤ 2620 * (X : ℝ) := by
  by_cases hX : 1 ≤ X
  · have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
    let P₀ : ℕ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))
    have hP₀_le : (P₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
    have hsub : posHessianBoxFinset X =
        (posHessianBoxFinset X).filter (fun t => t.1 ≤ (P₀ : ℤ)) := by
      ext t
      simp only [Finset.mem_filter, iff_self_and]
      intro htB
      rcases t with ⟨p, q₁, r₁, s⟩
      have hw := posHessian_real_windows hX htB
      have hp_nn : 0 ≤ p := by linarith [hw.1]
      have hp_fl : p.toNat ≤ P₀ := by
        apply Nat.le_floor
        have : (p.toNat : ℝ) = (p : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hp_nn
        rw [this]; exact hw.2.1
      have hp_Z : (p.toNat : ℤ) ≤ (P₀ : ℤ) := by exact_mod_cast hp_fl
      rwa [Int.toNat_of_nonneg hp_nn] at hp_Z
    have hcs := card_posHessianCuspStrip_le hX P₀
    rw [← hsub] at hcs
    have hmain : (P₀ : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) ≤ (X : ℝ) := by
      calc (P₀ : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6)
          ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hP₀_le (by norm_num))
              (by positivity)
        _ = (X : ℝ) := by
            rw [← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos]; norm_num
    have hX34 : (X : ℝ) ^ ((3 : ℝ) / 4) ≤ (X : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (X : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    linarith
  · have hX0 : X = 0 := by omega
    subst hX0
    have hemp : (posHessianBoxFinset 0).card = 0 := by
      apply Finset.card_eq_zero.mpr
      ext t
      constructor
      · intro ht
        obtain ⟨hred, hle⟩ := (mem_posHessianBoxFinset_iff 0 t).mp ht
        have hpos : 0 < hessianAbsDiscr t := hred.2.2.2.2.2.2
        omega
      · intro ht
        cases ht
    simp [hemp]

/-- **Type-I coprime-`p` bound**: for any prime `l` and `X ≥ 1`, the number of tuples
`t ∈ posHessianBoxFinset X` with `¬ (l ∣ t.1)`, `l ∣ a`, and `l ∣ b` is at most
`2000 * X / l^2 + 600 * X^{3/4} / l + 20 * X^{1/2}`. -/
theorem card_typeI_coprime_le {X l : ℕ} (hX : 1 ≤ X) (hl : l.Prime) :
    ((((posHessianBoxFinset X).filter fun t =>
        ¬ ((l : ℤ) ∣ t.1) ∧ (l : ℤ) ∣ (hessianForm t).1 ∧
          (l : ℤ) ∣ (hessianForm t).2.1).card : ℕ) : ℝ) ≤
      2000 * (X : ℝ) / (l : ℝ) ^ 2 +
      600 * (X : ℝ) ^ ((3 : ℝ) / 4) / (l : ℝ) +
      20 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
  have hl1 : 1 ≤ l := hl.one_lt.le
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hl_int_prime : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  let P₀ : ℕ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))
  have hP₀_le : ((1 : ℕ) : ℝ) * (P₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Nat.cast_one, one_mul]; exact Nat.floor_le (by positivity)
  let S := (posHessianBoxFinset X).filter fun t =>
    ¬ ((l : ℤ) ∣ t.1) ∧ (l : ℤ) ∣ (hessianForm t).1 ∧ (l : ℤ) ∣ (hessianForm t).2.1
  have hm := card_posHessianStep_master_le (d := 1) (P₀ := P₀) (m_r := l) (m_s := l)
    hX le_rfl hl1 hl1 hP₀_le (S := S) (Finset.filter_subset _ _)
    (fun t ht => by
      obtain ⟨htB, _⟩ := Finset.mem_filter.mp ht
      refine ⟨one_dvd _, ?_⟩
      rw [Nat.cast_one, one_mul]
      rcases t with ⟨p, q₁, r₁, s⟩
      have hw := posHessian_real_windows hX htB
      have hp_nn : 0 ≤ p := by linarith [hw.1]
      have hp_fl : p.toNat ≤ P₀ := Nat.le_floor (by
        have : (p.toNat : ℝ) = (p : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hp_nn
        rw [this]; exact hw.2.1)
      have hp_Z : (p.toNat : ℤ) ≤ (P₀ : ℤ) := by exact_mod_cast hp_fl
      rwa [Int.toNat_of_nonneg hp_nn] at hp_Z)
    (fun t₁ ht₁ t₂ ht₂ hp hq => by
      obtain ⟨_, hndvd₁, ha₁, _⟩ := Finset.mem_filter.mp ht₁
      obtain ⟨_, _, ha₂, _⟩ := Finset.mem_filter.mp ht₂
      rcases t₁ with ⟨p₁, q₁, r₁, s₁⟩
      rcases t₂ with ⟨p₂, q₂, r₂, s₂⟩
      dsimp only at hp hq hndvd₁ ha₁ ha₂ ⊢
      cases hp; cases hq
      have hdiff : (l : ℤ) ∣ ((q₁ ^ 2 - p₁ * r₂) - (q₁ ^ 2 - p₁ * r₁)) := dvd_sub ha₂ ha₁
      have hrew : (q₁ ^ 2 - p₁ * r₂) - (q₁ ^ 2 - p₁ * r₁) = p₁ * (r₁ - r₂) := by ring
      rw [hrew] at hdiff
      exact (hl_int_prime.dvd_or_dvd hdiff).resolve_left hndvd₁)
    (fun t₁ ht₁ t₂ ht₂ hp hq hr => by
      obtain ⟨_, hndvd₁, _, hb₁⟩ := Finset.mem_filter.mp ht₁
      obtain ⟨_, _, _, hb₂⟩ := Finset.mem_filter.mp ht₂
      rcases t₁ with ⟨p₁, q₁, r₁, s₁⟩
      rcases t₂ with ⟨p₂, q₂, r₂, s₂⟩
      dsimp only at hp hq hr hndvd₁ hb₁ hb₂ ⊢
      cases hp; cases hq; cases hr
      have hdiff : (l : ℤ) ∣ ((q₁ * r₁ - p₁ * s₂) - (q₁ * r₁ - p₁ * s₁)) := dvd_sub hb₂ hb₁
      have hrew : (q₁ * r₁ - p₁ * s₂) - (q₁ * r₁ - p₁ * s₁) = p₁ * (s₁ - s₂) := by ring
      rw [hrew] at hdiff
      exact (hl_int_prime.dvd_or_dvd hdiff).resolve_left hndvd₁)
  simp only [Nat.cast_one, one_mul, div_one] at hm
  have hmain : (P₀ : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) ≤ (X : ℝ) := by
    calc (P₀ : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6)
        ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _)
            (Nat.floor_le (by positivity)) (by norm_num)) (by positivity)
      _ = (X : ℝ) := by rw [← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos]; norm_num
  have h1 : 2000 * ((P₀ : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6)) / ((l : ℝ) * (l : ℝ)) ≤
      2000 * (X : ℝ) / (l : ℝ) ^ 2 := by
    rw [show (l : ℝ) * (l : ℝ) = (l : ℝ) ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h2 : 300 * (X : ℝ) ^ ((3 : ℝ) / 4) * (1 / (l : ℝ) + 1 / (l : ℝ)) =
      600 * (X : ℝ) ^ ((3 : ℝ) / 4) / (l : ℝ) := by ring
  linarith

/-- **Type-I `l ∣ p` bound**: for any prime `l` and `X ≥ 1`, the number of tuples
`t ∈ posHessianBoxFinset X` with `l ∣ t.1`, `l ∣ a`, `l ∣ b`, `l ∣ c` is at most
`2000 * X / l^2 + 620 * X^{3/4} / l`. -/
theorem card_typeI_dvd_p_le {X l : ℕ} (hX : 1 ≤ X) (hl : l.Prime) :
    ((((posHessianBoxFinset X).filter fun t =>
        (l : ℤ) ∣ t.1 ∧ (l : ℤ) ∣ (hessianForm t).1 ∧
          (l : ℤ) ∣ (hessianForm t).2.1 ∧ (l : ℤ) ∣ (hessianForm t).2.2).card : ℕ) : ℝ) ≤
      2000 * (X : ℝ) / (l : ℝ) ^ 2 +
      620 * (X : ℝ) ^ ((3 : ℝ) / 4) / (l : ℝ) := by
  have hl1 : 1 ≤ l := hl.one_lt.le
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hl_int_prime : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  let P₀ : ℕ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4) / (l : ℝ))
  have hP₀_le : (l : ℝ) * (P₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    calc (l : ℝ) * (P₀ : ℝ) ≤ (l : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / 4) / (l : ℝ)) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hl_pos.le
      _ = (X : ℝ) ^ ((1 : ℝ) / 4) := mul_div_cancel₀ _ hl_pos.ne'
  let S := (posHessianBoxFinset X).filter fun t =>
    (l : ℤ) ∣ t.1 ∧ (l : ℤ) ∣ (hessianForm t).1 ∧
      (l : ℤ) ∣ (hessianForm t).2.1 ∧ (l : ℤ) ∣ (hessianForm t).2.2
  -- Key algebraic fact: `l ∣ p ∧ l ∣ a ∧ l ∣ c ⟹ l ∣ r₁`
  have hdvd_r : ∀ t ∈ S, (l : ℤ) ∣ t.2.2.1 := by
    intro t ht
    obtain ⟨_, hp_dvd, ha_dvd, _, hc_dvd⟩ := Finset.mem_filter.mp ht
    rcases t with ⟨p, q₁, r₁, s⟩
    dsimp only at hp_dvd ha_dvd hc_dvd ⊢
    have hq2 : (l : ℤ) ∣ q₁ ^ 2 := by
      have : q₁ ^ 2 = (q₁ ^ 2 - p * r₁) + p * r₁ := by ring
      rw [this]
      exact dvd_add ha_dvd (dvd_mul_of_dvd_left hp_dvd r₁)
    have hq_dvd : (l : ℤ) ∣ q₁ := hl_int_prime.dvd_of_dvd_pow hq2
    have hr2 : (l : ℤ) ∣ r₁ ^ 2 := by
      have : r₁ ^ 2 = (r₁ ^ 2 - q₁ * s) + q₁ * s := by ring
      rw [this]
      exact dvd_add hc_dvd (dvd_mul_of_dvd_left hq_dvd s)
    exact hl_int_prime.dvd_of_dvd_pow hr2
  have hm := card_posHessianStep_master_le (d := l) (P₀ := P₀) (m_r := l) (m_s := 1)
    hX hl1 hl1 le_rfl hP₀_le (S := S) (Finset.filter_subset _ _)
    (fun t ht => by
      obtain ⟨htB, hp_dvd, _⟩ := Finset.mem_filter.mp ht
      refine ⟨hp_dvd, ?_⟩
      obtain ⟨k, hk⟩ := hp_dvd
      rcases t with ⟨p, q₁, r₁, s⟩
      dsimp only at hk ⊢
      have hw := posHessian_real_windows hX htB
      have hlZ_pos : (0 : ℤ) < (l : ℤ) := by omega
      have hk_nn : 0 ≤ k := by nlinarith [hw.1]
      have hk_R : (k : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / (l : ℝ) := by
        rw [le_div_iff₀ hl_pos, mul_comm]
        have : (l : ℝ) * (k : ℝ) = (p : ℝ) := by exact_mod_cast hk.symm
        rw [this]; exact hw.2.1
      have hk_fl : k.toNat ≤ P₀ := Nat.le_floor (by
        have : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nn
        rw [this]; exact hk_R)
      have hk_Z : (k : ℤ) ≤ (P₀ : ℤ) := by
        rw [← Int.toNat_of_nonneg hk_nn]; exact_mod_cast hk_fl
      rw [hk]
      exact mul_le_mul_of_nonneg_left hk_Z hlZ_pos.le)
    (fun t₁ ht₁ t₂ ht₂ _ _ => dvd_sub (hdvd_r t₁ ht₁) (hdvd_r t₂ ht₂))
    (fun _ _ _ _ _ _ _ => one_dvd _)
  simp only [Nat.cast_one, mul_one] at hm
  have hmain : ((l : ℝ) * (P₀ : ℝ)) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) ≤ (X : ℝ) := by
    calc ((l : ℝ) * (P₀ : ℝ)) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6)
        ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hP₀_le (by norm_num))
            (by positivity)
      _ = (X : ℝ) := by rw [← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos]; norm_num
  have h1 : 2000 * (((l : ℝ) * (P₀ : ℝ)) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6)) /
      ((l : ℝ) * (l : ℝ)) ≤ 2000 * (X : ℝ) / (l : ℝ) ^ 2 := by
    rw [show (l : ℝ) * (l : ℝ) = (l : ℝ) ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h2 : 300 * (X : ℝ) ^ ((3 : ℝ) / 4) * (1 / ((l : ℝ) * (l : ℝ)) + 1 / (l : ℝ)) ≤
      600 * (X : ℝ) ^ ((3 : ℝ) / 4) / (l : ℝ) := by
    have hll : 1 / ((l : ℝ) * (l : ℝ)) ≤ 1 / (l : ℝ) :=
      one_div_le_one_div_of_le hl_pos (by nlinarith [show (1 : ℝ) ≤ (l : ℝ) by exact_mod_cast hl1])
    have : 300 * (X : ℝ) ^ ((3 : ℝ) / 4) * (1 / ((l : ℝ) * (l : ℝ)) + 1 / (l : ℝ)) ≤
        300 * (X : ℝ) ^ ((3 : ℝ) / 4) * (1 / (l : ℝ) + 1 / (l : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [show 300 * (X : ℝ) ^ ((3 : ℝ) / 4) * (1 / (l : ℝ) + 1 / (l : ℝ)) =
      600 * (X : ℝ) ^ ((3 : ℝ) / 4) / (l : ℝ) by ring]
  have h3 : 20 * (X : ℝ) ^ ((1 : ℝ) / 2) / (l : ℝ) ≤
      20 * (X : ℝ) ^ ((3 : ℝ) / 4) / (l : ℝ) := by
    apply div_le_div_of_nonneg_right _ hl_pos.le
    have : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    linarith
  change (S.card : ℝ) ≤ _
  linarith [show 600 * (X : ℝ) ^ ((3 : ℝ) / 4) / (l : ℝ) +
      20 * (X : ℝ) ^ ((3 : ℝ) / 4) / (l : ℝ) =
      620 * (X : ℝ) ^ ((3 : ℝ) / 4) / (l : ℝ) by ring]
