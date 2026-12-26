module

public import TruthMines.Results.CyclicTripleBasis.LiftBound
public import TruthMines.Results.CyclicTripleBasis.Sandwich

/-! # Passing to the counting constant at every sufficiently large degree -/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis

private lemma absorb (d k : ℕ) {u v : ℝ} (hu : 0 < u) (hv : u < v) :
    ∃ n : ℕ, ∀ L : ℕ, n < L → u * ((L : ℝ) + k) ^ d ≤ v * (L : ℝ) ^ d := by
  have v0 := hu.trans hv
  let δ := 1 - u / v
  have hd : 0 < δ := sub_pos.mpr ((div_lt_one v0).mpr hv)
  obtain ⟨n, hn⟩ := exists_nat_gt ((d : ℝ) * k / δ)
  refine ⟨n, fun L hL => ?_⟩
  have h : (0 : ℝ) < L := by exact_mod_cast (Nat.zero_le n).trans_lt hL
  have hx : (d : ℝ) * ((L : ℝ) + k - L) ≤ δ * (L + k) := by
    rw [add_sub_cancel_left, mul_comm δ]
    rw [div_lt_iff₀ hd] at hn
    have := (Nat.cast_lt (α := ℝ)).mpr hL
    exact hn.le.trans (mul_le_mul_of_nonneg_right (by linarith) hd.le)
  have he := power_fraction (by positivity) h.le hx
  rw [show 1 - δ = u / v by unfold δ; ring, div_mul_eq_mul_div, div_le_iff₀ v0,
    mul_comm _ v] at he
  exact he

theorem choose_labels {u : ℝ} (hu : 6 < u) :
    ∃ t : ℕ, 3 ≤ t ∧ (t + 1 : ℝ) ^ 3 ≤ u * t.choose 3 := by
  obtain ⟨n, hn⟩ := absorb 3 3 (by norm_num : (0 : ℝ) < 6) hu
  let m := n + 1
  let t := m + 2
  have hx : m ^ 3 ≤ 6 * t.choose 3 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose t 3
    rw [show Nat.factorial 3 = 6 by decide] at h
    rw [← h, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_zero, mul_one]
    rw [pow_succ', pow_two]
    exact Nat.mul_le_mul (by unfold t; omega) (Nat.mul_le_mul (by unfold t; omega)
      (by unfold t; omega))
  have hm : (m : ℝ) ^ 3 ≤ 6 * (t.choose 3 : ℝ) := by exact_mod_cast hx
  have he := hn m (Nat.lt_succ_self _)
  have ht : (t : ℝ) + 1 = (m : ℝ) + (3 : ℕ) := by unfold t; push_cast; ring
  refine ⟨t, by unfold t m; omega, ?_⟩
  rw [ht]
  nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ u by linarith)]

open Design

private lemma rescale {q g L t n b p : ℕ} {u v : ℝ} (hv : 0 < v)
    (ht : (t + 1 : ℝ) ^ 3 ≤ u * g)
    (hl : u * (L + p + 1 : ℝ) ^ (dim q * 3) ≤ v * (L : ℝ) ^ (dim q * 3))
    (hn : q * (g * L ^ 3) ^ dim q ≤ n)
    (hb : b ^ 3 ≤ (t + 1) ^ 3 * q * copies q g (L+p) ^ 3) :
    (b : ℝ) ^ 3 ≤ v * n := by
  have h₁ : (b : ℝ) ^ 3 ≤ (t + 1 : ℝ) ^ 3 * q * (copies q g (L+p) : ℝ) ^ 3 := by
    exact_mod_cast hb
  have h₂ : (q : ℝ) * (g * (L : ℝ) ^ 3) ^ dim q ≤ n := by exact_mod_cast hn
  apply h₁.trans
  calc
    _ ≤ u * g * q * (copies q g (L+p) : ℝ) ^ 3 := by gcongr
    _ = (q : ℝ) * (g : ℝ) ^ dim q * (u * (L + p + 1 : ℝ) ^ (dim q * 3)) := by
      unfold copies dim
      push_cast
      rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ (g : ℝ) (q*3)]
      ring
    _ ≤ (q : ℝ) * (g : ℝ) ^ dim q * (v * (L : ℝ) ^ (dim q * 3)) := by
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    _ = v * ((q : ℝ) * (g * (L : ℝ) ^ 3) ^ dim q) := by
      rw [mul_pow, ← pow_mul, mul_comm 3 (dim q)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hv.le

theorem lift_to_constant {V S : Type} [Fintype V] [Fintype S] [Nonempty S] {q t : ℕ}
    [NeZero q] (D : Design V S q) (ht : 0 < t)
    (hV : Fintype.card V ^ 3 ≤ t ^ 3 * q)
    (hh : 512 * (hits (fun s => ¬D.good s) * Fintype.card S) ≤ (q : ℝ))
    {u v : ℝ} (hu : 0 < u) (hv : u < v) (hg : (t + 1 : ℝ) ^ 3 ≤ u * Fintype.card S) :
    ∃ N : ℕ, ∀ d ≥ N, ∃ n : ℕ, 0 < n ∧ (d : ℝ) ^ 3 ≤ v * n ∧
      ∃ B : Finset (ZMod n), B.card ≤ d ∧ IsTripleBasis B := by
  obtain ⟨p, hp, M, H⟩ := D.finite_estimate ht hV hh
  let g := Fintype.card S
  let C := (t + 1) ^ 3 * q * g ^ (q * 3)
  have hc : 0 < C := by
    have hg' : 0 < g := Fintype.card_pos
    have hq := NeZero.pos q
    unfold C
    positivity
  have he (L : ℕ) : (t + 1) ^ 3 * q * copies q g L ^ 3 = C * (L + 1) ^ (dim q * 3) := by
    unfold C copies
    rw [mul_pow (g ^ q), ← pow_mul, ← pow_mul, mul_assoc ((t+1)^3 * q)]
  obtain ⟨m, hm⟩ := absorb (dim q * 3) (p+1) hu hv
  obtain ⟨N, hN⟩ := sandwich hc hp (show 0 < dim q * 3 by unfold dim; omega) (max M (m+1))
  refine ⟨N, fun d hd => ?_⟩
  obtain ⟨L, hL, hdiv, h₁, h₂⟩ := hN d hd
  obtain ⟨n, hn, hsize, B, hB, hcard⟩ := H L (by omega) hdiv
  have hl := hm L (by omega)
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at hl
  rw [← he L] at h₁
  rw [← he (L+p)] at h₂
  exact ⟨n, hn, rescale (hu.trans hv) hg hl hsize h₂.le, B,
    (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (hcard.trans h₁), hB⟩

end TruthMines.Results.CyclicTripleBasis
