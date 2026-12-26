module

public import TruthMines.Results.CyclicTripleBasis.Statement

/-! # Integer widths for the exceptional classes -/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis

private lemma round_cube (n : ℕ) : ∃ r : ℕ, n ≤ r ^ 3 ∧ r ^ 3 ≤ 8 * n := by
  have H : ∃ r : ℕ, n ≤ r ^ 3 := ⟨n, Nat.le_self_pow (by decide : 3 ≠ 0) _⟩
  let r := Nat.find H
  refine ⟨r, Nat.find_spec H, ?_⟩
  by_cases h : r ≤ 1
  · by_cases hn : n = 0
    · have h0 : r ≤ 0 := Nat.find_min' H (by simp [hn])
      simp [Nat.eq_zero_of_le_zero h0]
    · have := Nat.pow_le_pow_left h 3
      omega
  · have hh : (r-1)^3 < n := lt_of_not_ge (Nat.find_min H (m := r-1) (by change r-1 < r; omega))
    calc
      _ ≤ (2 * (r-1))^3 := Nat.pow_le_pow_left (by omega) _
      _ ≤ 8 * n := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hh.le

lemma repair_widths {h g X M : ℕ} (hh : 0 < h) (hg : 0 < g) (hx : h ≤ X)
    (hm : M ≤ g * X ^ 3) :
    ∃ r a c : ℕ, r ^ 3 ≤ 8 * (h * g) ∧ 0 < a ∧ M ≤ a * a * c ∧
      a + a + h * c ≤ 4 * r * X := by
  obtain ⟨r, hr, hr'⟩ := round_cube (h * g)
  have hr0 : 0 < r := by
    by_contra! h0
    have := Nat.mul_pos hh hg
    rw [Nat.eq_zero_of_le_zero h0] at hr
    omega
  have hX : 0 < X := hh.trans_le hx
  let b := g * X / (r * r)
  refine ⟨r, r * X, b + 1, hr', by positivity, ?_, ?_⟩
  · have hc : g * X < (r * r) * (b + 1) :=
      by
        rw [mul_comm (r * r), ← Nat.div_lt_iff_lt_mul (by positivity : 0 < r * r)]
        exact Nat.lt_succ_self _
    apply hm.trans
    calc
      g * X ^ 3 = g * X * X ^ 2 := by ring
      _ ≤ (r * r) * (b + 1) * X ^ 2 := Nat.mul_le_mul_right _ hc.le
      _ = _ := by ring
  · have hb : h * b ≤ r * X := by
      apply le_of_mul_le_mul_right _ (show 0 < r * r by positivity)
      calc
        _ = h * (b * (r * r)) := by ring
        _ ≤ h * (g * X) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
        _ ≤ r ^ 3 * X := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hr
        _ = _ := by ring
    have hrx : h ≤ r * X := hx.trans (Nat.le_mul_of_pos_left _ hr0)
    rw [mul_add h, mul_one]
    nlinarith

lemma add_budget {q u v t : ℕ} (ht : 0 < t) (hu : u ^ 3 ≤ t ^ 3 * q)
    (hv : v ^ 3 ≤ q) : (u + v) ^ 3 ≤ (t + 1) ^ 3 * q := by
  let z := max u (t * v)
  have hz : z ^ 3 ≤ t ^ 3 * q := by
    rcases le_total u (t * v) with h | h
    · unfold z
      rw [max_eq_right h, mul_pow]
      exact Nat.mul_le_mul_left _ hv
    · unfold z
      rwa [max_eq_left h]
  have h1 : t * (u + v) ≤ (t + 1) * z := by
    have hu' : u ≤ z := le_max_left _ _
    have hv' : t * v ≤ z := le_max_right _ _
    nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < t ^ 3 by positivity)
  calc
    _ = (t * (u + v)) ^ 3 := (mul_pow _ _ _).symm
    _ ≤ ((t + 1) * z) ^ 3 := Nat.pow_le_pow_left h1 _
    _ = (t+1) ^ 3 * z ^ 3 := mul_pow _ _ _
    _ ≤ (t+1) ^ 3 * (t ^ 3 * q) := Nat.mul_le_mul_left _ hz
    _ = _ := by ring

end TruthMines.Results.CyclicTripleBasis
