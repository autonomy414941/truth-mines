module

public import TruthMines.Results.FixedOrderBases.Statement

/-! # Integer widths for the exceptional classes -/

@[expose] public section

namespace TruthMines.Results.FixedOrderBases

private lemma round_power (n k : ℕ) (hn : 0 < n) :
    ∃ r : ℕ, n ≤ r ^ (k+1) ∧ r ^ (k+1) ≤ 2 ^ (k+1) * n := by
  have H : ∃ r : ℕ, n ≤ r ^ (k+1) := ⟨n, Nat.le_self_pow (Nat.succ_ne_zero _) _⟩
  let r := Nat.find H
  refine ⟨r, Nat.find_spec H, ?_⟩
  by_cases h : r ≤ 1
  · have := Nat.pow_le_pow_left h (k+1)
    rw [one_pow] at this
    exact this.trans (Nat.mul_pos (by positivity) hn)
  · have hh : (r-1)^(k+1) < n := lt_of_not_ge (Nat.find_min H (m := r-1) (by change r-1 < r; omega))
    calc
      _ ≤ (2 * (r-1))^(k+1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hh.le

lemma repair_widths {k h g X M : ℕ} (hh : 0 < h) (hg : 0 < g) (hx : h ≤ X)
    (hm : M ≤ g * X ^ (k+1)) :
    ∃ r a c : ℕ, r ^ (k+1) ≤ 2 ^ (k+1) * (h * g) ∧ 0 < a ∧ M ≤ a ^ k * c ∧
      k * a + h * c ≤ (k+2) * r * X := by
  obtain ⟨r, hr, hr'⟩ := round_power (h * g) k (Nat.mul_pos hh hg)
  have hr0 : 0 < r := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, zero_pow (Nat.succ_ne_zero _)] at hr
    exact (Nat.mul_pos hh hg).not_ge hr
  have hX : 0 < X := hh.trans_le hx
  let b := g * X / r ^ k
  refine ⟨r, r * X, b + 1, hr', by positivity, ?_, ?_⟩
  · have hc : g * X < r ^ k * (b + 1) := by
      rw [mul_comm (r ^ k), ← Nat.div_lt_iff_lt_mul (by positivity : 0 < r ^ k)]
      exact Nat.lt_succ_self _
    apply hm.trans
    calc
      g * X ^ (k+1) = g * X * X ^ k := by rw [pow_succ']; ring
      _ ≤ r ^ k * (b + 1) * X ^ k := Nat.mul_le_mul_right _ hc.le
      _ = _ := by rw [mul_pow]; ring
  · have hb : h * b ≤ r * X := by
      apply le_of_mul_le_mul_right _ (show 0 < r ^ k by positivity)
      calc
        _ = h * (b * r ^ k) := by ring
        _ ≤ h * (g * X) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
        _ ≤ r ^ (k+1) * X := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hr
        _ = _ := by rw [pow_succ]; ring
    have hrx : h ≤ r * X := hx.trans (Nat.le_mul_of_pos_left _ hr0)
    rw [mul_add h, mul_one]
    nlinarith

lemma add_budget {k q u v t : ℕ} (ht : 0 < t) (hu : u ^ k ≤ t ^ k * q)
    (hv : v ^ k ≤ q) : (u + v) ^ k ≤ (t + 1) ^ k * q := by
  let z := max u (t * v)
  have hz : z ^ k ≤ t ^ k * q := by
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
  apply le_of_mul_le_mul_left _ (show 0 < t ^ k by positivity)
  calc
    _ = (t * (u + v)) ^ k := (mul_pow _ _ _).symm
    _ ≤ ((t + 1) * z) ^ k := Nat.pow_le_pow_left h1 _
    _ = (t+1) ^ k * z ^ k := mul_pow _ _ _
    _ ≤ (t+1) ^ k * (t ^ k * q) := Nat.mul_le_mul_left _ hz
    _ = _ := by ring

end TruthMines.Results.FixedOrderBases
