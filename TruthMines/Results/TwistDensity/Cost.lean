module

public import TruthMines.Results.TwistDensity.Block

/-! # Balancing the two terms of the hybrid large sieve -/

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDensity

open HybridDensity Finset

variable {B : Box} {σ X Y δ : ℝ} {u : ArithmeticFunction ℝ}

/-- The shorter endpoint controls the character cost. The longer one
controls the diagonal cost. -/
structure Balance (B : Box) (σ X Y : ℝ) : Prop where
  lower : 1 / 2 < σ
  upper : σ ≤ 1
  start : 1 ≤ X
  order : X ≤ Y
  price : B.L * B.H ≤ X ^ (2 * σ - 1) * Y ^ (2 - 2 * σ)

theorem Balance.coeff (h : Balance B σ X Y) {n : ℝ} (hx : X ≤ n) (hy : n ≤ Y) :
    (n + B.L * (B.H + 1)) * n ^ (1 - 2 * σ) ≤ 3 * Y ^ (2 - 2 * σ) := by
  have hX := h.start
  have hY : 0 < Y := by linarith [h.start]
  have hn : 0 < n := by linarith
  have hL := B.one_le
  have hH := B.width
  have hd : n * n ^ (1 - 2 * σ) ≤ Y ^ (2 - 2 * σ) := by
    calc
      _ = n ^ (2 - 2 * σ) := by
        rw [show 2 - 2 * σ = 1 + (1 - 2 * σ) by ring,Real.rpow_add hn,Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow hn.le hy (by linarith [h.upper])
  have hp : B.L * B.H ≤ n ^ (2 * σ - 1) * Y ^ (2 - 2 * σ) :=
    h.price.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by linarith) hx (by linarith [h.lower])) (by positivity))
  have he : B.L * B.H * n ^ (1 - 2 * σ) ≤ Y ^ (2 - 2 * σ) := by
    refine (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ n ^ (1 - 2 * σ))).trans_eq ?_
    rw [mul_right_comm, ← Real.rpow_add hn, show 2 * σ - 1 + (1 - 2 * σ) = 0 by ring,
      Real.rpow_zero, one_mul]
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH (by linarith : 0 ≤ B.L)) (by positivity : 0 ≤ n ^ (1-2*σ))
  linarith

def envelope (u : ArithmeticFunction ℝ) (δ : ℝ) :=
  3 * (1 + 1 / δ) ^ 4 * ∑' n : ℕ, (u n) ^ 2 / (n : ℝ) ^ (1 + δ)

theorem envelope_nonneg (u : ArithmeticFunction ℝ) (δ : ℝ) : 0 ≤ envelope u δ := by
  have hs : 0 ≤ ∑' n : ℕ, (u n) ^ 2 / (n : ℝ) ^ (1 + δ) := tsum_nonneg fun _ => by positivity
  unfold envelope
  positivity

private theorem cost_term (h : Balance B σ X Y) (hδ : 0 < δ)
    {n U v : ℝ} (hx : X ≤ n) (hy : n ≤ Y) (hv : 0 ≤ v)
    (hb : v ≤ U * (1 + Real.log n) ^ 2) (hU : 0 ≤ U) :
    (n + B.L * (B.H + 1)) * v ^ 2 * n ^ (-2 * σ) ≤
    3 * (1 + 1 / δ) ^ 4 * Y ^ (2 - 2 * σ + 5 * δ) * (U ^ 2 / n ^ (1 + δ)) := by
  have hX := h.start
  have hn : 0 < n := by linarith
  have hY : 0 < Y := by linarith
  have hL := B.one_le
  have hH := B.width
  have hl : 1 + Real.log n ≤ (1 + 1 / δ) * n ^ δ := by
    rw [add_mul, one_mul, one_div, inv_mul_eq_div]
    linarith [Real.one_le_rpow (hX.trans hx) hδ.le, Real.log_le_rpow_div hn.le hδ]
  have ht : v ≤ U * ((1 + 1 / δ) * n ^ δ) ^ 2 :=
    hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by linarith [Real.log_nonneg (hX.trans hx)]) hl 2) hU)
  calc
    _ ≤ (n + B.L * (B.H + 1)) * (U * ((1 + 1 / δ) * n ^ δ) ^ 2) ^ 2 * n ^ (-2 * σ) := by
      gcongr
    _ = ((n + B.L * (B.H + 1)) * n ^ (1 - 2 * σ)) *
        (1 + 1 / δ) ^ 4 * n ^ (5 * δ) * (U ^ 2 / n ^ (1 + δ)) := by
      rw [show 1 - 2 * σ = 1 + (-2 * σ) by ring, Real.rpow_add hn,
        Real.rpow_add hn, Real.rpow_one, show n ^ (5 * δ) = (n ^ δ) ^ 5 by rw [mul_comm (5:ℝ)]; simpa using Real.rpow_mul_natCast hn.le δ 5]
      field_simp
    _ ≤ 3 * Y ^ (2 - 2 * σ) * (1 + 1 / δ) ^ 4 * Y ^ (5 * δ) *
        (U ^ 2 / n ^ (1 + δ)) := by
      have hc := h.coeff hx hy
      gcongr
    _ = _ := by rw [Real.rpow_add hY]; ring

theorem cost_le (h : Balance B σ X Y) (hδ : 0 < δ) (hu : finiteMean u)
    (N : ℕ) (a : ℕ → ℂ)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ u n * (1 + Real.log n) ^ 2)
    (hr : ∀ n : ℕ, a n ≠ 0 → X ≤ (n : ℝ) ∧ (n : ℝ) ≤ Y) :
    cost B N σ a ≤ envelope u δ * Y ^ (2 - 2 * σ + 5 * δ) := by
  have hY := h.start.trans h.order
  unfold envelope
  rw [mul_right_comm _ (∑' _, _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((hu δ hδ).sum_le_tsum (Icc 1 N) (fun _ _ => by positivity)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  by_cases ha : a n = 0
  · rw [ha,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul]
    positivity
  have h1 := (mem_Icc.mp hn).1
  have hl := hb n h1
  have hp : 0 < u n := pos_of_mul_pos_left ((norm_pos_iff.mpr ha).trans_le hl) (sq_nonneg _)
  exact cost_term h hδ (hr n ha).1 (hr n ha).2 (norm_nonneg _) hl hp.le

end TruthMines.Results.TwistDensity
