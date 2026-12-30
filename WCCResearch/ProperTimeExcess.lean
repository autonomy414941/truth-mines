module
public import WCCResearch.TraceBudget

/-!
# The uniform excess bound from the finite flux estimate

The radius function is the cube root of strict superlevel volume.
No continuity in the height variable is required.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Flow

/-- Lower bound for the time truncation loss with δ = ε/48,
the initial time chosen large and the tail cost at most ε/12. -/
theorem retained_mass {ε d y : ℝ} (_he : 0 < ε) (he' : ε ≤ 1)
    (hd : 0 ≤ d) (hle : d ≤ ε / 48) (ht : 1 - ε / 12 ≤ y) :
    1 - ε / 6 ≤ (1 - ε / 48) * y / (1 + d)^3 := by
  have h : 1 - 3*d ≤ 1 / (1 + d)^3 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [show 0 ≤ d^2 * (6 + 8*d + 3*d^2) by positivity]
  have h₁ : 0 < 1 - ε / 48 := by linarith
  have h₂ : 0 < 1 - ε / 12 := by linarith
  have h₃ : 0 < 1 - ε / 16 := by linarith
  calc
    1 - ε / 6 ≤ (1 - ε / 48) * (1 - ε / 12) * (1 - ε / 16) := by
      nlinarith only [show 0 ≤ ε^2 * (76 - ε) by
        exact mul_nonneg (sq_nonneg _) (by linarith)]
    _ ≤ (1 - ε / 48) * y * (1 / (1 + d)^3) := by
      have hy : 0 < y := h₂.trans_le ht
      exact mul_le_mul (mul_le_mul_of_nonneg_left ht h₁.le)
        (show 1 - ε / 16 ≤ 1 / (1+d)^3 by linarith) h₃.le (mul_nonneg h₁.le hy.le)
    _ = _ := by ring

theorem radius_shrink {ε r s : ℝ} (_he : 0 < ε) (he' : ε ≤ 1) (hr : 0 ≤ r)
    (h : (1 - ε / 6) * s^2 ≤ (1 - ε / 3) * r^2) :
    s ≤ (1 - ε / 12) * r := by
  have h₁ : 0 < 1 - ε / 6 := by linarith
  have h₂ : 0 ≤ 1 - ε / 12 := by linarith
  have h₃ : 1 - ε / 3 ≤ (1 - ε / 6) * (1 - ε / 12)^2 := by
    nlinarith only [show 0 ≤ ε^2 * (30 - ε) from
      mul_nonneg (sq_nonneg _) (by linarith)]
  have h₄ : s^2 ≤ ((1 - ε / 12)*r)^2 := by
    rw [mul_pow]
    apply le_of_mul_le_mul_left _ h₁
    rw [← mul_assoc (1 - ε / 6)]
    exact h.trans (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _))
  nlinarith [mul_nonneg h₂ hr]

/-- Finite termination in the limit, valid for discontinuous distribution functions. -/
theorem extinct {r : ℝ → ℝ} {a L q : ℝ} (ha : Antitone r) (hr : ∀ t, 0 ≤ r t)
    (hL : 0 < L) (hq : 0 ≤ q) (hq' : q < 1)
    (hstep : ∀ t ≥ a, 0 < r t → r (t + L * r t) ≤ q * r t) :
    r (a + L * r a / (1 - q)) = 0 := by
  have hd : 0 < 1 - q := sub_pos.mpr hq'
  let z := a + L * r a / (1 - q)
  have reach : ∀ n : ℕ, ∃ t : ℝ, a ≤ t ∧ t + L * r t / (1-q) ≤ z ∧
      r t ≤ q^n * r a := by
    intro n
    induction n with
    | zero => exact ⟨a,le_rfl,le_rfl,by simp⟩
    | succ n ih =>
      obtain ⟨t,hat,htz,ht⟩ := ih
      have hs : r (t + L * r t) ≤ q * r t := by
        rcases (hr t).eq_or_lt with h0 | hpos
        · simp [← h0]
        · exact hstep t hat hpos
      refine ⟨t + L * r t, hat.trans (le_add_of_nonneg_right (mul_nonneg hL.le (hr t))), ?_, ?_⟩
      · calc
          _ ≤ t + L * r t + L * (q * r t) / (1-q) := by gcongr
          _ = t + L * r t / (1 - q) := by field_simp; ring
          _ ≤ _ := htz
      · rw [pow_succ', mul_assoc]
        exact hs.trans (mul_le_mul_of_nonneg_left ht hq)
  have hz : ∀ n : ℕ, r z ≤ q^n * r a := by
    intro n
    obtain ⟨t,_,htz,ht⟩ := reach n
    have htz' : t ≤ z :=
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg hL.le (hr t)) hd.le)).trans htz
    exact (ha htz').trans ht
  have hlim : Tendsto (fun n : ℕ => q ^ n * r a) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const (r a)
  exact le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hz)) (hr _)

/-- In the application B = I C₃, a = boundary maximum + L times the
cube root of the domain volume. The input hflux is the scalar estimate
from the two changes of variables, at the specified truncation. -/
theorem excess {r : ℝ → ℝ} {a L B M ε H : ℝ} (ha : Antitone r)
    (hr : ∀ t, 0 ≤ r t) (hp : ∀ t ≥ a, t < H → 0 < r t)
    (hL : 0 < L) (hB : 0 < B) (he : 0 < ε) (he' : ε ≤ 1)
    (hm : M ≤ 4 * B^3 * (1 - ε))
    (hflux : ∀ t ≥ a, 0 < r t → ∃ d y : ℝ, 0 ≤ d ∧ d ≤ ε / 48 ∧ 1 - ε / 12 ≤ y ∧
      B * ((1 - ε / 48) * y / (1 + d)^3) * r (t + L*r t)^2 ≤
          (2*B / 3 + M / (27 * (2 * B / 3)^2)) * r t^2) :
    H ≤ a + L * r a * (12 / ε) := by
  have hq : 0 ≤ 1 - ε / 12 := by linarith
  have hs : ∀ t ≥ a, 0 < r t → r (t + L*r t) ≤ (1 - ε/12) * r t := by
    intro t hat hrt
    obtain ⟨d,y,hd,hle,ht,h⟩ := hflux t hat hrt
    apply radius_shrink he he' hrt.le
    apply le_of_mul_le_mul_left _ hB
    rw [← mul_assoc, ← mul_assoc B (1 - ε / 3)]
    refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right (trial_slack hB hm) (sq_nonneg _)))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (retained_mass he he' hd hle ht) hB.le) (sq_nonneg _)
  have hx := extinct ha hr hL hq (by linarith) hs
  rw [show L * r a / (1 - (1 - ε/12)) = L * r a * (12 / ε) by
    rw [sub_sub_cancel]
    ring] at hx
  by_contra! hn
  exact (hp _ (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg hL.le (hr a)) (by positivity))) hn).ne' hx

end TruthMines.Results.WeakCosmicCensorship.Weighted.Flow
