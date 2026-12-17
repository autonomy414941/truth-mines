module

public import TruthMines.SphericalAging.Slices

/-!
# Eliminating quadratic errors by simultaneous bisection
-/

@[expose] public section

open Filter Set Real Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalAging

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m : ℕ} {a b s t : ℝ} {x y g j : H}


/-- A quadratic error in any continuous clock can be removed by refinement.
No regularity of the quantity being bounded is required. -/
theorem refine {f w : ℝ → ℝ} (hab : a ≤ b) (hw : Continuous w)
    (K : ℝ)
    (step : ∀ s t, a ≤ s → s ≤ t → t ≤ b → f t - f s ≤ K * (w t - w s)^2)
    (hm : Monotone w) : f b ≤ f a := by
  have aux (n : ℕ) : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      f t - f s ≤ (1/2 : ℝ)^n * (K * (w t - w s)^2) := by
    induction n with
    | zero => simpa using step
    | succ n ih =>
      intro s t hs hst ht
      obtain ⟨u, ⟨hsu,hut⟩, hu⟩ :=
        intermediate_value_Icc hst hw.continuousOn
          (show (w s + w t)/2 ∈ Icc (w s) (w t) from
            ⟨by linarith [hm hst], by linarith [hm hst]⟩)
      have e := ih s u hs hsu (hut.trans ht)
      have e' := ih u t (hs.trans hsu) hut ht
      rw [hu] at e e'
      rw [pow_succ]
      linarith
  by_contra! h
  have hp := sub_pos.mpr h
  have hK : 0 < K * (w b - w a)^2 :=
    hp.trans_le (step a b le_rfl hab le_rfl)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (div_pos hp hK) (show (1/2 : ℝ) < 1 by norm_num)
  exact (not_lt.mpr (aux n a b le_rfl hab le_rfl)) ((lt_div_iff₀ hK).mp hn)

theorem power_upper (n : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) :
    b^n - a^n ≤ n * b^(n-1) * (b-a) := by
  rw [← geom_sum₂_mul]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hab)
  calc
    _ ≤ ∑ _i ∈ Finset.range n, b^(n-1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hb := ha.trans hab
      convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab (n-1-i))
        (pow_nonneg hb i) using 1
      rw [← pow_add, show i + (n-1-i) = n-1 by omega]
    _ = _ := by simp

theorem power_lower (n : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) :
    n * a^(n-1) * (b-a) ≤ b^n - a^n := by
  rw [← geom_sum₂_mul]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hab)
  calc
    _ = ∑ _i ∈ Finset.range n, a^(n-1) := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      convert mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab i)
        (pow_nonneg ha (n-1-i)) using 1
      rw [← pow_add, show i + (n-1-i) = n-1 by omega]

/-- Sharp normalized energy level for a pure spin of order m+1. -/
def cap (m : ℕ) : ℝ := 2 * √(m:ℝ) / (m+1 : ℝ)

theorem cap_pos (hm : 1 ≤ m) : 0 < cap m := by
  have : 0 < m := hm
  unfold cap
  positivity

theorem power_step (m : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) :
    cap m * (b^(m+1) - a^(m+1)) ≥ 2 * √(m:ℝ) * a^m * (b-a) := by
  have e := power_lower (m+1) ha hab
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at e
  unfold cap
  rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg m)]

theorem square_power (m : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (b^2)^m - (a^2)^m ≤ (√(m:ℝ) * b^(m-1))^2 * (b^2-a^2) := by
  rw [mul_pow, Real.sq_sqrt (by positivity), show (b^(m-1))^2 = (b^2)^(m-1) by
    rw [← pow_mul, ← pow_mul, mul_comm]]
  exact power_upper m (sq_nonneg _) (by gcongr)
