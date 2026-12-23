import TruthMines.InhomogeneousLandauCoulomb.Positivity
import TruthMines.InhomogeneousLandauCoulomb.Scaling

/-!
# Self-similar profiles with `b > 0` have slowly decaying velocity tails

* `selfSimilar_lower_bound`: for `b > 0` a self-similar profile with bounded potential is at least
  `c / (1 + |y|^{1/(1+b)} + |w|^{1/b})`.
* `selfSimilar_moment_infinite`: its velocity moment of order `k` is infinite if `b (k+3) ≥ 1`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace TruthMines.LandauCoulomb

/-- The self-similar ansatz with blow-up at time `0` and point `(0, 0)`. -/
def selfSimilar (b : ℝ) (g : V → V → ℝ) : ℝ → V → V → ℝ := fun t x v =>
  (-t)⁻¹ * g (((-t) ^ (1 + b))⁻¹ • x) (((-t) ^ b)⁻¹ • v)

/-- **Forced slow decay for `b > 0`.** If a positive profile `g` with bounded potential defines an
exact self-similar classical solution with `b > 0`, then `g` decays at most like
`|y|^{-1/(1+b)}` in space and `|w|^{-1/b}` in velocity. -/
theorem selfSimilar_lower_bound {b : ℝ} (hb : 0 < b) {g : V → V → ℝ} (hg : ∀ y w, 0 < g y w)
    (hf : IsClassicalSolutionOn (Iio 0) (selfSimilar b g)) {M : ℝ}
    (hM : ∀ y w, potential (g y) w ≤ M) :
    ∃ c > 0, ∀ y w, c / (1 + ‖y‖ ^ (1 / (1 + b)) + ‖w‖ ^ (1 / b)) ≤ g y w := by
  have hM0 : 0 ≤ M := (integral_nonneg fun u => by
    have := (hg 0 u).le
    positivity).trans (hM 0 0)
  have hpot : ∀ t < 0, ∀ x v, potential (selfSimilar b g t x) v ≤ M * (-t) ^ (2 * b - 1) := by
    intro t ht x v
    have hτ : 0 < -t := by linarith
    have h1 := potential_scaling (g (((-t) ^ (1 + b))⁻¹ • x)) (c := (-t)⁻¹)
      (Real.rpow_pos_of_pos hτ b) v
    have h2 : (-t)⁻¹ * ((-t) ^ b) ^ 2 = (-t) ^ (2 * b - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le, ← Real.rpow_neg_one, ← Real.rpow_add hτ]
      congr 1
      push_cast
      ring
    calc potential (selfSimilar b g t x) v
        = (-t) ^ (2 * b - 1) * potential (g (((-t) ^ (1 + b))⁻¹ • x)) (((-t) ^ b)⁻¹ • v) := by
          rw [← h2]; exact h1
      _ ≤ (-t) ^ (2 * b - 1) * M := by gcongr; exact hM _ _
      _ = _ := mul_comm _ _
  let L : ℝ → ℝ := fun t => -(M / (2 * b)) * (-t) ^ (2 * b)
  have hL : ∀ t < 0, HasDerivAt L (M * (-t) ^ (2 * b - 1)) t := by
    intro t ht
    have h1 := ((hasDerivAt_id t).neg.rpow_const (p := 2 * b)
      (Or.inl (by simpa using ht.ne))).const_mul (-(M / (2 * b)))
    refine h1.congr_deriv ?_
    field_simp
    rfl
  obtain ⟨c, hc, hbound⟩ := (hf.mono (show Ico (-1 : ℝ) 0 ⊆ Iio 0 from fun t ht => ht.2)
    ).exists_pos_lower_bound (by norm_num) (fun x v => by simpa [selfSimilar] using hg x v)
    (fun t ht => hL t ht.2)
    (fun t ht => (hL t ht.2).continuousAt.continuousWithinAt) (J := M / (2 * b))
    (fun t ht => by
      have h1 : 0 ≤ (-t) ^ (2 * b) := Real.rpow_nonneg (by linarith [ht.2]) _
      have h2 : 0 ≤ M / (2 * b) := by positivity
      simp only [L, neg_neg, Real.one_rpow]
      nlinarith)
    (fun t ht x v => hpot t ht.2 x v) 1 1
  refine ⟨c, hc, fun y w => ?_⟩
  set D : ℝ := 1 + ‖y‖ ^ (1 / (1 + b)) + ‖w‖ ^ (1 / b) with hD
  have hy0 : 0 ≤ ‖y‖ ^ (1 / (1 + b)) := by positivity
  have hw0 : 0 ≤ ‖w‖ ^ (1 / b) := by positivity
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  have hτ : 0 < D⁻¹ := by positivity
  have hpow : ∀ (s : ℝ) (a : V), 0 < s → ‖a‖ ^ (1 / s) ≤ D → ‖(D⁻¹ ^ s) • a‖ ≤ 1 := by
    intro s a hs ha
    have h1 : ‖a‖ ≤ D ^ s := by
      calc ‖a‖ = (‖a‖ ^ (1 / s)) ^ s := by
            rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hs.ne', Real.rpow_one]
        _ ≤ D ^ s := by gcongr
    have h2 : 0 < D ^ s := by positivity
    rw [norm_smul, Real.inv_rpow hD0.le, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_le_iff₀ h2]
    simpa using h1
  have h1 := hbound (-D⁻¹) ⟨by simpa using inv_le_one_of_one_le₀ hD1, by simpa using hD0⟩
    ((D⁻¹ ^ (1 + b)) • y) ((D⁻¹ ^ b) • w) (hpow _ y (by linarith) (by linarith))
    (hpow _ w hb (by linarith))
  simp only [selfSimilar, neg_neg, smul_smul, inv_inv] at h1
  rw [inv_mul_cancel₀ (by positivity), inv_mul_cancel₀ (by positivity), one_smul, one_smul] at h1
  rw [div_le_iff₀ hD0]
  linarith

/-- **Infinite moments.** Under the same hypotheses the velocity moment of order `k` of the profile
is infinite at every point `y` as soon as `b (k + 3) ≥ 1`: the density for `b ≥ 1/3`, the energy
for `b ≥ 1/5`. In particular no profile with `b > 0` has rapidly decaying velocity tails. -/
theorem selfSimilar_moment_infinite {b : ℝ} (hb : 0 < b) {g : V → V → ℝ} (hg : ∀ y w, 0 < g y w)
    (hf : IsClassicalSolutionOn (Iio 0) (selfSimilar b g)) {M : ℝ}
    (hM : ∀ y w, potential (g y) w ≤ M) {k : ℝ} (hk : 0 ≤ k) (hbk : 1 ≤ b * (k + 3)) (y : V) :
    ¬ Integrable fun w => ‖w‖ ^ k * g y w := by
  obtain ⟨c, hc, hlow⟩ := selfSimilar_lower_bound hb hg hf hM
  intro hint
  have hA : 0 < 1 + ‖y‖ ^ (1 / (1 + b)) := by positivity
  refine not_integrable_tail hb hbk hA hc (hint.mono' ?_ (ae_of_all _ fun w => ?_))
  · refine Continuous.aestronglyMeasurable ?_
    have h1 : Continuous fun w : V => ‖w‖ ^ k :=
      continuous_norm.rpow_const fun _ => Or.inr hk
    have h2 : Continuous fun w : V => ‖w‖ ^ (1 / b) :=
      continuous_norm.rpow_const fun _ => Or.inr (by positivity)
    exact h1.mul (continuous_const.div (continuous_const.add h2) fun w => by positivity)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    exact hlow y w

end TruthMines.LandauCoulomb
