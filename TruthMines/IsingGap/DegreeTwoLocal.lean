module

public import TruthMines.IsingGap.Correlations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local hyperbolic identities for degree-at-most-two Ising backgrounds,
together with the 15-term nonnegative polynomial identity used to lower-bound
the combined endpoint responses across a zero-coupling pair on a cycle. -/

@[expose] public noncomputable section

open scoped Classical
open Finset
namespace TruthMines.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex has at most two nonzero incident couplings. -/
def MaxDegTwo (J : Bonds V) : Prop :=
  ∀ i : V, (univ.filter fun j => J i j ≠ 0).card ≤ 2

/-- Hyperbolic tangent addition formula `tanh (a + b) = (tanh a + tanh b) / (1 + tanh a * tanh b)`. -/
theorem tanh_add_eq (a b : ℝ) :
    Real.tanh (a + b) = (Real.tanh a + Real.tanh b) / (1 + Real.tanh a * Real.tanh b) := by
  have h := tanh_difference a (-b)
  rw [Real.tanh_neg, sub_neg_eq_add, sub_neg_eq_add, mul_neg, sub_neg_eq_add] at h
  have hd : 0 < 1 + Real.tanh a * Real.tanh b := by
    have h1 := abs_lt.mp (Real.abs_tanh_lt_one a)
    have h2 := abs_lt.mp (Real.abs_tanh_lt_one b)
    nlinarith
  field_simp [hd.ne']
  linarith

/-- For two spin inputs `s₁, s₂ ∈ {±1}`, `tanh (J₁ s₁ + J₂ s₂)` is an exact linear
combination of `s₁` and `s₂` (whose coefficients are nonnegative when `0 ≤ J₁` and `0 ≤ J₂`;
see `bias_linear_maxDegTwo`). -/
theorem tanh_two_spins {J₁ J₂ s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    let t₁ := Real.tanh J₁
    let t₂ := Real.tanh J₂
    Real.tanh (J₁ * s₁ + J₂ * s₂) =
      (t₁ * (1 - t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)) * s₁ +
      (t₂ * (1 - t₁ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)) * s₂ := by
  intro t₁ t₂
  have ht₁ : |t₁| < 1 := Real.abs_tanh_lt_one J₁
  have ht₂ : |t₂| < 1 := Real.abs_tanh_lt_one J₂
  have h1 : t₁ ^ 2 < 1 := by nlinarith [abs_lt.mp ht₁]
  have h2 : t₂ ^ 2 < 1 := by nlinarith [abs_lt.mp ht₂]
  have hd : 1 - t₁ ^ 2 * t₂ ^ 2 ≠ 0 := by nlinarith
  have hd_add : 1 + t₁ * t₂ ≠ 0 := by nlinarith [abs_lt.mp ht₁, abs_lt.mp ht₂]
  have hd_sub : 1 - t₁ * t₂ ≠ 0 := by nlinarith [abs_lt.mp ht₁, abs_lt.mp ht₂]
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
  · simp only [mul_one]
    rw [tanh_add_eq]
    change (t₁ + t₂) / (1 + t₁ * t₂) = _
    field_simp [hd, hd_add]; ring
  · simp only [mul_one, mul_neg, ← sub_eq_add_neg]
    rw [sub_eq_add_neg, tanh_add_eq, Real.tanh_neg]
    have h1 : (t₁ + -t₂) / (1 + t₁ * -t₂) = (t₁ - t₂) / (1 - t₁ * t₂) := by ring
    change (t₁ + -t₂) / (1 + t₁ * -t₂) = _
    rw [h1]; field_simp [hd, hd_sub]; ring
  · simp only [mul_one, mul_neg, neg_add_eq_sub]
    rw [sub_eq_add_neg, tanh_add_eq, Real.tanh_neg]
    have h1 : (t₂ + -t₁) / (1 + t₂ * -t₁) = (t₂ - t₁) / (1 - t₁ * t₂) := by ring
    change (t₂ + -t₁) / (1 + t₂ * -t₁) = _
    rw [h1]
    have hd' : 1 - t₂ ^ 2 * t₁ ^ 2 ≠ 0 := by nlinarith
    have hds' : 1 - t₂ * t₁ ≠ 0 := by nlinarith
    field_simp [hd, hd_sub, hd', hds']; ring
  · simp only [mul_neg, mul_one, ← neg_add, Real.tanh_neg]
    rw [tanh_add_eq]
    change -((t₁ + t₂) / (1 + t₁ * t₂)) = _
    field_simp [hd, hd_add]; ring

/-- For two spin inputs `s₁, s₂ ∈ {±1}`, `1 - tanh(J₁ s₁ + J₂ s₂)²` is an affine
function of `s₁ * s₂`. -/
theorem sech_sq_two_spins {J₁ J₂ s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    let t₁ := Real.tanh J₁
    let t₂ := Real.tanh J₂
    let κ₀ := (1 - t₁ ^ 2) * (1 - t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)
    let α := κ₀ * (1 + t₁ ^ 2 * t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)
    let β := κ₀ * (2 * t₁ * t₂) / (1 - t₁ ^ 2 * t₂ ^ 2)
    1 - Real.tanh (J₁ * s₁ + J₂ * s₂) ^ 2 = α - β * (s₁ * s₂) := by
  intro t₁ t₂ κ₀ α β
  have ht₁ : |t₁| < 1 := Real.abs_tanh_lt_one J₁
  have ht₂ : |t₂| < 1 := Real.abs_tanh_lt_one J₂
  have h1 : t₁ ^ 2 < 1 := by nlinarith [abs_lt.mp ht₁]
  have h2 : t₂ ^ 2 < 1 := by nlinarith [abs_lt.mp ht₂]
  have hd : 1 - t₁ ^ 2 * t₂ ^ 2 ≠ 0 := by nlinarith
  rw [tanh_two_spins hs₁ hs₂]
  change 1 - ((t₁ * (1 - t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)) * s₁ +
      (t₂ * (1 - t₁ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)) * s₂) ^ 2 = α - β * (s₁ * s₂)
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
    (simp only [α, β, κ₀]; field_simp [hd]; ring)

/-- Exact cancellation identity for the `α, β` coefficients of `sech²(J₁ s₁ + J₂ s₂)`:
`α - β * (t₁ t₂) = κ₀`. -/
theorem alpha_sub_beta_mul (t₁ t₂ : ℝ) (hd : 1 - t₁ ^ 2 * t₂ ^ 2 ≠ 0) :
    let κ₀ := (1 - t₁ ^ 2) * (1 - t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)
    let α := κ₀ * (1 + t₁ ^ 2 * t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)
    let β := κ₀ * (2 * t₁ * t₂) / (1 - t₁ ^ 2 * t₂ ^ 2)
    α - β * (t₁ * t₂) = κ₀ := by
  intro κ₀ α β
  simp only [α, β, κ₀]
  field_simp [hd]
  ring

/-- Dual cancellation identity for any factor `q` (no division by `t₁ t₂` required):
`α * (t₁ * t₂ * q) - β * q = -κ₀ * (t₁ * t₂ * q)`. -/
theorem alpha_mul_sub_beta (t₁ t₂ q : ℝ) (hd : 1 - t₁ ^ 2 * t₂ ^ 2 ≠ 0) :
    let κ₀ := (1 - t₁ ^ 2) * (1 - t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)
    let α := κ₀ * (1 + t₁ ^ 2 * t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)
    let β := κ₀ * (2 * t₁ * t₂) / (1 - t₁ ^ 2 * t₂ ^ 2)
    α * (t₁ * t₂ * q) - β * q = -κ₀ * (t₁ * t₂ * q) := by
  intro κ₀ α β
  simp only [α, β, κ₀]
  field_simp [hd]
  ring

/-- Every vertex in a `MaxDegTwo` ferromagnetic model has a linear `bias J i`
with nonnegative coefficients. -/
theorem bias_linear_maxDegTwo {J : Bonds V} (hJ : Ferromagnetic J) (hd : MaxDegTwo J) (i : V) :
    ∃ w : V → ℝ, (∀ j, 0 ≤ w j) ∧ w i = 0 ∧
      bias J i = ∑ j, w j • spin j := by
  let S := univ.filter fun j => J i j ≠ 0
  have hcard : S.card ≤ 2 := hd i
  have hi_not : i ∉ S := by simp [S, hJ.diag i]
  have hfield (x : State V) : fieldAt J i x = ∑ j ∈ S, J i j * spin j x := by
    rw [fieldAt, ← sum_filter_add_sum_filter_not univ (fun j => J i j ≠ 0)]
    have hzero : ∑ j ∈ univ.filter (fun j => ¬J i j ≠ 0), J i j * spin j x = 0 := by
      apply sum_eq_zero
      intro j hj
      simp only [mem_filter, mem_univ, true_and, not_not] at hj
      simp [hj]
    rw [hzero, add_zero]
  interval_cases hc : S.card
  · refine ⟨0, fun _ => le_rfl, rfl, ?_⟩
    ext x
    have hS : S = ∅ := card_eq_zero.mp hc
    simp [bias, hfield x, hS]
  · obtain ⟨a, ha⟩ := card_eq_one.mp hc
    have hia : i ≠ a := by
      intro h; subst h; rw [ha] at hi_not; exact hi_not (mem_singleton_self i)
    refine ⟨fun j => if j = a then Real.tanh (J i a) else 0, ?_, ?_, ?_⟩
    · intro j; dsimp only; split_ifs; exact tanh_nonneg (hJ.nonneg i a); exact le_rfl
    · simp [hia]
    · ext x
      simp only [bias, hfield x, ha, sum_singleton, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
      rw [spin_tanh, mul_comm]
  · obtain ⟨a, b, hab, hS⟩ := card_eq_two.mp hc
    have hia : i ≠ a := by
      intro h; subst h; rw [hS] at hi_not; exact hi_not (by simp)
    have hib : i ≠ b := by
      intro h; subst h; rw [hS] at hi_not; exact hi_not (by simp)
    let t₁ := Real.tanh (J i a)
    let t₂ := Real.tanh (J i b)
    have ht₁ : 0 ≤ t₁ := tanh_nonneg (hJ.nonneg i a)
    have ht₂ : 0 ≤ t₂ := tanh_nonneg (hJ.nonneg i b)
    have ht₁_lt : t₁ < 1 := (abs_lt.mp (Real.abs_tanh_lt_one _)).2
    have ht₂_lt : t₂ < 1 := (abs_lt.mp (Real.abs_tanh_lt_one _)).2
    have ht₁_sq : t₁ ^ 2 < 1 := by nlinarith
    have ht₂_sq : t₂ ^ 2 < 1 := by nlinarith
    have hden : 0 < 1 - t₁ ^ 2 * t₂ ^ 2 := by nlinarith
    let w₁ := t₁ * (1 - t₂ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)
    let w₂ := t₂ * (1 - t₁ ^ 2) / (1 - t₁ ^ 2 * t₂ ^ 2)
    have hw₁ : 0 ≤ w₁ := div_nonneg (mul_nonneg ht₁ (by linarith)) hden.le
    have hw₂ : 0 ≤ w₂ := div_nonneg (mul_nonneg ht₂ (by linarith)) hden.le
    refine ⟨fun j => (if j = a then w₁ else 0) + (if j = b then w₂ else 0), ?_, ?_, ?_⟩
    · intro j; dsimp only; split_ifs <;> linarith
    · simp [hia, hib]
    · ext x
      have hsp (k : V) : spin k x = 1 ∨ spin k x = -1 := by
        unfold spin; split_ifs <;> simp
      simp only [bias, hfield x, hS, sum_pair hab, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
      exact tanh_two_spins (hsp a) (hsp b)

/-- The 15-term positive quadratic identity underlying cycle-plus-chord gap
monotonicity: for all `cu, cv, U₁, U₂, V₁, V₂ ≥ 0` and `0 ≤ a₁, a₂ ≤ 1`,
`Su * Du + Sv * Dv ≥ 0`. -/
theorem cycle_chord_quadratic_nonneg
    {cu cv U₁ U₂ V₁ V₂ a₁ a₂ : ℝ}
    (hcu : 0 ≤ cu) (hcv : 0 ≤ cv)
    (hU₁ : 0 ≤ U₁) (hU₂ : 0 ≤ U₂) (hV₁ : 0 ≤ V₁) (hV₂ : 0 ≤ V₂)
    (ha₁0 : 0 ≤ a₁) (ha₁1 : a₁ ≤ 1) (ha₂0 : 0 ≤ a₂) (ha₂1 : a₂ ≤ 1) :
    let P := a₁ * a₂
    let Su := cu * (1 + P) + cv * (a₁ + a₂) + (U₁ + a₂ * V₁) + (U₂ + a₁ * V₂)
    let Sv := cv * (1 + P) + cu * (a₁ + a₂) + (V₁ + a₂ * U₁) + (V₂ + a₁ * U₂)
    let Du := cv * (1 - P) + (V₁ - a₂ * U₁) + (V₂ - a₁ * U₂) - cu * |a₁ - a₂|
    let Dv := cu * (1 - P) + (U₁ - a₂ * V₁) + (U₂ - a₁ * V₂) - cv * |a₁ - a₂|
    0 ≤ Su * Du + Sv * Dv := by
  have core : ∀ {c₁ c₂ u₁ u₂ v₁ v₂ x y : ℝ},
      0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ u₁ → 0 ≤ u₂ → 0 ≤ v₁ → 0 ≤ v₂ →
      0 ≤ y → y ≤ x → x ≤ 1 →
      0 ≤ (c₁ * (1 + x * y) + c₂ * (x + y) + (u₁ + y * v₁) + (u₂ + x * v₂)) *
            (c₂ * (1 - x * y) + (v₁ - y * u₁) + (v₂ - x * u₂) - c₁ * (x - y)) +
          (c₂ * (1 + x * y) + c₁ * (x + y) + (v₁ + y * u₁) + (v₂ + x * u₂)) *
            (c₁ * (1 - x * y) + (u₁ - y * v₁) + (u₂ - x * v₂) - c₂ * (x - y)) := by
    intro c₁ c₂ u₁ u₂ v₁ v₂ x y hc₁ hc₂ hu₁ hu₂ hv₁ hv₂ hy0 hyx hx1
    have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith
    have h2 : 0 ≤ 1 - y ^ 2 := by nlinarith
    have h3 : 0 ≤ 1 - x * y := by nlinarith
    have h4 : 0 ≤ y ^ 2 + 1 := by nlinarith
    have heq :
        (c₁ * (1 + x * y) + c₂ * (x + y) + (u₁ + y * v₁) + (u₂ + x * v₂)) *
          (c₂ * (1 - x * y) + (v₁ - y * u₁) + (v₂ - x * u₂) - c₁ * (x - y)) +
        (c₂ * (1 + x * y) + c₁ * (x + y) + (v₁ + y * u₁) + (v₂ + x * u₂)) *
          (c₁ * (1 - x * y) + (u₁ - y * v₁) + (u₂ - x * v₂) - c₂ * (x - y)) =
        2 * y * (1 - x ^ 2) * c₁ ^ 2 +
        2 * (1 - x ^ 2) * (y ^ 2 + 1) * (c₁ * c₂) +
        2 * y * (1 - x * y) * (c₁ * u₁) +
        2 * y * (1 - x ^ 2) * (c₁ * u₂) +
        2 * (1 - x * y) * (c₁ * v₁) +
        2 * (1 - x ^ 2) * (c₁ * v₂) +
        2 * y * (1 - x ^ 2) * c₂ ^ 2 +
        2 * (1 - x * y) * (c₂ * u₁) +
        2 * (1 - x ^ 2) * (c₂ * u₂) +
        2 * y * (1 - x * y) * (c₂ * v₁) +
        2 * y * (1 - x ^ 2) * (c₂ * v₂) +
        2 * (1 - y ^ 2) * (u₁ * v₁) +
        2 * (1 - x * y) * (u₁ * v₂) +
        2 * (1 - x * y) * (u₂ * v₁) +
        2 * (1 - x ^ 2) * (u₂ * v₂) := by ring
    rw [heq]
    positivity
  intro P Su Sv Du Dv
  rcases le_total a₂ a₁ with h | h
  · have habs : |a₁ - a₂| = a₁ - a₂ := abs_of_nonneg (sub_nonneg.mpr h)
    simp only [Su, Sv, Du, Dv, P, habs]
    exact core hcu hcv hU₁ hU₂ hV₁ hV₂ ha₂0 h ha₁1
  · have habs : |a₁ - a₂| = a₂ - a₁ := by rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr h)
    have hres := core hcu hcv hU₂ hU₁ hV₂ hV₁ ha₁0 h ha₂1
    convert hres using 1
    simp only [Su, Sv, Du, Dv, P, habs]
    ring

end TruthMines.IsingGap
