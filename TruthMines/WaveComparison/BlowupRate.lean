import TruthMines.WaveComparison.TimeComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Both signs blow up at least at the rate of the focusing ordinary differential equation

Let `p ≥ 3` be odd and let `u` be a real `C²` solution of `u_tt - Δu + u ^ p = 0` on `(0, T) × ℝ³`.
If `u` is unbounded in the backward light cone of `(T, y)`, then for every
`c < 2 (p + 1) / (p - 1)²` there are points of the cone, arbitrarily close to time `T`, with `u > 0`
and `(T - t)² u ^ (p - 1) > c`, and also such points with `u < 0`. The constant is the one of the
solution `κ (T - t) ^ (-2 / (p - 1))` of the *focusing* equation `y'' = y ^ p`. For `p = 7` it is
`4 / 9`. No symmetry is assumed.

The constant enters only through comparison with functions of time, which is available because the
spherical means in Kirchhoff's formula are positive in three dimensions.
-/

open MeasureTheory Set TruthMines.Core.OrthogonalHaar
open scoped Laplacian

namespace TruthMines.WaveComparison

variable {u : ℝ → E3 → ℝ}

theorem hasDerivAt_sub_rpow (T e : ℝ) {t : ℝ} (ht : t < T) :
    HasDerivAt (fun s => (T - s) ^ e) (-e * (T - t) ^ (e - 1)) t := by
  have h1 : HasDerivAt (fun s : ℝ => T - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub T
  refine (h1.rpow_const (p := e) (Or.inl (sub_pos.2 ht).ne')).congr_deriv ?_
  ring

/-- A solution that is bounded in the region from time `t₂` on is bounded from time `t₁` on. -/
theorem exists_bound_of_later {T t₁ t₂ δ : ℝ} {y : E3} (ht₁ : 0 < t₁) (h₂ : t₂ < T)
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (Ioo 0 T ×ˢ univ))
    (hC : ∃ C, ∀ w ∈ backwardRegion t₂ T δ y, |u w.1 w.2| ≤ C) :
    ∃ C, ∀ w ∈ backwardRegion t₁ T δ y, |u w.1 w.2| ≤ C := by
  obtain ⟨C, hC⟩ := hC
  have hK : IsCompact (Icc t₁ t₂ ×ˢ Metric.closedBall y (T - t₁ + δ)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (f := fun w : ℝ × E3 => u w.1 w.2)
    (hu.continuousOn.mono (prod_mono
      (fun s hs => ⟨ht₁.trans_le hs.1, hs.2.trans_lt h₂⟩) (subset_univ _)))
  refine ⟨max C₁ C, fun w hw => ?_⟩
  rcases le_or_gt t₂ w.1 with h | h
  · exact (hC w ⟨⟨h, hw.1.2⟩, hw.2⟩).trans (le_max_right _ _)
  · have h1 := hC₁ w ⟨⟨hw.1.1, h.le⟩, by
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith [hw.2, hw.1.1]⟩
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)

section Rates

variable {p : ℕ} {T t₁ α : ℝ}

theorem abs_waveOp_eq (hp3 : 3 ≤ p)
    (heq : ∀ t ∈ Ioo 0 T, ∀ x, waveOp u t x + u t x ^ p = 0) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : E3) :
    |waveOp u t x| = |u t x| ^ (p - 1) * |u t x| := by
  have h1 : waveOp u t x = -(u t x ^ p) := by linarith [heq t ht x]
  rw [h1, abs_neg, abs_pow, ← pow_succ, Nat.sub_add_cancel (by omega)]

/-- A power of `(T - t) ^ (-(α s))`. -/
theorem rpow_pow_pred (hp3 : 3 ≤ p) (hα : α * ((p : ℝ) - 1) = 2) {x : ℝ} (hx : 0 < x) (s : ℝ) :
    (x ^ (-(α * s))) ^ (p - 1) = x ^ (-(2 * s)) := by
  rw [← Real.rpow_mul_natCast hx.le, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  congr 1
  linear_combination -s * hα

/-- A solution of a rate strictly below the scaling rate is bounded. -/
theorem bounded_of_subcritical_rate (hp3 : 3 ≤ p) (ht₁ : t₁ ∈ Ioo 0 T)
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x, waveOp u t x + u t x ^ p = 0) (y : E3) (δ : ℝ)
    (hα : α * ((p : ℝ) - 1) = 2) {s L : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hL : 0 < L)
    (hb : ∀ w ∈ backwardRegion t₁ T δ y, |u w.1 w.2| ≤ L * (T - w.1) ^ (-(α * s))) :
    ∃ C, ∀ w ∈ backwardRegion t₁ T δ y, |u w.1 w.2| ≤ C := by
  set η := 1 - s with hη
  have hη0 : 0 < η := by rw [hη]; linarith [hs.2]
  have hη1 : η < 1 := by rw [hη]; linarith [hs.1]
  have hLp : 0 < L ^ (p - 1) := pow_pos hL _
  set ε := η * (1 - η) / (2 * L ^ (p - 1)) with hε
  have hε0 : 0 < ε := div_pos (mul_pos hη0 (by linarith)) (by positivity)
  set d := min 1 (ε ^ (1 / η)) with hd
  have hd0 : 0 < d := lt_min one_pos (Real.rpow_pos_of_pos hε0 _)
  set t₃ := max t₁ (T - d) with ht₃
  have ht₃T : t₃ < T := max_lt ht₁.2 (by linarith)
  have ht₃I : t₃ ∈ Ioo 0 T := ⟨ht₁.1.trans_le (le_max_left _ _), ht₃T⟩
  have hx1 : ∀ t ∈ Ico t₃ T, T - t ≤ d := fun t ht => by
    linarith [(le_max_right t₁ (T - d)).trans ht.1]
  have hxη : ∀ t ∈ Ico t₃ T, (T - t) ^ η ≤ ε := by
    intro t ht
    have h0 : 0 ≤ T - t := by linarith [ht.2]
    have h1 : T - t ≤ ε ^ (1 / η) := (hx1 t ht).trans (min_le_right _ _)
    calc (T - t) ^ η ≤ (ε ^ (1 / η)) ^ η := Real.rpow_le_rpow h0 h1 hη0.le
      _ = ε := by rw [← Real.rpow_mul hε0.le, one_div_mul_cancel hη0.ne', Real.rpow_one]
  have hxone : ∀ t ∈ Ico t₃ T, (T - t) ^ η ≤ 1 := by
    intro t ht
    exact Real.rpow_le_one (by linarith [ht.2]) ((hx1 t ht).trans (min_le_left _ _)) hη0.le
  refine exists_bound_of_later ht₁.1 ht₃T hu ?_
  obtain ⟨L', hL', hb'⟩ := exists_abs_le_mul (u := u) ht₃I hu y δ
    (q := fun t => L ^ (p - 1) * (T - t) ^ (-(2 * s))) (z := fun t => 2 - (T - t) ^ η)
    (z' := fun t => η * (T - t) ^ (η - 1)) (z'' := fun t => η * (1 - η) * (T - t) ^ (η - 2))
    (fun t ht => mul_nonneg hLp.le (Real.rpow_nonneg (by linarith [ht.2]) _))
    (fun w hw => by
      have hw₁ := backwardRegion_mono (le_max_left t₁ (T - d)) hw
      have hx : 0 < T - w.1 := by linarith [hw.1.2]
      rw [abs_waveOp_eq hp3 heq ⟨ht₁.1.trans_le hw₁.1.1, hw₁.1.2⟩]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |u w.1 w.2| ^ (p - 1) ≤ (L * (T - w.1) ^ (-(α * s))) ^ (p - 1) :=
            pow_le_pow_left₀ (abs_nonneg _) (hb w hw₁) _
        _ = L ^ (p - 1) * (T - w.1) ^ (-(2 * s)) := by rw [mul_pow, rpow_pow_pred hp3 hα hx])
    (fun t ht => by
      refine ((hasDerivAt_sub_rpow T η ht.2).const_sub 2).congr_deriv ?_
      ring)
    (fun t ht => by
      refine ((hasDerivAt_sub_rpow T (η - 1) ht.2).const_mul η).congr_deriv ?_
      rw [show η - 1 - 1 = η - 2 by ring]
      ring)
    (fun t ht => by linarith [hxone t ht])
    (mul_pos hη0 (Real.rpow_pos_of_pos (by linarith) _))
    (fun t ht => by
      have hx : 0 < T - t := by linarith [ht.2]
      have hsplit : (T - t) ^ (-(2 * s)) = (T - t) ^ η * (T - t) ^ (η - 2) := by
        rw [← Real.rpow_add hx]; congr 1; rw [hη]; ring
      have hz2 : 2 - (T - t) ^ η ≤ 2 := by linarith [Real.rpow_nonneg hx.le η]
      have hq0 : 0 ≤ L ^ (p - 1) * (T - t) ^ (-(2 * s)) :=
        mul_nonneg hLp.le (Real.rpow_nonneg hx.le _)
      have hpos : 0 ≤ (T - t) ^ (η - 2) := Real.rpow_nonneg hx.le _
      have hkey : 2 * L ^ (p - 1) * (T - t) ^ η ≤ η * (1 - η) := by
        have h1 := mul_le_mul_of_nonneg_left (hxη t ht) (by positivity : 0 ≤ 2 * L ^ (p - 1))
        rwa [hε, mul_div_cancel₀ _ (by positivity : 2 * L ^ (p - 1) ≠ 0)] at h1
      calc L ^ (p - 1) * (T - t) ^ (-(2 * s)) * (2 - (T - t) ^ η)
          ≤ L ^ (p - 1) * (T - t) ^ (-(2 * s)) * 2 := mul_le_mul_of_nonneg_left hz2 hq0
        _ = (2 * L ^ (p - 1) * (T - t) ^ η) * (T - t) ^ (η - 2) := by rw [hsplit]; ring
        _ ≤ η * (1 - η) * (T - t) ^ (η - 2) := mul_le_mul_of_nonneg_right hkey hpos)
  refine ⟨L' * 2, fun w hw => (hb' w hw).trans (mul_le_mul_of_nonneg_left ?_ hL'.le)⟩
  linarith [Real.rpow_nonneg (by linarith [hw.1.2] : (0 : ℝ) ≤ T - w.1) η]

/-- A solution whose potential `|u| ^ (p - 1)` is at most `c (T - t)⁻²` with `c < α (α + 1)` is
bounded. -/
theorem bounded_of_small_potential (hp3 : 3 ≤ p) (ht₁ : t₁ ∈ Ioo 0 T)
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x, waveOp u t x + u t x ^ p = 0) (y : E3) (δ : ℝ) (hα0 : 0 < α)
    (hα : α * ((p : ℝ) - 1) = 2) {c : ℝ} (hc0 : 0 < c) (hc : c < α * (α + 1))
    (hb : ∀ w ∈ backwardRegion t₁ T δ y, |u w.1 w.2| ^ (p - 1) ≤ c * (T - w.1) ^ (-2 : ℝ)) :
    ∃ C, ∀ w ∈ backwardRegion t₁ T δ y, |u w.1 w.2| ≤ C := by
  have hcs : 0 < α * (α + 1) := by positivity
  set s := √(c / (α * (α + 1))) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (div_pos hc0 hcs)
  have hs1 : s < 1 := by
    rw [hs, Real.sqrt_lt' one_pos, one_pow]
    exact (div_lt_one hcs).2 hc
  have hs2 : s ^ 2 * (α * (α + 1)) = c := by
    rw [hs, Real.sq_sqrt (div_pos hc0 hcs).le, div_mul_cancel₀ _ hcs.ne']
  have hμ : 0 < α * s := mul_pos hα0 hs0
  obtain ⟨L, hL, hbL⟩ := exists_abs_le_mul (u := u) ht₁ hu y δ
    (q := fun t => c * (T - t) ^ (-2 : ℝ)) (z := fun t => (T - t) ^ (-(α * s)))
    (z' := fun t => α * s * (T - t) ^ (-(α * s) - 1))
    (z'' := fun t => α * s * (α * s + 1) * (T - t) ^ (-(α * s) - 2))
    (fun t ht => mul_nonneg hc0.le (Real.rpow_nonneg (by linarith [ht.2]) _))
    (fun w hw => by
      rw [abs_waveOp_eq hp3 heq ⟨ht₁.1.trans_le hw.1.1, hw.1.2⟩]
      exact mul_le_mul_of_nonneg_right (hb w hw) (abs_nonneg _))
    (fun t ht => by
      refine (hasDerivAt_sub_rpow T (-(α * s)) ht.2).congr_deriv ?_
      ring)
    (fun t ht => by
      refine ((hasDerivAt_sub_rpow T (-(α * s) - 1) ht.2).const_mul (α * s)).congr_deriv ?_
      rw [show -(α * s) - 1 - 1 = -(α * s) - 2 by ring]
      ring)
    (fun t ht => Real.rpow_pos_of_pos (by linarith [ht.2]) _)
    (mul_pos hμ (Real.rpow_pos_of_pos (by linarith [ht₁.2]) _))
    (fun t ht => by
      have hx : 0 < T - t := by linarith [ht.2]
      have hsplit : (T - t) ^ (-(α * s) - 2) = (T - t) ^ (-2 : ℝ) * (T - t) ^ (-(α * s)) := by
        rw [← Real.rpow_add hx]; congr 1; ring
      have hpos : 0 ≤ (T - t) ^ (-2 : ℝ) * (T - t) ^ (-(α * s)) :=
        mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _)
      have hle : c ≤ α * s * (α * s + 1) := by
        have h1 : 0 ≤ α * s * (1 - s) := mul_nonneg hμ.le (by linarith)
        nlinarith [hs2]
      rw [hsplit, mul_assoc]
      exact mul_le_mul_of_nonneg_right hle hpos)
  exact bounded_of_subcritical_rate hp3 ht₁ hu heq y δ hα ⟨hs0, hs1⟩ hL hbL

/-- **One-sided criterion.** A solution that is bounded below by `-Λ (T - t) ^ (-α)` in the region,
with `Λ ^ (p - 1) < α (α + 1)`, is bounded there. -/
theorem bounded_of_one_sided_rate (hp : Odd p) (hp3 : 3 ≤ p) (ht₁ : t₁ ∈ Ioo 0 T)
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x, waveOp u t x + u t x ^ p = 0) (y : E3) (δ : ℝ) (hα0 : 0 < α)
    (hα : α * ((p : ℝ) - 1) = 2) {Λ : ℝ} (hΛ : 0 < Λ) (hc : Λ ^ (p - 1) < α * (α + 1))
    (hb : ∀ w ∈ backwardRegion t₁ T δ y, -(Λ * (T - w.1) ^ (-α)) ≤ u w.1 w.2) :
    ∃ C, ∀ w ∈ backwardRegion t₁ T δ y, |u w.1 w.2| ≤ C := by
  have hcs : 0 < α * (α + 1) := by positivity
  have hppow : Λ ^ p = Λ ^ (p - 1) * Λ := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  set A := Λ ^ p / (α * (α + 1)) with hA
  have hA0 : 0 < A := div_pos (pow_pos hΛ _) hcs
  have hAΛ : A < Λ := by
    rw [hA, div_lt_iff₀ hcs, hppow, mul_comm Λ]
    exact mul_lt_mul_of_pos_right hc hΛ
  have hAc : A * (α * (α + 1)) = Λ ^ p := div_mul_cancel₀ _ hcs.ne'
  obtain ⟨M, hM, hbM⟩ := exists_coneMean_bound isOpen_Ioo hu ht₁ y (T - t₁ + δ)
  have hup : ∀ w ∈ backwardRegion t₁ T δ y,
      u w.1 w.2 ≤ A * (T - w.1) ^ (-α) + M * (1 + T) := by
    rintro ⟨t₀, x₀⟩ hw
    simp only
    have hw1 : t₀ ∈ Ico t₁ T := hw.1
    have hw2 : ‖x₀ - y‖ ≤ T - t₀ + δ := hw.2
    have hρ : 0 ≤ t₀ - t₁ := sub_nonneg.2 hw1.1
    have hIn : ∀ r ∈ Icc 0 (t₀ - t₁), t₀ - r ∈ Ioo 0 T := fun r hr =>
      ⟨by linarith [hr.2, ht₁.1], by linarith [hr.1, hw1.2]⟩
    have h1 := le_add_coneMean_sub isOpen_Ioo hu (x₀ := x₀) hρ hIn
      (z := fun t => A * (T - t) ^ (-α)) (z' := fun t => A * (α * (T - t) ^ (-α - 1)))
      (z'' := fun t => Λ ^ p * (T - t) ^ (-α - 2))
      (fun t ht => by
        refine ((hasDerivAt_sub_rpow T (-α) ht.2).const_mul A).congr_deriv ?_
        ring)
      (fun t ht => by
        refine (((hasDerivAt_sub_rpow T (-α - 1) ht.2).const_mul α).const_mul A).congr_deriv ?_
        rw [show -α - 1 - 1 = -α - 2 by ring, ← hAc]
        ring)
      (fun r hr g => by
        have hwr := mem_backwardRegion_of_cone hw hr.1.le (by linarith [hr.2]) g
        have hlow := hb _ hwr
        have hx : 0 < T - (t₀ - r) := by linarith [hr.1, hw1.2]
        simp only at hlow
        have hpow := hp.strictMono_pow.monotone hlow
        simp only [hp.neg_pow] at hpow
        have hrp : (Λ * (T - (t₀ - r)) ^ (-α)) ^ p = Λ ^ p * (T - (t₀ - r)) ^ (-α - 2) := by
          rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
          congr 2
          linear_combination -hα
        rw [hrp] at hpow
        linarith [heq (t₀ - r) (hIn r ⟨hr.1.le, hr.2.le⟩) (x₀ + r • frame g 0)])
    have h2 := hbM x₀ (t₀ - t₁) hρ (by linarith)
    rw [show t₁ + (t₀ - t₁) = t₀ by ring] at h2
    have h3 : M * (1 + (t₀ - t₁)) ≤ M * (1 + T) :=
      mul_le_mul_of_nonneg_left (by linarith [hw1.2, ht₁.1]) hM
    have h4 : 0 ≤ A * (T - (t₀ - (t₀ - t₁))) ^ (-α)
        + (t₀ - t₁) * (A * (α * (T - (t₀ - (t₀ - t₁))) ^ (-α - 1))) := by
      have hx : 0 ≤ T - (t₀ - (t₀ - t₁)) := by linarith [ht₁.2]
      have h5 := Real.rpow_nonneg hx (-α)
      have h6 := Real.rpow_nonneg hx (-α - 1)
      positivity
    linarith
  -- close to time `T` the constant is absorbed
  set d := ((Λ - A) / (M * (1 + T) + 1)) ^ (1 / α) with hd
  have hT0 : 0 < T := ht₁.1.trans ht₁.2
  have hC0 : 0 ≤ M * (1 + T) := mul_nonneg hM (by linarith)
  have hB0 : 0 < (Λ - A) / (M * (1 + T) + 1) := div_pos (sub_pos.2 hAΛ) (by linarith)
  have hd0 : 0 < d := Real.rpow_pos_of_pos hB0 _
  set t₃ := max t₁ (T - d) with ht₃
  have ht₃T : t₃ < T := max_lt ht₁.2 (by linarith)
  refine exists_bound_of_later ht₁.1 ht₃T hu ?_
  refine bounded_of_small_potential hp3 ⟨ht₁.1.trans_le (le_max_left _ _), ht₃T⟩ hu heq y δ hα0 hα
    (pow_pos hΛ (p - 1)) hc (fun w hw => ?_)
  have hw₁ := backwardRegion_mono (le_max_left t₁ (T - d)) hw
  have hx : 0 < T - w.1 := by linarith [hw.1.2]
  have hxd : T - w.1 ≤ d := by linarith [(le_max_right t₁ (T - d)).trans hw.1.1]
  have habsorb : M * (1 + T) ≤ (Λ - A) * (T - w.1) ^ (-α) := by
    have h1 : d ^ (-α) ≤ (T - w.1) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hx hxd (by linarith)
    have h2 : d ^ (-α) = (M * (1 + T) + 1) / (Λ - A) := by
      rw [hd, ← Real.rpow_mul hB0.le, show 1 / α * -α = -1 by field_simp, Real.rpow_neg_one,
        inv_div]
    have h3 : (Λ - A) * d ^ (-α) = M * (1 + T) + 1 := by
      rw [h2, mul_div_cancel₀ _ (sub_pos.2 hAΛ).ne']
    have h4 := mul_le_mul_of_nonneg_left h1 (sub_pos.2 hAΛ).le
    linarith
  have habs : |u w.1 w.2| ≤ Λ * (T - w.1) ^ (-α) :=
    abs_le.2 ⟨hb w hw₁, by linarith [hup w hw₁]⟩
  calc |u w.1 w.2| ^ (p - 1) ≤ (Λ * (T - w.1) ^ (-α)) ^ (p - 1) :=
        pow_le_pow_left₀ (abs_nonneg _) habs _
    _ = Λ ^ (p - 1) * (T - w.1) ^ (-2 : ℝ) := by
        have h1 := rpow_pow_pred hp3 hα hx 1
        rw [mul_one, mul_one] at h1
        rw [mul_pow, h1]

end Rates

/-- The upper half of `two_sided_blowup_rate`: if the potential on the set where `u` is negative is
at most `c (T - t)⁻²` with `c < 2 (p + 1) / (p - 1)²`, then `u` is bounded. -/
theorem bounded_of_negative_part {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {T t₁ : ℝ}
    (ht₁ : t₁ ∈ Ioo 0 T)
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x, waveOp u t x + u t x ^ p = 0) (y : E3) (δ : ℝ) {c : ℝ}
    (hc : c < 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2)
    (hb : ∀ w ∈ backwardRegion t₁ T δ y, u w.1 w.2 < 0 →
      (T - w.1) ^ 2 * u w.1 w.2 ^ (p - 1) ≤ c) :
    ∃ C, ∀ w ∈ backwardRegion t₁ T δ y, |u w.1 w.2| ≤ C := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  set α : ℝ := 2 / ((p : ℝ) - 1) with hαdef
  have hα0 : 0 < α := div_pos two_pos hp1
  have hα : α * ((p : ℝ) - 1) = 2 := div_mul_cancel₀ _ hp1.ne'
  have hcα : 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 = α * (α + 1) := by
    rw [hαdef]
    field_simp
    ring
  rw [hcα] at hc
  have hcs : 0 < α * (α + 1) := by positivity
  set c' := max c (α * (α + 1) / 2) with hc'
  have hc'0 : 0 < c' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hc'1 : c' < α * (α + 1) := max_lt hc (by linarith)
  have hn : p - 1 ≠ 0 := by omega
  set Λ := c' ^ (((p - 1 : ℕ) : ℝ)⁻¹) with hΛdef
  have hΛ : 0 < Λ := Real.rpow_pos_of_pos hc'0 _
  have hΛp : Λ ^ (p - 1) = c' := Real.rpow_inv_natCast_pow hc'0.le hn
  refine bounded_of_one_sided_rate hp hp3 ht₁ hu heq y δ hα0 hα hΛ (hΛp.symm ▸ hc'1)
    (fun w hw => ?_)
  have hx : 0 < T - w.1 := by linarith [hw.1.2]
  have hr : 0 < (T - w.1) ^ (-α) := Real.rpow_pos_of_pos hx _
  rcases lt_or_ge (u w.1 w.2) 0 with hneg | hpos
  · have h1 := hb w hw hneg
    have heven : Even (p - 1) := Nat.Odd.sub_odd hp odd_one
    have h2 : (-u w.1 w.2) ^ (p - 1) ≤ (Λ * (T - w.1) ^ (-α)) ^ (p - 1) := by
      have h3 := rpow_pow_pred hp3 hα hx 1
      rw [mul_one, mul_one] at h3
      rw [heven.neg_pow, mul_pow, hΛp, h3, Real.rpow_neg hx.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hx _), mul_comm]
      have h4 : (T - w.1) ^ (2 : ℝ) = (T - w.1) ^ 2 := Real.rpow_two _
      rw [h4]
      exact h1.trans (le_max_left _ _)
    have h5 := le_of_pow_le_pow_left₀ hn (mul_pos hΛ hr).le h2
    linarith
  · have := mul_pos hΛ hr
    linarith

/-- **Both signs blow up at least at the rate of the focusing ordinary differential equation.**
Let `p ≥ 3` be odd and let `u` be a real `C²` solution of `u_tt - Δu + u ^ p = 0` on `(0, T) × ℝ³`
that is unbounded in the backward light cone of `(T, y)`, possibly enlarged by `δ`. For every
`c < 2 (p + 1) / (p - 1)²` and every `t₂ < T` the cone contains points with `t₂ ≤ t < T`, `u > 0`
and `(T - t)² u ^ (p - 1) > c`, and points with `t₂ ≤ t < T`, `u < 0` and
`(T - t)² u ^ (p - 1) > c`. -/
theorem two_sided_blowup_rate {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {T t₁ : ℝ} (ht₁ : t₁ ∈ Ioo 0 T)
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x, iteratedDeriv 2 (fun s => u s x) t - Δ (u t) x + u t x ^ p = 0)
    (y : E3) (δ : ℝ)
    (hblow : ∀ M, ∃ t ∈ Ico t₁ T, ∃ x, ‖x - y‖ ≤ T - t + δ ∧ M < |u t x|) {c : ℝ}
    (hc : c < 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2) {t₂ : ℝ} (ht₂ : t₂ ∈ Ico t₁ T) :
    (∃ t ∈ Ico t₂ T, ∃ x, ‖x - y‖ ≤ T - t + δ ∧ 0 < u t x ∧ c < (T - t) ^ 2 * u t x ^ (p - 1)) ∧
      ∃ t ∈ Ico t₂ T, ∃ x, ‖x - y‖ ≤ T - t + δ ∧ u t x < 0 ∧
        c < (T - t) ^ 2 * u t x ^ (p - 1) := by
  have ht₂I : t₂ ∈ Ioo 0 T := ⟨ht₁.1.trans_le ht₂.1, ht₂.2⟩
  have hunb : ¬ ∃ C, ∀ w ∈ backwardRegion t₂ T δ y, |u w.1 w.2| ≤ C := by
    intro hbd
    obtain ⟨C, hC⟩ := exists_bound_of_later ht₁.1 ht₂.2 hu hbd
    obtain ⟨t, ht, x, hx, hlt⟩ := hblow C
    exact absurd (hC (t, x) ⟨ht, hx⟩) (not_le.2 hlt)
  have heven : Even (p - 1) := Nat.Odd.sub_odd hp odd_one
  constructor
  · by_contra hcon
    push Not at hcon
    refine hunb ?_
    obtain ⟨C, hC⟩ := bounded_of_negative_part (u := fun s x => -u s x) hp hp3 ht₂I hu.neg
      (fun t ht x => by
        rw [waveOp_neg, hp.neg_pow]
        have h := heq t ht x
        simp only [waveOp]
        linarith) y δ hc (fun w hw hneg => by
        rw [heven.neg_pow]
        exact hcon w.1 hw.1 w.2 hw.2 (neg_lt_zero.1 hneg))
    exact ⟨C, fun w hw => by simpa only [abs_neg] using hC w hw⟩
  · by_contra hcon
    push Not at hcon
    exact hunb (bounded_of_negative_part hp hp3 ht₂I hu heq y δ hc
      (fun w hw hneg => hcon w.1 hw.1 w.2 hw.2 hneg))

/-- The case `p = 7`: near a blowup point `(T - t)² u ^ 6` exceeds every constant below `4 / 9` on
the set where `u` is positive and on the set where `u` is negative. -/
theorem two_sided_blowup_rate_seven {T t₁ : ℝ} (ht₁ : t₁ ∈ Ioo 0 T)
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x, iteratedDeriv 2 (fun s => u s x) t - Δ (u t) x + u t x ^ 7 = 0)
    (y : E3) (δ : ℝ)
    (hblow : ∀ M, ∃ t ∈ Ico t₁ T, ∃ x, ‖x - y‖ ≤ T - t + δ ∧ M < |u t x|) {c : ℝ}
    (hc : c < 4 / 9) {t₂ : ℝ} (ht₂ : t₂ ∈ Ico t₁ T) :
    (∃ t ∈ Ico t₂ T, ∃ x, ‖x - y‖ ≤ T - t + δ ∧ 0 < u t x ∧ c < (T - t) ^ 2 * u t x ^ 6) ∧
      ∃ t ∈ Ico t₂ T, ∃ x, ‖x - y‖ ≤ T - t + δ ∧ u t x < 0 ∧ c < (T - t) ^ 2 * u t x ^ 6 :=
  two_sided_blowup_rate (p := 7) (by decide) (by norm_num) ht₁ hu heq y δ hblow
    (by norm_num; linarith) ht₂

end TruthMines.WaveComparison
