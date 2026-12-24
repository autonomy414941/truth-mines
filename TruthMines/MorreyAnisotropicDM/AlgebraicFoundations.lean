module

public import TruthMines.MorreyAnisotropicDM.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Foundations: Univariate Quartic Convexity, `Polyconvex → RankOneConvex`, and Sharp Rank-One Necessity

This module establishes purely algebraic, calculus-free foundations for
`TruthMines.MorreyAnisotropicDM`:

1. `quartic_convexOn_univ_iff`: exact characterization of global convexity of a real univariate
   quartic `p(t) = c₄ t⁴ + c₃ t³ + c₂ t² + c₁ t + c₀` via nonnegativity of its half-Hessian
   `6 c₄ t² + 3 c₃ t + c₂`, proved without derivatives via an exact three-node rational Radau
   quadrature identity.
2. `Polyconvex.rankOneConvex`: every polyconvex function on `ℝ^{2×2}` is rank-one convex, using
   affineness of `t ↦ det(A + t (a ⊗ b))` along rank-one lines.
3. `rankOneConvex_anisoDM_imp_threshold`: necessity of `3 γ² + 2 |α| γ + 4 |α| - 4 ≤ 0` for
   `RankOneConvex (anisoDM α γ)` when `|α| ≤ 1`.
-/

@[expose] public section
noncomputable section

open Matrix Set

namespace TruthMines.MorreyAnisotropicDM

/-- Exact rational Radau identity expressing Jensen's convexity gap of a univariate quartic as a
positive-weight combination of three values of `q(t) = 6 c₄ t² + 3 c₃ t + c₂`. -/
lemma quartic_jensen_radau_identity (c₄ c₃ c₂ c₁ c₀ x y a b : ℝ) (hab : a + b = 1) :
    a * (c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀) +
      b * (c₄ * y ^ 4 + c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀) -
      (c₄ * (a * x + b * y) ^ 4 + c₃ * (a * x + b * y) ^ 3 +
        c₂ * (a * x + b * y) ^ 2 + c₁ * (a * x + b * y) + c₀) =
    a * b * (y - x) ^ 2 *
      ((1 / 3 : ℝ) * (6 * c₄ * (a * x + b * y) ^ 2 + 3 * c₃ * (a * x + b * y) + c₂) +
       (2 / 3 : ℝ) * b * (6 * c₄ * (((1 + a) * x + b * y) / 2) ^ 2 +
         3 * c₃ * (((1 + a) * x + b * y) / 2) + c₂) +
       (2 / 3 : ℝ) * a * (6 * c₄ * ((a * x + (1 + b) * y) / 2) ^ 2 +
         3 * c₃ * ((a * x + (1 + b) * y) / 2) + c₂)) := by
  have hb : b = 1 - a := by linarith
  subst hb
  ring

/-- Global convexity of a real univariate quartic polynomial `t ↦ c₄ t⁴ + c₃ t³ + c₂ t² + c₁ t + c₀`
is equivalent to pointwise nonnegativity of `t ↦ 6 c₄ t² + 3 c₃ t + c₂`. -/
theorem quartic_convexOn_univ_iff (c₄ c₃ c₂ c₁ c₀ : ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ => c₄ * t ^ 4 + c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀) ↔
      ∀ t : ℝ, 0 ≤ 6 * c₄ * t ^ 2 + 3 * c₃ * t + c₂ := by
  constructor
  · intro hcvx t
    have h_eps : ∀ ε : ℝ, 0 < ε → 0 ≤ (6 * c₄ * t ^ 2 + 3 * c₃ * t + c₂) + c₄ * ε ^ 2 := by
      intro ε hε
      have hmid := hcvx.2 (Set.mem_univ (t - ε)) (Set.mem_univ (t + ε))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hmid
      have hgap : (1 / 2 : ℝ) * (c₄ * (t - ε) ^ 4 + c₃ * (t - ε) ^ 3 + c₂ * (t - ε) ^ 2 +
            c₁ * (t - ε) + c₀) +
          (1 / 2 : ℝ) * (c₄ * (t + ε) ^ 4 + c₃ * (t + ε) ^ 3 + c₂ * (t + ε) ^ 2 +
            c₁ * (t + ε) + c₀) -
          (c₄ * ((1 / 2 : ℝ) * (t - ε) + (1 / 2 : ℝ) * (t + ε)) ^ 4 +
            c₃ * ((1 / 2 : ℝ) * (t - ε) + (1 / 2 : ℝ) * (t + ε)) ^ 3 +
            c₂ * ((1 / 2 : ℝ) * (t - ε) + (1 / 2 : ℝ) * (t + ε)) ^ 2 +
            c₁ * ((1 / 2 : ℝ) * (t - ε) + (1 / 2 : ℝ) * (t + ε)) + c₀) =
          ε ^ 2 * ((6 * c₄ * t ^ 2 + 3 * c₃ * t + c₂) + c₄ * ε ^ 2) := by
        ring
      have hnn : 0 ≤ ε ^ 2 * ((6 * c₄ * t ^ 2 + 3 * c₃ * t + c₂) + c₄ * ε ^ 2) := by linarith
      exact nonneg_of_mul_nonneg_right hnn (sq_pos_of_pos hε)
    by_contra hneg
    have hlt : 6 * c₄ * t ^ 2 + 3 * c₃ * t + c₂ < 0 := lt_of_not_ge hneg
    set q₀ : ℝ := -(6 * c₄ * t ^ 2 + 3 * c₃ * t + c₂)
    have hq₀ : 0 < q₀ := by dsimp [q₀]; linarith
    by_cases hc₄ : c₄ ≤ 0
    · have h1 := h_eps 1 zero_lt_one
      linarith
    · have hc4p : 0 < c₄ := lt_of_not_ge hc₄
      set ε : ℝ := Real.sqrt (q₀ / (2 * c₄))
      have hε : 0 < ε := Real.sqrt_pos.mpr (div_pos hq₀ (by positivity))
      have hε2 : ε ^ 2 = q₀ / (2 * c₄) := Real.sq_sqrt (le_of_lt (div_pos hq₀ (by positivity)))
      have h1 := h_eps ε hε
      have hc4e : c₄ * ε ^ 2 = q₀ / 2 := by
        rw [hε2]
        have hc4ne : c₄ ≠ 0 := ne_of_gt hc4p
        field_simp
      dsimp [q₀] at hc4e hq₀
      linarith
  · intro hq
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    have hid := quartic_jensen_radau_identity c₄ c₃ c₂ c₁ c₀ x y a b hab
    have h1 := hq (a * x + b * y)
    have h2 := hq (((1 + a) * x + b * y) / 2)
    have h3 := hq ((a * x + (1 + b) * y) / 2)
    have hinner : 0 ≤ (1 / 3 : ℝ) * (6 * c₄ * (a * x + b * y) ^ 2 + 3 * c₃ * (a * x + b * y) + c₂) +
        (2 / 3 : ℝ) * b * (6 * c₄ * (((1 + a) * x + b * y) / 2) ^ 2 +
          3 * c₃ * (((1 + a) * x + b * y) / 2) + c₂) +
        (2 / 3 : ℝ) * a * (6 * c₄ * ((a * x + (1 + b) * y) / 2) ^ 2 +
          3 * c₃ * ((a * x + (1 + b) * y) / 2) + c₂) := by
      nlinarith
    have hprod : 0 ≤ a * b * (y - x) ^ 2 := by positivity
    have hgap_nn : 0 ≤ a * (c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀) +
        b * (c₄ * y ^ 4 + c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀) -
        (c₄ * (a * x + b * y) ^ 4 + c₃ * (a * x + b * y) ^ 3 +
          c₂ * (a * x + b * y) ^ 2 + c₁ * (a * x + b * y) + c₀) := by
      rw [hid]
      exact mul_nonneg hprod hinner
    linarith

/-- If a univariate quartic polynomial `p(t) = c₄ t⁴ + c₃ t³ + c₂ t² + c₁ t + c₀` is nonnegative
for all `t ∈ ℝ` and satisfies `p(0) = 0`, then `c₁ = 0` and `0 ≤ c₂`. -/
lemma quartic_nonneg_zero_at_origin {c₄ c₃ c₂ c₁ c₀ : ℝ}
    (h0 : c₀ = 0) (hnn : ∀ t : ℝ, 0 ≤ c₄ * t ^ 4 + c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀) :
    c₁ = 0 ∧ 0 ≤ c₂ := by
  subst h0
  have hc₁ : c₁ = 0 := by
    by_contra hne
    set M : ℝ := |c₄| + |c₃| + |c₂| + 1
    have hMp : 0 < M := by dsimp [M]; positivity
    set ε : ℝ := min 1 (|c₁| / (2 * M))
    have hεp : 0 < ε := lt_min zero_lt_one (div_pos (abs_pos.mpr hne) (by positivity))
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε ≤ |c₁| / (2 * M) := min_le_right _ _
    have hrem : ∀ s : ℝ, |s| = ε → |c₄ * s ^ 4 + c₃ * s ^ 3 + c₂ * s ^ 2| ≤ M * ε ^ 2 := by
      intro s hs
      have hs2 : s ^ 2 = ε ^ 2 := by rw [← sq_abs s, hs]
      have hs3 : |s ^ 3| ≤ ε ^ 2 := by
        rw [abs_pow, hs]
        have : ε * ε ^ 2 ≤ 1 * ε ^ 2 := mul_le_mul_of_nonneg_right hε1 (by positivity)
        linarith
      have hs4 : |s ^ 4| ≤ ε ^ 2 := by
        rw [abs_pow, hs]
        have h21 : ε ^ 2 ≤ 1 := by nlinarith
        have : ε ^ 2 * ε ^ 2 ≤ 1 * ε ^ 2 := mul_le_mul_of_nonneg_right h21 (by positivity)
        linarith
      calc |c₄ * s ^ 4 + c₃ * s ^ 3 + c₂ * s ^ 2|
          ≤ |c₄ * s ^ 4 + c₃ * s ^ 3| + |c₂ * s ^ 2| := abs_add_le _ _
        _ ≤ |c₄ * s ^ 4| + |c₃ * s ^ 3| + |c₂ * s ^ 2| := by
            linarith [abs_add_le (c₄ * s ^ 4) (c₃ * s ^ 3)]
        _ = |c₄| * |s ^ 4| + |c₃| * |s ^ 3| + |c₂| * s ^ 2 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s)]
        _ ≤ |c₄| * ε ^ 2 + |c₃| * ε ^ 2 + |c₂| * ε ^ 2 := by
            rw [hs2]
            nlinarith [abs_nonneg c₄, abs_nonneg c₃, hs4, hs3]
        _ ≤ M * ε ^ 2 := by dsimp [M]; nlinarith [sq_nonneg ε]
    have hMe : M * ε ≤ |c₁| / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hε2 (le_of_lt hMp)
      have hsimp : M * (|c₁| / (2 * M)) = |c₁| / 2 := by
        have hMne : M ≠ 0 := ne_of_gt hMp
        field_simp
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hval := hnn ε
      have hr := (abs_le.mp (hrem ε (abs_of_pos hεp))).2
      have hc1abs : |c₁| = -c₁ := abs_of_neg hlt
      nlinarith
    · have hval := hnn (-ε)
      have hr := (abs_le.mp (hrem (-ε) (by rw [abs_neg, abs_of_pos hεp]))).2
      have hc1abs : |c₁| = c₁ := abs_of_pos hgt
      nlinarith
  refine ⟨hc₁, ?_⟩
  subst hc₁
  by_contra hc2_not
  have hc2_neg : c₂ < 0 := lt_of_not_ge hc2_not
  set M : ℝ := |c₄| + |c₃| + 1
  have hMp : 0 < M := by dsimp [M]; positivity
  set ε : ℝ := min 1 (-c₂ / (2 * M))
  have hεp : 0 < ε := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ -c₂ / (2 * M) := min_le_right _ _
  have hval := hnn ε
  have hs4 : ε ^ 4 ≤ ε ^ 3 := by
    have : ε * ε ^ 3 ≤ 1 * ε ^ 3 := mul_le_mul_of_nonneg_right hε1 (by positivity)
    linarith
  have htri : |c₄ * ε ^ 4 + c₃ * ε ^ 3| ≤ (|c₄| + |c₃|) * ε ^ 3 := by
    calc |c₄ * ε ^ 4 + c₃ * ε ^ 3|
        ≤ |c₄ * ε ^ 4| + |c₃ * ε ^ 3| := abs_add_le _ _
      _ = |c₄| * ε ^ 4 + |c₃| * ε ^ 3 := by
          rw [abs_mul, abs_mul, abs_of_pos (pow_pos hεp 4), abs_of_pos (pow_pos hεp 3)]
      _ ≤ |c₄| * ε ^ 3 + |c₃| * ε ^ 3 := by nlinarith [abs_nonneg c₄]
      _ = (|c₄| + |c₃|) * ε ^ 3 := by ring
  have hr := (abs_le.mp htri).2
  have hMe : M * ε ≤ -c₂ / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hε2 (le_of_lt hMp)
    have hsimp : M * (-c₂ / (2 * M)) = -c₂ / 2 := by
      have hMne : M ≠ 0 := ne_of_gt hMp
      field_simp
    linarith
  have hbd : (|c₄| + |c₃|) * ε ^ 3 ≤ M * ε * ε ^ 2 := by
    dsimp [M]; nlinarith [pow_pos hεp 3]
  nlinarith [sq_pos_of_pos hεp]

/-- Exact affine expansion of `det (A + t • rankOne a b)` in `t ∈ ℝ`. -/
lemma det_add_smul_rankOne (A : Mat2) (a b : Fin 2 → ℝ) (t : ℝ) :
    (A + t • rankOne a b).det =
      A.det + t * (A 0 0 * a 1 * b 1 + A 1 1 * a 0 * b 0 -
        A 0 1 * a 1 * b 0 - A 1 0 * a 0 * b 1) := by
  simp only [rankOne, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply]
  ring

/-- Ball polyconvexity implies rank-one convexity on `ℝ^{2×2}`. -/
theorem Polyconvex.rankOneConvex {f : Mat2 → ℝ} (hf : Polyconvex f) : RankOneConvex f := by
  rcases hf with ⟨g, hg, hfg⟩
  intro A a b
  refine ⟨convex_univ, ?_⟩
  intro t₁ _ t₂ _ w₁ w₂ hw₁ hw₂ hw
  simp only [smul_eq_mul]
  have hcvx := hg.2 (Set.mem_univ (A + t₁ • rankOne a b, (A + t₁ • rankOne a b).det))
    (Set.mem_univ (A + t₂ • rankOne a b, (A + t₂ • rankOne a b).det)) hw₁ hw₂ hw
  have haff : w₁ • (A + t₁ • rankOne a b, (A + t₁ • rankOne a b).det) +
      w₂ • (A + t₂ • rankOne a b, (A + t₂ • rankOne a b).det) =
      (A + (w₁ * t₁ + w₂ * t₂) • rankOne a b,
        (A + (w₁ * t₁ + w₂ * t₂) • rankOne a b).det) := by
    rw [det_add_smul_rankOne A a b t₁, det_add_smul_rankOne A a b t₂,
      det_add_smul_rankOne A a b (w₁ * t₁ + w₂ * t₂)]
    have hw2 : w₂ = 1 - w₁ := by linarith
    refine Prod.ext ?_ ?_
    · ext i j
      simp only [Prod.smul_fst, Prod.fst_add, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hw2]; ring
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      rw [hw2]; ring
  rw [haff, ← hfg (A + (w₁ * t₁ + w₂ * t₂) • rankOne a b),
    ← hfg (A + t₁ • rankOne a b), ← hfg (A + t₂ • rankOne a b)] at hcvx
  simpa only [smul_eq_mul] using hcvx

/-- Rank-one convexity is preserved under left multiplication by `rot90`. -/
lemma RankOneConvex.comp_rot90 {f : Mat2 → ℝ} (hf : RankOneConvex f) :
    RankOneConvex (fun X => f (rot90 * X)) := by
  intro A a b
  let a' : Fin 2 → ℝ := ![-a 1, a 0]
  have hmul : ∀ t : ℝ, rot90 * (A + t • rankOne a b) = rot90 * A + t • rankOne a' b := by
    intro t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, rot90, rankOne, a', Matrix.mul_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      ring
  have hcvx := hf (rot90 * A) a' b
  convert hcvx using 1
  ext t
  dsimp
  rw [hmul t]

/-- Necessity of `3 γ² + 2 |α| γ + 4 |α| - 4 ≤ 0` for rank-one convexity of `anisoDM α γ`
when `|α| ≤ 1`. -/
theorem rankOneConvex_anisoDM_imp_threshold {α γ : ℝ} (hα : |α| ≤ 1)
    (hrc : RankOneConvex (anisoDM α γ)) :
    3 * γ ^ 2 + 2 * |α| * γ + 4 * |α| - 4 ≤ 0 := by
  suffices hpos : ∀ {β : ℝ}, 0 ≤ β → β ≤ 1 → RankOneConvex (anisoDM β γ) →
      3 * γ ^ 2 + 2 * β * γ + 4 * β - 4 ≤ 0 by
    by_cases h0 : 0 ≤ α
    · rw [abs_of_nonneg h0] at hα ⊢
      exact hpos h0 hα hrc
    · have hlt : α < 0 := lt_of_not_ge h0
      rw [abs_of_neg hlt] at hα ⊢
      have hrc_neg : RankOneConvex (anisoDM (-α) γ) := by
        have hcomp := hrc.comp_rot90
        convert hcomp using 1
        ext X
        exact anisoDM_neg_alpha α γ X
      exact hpos (by linarith) hα hrc_neg
  intro β hβ0 hβ1 hrcβ
  have hc2_nonneg : ∀ w zr : ℝ,
      0 ≤ (6 * β ^ 2 + 5 * β * γ - 14 * β - 6 * γ + 8) * w ^ 2 +
        4 * (β * γ + 2 * β - 2) * w * zr +
        (-β * γ - 2 * β + 6 * γ + 8) * zr ^ 2 := by
    intro w zr
    let A : Mat2 := !![zr / 2, -w / 2; w / 2, -zr / 2]
    let a₀ : Fin 2 → ℝ := ![-1, 1]
    let b₀ : Fin 2 → ℝ := ![1, 1]
    have hcvx := hrcβ A a₀ b₀
    set c₄ : ℝ := 4 * (β - 2) ^ 2
    set c₃ : ℝ := 4 * (β - 2) * (2 * β * w + γ * w + γ * zr - 2 * w + 2 * zr)
    set c₂ : ℝ := (6 * β ^ 2 + 5 * β * γ - 14 * β - 6 * γ + 8) * w ^ 2 +
      4 * (β * γ + 2 * β - 2) * w * zr +
      (-β * γ - 2 * β + 6 * γ + 8) * zr ^ 2
    set c₁ : ℝ := 2 * β ^ 2 * w ^ 3 + 2 * β * γ * w ^ 3 + β * γ * w ^ 2 * zr -
      β * γ * w * zr ^ 2 - 4 * β * w ^ 3 + 2 * β * w ^ 2 * zr - 2 * β * w * zr ^ 2 -
      2 * γ * w ^ 3 - 2 * γ * zr ^ 3 + 2 * w ^ 3 - 2 * w ^ 2 * zr + 2 * w * zr ^ 2 - 2 * zr ^ 3
    set c₀ : ℝ := anisoDM β γ A
    have hexp : (fun t : ℝ => anisoDM β γ (A + t • rankOne a₀ b₀)) =
        (fun t : ℝ => c₄ * t ^ 4 + c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀) := by
      ext t
      simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, A, a₀, b₀, rankOne,
        c₄, c₃, c₂, c₁, c₀, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hexp, quartic_convexOn_univ_iff] at hcvx
    have h0 := hcvx 0
    dsimp [c₂] at h0
    linarith
  have h_zr1 := hc2_nonneg 0 1
  have hden_le : β * γ + 2 * β - 6 * γ - 8 ≤ 0 := by linarith
  by_cases hden0 : β * γ + 2 * β - 6 * γ - 8 = 0
  · have hγ_neg : γ ≤ -6 / 5 := by nlinarith
    have hslope : 4 * (β * γ + 2 * β - 2) < 0 := by nlinarith
    set cw2 : ℝ := 6 * β ^ 2 + 5 * β * γ - 14 * β - 6 * γ + 8
    set sl : ℝ := 4 * (β * γ + 2 * β - 2)
    set z_test : ℝ := (|cw2| + 1) / (-sl)
    have htest := hc2_nonneg 1 z_test
    have hczr : -β * γ - 2 * β + 6 * γ + 8 = 0 := by linarith
    rw [hczr] at htest
    have hmul : sl * z_test = -(|cw2| + 1) := by
      dsimp [z_test]
      have hsl : sl ≠ 0 := ne_of_lt hslope
      field_simp
    have habs : cw2 ≤ |cw2| := le_abs_self cw2
    dsimp [cw2, sl] at hmul habs
    nlinarith
  · have hden_lt : β * γ + 2 * β - 6 * γ - 8 < 0 := lt_of_le_of_ne hden_le hden0
    set w_s : ℝ := 2 * (β * γ + 2 * β - 6 * γ - 8)
    set zr_s : ℝ := 4 * (β * γ + 2 * β - 2)
    have hstar := hc2_nonneg w_s zr_s
    have hfac : (6 * β ^ 2 + 5 * β * γ - 14 * β - 6 * γ + 8) * w_s ^ 2 +
        4 * (β * γ + 2 * β - 2) * w_s * zr_s +
        (-β * γ - 2 * β + 6 * γ + 8) * zr_s ^ 2 =
        12 * (β - 2) ^ 2 * (β * γ + 2 * β - 6 * γ - 8) *
          (3 * γ ^ 2 + 2 * β * γ + 4 * β - 4) := by
      dsimp [w_s, zr_s]; ring
    rw [hfac] at hstar
    have hb2 : 0 < 12 * (β - 2) ^ 2 := by
      have hne : β - 2 ≠ 0 := by linarith
      nlinarith [mul_self_pos.mpr hne]
    have hneg_fac : 12 * (β - 2) ^ 2 * (β * γ + 2 * β - 6 * γ - 8) < 0 :=
      mul_neg_of_pos_of_neg hb2 hden_lt
    nlinarith

end TruthMines.MorreyAnisotropicDM
