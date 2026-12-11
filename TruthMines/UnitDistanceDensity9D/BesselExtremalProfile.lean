import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import TruthMines.UnitDistanceDensity9D.SphericalProfiles
import TruthMines.UnitDistanceDensity9D.SpectralDual

/-!
# Exact Nine-Dimensional Two-Root Bessel Extremal Dual Profile `H₉*`

This module constructs and certifies the exact closed-form two-Bessel-root radial-derivative
extremal profile `extremalProfile` (`H₉*`) in `ℝ⁹`, governed by the first two positive roots
`firstBesselRoot9D` (`z₁ ∈ (5π/2, 3π)`) and `secondBesselRoot9D` (`z₂ ∈ (7π/2, 4π)`) of the
eleven-dimensional spherical Fourier profile `omega11`:

* `firstBesselRoot9D ∈ (8182561452 / 10⁹, 8182561453 / 10⁹)`,
* `secondBesselRoot9D ∈ (11704907154 / 10⁹, 11704907155 / 10⁹)`,
* `besselDualOpt` (`B₉* = 0.0028018681354618317...`), enclosed strictly inside
  `(28018681 / 10¹⁰, 14009341 / 5000000000)`, strictly improving James Davies' October 2026
  world-record upper bound `0.0028018974 = 14009487 / 5000000000` (`arXiv:2610.12301v1`, Table 1),
* exact factored derivative
  `H₉*'(t) = -t * (c9Opt / 9 + c7Opt / 441 * t² + besselDualOpt / 945 * t⁴) * omega11 t`,
* global nonnegativity `0 ≤ extremalProfile t` on `[0, ∞)` proved analytically via the two
  double zeros at `z₁` and `z₂` on `[0, 14]` and Lagrange's two-square Cauchy–Schwarz envelope
  on `[14, ∞)` (with zero numerical interval meshes).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity9D

noncomputable section

open Set

/-! ## Polynomial Numerator of `Ω₁₁` and Algebraic Sum-of-Squares Radicand -/

/-- Even quartic coefficient `P₄(z) = z⁴ - 45 z² + 105` of `sin z` in `z⁹ Ω₁₁(z) / 945`. -/
def besselQuartic (z : ℝ) : ℝ :=
  z ^ 4 - 45 * z ^ 2 + 105

/-- Odd cubic coefficient `Q₃(z) = 10 z³ - 105 z` of `cos z` in `z⁹ Ω₁₁(z) / 945`. -/
def besselCubic (z : ℝ) : ℝ :=
  10 * z ^ 3 - 105 * z

/-- Positive-coefficient octic radicand
`R₈(z) = P₄(z)² + Q₃(z)² = z⁸ + 10 z⁶ + 135 z⁴ + 1575 z² + 11025`. -/
def besselRadicand (z : ℝ) : ℝ :=
  z ^ 8 + 10 * z ^ 6 + 135 * z ^ 4 + 1575 * z ^ 2 + 11025

theorem besselQuartic_sq_add_besselCubic_sq (z : ℝ) :
    besselQuartic z ^ 2 + besselCubic z ^ 2 = besselRadicand z := by
  unfold besselQuartic besselCubic besselRadicand
  ring

theorem besselRadicand_pos (z : ℝ) : 0 < besselRadicand z := by
  unfold besselRadicand
  have h2 : 0 ≤ z ^ 2 := sq_nonneg z
  have h4 : 0 ≤ z ^ 4 := by positivity
  have h6 : 0 ≤ z ^ 6 := by positivity
  have h8 : 0 ≤ z ^ 8 := by positivity
  linarith

theorem besselRadicand_strictMonoOn : StrictMonoOn besselRadicand (Set.Ici 0) := by
  intro a ha b hb hab
  unfold besselRadicand
  have ha0 : 0 ≤ a := ha
  have h2 : a ^ 2 < b ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg ha0, abs_of_nonneg hb])
  have h4 : a ^ 4 < b ^ 4 := by
    have := pow_lt_pow_left₀ hab ha0 (by decide : 4 ≠ 0)
    exact this
  have h6 : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ hab ha0 (by decide : 6 ≠ 0)
  have h8 : a ^ 8 < b ^ 8 := pow_lt_pow_left₀ hab ha0 (by decide : 8 ≠ 0)
  linarith

theorem besselQuartic_pos_of_ge {z : ℝ} (hz : (33 : ℝ) / 5 ≤ z) : 0 < besselQuartic z := by
  unfold besselQuartic
  have hz2 : (33 / 5 : ℝ) ^ 2 ≤ z ^ 2 := by nlinarith
  nlinarith

theorem besselCubic_pos_of_ge {z : ℝ} (hz : (33 : ℝ) / 5 ≤ z) : 0 < besselCubic z := by
  unfold besselCubic
  have hz2 : (33 / 5 : ℝ) ^ 2 ≤ z ^ 2 := by nlinarith
  nlinarith

/-- Trigonometric numerator `g₁₁(z) = P₄(z) sin z + Q₃(z) cos z` satisfying
`omega11 z = 945 * omega11Num z / z⁹` for `z ≠ 0`. -/
def omega11Num (z : ℝ) : ℝ :=
  besselQuartic z * Real.sin z + besselCubic z * Real.cos z

theorem continuous_omega11Num : Continuous omega11Num := by
  unfold omega11Num besselQuartic besselCubic
  fun_prop

theorem omega11_eq_omega11Num {z : ℝ} (hz : z ≠ 0) :
    omega11 z = 945 * omega11Num z / z ^ 9 := by
  rw [omega11_of_ne_zero hz]
  unfold omega11Num besselQuartic besselCubic
  ring

theorem omega11_eq_zero_iff_omega11Num {z : ℝ} (hz : z ≠ 0) :
    omega11 z = 0 ↔ omega11Num z = 0 := by
  rw [omega11_eq_omega11Num hz, div_eq_zero_iff]
  have h9 : z ^ 9 ≠ 0 := pow_ne_zero 9 hz
  simp [h9]

theorem hasDerivAt_omega11Num (z : ℝ) :
    HasDerivAt omega11Num
      (z * (15 - 6 * z ^ 2) * Real.sin z + z ^ 2 * (z ^ 2 - 15) * Real.cos z) z := by
  unfold omega11Num besselQuartic besselCubic
  have hp : HasDerivAt (fun u : ℝ => u ^ 4 - 45 * u ^ 2 + 105) (4 * z ^ 3 - 90 * z) z := by
    have h := ((hasDerivAt_pow 4 z).sub ((hasDerivAt_pow 2 z).const_mul 45)).add
      (hasDerivAt_const z 105)
    convert h using 1; push_cast; ring
  have hq : HasDerivAt (fun u : ℝ => 10 * u ^ 3 - 105 * u) (30 * z ^ 2 - 105) z := by
    have h := ((hasDerivAt_pow 3 z).const_mul 10).sub ((hasDerivAt_id' z).const_mul 105)
    convert h using 1; push_cast; ring
  have htot := (hp.mul (Real.hasDerivAt_sin z)).add (hq.mul (Real.hasDerivAt_cos z))
  convert htot using 1
  ring

/-! ## Global Decic Lower Envelope and Complete Root Isolation of `Ω₁₁` on `(0, 9π/2]` -/

private theorem hasDerivAt_poly_odd19
    (c1 c3 c5 c7 c9 c11 c13 c15 c17 c19 : ℝ) (u : ℝ) :
    HasDerivAt (fun v : ℝ =>
      c1 * v + c3 * v ^ 3 + c5 * v ^ 5 + c7 * v ^ 7 + c9 * v ^ 9 +
        c11 * v ^ 11 + c13 * v ^ 13 + c15 * v ^ 15 + c17 * v ^ 17 + c19 * v ^ 19)
      (c1 + 3 * c3 * u ^ 2 + 5 * c5 * u ^ 4 + 7 * c7 * u ^ 6 + 9 * c9 * u ^ 8 +
        11 * c11 * u ^ 10 + 13 * c13 * u ^ 12 + 15 * c15 * u ^ 14 +
          17 * c17 * u ^ 16 + 19 * c19 * u ^ 18) u := by
  have h1 := (hasDerivAt_id' u).const_mul c1
  have h3 := (hasDerivAt_pow 3 u).const_mul c3
  have h5 := (hasDerivAt_pow 5 u).const_mul c5
  have h7 := (hasDerivAt_pow 7 u).const_mul c7
  have h9 := (hasDerivAt_pow 9 u).const_mul c9
  have h11 := (hasDerivAt_pow 11 u).const_mul c11
  have h13 := (hasDerivAt_pow 13 u).const_mul c13
  have h15 := (hasDerivAt_pow 15 u).const_mul c15
  have h17 := (hasDerivAt_pow 17 u).const_mul c17
  have h19 := (hasDerivAt_pow 19 u).const_mul c19
  have h := ((((((((h1.add h3).add h5).add h7).add h9).add h11).add h13).add h15).add h17).add h19
  convert h using 1
  push_cast; ring

/-- Universal degree-10 lower bound on `omega11 x` for all `x ∈ ℝ`, obtained by integrating
`cos_ge_deg10` against the ultraspherical weight `(315 / 256) (1 - u²)⁴`. -/
theorem omega11_ge_decic (x : ℝ) :
    1 - x ^ 2 / 22 + x ^ 4 / 1144 - x ^ 6 / 102960 +
      x ^ 8 / 14002560 - x ^ 10 / 2660486400 ≤ omega11 x := by
  rw [omega11_eq_integral]
  let P10 : ℝ → ℝ := fun z =>
    1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 + z ^ 8 / 40320 - z ^ 10 / 3628800
  have hint_eq :
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * P10 (x * u)) =
        (256 / 315 : ℝ) *
          (1 - x ^ 2 / 22 + x ^ 4 / 1144 - x ^ 6 / 102960 +
            x ^ 8 / 14002560 - x ^ 10 / 2660486400) := by
    let F : ℝ → ℝ := fun v =>
      1 * v +
      (-4 / 3 - x ^ 2 / 6) * v ^ 3 +
      (6 / 5 + 2 * x ^ 2 / 5 + x ^ 4 / 120) * v ^ 5 +
      (-4 / 7 - 3 * x ^ 2 / 7 - x ^ 4 / 42 - x ^ 6 / 5040) * v ^ 7 +
      (1 / 9 + 2 * x ^ 2 / 9 + x ^ 4 / 36 + x ^ 6 / 1620 + x ^ 8 / 362880) * v ^ 9 +
      (-x ^ 2 / 22 - x ^ 4 / 66 - x ^ 6 / 1320 - x ^ 8 / 110880 - x ^ 10 / 39916800) * v ^ 11 +
      (x ^ 4 / 312 + x ^ 6 / 2340 + x ^ 8 / 87360 + x ^ 10 / 11793600) * v ^ 13 +
      (-x ^ 6 / 10800 - x ^ 8 / 151200 - x ^ 10 / 9072000) * v ^ 15 +
      (x ^ 8 / 685440 + x ^ 10 / 15422400) * v ^ 17 +
      (-x ^ 10 / 68947200) * v ^ 19
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt F ((1 - u ^ 2) ^ 4 * P10 (x * u)) u := by
      intro u _
      have h := hasDerivAt_poly_odd19
        1
        (-4 / 3 - x ^ 2 / 6)
        (6 / 5 + 2 * x ^ 2 / 5 + x ^ 4 / 120)
        (-4 / 7 - 3 * x ^ 2 / 7 - x ^ 4 / 42 - x ^ 6 / 5040)
        (1 / 9 + 2 * x ^ 2 / 9 + x ^ 4 / 36 + x ^ 6 / 1620 + x ^ 8 / 362880)
        (-x ^ 2 / 22 - x ^ 4 / 66 - x ^ 6 / 1320 - x ^ 8 / 110880 - x ^ 10 / 39916800)
        (x ^ 4 / 312 + x ^ 6 / 2340 + x ^ 8 / 87360 + x ^ 10 / 11793600)
        (-x ^ 6 / 10800 - x ^ 8 / 151200 - x ^ 10 / 9072000)
        (x ^ 8 / 685440 + x ^ 10 / 15422400)
        (-x ^ 10 / 68947200) u
      change HasDerivAt F _ u at h
      convert h using 1
      dsimp only [P10]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u : ℝ => (1 - u ^ 2) ^ 4 * P10 (x * u)).intervalIntegrable _ _)]
    dsimp only [F]
    ring
  have hint_le :
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * P10 (x * u)) ≤
        ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 4 * Real.cos (x * u) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous fun u : ℝ => (1 - u ^ 2) ^ 4 * P10 (x * u)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u : ℝ => (1 - u ^ 2) ^ 4 * Real.cos (x * u)).intervalIntegrable _ _) ?_
    intro u _
    exact mul_le_mul_of_nonneg_left (cos_ge_deg10 (x * u)) (by positivity)
  linarith

theorem omega11_pos_of_le_33_div_5 {x : ℝ} (hx1 : x ≤ 33 / 5) (hx0 : 0 ≤ x) :
    0 < omega11 x := by
  have hdec := omega11_ge_decic x
  let s : ℝ := x ^ 2
  have hs0 : 0 ≤ s := sq_nonneg x
  have hs1 : 0 < 44 - s := by dsimp [s]; nlinarith
  have hbern :
      1 - x ^ 2 / 22 + x ^ 4 / 1144 - x ^ 6 / 102960 +
          x ^ 8 / 14002560 - x ^ 10 / 2660486400 =
        (1 / 164916224 : ℝ) * (44 - s) ^ 5 +
          (3 / 164916224 : ℝ) * s * (44 - s) ^ 4 +
          (3 / 133994432 : ℝ) * s ^ 2 * (44 - s) ^ 3 +
          (329 / 24118997760 : ℝ) * s ^ 3 * (44 - s) ^ 2 +
          (2287 / 546697282560 : ℝ) * s ^ 4 * (44 - s) +
          (22247 / 51936241843200 : ℝ) * s ^ 5 := by
    dsimp only [s]
    ring
  have hpos : 0 < 1 - x ^ 2 / 22 + x ^ 4 / 1144 - x ^ 6 / 102960 +
      x ^ 8 / 14002560 - x ^ 10 / 2660486400 := by
    rw [hbern]
    have ht0 : 0 < (1 / 164916224 : ℝ) * (44 - s) ^ 5 := by positivity
    have ht1 : 0 ≤ (3 / 164916224 : ℝ) * s * (44 - s) ^ 4 := by positivity
    have ht2 : 0 ≤ (3 / 133994432 : ℝ) * s ^ 2 * (44 - s) ^ 3 := by positivity
    have ht3 : 0 ≤ (329 / 24118997760 : ℝ) * s ^ 3 * (44 - s) ^ 2 := by positivity
    have ht4 : 0 ≤ (2287 / 546697282560 : ℝ) * s ^ 4 * (44 - s) := by positivity
    have ht5 : 0 ≤ (22247 / 51936241843200 : ℝ) * s ^ 5 := by positivity
    linarith
  linarith

private theorem sin_cos_not_both_zero (u : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ Real.sin u) (hc : 0 ≤ Real.cos u) :
    0 < a * Real.sin u + b * Real.cos u := by
  by_cases hsin : Real.sin u = 0
  · have hcos_ne : Real.cos u ≠ 0 := by
      intro hcos
      have h1 := Real.sin_sq_add_cos_sq u
      rw [hsin, hcos] at h1
      norm_num at h1
    have hcos_pos : 0 < Real.cos u := lt_of_le_of_ne hc hcos_ne.symm
    rw [hsin, mul_zero, zero_add]
    exact mul_pos hb hcos_pos
  · have hsin_pos : 0 < Real.sin u := lt_of_le_of_ne hs (Ne.symm hsin)
    have h2 : 0 ≤ b * Real.cos u := mul_nonneg hb.le hc
    linarith [mul_pos ha hsin_pos]

theorem omega11Num_pos_Ioc_first {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 5 * Real.pi / 2) :
    0 < omega11Num x := by
  by_cases hcut : x ≤ 33 / 5
  · have hom : 0 < omega11 x := omega11_pos_of_le_33_div_5 hcut hx0.le
    rw [omega11_eq_omega11Num hx0.ne'] at hom
    have hx9 : 0 < x ^ 9 := pow_pos hx0 9
    have hnum := (div_pos_iff_of_pos_right hx9).mp hom
    linarith
  · push Not at hcut
    have hpi_lt : Real.pi < 315 / 100 := by
      have := Real.pi_lt_d20
      linarith
    let u : ℝ := x - 2 * Real.pi
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have hu_le : u ≤ Real.pi / 2 := by dsimp [u]; linarith
    have hx_rew : x = u + (1 : ℕ) * (2 * Real.pi) := by dsimp [u]; push_cast; ring
    have hsin : Real.sin x = Real.sin u := by
      rw [hx_rew, Real.sin_add_nat_mul_two_pi]
    have hcos : Real.cos x = Real.cos u := by
      rw [hx_rew, Real.cos_add_nat_mul_two_pi]
    have hs_nn : 0 ≤ Real.sin u :=
      Real.sin_nonneg_of_nonneg_of_le_pi hu_pos.le (by linarith [Real.pi_pos])
    have hc_nn : 0 ≤ Real.cos u :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hu_le⟩
    unfold omega11Num
    rw [hsin, hcos]
    exact sin_cos_not_both_zero u (besselQuartic_pos_of_ge hcut.le)
      (besselCubic_pos_of_ge hcut.le) hs_nn hc_nn

theorem strictAntiOn_omega11Num_first :
    StrictAntiOn omega11Num (Set.Icc (5 * Real.pi / 2) (3 * Real.pi)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    continuous_omega11Num.continuousOn
    (fun z hz => (hasDerivAt_omega11Num z).hasDerivWithinAt) ?_
  intro z hz
  rw [interior_Icc] at hz
  let u : ℝ := 3 * Real.pi - z
  have hu0 : 0 < u := by dsimp [u]; linarith [hz.2]
  have hu1 : u < Real.pi / 2 := by dsimp [u]; linarith [hz.1]
  have hz_rew : z = (Real.pi - u) + (1 : ℕ) * (2 * Real.pi) := by dsimp [u]; push_cast; ring
  have hsin : Real.sin z = Real.sin u := by
    rw [hz_rew, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub]
  have hcos : Real.cos z = -Real.cos u := by
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]
  have hs_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
  have hc_pos : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu1⟩
  have hz_gt : (7 : ℝ) < z := by linarith [hz.1, Real.pi_gt_three]
  have hc1 : z * (15 - 6 * z ^ 2) < 0 := by nlinarith
  have hc2 : 0 < z ^ 2 * (z ^ 2 - 15) := by nlinarith
  rw [hsin, hcos]
  nlinarith

theorem omega11Num_neg_Icc_second {x : ℝ}
    (hx : x ∈ Set.Icc (3 * Real.pi) (7 * Real.pi / 2)) :
    omega11Num x < 0 := by
  let u : ℝ := x - 3 * Real.pi
  have hu0 : 0 ≤ u := by dsimp [u]; linarith [hx.1]
  have hu1 : u ≤ Real.pi / 2 := by dsimp [u]; linarith [hx.2]
  have hx_rew : x = (u + Real.pi) + (1 : ℕ) * (2 * Real.pi) := by dsimp [u]; push_cast; ring
  have hsin : Real.sin x = -Real.sin u := by
    rw [hx_rew, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
  have hcos : Real.cos x = -Real.cos u := by
    rw [hx_rew, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
  have hs_nn : 0 ≤ Real.sin u :=
    Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
  have hc_nn : 0 ≤ Real.cos u :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hu1⟩
  have hx_ge : (33 : ℝ) / 5 ≤ x := by linarith [hx.1, Real.pi_gt_three]
  have hpos := sin_cos_not_both_zero u (besselQuartic_pos_of_ge hx_ge)
    (besselCubic_pos_of_ge hx_ge) hs_nn hc_nn
  unfold omega11Num
  rw [hsin, hcos]
  linarith

theorem strictMonoOn_omega11Num_second :
    StrictMonoOn omega11Num (Set.Icc (7 * Real.pi / 2) (4 * Real.pi)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    continuous_omega11Num.continuousOn
    (fun z hz => (hasDerivAt_omega11Num z).hasDerivWithinAt) ?_
  intro z hz
  rw [interior_Icc] at hz
  let u : ℝ := 4 * Real.pi - z
  have hu0 : 0 < u := by dsimp [u]; linarith [hz.2]
  have hu1 : u < Real.pi / 2 := by dsimp [u]; linarith [hz.1]
  have hz_rew : z = (-u) + (2 : ℕ) * (2 * Real.pi) := by dsimp [u]; ring
  have hsin : Real.sin z = -Real.sin u := by
    rw [hz_rew, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
  have hcos : Real.cos z = Real.cos u := by
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
  have hs_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
  have hc_pos : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu1⟩
  have hz_gt : (10 : ℝ) < z := by linarith [hz.1, Real.pi_gt_three]
  have hc1 : z * (15 - 6 * z ^ 2) < 0 := by nlinarith
  have hc2 : 0 < z ^ 2 * (z ^ 2 - 15) := by nlinarith
  rw [hsin, hcos]
  nlinarith

theorem omega11Num_pos_Icc_third {x : ℝ}
    (hx : x ∈ Set.Icc (4 * Real.pi) (9 * Real.pi / 2)) :
    0 < omega11Num x := by
  let u : ℝ := x - 4 * Real.pi
  have hu0 : 0 ≤ u := by dsimp [u]; linarith [hx.1]
  have hu1 : u ≤ Real.pi / 2 := by dsimp [u]; linarith [hx.2]
  have hx_rew : x = u + (2 : ℕ) * (2 * Real.pi) := by dsimp [u]; ring
  have hsin : Real.sin x = Real.sin u := by
    rw [hx_rew, Real.sin_add_nat_mul_two_pi]
  have hcos : Real.cos x = Real.cos u := by
    rw [hx_rew, Real.cos_add_nat_mul_two_pi]
  have hs_nn : 0 ≤ Real.sin u :=
    Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
  have hc_nn : 0 ≤ Real.cos u :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hu1⟩
  have hx_ge : (33 : ℝ) / 5 ≤ x := by linarith [hx.1, Real.pi_gt_three]
  unfold omega11Num
  rw [hsin, hcos]
  exact sin_cos_not_both_zero u (besselQuartic_pos_of_ge hx_ge)
    (besselCubic_pos_of_ge hx_ge) hs_nn hc_nn

/-! ## Existence, Uniqueness, and `10⁻⁹` Rational Enclosures of `z₁` and `z₂` -/

/-- Unique existence of the first positive root `z₁ ∈ (5π/2, 3π)` of `Ω₁₁(z) = 0`. -/
theorem existsUnique_firstBesselRoot9D :
    ∃! z : ℝ, z ∈ Set.Ioo (5 * Real.pi / 2) (3 * Real.pi) ∧ omega11 z = 0 := by
  have ha_lt_b : 5 * Real.pi / 2 < 3 * Real.pi := by linarith [Real.pi_pos]
  have hfa : 0 < omega11Num (5 * Real.pi / 2) :=
    omega11Num_pos_Ioc_first (by linarith [Real.pi_pos]) le_rfl
  have hfb : omega11Num (3 * Real.pi) < 0 :=
    omega11Num_neg_Icc_second ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hivt : (0 : ℝ) ∈ omega11Num '' Set.Icc (5 * Real.pi / 2) (3 * Real.pi) :=
    intermediate_value_Icc' ha_lt_b.le continuous_omega11Num.continuousOn ⟨hfb.le, hfa.le⟩
  rcases hivt with ⟨z, hz_mem, hz_zero⟩
  have hz_ne_a : z ≠ 5 * Real.pi / 2 := by
    rintro rfl; linarith
  have hz_ne_b : z ≠ 3 * Real.pi := by
    rintro rfl; linarith
  have hz_ioo : z ∈ Set.Ioo (5 * Real.pi / 2) (3 * Real.pi) :=
    ⟨lt_of_le_of_ne hz_mem.1 hz_ne_a.symm, lt_of_le_of_ne hz_mem.2 hz_ne_b⟩
  have hz_pos : 0 < z := by linarith [hz_ioo.1, Real.pi_pos]
  refine ⟨z, ⟨hz_ioo, (omega11_eq_zero_iff_omega11Num hz_pos.ne').mpr hz_zero⟩, ?_⟩
  rintro w ⟨hw_ioo, hw_om⟩
  have hw_pos : 0 < w := by linarith [hw_ioo.1, Real.pi_pos]
  have hw_zero : omega11Num w = 0 := (omega11_eq_zero_iff_omega11Num hw_pos.ne').mp hw_om
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := strictAntiOn_omega11Num_first (Ioo_subset_Icc_self hw_ioo) (Ioo_subset_Icc_self hz_ioo) hlt
    linarith
  · have := strictAntiOn_omega11Num_first (Ioo_subset_Icc_self hz_ioo) (Ioo_subset_Icc_self hw_ioo) hgt
    linarith

/-- First positive root `z₁ ≈ 8.1825614526` of `Ω₁₁(z) = 0`. -/
def firstBesselRoot9D : ℝ :=
  Classical.choose existsUnique_firstBesselRoot9D.exists

theorem firstBesselRoot9D_mem :
    firstBesselRoot9D ∈ Set.Ioo (5 * Real.pi / 2) (3 * Real.pi) :=
  (Classical.choose_spec existsUnique_firstBesselRoot9D.exists).1

theorem omega11_firstBesselRoot9D : omega11 firstBesselRoot9D = 0 :=
  (Classical.choose_spec existsUnique_firstBesselRoot9D.exists).2

theorem firstBesselRoot9D_pos : 0 < firstBesselRoot9D := by
  linarith [firstBesselRoot9D_mem.1, Real.pi_pos]

theorem omega11Num_firstBesselRoot9D : omega11Num firstBesselRoot9D = 0 :=
  (omega11_eq_zero_iff_omega11Num firstBesselRoot9D_pos.ne').mp omega11_firstBesselRoot9D

/-- Unique existence of the second positive root `z₂ ∈ (7π/2, 4π)` of `Ω₁₁(z) = 0`. -/
theorem existsUnique_secondBesselRoot9D :
    ∃! z : ℝ, z ∈ Set.Ioo (7 * Real.pi / 2) (4 * Real.pi) ∧ omega11 z = 0 := by
  have ha_lt_b : 7 * Real.pi / 2 < 4 * Real.pi := by linarith [Real.pi_pos]
  have hfa : omega11Num (7 * Real.pi / 2) < 0 :=
    omega11Num_neg_Icc_second ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hfb : 0 < omega11Num (4 * Real.pi) :=
    omega11Num_pos_Icc_third ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hivt : (0 : ℝ) ∈ omega11Num '' Set.Icc (7 * Real.pi / 2) (4 * Real.pi) :=
    intermediate_value_Icc ha_lt_b.le continuous_omega11Num.continuousOn ⟨hfa.le, hfb.le⟩
  rcases hivt with ⟨z, hz_mem, hz_zero⟩
  have hz_ne_a : z ≠ 7 * Real.pi / 2 := by
    rintro rfl; linarith
  have hz_ne_b : z ≠ 4 * Real.pi := by
    rintro rfl; linarith
  have hz_ioo : z ∈ Set.Ioo (7 * Real.pi / 2) (4 * Real.pi) :=
    ⟨lt_of_le_of_ne hz_mem.1 hz_ne_a.symm, lt_of_le_of_ne hz_mem.2 hz_ne_b⟩
  have hz_pos : 0 < z := by linarith [hz_ioo.1, Real.pi_pos]
  refine ⟨z, ⟨hz_ioo, (omega11_eq_zero_iff_omega11Num hz_pos.ne').mpr hz_zero⟩, ?_⟩
  rintro w ⟨hw_ioo, hw_om⟩
  have hw_pos : 0 < w := by linarith [hw_ioo.1, Real.pi_pos]
  have hw_zero : omega11Num w = 0 := (omega11_eq_zero_iff_omega11Num hw_pos.ne').mp hw_om
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := strictMonoOn_omega11Num_second (Ioo_subset_Icc_self hw_ioo) (Ioo_subset_Icc_self hz_ioo) hlt
    linarith
  · have := strictMonoOn_omega11Num_second (Ioo_subset_Icc_self hz_ioo) (Ioo_subset_Icc_self hw_ioo) hgt
    linarith

/-- Second positive root `z₂ ≈ 11.7049071546` of `Ω₁₁(z) = 0`. -/
def secondBesselRoot9D : ℝ :=
  Classical.choose existsUnique_secondBesselRoot9D.exists

theorem secondBesselRoot9D_mem :
    secondBesselRoot9D ∈ Set.Ioo (7 * Real.pi / 2) (4 * Real.pi) :=
  (Classical.choose_spec existsUnique_secondBesselRoot9D.exists).1

theorem omega11_secondBesselRoot9D : omega11 secondBesselRoot9D = 0 :=
  (Classical.choose_spec existsUnique_secondBesselRoot9D.exists).2

theorem secondBesselRoot9D_pos : 0 < secondBesselRoot9D := by
  linarith [secondBesselRoot9D_mem.1, Real.pi_pos]

theorem omega11Num_secondBesselRoot9D : omega11Num secondBesselRoot9D = 0 :=
  (omega11_eq_zero_iff_omega11Num secondBesselRoot9D_pos.ne').mp omega11_secondBesselRoot9D

theorem firstBesselRoot9D_lt_secondBesselRoot9D :
    firstBesselRoot9D < secondBesselRoot9D := by
  linarith [firstBesselRoot9D_mem.2, secondBesselRoot9D_mem.1, Real.pi_pos]

/-- Certified `10⁻⁹` lower bound `8182561452 / 10⁹ < firstBesselRoot9D`. -/
theorem firstBesselRoot9D_gt : (8182561452 : ℝ) / 10 ^ 9 < firstBesselRoot9D := by
  let z : ℝ := (8182561452 : ℝ) / 10 ^ 9
  have hpi_lo : (3141592653589 : ℝ) / 10 ^ 12 < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141592653590 : ℝ) / 10 ^ 12 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hz_mem : z ∈ Set.Icc (5 * Real.pi / 2) (3 * Real.pi) := by
    dsimp [z]; constructor <;> linarith
  let s : ℝ := 3 * Real.pi - z
  let s_lo : ℝ := 3 * ((3141592653589 : ℝ) / 10 ^ 12) - z
  have hs_lo_pos : 0 < s_lo := by dsimp [s_lo, z]; norm_num
  have hs_ge : s_lo ≤ s := by dsimp [s, s_lo]; linarith
  have hs_le_half : s ≤ Real.pi / 2 := by dsimp [s, z]; linarith
  have hz_rew : z = (Real.pi - s) + (1 : ℕ) * (2 * Real.pi) := by dsimp [s]; push_cast; ring
  have hsin_eq : Real.sin z = Real.sin s := by
    rw [hz_rew, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub]
  have hcos_eq : Real.cos z = -Real.cos s := by
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]
  have hsin_mono : Real.sin s_lo ≤ Real.sin s :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hs_le_half hs_ge
  have hcos_anti : Real.cos s ≤ Real.cos s_lo :=
    Real.cos_le_cos_of_nonneg_of_le_pi hs_lo_pos.le (by linarith [Real.pi_pos]) hs_ge
  have hsin_poly := sin_ge_deg15 hs_lo_pos.le
  have hcos_poly := cos_le_deg16 s_lo
  have hp4_pos : 0 < besselQuartic z := besselQuartic_pos_of_ge (by dsimp [z]; norm_num)
  have hq3_pos : 0 < besselCubic z := besselCubic_pos_of_ge (by dsimp [z]; norm_num)
  have hgz_pos : 0 < omega11Num z := by
    unfold omega11Num
    rw [hsin_eq, hcos_eq]
    have h1 : besselQuartic z * (s_lo - s_lo ^ 3 / 6 + s_lo ^ 5 / 120 - s_lo ^ 7 / 5040 +
        s_lo ^ 9 / 362880 - s_lo ^ 11 / 39916800 + s_lo ^ 13 / 6227020800 -
          s_lo ^ 15 / 1307674368000) ≤ besselQuartic z * Real.sin s :=
      mul_le_mul_of_nonneg_left (hsin_poly.trans hsin_mono) hp4_pos.le
    have h2 : besselCubic z * Real.cos s ≤
        besselCubic z * (1 - s_lo ^ 2 / 2 + s_lo ^ 4 / 24 - s_lo ^ 6 / 720 +
          s_lo ^ 8 / 40320 - s_lo ^ 10 / 3628800 + s_lo ^ 12 / 479001600 -
            s_lo ^ 14 / 87178291200 + s_lo ^ 16 / 20922789888000) :=
      mul_le_mul_of_nonneg_left (hcos_anti.trans hcos_poly) hq3_pos.le
    have hnum : (0 : ℝ) <
        besselQuartic z * (s_lo - s_lo ^ 3 / 6 + s_lo ^ 5 / 120 - s_lo ^ 7 / 5040 +
          s_lo ^ 9 / 362880 - s_lo ^ 11 / 39916800 + s_lo ^ 13 / 6227020800 -
            s_lo ^ 15 / 1307674368000) -
        besselCubic z * (1 - s_lo ^ 2 / 2 + s_lo ^ 4 / 24 - s_lo ^ 6 / 720 +
          s_lo ^ 8 / 40320 - s_lo ^ 10 / 3628800 + s_lo ^ 12 / 479001600 -
            s_lo ^ 14 / 87178291200 + s_lo ^ 16 / 20922789888000) := by
      dsimp [besselQuartic, besselCubic, s_lo, z]
      norm_num
    rw [mul_neg, ← sub_eq_add_neg]
    exact lt_of_lt_of_le hnum (sub_le_sub h1 h2)
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · change firstBesselRoot9D = z at heq; rw [← heq] at hgz_pos; linarith [omega11Num_firstBesselRoot9D]
  · have := strictAntiOn_omega11Num_first
      (Ioo_subset_Icc_self firstBesselRoot9D_mem) hz_mem hlt
    linarith [omega11Num_firstBesselRoot9D]

/-- Certified `10⁻⁹` upper bound `firstBesselRoot9D < 8182561453 / 10⁹`. -/
theorem firstBesselRoot9D_lt : firstBesselRoot9D < (8182561453 : ℝ) / 10 ^ 9 := by
  let z : ℝ := (8182561453 : ℝ) / 10 ^ 9
  have hpi_lo : (3141592653589 : ℝ) / 10 ^ 12 < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141592653590 : ℝ) / 10 ^ 12 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hz_mem : z ∈ Set.Icc (5 * Real.pi / 2) (3 * Real.pi) := by
    dsimp [z]; constructor <;> linarith
  let s : ℝ := 3 * Real.pi - z
  let s_hi : ℝ := 3 * ((3141592653590 : ℝ) / 10 ^ 12) - z
  have hs_pos : 0 < s := by dsimp [s, z]; linarith
  have hs_le : s ≤ s_hi := by dsimp [s, s_hi]; linarith
  have hs_hi_le : s_hi ≤ Real.pi / 2 := by dsimp [s_hi, z]; linarith
  have hz_rew : z = (Real.pi - s) + (1 : ℕ) * (2 * Real.pi) := by dsimp [s]; push_cast; ring
  have hsin_eq : Real.sin z = Real.sin s := by
    rw [hz_rew, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub]
  have hcos_eq : Real.cos z = -Real.cos s := by
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]
  have hsin_mono : Real.sin s ≤ Real.sin s_hi :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hs_hi_le hs_le
  have hcos_anti : Real.cos s_hi ≤ Real.cos s :=
    Real.cos_le_cos_of_nonneg_of_le_pi hs_pos.le (by dsimp [s_hi, z]; linarith) hs_le
  have hsin_poly := sin_le_deg13 (hs_pos.le.trans hs_le)
  have hcos_poly := cos_ge_deg14 s_hi
  have hp4_pos : 0 < besselQuartic z := besselQuartic_pos_of_ge (by dsimp [z]; norm_num)
  have hq3_pos : 0 < besselCubic z := besselCubic_pos_of_ge (by dsimp [z]; norm_num)
  have hgz_neg : omega11Num z < 0 := by
    unfold omega11Num
    rw [hsin_eq, hcos_eq]
    have h1 : besselQuartic z * Real.sin s ≤
        besselQuartic z * (s_hi - s_hi ^ 3 / 6 + s_hi ^ 5 / 120 - s_hi ^ 7 / 5040 +
          s_hi ^ 9 / 362880 - s_hi ^ 11 / 39916800 + s_hi ^ 13 / 6227020800) :=
      mul_le_mul_of_nonneg_left (hsin_mono.trans hsin_poly) hp4_pos.le
    have h2 : besselCubic z * (1 - s_hi ^ 2 / 2 + s_hi ^ 4 / 24 - s_hi ^ 6 / 720 +
        s_hi ^ 8 / 40320 - s_hi ^ 10 / 3628800 + s_hi ^ 12 / 479001600 -
          s_hi ^ 14 / 87178291200) ≤ besselCubic z * Real.cos s :=
      mul_le_mul_of_nonneg_left (hcos_poly.trans hcos_anti) hq3_pos.le
    have hnum :
        besselQuartic z * (s_hi - s_hi ^ 3 / 6 + s_hi ^ 5 / 120 - s_hi ^ 7 / 5040 +
          s_hi ^ 9 / 362880 - s_hi ^ 11 / 39916800 + s_hi ^ 13 / 6227020800) -
        besselCubic z * (1 - s_hi ^ 2 / 2 + s_hi ^ 4 / 24 - s_hi ^ 6 / 720 +
          s_hi ^ 8 / 40320 - s_hi ^ 10 / 3628800 + s_hi ^ 12 / 479001600 -
            s_hi ^ 14 / 87178291200) < 0 := by
      dsimp [besselQuartic, besselCubic, s_hi, z]
      norm_num
    rw [mul_neg, ← sub_eq_add_neg]
    exact lt_of_le_of_lt (sub_le_sub h1 h2) hnum
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · change z = firstBesselRoot9D at heq; rw [heq] at hgz_neg; linarith [omega11Num_firstBesselRoot9D]
  · have := strictAntiOn_omega11Num_first hz_mem
      (Ioo_subset_Icc_self firstBesselRoot9D_mem) hlt
    linarith [omega11Num_firstBesselRoot9D]

/-- Certified `10⁻⁹` lower bound `11704907154 / 10⁹ < secondBesselRoot9D`. -/
theorem secondBesselRoot9D_gt : (11704907154 : ℝ) / 10 ^ 9 < secondBesselRoot9D := by
  let z : ℝ := (11704907154 : ℝ) / 10 ^ 9
  have hpi_lo : (3141592653589 : ℝ) / 10 ^ 12 < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141592653590 : ℝ) / 10 ^ 12 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hz_mem : z ∈ Set.Icc (7 * Real.pi / 2) (4 * Real.pi) := by
    dsimp [z]; constructor <;> linarith
  let s : ℝ := 4 * Real.pi - z
  let s_lo : ℝ := 4 * ((3141592653589 : ℝ) / 10 ^ 12) - z
  have hs_lo_pos : 0 < s_lo := by dsimp [s_lo, z]; norm_num
  have hs_ge : s_lo ≤ s := by dsimp [s, s_lo]; linarith
  have hs_le_half : s ≤ Real.pi / 2 := by dsimp [s, z]; linarith
  have hz_rew : z = (-s) + (2 : ℕ) * (2 * Real.pi) := by dsimp [s]; ring
  have hsin_eq : Real.sin z = -Real.sin s := by
    rw [hz_rew, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
  have hcos_eq : Real.cos z = Real.cos s := by
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
  have hsin_mono : Real.sin s_lo ≤ Real.sin s :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hs_le_half hs_ge
  have hcos_anti : Real.cos s ≤ Real.cos s_lo :=
    Real.cos_le_cos_of_nonneg_of_le_pi hs_lo_pos.le (by linarith [Real.pi_pos]) hs_ge
  have hsin_poly := sin_ge_deg11 hs_lo_pos.le
  have hcos_poly := cos_le_deg12 s_lo
  have hp4_pos : 0 < besselQuartic z := besselQuartic_pos_of_ge (by dsimp [z]; norm_num)
  have hq3_pos : 0 < besselCubic z := besselCubic_pos_of_ge (by dsimp [z]; norm_num)
  have hgz_neg : omega11Num z < 0 := by
    unfold omega11Num
    rw [hsin_eq, hcos_eq]
    have h1 : besselQuartic z * (s_lo - s_lo ^ 3 / 6 + s_lo ^ 5 / 120 - s_lo ^ 7 / 5040 +
        s_lo ^ 9 / 362880 - s_lo ^ 11 / 39916800) ≤ besselQuartic z * Real.sin s :=
      mul_le_mul_of_nonneg_left (hsin_poly.trans hsin_mono) hp4_pos.le
    have h2 : besselCubic z * Real.cos s ≤
        besselCubic z * (1 - s_lo ^ 2 / 2 + s_lo ^ 4 / 24 - s_lo ^ 6 / 720 +
          s_lo ^ 8 / 40320 - s_lo ^ 10 / 3628800 + s_lo ^ 12 / 479001600) :=
      mul_le_mul_of_nonneg_left (hcos_anti.trans hcos_poly) hq3_pos.le
    have hnum :
        -besselQuartic z * (s_lo - s_lo ^ 3 / 6 + s_lo ^ 5 / 120 - s_lo ^ 7 / 5040 +
          s_lo ^ 9 / 362880 - s_lo ^ 11 / 39916800) +
        besselCubic z * (1 - s_lo ^ 2 / 2 + s_lo ^ 4 / 24 - s_lo ^ 6 / 720 +
          s_lo ^ 8 / 40320 - s_lo ^ 10 / 3628800 + s_lo ^ 12 / 479001600) < 0 := by
      dsimp [besselQuartic, besselCubic, s_lo, z]
      norm_num
    rw [mul_neg]
    have hsub : -(besselQuartic z * Real.sin s) + besselCubic z * Real.cos s ≤
        -besselQuartic z * (s_lo - s_lo ^ 3 / 6 + s_lo ^ 5 / 120 - s_lo ^ 7 / 5040 +
          s_lo ^ 9 / 362880 - s_lo ^ 11 / 39916800) +
        besselCubic z * (1 - s_lo ^ 2 / 2 + s_lo ^ 4 / 24 - s_lo ^ 6 / 720 +
          s_lo ^ 8 / 40320 - s_lo ^ 10 / 3628800 + s_lo ^ 12 / 479001600) := by
      rw [neg_mul]; exact add_le_add (neg_le_neg h1) h2
    exact lt_of_le_of_lt hsub hnum
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · change secondBesselRoot9D = z at heq; rw [← heq] at hgz_neg; linarith [omega11Num_secondBesselRoot9D]
  · have := strictMonoOn_omega11Num_second
      (Ioo_subset_Icc_self secondBesselRoot9D_mem) hz_mem hlt
    linarith [omega11Num_secondBesselRoot9D]

/-- Certified `10⁻⁹` upper bound `secondBesselRoot9D < 11704907155 / 10⁹`. -/
theorem secondBesselRoot9D_lt : secondBesselRoot9D < (11704907155 : ℝ) / 10 ^ 9 := by
  let z : ℝ := (11704907155 : ℝ) / 10 ^ 9
  have hpi_lo : (3141592653589 : ℝ) / 10 ^ 12 < Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141592653590 : ℝ) / 10 ^ 12 := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hz_mem : z ∈ Set.Icc (7 * Real.pi / 2) (4 * Real.pi) := by
    dsimp [z]; constructor <;> linarith
  let s : ℝ := 4 * Real.pi - z
  let s_hi : ℝ := 4 * ((3141592653590 : ℝ) / 10 ^ 12) - z
  have hs_pos : 0 < s := by dsimp [s, z]; linarith
  have hs_le : s ≤ s_hi := by dsimp [s, s_hi]; linarith
  have hs_hi_le : s_hi ≤ Real.pi / 2 := by dsimp [s_hi, z]; linarith
  have hz_rew : z = (-s) + (2 : ℕ) * (2 * Real.pi) := by dsimp [s]; ring
  have hsin_eq : Real.sin z = -Real.sin s := by
    rw [hz_rew, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
  have hcos_eq : Real.cos z = Real.cos s := by
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
  have hsin_mono : Real.sin s ≤ Real.sin s_hi :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hs_hi_le hs_le
  have hcos_anti : Real.cos s_hi ≤ Real.cos s :=
    Real.cos_le_cos_of_nonneg_of_le_pi hs_pos.le (by dsimp [s_hi, z]; linarith) hs_le
  have hsin_poly := sin_le_deg13 (hs_pos.le.trans hs_le)
  have hcos_poly := cos_ge_deg14 s_hi
  have hp4_pos : 0 < besselQuartic z := besselQuartic_pos_of_ge (by dsimp [z]; norm_num)
  have hq3_pos : 0 < besselCubic z := besselCubic_pos_of_ge (by dsimp [z]; norm_num)
  have hgz_pos : 0 < omega11Num z := by
    unfold omega11Num
    rw [hsin_eq, hcos_eq]
    have h1 : besselQuartic z * Real.sin s ≤
        besselQuartic z * (s_hi - s_hi ^ 3 / 6 + s_hi ^ 5 / 120 - s_hi ^ 7 / 5040 +
          s_hi ^ 9 / 362880 - s_hi ^ 11 / 39916800 + s_hi ^ 13 / 6227020800) :=
      mul_le_mul_of_nonneg_left (hsin_mono.trans hsin_poly) hp4_pos.le
    have h2 : besselCubic z * (1 - s_hi ^ 2 / 2 + s_hi ^ 4 / 24 - s_hi ^ 6 / 720 +
        s_hi ^ 8 / 40320 - s_hi ^ 10 / 3628800 + s_hi ^ 12 / 479001600 -
          s_hi ^ 14 / 87178291200) ≤ besselCubic z * Real.cos s :=
      mul_le_mul_of_nonneg_left (hcos_poly.trans hcos_anti) hq3_pos.le
    have hnum : (0 : ℝ) <
        -besselQuartic z * (s_hi - s_hi ^ 3 / 6 + s_hi ^ 5 / 120 - s_hi ^ 7 / 5040 +
          s_hi ^ 9 / 362880 - s_hi ^ 11 / 39916800 + s_hi ^ 13 / 6227020800) +
        besselCubic z * (1 - s_hi ^ 2 / 2 + s_hi ^ 4 / 24 - s_hi ^ 6 / 720 +
          s_hi ^ 8 / 40320 - s_hi ^ 10 / 3628800 + s_hi ^ 12 / 479001600 -
            s_hi ^ 14 / 87178291200) := by
      dsimp [besselQuartic, besselCubic, s_hi, z]
      norm_num
    rw [mul_neg]
    have hsub : -besselQuartic z * (s_hi - s_hi ^ 3 / 6 + s_hi ^ 5 / 120 - s_hi ^ 7 / 5040 +
          s_hi ^ 9 / 362880 - s_hi ^ 11 / 39916800 + s_hi ^ 13 / 6227020800) +
        besselCubic z * (1 - s_hi ^ 2 / 2 + s_hi ^ 4 / 24 - s_hi ^ 6 / 720 +
          s_hi ^ 8 / 40320 - s_hi ^ 10 / 3628800 + s_hi ^ 12 / 479001600 -
            s_hi ^ 14 / 87178291200) ≤
        -(besselQuartic z * Real.sin s) + besselCubic z * Real.cos s := by
      rw [neg_mul]; exact add_le_add (neg_le_neg h1) h2
    exact lt_of_lt_of_le hnum hsub
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · change z = secondBesselRoot9D at heq; rw [heq] at hgz_pos; linarith [omega11Num_secondBesselRoot9D]
  · have := strictMonoOn_omega11Num_second hz_mem
      (Ioo_subset_Icc_self secondBesselRoot9D_mem) hlt
    linarith [omega11Num_secondBesselRoot9D]

/-! ## Complete Sign Table of `Ω₁₁` on `[0, 9π/2]` -/

theorem omega11_pos_of_lt_first {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < firstBesselRoot9D) :
    0 < omega11 t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  · rw [omega11_eq_omega11Num ht_pos.ne']
    have ht9 : 0 < t ^ 9 := pow_pos ht_pos 9
    refine div_pos (mul_pos (by norm_num) ?_) ht9
    by_cases h5 : t ≤ 5 * Real.pi / 2
    · exact omega11Num_pos_Ioc_first ht_pos h5
    · push Not at h5
      have := strictAntiOn_omega11Num_first
        ⟨h5.le, ht1.le.trans firstBesselRoot9D_mem.2.le⟩
        (Ioo_subset_Icc_self firstBesselRoot9D_mem) ht1
      linarith [omega11Num_firstBesselRoot9D]

theorem omega11_neg_of_between_roots {t : ℝ}
    (ht1 : firstBesselRoot9D < t) (ht2 : t < secondBesselRoot9D) :
    omega11 t < 0 := by
  have ht_pos : 0 < t := firstBesselRoot9D_pos.trans ht1
  rw [omega11_eq_omega11Num ht_pos.ne']
  have ht9 : 0 < t ^ 9 := pow_pos ht_pos 9
  refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) ?_) ht9
  by_cases h3pi : t ≤ 3 * Real.pi
  · have := strictAntiOn_omega11Num_first
      (Ioo_subset_Icc_self firstBesselRoot9D_mem)
      ⟨(firstBesselRoot9D_mem.1.trans ht1).le, h3pi⟩ ht1
    linarith [omega11Num_firstBesselRoot9D]
  · push Not at h3pi
    by_cases h7pi : t ≤ 7 * Real.pi / 2
    · exact omega11Num_neg_Icc_second ⟨h3pi.le, h7pi⟩
    · push Not at h7pi
      have := strictMonoOn_omega11Num_second
        ⟨h7pi.le, ht2.le.trans secondBesselRoot9D_mem.2.le⟩
        (Ioo_subset_Icc_self secondBesselRoot9D_mem) ht2
      linarith [omega11Num_secondBesselRoot9D]

theorem omega11_nonpos_of_Icc_roots {t : ℝ}
    (ht1 : firstBesselRoot9D ≤ t) (ht2 : t ≤ secondBesselRoot9D) :
    omega11 t ≤ 0 := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt1
  · simp [omega11_firstBesselRoot9D]
  · rcases eq_or_lt_of_le ht2 with rfl | hlt2
    · simp [omega11_secondBesselRoot9D]
    · exact (omega11_neg_of_between_roots hlt1 hlt2).le

theorem omega11_pos_of_gt_second {t : ℝ}
    (ht1 : secondBesselRoot9D < t) (ht2 : t ≤ 9 * Real.pi / 2) :
    0 < omega11 t := by
  have ht_pos : 0 < t := secondBesselRoot9D_pos.trans ht1
  rw [omega11_eq_omega11Num ht_pos.ne']
  have ht9 : 0 < t ^ 9 := pow_pos ht_pos 9
  refine div_pos (mul_pos (by norm_num) ?_) ht9
  by_cases h4pi : t ≤ 4 * Real.pi
  · have := strictMonoOn_omega11Num_second
      (Ioo_subset_Icc_self secondBesselRoot9D_mem)
      ⟨(secondBesselRoot9D_mem.1.trans ht1).le, h4pi⟩ ht1
    linarith [omega11Num_secondBesselRoot9D]
  · push Not at h4pi
    exact omega11Num_pos_Icc_third ⟨h4pi.le, ht2⟩

/-! ## Exact Algebraic Reduction of `(Ω₉, Ω₇, Ω₅, sinc, cos)` at Roots of `Ω₁₁` -/

theorem omega9_at_omega11Num_zero {z : ℝ} (hz : z ≠ 0) (hp4 : besselQuartic z ≠ 0)
    (hroot : omega11Num z = 0) :
    omega9 z = 105 * Real.cos z / besselQuartic z := by
  have hsin : besselQuartic z * Real.sin z = -besselCubic z * Real.cos z := by
    unfold omega11Num at hroot; linarith
  rw [omega9_of_ne_zero hz, div_eq_div_iff (pow_ne_zero 7 hz) hp4]
  have hkey :
      105 * ((15 - 6 * z ^ 2) * (besselQuartic z * Real.sin z) -
          besselQuartic z * (15 * z - z ^ 3) * Real.cos z) =
        105 * Real.cos z * z ^ 7 := by
    rw [hsin]
    unfold besselQuartic besselCubic
    ring
  calc 105 * ((15 - 6 * z ^ 2) * Real.sin z - (15 * z - z ^ 3) * Real.cos z) * besselQuartic z
      = 105 * ((15 - 6 * z ^ 2) * (besselQuartic z * Real.sin z) -
          besselQuartic z * (15 * z - z ^ 3) * Real.cos z) := by ring
    _ = 105 * Real.cos z * z ^ 7 := hkey

theorem omega7_at_omega11_zero {z : ℝ} (hroot : omega11 z = 0) :
    omega7 z = omega9 z := by
  rw [omega7_eq_omega9_sub_omega11 z, hroot, mul_zero, sub_zero]

theorem omega5_at_omega11_zero {z : ℝ} (hroot : omega11 z = 0) :
    omega5 z = (1 - z ^ 2 / 35) * omega9 z := by
  rw [omega5_eq_omega7_sub_omega9 z, omega7_at_omega11_zero hroot]
  ring

theorem sinc_at_omega11_zero {z : ℝ} (hroot : omega11 z = 0) :
    Real.sinc z = (1 - 2 * z ^ 2 / 21) * omega9 z := by
  rw [sinc_eq_omega5_sub_omega7 z, omega5_at_omega11_zero hroot, omega7_at_omega11_zero hroot]
  ring

theorem cos_sq_at_omega11Num_zero {z : ℝ} (hroot : omega11Num z = 0) :
    Real.cos z ^ 2 = besselQuartic z ^ 2 / besselRadicand z := by
  have hsin : besselQuartic z * Real.sin z = -besselCubic z * Real.cos z := by
    unfold omega11Num at hroot; linarith
  have hrad_ne : besselRadicand z ≠ 0 := (besselRadicand_pos z).ne'
  rw [eq_div_iff hrad_ne, ← besselQuartic_sq_add_besselCubic_sq z]
  calc Real.cos z ^ 2 * (besselQuartic z ^ 2 + besselCubic z ^ 2)
      = besselQuartic z ^ 2 * Real.cos z ^ 2 + (-besselCubic z * Real.cos z) ^ 2 := by ring
    _ = besselQuartic z ^ 2 * Real.cos z ^ 2 + (besselQuartic z * Real.sin z) ^ 2 := by rw [← hsin]
    _ = besselQuartic z ^ 2 * (Real.sin z ^ 2 + Real.cos z ^ 2) := by ring
    _ = besselQuartic z ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem cos_firstBesselRoot9D :
    Real.cos firstBesselRoot9D =
      -besselQuartic firstBesselRoot9D / Real.sqrt (besselRadicand firstBesselRoot9D) := by
  let z := firstBesselRoot9D
  have hsq := cos_sq_at_omega11Num_zero omega11Num_firstBesselRoot9D
  have hp4_pos : 0 < besselQuartic z :=
    besselQuartic_pos_of_ge (by dsimp [z]; linarith [firstBesselRoot9D_gt])
  have hrad_pos : 0 < besselRadicand z := besselRadicand_pos z
  have hcos_neg : Real.cos z < 0 := by
    let u : ℝ := 3 * Real.pi - z
    have hu0 : 0 < u := by dsimp [u, z]; linarith [firstBesselRoot9D_mem.2]
    have hu1 : u < Real.pi / 2 := by dsimp [u, z]; linarith [firstBesselRoot9D_mem.1]
    have hz_rew : z = (Real.pi - u) + (1 : ℕ) * (2 * Real.pi) := by dsimp [u]; push_cast; ring
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]
    linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu1⟩]
  have hrhs_sq : (-Real.cos z) ^ 2 = (besselQuartic z / Real.sqrt (besselRadicand z)) ^ 2 := by
    rw [neg_sq, hsq, div_pow, Real.sq_sqrt hrad_pos.le]
  have heq_pos := (sq_eq_sq₀ (by linarith) (div_pos hp4_pos (Real.sqrt_pos.mpr hrad_pos)).le).mp hrhs_sq
  rw [neg_div]
  exact neg_eq_iff_eq_neg.mp heq_pos

theorem cos_secondBesselRoot9D :
    Real.cos secondBesselRoot9D =
      besselQuartic secondBesselRoot9D / Real.sqrt (besselRadicand secondBesselRoot9D) := by
  let z := secondBesselRoot9D
  have hsq := cos_sq_at_omega11Num_zero omega11Num_secondBesselRoot9D
  have hp4_pos : 0 < besselQuartic z :=
    besselQuartic_pos_of_ge (by dsimp [z]; linarith [secondBesselRoot9D_gt])
  have hrad_pos : 0 < besselRadicand z := besselRadicand_pos z
  have hcos_pos : 0 < Real.cos z := by
    let u : ℝ := 4 * Real.pi - z
    have hu0 : 0 < u := by dsimp [u, z]; linarith [secondBesselRoot9D_mem.2]
    have hu1 : u < Real.pi / 2 := by dsimp [u, z]; linarith [secondBesselRoot9D_mem.1]
    have hz_rew : z = (-u) + (2 : ℕ) * (2 * Real.pi) := by dsimp [u]; ring
    rw [hz_rew, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu1⟩
  have hrhs_sq : Real.cos z ^ 2 = (besselQuartic z / Real.sqrt (besselRadicand z)) ^ 2 := by
    rw [hsq, div_pow, Real.sq_sqrt hrad_pos.le]
  exact (sq_eq_sq₀ hcos_pos.le (div_pos hp4_pos (Real.sqrt_pos.mpr hrad_pos)).le).mp hrhs_sq

theorem omega9_firstBesselRoot9D :
    omega9 firstBesselRoot9D =
      -105 / Real.sqrt (besselRadicand firstBesselRoot9D) := by
  have hp4_pos : 0 < besselQuartic firstBesselRoot9D :=
    besselQuartic_pos_of_ge (by linarith [firstBesselRoot9D_gt])
  rw [omega9_at_omega11Num_zero firstBesselRoot9D_pos.ne' hp4_pos.ne'
    omega11Num_firstBesselRoot9D, cos_firstBesselRoot9D]
  have hrad_ne : Real.sqrt (besselRadicand firstBesselRoot9D) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  field_simp [hp4_pos.ne', hrad_ne]

theorem omega9_secondBesselRoot9D :
    omega9 secondBesselRoot9D =
      105 / Real.sqrt (besselRadicand secondBesselRoot9D) := by
  have hp4_pos : 0 < besselQuartic secondBesselRoot9D :=
    besselQuartic_pos_of_ge (by linarith [secondBesselRoot9D_gt])
  rw [omega9_at_omega11Num_zero secondBesselRoot9D_pos.ne' hp4_pos.ne'
    omega11Num_secondBesselRoot9D, cos_secondBesselRoot9D]
  have hrad_ne : Real.sqrt (besselRadicand secondBesselRoot9D) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  field_simp [hp4_pos.ne', hrad_ne]

/-! ## Closed-Form Optimal Constant `B₉*`, Multipliers, and Rational Bounds -/

/-- Closed-form optimal 9D two-root Bessel dual constant `B₉* ≈ 0.0028018681354618317`, defined by
`(B₉*)⁻¹ = 1 + z₁² z₂² / 105 + (z₂² √R₈(z₁) + z₁² √R₈(z₂)) / (105 (z₂² - z₁²))`. -/
def besselDualOpt : ℝ :=
  (1 + firstBesselRoot9D ^ 2 * secondBesselRoot9D ^ 2 / 105 +
    (secondBesselRoot9D ^ 2 * Real.sqrt (besselRadicand firstBesselRoot9D) +
      firstBesselRoot9D ^ 2 * Real.sqrt (besselRadicand secondBesselRoot9D)) /
      (105 * (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2)))⁻¹

theorem secondBesselRoot9D_sq_sub_first_pos :
    0 < secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2 := by
  have hlt := firstBesselRoot9D_lt_secondBesselRoot9D
  have hpos := firstBesselRoot9D_pos
  nlinarith

theorem besselDualOpt_pos : 0 < besselDualOpt := by
  unfold besselDualOpt
  refine inv_pos.mpr ?_
  have hz1 : 0 < firstBesselRoot9D := firstBesselRoot9D_pos
  have hz2 : 0 < secondBesselRoot9D := secondBesselRoot9D_pos
  have hdz : 0 < secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2 :=
    secondBesselRoot9D_sq_sub_first_pos
  have hr1 : 0 < Real.sqrt (besselRadicand firstBesselRoot9D) :=
    Real.sqrt_pos.mpr (besselRadicand_pos _)
  have hr2 : 0 < Real.sqrt (besselRadicand secondBesselRoot9D) :=
    Real.sqrt_pos.mpr (besselRadicand_pos _)
  positivity

/-- Equivalent closed-form trigonometric representation of `besselDualOpt` in terms of
`cos z₁`, `cos z₂`, `P₄(z₁)`, and `P₄(z₂)`. -/
theorem besselDualOpt_eq_trig_ratio :
    besselDualOpt =
      105 * (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2) *
          (-Real.cos firstBesselRoot9D) * Real.cos secondBesselRoot9D /
        (210 * (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2) *
            (-Real.cos firstBesselRoot9D) * Real.cos secondBesselRoot9D +
          secondBesselRoot9D ^ 2 * Real.cos secondBesselRoot9D *
            (1 + Real.cos firstBesselRoot9D) * besselQuartic firstBesselRoot9D +
          firstBesselRoot9D ^ 2 * (-Real.cos firstBesselRoot9D) *
            (1 + Real.cos secondBesselRoot9D) * besselQuartic secondBesselRoot9D) := by
  let z1 := firstBesselRoot9D
  let z2 := secondBesselRoot9D
  let R1 := Real.sqrt (besselRadicand z1)
  let R2 := Real.sqrt (besselRadicand z2)
  let P1 := besselQuartic z1
  let P2 := besselQuartic z2
  have hdz_pos : 0 < z2 ^ 2 - z1 ^ 2 := secondBesselRoot9D_sq_sub_first_pos
  have hR1_pos : 0 < R1 := Real.sqrt_pos.mpr (besselRadicand_pos z1)
  have hR2_pos : 0 < R2 := Real.sqrt_pos.mpr (besselRadicand_pos z2)
  have hP1_pos : 0 < P1 := besselQuartic_pos_of_ge (by dsimp [z1]; linarith [firstBesselRoot9D_gt])
  have hP2_pos : 0 < P2 := besselQuartic_pos_of_ge (by dsimp [z2]; linarith [secondBesselRoot9D_gt])
  have hcos1 : Real.cos z1 = -(P1 / R1) := by
    change Real.cos firstBesselRoot9D = -(P1 / R1)
    rw [cos_firstBesselRoot9D, neg_div]
  have hc1 : -Real.cos z1 = P1 / R1 := by rw [hcos1, neg_neg]
  have hc1' : 1 + Real.cos z1 = (R1 - P1) / R1 := by
    rw [hcos1, sub_div, div_self hR1_pos.ne']; ring
  have hc2 : Real.cos z2 = P2 / R2 := cos_secondBesselRoot9D
  have hc2' : 1 + Real.cos z2 = (R2 + P2) / R2 := by
    rw [hc2, add_div, div_self hR2_pos.ne']
  change besselDualOpt =
    105 * (z2 ^ 2 - z1 ^ 2) * (-Real.cos z1) * Real.cos z2 /
      (210 * (z2 ^ 2 - z1 ^ 2) * (-Real.cos z1) * Real.cos z2 +
        z2 ^ 2 * Real.cos z2 * (1 + Real.cos z1) * P1 +
        z1 ^ 2 * (-Real.cos z1) * (1 + Real.cos z2) * P2)
  rw [hc1', hc2', hc1, hc2]
  have hnum_eq :
      105 * (z2 ^ 2 - z1 ^ 2) * (P1 / R1) * (P2 / R2) =
        (P1 * P2 / (R1 * R2)) * (105 * (z2 ^ 2 - z1 ^ 2)) := by ring
  have hden_eq :
      210 * (z2 ^ 2 - z1 ^ 2) * (P1 / R1) * (P2 / R2) +
        z2 ^ 2 * (P2 / R2) * ((R1 - P1) / R1) * P1 +
        z1 ^ 2 * (P1 / R1) * ((R2 + P2) / R2) * P2 =
      (P1 * P2 / (R1 * R2)) *
        ((105 * (z2 ^ 2 - z1 ^ 2)) *
          (1 + z1 ^ 2 * z2 ^ 2 / 105 +
            (z2 ^ 2 * R1 + z1 ^ 2 * R2) / (105 * (z2 ^ 2 - z1 ^ 2)))) := by
    have hpoly : z1 ^ 2 * P2 - z2 ^ 2 * P1 = (z2 ^ 2 - z1 ^ 2) * (z1 ^ 2 * z2 ^ 2 - 105) := by
      dsimp [P1, P2, besselQuartic]; ring
    field_simp [hR1_pos.ne', hR2_pos.ne', hdz_pos.ne']
    nlinarith [hpoly]
  rw [hnum_eq, hden_eq]
  have hfac_ne : P1 * P2 / (R1 * R2) ≠ 0 := by positivity
  have h105_ne : (105 : ℝ) * (z2 ^ 2 - z1 ^ 2) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hfac_ne, div_mul_eq_div_div, div_self h105_ne, one_div]
  rfl

theorem sqrt_besselRadicand_first_bounds :
    (61006352463 : ℝ) / 12500000 < Real.sqrt (besselRadicand firstBesselRoot9D) ∧
      Real.sqrt (besselRadicand firstBesselRoot9D) < (122012704983 : ℝ) / 25000000 := by
  have hlo : besselRadicand ((8182561452 : ℝ) / 10 ^ 9) < besselRadicand firstBesselRoot9D :=
    besselRadicand_strictMonoOn (by norm_num) firstBesselRoot9D_pos.le firstBesselRoot9D_gt
  have hhi : besselRadicand firstBesselRoot9D < besselRadicand ((8182561453 : ℝ) / 10 ^ 9) :=
    besselRadicand_strictMonoOn firstBesselRoot9D_pos.le (by norm_num) firstBesselRoot9D_lt
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 61006352463 / 12500000)]
    refine Real.sqrt_lt_sqrt (by positivity) (lt_trans ?_ hlo)
    unfold besselRadicand; norm_num
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 122012704983 / 25000000)]
    refine Real.sqrt_lt_sqrt (besselRadicand_pos _).le (lt_trans hhi ?_)
    unfold besselRadicand; norm_num

theorem sqrt_besselRadicand_second_bounds :
    (1951415709381 : ℝ) / 100000000 < Real.sqrt (besselRadicand secondBesselRoot9D) ∧
      Real.sqrt (besselRadicand secondBesselRoot9D) < (487853927509 : ℝ) / 25000000 := by
  have hlo : besselRadicand ((11704907154 : ℝ) / 10 ^ 9) < besselRadicand secondBesselRoot9D :=
    besselRadicand_strictMonoOn (by norm_num) secondBesselRoot9D_pos.le secondBesselRoot9D_gt
  have hhi : besselRadicand secondBesselRoot9D < besselRadicand ((11704907155 : ℝ) / 10 ^ 9) :=
    besselRadicand_strictMonoOn secondBesselRoot9D_pos.le (by norm_num) secondBesselRoot9D_lt
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1951415709381 / 100000000)]
    refine Real.sqrt_lt_sqrt (by positivity) (lt_trans ?_ hlo)
    unfold besselRadicand; norm_num
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 487853927509 / 25000000)]
    refine Real.sqrt_lt_sqrt (besselRadicand_pos _).le (lt_trans hhi ?_)
    unfold besselRadicand; norm_num

/-- Certified rational lower bound `28018681 / 10¹⁰ < besselDualOpt` (`> 1 / 357`). -/
theorem besselDualOpt_gt : (28018681 : ℝ) / 10 ^ 10 < besselDualOpt := by
  unfold besselDualOpt
  have hz1_lo := firstBesselRoot9D_gt
  have hz1_hi := firstBesselRoot9D_lt
  have hz2_lo := secondBesselRoot9D_gt
  have hz2_hi := secondBesselRoot9D_lt
  have hs1_hi := sqrt_besselRadicand_first_bounds.2
  have hs2_hi := sqrt_besselRadicand_second_bounds.2
  have hz1_pos := firstBesselRoot9D_pos
  have hz2_pos := secondBesselRoot9D_pos
  have hdz_lo : (11704907154 / 10 ^ 9 : ℝ) ^ 2 - (8182561453 / 10 ^ 9 : ℝ) ^ 2 <
      secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2 := by nlinarith
  have hprod_hi : firstBesselRoot9D ^ 2 * secondBesselRoot9D ^ 2 <
      (8182561453 / 10 ^ 9 : ℝ) ^ 2 * (11704907155 / 10 ^ 9 : ℝ) ^ 2 := by
    have h1 : firstBesselRoot9D ^ 2 < (8182561453 / 10 ^ 9 : ℝ) ^ 2 := by nlinarith
    have h2 : secondBesselRoot9D ^ 2 < (11704907155 / 10 ^ 9 : ℝ) ^ 2 := by nlinarith
    exact mul_lt_mul'' h1 h2 (sq_nonneg _) (sq_nonneg _)
  have hnum_hi :
      secondBesselRoot9D ^ 2 * Real.sqrt (besselRadicand firstBesselRoot9D) +
        firstBesselRoot9D ^ 2 * Real.sqrt (besselRadicand secondBesselRoot9D) <
      (11704907155 / 10 ^ 9 : ℝ) ^ 2 * (122012704983 / 25000000 : ℝ) +
        (8182561453 / 10 ^ 9 : ℝ) ^ 2 * (487853927509 / 25000000 : ℝ) := by
    have h1 : secondBesselRoot9D ^ 2 * Real.sqrt (besselRadicand firstBesselRoot9D) <
        (11704907155 / 10 ^ 9 : ℝ) ^ 2 * (122012704983 / 25000000 : ℝ) :=
      mul_lt_mul'' (by nlinarith) hs1_hi (sq_nonneg _) (Real.sqrt_nonneg _)
    have h2 : firstBesselRoot9D ^ 2 * Real.sqrt (besselRadicand secondBesselRoot9D) <
        (8182561453 / 10 ^ 9 : ℝ) ^ 2 * (487853927509 / 25000000 : ℝ) :=
      mul_lt_mul'' (by nlinarith) hs2_hi (sq_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hfrac_hi :
      (secondBesselRoot9D ^ 2 * Real.sqrt (besselRadicand firstBesselRoot9D) +
        firstBesselRoot9D ^ 2 * Real.sqrt (besselRadicand secondBesselRoot9D)) /
        (105 * (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2)) <
      ((11704907155 / 10 ^ 9 : ℝ) ^ 2 * (122012704983 / 25000000 : ℝ) +
        (8182561453 / 10 ^ 9 : ℝ) ^ 2 * (487853927509 / 25000000 : ℝ)) /
        (105 * ((11704907154 / 10 ^ 9 : ℝ) ^ 2 - (8182561453 / 10 ^ 9 : ℝ) ^ 2)) := by
    refine div_lt_div₀ hnum_hi (by linarith) (by norm_num) (by positivity)
  have hden_pos : 0 < 1 + firstBesselRoot9D ^ 2 * secondBesselRoot9D ^ 2 / 105 +
      (secondBesselRoot9D ^ 2 * Real.sqrt (besselRadicand firstBesselRoot9D) +
        firstBesselRoot9D ^ 2 * Real.sqrt (besselRadicand secondBesselRoot9D)) /
        (105 * (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2)) :=
    inv_pos.mp besselDualOpt_pos
  rw [lt_inv_comm₀ (by norm_num) hden_pos]
  have hinv_num :
      1 + ((8182561453 / 10 ^ 9 : ℝ) ^ 2 * (11704907155 / 10 ^ 9 : ℝ) ^ 2) / 105 +
        ((11704907155 / 10 ^ 9 : ℝ) ^ 2 * (122012704983 / 25000000 : ℝ) +
          (8182561453 / 10 ^ 9 : ℝ) ^ 2 * (487853927509 / 25000000 : ℝ)) /
          (105 * ((11704907154 / 10 ^ 9 : ℝ) ^ 2 - (8182561453 / 10 ^ 9 : ℝ) ^ 2)) <
        ((28018681 : ℝ) / 10 ^ 10)⁻¹ := by
    norm_num
  linarith

/-- Certified rational upper bound `besselDualOpt < 14009341 / 5000000000 = 0.0028018682`. -/
theorem besselDualOpt_lt : besselDualOpt < (14009341 : ℝ) / 5000000000 := by
  unfold besselDualOpt
  have hz1_lo := firstBesselRoot9D_gt
  have hz1_hi := firstBesselRoot9D_lt
  have hz2_lo := secondBesselRoot9D_gt
  have hz2_hi := secondBesselRoot9D_lt
  have hs1_lo := sqrt_besselRadicand_first_bounds.1
  have hs2_lo := sqrt_besselRadicand_second_bounds.1
  have hdz_hi : secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2 <
      (11704907155 / 10 ^ 9 : ℝ) ^ 2 - (8182561452 / 10 ^ 9 : ℝ) ^ 2 := by nlinarith
  have hdz_pos : 0 < secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2 :=
    secondBesselRoot9D_sq_sub_first_pos
  have hprod_lo :
      (8182561452 / 10 ^ 9 : ℝ) ^ 2 * (11704907154 / 10 ^ 9 : ℝ) ^ 2 <
        firstBesselRoot9D ^ 2 * secondBesselRoot9D ^ 2 :=
    mul_lt_mul'' (by nlinarith) (by nlinarith) (by norm_num) (by norm_num)
  have hnum_lo :
      (11704907154 / 10 ^ 9 : ℝ) ^ 2 * (61006352463 / 12500000 : ℝ) +
        (8182561452 / 10 ^ 9 : ℝ) ^ 2 * (1951415709381 / 100000000 : ℝ) <
      secondBesselRoot9D ^ 2 * Real.sqrt (besselRadicand firstBesselRoot9D) +
        firstBesselRoot9D ^ 2 * Real.sqrt (besselRadicand secondBesselRoot9D) := by
    have h1 := mul_lt_mul'' (by nlinarith : (11704907154 / 10 ^ 9 : ℝ) ^ 2 < secondBesselRoot9D ^ 2)
      hs1_lo (by norm_num) (by norm_num)
    have h2 := mul_lt_mul'' (by nlinarith : (8182561452 / 10 ^ 9 : ℝ) ^ 2 < firstBesselRoot9D ^ 2)
      hs2_lo (by norm_num) (by norm_num)
    linarith
  have hfrac_lo :
      ((11704907154 / 10 ^ 9 : ℝ) ^ 2 * (61006352463 / 12500000 : ℝ) +
        (8182561452 / 10 ^ 9 : ℝ) ^ 2 * (1951415709381 / 100000000 : ℝ)) /
        (105 * ((11704907155 / 10 ^ 9 : ℝ) ^ 2 - (8182561452 / 10 ^ 9 : ℝ) ^ 2)) <
      (secondBesselRoot9D ^ 2 * Real.sqrt (besselRadicand firstBesselRoot9D) +
        firstBesselRoot9D ^ 2 * Real.sqrt (besselRadicand secondBesselRoot9D)) /
        (105 * (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2)) := by
    refine div_lt_div₀ hnum_lo (by linarith) ?_ (by positivity)
    have hr1 := Real.sqrt_nonneg (besselRadicand firstBesselRoot9D)
    have hr2 := Real.sqrt_nonneg (besselRadicand secondBesselRoot9D)
    positivity
  have hden_pos : 0 < 1 + firstBesselRoot9D ^ 2 * secondBesselRoot9D ^ 2 / 105 +
      (secondBesselRoot9D ^ 2 * Real.sqrt (besselRadicand firstBesselRoot9D) +
        firstBesselRoot9D ^ 2 * Real.sqrt (besselRadicand secondBesselRoot9D)) /
        (105 * (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2)) :=
    inv_pos.mp besselDualOpt_pos
  rw [inv_lt_comm₀ hden_pos (by norm_num)]
  have hinv_num :
      ((14009341 : ℝ) / 5000000000)⁻¹ <
        1 + ((8182561452 / 10 ^ 9 : ℝ) ^ 2 * (11704907154 / 10 ^ 9 : ℝ) ^ 2) / 105 +
          ((11704907154 / 10 ^ 9 : ℝ) ^ 2 * (61006352463 / 12500000 : ℝ) +
            (8182561452 / 10 ^ 9 : ℝ) ^ 2 * (1951415709381 / 100000000 : ℝ)) /
            (105 * ((11704907155 / 10 ^ 9 : ℝ) ^ 2 - (8182561452 / 10 ^ 9 : ℝ) ^ 2)) := by
    norm_num
  linarith

/-- Optimal multiplier `c₅*` on `Ω₅(t)` in the 9D Bessel extremal dual profile `H₉*`. -/
def c5Opt : ℝ :=
  (besselDualOpt / 3) *
    (55 + firstBesselRoot9D ^ 2 + secondBesselRoot9D ^ 2 +
      (Real.sqrt (besselRadicand firstBesselRoot9D) +
        Real.sqrt (besselRadicand secondBesselRoot9D)) /
        (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2))

/-- Optimal multiplier `c₃* = -10 B₉*` on `sinc(t)` in `H₉*`. -/
def c3Opt : ℝ :=
  -10 * besselDualOpt

/-- Optimal multiplier `c₇* = 49 B₉* / 3 - 7 c₅* / 5` on `Ω₇(t)` in `H₉*`. -/
def c7Opt : ℝ :=
  49 * besselDualOpt / 3 - 7 * c5Opt / 5

/-- Optimal multiplier `c₉* = 1 - 25 B₉* / 3 + 2 c₅* / 5` on `Ω₉(t)` in `H₉*`. -/
def c9Opt : ℝ :=
  1 - 25 * besselDualOpt / 3 + 2 * c5Opt / 5

theorem c5Opt_bounds : (567100 : ℝ) / 10 ^ 6 < c5Opt ∧ c5Opt < (567102 : ℝ) / 10 ^ 6 := by
  unfold c5Opt
  have hB_lo := besselDualOpt_gt
  have hB_hi := besselDualOpt_lt
  have hz1_lo := firstBesselRoot9D_gt
  have hz1_hi := firstBesselRoot9D_lt
  have hz2_lo := secondBesselRoot9D_gt
  have hz2_hi := secondBesselRoot9D_lt
  have hs1 := sqrt_besselRadicand_first_bounds
  have hs2 := sqrt_besselRadicand_second_bounds
  have hdz_pos := secondBesselRoot9D_sq_sub_first_pos
  have hdz_lo : (11704907154 / 10 ^ 9 : ℝ) ^ 2 - (8182561453 / 10 ^ 9 : ℝ) ^ 2 <
      secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2 := by nlinarith
  have hdz_hi : secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2 <
      (11704907155 / 10 ^ 9 : ℝ) ^ 2 - (8182561452 / 10 ^ 9 : ℝ) ^ 2 := by nlinarith
  have hq_lo :
      ((61006352463 / 12500000 : ℝ) + (1951415709381 / 100000000 : ℝ)) /
        ((11704907155 / 10 ^ 9 : ℝ) ^ 2 - (8182561452 / 10 ^ 9 : ℝ) ^ 2) <
      (Real.sqrt (besselRadicand firstBesselRoot9D) +
        Real.sqrt (besselRadicand secondBesselRoot9D)) /
        (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2) := by
    refine div_lt_div₀ (by linarith [hs1.1, hs2.1]) hdz_hi.le ?_ hdz_pos
    linarith [Real.sqrt_nonneg (besselRadicand firstBesselRoot9D),
      Real.sqrt_nonneg (besselRadicand secondBesselRoot9D)]
  have hq_hi :
      (Real.sqrt (besselRadicand firstBesselRoot9D) +
        Real.sqrt (besselRadicand secondBesselRoot9D)) /
        (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2) <
      ((122012704983 / 25000000 : ℝ) + (487853927509 / 25000000 : ℝ)) /
        ((11704907154 / 10 ^ 9 : ℝ) ^ 2 - (8182561453 / 10 ^ 9 : ℝ) ^ 2) :=
    div_lt_div₀ (by linarith [hs1.2, hs2.2]) hdz_lo.le (by norm_num) (by norm_num)
  constructor
  · have hsum_lo :
        55 + (8182561452 / 10 ^ 9 : ℝ) ^ 2 + (11704907154 / 10 ^ 9 : ℝ) ^ 2 +
          ((61006352463 / 12500000 : ℝ) + (1951415709381 / 100000000 : ℝ)) /
            ((11704907155 / 10 ^ 9 : ℝ) ^ 2 - (8182561452 / 10 ^ 9 : ℝ) ^ 2) <
        55 + firstBesselRoot9D ^ 2 + secondBesselRoot9D ^ 2 +
          (Real.sqrt (besselRadicand firstBesselRoot9D) +
            Real.sqrt (besselRadicand secondBesselRoot9D)) /
            (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2) := by nlinarith
    have hm := mul_lt_mul'' (show (28018681 / 10 ^ 10 : ℝ) / 3 < besselDualOpt / 3 by linarith)
      hsum_lo (by norm_num) (by norm_num)
    refine lt_trans ?_ hm
    norm_num
  · have hsum_hi :
        55 + firstBesselRoot9D ^ 2 + secondBesselRoot9D ^ 2 +
          (Real.sqrt (besselRadicand firstBesselRoot9D) +
            Real.sqrt (besselRadicand secondBesselRoot9D)) /
            (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2) <
        55 + (8182561453 / 10 ^ 9 : ℝ) ^ 2 + (11704907155 / 10 ^ 9 : ℝ) ^ 2 +
          ((122012704983 / 25000000 : ℝ) + (487853927509 / 25000000 : ℝ)) /
            ((11704907154 / 10 ^ 9 : ℝ) ^ 2 - (8182561453 / 10 ^ 9 : ℝ) ^ 2) := by nlinarith
    have hsum_nn : 0 ≤ 55 + firstBesselRoot9D ^ 2 + secondBesselRoot9D ^ 2 +
        (Real.sqrt (besselRadicand firstBesselRoot9D) +
          Real.sqrt (besselRadicand secondBesselRoot9D)) /
          (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2) := by positivity
    have hm := mul_lt_mul'' (show besselDualOpt / 3 < (14009341 / 5000000000 : ℝ) / 3 by linarith)
      hsum_hi (by linarith [besselDualOpt_pos]) hsum_nn
    refine lt_trans hm ?_
    norm_num

/-! ## Extremal Dual Profile `H₉*`, Double Zeros at `z₁, z₂`, Factored Derivative, and `H₉* ≥ 0` -/

/-- The exact 9D cut-free extremal dual spectral profile
`H₉*(t) = B₉* + c₉* Ω₉(t) + c₇* Ω₇(t) + c₅* Ω₅(t) + c₃* sinc(t) + B₉* cos(t)`. -/
def extremalProfile (t : ℝ) : ℝ :=
  dualProfile besselDualOpt c9Opt c7Opt c5Opt c3Opt besselDualOpt [] t

theorem extremalProfile_eq (t : ℝ) :
    extremalProfile t =
      besselDualOpt + c9Opt * omega9 t + c7Opt * omega7 t +
        c5Opt * omega5 t + c3Opt * Real.sinc t + besselDualOpt * Real.cos t := by
  unfold extremalProfile dualProfile
  simp

theorem continuous_extremalProfile : Continuous extremalProfile := by
  have h : extremalProfile = fun t =>
      besselDualOpt + c9Opt * omega9 t + c7Opt * omega7 t +
        c5Opt * omega5 t + c3Opt * Real.sinc t + besselDualOpt * Real.cos t := by
    ext t; exact extremalProfile_eq t
  rw [h]
  exact (((((continuous_const.add (continuous_const.mul continuous_omega9)).add
    (continuous_const.mul continuous_omega7)).add
    (continuous_const.mul continuous_omega5)).add
    (continuous_const.mul Real.continuous_sinc)).add
    (continuous_const.mul Real.continuous_cos))

@[simp] theorem extremalProfile_zero : extremalProfile 0 = 1 := by
  rw [extremalProfile_eq]
  simp only [omega9_zero, omega7_zero, omega5_zero, Real.sinc_zero, Real.cos_zero, mul_one]
  unfold c9Opt c7Opt c3Opt
  ring

theorem extremalProfile_firstBesselRoot9D : extremalProfile firstBesselRoot9D = 0 := by
  rw [extremalProfile_eq,
    omega7_at_omega11_zero omega11_firstBesselRoot9D,
    omega5_at_omega11_zero omega11_firstBesselRoot9D,
    sinc_at_omega11_zero omega11_firstBesselRoot9D,
    omega9_firstBesselRoot9D, cos_firstBesselRoot9D]
  unfold c9Opt c7Opt c3Opt c5Opt besselQuartic
  have hB : besselDualOpt *
      (1 + firstBesselRoot9D ^ 2 * secondBesselRoot9D ^ 2 / 105 +
        (secondBesselRoot9D ^ 2 * Real.sqrt (besselRadicand firstBesselRoot9D) +
          firstBesselRoot9D ^ 2 * Real.sqrt (besselRadicand secondBesselRoot9D)) /
          (105 * (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2))) = 1 :=
    inv_mul_cancel₀ (inv_pos.mp besselDualOpt_pos).ne'
  have hr1 : Real.sqrt (besselRadicand firstBesselRoot9D) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  have hdz : secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2 ≠ 0 :=
    secondBesselRoot9D_sq_sub_first_pos.ne'
  field_simp [hr1, hdz] at hB ⊢
  linarith

theorem extremalProfile_secondBesselRoot9D : extremalProfile secondBesselRoot9D = 0 := by
  rw [extremalProfile_eq,
    omega7_at_omega11_zero omega11_secondBesselRoot9D,
    omega5_at_omega11_zero omega11_secondBesselRoot9D,
    sinc_at_omega11_zero omega11_secondBesselRoot9D,
    omega9_secondBesselRoot9D, cos_secondBesselRoot9D]
  unfold c9Opt c7Opt c3Opt c5Opt besselQuartic
  have hB : besselDualOpt *
      (1 + firstBesselRoot9D ^ 2 * secondBesselRoot9D ^ 2 / 105 +
        (secondBesselRoot9D ^ 2 * Real.sqrt (besselRadicand firstBesselRoot9D) +
          firstBesselRoot9D ^ 2 * Real.sqrt (besselRadicand secondBesselRoot9D)) /
          (105 * (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2))) = 1 :=
    inv_mul_cancel₀ (inv_pos.mp besselDualOpt_pos).ne'
  have hr2 : Real.sqrt (besselRadicand secondBesselRoot9D) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  have hdz : secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2 ≠ 0 :=
    secondBesselRoot9D_sq_sub_first_pos.ne'
  field_simp [hr2, hdz] at hB ⊢
  linarith

/-- Quartic derivative prefactor `Q(t) = c₉* / 9 + (c₇* / 441) t² + (B₉* / 945) t⁴`. -/
def extremalQuarticFactor (t : ℝ) : ℝ :=
  c9Opt / 9 + c7Opt / 441 * t ^ 2 + besselDualOpt / 945 * t ^ 4

/-- **Exact Factored Derivative Identity for `H₉*`**:
For every `t ≠ 0`, `H₉*'(t) = -t * extremalQuarticFactor t * omega11 t`. -/
theorem hasDerivAt_extremalProfile {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt extremalProfile (-t * extremalQuarticFactor t * omega11 t) t := by
  have heq : extremalProfile = fun s =>
      besselDualOpt + c9Opt * omega9 s + c7Opt * omega7 s +
        c5Opt * omega5 s + c3Opt * Real.sinc s + besselDualOpt * Real.cos s := by
    ext s; exact extremalProfile_eq s
  rw [heq]
  have hd := (((((hasDerivAt_const t besselDualOpt).add
    ((hasDerivAt_omega9_eq_omega11 ht).const_mul c9Opt)).add
    ((hasDerivAt_omega7_eq_omega9 ht).const_mul c7Opt)).add
    ((hasDerivAt_omega5_omega7 ht).const_mul c5Opt)).add
    ((hasDerivAt_sinc_omega5 ht).const_mul c3Opt)).add
    ((Real.hasDerivAt_cos t).const_mul besselDualOpt)
  refine hd.congr_deriv ?_
  have hsin : Real.sin t = t * Real.sinc t := by
    rw [Real.sinc_of_ne_zero ht]; exact (mul_div_cancel₀ _ ht).symm
  rw [hsin, sinc_eq_omega5_sub_omega7 t, omega5_eq_omega7_sub_omega9 t,
    omega7_eq_omega9_sub_omega11 t]
  unfold extremalQuarticFactor c9Opt c7Opt c3Opt
  ring

private theorem extremalQuarticFactor_antitone_le_fourteen {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 14) :
    extremalQuarticFactor b ≤ extremalQuarticFactor a := by
  unfold extremalQuarticFactor c7Opt
  have hB_hi := besselDualOpt_lt
  have hc5_lo := c5Opt_bounds.1
  have hab2 : 0 ≤ b ^ 2 - a ^ 2 := by nlinarith
  have hsum2 : a ^ 2 + b ^ 2 ≤ 392 := by nlinarith
  have hslope : (49 * besselDualOpt / 3 - 7 * c5Opt / 5) / 441 +
      besselDualOpt / 945 * (a ^ 2 + b ^ 2) < 0 := by nlinarith [besselDualOpt_pos]
  have hdiff :
      (c9Opt / 9 + (49 * besselDualOpt / 3 - 7 * c5Opt / 5) / 441 * b ^ 2 +
          besselDualOpt / 945 * b ^ 4) -
        (c9Opt / 9 + (49 * besselDualOpt / 3 - 7 * c5Opt / 5) / 441 * a ^ 2 +
          besselDualOpt / 945 * a ^ 4) =
      (b ^ 2 - a ^ 2) * ((49 * besselDualOpt / 3 - 7 * c5Opt / 5) / 441 +
        besselDualOpt / 945 * (a ^ 2 + b ^ 2)) := by ring
  nlinarith

theorem extremalQuarticFactor_first_pos : 0 < extremalQuarticFactor firstBesselRoot9D := by
  unfold extremalQuarticFactor c9Opt c7Opt
  have hB_lo := besselDualOpt_gt
  have hB_hi := besselDualOpt_lt
  have hc5_lo := c5Opt_bounds.1
  have hc5_hi := c5Opt_bounds.2
  have hz1_lo := firstBesselRoot9D_gt
  have hz1_hi := firstBesselRoot9D_lt
  have hz2_lo : (8182561452 / 10 ^ 9 : ℝ) ^ 2 < firstBesselRoot9D ^ 2 := by nlinarith
  have hz2_hi : firstBesselRoot9D ^ 2 < (8182561453 / 10 ^ 9 : ℝ) ^ 2 := by nlinarith
  have hz4_lo : (8182561452 / 10 ^ 9 : ℝ) ^ 4 < firstBesselRoot9D ^ 4 := by nlinarith
  nlinarith

theorem extremalQuarticFactor_second_neg : extremalQuarticFactor secondBesselRoot9D < 0 := by
  unfold extremalQuarticFactor c9Opt c7Opt
  have hB_lo := besselDualOpt_gt
  have hB_hi := besselDualOpt_lt
  have hc5_lo := c5Opt_bounds.1
  have hc5_hi := c5Opt_bounds.2
  have hz2_lo := secondBesselRoot9D_gt
  have hz2_hi := secondBesselRoot9D_lt
  have hsq_lo : (11704907154 / 10 ^ 9 : ℝ) ^ 2 < secondBesselRoot9D ^ 2 := by nlinarith
  have hsq_hi : secondBesselRoot9D ^ 2 < (11704907155 / 10 ^ 9 : ℝ) ^ 2 := by nlinarith
  have h4_hi : secondBesselRoot9D ^ 4 < (11704907155 / 10 ^ 9 : ℝ) ^ 4 := by nlinarith
  nlinarith

theorem extremalProfile_nonneg_le_fourteen {t : ℝ} (ht0 : 0 ≤ t) (ht14 : t ≤ 14) :
    0 ≤ extremalProfile t := by
  by_cases h1 : t ≤ firstBesselRoot9D
  · have hanti : AntitoneOn extremalProfile (Set.Icc 0 firstBesselRoot9D) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        continuous_extremalProfile.continuousOn
        (fun s hs => (hasDerivAt_extremalProfile (by rw [interior_Icc] at hs; linarith [hs.1])).hasDerivWithinAt) ?_
      intro s hs
      rw [interior_Icc] at hs
      have hq : 0 < extremalQuarticFactor s :=
        lt_of_lt_of_le extremalQuarticFactor_first_pos
          (extremalQuarticFactor_antitone_le_fourteen hs.1.le hs.2.le
            (by linarith [firstBesselRoot9D_lt]))
      have hom : 0 < omega11 s := omega11_pos_of_lt_first hs.1.le hs.2
      have hprod : 0 < s * extremalQuarticFactor s * omega11 s := mul_pos (mul_pos hs.1 hq) hom
      linarith
    rw [← extremalProfile_firstBesselRoot9D]
    exact hanti ⟨ht0, h1⟩ ⟨firstBesselRoot9D_pos.le, le_rfl⟩ h1
  · push Not at h1
    by_cases h2 : t ≤ secondBesselRoot9D
    · by_cases hqt : 0 ≤ extremalQuarticFactor t
      · have hmono : MonotoneOn extremalProfile (Set.Icc firstBesselRoot9D t) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
            continuous_extremalProfile.continuousOn
            (fun s hs => (hasDerivAt_extremalProfile
              (by rw [interior_Icc] at hs; linarith [firstBesselRoot9D_pos, hs.1])).hasDerivWithinAt) ?_
          intro s hs
          rw [interior_Icc] at hs
          have hqs : 0 ≤ extremalQuarticFactor s :=
            hqt.trans (extremalQuarticFactor_antitone_le_fourteen
              (firstBesselRoot9D_pos.le.trans hs.1.le) hs.2.le ht14)
          have hom : omega11 s ≤ 0 := omega11_nonpos_of_Icc_roots hs.1.le (hs.2.le.trans h2)
          have hs_pos : 0 < s := firstBesselRoot9D_pos.trans hs.1
          exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hom
        rw [← extremalProfile_firstBesselRoot9D]
        exact hmono ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1.le
      · push Not at hqt
        have hanti : AntitoneOn extremalProfile (Set.Icc t secondBesselRoot9D) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
            continuous_extremalProfile.continuousOn
            (fun s hs => (hasDerivAt_extremalProfile
              (by rw [interior_Icc] at hs; linarith [firstBesselRoot9D_pos, h1, hs.1])).hasDerivWithinAt) ?_
          intro s hs
          rw [interior_Icc] at hs
          have hqs : extremalQuarticFactor s ≤ 0 :=
            (extremalQuarticFactor_antitone_le_fourteen ht0 hs.1.le
              (hs.2.le.trans (by linarith [secondBesselRoot9D_lt]))).trans hqt.le
          have hom : omega11 s ≤ 0 := omega11_nonpos_of_Icc_roots (h1.le.trans hs.1.le) hs.2.le
          have hs_pos : 0 < s := (firstBesselRoot9D_pos.trans h1).trans hs.1
          exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith) hom
        rw [← extremalProfile_secondBesselRoot9D]
        exact hanti ⟨le_rfl, h2⟩ ⟨h2, le_rfl⟩ h2
    · push Not at h2
      have hmono : MonotoneOn extremalProfile (Set.Icc secondBesselRoot9D 14) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
          continuous_extremalProfile.continuousOn
          (fun s hs => (hasDerivAt_extremalProfile
            (by rw [interior_Icc] at hs; linarith [secondBesselRoot9D_pos, hs.1])).hasDerivWithinAt) ?_
        intro s hs
        rw [interior_Icc] at hs
        have hqs : extremalQuarticFactor s < 0 :=
          lt_of_le_of_lt (extremalQuarticFactor_antitone_le_fourteen
            secondBesselRoot9D_pos.le hs.1.le hs.2.le) extremalQuarticFactor_second_neg
        have h9pi : (14 : ℝ) ≤ 9 * Real.pi / 2 := by
          have := Real.pi_gt_d20; linarith
        have hom : 0 < omega11 s :=
          omega11_pos_of_gt_second hs.1 (hs.2.le.trans h9pi)
        have hs_pos : 0 < s := secondBesselRoot9D_pos.trans hs.1
        exact (mul_pos (by nlinarith : 0 < -s * extremalQuarticFactor s) hom).le
      rw [← extremalProfile_secondBesselRoot9D]
      exact hmono ⟨le_rfl, by linarith [secondBesselRoot9D_lt]⟩ ⟨h2.le, ht14⟩ h2.le

/-- Asymptotic Cauchy–Schwarz positivity `0 < extremalProfile t` for all `t ≥ 14`. -/
private theorem cs_tail_poly_neg {B c5 u : ℝ}
    (hB_lo : (28018681 : ℝ) / 10 ^ 10 < B)
    (hB_hi : B < (14009341 : ℝ) / 5000000000)
    (hc5_lo : (567100 : ℝ) / 10 ^ 6 < c5)
    (hc5_hi : c5 < (567102 : ℝ) / 10 ^ 6)
    (hu : 0 ≤ u) :
    (85654073925 + 74211291550410 * B - 919855978020 * c5 +
        6105425848374405 * B ^ 2 - 413828956429476 * (B * c5) + 2521118969460 * c5 ^ 2) +
      (1297036125 + 1826980253700 * B - 18825315390 * c5 +
        184933737823975 * B ^ 2 - 12315502833186 * (B * c5) + 64746713304 * c5 ^ 2) * u +
      (6548850 + 17953918500 * B - 144462150 * c5 +
        2332429555575 * B ^ 2 - 152465866560 * (B * c5) + 665023401 * c5 ^ 2) * u ^ 2 +
      (11025 + 88021500 * B - 492660 * c5 +
        15678177550 * B ^ 2 - 1004950380 * (B * c5) + 3414789 * c5 ^ 2) * u ^ 3 +
      (215250 * B - 630 * c5 + 59236975 * B ^ 2 -
        3719100 * (B * c5) + 8766 * c5 ^ 2) * u ^ 4 +
      (210 * B + 119280 * B ^ 2 - 7326 * (B * c5) + 9 * c5 ^ 2) * u ^ 5 +
      (100 * B ^ 2 - 6 * (B * c5)) * u ^ 6 < 0 := by
  have hB2_hi : B ^ 2 < ((14009341 : ℝ) / 5000000000) ^ 2 := by nlinarith
  have hc52_hi : c5 ^ 2 < ((567102 : ℝ) / 10 ^ 6) ^ 2 := by nlinarith
  have hBc5_lo : ((28018681 : ℝ) / 10 ^ 10) * ((567100 : ℝ) / 10 ^ 6) < B * c5 :=
    mul_lt_mul'' hB_lo hc5_lo (by norm_num) (by norm_num)
  have he_const : 85654073925 + 74211291550410 * B - 919855978020 * c5 +
      6105425848374405 * B ^ 2 - 413828956429476 * (B * c5) + 2521118969460 * c5 ^ 2 < 0 := by
    linarith
  have he_lin : 1297036125 + 1826980253700 * B - 18825315390 * c5 +
      184933737823975 * B ^ 2 - 12315502833186 * (B * c5) + 64746713304 * c5 ^ 2 < 0 := by
    linarith
  have he_quad : 6548850 + 17953918500 * B - 144462150 * c5 +
      2332429555575 * B ^ 2 - 152465866560 * (B * c5) + 665023401 * c5 ^ 2 < 0 := by
    linarith
  have he_cub : 11025 + 88021500 * B - 492660 * c5 +
      15678177550 * B ^ 2 - 1004950380 * (B * c5) + 3414789 * c5 ^ 2 < 0 := by
    linarith
  have he_quart : 215250 * B - 630 * c5 + 59236975 * B ^ 2 -
      3719100 * (B * c5) + 8766 * c5 ^ 2 < 0 := by
    linarith
  have he_quint : 210 * B + 119280 * B ^ 2 - 7326 * (B * c5) + 9 * c5 ^ 2 < 0 := by
    linarith
  have he_sext : 100 * B ^ 2 - 6 * (B * c5) < 0 := by
    linarith
  have t1 : (1297036125 + 1826980253700 * B - 18825315390 * c5 +
      184933737823975 * B ^ 2 - 12315502833186 * (B * c5) + 64746713304 * c5 ^ 2) * u ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg he_lin.le hu
  have t2 : (6548850 + 17953918500 * B - 144462150 * c5 +
      2332429555575 * B ^ 2 - 152465866560 * (B * c5) + 665023401 * c5 ^ 2) * u ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg he_quad.le (sq_nonneg u)
  have t3 : (11025 + 88021500 * B - 492660 * c5 +
      15678177550 * B ^ 2 - 1004950380 * (B * c5) + 3414789 * c5 ^ 2) * u ^ 3 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg he_cub.le (pow_nonneg hu 3)
  have t4 : (215250 * B - 630 * c5 + 59236975 * B ^ 2 -
      3719100 * (B * c5) + 8766 * c5 ^ 2) * u ^ 4 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg he_quart.le (pow_nonneg hu 4)
  have t5 : (210 * B + 119280 * B ^ 2 - 7326 * (B * c5) + 9 * c5 ^ 2) * u ^ 5 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg he_quint.le (pow_nonneg hu 5)
  have t6 : (100 * B ^ 2 - 6 * (B * c5)) * u ^ 6 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg he_sext.le (pow_nonneg hu 6)
  linarith

theorem extremalProfile_pos_of_ge_fourteen {t : ℝ} (ht : 14 ≤ t) :
    0 < extremalProfile t := by
  have ht_pos : 0 < t := by linarith
  have ht_ne : t ≠ 0 := ht_pos.ne'
  let B := besselDualOpt
  let c5 := c5Opt
  let α_num : ℝ :=
    (-3 * c5) * t ^ 4 + (105 - 1610 * B + 105 * c5) * t ^ 2 + (-1575 + 13125 * B - 630 * c5)
  let β_num : ℝ :=
    (-10 * B) * t ^ 6 + (24 * c5 - 245 * B) * t ^ 4 +
      (-630 + 5985 * B - 315 * c5) * t ^ 2 + (1575 - 13125 * B + 630 * c5)
  let α : ℝ := α_num / t ^ 6
  let β : ℝ := β_num / t ^ 7
  have ht7_ne : t ^ 7 ≠ 0 := pow_ne_zero 7 ht_ne
  have hdecomp : extremalProfile t = B + (B + α) * Real.cos t + β * Real.sin t := by
    refine mul_left_cancel₀ ht7_ne ?_
    rw [extremalProfile_eq, omega9_of_ne_zero ht_ne, omega7_of_ne_zero ht_ne,
      omega5_of_ne_zero ht_ne, Real.sinc_of_ne_zero ht_ne]
    have h7 : ∀ x : ℝ, t ^ 7 * (x / t ^ 7) = x := fun x => mul_div_cancel₀ x ht7_ne
    have h6 : ∀ x : ℝ, t ^ 7 * (x / t ^ 6) = t * x := fun x => by
      have : t ^ 7 = t * t ^ 6 := by ring
      rw [this, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 6 ht_ne)]
    have h5 : ∀ x : ℝ, t ^ 7 * (x / t ^ 5) = t ^ 2 * x := fun x => by
      have : t ^ 7 = t ^ 2 * t ^ 5 := by ring
      rw [this, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 5 ht_ne)]
    have h3 : ∀ x : ℝ, t ^ 7 * (x / t ^ 3) = t ^ 4 * x := fun x => by
      have : t ^ 7 = t ^ 4 * t ^ 3 := by ring
      rw [this, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 3 ht_ne)]
    have h1 : ∀ x : ℝ, t ^ 7 * (x / t) = t ^ 6 * x := fun x => by
      have : t ^ 7 = t ^ 6 * t := by ring
      rw [this, mul_assoc, mul_div_cancel₀ _ ht_ne]
    dsimp only [α, β]
    calc t ^ 7 * (B + c9Opt * (105 * ((15 - 6 * t ^ 2) * Real.sin t - (15 * t - t ^ 3) * Real.cos t) / t ^ 7) +
            c7Opt * (15 * ((3 - t ^ 2) * Real.sin t - 3 * t * Real.cos t) / t ^ 5) +
            c5Opt * (3 * (Real.sin t - t * Real.cos t) / t ^ 3) +
            c3Opt * (Real.sin t / t) + B * Real.cos t)
        = t ^ 7 * B + c9Opt * (t ^ 7 * (105 * ((15 - 6 * t ^ 2) * Real.sin t - (15 * t - t ^ 3) * Real.cos t) / t ^ 7)) +
            c7Opt * (t ^ 7 * (15 * ((3 - t ^ 2) * Real.sin t - 3 * t * Real.cos t) / t ^ 5)) +
            c5Opt * (t ^ 7 * (3 * (Real.sin t - t * Real.cos t) / t ^ 3)) +
            c3Opt * (t ^ 7 * (Real.sin t / t)) + t ^ 7 * B * Real.cos t := by ring
      _ = t ^ 7 * B + (t ^ 7 * B + (t ^ 7 * (α_num / t ^ 6))) * Real.cos t +
            (t ^ 7 * (β_num / t ^ 7)) * Real.sin t := by
            rw [h7, h5, h3, h1, h6, h7]
            dsimp only [α_num, β_num, B, c5]
            unfold c9Opt c7Opt c3Opt
            ring
      _ = t ^ 7 * (B + (B + α_num / t ^ 6) * Real.cos t + (β_num / t ^ 7) * Real.sin t) := by ring
  let u : ℝ := t ^ 2 - 196
  have hu : 0 ≤ u := by dsimp [u]; nlinarith
  have hcs_clear : t ^ 14 * (2 * B * α + α ^ 2 + β ^ 2) =
      2 * B * t ^ 8 * α_num + t ^ 2 * α_num ^ 2 + β_num ^ 2 := by
    dsimp only [α, β]
    have ht6 : t ^ 6 ≠ 0 := pow_ne_zero 6 ht_ne
    have ht12 : t ^ 12 ≠ 0 := pow_ne_zero 12 ht_ne
    have ht14 : t ^ 14 ≠ 0 := pow_ne_zero 14 ht_ne
    have p1 : t ^ 14 * (2 * B * (α_num / t ^ 6)) = 2 * B * t ^ 8 * α_num := by
      have : t ^ 14 = t ^ 8 * t ^ 6 := by ring
      rw [this, show t ^ 8 * t ^ 6 * (2 * B * (α_num / t ^ 6)) =
        2 * B * t ^ 8 * (t ^ 6 * (α_num / t ^ 6)) by ring, mul_div_cancel₀ _ ht6]
    have p2 : t ^ 14 * (α_num / t ^ 6) ^ 2 = t ^ 2 * α_num ^ 2 := by
      rw [div_pow, show (t ^ 6) ^ 2 = t ^ 12 by ring]
      have : t ^ 14 = t ^ 2 * t ^ 12 := by ring
      rw [this, mul_assoc, mul_div_cancel₀ _ ht12]
    have p3 : t ^ 14 * (β_num / t ^ 7) ^ 2 = β_num ^ 2 := by
      rw [div_pow, show (t ^ 7) ^ 2 = t ^ 14 by ring, mul_div_cancel₀ _ ht14]
    linarith
  have hcs_poly :
      t ^ 14 * (2 * B * α + α ^ 2 + β ^ 2) =
        (85654073925 + 74211291550410 * B - 919855978020 * c5 +
          6105425848374405 * B ^ 2 - 413828956429476 * (B * c5) + 2521118969460 * c5 ^ 2) +
        (1297036125 + 1826980253700 * B - 18825315390 * c5 +
          184933737823975 * B ^ 2 - 12315502833186 * (B * c5) + 64746713304 * c5 ^ 2) * u +
        (6548850 + 17953918500 * B - 144462150 * c5 +
          2332429555575 * B ^ 2 - 152465866560 * (B * c5) + 665023401 * c5 ^ 2) * u ^ 2 +
        (11025 + 88021500 * B - 492660 * c5 +
          15678177550 * B ^ 2 - 1004950380 * (B * c5) + 3414789 * c5 ^ 2) * u ^ 3 +
        (215250 * B - 630 * c5 + 59236975 * B ^ 2 - 3719100 * (B * c5) + 8766 * c5 ^ 2) * u ^ 4 +
        (210 * B + 119280 * B ^ 2 - 7326 * (B * c5) + 9 * c5 ^ 2) * u ^ 5 +
        (100 * B ^ 2 - 6 * (B * c5)) * u ^ 6 := by
    rw [hcs_clear]
    dsimp only [α_num, β_num, u]
    ring
  have hprod_neg : t ^ 14 * (2 * B * α + α ^ 2 + β ^ 2) < 0 := by
    rw [hcs_poly]
    exact cs_tail_poly_neg besselDualOpt_gt besselDualOpt_lt c5Opt_bounds.1 c5Opt_bounds.2 hu
  have ht14_pos : 0 < t ^ 14 := pow_pos ht_pos 14
  have hcs_neg : 2 * B * α + α ^ 2 + β ^ 2 < 0 := by
    by_contra hge
    push Not at hge
    linarith [mul_nonneg ht14_pos.le hge]
  have hlagrange :
      ((B + α) * Real.cos t + β * Real.sin t) ^ 2 +
        ((B + α) * Real.sin t - β * Real.cos t) ^ 2 =
      ((B + α) ^ 2 + β ^ 2) * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
  rw [Real.sin_sq_add_cos_sq, mul_one] at hlagrange
  have hsq_lt : ((B + α) * Real.cos t + β * Real.sin t) ^ 2 < B ^ 2 := by
    nlinarith [sq_nonneg ((B + α) * Real.sin t - β * Real.cos t)]
  have hB_pos : 0 < B := besselDualOpt_pos
  rw [hdecomp]
  nlinarith [sq_nonneg (B + ((B + α) * Real.cos t + β * Real.sin t))]

/-- **Global Nonnegativity of the 9D Extremal Bessel Dual Profile `H₉*` on `[0, ∞)`**. -/
theorem extremalProfile_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ extremalProfile t := by
  by_cases h14 : t ≤ 14
  · exact extremalProfile_nonneg_le_fourteen ht h14
  · push Not at h14
    exact (extremalProfile_pos_of_ge_fourteen h14.le).le

end

end TruthMines.UnitDistanceDensity9D
