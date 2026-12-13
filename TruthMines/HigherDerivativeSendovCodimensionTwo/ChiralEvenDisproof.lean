import TruthMines.HigherDerivativeSendovCodimensionTwo.CodimensionTwoUpperBound

/-!
# Disproof of Sendov's 2002 Even-Degree Codimension-2 Conjecture via Chiral Unit-Circle Polynomials

In §3.2.4 (*"Deviation of `A(p)` from `A(p^{(n-2)})`"*, Lemma 7 & display below, p. 299) of his
2002 survey (Blagovest Sendov, *"Generalization of a Conjecture in the Geometry of Polynomials"*,
*Serdica Math. J.* **28** (2002), 283–304; restated in Rumen Uluchev, *Constructive Theory of
Functions, Varna 2002* (2003), p. 441, eq. (2), where numerical random-perturbation experiments
were reported for `n ≤ 7` without upper-bound proofs or chiral counterexamples), Sendov constructed
the real-symmetric polynomial `(z^2 - 1)(z^2 + 2 √((m^2 - 1)/(m(m + 2))) z + 1)^m` of even degree
`n = 2 m + 2 ≥ 6` and conjectured that for every even `n = 2 m + 2 ≥ 6`,
`ρ_{n, n - 2} = 1 + √(((n - 2)(n - 4)) / (n(n + 2))) = 1 + √((m(m - 1)) / ((m + 1)(m + 2)))`.

This module refutes Sendov's even-degree codimension-two conjecture across every even degree
`n = 2 m + 2 ≥ 6` (`m ≥ 2`):

* **Chiral Three-Point Unit-Circle Family (`chiralEvenPoly m`)**:
  For every `m ≥ 1` (`n = 2 m + 2`), placing multiplicities `(1, m, m + 1)`
  (pairwise distinct for `m ≥ 2`, and `(1, 1, 2)` at `m = 1`) at `1`, `chiralOmega1 m`, and
  `chiralOmega2 m` on the unit circle `‖z‖ = 1` produces a polynomial
  `chiralEvenPoly m ∈ P_{2m + 2}` whose minimal enclosing zero disk is strictly `D(0, 1)`
  (`((2m + 1)/(4(m + 1))) * 1 + ((m + 2)/(4(m + 1))) * ω₁ + (1/4) * ω₂ = 0`), whose `(2 m)`-th
  derivative collapses to a double root at `chiralZeta0 m`, and whose Sendov deviation at root `1`
  equals
  `minHigherDerivDist (2 * m) (chiralEvenPoly m) 1 = 2 * √((m : ℝ) / (m + 2)) = √(4 * (n - 2) / (n + 2))`
  (matching the quartic value `2 / √3` of Ismoilov–Li–Rakhimov–Tan Theorem B at `m = 1, n = 4` up
  to unit-circle rotation).
* **Even-Degree Disproof for All `n = 2 m + 2 ≥ 6`
  (`chiral_le_sendovNormalizedRadius_even`,
  `sendov_even_codimTwo_conjecture_false_for_all_ge_six`)**:
  For every `m ≥ 2` (`n = 2 m + 2 ≥ 6`), the exact algebraic gap identity
  `(4m/(m + 2) - 1 - m(m - 1)/((m + 1)(m + 2)))^2 - 4m(m - 1)/((m + 1)(m + 2)) = 4/((m + 1)^2(m + 2)^2) > 0`
  yields
  `1 + √(((n - 2)(n - 4))/(n(n + 2))) < 2 * √(m / (m + 2)) ≤ sendovNormalizedRadius (2m + 2) (2m)`.
-/

set_option autoImplicit false

noncomputable section

namespace TruthMines.HigherDerivativeSendovCodimensionTwo

open scoped Polynomial
open Polynomial
open TruthMines.HigherDerivativeSendovAsymptotics

/-! ## Closed-form chiral three-point unit-circle family for `n = 2 m + 2` -/

/-- First non-real peripheral root `ω₁(m)` on `‖z‖ = 1` (multiplicity `m`). -/
def chiralOmega1 (m : ℕ) : ℂ :=
  let mr : ℝ := (m : ℝ)
  let sr : ℝ := Real.sqrt (2 * mr)
  let den : ℝ := (2 * mr + 1) * (mr + 2)
  ⟨-(2 * mr ^ 2 + 3 * mr + 2) / den, -2 * (mr + 1) * sr / den⟩

/-- Second non-real peripheral root `ω₂(m)` on `‖z‖ = 1` (multiplicity `m + 1`). -/
def chiralOmega2 (m : ℕ) : ℂ :=
  let mr : ℝ := (m : ℝ)
  let sr : ℝ := Real.sqrt (2 * mr)
  let den : ℝ := 2 * mr + 1
  ⟨(1 - 2 * mr) / den, 2 * sr / den⟩

/-- Collapsed `(2 m)`-th derivative double root `ζ₀(m)` of `chiralEvenPoly m`. -/
def chiralZeta0 (m : ℕ) : ℂ :=
  let mr : ℝ := (m : ℝ)
  let sr : ℝ := Real.sqrt (2 * mr)
  let den : ℝ := (2 * mr + 1) * (mr + 2)
  ⟨-(2 * mr ^ 2 + mr - 2) / den, 2 * sr / den⟩

/-- Chiral three-point unit-circle polynomial `(X - 1) * (X - C (ω₁(m)))^m * (X - C (ω₂(m)))^(m + 1)`
of even degree `2 m + 2`. -/
def chiralEvenPoly (m : ℕ) : ℂ[X] :=
  (X - 1) * (X - C (chiralOmega1 m)) ^ m * (X - C (chiralOmega2 m)) ^ (m + 1)

private lemma norm_chiralOmega1 (m : ℕ) : ‖chiralOmega1 m‖ = 1 := by
  set mr : ℝ := (m : ℝ)
  have _hmr_nn : 0 ≤ mr := Nat.cast_nonneg m
  set sr : ℝ := Real.sqrt (2 * mr)
  have hsr_sq : sr ^ 2 = 2 * mr := Real.sq_sqrt (by positivity)
  have hden_pos : 0 < (2 * mr + 1) * (mr + 2) := by positivity
  have hsq : ‖chiralOmega1 m‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change (-(2 * mr ^ 2 + 3 * mr + 2) / ((2 * mr + 1) * (mr + 2))) *
        (-(2 * mr ^ 2 + 3 * mr + 2) / ((2 * mr + 1) * (mr + 2))) +
        (-2 * (mr + 1) * sr / ((2 * mr + 1) * (mr + 2))) *
        (-2 * (mr + 1) * sr / ((2 * mr + 1) * (mr + 2))) = 1
    field_simp [hden_pos.ne']
    nlinarith [hsr_sq]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (chiralOmega1 m)])

private lemma norm_chiralOmega2 (m : ℕ) : ‖chiralOmega2 m‖ = 1 := by
  set mr : ℝ := (m : ℝ)
  have _hmr_nn : 0 ≤ mr := Nat.cast_nonneg m
  set sr : ℝ := Real.sqrt (2 * mr)
  have hsr_sq : sr ^ 2 = 2 * mr := Real.sq_sqrt (by positivity)
  have hden_pos : 0 < 2 * mr + 1 := by positivity
  have hsq : ‖chiralOmega2 m‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change ((1 - 2 * mr) / (2 * mr + 1)) * ((1 - 2 * mr) / (2 * mr + 1)) +
        (2 * sr / (2 * mr + 1)) * (2 * sr / (2 * mr + 1)) = 1
    field_simp [hden_pos.ne']
    nlinarith [hsr_sq]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (chiralOmega2 m)])

/-- Strictly positive barycentric combination placing `0` in the interior of `conv{1, ω₁(m), ω₂(m)}`. -/
theorem chiral_barycentric_zero (m : ℕ) :
    let mr : ℝ := (m : ℝ)
    let l₀ : ℝ := (2 * mr + 1) / (4 * (mr + 1))
    let l₁ : ℝ := (mr + 2) / (4 * (mr + 1))
    let l₂ : ℝ := 1 / 4
    0 < l₀ ∧ 0 < l₁ ∧ 0 < l₂ ∧ l₀ + l₁ + l₂ = 1 ∧
      (l₀ : ℂ) * 1 + (l₁ : ℂ) * chiralOmega1 m + (l₂ : ℂ) * chiralOmega2 m = 0 := by
  intro mr l₀ l₁ l₂
  have _hmr_nn : 0 ≤ mr := Nat.cast_nonneg m
  have hm1_pos : 0 < 4 * (mr + 1) := by positivity
  have hd1_pos : 0 < (2 * mr + 1) * (mr + 2) := by positivity
  have hd2_pos : 0 < 2 * mr + 1 := by positivity
  refine ⟨by positivity, by positivity, by norm_num, ?_, ?_⟩
  · dsimp [l₀, l₁, l₂]
    field_simp [hm1_pos.ne']
    ring
  · apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, mul_one, Complex.zero_re]
      change l₀ + l₁ * (-(2 * mr ^ 2 + 3 * mr + 2) / ((2 * mr + 1) * (mr + 2))) +
          l₂ * ((1 - 2 * mr) / (2 * mr + 1)) = 0
      dsimp [l₀, l₁, l₂]
      field_simp [hm1_pos.ne', hd1_pos.ne', hd2_pos.ne']
      ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.one_im, mul_zero, Complex.zero_im]
      set sr : ℝ := Real.sqrt (2 * mr)
      change 0 + l₁ * (-2 * (mr + 1) * sr / ((2 * mr + 1) * (mr + 2))) +
          l₂ * (2 * sr / (2 * mr + 1)) = 0
      dsimp [l₁, l₂]
      field_simp [hm1_pos.ne', hd1_pos.ne', hd2_pos.ne']
      ring

/-- For every `m ≥ 1`, `chiralEvenPoly m` belongs to Sendov's minimal-enclosing-disk class
`IsSendovMinimalDiskPoly (2 * m + 2)`. -/
theorem isSendovMinimalDiskPoly_chiralEvenPoly {m : ℕ} (hm1 : 1 ≤ m) :
    IsSendovMinimalDiskPoly (2 * m + 2) (chiralEvenPoly m) := by
  set p : ℂ[X] := chiralEvenPoly m
  have hp_mon : p.Monic := by
    dsimp [p, chiralEvenPoly]
    rw [show (X - 1 : ℂ[X]) = X - C 1 by simp]
    exact ((monic_X_sub_C (1 : ℂ)).mul ((monic_X_sub_C _).pow m)).mul
      ((monic_X_sub_C _).pow (m + 1))
  have hp_deg : p.natDegree = 2 * m + 2 := by
    dsimp [p, chiralEvenPoly]
    rw [show (X - 1 : ℂ[X]) = X - C 1 by simp,
      natDegree_mul
        (((monic_X_sub_C (1 : ℂ)).mul ((monic_X_sub_C _).pow m)).ne_zero)
        ((monic_X_sub_C _).pow (m + 1)).ne_zero,
      natDegree_mul (X_sub_C_ne_zero _) ((monic_X_sub_C _).pow m).ne_zero,
      natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
    omega
  have hr1 : p.IsRoot 1 := by simp [p, chiralEvenPoly, IsRoot.def]
  have hr_w1 : p.IsRoot (chiralOmega1 m) := by
    simp [p, chiralEvenPoly, IsRoot.def, zero_pow (by omega : m ≠ 0)]
  have hr_w2 : p.IsRoot (chiralOmega2 m) := by
    simp [p, chiralEvenPoly, IsRoot.def]
  have hp_unit : IsUnitDiskPoly (2 * m + 2) p := by
    refine ⟨hp_mon.ne_zero, hp_deg, ?_⟩
    intro z hz
    dsimp [p, chiralEvenPoly] at hz
    rw [IsRoot.def, eval_mul, eval_mul, eval_pow, eval_pow, mul_eq_zero, mul_eq_zero] at hz
    rcases hz with (hz1 | hzw1) | hzw2
    · have h0 : z - 1 = 0 := by simpa using hz1
      rw [sub_eq_zero.mp h0]; simp
    · have h0 : z - chiralOmega1 m = 0 := by by_contra hne; exact pow_ne_zero m hne (by simpa using hzw1)
      rw [sub_eq_zero.mp h0, norm_chiralOmega1]
    · have h0 : z - chiralOmega2 m = 0 := by by_contra hne; exact pow_ne_zero (m + 1) hne (by simpa using hzw2)
      rw [sub_eq_zero.mp h0, norm_chiralOmega2]
  refine ⟨hp_unit, ?_⟩
  intro c r hr_lt1 hball
  obtain ⟨hl₀, hl₁, hl₂, hlsum, hbary⟩ := chiral_barycentric_zero m
  set l₀ : ℝ := (2 * (m : ℝ) + 1) / (4 * ((m : ℝ) + 1))
  set l₁ : ℝ := ((m : ℝ) + 2) / (4 * ((m : ℝ) + 1))
  set l₂ : ℝ := 1 / 4
  have hr_nn : 0 ≤ r := le_trans (norm_nonneg _) (hball 1 hr1)
  have hb0 : ‖(1 : ℂ) - c‖ ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hball 1 hr1) 2
  have hb1 : ‖chiralOmega1 m - c‖ ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hball (chiralOmega1 m) hr_w1) 2
  have hb2 : ‖chiralOmega2 m - c‖ ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hball (chiralOmega2 m) hr_w2) 2
  have hw_ub :
      l₀ * ‖(1 : ℂ) - c‖ ^ 2 + l₁ * ‖chiralOmega1 m - c‖ ^ 2 + l₂ * ‖chiralOmega2 m - c‖ ^ 2 ≤
        r ^ 2 := by
    calc
      l₀ * ‖(1 : ℂ) - c‖ ^ 2 + l₁ * ‖chiralOmega1 m - c‖ ^ 2 + l₂ * ‖chiralOmega2 m - c‖ ^ 2
          ≤ l₀ * r ^ 2 + l₁ * r ^ 2 + l₂ * r ^ 2 := by nlinarith
      _ = (l₀ + l₁ + l₂) * r ^ 2 := by ring
      _ = r ^ 2 := by rw [hlsum, one_mul]
  have hunit_sq : ∀ z : ℂ, ‖z‖ = 1 →
      ‖z - c‖ ^ 2 = 1 + ‖c‖ ^ 2 - 2 * (c.re * z.re + c.im * z.im) := by
    intro z hz
    have h1 : ‖z‖ ^ 2 = 1 := by rw [hz, one_pow]
    rw [← Complex.normSq_eq_norm_sq] at h1 ⊢
    rw [← Complex.normSq_eq_norm_sq c]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h1 ⊢
    linarith
  have hw_eq :
      l₀ * ‖(1 : ℂ) - c‖ ^ 2 + l₁ * ‖chiralOmega1 m - c‖ ^ 2 + l₂ * ‖chiralOmega2 m - c‖ ^ 2 =
        1 + ‖c‖ ^ 2 := by
    rw [hunit_sq 1 (by simp), hunit_sq (chiralOmega1 m) (norm_chiralOmega1 m),
      hunit_sq (chiralOmega2 m) (norm_chiralOmega2 m)]
    have hre0 : l₀ * (1 : ℂ).re + l₁ * (chiralOmega1 m).re + l₂ * (chiralOmega2 m).re = 0 := by
      have h := congrArg Complex.re hbary
      simpa using h
    have him0 : l₀ * (1 : ℂ).im + l₁ * (chiralOmega1 m).im + l₂ * (chiralOmega2 m).im = 0 := by
      have h := congrArg Complex.im hbary
      simpa using h
    calc
      l₀ * (1 + ‖c‖ ^ 2 - 2 * (c.re * (1 : ℂ).re + c.im * (1 : ℂ).im)) +
          l₁ * (1 + ‖c‖ ^ 2 - 2 * (c.re * (chiralOmega1 m).re + c.im * (chiralOmega1 m).im)) +
          l₂ * (1 + ‖c‖ ^ 2 - 2 * (c.re * (chiralOmega2 m).re + c.im * (chiralOmega2 m).im))
        = (l₀ + l₁ + l₂) * (1 + ‖c‖ ^ 2) -
            2 * c.re * (l₀ * (1 : ℂ).re + l₁ * (chiralOmega1 m).re + l₂ * (chiralOmega2 m).re) -
            2 * c.im * (l₀ * (1 : ℂ).im + l₁ * (chiralOmega1 m).im + l₂ * (chiralOmega2 m).im) := by
          ring
      _ = 1 + ‖c‖ ^ 2 := by rw [hlsum, hre0, him0]; ring
  have hr2_lt1 : r ^ 2 < 1 := by
    simpa using pow_lt_pow_left₀ hr_lt1 hr_nn (by decide : 2 ≠ 0)
  nlinarith [sq_nonneg ‖c‖]

/-- Collapsed `(2 m)`-th derivative and exact Sendov deviation `2 * √(m / (m + 2))` of
`chiralEvenPoly m` (`m ≥ 1`). -/
theorem chiralEvenPoly_collapsed_deriv_and_dist {m : ℕ} (hm1 : 1 ≤ m) :
    higherDeriv (2 * m) (chiralEvenPoly m) =
      C (((2 * m + 2).factorial : ℂ) / 2) * (X - C (chiralZeta0 m)) ^ 2 ∧
    minHigherDerivDist (2 * m) (chiralEvenPoly m) 1 =
      2 * Real.sqrt ((m : ℝ) / ((m : ℝ) + 2)) := by
  set p : ℂ[X] := chiralEvenPoly m
  set ω₁ : ℂ := chiralOmega1 m
  set ω₂ : ℂ := chiralOmega2 m
  set ζ₀ : ℂ := chiralZeta0 m
  have hp_deg : p.natDegree = 2 * m + 2 :=
    (isSendovMinimalDiskPoly_chiralEvenPoly hm1).1.2.1
  have hp_three : p = (X - C (1 : ℂ)) * (X - C ω₁) ^ m * (X - C ω₂) ^ (m + 1) := by
    simp [p, chiralEvenPoly, ω₁, ω₂]
  obtain ⟨hPc_top, hPc_m1, hPc_m2⟩ :=
    top_coeffs_three_point_mul (1 : ℂ) ω₁ ω₂ m (m + 1) (by omega)
  have hdeg_eq : 1 + m + (m + 1) = 2 * m + 2 := by omega
  have hm1_cast : ((m + 1 : ℕ) : ℂ) = (m : ℂ) + 1 := by push_cast; ring
  rw [← hp_three, hdeg_eq] at hPc_top hPc_m1 hPc_m2
  rw [hm1_cast] at hPc_m1 hPc_m2
  set mr : ℝ := (m : ℝ)
  have _hmr_nn : 0 ≤ mr := Nat.cast_nonneg m
  set sr : ℝ := Real.sqrt (2 * mr)
  have hsr_sq : sr ^ 2 = 2 * mr := Real.sq_sqrt (by positivity)
  have hm2_pos : 0 < mr + 2 := by positivity
  have hd2_pos : 0 < 2 * mr + 1 := by positivity
  have hd1_pos : 0 < (2 * mr + 1) * (mr + 2) := by positivity
  have hre_sq : ∀ z : ℂ, (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := fun z => by
    rw [sq, Complex.mul_re]; ring
  have him_sq : ∀ z : ℂ, (z ^ 2).im = 2 * z.re * z.im := fun z => by
    rw [sq, Complex.mul_im]; ring
  have hω1_re : ω₁.re = -(2 * mr ^ 2 + 3 * mr + 2) / ((2 * mr + 1) * (mr + 2)) := rfl
  have hω1_im : ω₁.im = -2 * (mr + 1) * sr / ((2 * mr + 1) * (mr + 2)) := rfl
  have hω2_re : ω₂.re = (1 - 2 * mr) / (2 * mr + 1) := rfl
  have hω2_im : ω₂.im = 2 * sr / (2 * mr + 1) := rfl
  have hζ0_re : ζ₀.re = -(2 * mr ^ 2 + mr - 2) / ((2 * mr + 1) * (mr + 2)) := rfl
  have hζ0_im : ζ₀.im = 2 * sr / ((2 * mr + 1) * (mr + 2)) := rfl
  have hsum1_val :
      (1 : ℂ) + (m : ℂ) * ω₁ + ((m : ℂ) + 1) * ω₂ = ((2 * m + 2 : ℕ) : ℂ) * ζ₀ := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
        Complex.natCast_re, Complex.natCast_im, hω1_re, hω2_re, hζ0_re]
      push_cast
      field_simp [hm2_pos.ne', hd2_pos.ne']
      ring
    · simp only [Complex.add_im, Complex.add_re, Complex.one_im, Complex.one_re, Complex.mul_im,
        Complex.natCast_re, Complex.natCast_im, hω1_im, hω2_im, hζ0_im]
      push_cast
      field_simp [hm2_pos.ne', hd2_pos.ne']
      ring
  have hsum2_val :
      (1 : ℂ) ^ 2 + (m : ℂ) * ω₁ ^ 2 + ((m : ℂ) + 1) * ω₂ ^ 2 =
        ((2 * m + 2 : ℕ) : ℂ) * ζ₀ ^ 2 := by
    rw [one_pow]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
        Complex.natCast_re, Complex.natCast_im,
        hre_sq, hω1_re, hω1_im, hω2_re, hω2_im, hζ0_re, hζ0_im]
      push_cast
      field_simp [hm2_pos.ne', hd2_pos.ne']
      ring_nf
      rw [hsr_sq]
      ring
    · simp only [Complex.add_im, Complex.add_re, Complex.one_im, Complex.one_re, Complex.mul_im,
        Complex.natCast_re, Complex.natCast_im,
        him_sq, hω1_re, hω1_im, hω2_re, hω2_im, hζ0_re, hζ0_im]
      push_cast
      field_simp [hm2_pos.ne', hd2_pos.ne']
      ring
  have hderiv_eq :
      higherDeriv (2 * m) p = C (((2 * m + 2).factorial : ℂ) / 2) * (X - C ζ₀) ^ 2 := by
    have hsub2 : 2 * m + 2 - 2 = 2 * m := by omega
    have hsub1 : 2 * m + 2 - 1 = 2 * m + 1 := by omega
    have hq := higherDeriv_sub_two_eq_quadratic (n := 2 * m + 2) (by omega) (le_of_eq hp_deg)
    rw [hsub2, hsub1] at hq
    rw [hq, hPc_top, mul_one]
    rw [hsub1, hsum1_val] at hPc_m1
    have hc2_val :
        p.coeff (2 * m) = (((2 * m + 2 : ℕ) : ℂ) * ((2 * m + 1 : ℕ) : ℂ) / 2) * ζ₀ ^ 2 := by
      rw [hsub2, hsum1_val, hsum2_val] at hPc_m2
      have : 2 * p.coeff (2 * m) =
          ((2 * m + 2 : ℕ) : ℂ) * (((2 * m + 2 : ℕ) : ℂ) - 1) * ζ₀ ^ 2 := by
        linear_combination hPc_m2
      have hcast : ((2 * m + 2 : ℕ) : ℂ) - 1 = ((2 * m + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hcast] at this
      linear_combination (1 / 2 : ℂ) * this
    rw [hPc_m1, hc2_val]
    have hf1 :
        ((2 * m + 2).factorial : ℂ) = ((2 * m + 2 : ℕ) : ℂ) * ((2 * m + 1).factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ (2 * m + 1)
    have hf2 :
        ((2 * m + 1).factorial : ℂ) = ((2 * m + 1 : ℕ) : ℂ) * ((2 * m).factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ (2 * m)
    rw [sq (X - C ζ₀)]
    apply quadratic_eq_C_mul_X_sub_C_mul_X_sub_C rfl
    · rw [hf1]; ring
    · rw [hf1, hf2]; ring
  refine ⟨hderiv_eq, ?_⟩
  have hfac_ne : (((2 * m + 2).factorial : ℂ) / 2) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) two_ne_zero
  have hroot_iff : ∀ ζ : ℂ, (higherDeriv (2 * m) p).IsRoot ζ ↔ ζ = ζ₀ := by
    intro ζ
    rw [hderiv_eq, IsRoot.def, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C,
      mul_eq_zero, or_iff_right hfac_ne, sq_eq_zero_iff, sub_eq_zero]
  have hdist_sq : ‖(1 : ℂ) - ζ₀‖ ^ 2 = 4 * mr / (mr + 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    rw [hζ0_re, hζ0_im]
    field_simp [hd1_pos.ne', hm2_pos.ne', hd2_pos.ne']
    ring_nf
    rw [hsr_sq]
    ring
  have hdist_val : ‖(1 : ℂ) - ζ₀‖ = 2 * Real.sqrt (mr / (mr + 2)) := by
    have hrhs_sq : (2 * Real.sqrt (mr / (mr + 2))) ^ 2 = 4 * mr / (mr + 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hrhs_nn : 0 ≤ 2 * Real.sqrt (mr / (mr + 2)) := by positivity
    exact (sq_eq_sq₀ (norm_nonneg ((1 : ℂ) - ζ₀)) hrhs_nn).mp (hdist_sq.trans hrhs_sq.symm)
  have hset :
      {d : ℝ | ∃ ζ : ℂ, (higherDeriv (2 * m) p).IsRoot ζ ∧ d = ‖(1 : ℂ) - ζ‖} =
        {2 * Real.sqrt (mr / (mr + 2))} := by
    ext d
    simp only [Set.mem_singleton_iff]
    change (∃ ζ : ℂ, (higherDeriv (2 * m) p).IsRoot ζ ∧ d = ‖(1 : ℂ) - ζ‖) ↔ _
    simp only [hroot_iff]
    exact ⟨fun ⟨_, h1, h2⟩ => h2.trans (by rw [h1, hdist_val]),
      fun hd => ⟨ζ₀, rfl, hd.trans hdist_val.symm⟩⟩
  unfold minHigherDerivDist
  rw [hset, csInf_singleton]

/-- **Chiral Lower Bound on `sendovNormalizedRadius (2 * m + 2) (2 * m)` (`m ≥ 1`)**:
`2 * √(m / (m + 2)) ≤ sendovNormalizedRadius (2 * m + 2) (2 * m)`. -/
theorem chiral_le_sendovNormalizedRadius_even {m : ℕ} (hm1 : 1 ≤ m) :
    2 * Real.sqrt ((m : ℝ) / ((m : ℝ) + 2)) ≤ sendovNormalizedRadius (2 * m + 2) (2 * m) := by
  apply le_csSup (bddAbove_sendovNormalizedSet (2 * m + 2) (2 * m) (by omega))
  refine ⟨chiralEvenPoly m, 1, isSendovMinimalDiskPoly_chiralEvenPoly hm1, ?_, ?_⟩
  · simp [chiralEvenPoly, IsRoot.def]
  · exact (chiralEvenPoly_collapsed_deriv_and_dist hm1).2.symm

/-- **Disproof of Sendov's 2002 Even-Degree Codimension-2 Conjecture (`n = 2 m + 2 ≥ 6`)**:
for every `m ≥ 2` (`n = 2 m + 2 ≥ 6`), Sendov's conjectured value
`1 + √(((n - 2)(n - 4)) / (n(n + 2)))` is strictly smaller than `2 * √(m / (m + 2))`, and hence
strictly smaller than `sendovNormalizedRadius (2 * m + 2) (2 * m)`. -/
theorem sendov_even_codimTwo_conjecture_false_for_all_ge_six {m : ℕ} (hm2 : 2 ≤ m) :
    let n : ℕ := 2 * m + 2
    1 + Real.sqrt ((((n : ℝ) - 2) * ((n : ℝ) - 4)) / ((n : ℝ) * ((n : ℝ) + 2))) <
      2 * Real.sqrt ((m : ℝ) / ((m : ℝ) + 2)) ∧
    1 + Real.sqrt ((((n : ℝ) - 2) * ((n : ℝ) - 4)) / ((n : ℝ) * ((n : ℝ) + 2))) <
      sendovNormalizedRadius n (n - 2) := by
  intro n
  have hmr2_0 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  set mr : ℝ := (m : ℝ)
  have hmr2 : 2 ≤ mr := hmr2_0
  have hm1_pos : 0 < mr + 1 := by linarith
  have hm2_pos : 0 < mr + 2 := by linarith
  have hrad_eq :
      (((n : ℝ) - 2) * ((n : ℝ) - 4)) / ((n : ℝ) * ((n : ℝ) + 2)) =
        (mr * (mr - 1)) / ((mr + 1) * (mr + 2)) := by
    dsimp [n]
    push_cast
    have hd_n1 : (2 * mr + 2) ≠ 0 := by linarith
    have hd_n2 : (2 * mr + 2 + 2) ≠ 0 := by linarith
    rw [div_eq_div_iff (mul_ne_zero hd_n1 hd_n2) (mul_ne_zero hm1_pos.ne' hm2_pos.ne')]
    ring
  -- Compare squares via the exact identity rem^2 - 4 m (m - 1)/((m + 1)(m + 2)) = 4 / ((m + 1)^2 (m + 2)^2) > 0
  set A : ℝ := (mr * (mr - 1)) / ((mr + 1) * (mr + 2))
  have hA_pos : 0 < A := by
    dsimp [A]
    exact div_pos (by nlinarith) (by positivity)
  set rem : ℝ := (4 * mr) / (mr + 2) - 1 - A
  have hrem_eq : rem = (2 * (mr ^ 2 + mr - 1)) / ((mr + 1) * (mr + 2)) := by
    dsimp [rem, A]
    field_simp [hm1_pos.ne', hm2_pos.ne']
    ring
  have hrem_pos : 0 < rem := by
    rw [hrem_eq]
    exact div_pos (by nlinarith) (by positivity)
  have hgap_id :
      rem ^ 2 - 4 * A = 4 / ((mr + 1) ^ 2 * (mr + 2) ^ 2) := by
    rw [hrem_eq]
    dsimp [A]
    field_simp [hm1_pos.ne', hm2_pos.ne']
    ring
  have hgap_pos : 4 * A < rem ^ 2 := by
    have : 0 < 4 / ((mr + 1) ^ 2 * (mr + 2) ^ 2) := by positivity
    linarith
  have hsqrt_lt : 2 * Real.sqrt A < rem := by
    have hsq : (2 * Real.sqrt A) ^ 2 = 4 * A := by
      rw [mul_pow, Real.sq_sqrt hA_pos.le]
      ring
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ hrem_pos.le hle 2
    linarith
  have hsq_strict : (1 + Real.sqrt A) ^ 2 < (2 * Real.sqrt (mr / (mr + 2))) ^ 2 := by
    have h1 : (1 + Real.sqrt A) ^ 2 = 1 + A + 2 * Real.sqrt A := by
      have : (Real.sqrt A) ^ 2 = A := Real.sq_sqrt hA_pos.le
      nlinarith
    have h2 : (2 * Real.sqrt (mr / (mr + 2))) ^ 2 = (4 * mr) / (mr + 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [h1, h2]
    dsimp [rem] at hsqrt_lt
    linarith
  have hstrict :
      1 + Real.sqrt ((((n : ℝ) - 2) * ((n : ℝ) - 4)) / ((n : ℝ) * ((n : ℝ) + 2))) <
        2 * Real.sqrt (mr / (mr + 2)) := by
    rw [hrad_eq]
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (by positivity) hle 2
    linarith
  refine ⟨hstrict, ?_⟩
  have hsub : n - 2 = 2 * m := by dsimp [n]; omega
  rw [hsub]
  exact lt_of_lt_of_le hstrict (chiral_le_sendovNormalizedRadius_even (by omega))

end TruthMines.HigherDerivativeSendovCodimensionTwo
