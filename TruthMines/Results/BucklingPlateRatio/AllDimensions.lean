module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-!
# Buckling and clamped plate: the ratio of the first two eigenvalues in every dimension

Let `u` be a first eigenfunction of the buckling problem or of the clamped plate on a bounded open
set of `ℝⁿ`. The proofs in `experiments/buckling-plate-ratio-all-dimensions/README.md` have two
halves. The analytic half gives integrals of `u` and its derivatives and the relations between
them. The algebraic half turns these relations into a bound on the ratio of the first two
eigenvalues. This file checks the algebraic half.

The hypotheses of the two main theorems are statements about real numbers. Each one is a fact
that the README proves for the eigenfunction:

* `hgram`, `hscal`, `hvec`: the integral of a square is not negative. The square is
  `(a u + b Δu + c x·∇u)²` or `|a ∇u + b x u + c x Δu|²`, and the coefficients of the quadratic
  form are the integrals computed in the README.
* `hRD`, `hRT`: `(x·∇u)² ≤ |x|² |∇u|²`.
* `hritz`: the Rayleigh–Ritz inequality for the trial functions `xᵢ u`, summed over `i`.

Main statements:

* `buckling_ratio_bound`: `Λ₂ ≤ Λ₁ (1 + bucklingExcess n)`.
* `bucklingExcess_eq`: the same bound with one square root; `bucklingExcess_two`: it is `9 / 8` in
  the plane.
* `plate_ratio_bound_of_disc`: `Γ₂ ≤ Γ₁ (1 + (2n + 4) / Y)` for every `Y` that passes an explicit
  polynomial test.
* `plate_ratio_bound`: `Γ₂ ≤ Γ₁ (1 + 64 (n + 2) / (8 n² + 12 n - 1))`.
* `bucklingExcess_lt_hileYeh`, `plateBound_lt_hileYeh`: both bounds are below the bounds of
  Hile and Yeh for every `n ≥ 2`.
* `bucklingExcess_three_lt`, `plateBound_three`: the values in dimension three.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BucklingPlateRatio

/-! ### Two lemmas on real polynomials -/

/-- A quadratic form `A x² + 2 B x y + C y²` that is never negative has `A ≥ 0`, `C ≥ 0` and
`B² ≤ A C`. -/
theorem quadratic_form_nonneg {A B C : ℝ}
    (h : ∀ x y : ℝ, 0 ≤ A * x ^ 2 + 2 * B * x * y + C * y ^ 2) :
    0 ≤ A ∧ 0 ≤ C ∧ B ^ 2 ≤ A * C := by
  have hA : 0 ≤ A := by
    have h1 := h 1 0
    nlinarith [h1]
  have hC : 0 ≤ C := by
    have h1 := h 0 1
    nlinarith [h1]
  refine ⟨hA, hC, ?_⟩
  by_contra hlt
  push Not at hlt
  rcases hA.lt_or_eq with hA0 | hA0
  · nlinarith [mul_pos hA0 (sub_pos.mpr hlt), h B (-A)]
  · rcases hC.lt_or_eq with hC0 | hC0
    · nlinarith [mul_pos hC0 (sub_pos.mpr hlt), h (-C) B]
    · have h1 := h 1 (-B)
      rw [← hA0, ← hC0] at h1 hlt
      nlinarith [h1, hlt]

/-- The cubic `s³ + p s² - q s + r` with `p, q, r > 0` is positive for `s ≥ 0` when
`4 (p² + 3 q)³ < (27 r + 9 p q + 2 p³)²`. The proof writes the cubic as
`(s - t)² (s + p + 2 t)` plus a positive constant, where `t` is the critical point. -/
theorem cubic_pos {p q r s : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 ≤ s)
    (hdisc : 4 * (p ^ 2 + 3 * q) ^ 3 < (27 * r + 9 * p * q + 2 * p ^ 3) ^ 2) :
    0 < s ^ 3 + p * s ^ 2 - q * s + r := by
  obtain ⟨d, hd0, hd2⟩ : ∃ d : ℝ, 0 ≤ d ∧ d ^ 2 = p ^ 2 + 3 * q :=
    ⟨Real.sqrt (p ^ 2 + 3 * q), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  have hdp : p < d := by
    by_contra hle
    push Not at hle
    nlinarith [mul_self_le_mul_self hd0 hle]
  have hA : 0 < 27 * r + 9 * p * q + 2 * p ^ 3 := by positivity
  have h2d3 : 2 * d ^ 3 < 27 * r + 9 * p * q + 2 * p ^ 3 := by
    by_contra hle
    push Not at hle
    have h1 := mul_self_le_mul_self hA.le hle
    have h2 : 2 * d ^ 3 * (2 * d ^ 3) = 4 * (p ^ 2 + 3 * q) ^ 3 := by
      rw [← hd2]
      ring
    nlinarith [h1, h2, hdisc]
  have key : s ^ 3 + p * s ^ 2 - q * s + r
      = (s - (d - p) / 3) ^ 2 * (s + p + 2 * ((d - p) / 3))
        + (27 * r + 9 * p * q + 2 * p ^ 3 - 2 * d ^ 3) / 27 := by
    linear_combination (s / 3 + p / 9) * hd2
  rw [key]
  have h1 : 0 ≤ (s - (d - p) / 3) ^ 2 * (s + p + 2 * ((d - p) / 3)) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 < (27 * r + 9 * p * q + 2 * p ^ 3 - 2 * d ^ 3) / 27 :=
    div_pos (by linarith) (by norm_num)
  linarith

/-! ### Buckling -/

/-- The bound on `Λ₂ / Λ₁ - 1` for the buckling problem in dimension `n`. -/
noncomputable def bucklingExcess (n : ℝ) : ℝ :=
  4 * (n + 4) ^ 2 / ((n + 2) * (Real.sqrt (n * (n + 2)) + 2 * Real.sqrt 2) ^ 2)

/-- The identity behind the maximum over `μ`. -/
theorem buckling_square_identity {n μ r w : ℝ} (hr : r ^ 2 = n * (n + 2)) (hw : w ^ 2 = 2) :
    (n + 4) ^ 2 * (1 + μ) * (4 + n ^ 2 * μ) - (n + 2) * (r + 2 * w) ^ 2 * μ * (n + 4 - n * μ)
      = ((2 * n + (n + 2) * w * r) * μ - 2 * (n + 4)) ^ 2 := by
  linear_combination
    (-(n + 2) * μ * (n + 4 - n * μ) - (n + 2) ^ 2 * μ ^ 2 * w ^ 2) * hr
      + (-4 * (n + 2) * μ * (n + 4 - n * μ) - (n + 2) ^ 3 * μ ^ 2 * n) * hw

/-- The same bound written with one square root. -/
theorem bucklingExcess_eq {n : ℝ} (hn : 0 ≤ n) :
    bucklingExcess n
      = 4 * (n + 4) ^ 2
        / ((n + 2) * (n ^ 2 + 2 * n + 8 + 4 * Real.sqrt (2 * n * (n + 2)))) := by
  have h1 : Real.sqrt (n * (n + 2)) ^ 2 = n * (n + 2) := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt (2 * n * (n + 2)) = Real.sqrt (n * (n + 2)) * Real.sqrt 2 := by
    rw [show 2 * n * (n + 2) = n * (n + 2) * 2 by ring, Real.sqrt_mul (by positivity)]
  have h4 : (Real.sqrt (n * (n + 2)) + 2 * Real.sqrt 2) ^ 2
      = n ^ 2 + 2 * n + 8 + 4 * (Real.sqrt (n * (n + 2)) * Real.sqrt 2) := by
    linear_combination h1 + 4 * h2
  unfold bucklingExcess
  rw [h3, h4]

/-- In the plane the bound is `17 / 8`. -/
theorem bucklingExcess_two : bucklingExcess 2 = 9 / 8 := by
  have h8 : Real.sqrt (2 * (2 + 2)) = 2 * Real.sqrt 2 := by
    rw [show (2 : ℝ) * (2 + 2) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold bucklingExcess
  rw [h8, show (2 * Real.sqrt 2 + 2 * Real.sqrt 2) ^ 2 = 16 * Real.sqrt 2 ^ 2 by ring, h2]
  norm_num

/-- **Buckling.** `Λ` and `Λ₂` are the first two eigenvalues, `u` is a first eigenfunction with
`∫ |∇u|² = 1`, the origin is the centre of mass of `|∇u|²`, and
`m = ∫ u²`, `R = ∫ (x·∇u)²`, `D = ∫ |x|² |∇u|²`. -/
theorem buckling_ratio_bound {n Λ Λ₂ m R D : ℝ} (hn : 0 < n) (hΛ : 0 < Λ) (hD : 0 < D)
    (hgram : ∀ a b c : ℝ,
      0 ≤ m * a ^ 2 + Λ * b ^ 2 + R * c ^ 2 - 2 * a * b - n * m * a * c + (n - 2) * b * c)
    (hRD : R ≤ D)
    (hritz : Λ₂ * D ≤ Λ * D - n * Λ * m + 2 * n + 4) :
    Λ₂ ≤ Λ * (1 + bucklingExcess n) := by
  -- `Λ m ≥ 1`
  have h1 : 1 ≤ Λ * m := by
    have h := hgram Λ 1 0
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hΛ (sub_pos.mpr hc), h]
  have hR0 : 0 ≤ R := by
    have h := hgram 0 0 1
    nlinarith [h]
  -- `Λ m > 1`
  have hμ0 : 0 < Λ * m - 1 := by
    rcases h1.lt_or_eq with h | h
    · linarith
    · exfalso
      have h2 := hgram (Λ * (R + 1)) (R + 1) 1
      have e : m * (Λ * (R + 1)) ^ 2 + Λ * (R + 1) ^ 2 + R * 1 ^ 2 - 2 * (Λ * (R + 1)) * (R + 1)
          - n * m * (Λ * (R + 1)) * 1 + (n - 2) * (R + 1) * 1 = -R - 2 := by
        linear_combination (-(Λ * (R + 1) ^ 2 - n * (R + 1))) * h
      rw [e] at h2
      linarith
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, Λ * m = 1 + μ := ⟨Λ * m - 1, by ring⟩
  have hμpos : 0 < μ := by linarith
  -- the Gram determinant
  have hdet : m ≤ μ * (R - n ^ 2 * m / 4) := by
    have h3 := hgram (Λ * n * m / 2 - (n - 2) / 2) m (Λ * m - 1)
    have e : m * (Λ * n * m / 2 - (n - 2) / 2) ^ 2 + Λ * m ^ 2 + R * (Λ * m - 1) ^ 2
        - 2 * (Λ * n * m / 2 - (n - 2) / 2) * m - n * m * (Λ * n * m / 2 - (n - 2) / 2) * (Λ * m - 1)
        + (n - 2) * m * (Λ * m - 1)
        = (Λ * m - 1) * ((Λ * m - 1) * (R - n ^ 2 * m / 4) - m) := by
      ring
    rw [e] at h3
    have h4 := nonneg_of_mul_nonneg_right h3 hμ0
    have h5 : Λ * m - 1 = μ := by linarith
    rw [h5] at h4
    linarith
  -- `(1 + μ) (4 + n² μ) ≤ 4 μ Λ D`
  have hchain : (1 + μ) * (4 + n ^ 2 * μ) ≤ 4 * μ * (Λ * D) := by
    have h5 := mul_le_mul_of_nonneg_left hRD hμpos.le
    have h6 : m + μ * n ^ 2 * m / 4 ≤ μ * D := by linarith
    have h7 := mul_le_mul_of_nonneg_left h6 hΛ.le
    have e : Λ * (m + μ * n ^ 2 * m / 4) = (1 + μ) * (4 + n ^ 2 * μ) / 4 := by
      rw [← hμ]
      ring
    rw [e] at h7
    linarith
  -- the closed form
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, r = Real.sqrt (n * (n + 2)) ∧ r ^ 2 = n * (n + 2) :=
    ⟨_, rfl, Real.sq_sqrt (by positivity)⟩
  obtain ⟨w, hw0, hw2⟩ : ∃ w : ℝ, w = Real.sqrt 2 ∧ w ^ 2 = 2 :=
    ⟨_, rfl, Real.sq_sqrt (by norm_num)⟩
  have hrpos : 0 ≤ r := by
    rw [hr0]
    exact Real.sqrt_nonneg _
  have hwpos : 0 < w := by
    rw [hw0]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hden : 0 < (n + 2) * (r + 2 * w) ^ 2 := by positivity
  have hE : bucklingExcess n = 4 * (n + 4) ^ 2 / ((n + 2) * (r + 2 * w) ^ 2) := by
    unfold bucklingExcess
    rw [hr0, hw0]
  have hsq := buckling_square_identity (μ := μ) hr2 hw2
  have k1 : (n + 2) * (r + 2 * w) ^ 2 * μ * (n + 4 - n * μ)
      ≤ (n + 4) ^ 2 * ((1 + μ) * (4 + n ^ 2 * μ)) := by
    nlinarith [sq_nonneg ((2 * n + (n + 2) * w * r) * μ - 2 * (n + 4)), hsq]
  have k2 : (n + 4) ^ 2 * ((1 + μ) * (4 + n ^ 2 * μ)) ≤ (n + 4) ^ 2 * (4 * μ * (Λ * D)) :=
    mul_le_mul_of_nonneg_left hchain (sq_nonneg _)
  have k3 : μ * ((n + 4 - n * μ) * ((n + 2) * (r + 2 * w) ^ 2))
      ≤ μ * (4 * (n + 4) ^ 2 * (Λ * D)) := by
    nlinarith [k1, k2]
  have k4 : (n + 4 - n * μ) * ((n + 2) * (r + 2 * w) ^ 2) ≤ 4 * (n + 4) ^ 2 * (Λ * D) :=
    le_of_mul_le_mul_left k3 hμpos
  have k5 : n + 4 - n * μ ≤ Λ * bucklingExcess n * D := by
    rw [hE, show Λ * (4 * (n + 4) ^ 2 / ((n + 2) * (r + 2 * w) ^ 2)) * D
      = 4 * (n + 4) ^ 2 * (Λ * D) / ((n + 2) * (r + 2 * w) ^ 2) by ring, le_div_iff₀ hden]
    exact k4
  have k6 : Λ₂ * D ≤ Λ * (1 + bucklingExcess n) * D := by
    have e : Λ * D - n * Λ * m + 2 * n + 4 = Λ * D + (n + 4 - n * μ) := by
      linear_combination (-n) * hμ
    have e2 : Λ * (1 + bucklingExcess n) * D = Λ * D + Λ * bucklingExcess n * D := by ring
    rw [e2]
    linarith [hritz, k5, e]
  exact le_of_mul_le_mul_right k6 hD

/-- The buckling bound is below the bound `(n² + 8 n + 20) / (n + 2)²` of Hile and Yeh, which is
`1 + 4 (n + 4) / (n + 2)²`. -/
theorem bucklingExcess_lt_hileYeh {n : ℝ} (hn : 0 < n) :
    bucklingExcess n < 4 * (n + 4) / (n + 2) ^ 2 := by
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, r = Real.sqrt (n * (n + 2)) ∧ r ^ 2 = n * (n + 2) :=
    ⟨_, rfl, Real.sq_sqrt (by positivity)⟩
  obtain ⟨w, hw0, hw2⟩ : ∃ w : ℝ, w = Real.sqrt 2 ∧ w ^ 2 = 2 :=
    ⟨_, rfl, Real.sq_sqrt (by norm_num)⟩
  have hrpos : 0 ≤ r := by
    rw [hr0]
    exact Real.sqrt_nonneg _
  have hwpos : 0 < w := by
    rw [hw0]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hwr : n < w * r := by
    by_contra hle
    push Not at hle
    have h1 := mul_self_le_mul_self (mul_nonneg hwpos.le hrpos) hle
    nlinarith [h1, hr2, hw2]
  have hden : 0 < (n + 2) * (r + 2 * w) ^ 2 := by positivity
  have hden2 : 0 < (n + 2) ^ 2 := by positivity
  have hkey : (n + 4) * (n + 2) < (r + 2 * w) ^ 2 := by nlinarith [hwr, hr2, hw2]
  have hprod := mul_pos (mul_pos (by linarith : (0 : ℝ) < n + 4) (by linarith : (0 : ℝ) < n + 2))
    (sub_pos.mpr hkey)
  unfold bucklingExcess
  rw [← hr0, ← hw0, div_lt_div_iff₀ hden hden2]
  nlinarith [hprod]

/-! ### Clamped plate -/

/-- The scalar functions `u`, `Δu`, `x·∇u`: with `∫ u² = 1`, `g = ∫ |∇u|²`, `Γ = ∫ (Δu)²` and
`R = ∫ (x·∇u)²`, the Gram determinant gives `g² < Γ` and `g² ≤ (R - n²/4) (Γ - g²)`. -/
theorem plate_scalar_gram {n Γ g R : ℝ} (hg : 0 < g)
    (hscal : ∀ a b c : ℝ,
      0 ≤ a ^ 2 + Γ * b ^ 2 + R * c ^ 2 - 2 * g * a * b - n * a * c + (n - 2) * g * b * c) :
    0 < Γ - g ^ 2 ∧ g ^ 2 ≤ (R - n ^ 2 / 4) * (Γ - g ^ 2) := by
  have h1 : 0 ≤ Γ - g ^ 2 := by
    have h := hscal g 1 0
    nlinarith [h]
  have hR0 : 0 ≤ R := by
    have h := hscal 0 0 1
    nlinarith [h]
  have hδ : 0 < Γ - g ^ 2 := by
    rcases h1.lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 := hscal (g * (R + 1)) (R + 1) g
      have e : (g * (R + 1)) ^ 2 + Γ * (R + 1) ^ 2 + R * g ^ 2 - 2 * g * (g * (R + 1)) * (R + 1)
          - n * (g * (R + 1)) * g + (n - 2) * g * (R + 1) * g
          = (Γ - g ^ 2) * (R + 1) ^ 2 - g ^ 2 * (R + 2) := by
        ring
      rw [e, ← h] at h2
      nlinarith [mul_pos hg hg, h2, hR0]
  refine ⟨hδ, ?_⟩
  have h3 := hscal (Γ * n / 2 - (n - 2) * g ^ 2 / 2) g (Γ - g ^ 2)
  have e : (Γ * n / 2 - (n - 2) * g ^ 2 / 2) ^ 2 + Γ * g ^ 2 + R * (Γ - g ^ 2) ^ 2
      - 2 * g * (Γ * n / 2 - (n - 2) * g ^ 2 / 2) * g
      - n * (Γ * n / 2 - (n - 2) * g ^ 2 / 2) * (Γ - g ^ 2) + (n - 2) * g * g * (Γ - g ^ 2)
      = (Γ - g ^ 2) * ((R - n ^ 2 / 4) * (Γ - g ^ 2) - g ^ 2) := by
    ring
  rw [e] at h3
  have h4 := nonneg_of_mul_nonneg_right h3 hδ
  linarith

/-- The vector fields `∇u`, `x u`, `x Δu`: with `S = ∫ |x|² u²` and `T = ∫ |x|² |∇u|²`, removing
the component along `∇u` and applying the Cauchy–Schwarz inequality gives three facts. -/
theorem plate_vector_gram {n Γ g S T : ℝ} (hg : 0 < g)
    (hvec : ∀ a b c : ℝ,
      0 ≤ g * a ^ 2 + S * b ^ 2 + (Γ * S + 4 * g) * c ^ 2 - n * a * b + (n - 2) * g * a * c
        + 2 * (n - T) * b * c) :
    n ^ 2 ≤ 4 * g * S ∧ 0 ≤ Γ * S + (6 - n) * (n + 2) * g / 4 ∧
      g * (T - n * (n + 2) / 4) ^ 2
        ≤ (g * S - n ^ 2 / 4) * (Γ * S + (6 - n) * (n + 2) * g / 4) := by
  have hred : ∀ x y : ℝ,
      0 ≤ g * (4 * g * S - n ^ 2) * x ^ 2 + 2 * (4 * g ^ 2 * (n * (n + 2) / 4 - T)) * x * y
        + 4 * g ^ 2 * (Γ * S + (6 - n) * (n + 2) * g / 4) * y ^ 2 := by
    intro x y
    have h := hvec (n * x - (n - 2) * g * y) (2 * g * x) (2 * g * y)
    have e : g * (n * x - (n - 2) * g * y) ^ 2 + S * (2 * g * x) ^ 2
        + (Γ * S + 4 * g) * (2 * g * y) ^ 2 - n * (n * x - (n - 2) * g * y) * (2 * g * x)
        + (n - 2) * g * (n * x - (n - 2) * g * y) * (2 * g * y)
        + 2 * (n - T) * (2 * g * x) * (2 * g * y)
        = g * (4 * g * S - n ^ 2) * x ^ 2 + 2 * (4 * g ^ 2 * (n * (n + 2) / 4 - T)) * x * y
          + 4 * g ^ 2 * (Γ * S + (6 - n) * (n + 2) * g / 4) * y ^ 2 := by
      ring
    rw [e] at h
    exact h
  obtain ⟨hA, hC, hB⟩ := quadratic_form_nonneg hred
  have hg2 : 0 < g ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h1 := nonneg_of_mul_nonneg_right hA hg
    linarith
  · have h1 : 0 ≤ g ^ 2 * (4 * (Γ * S + (6 - n) * (n + 2) * g / 4)) := by nlinarith [hC]
    have h2 := nonneg_of_mul_nonneg_right h1 hg2
    linarith
  · have h1 : 16 * g ^ 3 * (g * (T - n * (n + 2) / 4) ^ 2)
        ≤ 16 * g ^ 3 * ((g * S - n ^ 2 / 4) * (Γ * S + (6 - n) * (n + 2) * g / 4)) := by
      nlinarith [hB]
    exact le_of_mul_le_mul_left h1 (by positivity)

/-- The polynomial test for a number `Y`: the discriminant condition of `cubic_pos` for the cubic
that appears in the proof of the plate bound. -/
def PlateTest (n Y : ℝ) : Prop :=
  4 * ((1 + n / 2) ^ 2 + 3 * ((Y - n ^ 2 / 4) * (Y + (6 - n) * (n + 2) / 4))) ^ 3
    < (27 * ((n ^ 2 / 4 - n / 2 * (Y - n ^ 2 / 4)) * (Y + (6 - n) * (n + 2) / 4))
        + 9 * (1 + n / 2) * ((Y - n ^ 2 / 4) * (Y + (6 - n) * (n + 2) / 4))
        + 2 * (1 + n / 2) ^ 3) ^ 2

/-- The algebra of the plate bound in the variables `θ = g² / (Γ - g²)` and `y = Γ S / g`. -/
theorem plate_algebra {n θ y T Y : ℝ} (hn : 2 ≤ n) (hθ : 0 < θ)
    (h3 : n ^ 2 * (1 + θ) ≤ 4 * θ * y) (h4 : 0 ≤ y + (6 - n) * (n + 2) / 4)
    (hT : n ^ 2 / 4 + θ ≤ T)
    (h5 : (T - n * (n + 2) / 4) ^ 2 * (1 + θ)
      ≤ (θ * y - n ^ 2 * (1 + θ) / 4) * (y + (6 - n) * (n + 2) / 4))
    (hY1 : n ^ 2 / 4 < Y) (hY2 : Y < n * (n + 2) / 4) (htest : PlateTest n Y) :
    Y ≤ y := by
  by_contra hlt
  push Not at hlt
  have hn0 : 0 < n := by linarith
  rcases le_or_gt θ (n / 2) with hcase | hcase
  · -- `θ ≤ n / 2`: the first inequality alone is enough
    have e1 : 4 * θ * y < 4 * θ * Y := by nlinarith [mul_pos hθ (sub_pos.mpr hlt)]
    have e2 : 4 * θ * Y < θ * (n * (n + 2)) := by nlinarith [mul_pos hθ (sub_pos.mpr hY2)]
    have e3 : 2 * n * θ ≤ n ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hcase hn0.le]
    nlinarith [e1, e2, e3, h3]
  · -- `θ > n / 2`
    obtain ⟨s, hs⟩ : ∃ s : ℝ, θ = n / 2 + s := ⟨θ - n / 2, by ring⟩
    have hs0 : 0 < s := by linarith
    have hTs : s ≤ T - n * (n + 2) / 4 := by
      rw [hs] at hT
      linarith
    have hsq : s ^ 2 ≤ (T - n * (n + 2) / 4) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hTs) (by linarith : (0 : ℝ) ≤ T - n * (n + 2) / 4 + s)]
    have h1θ : 0 < 1 + θ := by linarith
    have hU0 : 0 ≤ θ * y - n ^ 2 * (1 + θ) / 4 := by linarith
    have hU : θ * y - n ^ 2 * (1 + θ) / 4 ≤ θ * Y - n ^ 2 * (1 + θ) / 4 := by
      nlinarith [mul_pos hθ (sub_pos.mpr hlt)]
    have hV : y + (6 - n) * (n + 2) / 4 ≤ Y + (6 - n) * (n + 2) / 4 := by linarith
    have hUV : (θ * y - n ^ 2 * (1 + θ) / 4) * (y + (6 - n) * (n + 2) / 4)
        ≤ (θ * Y - n ^ 2 * (1 + θ) / 4) * (Y + (6 - n) * (n + 2) / 4) :=
      mul_le_mul hU hV h4 (le_trans hU0 hU)
    have hleft : s ^ 2 * (1 + θ) ≤ (T - n * (n + 2) / 4) ^ 2 * (1 + θ) :=
      mul_le_mul_of_nonneg_right hsq h1θ.le
    have hYc : 0 < Y + (6 - n) * (n + 2) / 4 := by nlinarith
    have hcub := cubic_pos (p := 1 + n / 2)
      (q := (Y - n ^ 2 / 4) * (Y + (6 - n) * (n + 2) / 4))
      (r := (n ^ 2 / 4 - n / 2 * (Y - n ^ 2 / 4)) * (Y + (6 - n) * (n + 2) / 4))
      (s := s) (by linarith) (mul_pos (by linarith) hYc)
      (mul_pos (by nlinarith) hYc) hs0.le htest
    have e : s ^ 3 + (1 + n / 2) * s ^ 2
        - (Y - n ^ 2 / 4) * (Y + (6 - n) * (n + 2) / 4) * s
        + (n ^ 2 / 4 - n / 2 * (Y - n ^ 2 / 4)) * (Y + (6 - n) * (n + 2) / 4)
        = s ^ 2 * (1 + θ) - (θ * Y - n ^ 2 * (1 + θ) / 4) * (Y + (6 - n) * (n + 2) / 4) := by
      rw [hs]
      ring
    rw [e] at hcub
    linarith

/-- **Clamped plate, general form.** `Γ` and `Γ₂` are the first two eigenvalues, `u` is a first
eigenfunction with `∫ u² = 1`, the origin is the centre of mass of `u²`, and
`g = ∫ |∇u|²`, `S = ∫ |x|² u²`, `R = ∫ (x·∇u)²`, `T = ∫ |x|² |∇u|²`. -/
theorem plate_ratio_bound_of_disc {n Γ Γ₂ g S R T Y : ℝ} (hn : 2 ≤ n) (hg : 0 < g) (hS : 0 < S)
    (hscal : ∀ a b c : ℝ,
      0 ≤ a ^ 2 + Γ * b ^ 2 + R * c ^ 2 - 2 * g * a * b - n * a * c + (n - 2) * g * b * c)
    (hRT : R ≤ T)
    (hvec : ∀ a b c : ℝ,
      0 ≤ g * a ^ 2 + S * b ^ 2 + (Γ * S + 4 * g) * c ^ 2 - n * a * b + (n - 2) * g * a * c
        + 2 * (n - T) * b * c)
    (hritz : Γ₂ * S ≤ Γ * S + (2 * n + 4) * g)
    (hY1 : n ^ 2 / 4 < Y) (hY2 : Y < n * (n + 2) / 4) (htest : PlateTest n Y) :
    Γ₂ ≤ Γ * (1 + (2 * n + 4) / Y) := by
  obtain ⟨hδ, hdet⟩ := plate_scalar_gram hg hscal
  obtain ⟨hv1, hv2, hv3⟩ := plate_vector_gram hg hvec
  have hn0 : 0 < n := by linarith
  have hY0 : 0 < Y := by nlinarith [sq_nonneg n]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, g ^ 2 = θ * (Γ - g ^ 2) := ⟨g ^ 2 / (Γ - g ^ 2), by rw [div_mul_cancel₀ _ hδ.ne']⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, Γ * S = y * g := ⟨Γ * S / g, by rw [div_mul_cancel₀ _ hg.ne']⟩
  have hg2 : 0 < g ^ 2 := by positivity
  have hθ0 : 0 < θ := by
    by_contra hle
    push Not at hle
    nlinarith [mul_nonneg (neg_nonneg.mpr hle) hδ.le, hθ, hg2]
  -- `g S (1 + θ) = θ y`
  have hgS : g * S * (1 + θ) = θ * y := by
    have e : (Γ - g ^ 2) * (g * S * (1 + θ)) = (Γ - g ^ 2) * (θ * y) := by
      linear_combination g * hy + (y - g * S) * hθ
    exact mul_left_cancel₀ hδ.ne' e
  have h1θ : 0 < 1 + θ := by linarith
  have h3 : n ^ 2 * (1 + θ) ≤ 4 * θ * y := by
    have h := mul_le_mul_of_nonneg_right hv1 h1θ.le
    nlinarith [h, hgS]
  have h4 : 0 ≤ y + (6 - n) * (n + 2) / 4 := by
    have h : 0 ≤ g * (y + (6 - n) * (n + 2) / 4) := by nlinarith [hv2, hy]
    exact nonneg_of_mul_nonneg_right h hg
  have hT : n ^ 2 / 4 + θ ≤ T := by
    have h : θ * (Γ - g ^ 2) ≤ (R - n ^ 2 / 4) * (Γ - g ^ 2) := by rw [← hθ]; exact hdet
    have h' := le_of_mul_le_mul_right h hδ
    linarith
  have h5 : (T - n * (n + 2) / 4) ^ 2 * (1 + θ)
      ≤ (θ * y - n ^ 2 * (1 + θ) / 4) * (y + (6 - n) * (n + 2) / 4) := by
    have h := mul_le_mul_of_nonneg_right hv3 h1θ.le
    have e : (g * S - n ^ 2 / 4) * (Γ * S + (6 - n) * (n + 2) * g / 4) * (1 + θ)
        = g * ((θ * y - n ^ 2 * (1 + θ) / 4) * (y + (6 - n) * (n + 2) / 4)) := by
      rw [hy]
      linear_combination (y + (6 - n) * (n + 2) / 4) * g * hgS
    rw [e] at h
    have h' : g * ((T - n * (n + 2) / 4) ^ 2 * (1 + θ))
        ≤ g * ((θ * y - n ^ 2 * (1 + θ) / 4) * (y + (6 - n) * (n + 2) / 4)) := by
      nlinarith [h]
    exact le_of_mul_le_mul_left h' hg
  have hYy := plate_algebra hn hθ0 h3 h4 hT h5 hY1 hY2 htest
  -- from `Y g ≤ Γ S` to the bound
  have hYg : Y * g ≤ Γ * S := by
    rw [hy]
    exact mul_le_mul_of_nonneg_right hYy hg.le
  have hfin : Γ₂ * S ≤ Γ * (1 + (2 * n + 4) / Y) * S := by
    have e : Γ * (1 + (2 * n + 4) / Y) * S = Γ * S + (2 * n + 4) * (Γ * S) / Y := by
      ring
    have h : (2 * n + 4) * g ≤ (2 * n + 4) * (Γ * S) / Y := by
      rw [le_div_iff₀ hY0]
      nlinarith [mul_le_mul_of_nonneg_left hYg (by linarith : (0 : ℝ) ≤ 2 * n + 4)]
    rw [e]
    linarith
  exact le_of_mul_le_mul_right hfin hS

/-- `Y = (8 n² + 12 n - 1) / 32` passes the test for every `n ≥ 2`. -/
theorem plateTest_rational {n : ℝ} (hn : 2 ≤ n) : PlateTest n ((8 * n ^ 2 + 12 * n - 1) / 32) := by
  obtain ⟨a, rfl⟩ : ∃ a : ℝ, n = 2 + a := ⟨n - 2, by ring⟩
  have ha : 0 ≤ a := by linarith
  unfold PlateTest
  have e : (27 * (((2 + a) ^ 2 / 4 - (2 + a) / 2 * ((8 * (2 + a) ^ 2 + 12 * (2 + a) - 1) / 32
          - (2 + a) ^ 2 / 4)) * ((8 * (2 + a) ^ 2 + 12 * (2 + a) - 1) / 32
          + (6 - (2 + a)) * ((2 + a) + 2) / 4))
        + 9 * (1 + (2 + a) / 2) * (((8 * (2 + a) ^ 2 + 12 * (2 + a) - 1) / 32 - (2 + a) ^ 2 / 4)
          * ((8 * (2 + a) ^ 2 + 12 * (2 + a) - 1) / 32 + (6 - (2 + a)) * ((2 + a) + 2) / 4))
        + 2 * (1 + (2 + a) / 2) ^ 3) ^ 2
      - 4 * ((1 + (2 + a) / 2) ^ 2 + 3 * (((8 * (2 + a) ^ 2 + 12 * (2 + a) - 1) / 32
          - (2 + a) ^ 2 / 4) * ((8 * (2 + a) ^ 2 + 12 * (2 + a) - 1) / 32
          + (6 - (2 + a)) * ((2 + a) + 2) / 4))) ^ 3
      = (190992384 * a ^ 6 + 1941829632 * a ^ 5 + 6676445952 * a ^ 4 + 13643368704 * a ^ 3
          + 45936412848 * a ^ 2 + 116354806776 * a + 101163580533) / 268435456 := by
    ring
  have hpos : 0 < (190992384 * a ^ 6 + 1941829632 * a ^ 5 + 6676445952 * a ^ 4
      + 13643368704 * a ^ 3 + 45936412848 * a ^ 2 + 116354806776 * a + 101163580533)
      / 268435456 := by positivity
  linarith

/-- **Clamped plate, rational form.** Same notation as `plate_ratio_bound_of_disc`. -/
theorem plate_ratio_bound {n Γ Γ₂ g S R T : ℝ} (hn : 2 ≤ n) (hg : 0 < g) (hS : 0 < S)
    (hscal : ∀ a b c : ℝ,
      0 ≤ a ^ 2 + Γ * b ^ 2 + R * c ^ 2 - 2 * g * a * b - n * a * c + (n - 2) * g * b * c)
    (hRT : R ≤ T)
    (hvec : ∀ a b c : ℝ,
      0 ≤ g * a ^ 2 + S * b ^ 2 + (Γ * S + 4 * g) * c ^ 2 - n * a * b + (n - 2) * g * a * c
        + 2 * (n - T) * b * c)
    (hritz : Γ₂ * S ≤ Γ * S + (2 * n + 4) * g) :
    Γ₂ ≤ Γ * (1 + 64 * (n + 2) / (8 * n ^ 2 + 12 * n - 1)) := by
  have hE : 0 < 8 * n ^ 2 + 12 * n - 1 := by nlinarith [sq_nonneg n]
  have h := plate_ratio_bound_of_disc (Y := (8 * n ^ 2 + 12 * n - 1) / 32) hn hg hS hscal hRT
    hvec hritz (by nlinarith) (by nlinarith) (plateTest_rational hn)
  have e : (2 * n + 4) / ((8 * n ^ 2 + 12 * n - 1) / 32)
      = 64 * (n + 2) / (8 * n ^ 2 + 12 * n - 1) := by
    rw [div_div_eq_mul_div]
    congr 1
    ring
  rw [e] at h
  exact h

/-- The rational plate bound is below the bound of Hile and Yeh, which is the root `H > 1` of
`(H - 1)³ = 512 H / (n² (n + 2))`. -/
theorem plateBound_lt_hileYeh {n H : ℝ} (hn : 2 ≤ n) (hH : 1 < H)
    (hHY : (H - 1) ^ 3 = 512 * H / (n ^ 2 * (n + 2))) :
    1 + 64 * (n + 2) / (8 * n ^ 2 + 12 * n - 1) < H := by
  have hn0 : 0 < n := by linarith
  have hE : 0 < 8 * n ^ 2 + 12 * n - 1 := by nlinarith [sq_nonneg n]
  have hk : 0 < n ^ 2 * (n + 2) := by positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, H = 1 + t := ⟨H - 1, by ring⟩
  have ht0 : 0 < t := by linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 64 * (n + 2) / (8 * n ^ 2 + 12 * n - 1) := ⟨_, rfl⟩
  have hB0 : 0 < B := by
    rw [hB]
    exact div_pos (by linarith) hE
  have hBE : B * (8 * n ^ 2 + 12 * n - 1) = 64 * (n + 2) := by
    rw [hB, div_mul_cancel₀ _ hE.ne']
  rw [← hB, ht]
  by_contra hle
  push Not at hle
  have htB : t ≤ B := by linarith
  -- the equation of Hile and Yeh
  have h1 : t ^ 3 * (n ^ 2 * (n + 2)) = 512 * (t + 1) := by
    have h := hHY
    rw [ht, eq_div_iff hk.ne'] at h
    linear_combination h
  -- the polynomial fact `B³ n² (n + 2) < 512 (B + 1)`
  have h2 : B ^ 3 * (n ^ 2 * (n + 2)) < 512 * (B + 1) := by
    obtain ⟨a, rfl⟩ : ∃ a : ℝ, n = 2 + a := ⟨n - 2, by ring⟩
    have ha : 0 ≤ a := by linarith
    have hpoly : 0 < (8 * (2 + a) ^ 2 + 12 * (2 + a) - 1) ^ 2
        * (8 * (2 + a) ^ 2 + 12 * (2 + a) - 1 + 64 * ((2 + a) + 2))
        - 512 * (2 + a) ^ 2 * ((2 + a) + 2) ^ 4 := by
      have e : (8 * (2 + a) ^ 2 + 12 * (2 + a) - 1) ^ 2
          * (8 * (2 + a) ^ 2 + 12 * (2 + a) - 1 + 64 * ((2 + a) + 2))
          - 512 * (2 + a) ^ 2 * ((2 + a) + 2) ^ 4
          = 2304 * a ^ 5 + 34496 * a ^ 4 + 201344 * a ^ 3 + 570728 * a ^ 2 + 783364 * a
            + 416487 := by
        ring
      rw [e]
      positivity
    have hE3 : 0 < (8 * (2 + a) ^ 2 + 12 * (2 + a) - 1) ^ 3 := by positivity
    have h : (8 * (2 + a) ^ 2 + 12 * (2 + a) - 1) ^ 3 * (B ^ 3 * ((2 + a) ^ 2 * ((2 + a) + 2)))
        < (8 * (2 + a) ^ 2 + 12 * (2 + a) - 1) ^ 3 * (512 * (B + 1)) := by
      have e1 : (8 * (2 + a) ^ 2 + 12 * (2 + a) - 1) ^ 3 * (B ^ 3 * ((2 + a) ^ 2 * ((2 + a) + 2)))
          = (B * (8 * (2 + a) ^ 2 + 12 * (2 + a) - 1)) ^ 3 * ((2 + a) ^ 2 * ((2 + a) + 2)) := by
        ring
      have e2 : (8 * (2 + a) ^ 2 + 12 * (2 + a) - 1) ^ 3 * (512 * (B + 1))
          = 512 * (8 * (2 + a) ^ 2 + 12 * (2 + a) - 1) ^ 2
            * (B * (8 * (2 + a) ^ 2 + 12 * (2 + a) - 1) + (8 * (2 + a) ^ 2 + 12 * (2 + a) - 1)) := by
        ring
      rw [e1, e2, hBE]
      nlinarith [hpoly]
    exact lt_of_mul_lt_mul_left h hE3.le
  have h3 : t ^ 3 * (n ^ 2 * (n + 2)) ≤ t * B ^ 2 * (n ^ 2 * (n + 2)) := by
    have hsq : t ^ 2 ≤ B ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr htB) (add_pos hB0 ht0).le]
    have h := mul_le_mul_of_nonneg_left hsq (mul_nonneg ht0.le hk.le)
    nlinarith [h]
  have h4 : 512 * (t + 1) * B ≤ t * (B ^ 3 * (n ^ 2 * (n + 2))) := by
    have h := mul_le_mul_of_nonneg_right h3 hB0.le
    have h1B : t ^ 3 * (n ^ 2 * (n + 2)) * B = 512 * (t + 1) * B := by rw [h1]
    nlinarith [h, h1B]
  have h5 : t * (B ^ 3 * (n ^ 2 * (n + 2))) < t * (512 * (B + 1)) :=
    mul_lt_mul_of_pos_left h2 ht0
  nlinarith [h4, h5]

/-! ### Dimension three -/

/-- In dimension three the buckling bound is below `1.873`. The bound of Hile and Yeh is `2.12`. -/
theorem bucklingExcess_three_lt : bucklingExcess 3 < 873 / 1000 := by
  have h30 : (2 : ℝ) * 3 * (3 + 2) = 30 := by norm_num
  have hsq : Real.sqrt 30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 30 := Real.sqrt_nonneg 30
  have hlow : (5477 : ℝ) / 1000 < Real.sqrt 30 := by
    by_contra hle
    push Not at hle
    nlinarith [mul_self_le_mul_self hpos hle, hsq]
  rw [bucklingExcess_eq (by norm_num), h30, div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [hlow]

/-- In dimension three the plate bound is `427 / 107`, which is below `3.991`. The bound of Hile
and Yeh is `4.792`. -/
theorem plateBound_three :
    (1 : ℝ) + 64 * (3 + 2) / (8 * 3 ^ 2 + 12 * 3 - 1) = 427 / 107 ∧ (427 : ℝ) / 107 < 3991 / 1000 := by
  constructor <;> norm_num

end TruthMines.Results.BucklingPlateRatio
