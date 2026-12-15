import TruthMines.LittlewoodConjecture.WeylChamberMahlerAndZeckendorfBadEntropy

/-!
# Complete Split-Pell Pencil Norm-Quartic Classification and Universal Dual Ostrowski Trailing-Zero Valuation Equivalence

This module advances the 1930 real Littlewood conjecture on `(√2, √3)`, general biquadratic surd
pairs `(√a, √b)`, and general badly approximable pairs `(α, β) ∈ Bad(ℝ)²` along two tightly coupled
structural fronts:

1. **Complete Split-Pell Pencil Stereographic Norm-Quartic Classification & Super-Liouville Escape
   for `(√a, √b)` and `(√2, √3)` (`splitPellConic_defects_eq_biquadraticNormFull`,
   `splitPellNormQuartic_ne_zero_and_one_le_abs`, `splitPellConic_gcd_dvd_discriminant`,
   `splitPellConic_projective_surjective`, `splitPellConic_super_liouville_cubic_barrier`,
   `sqrt2_sqrt3_pencil_conic_escape_of_subcubic_irrationality`)**:
   - Classifies every rational conic `C_{A:B} : A (p₁² - a q²) + B (p₂² - b q²) = 0` in the
     split-Pell pencil through any integer basepoint `(q₀, u₀, v₀)` (`q₀ ≠ 0`,
     `A = b q₀² - v₀²`, `B = u₀² - a q₀²`, `C = b u₀² - a v₀²`):
     * Constructs the quadratic stereographic parameterization
       `(splitPellConicQ, splitPellConicP1, splitPellConicP2)` and proves that both Pell defects
       collapse simultaneously to the **same `√(a b)`-free biquadratic norm binary quartic form**
       `F(s, t) = biquadraticNormFull a b (v₀ s - u₀ t, q₀ t, -q₀ s, 0)`:
       `p₁(s, t)² - a q(s, t)² = B · F(s, t)`, `p₂(s, t)² - b q(s, t)² = -A · F(s, t)`, and
       `(p₁(s, t)² - a q(s, t)²)(p₂(s, t)² - b q(s, t)²) = -A B · F(s, t)²`.
     * Proves strict integer anisotropy `|F(s, t)| ≥ 1` for all `(s, t) ≠ (0, 0)` from 4-element
       `ℚ`-linear independence of `{1, √a, √b, √(a b)}`, 100% projective rational surjectivity onto
       all integer solutions `(q, p₁, p₂)` (`q ≠ 0`) of `C_{A:B}` in coprime parameters
       `Int.gcd s t = 1` (covering both secant chords and the tangent basepoint ray), and an exact
       `3 × 3` Cramer–Bézout GCD divisibility bound `g ∣ 4 q₀³ A B C`.
     * Separates all four real linear factors `((v₀ ± q₀ √b) s - (u₀ ± q₀ √a) t)` whenever
       `(u₀, v₀) ≠ (0, 0)` to prove `|F(s, t)| ≥ δ₀ max(|s|, |t|)³ min |L_{±,±}(s, t)|`, showing
       that small primal split-Pell defects `|(p₁² - a q²)(p₂² - b q²)| < ε |q|` on any fixed conic
       `C_{A:B}` force cubic super-Liouville approximation `|r - θ_{±,±}| < K₀ √ε / r.den³` of the
       degree-4 biquadratic ratios `(u₀ ± q₀ √a) / (v₀ ± q₀ √b)`. Consequently, under any sub-cubic
       irrationality bound on `ℚ(√2, √3)`, every individual conic in the split-Pell pencil
       satisfies `|(p₁² - 2 q²)(p₂² - 3 q²)| ≥ ε₀ |q|` for large `|q|`, forcing pencil-slope escape
       across infinitely many distinct rational ratios `-(p₂² - 3 q²) / (p₁² - 2 q²)`.

2. **Universal Ostrowski Numeration Sandwich on `(ℝ \ ℚ)` and Dual Trailing-Zero Valuation
   Equivalence on `Bad(ℝ)²` (`ostrowskiDigit_spec`, `ostrowski_nearestIntDist_sandwich`,
   `dual_ostrowski_product_sandwich`, `littlewoodPair_bad_iff_dual_ostrowski_valuation`,
   `littlewoodPair_sqrt2_sqrt3_iff_dual_ostrowski_valuation`,
   `littlewoodPair_of_unbounded_cross_convergent_ostrowskiVal`,
   `cross_convergent_ostrowskiVal_bounded_of_not_littlewoodPair`)**:
   - Formalizes the canonical greedy Ostrowski numeration system (`ostrowskiDigit`,
     `ostrowskiValSeq`, `ostrowskiVal`) for any continued-fraction partial-quotient sequence
     `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`), proving exact additive reconstruction, digit caps (`c₀ < b₀`,
     `c_m ≤ b_m`), and the Markov non-carry exclusion rule (`c_{m+1} = b_{m+1} → c_m = 0`).
   - Proves via alternating convergent-remainder telescoping that for **every** irrational
     `α ∈ ℝ \ ℚ` (with zero `Bad(ℝ)` hypothesis) and **every** `q ≥ 1`, the trailing-zero valuation
     `u = ostrowskiVal α q` (lowest nonzero Ostrowski digit index) satisfies the strict universal
     two-sided sandwich
     `1 / Q_{u+3}(α) < |Q_{u+1}(α) fract(α) - P_{u+1}(α)| < ‖q α‖ < 1 / Q_u(α)`.
   - Combines the `α`-Ostrowski and `β`-Ostrowski numeration systems on the same integer `q` to
     establish the complete bidirectional combinatorial equivalence on `Bad(ℝ)²` (and explicitly on
     `(√2, √3)`):
     `LittlewoodPair α β ↔ ∀ ε > 0, ∀ N : ℕ, ∃ q ≥ max N 1,
       (q : ℝ) < ε * (gaussConvDen α (ostrowskiVal α q) : ℝ) *
         (gaussConvDen β (ostrowskiVal β q) : ℝ)`,
     together with unconditional cross-convergent trailing-zero forcing (`limsup v_β(Q_m(α)) = ∞ →
     LittlewoodPair α β` for all `α, β ∈ ℝ \ ℚ`, and uniform cross-valuation caps
     `v_β(Q_m(α)) ≤ V_*` and `v_α(Q_n(β)) ≤ V_*` for every putative counterexample).
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Split-Pell Pencil Stereographic Norm-Quartic Classification & Super-Liouville Escape -/

/-- First pencil coefficient `A = b q₀² - v₀²` determined by basepoint `(q₀, u₀, v₀)`. -/
def splitPellA (b : ℕ) (q₀ v₀ : ℤ) : ℤ :=
  (b : ℤ) * q₀ ^ 2 - v₀ ^ 2

/-- Second pencil coefficient `B = u₀² - a q₀²` determined by basepoint `(q₀, u₀, v₀)`. -/
def splitPellB (a : ℕ) (q₀ u₀ : ℤ) : ℤ :=
  u₀ ^ 2 - (a : ℤ) * q₀ ^ 2

/-- Cross determinant `C = b u₀² - a v₀² = A a + B b` of the split-Pell pencil conic. -/
def splitPellC (a b : ℕ) (u₀ v₀ : ℤ) : ℤ :=
  (b : ℤ) * u₀ ^ 2 - (a : ℤ) * v₀ ^ 2

/-- Stereographic denominator `q(s, t) = q₀ (A s² + B t²)` on the split-Pell pencil conic. -/
def splitPellConicQ (a b : ℕ) (q₀ u₀ v₀ s t : ℤ) : ℤ :=
  q₀ * (splitPellA b q₀ v₀ * s ^ 2 + splitPellB a q₀ u₀ * t ^ 2)

/-- First stereographic numerator `p₁(s, t) = -A u₀ s² - 2 B v₀ s t + B u₀ t²`. -/
def splitPellConicP1 (a b : ℕ) (q₀ u₀ v₀ s t : ℤ) : ℤ :=
  -splitPellA b q₀ v₀ * u₀ * s ^ 2 - 2 * splitPellB a q₀ u₀ * v₀ * s * t +
    splitPellB a q₀ u₀ * u₀ * t ^ 2

/-- Second stereographic numerator `p₂(s, t) = A v₀ s² - 2 A u₀ s t - B v₀ t²`. -/
def splitPellConicP2 (a b : ℕ) (q₀ u₀ v₀ s t : ℤ) : ℤ :=
  splitPellA b q₀ v₀ * v₀ * s ^ 2 - 2 * splitPellA b q₀ v₀ * u₀ * s * t -
    splitPellB a q₀ u₀ * v₀ * t ^ 2

/-- The `√(a b)`-free biquadratic norm binary quartic form
`F(s, t) = N_{ℚ(√a, √b)/ℚ}((v₀ s - u₀ t) + (q₀ t) √a - (q₀ s) √b + 0 · √(a b))`. -/
def splitPellNormQuartic (a b : ℕ) (q₀ u₀ v₀ s t : ℤ) : ℤ :=
  biquadraticNormFull a b (v₀ * s - u₀ * t, q₀ * t, -(q₀ * s), 0)

/-- `3 × 3` Sylvester–Cramer discriminant `Δ₀ = 4 q₀³ A B C` controlling common divisors of
`(q(s, t), p₁(s, t), p₂(s, t))` for coprime `(s, t)`. -/
def splitPellDisc (a b : ℕ) (q₀ u₀ v₀ : ℤ) : ℤ :=
  4 * q₀ ^ 3 * splitPellA b q₀ v₀ * splitPellB a q₀ u₀ * splitPellC a b u₀ v₀

/-- Basepoint `(q₀, u₀, v₀)` automatically lies on `A (p₁² - a q²) + B (p₂² - b q²) = 0`, and
`A a + B b = C`. -/
theorem splitPell_basepoint_on_conic (a b : ℕ) (q₀ u₀ v₀ : ℤ) :
    splitPellA b q₀ v₀ * (u₀ ^ 2 - (a : ℤ) * q₀ ^ 2) +
        splitPellB a q₀ u₀ * (v₀ ^ 2 - (b : ℤ) * q₀ ^ 2) = 0 ∧
      splitPellA b q₀ v₀ * (a : ℤ) + splitPellB a q₀ u₀ * (b : ℤ) =
        splitPellC a b u₀ v₀ := by
  dsimp [splitPellA, splitPellB, splitPellC]
  constructor <;> ring

/-- **Exact Split-Pell Pencil Norm-Quartic Factorization**:
along the stereographic parameterization `(q(s, t), p₁(s, t), p₂(s, t))`, both Pell defects
factor simultaneously through the single `√(a b)`-free biquadratic norm binary quartic form
`splitPellNormQuartic a b q₀ u₀ v₀ s t`, and their product collapses to `-A B · F(s, t)²`. -/
theorem splitPellConic_defects_eq_biquadraticNormFull (a b : ℕ) (q₀ u₀ v₀ s t : ℤ) :
    splitPellConicP1 a b q₀ u₀ v₀ s t ^ 2 - (a : ℤ) * splitPellConicQ a b q₀ u₀ v₀ s t ^ 2 =
        splitPellB a q₀ u₀ * splitPellNormQuartic a b q₀ u₀ v₀ s t ∧
      splitPellConicP2 a b q₀ u₀ v₀ s t ^ 2 - (b : ℤ) * splitPellConicQ a b q₀ u₀ v₀ s t ^ 2 =
        -splitPellA b q₀ v₀ * splitPellNormQuartic a b q₀ u₀ v₀ s t ∧
      (splitPellConicP1 a b q₀ u₀ v₀ s t ^ 2 - (a : ℤ) * splitPellConicQ a b q₀ u₀ v₀ s t ^ 2) *
          (splitPellConicP2 a b q₀ u₀ v₀ s t ^ 2 - (b : ℤ) * splitPellConicQ a b q₀ u₀ v₀ s t ^ 2) =
        -(splitPellA b q₀ v₀ * splitPellB a q₀ u₀) *
          splitPellNormQuartic a b q₀ u₀ v₀ s t ^ 2 ∧
      splitPellA b q₀ v₀ *
          (splitPellConicP1 a b q₀ u₀ v₀ s t ^ 2 - (a : ℤ) * splitPellConicQ a b q₀ u₀ v₀ s t ^ 2) +
        splitPellB a q₀ u₀ *
          (splitPellConicP2 a b q₀ u₀ v₀ s t ^ 2 - (b : ℤ) * splitPellConicQ a b q₀ u₀ v₀ s t ^ 2) =
        0 := by
  have h1 :
      splitPellConicP1 a b q₀ u₀ v₀ s t ^ 2 - (a : ℤ) * splitPellConicQ a b q₀ u₀ v₀ s t ^ 2 =
        splitPellB a q₀ u₀ * splitPellNormQuartic a b q₀ u₀ v₀ s t := by
    dsimp [splitPellConicP1, splitPellConicQ, splitPellNormQuartic,
      splitPellA, splitPellB, biquadraticNormFull]
    ring
  have h2 :
      splitPellConicP2 a b q₀ u₀ v₀ s t ^ 2 - (b : ℤ) * splitPellConicQ a b q₀ u₀ v₀ s t ^ 2 =
        -splitPellA b q₀ v₀ * splitPellNormQuartic a b q₀ u₀ v₀ s t := by
    dsimp [splitPellConicP2, splitPellConicQ, splitPellNormQuartic,
      splitPellA, splitPellB, biquadraticNormFull]
    ring
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1, h2]; ring
  · rw [h1, h2]; ring

/-- Signed Klein-four real linear factor
`L(s₁, s₂; s, t) = (v₀ + s₂ q₀ √b) s - (u₀ + s₁ q₀ √a) t` of `splitPellNormQuartic`. -/
noncomputable def splitPellLinearForm (a b : ℕ) (q₀ u₀ v₀ : ℤ) (s₁ s₂ : ℝ) (s t : ℤ) : ℝ :=
  ((v₀ : ℝ) + s₂ * (q₀ : ℝ) * Real.sqrt (b : ℝ)) * (s : ℝ) -
    ((u₀ : ℝ) + s₁ * (q₀ : ℝ) * Real.sqrt (a : ℝ)) * (t : ℝ)

/-- **Four-Factor Real Linear Factorization of `splitPellNormQuartic`**:
`(splitPellNormQuartic a b q₀ u₀ v₀ s t : ℝ)` is the product of the four real linear forms
`splitPellLinearForm a b q₀ u₀ v₀ (±1) (±1) s t`. -/
theorem splitPellNormQuartic_real_factorization (a b : ℕ) (q₀ u₀ v₀ s t : ℤ) :
    (splitPellNormQuartic a b q₀ u₀ v₀ s t : ℝ) =
      splitPellLinearForm a b q₀ u₀ v₀ 1 1 s t *
        splitPellLinearForm a b q₀ u₀ v₀ 1 (-1) s t *
        splitPellLinearForm a b q₀ u₀ v₀ (-1) 1 s t *
        splitPellLinearForm a b q₀ u₀ v₀ (-1) (-1) s t := by
  have h := biquadraticNormFull_heron_error_eq a b (v₀ * s - u₀ * t, q₀ * t, -(q₀ * s), 0)
  dsimp [splitPellNormQuartic]
  rw [h.2.2.2.2, ← h.1, ← h.2.1, ← h.2.2.1, ← h.2.2.2.1]
  dsimp [biquadraticEmbed, splitPellLinearForm]
  push_cast
  ring

private lemma splitPellLinearForm_ne_zero {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {q₀ : ℤ} (hq₀ : q₀ ≠ 0) (u₀ v₀ : ℤ) {e₁ e₂ : ℤ}
    (he₁ : e₁ = 1 ∨ e₁ = -1) (he₂ : e₂ = 1 ∨ e₂ = -1)
    {s t : ℤ} (hst : s ≠ 0 ∨ t ≠ 0) :
    splitPellLinearForm a b q₀ u₀ v₀ (e₁ : ℝ) (e₂ : ℝ) s t ≠ 0 := by
  intro hzero
  have hrel :
      (((v₀ * s - u₀ * t : ℤ) : ℚ) : ℝ) +
        (((-e₁ * q₀ * t : ℤ) : ℚ) : ℝ) * Real.sqrt (a : ℝ) +
        (((e₂ * q₀ * s : ℤ) : ℚ) : ℝ) * Real.sqrt (b : ℝ) +
        ((0 : ℚ) : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) = 0 := by
    dsimp [splitPellLinearForm] at hzero
    push_cast
    linarith
  obtain ⟨_, h1, h2, _⟩ := biquadratic_four_rat_linear_independent ha hb hab _ _ _ 0 hrel
  have ht0 : -e₁ * q₀ * t = 0 := by exact_mod_cast h1
  have hs0 : e₂ * q₀ * s = 0 := by exact_mod_cast h2
  have he₁_ne : e₁ ≠ 0 := by rcases he₁ with rfl | rfl <;> decide
  have he₂_ne : e₂ ≠ 0 := by rcases he₂ with rfl | rfl <;> decide
  have hs : s = 0 :=
    (mul_eq_zero.mp hs0).resolve_left (mul_ne_zero he₂_ne hq₀)
  have ht : t = 0 :=
    (mul_eq_zero.mp ht0).resolve_left (mul_ne_zero (neg_ne_zero.mpr he₁_ne) hq₀)
  rcases hst with hne | hne
  · exact hne hs
  · exact hne ht

/-- **Strict Integer Anisotropy of `splitPellNormQuartic`**:
for every biquadratic pair `(√a, √b)` (`¬ IsSquare a`, `¬ IsSquare b`, `¬ IsSquare (a * b)`),
`q₀ ≠ 0`, and `(s, t) ≠ (0, 0)`, `splitPellNormQuartic a b q₀ u₀ v₀ s t ≠ 0` and
`1 ≤ |splitPellNormQuartic a b q₀ u₀ v₀ s t|`. -/
theorem splitPellNormQuartic_ne_zero_and_one_le_abs {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {q₀ : ℤ} (hq₀ : q₀ ≠ 0) (u₀ v₀ : ℤ) {s t : ℤ} (hst : s ≠ 0 ∨ t ≠ 0) :
    splitPellNormQuartic a b q₀ u₀ v₀ s t ≠ 0 ∧
      1 ≤ |splitPellNormQuartic a b q₀ u₀ v₀ s t| := by
  have hne_real : (splitPellNormQuartic a b q₀ u₀ v₀ s t : ℝ) ≠ 0 := by
    rw [splitPellNormQuartic_real_factorization]
    have h11 := splitPellLinearForm_ne_zero ha hb hab hq₀ u₀ v₀
      (e₁ := 1) (e₂ := 1) (Or.inl rfl) (Or.inl rfl) hst
    have h1m := splitPellLinearForm_ne_zero ha hb hab hq₀ u₀ v₀
      (e₁ := 1) (e₂ := -1) (Or.inl rfl) (Or.inr rfl) hst
    have hm1 := splitPellLinearForm_ne_zero ha hb hab hq₀ u₀ v₀
      (e₁ := -1) (e₂ := 1) (Or.inr rfl) (Or.inl rfl) hst
    have hmm := splitPellLinearForm_ne_zero ha hb hab hq₀ u₀ v₀
      (e₁ := -1) (e₂ := -1) (Or.inr rfl) (Or.inr rfl) hst
    push_cast at h11 h1m hm1 hmm
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h11 h1m) hm1) hmm
  have hne : splitPellNormQuartic a b q₀ u₀ v₀ s t ≠ 0 := fun h0 =>
    hne_real (by exact_mod_cast h0)
  refine ⟨hne, ?_⟩
  have hpos : 0 < |splitPellNormQuartic a b q₀ u₀ v₀ s t| := abs_pos.mpr hne
  omega

private lemma splitPellC_ne_zero_of_ne {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    splitPellC a b x y ≠ 0 := by
  intro hC
  have ha_sq : (Real.sqrt (a : ℝ)) ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
  have hb_sq : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
  have hb_ne0 : (b : ℤ) ≠ 0 := by
    have : b ≠ 0 := fun h0 => hb ⟨0, by omega⟩
    exact_mod_cast this
  let bx : ℤ := (b : ℤ) * x
  have hCr : (b : ℝ) * (x : ℝ) ^ 2 - (a : ℝ) * (y : ℝ) ^ 2 = 0 := by
    have h0 : ((splitPellC a b x y : ℤ) : ℝ) = 0 := by exact_mod_cast hC
    dsimp [splitPellC] at h0; push_cast at h0; exact h0
  have hbx : (bx : ℝ) = (b : ℝ) * (x : ℝ) := by dsimp [bx]; push_cast; rfl
  have hfac : ((bx : ℝ) - (y : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) *
      ((bx : ℝ) + (y : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) = 0 := by
    calc ((bx : ℝ) - (y : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) *
            ((bx : ℝ) + (y : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ))
        = (bx : ℝ) ^ 2 - (y : ℝ) ^ 2 * (Real.sqrt (a : ℝ)) ^ 2 * (Real.sqrt (b : ℝ)) ^ 2 := by
          ring
      _ = (b : ℝ) * ((b : ℝ) * (x : ℝ) ^ 2 - (a : ℝ) * (y : ℝ) ^ 2) := by
          rw [hbx, ha_sq, hb_sq]; ring
      _ = 0 := by rw [hCr, mul_zero]
  have hxy0 : x = 0 ∧ y = 0 := by
    rcases mul_eq_zero.mp hfac with hm | hp
    · obtain ⟨h0, _, _, h3⟩ := biquadratic_four_rat_linear_independent ha hb hab
        (bx : ℚ) 0 0 (-y : ℚ) (by push_cast; linarith)
      have hbx0 : (b : ℤ) * x = 0 := by exact_mod_cast h0
      exact ⟨(mul_eq_zero.mp hbx0).resolve_left hb_ne0,
        neg_eq_zero.mp (by exact_mod_cast h3)⟩
    · obtain ⟨h0, _, _, h3⟩ := biquadratic_four_rat_linear_independent ha hb hab
        (bx : ℚ) 0 0 (y : ℚ) (by push_cast; linarith)
      have hbx0 : (b : ℤ) * x = 0 := by exact_mod_cast h0
      exact ⟨(mul_eq_zero.mp hbx0).resolve_left hb_ne0, by exact_mod_cast h3⟩
  rcases hxy with hx | hy
  · exact hx hxy0.1
  · exact hy hxy0.2

/-- Non-vanishing of the pencil coefficients `A, B, C` whenever `q₀ ≠ 0` and `(u₀, v₀) ≠ (0, 0)`. -/
theorem splitPell_coeffs_ne_zero {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {q₀ : ℤ} (hq₀ : q₀ ≠ 0) (u₀ v₀ : ℤ) :
    splitPellA b q₀ v₀ ≠ 0 ∧ splitPellB a q₀ u₀ ≠ 0 ∧
      ((u₀ ≠ 0 ∨ v₀ ≠ 0) → splitPellC a b u₀ v₀ ≠ 0) := by
  have ha_sq : (Real.sqrt (a : ℝ)) ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
  have hb_sq : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
  refine ⟨?_, ?_, fun huv => splitPellC_ne_zero_of_ne ha hb hab huv⟩
  · intro hA
    have hfac : ((v₀ : ℝ) - (q₀ : ℝ) * Real.sqrt (b : ℝ)) *
        ((v₀ : ℝ) + (q₀ : ℝ) * Real.sqrt (b : ℝ)) = 0 := by
      have hAr : ((splitPellA b q₀ v₀ : ℤ) : ℝ) = 0 := by exact_mod_cast hA
      dsimp [splitPellA] at hAr; push_cast at hAr
      calc ((v₀ : ℝ) - (q₀ : ℝ) * Real.sqrt (b : ℝ)) *
              ((v₀ : ℝ) + (q₀ : ℝ) * Real.sqrt (b : ℝ))
          = (v₀ : ℝ) ^ 2 - (Real.sqrt (b : ℝ)) ^ 2 * (q₀ : ℝ) ^ 2 := by ring
        _ = 0 := by rw [hb_sq]; linarith
    rcases mul_eq_zero.mp hfac with hm | hp
    · obtain ⟨_, _, hq, _⟩ := biquadratic_four_rat_linear_independent ha hb hab
        (v₀ : ℚ) 0 (-q₀ : ℚ) 0 (by push_cast; linarith)
      exact hq₀ (neg_eq_zero.mp (by exact_mod_cast hq))
    · obtain ⟨_, _, hq, _⟩ := biquadratic_four_rat_linear_independent ha hb hab
        (v₀ : ℚ) 0 (q₀ : ℚ) 0 (by push_cast; linarith)
      exact hq₀ (by exact_mod_cast hq)
  · intro hB
    have hfac : ((u₀ : ℝ) - (q₀ : ℝ) * Real.sqrt (a : ℝ)) *
        ((u₀ : ℝ) + (q₀ : ℝ) * Real.sqrt (a : ℝ)) = 0 := by
      have hBr : ((splitPellB a q₀ u₀ : ℤ) : ℝ) = 0 := by exact_mod_cast hB
      dsimp [splitPellB] at hBr; push_cast at hBr
      calc ((u₀ : ℝ) - (q₀ : ℝ) * Real.sqrt (a : ℝ)) *
              ((u₀ : ℝ) + (q₀ : ℝ) * Real.sqrt (a : ℝ))
          = (u₀ : ℝ) ^ 2 - (Real.sqrt (a : ℝ)) ^ 2 * (q₀ : ℝ) ^ 2 := by ring
        _ = 0 := by rw [ha_sq]; linarith
    rcases mul_eq_zero.mp hfac with hm | hp
    · obtain ⟨_, hq, _, _⟩ := biquadratic_four_rat_linear_independent ha hb hab
        (u₀ : ℚ) (-q₀ : ℚ) 0 0 (by push_cast; linarith)
      exact hq₀ (neg_eq_zero.mp (by exact_mod_cast hq))
    · obtain ⟨_, hq, _, _⟩ := biquadratic_four_rat_linear_independent ha hb hab
        (u₀ : ℚ) (q₀ : ℚ) 0 0 (by push_cast; linarith)
      exact hq₀ (by exact_mod_cast hq)

private lemma int_bezout_eq_one {s t : ℤ} (hcop : Int.gcd s t = 1) :
    s * Int.gcdA s t + t * Int.gcdB s t = 1 := by
  have h := Int.gcd_eq_gcd_ab s t
  rw [hcop] at h
  exact_mod_cast h.symm

/-- **Exact `3 × 3` Cramer–Bézout GCD Divisibility Bound on Split-Pell Pencil Conics**:
for every coprime integer pair `(s, t)` (`Int.gcd s t = 1`), every common divisor `g` of
`splitPellConicQ`, `splitPellConicP1`, and `splitPellConicP2` divides the basepoint discriminant
`splitPellDisc a b q₀ u₀ v₀ = 4 q₀³ A B C`. -/
theorem splitPellConic_gcd_dvd_discriminant (a b : ℕ) (q₀ u₀ v₀ : ℤ)
    {s t g : ℤ} (hcop : Int.gcd s t = 1)
    (hgQ : g ∣ splitPellConicQ a b q₀ u₀ v₀ s t)
    (hgP1 : g ∣ splitPellConicP1 a b q₀ u₀ v₀ s t)
    (hgP2 : g ∣ splitPellConicP2 a b q₀ u₀ v₀ s t) :
    g ∣ splitPellDisc a b q₀ u₀ v₀ := by
  let A := splitPellA b q₀ v₀
  let B := splitPellB a q₀ u₀
  let C := splitPellC a b u₀ v₀
  have hcramer_s :
      (2 * q₀ ^ 2 * B * C) * splitPellConicQ a b q₀ u₀ v₀ s t +
        (-2 * q₀ * u₀ * A * B) * splitPellConicP1 a b q₀ u₀ v₀ s t +
        (2 * q₀ * v₀ * B ^ 2) * splitPellConicP2 a b q₀ u₀ v₀ s t =
      splitPellDisc a b q₀ u₀ v₀ * s ^ 2 := by
    dsimp [A, B, C, splitPellConicQ, splitPellConicP1, splitPellConicP2,
      splitPellDisc, splitPellA, splitPellB, splitPellC]
    ring
  have hcramer_t :
      (2 * q₀ ^ 2 * A * C) * splitPellConicQ a b q₀ u₀ v₀ s t +
        (2 * q₀ * u₀ * A ^ 2) * splitPellConicP1 a b q₀ u₀ v₀ s t +
        (-2 * q₀ * v₀ * A * B) * splitPellConicP2 a b q₀ u₀ v₀ s t =
      splitPellDisc a b q₀ u₀ v₀ * t ^ 2 := by
    dsimp [A, B, C, splitPellConicQ, splitPellConicP1, splitPellConicP2,
      splitPellDisc, splitPellA, splitPellB, splitPellC]
    ring
  have hdvd_s2 : g ∣ splitPellDisc a b q₀ u₀ v₀ * s ^ 2 := by
    rw [← hcramer_s]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hgQ _) (dvd_mul_of_dvd_right hgP1 _))
      (dvd_mul_of_dvd_right hgP2 _)
  have hdvd_t2 : g ∣ splitPellDisc a b q₀ u₀ v₀ * t ^ 2 := by
    rw [← hcramer_t]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hgQ _) (dvd_mul_of_dvd_right hgP1 _))
      (dvd_mul_of_dvd_right hgP2 _)
  have hbez := int_bezout_eq_one hcop
  let x := Int.gcdA s t
  let y := Int.gcdB s t
  have hcube :
      splitPellDisc a b q₀ u₀ v₀ =
        (s * x ^ 3 + 3 * t * x ^ 2 * y) * (splitPellDisc a b q₀ u₀ v₀ * s ^ 2) +
          (3 * s * x * y ^ 2 + t * y ^ 3) * (splitPellDisc a b q₀ u₀ v₀ * t ^ 2) := by
    calc splitPellDisc a b q₀ u₀ v₀
        = splitPellDisc a b q₀ u₀ v₀ * (s * x + t * y) ^ 3 := by
            dsimp [x, y]; rw [hbez]; ring
      _ = (s * x ^ 3 + 3 * t * x ^ 2 * y) * (splitPellDisc a b q₀ u₀ v₀ * s ^ 2) +
            (3 * s * x * y ^ 2 + t * y ^ 3) * (splitPellDisc a b q₀ u₀ v₀ * t ^ 2) := by
            ring
  rw [hcube]
  exact dvd_add (dvd_mul_of_dvd_right hdvd_s2 _) (dvd_mul_of_dvd_right hdvd_t2 _)

private lemma int_coprime_reduce {s₀ t₀ : ℤ} (hne : s₀ ≠ 0 ∨ t₀ ≠ 0) :
    ∃ s t d : ℤ, d ≠ 0 ∧ s₀ = d * s ∧ t₀ = d * t ∧
      Int.gcd s t = 1 ∧ (s ≠ 0 ∨ t ≠ 0) := by
  have hg_ne0 : Int.gcd s₀ t₀ ≠ 0 := by
    intro hg0
    have h0 := Int.gcd_eq_zero_iff.mp hg0
    rcases hne with hs | ht
    · exact hs h0.1
    · exact ht h0.2
  have hd_ne : ((Int.gcd s₀ t₀ : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg_ne0
  rcases Int.gcd_dvd_left s₀ t₀ with ⟨s, hs_eq⟩
  rcases Int.gcd_dvd_right s₀ t₀ with ⟨t, ht_eq⟩
  have hst_ne : s ≠ 0 ∨ t ≠ 0 := by
    rcases hne with hs0 | ht0
    · exact Or.inl (fun hs => hs0 (by rw [hs_eq, hs, mul_zero]))
    · exact Or.inr (fun ht => ht0 (by rw [ht_eq, ht, mul_zero]))
  have hcop : Int.gcd s t = 1 := by
    have hmul : Int.gcd (((Int.gcd s₀ t₀ : ℕ) : ℤ) * s) (((Int.gcd s₀ t₀ : ℕ) : ℤ) * t) =
        Int.gcd s₀ t₀ * Int.gcd s t := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast]
    rw [← hs_eq, ← ht_eq] at hmul
    have h1 : Int.gcd s₀ t₀ * 1 = Int.gcd s₀ t₀ * Int.gcd s t := by omega
    exact (Nat.mul_right_inj hg_ne0).mp h1.symm
  exact ⟨s, t, (Int.gcd s₀ t₀ : ℤ), hd_ne, hs_eq, ht_eq, hcop, hst_ne⟩

private lemma splitPellConic_homog (a b : ℕ) (q₀ u₀ v₀ d s t : ℤ) :
    splitPellConicQ a b q₀ u₀ v₀ (d * s) (d * t) =
        d ^ 2 * splitPellConicQ a b q₀ u₀ v₀ s t ∧
      splitPellConicP1 a b q₀ u₀ v₀ (d * s) (d * t) =
        d ^ 2 * splitPellConicP1 a b q₀ u₀ v₀ s t ∧
      splitPellConicP2 a b q₀ u₀ v₀ (d * s) (d * t) =
        d ^ 2 * splitPellConicP2 a b q₀ u₀ v₀ s t := by
  dsimp [splitPellConicQ, splitPellConicP1, splitPellConicP2]
  refine ⟨by ring, by ring, by ring⟩

/-- **100% Projective Rational Surjectivity onto Every Split-Pell Pencil Conic**:
for every biquadratic pair `(√a, √b)`, every basepoint `(q₀, u₀, v₀)` with `q₀ ≠ 0`, and every
integer solution `(q, p₁, p₂)` (`q ≠ 0`) of `A (p₁² - a q²) + B (p₂² - b q²) = 0`, there exist
coprime integers `(s, t)` (`Int.gcd s t = 1`, `s ≠ 0 ∨ t ≠ 0`) and nonzero scalars `κ₁, κ₂ ≠ 0`
such that `κ₁ · (Q(s, t), P₁(s, t), P₂(s, t)) = κ₂ · (q, p₁, p₂)`. -/
theorem splitPellConic_projective_surjective {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {q₀ u₀ v₀ : ℤ} (hq₀ : q₀ ≠ 0)
    {q p₁ p₂ : ℤ} (hq : q ≠ 0)
    (hconic : splitPellA b q₀ v₀ * (p₁ ^ 2 - (a : ℤ) * q ^ 2) +
      splitPellB a q₀ u₀ * (p₂ ^ 2 - (b : ℤ) * q ^ 2) = 0) :
    ∃ s t κ₁ κ₂ : ℤ,
      Int.gcd s t = 1 ∧ (s ≠ 0 ∨ t ≠ 0) ∧ κ₁ ≠ 0 ∧ κ₂ ≠ 0 ∧
      κ₁ * splitPellConicQ a b q₀ u₀ v₀ s t = κ₂ * q ∧
      κ₁ * splitPellConicP1 a b q₀ u₀ v₀ s t = κ₂ * p₁ ∧
      κ₁ * splitPellConicP2 a b q₀ u₀ v₀ s t = κ₂ * p₂ := by
  obtain ⟨hA_ne, hB_ne, hC_imp⟩ := splitPell_coeffs_ne_zero ha hb hab hq₀ u₀ v₀
  let A := splitPellA b q₀ v₀
  let B := splitPellB a q₀ u₀
  let C := splitPellC a b u₀ v₀
  by_cases hsec : q₀ * p₁ - u₀ * q ≠ 0 ∨ q₀ * p₂ - v₀ * q ≠ 0
  · let s₀ := q₀ * p₁ - u₀ * q
    let t₀ := q₀ * p₂ - v₀ * q
    let κ := -2 * q₀ ^ 2 * (A * u₀ * p₁ + B * v₀ * p₂ - C * q₀ * q)
    have hQ0 : splitPellConicQ a b q₀ u₀ v₀ s₀ t₀ = κ * q := by
      have hid : splitPellConicQ a b q₀ u₀ v₀ s₀ t₀ -
          q₀ ^ 3 * (A * (p₁ ^ 2 - (a : ℤ) * q ^ 2) + B * (p₂ ^ 2 - (b : ℤ) * q ^ 2)) =
          κ * q := by
        dsimp [s₀, t₀, κ, A, B, C, splitPellConicQ, splitPellA, splitPellB, splitPellC]; ring
      dsimp [A, B] at hid; rw [hconic] at hid; linarith
    have hP10 : splitPellConicP1 a b q₀ u₀ v₀ s₀ t₀ = κ * p₁ := by
      have hid : splitPellConicP1 a b q₀ u₀ v₀ s₀ t₀ -
          q₀ ^ 2 * u₀ * (A * (p₁ ^ 2 - (a : ℤ) * q ^ 2) + B * (p₂ ^ 2 - (b : ℤ) * q ^ 2)) =
          κ * p₁ := by
        dsimp [s₀, t₀, κ, A, B, C, splitPellConicP1, splitPellA, splitPellB, splitPellC]; ring
      dsimp [A, B] at hid; rw [hconic] at hid; linarith
    have hP20 : splitPellConicP2 a b q₀ u₀ v₀ s₀ t₀ = κ * p₂ := by
      have hid : splitPellConicP2 a b q₀ u₀ v₀ s₀ t₀ -
          q₀ ^ 2 * v₀ * (A * (p₁ ^ 2 - (a : ℤ) * q ^ 2) + B * (p₂ ^ 2 - (b : ℤ) * q ^ 2)) =
          κ * p₂ := by
        dsimp [s₀, t₀, κ, A, B, C, splitPellConicP2, splitPellA, splitPellB, splitPellC]; ring
      dsimp [A, B] at hid; rw [hconic] at hid; linarith
    have hκ_ne : κ ≠ 0 := by
      intro hκ0
      have hlin : A * u₀ * p₁ + B * v₀ * p₂ = C * q₀ * q := by
        have h2q : -2 * q₀ ^ 2 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero 2 hq₀)
        have := (mul_eq_zero.mp hκ0).resolve_left h2q
        linarith
      have hlag :
          (A * u₀ * p₁ + B * v₀ * p₂) ^ 2 -
            (C * q₀ ^ 2) * (C * q ^ 2 + (A * (p₁ ^ 2 - (a : ℤ) * q ^ 2) +
              B * (p₂ ^ 2 - (b : ℤ) * q ^ 2))) =
          -(A * B) * (u₀ * p₂ - v₀ * p₁) ^ 2 := by
        dsimp [A, B, C, splitPellA, splitPellB, splitPellC]; ring
      dsimp [A, B] at hlag
      rw [hconic, hlin] at hlag
      have hcross0 : (u₀ * p₂ - v₀ * p₁) ^ 2 = 0 := by
        have hAB : -(splitPellA b q₀ v₀ * splitPellB a q₀ u₀) ≠ 0 :=
          neg_ne_zero.mpr (mul_ne_zero hA_ne hB_ne)
        have h0 : -(splitPellA b q₀ v₀ * splitPellB a q₀ u₀) * (u₀ * p₂ - v₀ * p₁) ^ 2 = 0 := by
          dsimp [C] at hlag hlin; linarith
        exact (mul_eq_zero.mp h0).resolve_left hAB
      have hcross : u₀ * p₂ = v₀ * p₁ := sub_eq_zero.mp (sq_eq_zero_iff.mp hcross0)
      by_cases huv : u₀ ≠ 0 ∨ v₀ ≠ 0
      · have hC_ne : C ≠ 0 := hC_imp huv
        have hCu : C * q₀ ^ 2 = A * u₀ ^ 2 + B * v₀ ^ 2 := by
          dsimp [A, B, C, splitPellA, splitPellB, splitPellC]; ring
        have hs0_zero : (C * q₀) * s₀ = 0 := by
          calc (C * q₀) * s₀
              = (C * q₀ ^ 2) * p₁ - u₀ * (C * q₀ * q) := by dsimp [s₀]; ring
            _ = (A * u₀ ^ 2 + B * v₀ ^ 2) * p₁ - u₀ * (A * u₀ * p₁ + B * v₀ * p₂) := by
                rw [hCu, ← hlin]
            _ = -B * v₀ * (u₀ * p₂ - v₀ * p₁) := by ring
            _ = 0 := by rw [hcross]; ring
        have ht0_zero : (C * q₀) * t₀ = 0 := by
          calc (C * q₀) * t₀
              = (C * q₀ ^ 2) * p₂ - v₀ * (C * q₀ * q) := by dsimp [t₀]; ring
            _ = (A * u₀ ^ 2 + B * v₀ ^ 2) * p₂ - v₀ * (A * u₀ * p₁ + B * v₀ * p₂) := by
                rw [hCu, ← hlin]
            _ = A * u₀ * (u₀ * p₂ - v₀ * p₁) := by ring
            _ = 0 := by rw [hcross]; ring
        have hCq_ne : C * q₀ ≠ 0 := mul_ne_zero hC_ne hq₀
        rcases hsec with hne | hne
        · exact hne ((mul_eq_zero.mp hs0_zero).resolve_left hCq_ne)
        · exact hne ((mul_eq_zero.mp ht0_zero).resolve_left hCq_ne)
      · push Not at huv
        rcases huv with ⟨hu0, hv0⟩
        have hconic0 : splitPellC a b p₁ p₂ = 0 := by
          have : q₀ ^ 2 * splitPellC a b p₁ p₂ =
              splitPellA b q₀ 0 * (p₁ ^ 2 - (a : ℤ) * q ^ 2) +
                splitPellB a q₀ 0 * (p₂ ^ 2 - (b : ℤ) * q ^ 2) := by
            dsimp [splitPellA, splitPellB, splitPellC]; ring
          rw [hu0, hv0] at hconic
          rw [hconic] at this
          exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hq₀)
        have hp12_ne : p₁ ≠ 0 ∨ p₂ ≠ 0 := by
          rcases hsec with hs | ht
          · rw [hu0] at hs; exact Or.inl (fun hp => hs (by rw [hp]; ring))
          · rw [hv0] at ht; exact Or.inr (fun hp => ht (by rw [hp]; ring))
        exact splitPellC_ne_zero_of_ne ha hb hab hp12_ne hconic0
    obtain ⟨s, t, d, hd_ne, hs_eq, ht_eq, hcop, hst_ne⟩ := int_coprime_reduce hsec
    obtain ⟨hhQ, hhP1, hhP2⟩ := splitPellConic_homog a b q₀ u₀ v₀ d s t
    refine ⟨s, t, d ^ 2, κ, hcop, hst_ne, pow_ne_zero 2 hd_ne, hκ_ne, ?_, ?_, ?_⟩
    · rw [← hhQ, ← hs_eq, ← ht_eq, hQ0]
    · rw [← hhP1, ← hs_eq, ← ht_eq, hP10]
    · rw [← hhP2, ← hs_eq, ← ht_eq, hP20]
  · push Not at hsec
    rcases hsec with ⟨hs0_eq, ht0_eq⟩
    have hp1_eq : q₀ * p₁ = u₀ * q := sub_eq_zero.mp hs0_eq
    have hp2_eq : q₀ * p₂ = v₀ * q := sub_eq_zero.mp ht0_eq
    by_cases huv : u₀ ≠ 0 ∨ v₀ ≠ 0
    · have hC_ne : C ≠ 0 := hC_imp huv
      let s₀ := B * v₀
      let t₀ := -A * u₀
      have hst0_ne : s₀ ≠ 0 ∨ t₀ ≠ 0 := by
        rcases huv with hu | hv
        · exact Or.inr (mul_ne_zero (neg_ne_zero.mpr hA_ne) hu)
        · exact Or.inl (mul_ne_zero hB_ne hv)
      obtain ⟨s, t, d, hd_ne, hs_eq, ht_eq, hcop, hst_ne⟩ := int_coprime_reduce hst0_ne
      obtain ⟨hhQ, hhP1, hhP2⟩ := splitPellConic_homog a b q₀ u₀ v₀ d s t
      have htanQ : splitPellConicQ a b q₀ u₀ v₀ s₀ t₀ = (A * B * C * q₀ ^ 2) * q₀ := by
        dsimp [s₀, t₀, A, B, C, splitPellConicQ, splitPellA, splitPellB, splitPellC]; ring
      have htanP1 : splitPellConicP1 a b q₀ u₀ v₀ s₀ t₀ = (A * B * C * q₀ ^ 2) * u₀ := by
        dsimp [s₀, t₀, A, B, C, splitPellConicP1, splitPellA, splitPellB, splitPellC]; ring
      have htanP2 : splitPellConicP2 a b q₀ u₀ v₀ s₀ t₀ = (A * B * C * q₀ ^ 2) * v₀ := by
        dsimp [s₀, t₀, A, B, C, splitPellConicP2, splitPellA, splitPellB, splitPellC]; ring
      let κ₁ := q * d ^ 2
      let κ₂ := A * B * C * q₀ ^ 3
      have hκ₁_ne : κ₁ ≠ 0 := mul_ne_zero hq (pow_ne_zero 2 hd_ne)
      have hκ₂_ne : κ₂ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hA_ne hB_ne) hC_ne) (pow_ne_zero 3 hq₀)
      refine ⟨s, t, κ₁, κ₂, hcop, hst_ne, hκ₁_ne, hκ₂_ne, ?_, ?_, ?_⟩
      · calc κ₁ * splitPellConicQ a b q₀ u₀ v₀ s t
            = q * splitPellConicQ a b q₀ u₀ v₀ (d * s) (d * t) := by dsimp [κ₁]; rw [hhQ]; ring
          _ = q * ((A * B * C * q₀ ^ 2) * q₀) := by rw [← hs_eq, ← ht_eq, htanQ]
          _ = κ₂ * q := by dsimp [κ₂]; ring
      · calc κ₁ * splitPellConicP1 a b q₀ u₀ v₀ s t
            = q * splitPellConicP1 a b q₀ u₀ v₀ (d * s) (d * t) := by dsimp [κ₁]; rw [hhP1]; ring
          _ = (A * B * C * q₀ ^ 2) * (u₀ * q) := by rw [← hs_eq, ← ht_eq, htanP1]; ring
          _ = (A * B * C * q₀ ^ 2) * (q₀ * p₁) := by rw [← hp1_eq]
          _ = κ₂ * p₁ := by dsimp [κ₂]; ring
      · calc κ₁ * splitPellConicP2 a b q₀ u₀ v₀ s t
            = q * splitPellConicP2 a b q₀ u₀ v₀ (d * s) (d * t) := by dsimp [κ₁]; rw [hhP2]; ring
          _ = (A * B * C * q₀ ^ 2) * (v₀ * q) := by rw [← hs_eq, ← ht_eq, htanP2]; ring
          _ = (A * B * C * q₀ ^ 2) * (q₀ * p₂) := by rw [← hp2_eq]
          _ = κ₂ * p₂ := by dsimp [κ₂]; ring
    · push Not at huv
      rcases huv with ⟨hu0, hv0⟩
      rw [hu0, zero_mul] at hp1_eq
      rw [hv0, zero_mul] at hp2_eq
      have hp1 : p₁ = 0 := (mul_eq_zero.mp hp1_eq).resolve_left hq₀
      have hp2 : p₂ = 0 := (mul_eq_zero.mp hp2_eq).resolve_left hq₀
      refine ⟨1, 0, q, q₀ * A, by decide, Or.inl (by decide), hq, mul_ne_zero hq₀ hA_ne, ?_, ?_, ?_⟩
      · dsimp [A, splitPellConicQ]; ring
      · rw [hp1, hu0, hv0]; dsimp [splitPellConicP1]; ring
      · rw [hp2, hu0, hv0]; dsimp [splitPellConicP2]; ring

/-- Exact real root `θ(s₁, s₂) = (u₀ + s₁ q₀ √a) / (v₀ + s₂ q₀ √b)` of the Klein-four linear form
`splitPellLinearForm a b q₀ u₀ v₀ s₁ s₂`. -/
noncomputable def splitPellRoot (a b : ℕ) (q₀ u₀ v₀ : ℤ) (s₁ s₂ : ℝ) : ℝ :=
  ((u₀ : ℝ) + s₁ * (q₀ : ℝ) * Real.sqrt (a : ℝ)) /
    ((v₀ : ℝ) + s₂ * (q₀ : ℝ) * Real.sqrt (b : ℝ))

private lemma splitPell_denom_ne_zero {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {q₀ : ℤ} (hq₀ : q₀ ≠ 0) (u₀ v₀ : ℤ) {e₂ : ℤ} (he₂ : e₂ = 1 ∨ e₂ = -1) :
    (v₀ : ℝ) + (e₂ : ℝ) * (q₀ : ℝ) * Real.sqrt (b : ℝ) ≠ 0 := by
  have h := splitPellLinearForm_ne_zero ha hb hab hq₀ u₀ v₀
    (e₁ := 1) (e₂ := e₂) (Or.inl rfl) he₂ (s := 1) (t := 0) (Or.inl (by decide))
  dsimp [splitPellLinearForm] at h
  intro h0
  apply h
  rw [h0]; ring

private lemma splitPell_pair_det_ne_zero {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {q₀ u₀ v₀ : ℤ} (hq₀ : q₀ ≠ 0) (huv : u₀ ≠ 0 ∨ v₀ ≠ 0)
    {e₁ e₂ f₁ f₂ : ℤ}
    (he₁ : e₁ = 1 ∨ e₁ = -1) (he₂ : e₂ = 1 ∨ e₂ = -1)
    (hf₁ : f₁ = 1 ∨ f₁ = -1) (hf₂ : f₂ = 1 ∨ f₂ = -1)
    (hne : e₁ ≠ f₁ ∨ e₂ ≠ f₂) :
    ((v₀ : ℝ) + (e₂ : ℝ) * (q₀ : ℝ) * Real.sqrt (b : ℝ)) *
        ((u₀ : ℝ) + (f₁ : ℝ) * (q₀ : ℝ) * Real.sqrt (a : ℝ)) -
      ((u₀ : ℝ) + (e₁ : ℝ) * (q₀ : ℝ) * Real.sqrt (a : ℝ)) *
        ((v₀ : ℝ) + (f₂ : ℝ) * (q₀ : ℝ) * Real.sqrt (b : ℝ)) ≠ 0 := by
  intro hdet
  have hrel :
      ((0 : ℚ) : ℝ) +
        (((q₀ * v₀ * (f₁ - e₁) : ℤ) : ℚ) : ℝ) * Real.sqrt (a : ℝ) +
        (((q₀ * u₀ * (e₂ - f₂) : ℤ) : ℚ) : ℝ) * Real.sqrt (b : ℝ) +
        (((q₀ ^ 2 * (e₂ * f₁ - e₁ * f₂) : ℤ) : ℚ) : ℝ) *
          Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) = 0 := by
    push_cast; linarith
  obtain ⟨_, h1, h2, h3⟩ := biquadratic_four_rat_linear_independent ha hb hab 0 _ _ _ hrel
  have hz1 : q₀ * v₀ * (f₁ - e₁) = 0 := by exact_mod_cast h1
  have hz2 : q₀ * u₀ * (e₂ - f₂) = 0 := by exact_mod_cast h2
  have hz3 : q₀ ^ 2 * (e₂ * f₁ - e₁ * f₂) = 0 := by exact_mod_cast h3
  have hcross : e₂ * f₁ - e₁ * f₂ = 0 :=
    (mul_eq_zero.mp hz3).resolve_left (pow_ne_zero 2 hq₀)
  rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;>
    rcases hf₁ with rfl | rfl <;> rcases hf₂ with rfl | rfl
  all_goals
    try (rcases hne with h | h <;> exact h rfl)
    try omega
  · have hv0 : v₀ = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hz1).resolve_right (by decide))).resolve_left hq₀
    have hu0 : u₀ = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hz2).resolve_right (by decide))).resolve_left hq₀
    rcases huv with hu | hv; exact hu hu0; exact hv hv0
  · have hv0 : v₀ = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hz1).resolve_right (by decide))).resolve_left hq₀
    have hu0 : u₀ = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hz2).resolve_right (by decide))).resolve_left hq₀
    rcases huv with hu | hv; exact hu hu0; exact hv hv0
  · have hv0 : v₀ = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hz1).resolve_right (by decide))).resolve_left hq₀
    have hu0 : u₀ = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hz2).resolve_right (by decide))).resolve_left hq₀
    rcases huv with hu | hv; exact hu hu0; exact hv hv0
  · have hv0 : v₀ = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hz1).resolve_right (by decide))).resolve_left hq₀
    have hu0 : u₀ = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hz2).resolve_right (by decide))).resolve_left hq₀
    rcases huv with hu | hv; exact hu hu0; exact hv hv0

private lemma splitPellLinearForm_two_cramer_sep {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {q₀ u₀ v₀ : ℤ} (hq₀ : q₀ ≠ 0) (huv : u₀ ≠ 0 ∨ v₀ ≠ 0)
    {e₁ e₂ f₁ f₂ : ℤ}
    (he₁ : e₁ = 1 ∨ e₁ = -1) (he₂ : e₂ = 1 ∨ e₂ = -1)
    (hf₁ : f₁ = 1 ∨ f₁ = -1) (hf₂ : f₂ = 1 ∨ f₂ = -1)
    (hne : e₁ ≠ f₁ ∨ e₂ ≠ f₂) :
    ∃ δ > (0 : ℝ), ∀ s t : ℤ,
      δ * max |(s : ℝ)| |(t : ℝ)| ≤
        max |splitPellLinearForm a b q₀ u₀ v₀ (e₁ : ℝ) (e₂ : ℝ) s t|
            |splitPellLinearForm a b q₀ u₀ v₀ (f₁ : ℝ) (f₂ : ℝ) s t| := by
  let α₁ : ℝ := (u₀ : ℝ) + (e₁ : ℝ) * (q₀ : ℝ) * Real.sqrt (a : ℝ)
  let β₁ : ℝ := (v₀ : ℝ) + (e₂ : ℝ) * (q₀ : ℝ) * Real.sqrt (b : ℝ)
  let α₂ : ℝ := (u₀ : ℝ) + (f₁ : ℝ) * (q₀ : ℝ) * Real.sqrt (a : ℝ)
  let β₂ : ℝ := (v₀ : ℝ) + (f₂ : ℝ) * (q₀ : ℝ) * Real.sqrt (b : ℝ)
  let Δ : ℝ := β₁ * α₂ - α₁ * β₂
  have hΔ_pos : 0 < |Δ| := abs_pos.mpr
    (splitPell_pair_det_ne_zero ha hb hab hq₀ huv he₁ he₂ hf₁ hf₂ hne)
  let W : ℝ := 1 + |α₁| + |α₂| + |β₁| + |β₂|
  have hW_pos : 0 < W := by dsimp [W]; positivity
  refine ⟨|Δ| / (2 * W), div_pos hΔ_pos (by positivity), fun s t => ?_⟩
  let L₁ := splitPellLinearForm a b q₀ u₀ v₀ (e₁ : ℝ) (e₂ : ℝ) s t
  let L₂ := splitPellLinearForm a b q₀ u₀ v₀ (f₁ : ℝ) (f₂ : ℝ) s t
  have hs_id : Δ * (s : ℝ) = α₂ * L₁ - α₁ * L₂ := by
    dsimp [Δ, L₁, L₂, α₁, β₁, α₂, β₂, splitPellLinearForm]; ring
  have ht_id : Δ * (t : ℝ) = β₂ * L₁ - β₁ * L₂ := by
    dsimp [Δ, L₁, L₂, α₁, β₁, α₂, β₂, splitPellLinearForm]; ring
  let M_L : ℝ := max |L₁| |L₂|
  have hL1 : |L₁| ≤ M_L := le_max_left _ _
  have hL2 : |L₂| ≤ M_L := le_max_right _ _
  have hM_nn : 0 ≤ M_L := le_trans (abs_nonneg _) hL1
  have hW1 : |α₂| + |α₁| ≤ 2 * W := by
    dsimp [W]; linarith [abs_nonneg α₁, abs_nonneg α₂, abs_nonneg β₁, abs_nonneg β₂]
  have hW2 : |β₂| + |β₁| ≤ 2 * W := by
    dsimp [W]; linarith [abs_nonneg α₁, abs_nonneg α₂, abs_nonneg β₁, abs_nonneg β₂]
  have hs_bd : |Δ| * |(s : ℝ)| ≤ 2 * W * M_L := by
    calc |Δ| * |(s : ℝ)| = |Δ * (s : ℝ)| := (abs_mul Δ (s : ℝ)).symm
      _ = |α₂ * L₁ - α₁ * L₂| := by rw [hs_id]
      _ ≤ |α₂ * L₁| + |α₁ * L₂| := abs_sub _ _
      _ = |α₂| * |L₁| + |α₁| * |L₂| := by rw [abs_mul, abs_mul]
      _ ≤ |α₂| * M_L + |α₁| * M_L :=
          add_le_add (mul_le_mul_of_nonneg_left hL1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hL2 (abs_nonneg _))
      _ = (|α₂| + |α₁|) * M_L := by ring
      _ ≤ (2 * W) * M_L := mul_le_mul_of_nonneg_right hW1 hM_nn
  have ht_bd : |Δ| * |(t : ℝ)| ≤ 2 * W * M_L := by
    calc |Δ| * |(t : ℝ)| = |Δ * (t : ℝ)| := (abs_mul Δ (t : ℝ)).symm
      _ = |β₂ * L₁ - β₁ * L₂| := by rw [ht_id]
      _ ≤ |β₂ * L₁| + |β₁ * L₂| := abs_sub _ _
      _ = |β₂| * |L₁| + |β₁| * |L₂| := by rw [abs_mul, abs_mul]
      _ ≤ |β₂| * M_L + |β₁| * M_L :=
          add_le_add (mul_le_mul_of_nonneg_left hL1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hL2 (abs_nonneg _))
      _ = (|β₂| + |β₁|) * M_L := by ring
      _ ≤ (2 * W) * M_L := mul_le_mul_of_nonneg_right hW2 hM_nn
  have hmax_bd : |Δ| * max |(s : ℝ)| |(t : ℝ)| ≤ 2 * W * M_L := by
    rcases max_cases |(s : ℝ)| |(t : ℝ)| with ⟨h1, _⟩ | ⟨h2, _⟩
    · rw [h1]; exact hs_bd
    · rw [h2]; exact ht_bd
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

private lemma exists_min_of_four (a₁ a₂ a₃ a₄ : ℝ) :
    (a₁ ≤ a₂ ∧ a₁ ≤ a₃ ∧ a₁ ≤ a₄) ∨
      (a₂ ≤ a₁ ∧ a₂ ≤ a₃ ∧ a₂ ≤ a₄) ∨
      (a₃ ≤ a₁ ∧ a₃ ≤ a₂ ∧ a₃ ≤ a₄) ∨
      (a₄ ≤ a₁ ∧ a₄ ≤ a₂ ∧ a₄ ≤ a₃) := by
  rcases le_total a₁ a₂ with h12 | h21
  · rcases le_total a₁ a₃ with h13 | h31
    · rcases le_total a₁ a₄ with h14 | h41
      · exact Or.inl ⟨h12, h13, h14⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h41, le_trans h41 h12, le_trans h41 h13⟩))
    · rcases le_total a₃ a₄ with h34 | h43
      · exact Or.inr (Or.inr (Or.inl ⟨h31, le_trans h31 h12, h34⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨le_trans h43 h31, le_trans h43 (le_trans h31 h12), h43⟩))
  · rcases le_total a₂ a₃ with h23 | h32
    · rcases le_total a₂ a₄ with h24 | h42
      · exact Or.inr (Or.inl ⟨h21, h23, h24⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨le_trans h42 h21, h42, le_trans h42 h23⟩))
    · rcases le_total a₃ a₄ with h34 | h43
      · exact Or.inr (Or.inr (Or.inl ⟨le_trans h32 h21, h32, h34⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨le_trans h43 (le_trans h32 h21), le_trans h43 h32, h43⟩))

private lemma splitPellNormQuartic_cubic_sep {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {q₀ u₀ v₀ : ℤ} (hq₀ : q₀ ≠ 0) (huv : u₀ ≠ 0 ∨ v₀ ≠ 0) :
    ∃ δ₀ > (0 : ℝ), ∀ s t : ℤ,
      ∃ e₁ e₂ : ℤ, (e₁ = 1 ∨ e₁ = -1) ∧ (e₂ = 1 ∨ e₂ = -1) ∧
        δ₀ * (max |(s : ℝ)| |(t : ℝ)|) ^ 3 *
          |splitPellLinearForm a b q₀ u₀ v₀ (e₁ : ℝ) (e₂ : ℝ) s t| ≤
          |(splitPellNormQuartic a b q₀ u₀ v₀ s t : ℝ)| := by
  obtain ⟨δ₁₂, hδ₁₂_pos, h12⟩ := splitPellLinearForm_two_cramer_sep ha hb hab hq₀ huv
    (e₁ := 1) (e₂ := 1) (f₁ := 1) (f₂ := -1)
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr (by decide))
  obtain ⟨δ₁₃, hδ₁₃_pos, h13⟩ := splitPellLinearForm_two_cramer_sep ha hb hab hq₀ huv
    (e₁ := 1) (e₂ := 1) (f₁ := -1) (f₂ := 1)
    (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl (by decide))
  obtain ⟨δ₁₄, hδ₁₄_pos, h14⟩ := splitPellLinearForm_two_cramer_sep ha hb hab hq₀ huv
    (e₁ := 1) (e₂ := 1) (f₁ := -1) (f₂ := -1)
    (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl (by decide))
  obtain ⟨δ₂₃, hδ₂₃_pos, h23⟩ := splitPellLinearForm_two_cramer_sep ha hb hab hq₀ huv
    (e₁ := 1) (e₂ := -1) (f₁ := -1) (f₂ := 1)
    (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl (by decide))
  obtain ⟨δ₂₄, hδ₂₄_pos, h24⟩ := splitPellLinearForm_two_cramer_sep ha hb hab hq₀ huv
    (e₁ := 1) (e₂ := -1) (f₁ := -1) (f₂ := -1)
    (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl (by decide))
  obtain ⟨δ₃₄, hδ₃₄_pos, h34⟩ := splitPellLinearForm_two_cramer_sep ha hb hab hq₀ huv
    (e₁ := -1) (e₂ := 1) (f₁ := -1) (f₂ := -1)
    (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr (by decide))
  let δ : ℝ := min (min (min δ₁₂ δ₁₃) (min δ₁₄ δ₂₃)) (min δ₂₄ δ₃₄)
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (lt_min hδ₁₂_pos hδ₁₃_pos) (lt_min hδ₁₄_pos hδ₂₃_pos))
      (lt_min hδ₂₄_pos hδ₃₄_pos)
  refine ⟨δ ^ 3, pow_pos hδ_pos 3, fun s t => ?_⟩
  let M : ℝ := max |(s : ℝ)| |(t : ℝ)|
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  let a₁ : ℝ := |splitPellLinearForm a b q₀ u₀ v₀ ((1 : ℤ) : ℝ) ((1 : ℤ) : ℝ) s t|
  let a₂ : ℝ := |splitPellLinearForm a b q₀ u₀ v₀ ((1 : ℤ) : ℝ) ((-1 : ℤ) : ℝ) s t|
  let a₃ : ℝ := |splitPellLinearForm a b q₀ u₀ v₀ ((-1 : ℤ) : ℝ) ((1 : ℤ) : ℝ) s t|
  let a₄ : ℝ := |splitPellLinearForm a b q₀ u₀ v₀ ((-1 : ℤ) : ℝ) ((-1 : ℤ) : ℝ) s t|
  have hprod : |(splitPellNormQuartic a b q₀ u₀ v₀ s t : ℝ)| = a₁ * a₂ * a₃ * a₄ := by
    rw [splitPellNormQuartic_real_factorization]
    dsimp [a₁, a₂, a₃, a₄]
    push_cast
    rw [abs_mul, abs_mul, abs_mul]
  have hp12 : δ * M ≤ max a₁ a₂ :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))) hM_nn) (h12 s t)
  have hp13 : δ * M ≤ max a₁ a₃ :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))) hM_nn) (h13 s t)
  have hp14 : δ * M ≤ max a₁ a₄ :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))) hM_nn) (h14 s t)
  have hp23 : δ * M ≤ max a₂ a₃ :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))) hM_nn) (h23 s t)
  have hp24 : δ * M ≤ max a₂ a₄ :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (min_le_right _ _) (min_le_left _ _)) hM_nn) (h24 s t)
  have hp34 : δ * M ≤ max a₃ a₄ :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (min_le_right _ _) (min_le_right _ _)) hM_nn) (h34 s t)
  have hδM_nn : 0 ≤ δ * M := mul_nonneg (le_of_lt hδ_pos) hM_nn
  rcases exists_min_of_four a₁ a₂ a₃ a₄ with hc1 | hc2 | hc3 | hc4
  · refine ⟨1, 1, Or.inl rfl, Or.inl rfl, ?_⟩
    rw [hprod]
    have hb2 : δ * M ≤ a₂ := by rwa [max_eq_right hc1.1] at hp12
    have hb3 : δ * M ≤ a₃ := by rwa [max_eq_right hc1.2.1] at hp13
    have hb4 : δ * M ≤ a₄ := by rwa [max_eq_right hc1.2.2] at hp14
    calc δ ^ 3 * M ^ 3 * a₁ = (δ * M) * (δ * M) * (δ * M) * a₁ := by ring
      _ ≤ a₂ * a₃ * a₄ * a₁ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul hb2 hb3 hδM_nn (le_trans hδM_nn hb2)) hb4 hδM_nn
              (mul_nonneg (le_trans hδM_nn hb2) (le_trans hδM_nn hb3))) (abs_nonneg _)
      _ = a₁ * a₂ * a₃ * a₄ := by ring
  · refine ⟨1, -1, Or.inl rfl, Or.inr rfl, ?_⟩
    rw [hprod]
    have hb1 : δ * M ≤ a₁ := by rwa [max_eq_left hc2.1] at hp12
    have hb3 : δ * M ≤ a₃ := by rwa [max_eq_right hc2.2.1] at hp23
    have hb4 : δ * M ≤ a₄ := by rwa [max_eq_right hc2.2.2] at hp24
    calc δ ^ 3 * M ^ 3 * a₂ = (δ * M) * (δ * M) * (δ * M) * a₂ := by ring
      _ ≤ a₁ * a₃ * a₄ * a₂ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul hb1 hb3 hδM_nn (le_trans hδM_nn hb1)) hb4 hδM_nn
              (mul_nonneg (le_trans hδM_nn hb1) (le_trans hδM_nn hb3))) (abs_nonneg _)
      _ = a₁ * a₂ * a₃ * a₄ := by ring
  · refine ⟨-1, 1, Or.inr rfl, Or.inl rfl, ?_⟩
    rw [hprod]
    have hb1 : δ * M ≤ a₁ := by rwa [max_eq_left hc3.1] at hp13
    have hb2 : δ * M ≤ a₂ := by rwa [max_eq_left hc3.2.1] at hp23
    have hb4 : δ * M ≤ a₄ := by rwa [max_eq_right hc3.2.2] at hp34
    calc δ ^ 3 * M ^ 3 * a₃ = (δ * M) * (δ * M) * (δ * M) * a₃ := by ring
      _ ≤ a₁ * a₂ * a₄ * a₃ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul hb1 hb2 hδM_nn (le_trans hδM_nn hb1)) hb4 hδM_nn
              (mul_nonneg (le_trans hδM_nn hb1) (le_trans hδM_nn hb2))) (abs_nonneg _)
      _ = a₁ * a₂ * a₃ * a₄ := by ring
  · refine ⟨-1, -1, Or.inr rfl, Or.inr rfl, ?_⟩
    rw [hprod]
    have hb1 : δ * M ≤ a₁ := by rwa [max_eq_left hc4.1] at hp14
    have hb2 : δ * M ≤ a₂ := by rwa [max_eq_left hc4.2.1] at hp24
    have hb3 : δ * M ≤ a₃ := by rwa [max_eq_left hc4.2.2] at hp34
    calc δ ^ 3 * M ^ 3 * a₄ = (δ * M) * (δ * M) * (δ * M) * a₄ := by ring
      _ ≤ a₁ * a₂ * a₃ * a₄ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul hb1 hb2 hδM_nn (le_trans hδM_nn hb1)) hb3 hδM_nn
              (mul_nonneg (le_trans hδM_nn hb1) (le_trans hδM_nn hb2))) (abs_nonneg _)

private lemma rat_div_coprime_den_eq {s t : ℤ} (hcop : Int.gcd s t = 1) (ht : 1 ≤ t) :
    (((s : ℚ) / (t : ℚ)).den : ℤ) = t := by
  let r : ℚ := (s : ℚ) / (t : ℚ)
  have ht_ne : (t : ℚ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  have hdr_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hcross_q : (r.num : ℚ) * (t : ℚ) = (s : ℚ) * (r.den : ℚ) := by
    have hr : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    have h1 : ((s : ℚ) / (t : ℚ)) * ((t : ℚ) * (r.den : ℚ)) =
        ((r.num : ℚ) / (r.den : ℚ)) * ((t : ℚ) * (r.den : ℚ)) := by
      dsimp [r] at hr; rw [← hr]
    field_simp [ht_ne, hdr_ne] at h1
    linarith
  have hcross : r.num * t = s * (r.den : ℤ) := by exact_mod_cast hcross_q
  have hbez_st := int_bezout_eq_one hcop
  have ht_dvd_den : t ∣ (r.den : ℤ) := by
    refine ⟨Int.gcdA s t * r.num + Int.gcdB s t * (r.den : ℤ), ?_⟩
    calc (r.den : ℤ) = (s * Int.gcdA s t + t * Int.gcdB s t) * (r.den : ℤ) := by
            rw [hbez_st]; ring
      _ = Int.gcdA s t * (s * (r.den : ℤ)) + t * (Int.gcdB s t * (r.den : ℤ)) := by ring
      _ = t * (Int.gcdA s t * r.num + Int.gcdB s t * (r.den : ℤ)) := by
            rw [← hcross]; ring
  have hcop_r : Int.gcd r.num (r.den : ℤ) = 1 := by
    simpa [Int.gcd] using r.reduced
  have hbez_r := int_bezout_eq_one hcop_r
  have hden_dvd_t : (r.den : ℤ) ∣ t := by
    refine ⟨Int.gcdA r.num (r.den : ℤ) * s + Int.gcdB r.num (r.den : ℤ) * t, ?_⟩
    calc t = (r.num * Int.gcdA r.num (r.den : ℤ) +
            (r.den : ℤ) * Int.gcdB r.num (r.den : ℤ)) * t := by
          rw [hbez_r]; ring
      _ = Int.gcdA r.num (r.den : ℤ) * (r.num * t) +
            (r.den : ℤ) * (Int.gcdB r.num (r.den : ℤ) * t) := by ring
      _ = (r.den : ℤ) * (Int.gcdA r.num (r.den : ℤ) * s +
            Int.gcdB r.num (r.den : ℤ) * t) := by
          rw [hcross]; ring
  have hden_pos : (1 : ℤ) ≤ (r.den : ℤ) := by
    exact_mod_cast Nat.succ_le_of_lt r.den_pos
  exact Int.dvd_antisymm (by omega) (by omega) hden_dvd_t ht_dvd_den

private lemma int_abs_le_of_dvd_ne_zero {x y : ℤ} (hy : y ≠ 0) (hdvd : x ∣ y) :
    |(x : ℝ)| ≤ |(y : ℝ)| := by
  rcases hdvd with ⟨c, rfl⟩
  have hc_ne : c ≠ 0 := fun h0 => hy (by rw [h0, mul_zero])
  have hc_ge1 : (1 : ℝ) ≤ |(c : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |c| by have := abs_pos.mpr hc_ne; omega)
  push_cast
  rw [abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) hc_ge1

private lemma splitPellConic_reduced_defect_bounds {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {q₀ u₀ v₀ : ℤ} (hq₀ : q₀ ≠ 0) (huv : u₀ ≠ 0 ∨ v₀ ≠ 0) :
    ∃ C_B > (1 : ℝ),
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ {q p₁ p₂ : ℤ}, q ≠ 0 →
        splitPellA b q₀ v₀ * (p₁ ^ 2 - (a : ℤ) * q ^ 2) +
          splitPellB a q₀ u₀ * (p₂ ^ 2 - (b : ℤ) * q ^ 2) = 0 →
        |(((p₁ ^ 2 - (a : ℤ) * q ^ 2) * (p₂ ^ 2 - (b : ℤ) * q ^ 2) : ℤ) : ℝ)| <
          ε * |(q : ℝ)| →
        ∃ s t : ℤ, Int.gcd s t = 1 ∧ (s ≠ 0 ∨ t ≠ 0) ∧
          |(q : ℝ)| ≤ C_B * (max |(s : ℝ)| |(t : ℝ)|) ^ 3 ∧
          |(splitPellNormQuartic a b q₀ u₀ v₀ s t : ℝ)| <
            C_B * Real.sqrt ε * max |(s : ℝ)| |(t : ℝ)| := by
  obtain ⟨hA_ne, hB_ne, hC_imp⟩ := splitPell_coeffs_ne_zero ha hb hab hq₀ u₀ v₀
  have hC_ne : splitPellC a b u₀ v₀ ≠ 0 := hC_imp huv
  have hΔ₀_ne : splitPellDisc a b q₀ u₀ v₀ ≠ 0 := by
    dsimp [splitPellDisc]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by decide) (pow_ne_zero 3 hq₀)) hA_ne) hB_ne) hC_ne
  have hΔ₀_pos : (0 : ℝ) < |(splitPellDisc a b q₀ u₀ v₀ : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast hΔ₀_ne)
  have hAB_pos : (0 : ℝ) < |(splitPellA b q₀ v₀ : ℝ)| * |(splitPellB a q₀ u₀ : ℝ)| :=
    mul_pos (abs_pos.mpr (by exact_mod_cast hA_ne)) (abs_pos.mpr (by exact_mod_cast hB_ne))
  let C_Q : ℝ := |(q₀ : ℝ)| * (|(splitPellA b q₀ v₀ : ℝ)| + |(splitPellB a q₀ u₀ : ℝ)|)
  have hCQ_pos : 0 < C_Q := by
    dsimp [C_Q]
    exact mul_pos (abs_pos.mpr (by exact_mod_cast hq₀))
      (add_pos_of_pos_of_nonneg (abs_pos.mpr (by exact_mod_cast hA_ne)) (abs_nonneg _))
  let C_F : ℝ := |(splitPellDisc a b q₀ u₀ v₀ : ℝ)| ^ 3 * C_Q /
      (|(splitPellA b q₀ v₀ : ℝ)| * |(splitPellB a q₀ u₀ : ℝ)|) + 2
  have hCF_gt1 : 1 < C_F := by
    dsimp [C_F]
    have : 0 < |(splitPellDisc a b q₀ u₀ v₀ : ℝ)| ^ 3 * C_Q /
        (|(splitPellA b q₀ v₀ : ℝ)| * |(splitPellB a q₀ u₀ : ℝ)|) :=
      div_pos (mul_pos (pow_pos hΔ₀_pos 3) hCQ_pos) hAB_pos
    linarith
  let C_B : ℝ := C_F * (C_Q + 1)
  have hCB_gt1 : 1 < C_B := by
    dsimp [C_B]
    calc (1 : ℝ) = 1 * 1 := by ring
      _ < C_F * (C_Q + 1) :=
          mul_lt_mul hCF_gt1 (by linarith) zero_lt_one (le_of_lt (lt_trans zero_lt_one hCF_gt1))
  refine ⟨C_B, hCB_gt1, ?_⟩
  intro ε hε_pos hε_le1 q p₁ p₂ hq hconic hdef
  obtain ⟨s, t, κ₁, κ₂, hcop_st, hst_ne, hκ₁_ne, hκ₂_ne, hQ_eq, hP1_eq, hP2_eq⟩ :=
    splitPellConic_projective_surjective ha hb hab hq₀ hq hconic
  obtain ⟨k₁, k₂, d_k, hd_k_ne, hκ₁_eq, hκ₂_eq, hcop_k, _⟩ :=
    int_coprime_reduce (s₀ := κ₁) (t₀ := κ₂) (Or.inl hκ₁_ne)
  have hk₁_ne : k₁ ≠ 0 := fun h0 => hκ₁_ne (by rw [hκ₁_eq, h0, mul_zero])
  have hk₂_ne : k₂ ≠ 0 := fun h0 => hκ₂_ne (by rw [hκ₂_eq, h0, mul_zero])
  have hkQ : k₁ * splitPellConicQ a b q₀ u₀ v₀ s t = k₂ * q :=
    mul_left_cancel₀ hd_k_ne (by
      calc d_k * (k₁ * _) = κ₁ * _ := by rw [hκ₁_eq]; ring
        _ = κ₂ * q := hQ_eq
        _ = d_k * (k₂ * q) := by rw [hκ₂_eq]; ring)
  have hkP1 : k₁ * splitPellConicP1 a b q₀ u₀ v₀ s t = k₂ * p₁ :=
    mul_left_cancel₀ hd_k_ne (by
      calc d_k * (k₁ * _) = κ₁ * _ := by rw [hκ₁_eq]; ring
        _ = κ₂ * p₁ := hP1_eq
        _ = d_k * (k₂ * p₁) := by rw [hκ₂_eq]; ring)
  have hkP2 : k₁ * splitPellConicP2 a b q₀ u₀ v₀ s t = k₂ * p₂ :=
    mul_left_cancel₀ hd_k_ne (by
      calc d_k * (k₁ * _) = κ₁ * _ := by rw [hκ₁_eq]; ring
        _ = κ₂ * p₂ := hP2_eq
        _ = d_k * (k₂ * p₂) := by rw [hκ₂_eq]; ring)
  have hk2_dvd : ∀ {Z z : ℤ}, k₁ * Z = k₂ * z → k₂ ∣ Z := by
    intro Z z hrel
    have hbez := int_bezout_eq_one hcop_k
    refine ⟨Int.gcdA k₁ k₂ * z + Int.gcdB k₁ k₂ * Z, ?_⟩
    calc Z = (k₁ * Int.gcdA k₁ k₂ + k₂ * Int.gcdB k₁ k₂) * Z := by rw [hbez]; ring
      _ = Int.gcdA k₁ k₂ * (k₁ * Z) + k₂ * (Int.gcdB k₁ k₂ * Z) := by ring
      _ = k₂ * (Int.gcdA k₁ k₂ * z + Int.gcdB k₁ k₂ * Z) := by rw [hrel]; ring
  have hk2_le : |(k₂ : ℝ)| ≤ |(splitPellDisc a b q₀ u₀ v₀ : ℝ)| :=
    int_abs_le_of_dvd_ne_zero hΔ₀_ne
      (splitPellConic_gcd_dvd_discriminant a b q₀ u₀ v₀ hcop_st
        (hk2_dvd hkQ) (hk2_dvd hkP1) (hk2_dvd hkP2))
  have hk1_ge1 : (1 : ℝ) ≤ |(k₁ : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |k₁| by have := abs_pos.mpr hk₁_ne; omega)
  have hk2_ge1 : (1 : ℝ) ≤ |(k₂ : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |k₂| by have := abs_pos.mpr hk₂_ne; omega)
  let M : ℝ := max |(s : ℝ)| |(t : ℝ)|
  have hM_ge1 : 1 ≤ M := by
    rcases hst_ne with hs | ht
    · exact le_trans (by exact_mod_cast (show (1 : ℤ) ≤ |s| by have := abs_pos.mpr hs; omega))
        (le_max_left _ _)
    · exact le_trans (by exact_mod_cast (show (1 : ℤ) ≤ |t| by have := abs_pos.mpr ht; omega))
        (le_max_right _ _)
  have hQ_le : |(splitPellConicQ a b q₀ u₀ v₀ s t : ℝ)| ≤ C_Q * M ^ 2 := by
    dsimp [splitPellConicQ, C_Q]
    push_cast
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hs2 : (s : ℝ) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have ht2 : (t : ℝ) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    calc |(splitPellA b q₀ v₀ : ℝ) * (s : ℝ) ^ 2 + (splitPellB a q₀ u₀ : ℝ) * (t : ℝ) ^ 2|
        ≤ |(splitPellA b q₀ v₀ : ℝ) * (s : ℝ) ^ 2| +
            |(splitPellB a q₀ u₀ : ℝ) * (t : ℝ) ^ 2| := abs_add_le _ _
      _ = |(splitPellA b q₀ v₀ : ℝ)| * (s : ℝ) ^ 2 +
            |(splitPellB a q₀ u₀ : ℝ)| * (t : ℝ) ^ 2 := by
          rw [abs_mul, abs_mul, abs_sq, abs_sq]
      _ ≤ |(splitPellA b q₀ v₀ : ℝ)| * M ^ 2 + |(splitPellB a q₀ u₀ : ℝ)| * M ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hs2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left ht2 (abs_nonneg _))
      _ = (|(splitPellA b q₀ v₀ : ℝ)| + |(splitPellB a q₀ u₀ : ℝ)|) * M ^ 2 := by ring
  let F := splitPellNormQuartic a b q₀ u₀ v₀ s t
  have hfour_id :
      k₂ ^ 4 * ((p₁ ^ 2 - (a : ℤ) * q ^ 2) * (p₂ ^ 2 - (b : ℤ) * q ^ 2)) =
        k₁ ^ 4 * (-(splitPellA b q₀ v₀ * splitPellB a q₀ u₀) * F ^ 2) := by
    calc k₂ ^ 4 * ((p₁ ^ 2 - (a : ℤ) * q ^ 2) * (p₂ ^ 2 - (b : ℤ) * q ^ 2))
        = ((k₂ * p₁) ^ 2 - (a : ℤ) * (k₂ * q) ^ 2) *
            ((k₂ * p₂) ^ 2 - (b : ℤ) * (k₂ * q) ^ 2) := by ring
      _ = ((k₁ * splitPellConicP1 a b q₀ u₀ v₀ s t) ^ 2 -
              (a : ℤ) * (k₁ * splitPellConicQ a b q₀ u₀ v₀ s t) ^ 2) *
            ((k₁ * splitPellConicP2 a b q₀ u₀ v₀ s t) ^ 2 -
              (b : ℤ) * (k₁ * splitPellConicQ a b q₀ u₀ v₀ s t) ^ 2) := by
          rw [← hkQ, ← hkP1, ← hkP2]
      _ = k₁ ^ 4 * ((splitPellConicP1 a b q₀ u₀ v₀ s t ^ 2 -
              (a : ℤ) * splitPellConicQ a b q₀ u₀ v₀ s t ^ 2) *
            (splitPellConicP2 a b q₀ u₀ v₀ s t ^ 2 -
              (b : ℤ) * splitPellConicQ a b q₀ u₀ v₀ s t ^ 2)) := by ring
      _ = k₁ ^ 4 * (-(splitPellA b q₀ v₀ * splitPellB a q₀ u₀) * F ^ 2) := by
          rw [(splitPellConic_defects_eq_biquadraticNormFull a b q₀ u₀ v₀ s t).2.2.1]
  have hlhs_abs :
      |(k₁ : ℝ)| ^ 4 * (|(splitPellA b q₀ v₀ : ℝ)| * |(splitPellB a q₀ u₀ : ℝ)|) * (F : ℝ) ^ 2 =
        |(k₂ : ℝ)| ^ 4 *
          |(((p₁ ^ 2 - (a : ℤ) * q ^ 2) * (p₂ ^ 2 - (b : ℤ) * q ^ 2) : ℤ) : ℝ)| := by
    have hr : |((k₁ ^ 4 * (-(splitPellA b q₀ v₀ * splitPellB a q₀ u₀) * F ^ 2) : ℤ) : ℝ)| =
        |((k₂ ^ 4 * ((p₁ ^ 2 - (a : ℤ) * q ^ 2) * (p₂ ^ 2 - (b : ℤ) * q ^ 2)) : ℤ) : ℝ)| :=
      congrArg (fun z : ℤ => |(z : ℝ)|) hfour_id.symm
    rw [Int.cast_mul, abs_mul, Int.cast_pow, abs_pow, Int.cast_mul, abs_mul,
      Int.cast_neg, abs_neg, Int.cast_mul, abs_mul, Int.cast_pow, abs_sq] at hr
    rw [Int.cast_mul, abs_mul, Int.cast_pow, abs_pow] at hr
    linarith
  have hkQ_abs : |(k₂ : ℝ)| * |(q : ℝ)| =
      |(k₁ : ℝ)| * |(splitPellConicQ a b q₀ u₀ v₀ s t : ℝ)| := by
    have hr : |((k₂ * q : ℤ) : ℝ)| = |((k₁ * splitPellConicQ a b q₀ u₀ v₀ s t : ℤ) : ℝ)| :=
      congrArg (fun z : ℤ => |(z : ℝ)|) hkQ.symm
    rw [Int.cast_mul, abs_mul, Int.cast_mul, abs_mul] at hr
    exact hr
  have hfour_lt :
      |(k₁ : ℝ)| ^ 3 * (|(splitPellA b q₀ v₀ : ℝ)| * |(splitPellB a q₀ u₀ : ℝ)|) * (F : ℝ) ^ 2 <
        |(splitPellDisc a b q₀ u₀ v₀ : ℝ)| ^ 3 * C_Q * ε * M ^ 2 := by
    have hk2_3 : |(k₂ : ℝ)| ^ 3 ≤ |(splitPellDisc a b q₀ u₀ v₀ : ℝ)| ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hk2_le 3
    have hmul_k1 :
        |(k₁ : ℝ)| * (|(k₁ : ℝ)| ^ 3 *
            (|(splitPellA b q₀ v₀ : ℝ)| * |(splitPellB a q₀ u₀ : ℝ)|) * (F : ℝ) ^ 2) <
          |(k₁ : ℝ)| * (|(splitPellDisc a b q₀ u₀ v₀ : ℝ)| ^ 3 * C_Q * ε * M ^ 2) := by
      calc |(k₁ : ℝ)| * (|(k₁ : ℝ)| ^ 3 *
              (|(splitPellA b q₀ v₀ : ℝ)| * |(splitPellB a q₀ u₀ : ℝ)|) * (F : ℝ) ^ 2)
          = |(k₂ : ℝ)| ^ 3 * (|(k₂ : ℝ)| *
              |(((p₁ ^ 2 - (a : ℤ) * q ^ 2) * (p₂ ^ 2 - (b : ℤ) * q ^ 2) : ℤ) : ℝ)|) := by
            linarith [hlhs_abs]
        _ < |(k₂ : ℝ)| ^ 3 * (|(k₂ : ℝ)| * (ε * |(q : ℝ)|)) :=
            mul_lt_mul_of_pos_left
              (mul_lt_mul_of_pos_left hdef (lt_of_lt_of_le zero_lt_one hk2_ge1))
              (pow_pos (lt_of_lt_of_le zero_lt_one hk2_ge1) 3)
        _ = |(k₂ : ℝ)| ^ 3 * (ε * (|(k₂ : ℝ)| * |(q : ℝ)|)) := by ring
        _ ≤ |(splitPellDisc a b q₀ u₀ v₀ : ℝ)| ^ 3 * (ε * (|(k₂ : ℝ)| * |(q : ℝ)|)) :=
            mul_le_mul_of_nonneg_right hk2_3 (by positivity)
        _ = |(splitPellDisc a b q₀ u₀ v₀ : ℝ)| ^ 3 * ε * |(k₁ : ℝ)| *
              |(splitPellConicQ a b q₀ u₀ v₀ s t : ℝ)| := by rw [hkQ_abs]; ring
        _ ≤ |(splitPellDisc a b q₀ u₀ v₀ : ℝ)| ^ 3 * ε * |(k₁ : ℝ)| * (C_Q * M ^ 2) :=
            mul_le_mul_of_nonneg_left hQ_le (by positivity)
        _ = |(k₁ : ℝ)| * (|(splitPellDisc a b q₀ u₀ v₀ : ℝ)| ^ 3 * C_Q * ε * M ^ 2) := by ring
    exact lt_of_mul_lt_mul_left hmul_k1 (abs_nonneg _)
  have hk1_F_lt : |(k₁ : ℝ)| ^ 3 * (F : ℝ) ^ 2 < C_F * ε * M ^ 2 := by
    have hdiv : |(k₁ : ℝ)| ^ 3 * (F : ℝ) ^ 2 <
        (|(splitPellDisc a b q₀ u₀ v₀ : ℝ)| ^ 3 * C_Q /
          (|(splitPellA b q₀ v₀ : ℝ)| * |(splitPellB a q₀ u₀ : ℝ)|)) * ε * M ^ 2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ hAB_pos]
      linarith
    have h2pos : (0 : ℝ) < 2 * ε * M ^ 2 := by positivity
    dsimp [C_F]; linarith
  have hF_ge1 : (1 : ℝ) ≤ (F : ℝ) ^ 2 := by
    have h1 := (splitPellNormQuartic_ne_zero_and_one_le_abs ha hb hab hq₀ u₀ v₀ hst_ne).2
    have hr1 : (1 : ℝ) ≤ |(F : ℝ)| := by exact_mod_cast h1
    rw [← sq_abs]
    exact one_le_pow₀ hr1
  have hk1_le : |(k₁ : ℝ)| ≤ C_F * M := by
    have hk1_3 : |(k₁ : ℝ)| ^ 3 ≤ C_F * M ^ 2 := by
      calc |(k₁ : ℝ)| ^ 3 ≤ |(k₁ : ℝ)| ^ 3 * (F : ℝ) ^ 2 :=
            le_mul_of_one_le_right (by positivity) hF_ge1
        _ ≤ C_F * ε * M ^ 2 := le_of_lt hk1_F_lt
        _ ≤ C_F * 1 * M ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hε_le1 (by positivity)) (sq_nonneg M)
        _ = C_F * M ^ 2 := by ring
    have hCF_ge1 : (1 : ℝ) ≤ C_F := le_of_lt hCF_gt1
    have hCF2M : (1 : ℝ) ≤ C_F ^ 2 * M := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ C_F ^ 2 * M := mul_le_mul (one_le_pow₀ hCF_ge1) hM_ge1 zero_le_one (by positivity)
    have h3 : |(k₁ : ℝ)| ^ 3 ≤ (C_F * M) ^ 3 := by
      calc |(k₁ : ℝ)| ^ 3 ≤ (C_F * M ^ 2) * 1 := by rw [mul_one]; exact hk1_3
        _ ≤ (C_F * M ^ 2) * (C_F ^ 2 * M) :=
            mul_le_mul_of_nonneg_left hCF2M (by positivity)
        _ = (C_F * M) ^ 3 := by ring
    by_contra hgt; push Not at hgt
    have : (C_F * M) ^ 3 < |(k₁ : ℝ)| ^ 3 :=
      pow_lt_pow_left₀ hgt (by positivity) (by decide)
    linarith
  refine ⟨s, t, hcop_st, hst_ne, ?_, ?_⟩
  · have hq_le : |(q : ℝ)| ≤ C_F * C_Q * M ^ 3 := by
      calc |(q : ℝ)| ≤ |(k₂ : ℝ)| * |(q : ℝ)| :=
            le_mul_of_one_le_left (abs_nonneg _) hk2_ge1
        _ = |(k₁ : ℝ)| * |(splitPellConicQ a b q₀ u₀ v₀ s t : ℝ)| := hkQ_abs
        _ ≤ (C_F * M) * (C_Q * M ^ 2) :=
            mul_le_mul hk1_le hQ_le (abs_nonneg _) (by positivity)
        _ = C_F * C_Q * M ^ 3 := by ring
    have hCB_ge : C_F * C_Q ≤ C_B := by
      dsimp [C_B]; linarith [lt_trans zero_lt_one hCF_gt1]
    exact le_trans hq_le (mul_le_mul_of_nonneg_right hCB_ge (by positivity))
  · have hF2 : (F : ℝ) ^ 2 < (C_B * Real.sqrt ε * M) ^ 2 := by
      have h1 : (F : ℝ) ^ 2 ≤ |(k₁ : ℝ)| ^ 3 * (F : ℝ) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hk1_ge1)
      have hCF_le_CB2 : C_F ≤ C_B ^ 2 := by
        have hCF_le_CB : C_F ≤ C_B := by
          dsimp [C_B]
          exact le_mul_of_one_le_right (by positivity) (by linarith)
        calc C_F ≤ C_B := hCF_le_CB
          _ ≤ C_B ^ 2 := by
              rw [sq]; exact le_mul_of_one_le_right (by positivity) (le_of_lt hCB_gt1)
      calc (F : ℝ) ^ 2 < C_F * ε * M ^ 2 := lt_of_le_of_lt h1 hk1_F_lt
        _ ≤ C_B ^ 2 * ε * M ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCF_le_CB2 (le_of_lt hε_pos)) (sq_nonneg M)
        _ = (C_B * Real.sqrt ε * M) ^ 2 := by
            rw [mul_pow (C_B * Real.sqrt ε) M, mul_pow C_B (Real.sqrt ε),
              Real.sq_sqrt (le_of_lt hε_pos)]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rwa [sq_abs])

/-- **Split-Pell Pencil Single-Conic Cubic Super-Liouville Barrier**:
for every biquadratic pair `(√a, √b)` and every nontrivial pencil basepoint `(q₀, u₀, v₀)`
(`q₀ ≠ 0`, `u₀ ≠ 0 ∨ v₀ ≠ 0`), there exists `K₀ > 0` such that for every `0 < ε ≤ 1` and every
integer point `(q, p₁, p₂)` (`q ≠ 0`) on `A (p₁² - a q²) + B (p₂² - b q²) = 0` with
`|((p₁² - a q²)(p₂² - b q²) : ℝ)| < ε |(q : ℝ)|` and `K₀ ≤ |(q : ℝ)|`, there exist a rational
`r : ℚ` and signs `e₁, e₂ ∈ {-1, 1}` satisfying
`|(q : ℝ)| ≤ K₀ * (r.den : ℝ) ^ 3` and
`|(r : ℝ) - splitPellRoot a b q₀ u₀ v₀ e₁ e₂| < K₀ * Real.sqrt ε / (r.den : ℝ) ^ 3`. -/
theorem splitPellConic_super_liouville_cubic_barrier {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {q₀ u₀ v₀ : ℤ} (hq₀ : q₀ ≠ 0) (huv : u₀ ≠ 0 ∨ v₀ ≠ 0) :
    ∃ K₀ > (0 : ℝ),
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ {q p₁ p₂ : ℤ}, q ≠ 0 →
        splitPellA b q₀ v₀ * (p₁ ^ 2 - (a : ℤ) * q ^ 2) +
          splitPellB a q₀ u₀ * (p₂ ^ 2 - (b : ℤ) * q ^ 2) = 0 →
        K₀ ≤ |(q : ℝ)| →
        |(((p₁ ^ 2 - (a : ℤ) * q ^ 2) * (p₂ ^ 2 - (b : ℤ) * q ^ 2) : ℤ) : ℝ)| <
          ε * |(q : ℝ)| →
        ∃ (r : ℚ) (e₁ e₂ : ℤ),
          (e₁ = 1 ∨ e₁ = -1) ∧ (e₂ = 1 ∨ e₂ = -1) ∧
          |(q : ℝ)| ≤ K₀ * (r.den : ℝ) ^ 3 ∧
          |(r : ℝ) - splitPellRoot a b q₀ u₀ v₀ (e₁ : ℝ) (e₂ : ℝ)| <
            K₀ * Real.sqrt ε / (r.den : ℝ) ^ 3 := by
  obtain ⟨C_B, hCB_gt1, hred⟩ := splitPellConic_reduced_defect_bounds ha hb hab hq₀ huv
  obtain ⟨δ₀, hδ₀_pos, hsep⟩ := splitPellNormQuartic_cubic_sep ha hb hab hq₀ huv
  have hβp_ne := splitPell_denom_ne_zero ha hb hab hq₀ u₀ v₀ (e₂ := 1) (Or.inl rfl)
  have hβm_ne := splitPell_denom_ne_zero ha hb hab hq₀ u₀ v₀ (e₂ := -1) (Or.inr rfl)
  let β_min : ℝ := min |(v₀ : ℝ) + ((1 : ℤ) : ℝ) * (q₀ : ℝ) * Real.sqrt (b : ℝ)|
    |(v₀ : ℝ) + ((-1 : ℤ) : ℝ) * (q₀ : ℝ) * Real.sqrt (b : ℝ)|
  have hβ_min_pos : 0 < β_min := lt_min (abs_pos.mpr hβp_ne) (abs_pos.mpr hβm_ne)
  let α_max : ℝ := 1 + |(u₀ : ℝ)| + |(q₀ : ℝ)| * Real.sqrt (a : ℝ)
  have hα_max_pos : 0 < α_max := by dsimp [α_max]; positivity
  let R_mt : ℝ := 1 + 2 * α_max / β_min
  have hR_mt_ge1 : 1 ≤ R_mt := by
    dsimp [R_mt]; linarith [div_pos (mul_pos two_pos hα_max_pos) hβ_min_pos]
  let M_thr : ℝ := 2 * C_B / (δ₀ * β_min) + 1
  have hM_thr_gt1 : 1 < M_thr := by
    dsimp [M_thr]
    have : 0 < 2 * C_B / (δ₀ * β_min) :=
      div_pos (mul_pos two_pos (lt_trans zero_lt_one hCB_gt1)) (mul_pos hδ₀_pos hβ_min_pos)
    linarith
  let K₀ : ℝ := C_B * R_mt ^ 3 * M_thr ^ 3 + C_B / (δ₀ * β_min) + 1
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨K₀, hK₀_pos, ?_⟩
  intro ε hε_pos hε_le1 q p₁ p₂ hq hconic hq_ge hdef
  obtain ⟨s, t, hcop_st, hst_ne, hq_le_M3, hF_lt⟩ :=
    hred hε_pos hε_le1 hq hconic hdef
  let M : ℝ := max |(s : ℝ)| |(t : ℝ)|
  have hM_ge1 : 1 ≤ M := by
    rcases hst_ne with hs | ht
    · exact le_trans (by exact_mod_cast (show (1 : ℤ) ≤ |s| by have := abs_pos.mpr hs; omega))
        (le_max_left _ _)
    · exact le_trans (by exact_mod_cast (show (1 : ℤ) ≤ |t| by have := abs_pos.mpr ht; omega))
        (le_max_right _ _)
  have hM_ge_thr : M_thr ≤ M := by
    by_contra hlt; push Not at hlt
    have hM3 : M ^ 3 < M_thr ^ 3 := pow_lt_pow_left₀ hlt (by positivity) (by decide)
    have h1 : C_B * M ^ 3 < C_B * M_thr ^ 3 :=
      mul_lt_mul_of_pos_left hM3 (lt_trans zero_lt_one hCB_gt1)
    have h2 : C_B * M_thr ^ 3 ≤ C_B * R_mt ^ 3 * M_thr ^ 3 := by
      have : C_B ≤ C_B * R_mt ^ 3 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR_mt_ge1)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h3 : C_B * R_mt ^ 3 * M_thr ^ 3 < K₀ := by
      dsimp [K₀]
      have : 0 < C_B / (δ₀ * β_min) :=
        div_pos (lt_trans zero_lt_one hCB_gt1) (mul_pos hδ₀_pos hβ_min_pos)
      linarith
    linarith
  obtain ⟨e₁, e₂, he₁, he₂, hL_sep⟩ := hsep s t
  let L := splitPellLinearForm a b q₀ u₀ v₀ (e₁ : ℝ) (e₂ : ℝ) s t
  have hL_lt : |L| < C_B * Real.sqrt ε / (δ₀ * M ^ 2) := by
    rw [lt_div_iff₀ (mul_pos hδ₀_pos (pow_pos (lt_of_lt_of_le zero_lt_one hM_ge1) 2))]
    have h1 : M * (|L| * (δ₀ * M ^ 2)) = δ₀ * M ^ 3 * |L| := by ring
    have h2 : M * (C_B * Real.sqrt ε) = C_B * Real.sqrt ε * M := by ring
    apply lt_of_mul_lt_mul_left _ (le_trans zero_le_one hM_ge1)
    rw [h1, h2]
    exact lt_of_le_of_lt hL_sep hF_lt
  let β_e : ℝ := (v₀ : ℝ) + (e₂ : ℝ) * (q₀ : ℝ) * Real.sqrt (b : ℝ)
  let α_e : ℝ := (u₀ : ℝ) + (e₁ : ℝ) * (q₀ : ℝ) * Real.sqrt (a : ℝ)
  have hβ_ge : β_min ≤ |β_e| := by
    dsimp [β_min, β_e]
    rcases he₂ with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hα_le : |α_e| ≤ α_max := by
    dsimp [α_e, α_max]
    have he1_abs : |(e₁ : ℝ)| = 1 := by rcases he₁ with rfl | rfl <;> norm_num
    calc |(u₀ : ℝ) + (e₁ : ℝ) * (q₀ : ℝ) * Real.sqrt (a : ℝ)|
        ≤ |(u₀ : ℝ)| + |(e₁ : ℝ) * (q₀ : ℝ) * Real.sqrt (a : ℝ)| := abs_add_le _ _
      _ = |(u₀ : ℝ)| + |(q₀ : ℝ)| * Real.sqrt (a : ℝ) := by
          rw [abs_mul, abs_mul, he1_abs, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ 1 + |(u₀ : ℝ)| + |(q₀ : ℝ)| * Real.sqrt (a : ℝ) := by linarith
  have hL_half : |L| < (β_min / 2) * M := by
    have hsqrt_le1 : Real.sqrt ε ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hε_le1
    have hM3_gt : 2 * C_B / (δ₀ * β_min) < M ^ 3 := by
      calc 2 * C_B / (δ₀ * β_min) < M_thr := by dsimp [M_thr]; linarith
        _ ≤ M := hM_ge_thr
        _ ≤ M ^ 3 := le_self_pow₀ hM_ge1 (by decide)
    have h2CB : 2 * C_B < M ^ 3 * (δ₀ * β_min) :=
      (div_lt_iff₀ (mul_pos hδ₀_pos hβ_min_pos)).mp hM3_gt
    have hstep : C_B * Real.sqrt ε / (δ₀ * M ^ 2) < (β_min / 2) * M := by
      rw [div_lt_iff₀ (mul_pos hδ₀_pos (pow_pos (lt_of_lt_of_le zero_lt_one hM_ge1) 2))]
      have hc1 : C_B * Real.sqrt ε ≤ C_B :=
        mul_le_of_le_one_right (by positivity) hsqrt_le1
      linarith
    exact lt_trans hL_lt hstep
  have hM_le_Rt : M ≤ R_mt * |(t : ℝ)| := by
    by_cases hMt : M = |(t : ℝ)|
    · rw [hMt]; exact le_mul_of_one_le_left (abs_nonneg _) hR_mt_ge1
    · have hMs : M = |(s : ℝ)| := by
        rcases max_cases |(s : ℝ)| |(t : ℝ)| with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact h1
        · exact False.elim (hMt h2)
      have hβs : β_min * M ≤ |L| + α_max * |(t : ℝ)| := by
        calc β_min * M ≤ |β_e| * |(s : ℝ)| := by
              rw [hMs]; exact mul_le_mul_of_nonneg_right hβ_ge (abs_nonneg _)
          _ = |β_e * (s : ℝ)| := (abs_mul _ _).symm
          _ = |L + α_e * (t : ℝ)| := by
              dsimp [L, splitPellLinearForm, β_e, α_e]; ring_nf
          _ ≤ |L| + |α_e * (t : ℝ)| := abs_add_le _ _
          _ = |L| + |α_e| * |(t : ℝ)| := by rw [abs_mul]
          _ ≤ |L| + α_max * |(t : ℝ)| :=
              add_le_add_right (mul_le_mul_of_nonneg_right hα_le (abs_nonneg _)) _
      have hhalf : (β_min / 2) * M ≤ α_max * |(t : ℝ)| := by linarith
      have hdiv : M ≤ (2 * α_max / β_min) * |(t : ℝ)| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hβ_min_pos]; linarith
      dsimp [R_mt]
      calc M ≤ (2 * α_max / β_min) * |(t : ℝ)| := hdiv
        _ ≤ (1 + 2 * α_max / β_min) * |(t : ℝ)| := by linarith [abs_nonneg (t : ℝ)]
  have ht_pos_abs : 0 < |(t : ℝ)| := by
    by_contra ht0; push Not at ht0
    have htz : |(t : ℝ)| = 0 := le_antisymm ht0 (abs_nonneg _)
    rw [htz, mul_zero] at hM_le_Rt; linarith
  have ht_ne : t ≠ 0 := fun h0 => ne_of_gt ht_pos_abs (by simp [h0])
  let s' : ℤ := if 0 < t then s else -s
  let t' : ℤ := if 0 < t then t else -t
  have ht'_ge1 : 1 ≤ t' := by dsimp [t']; split_ifs <;> omega
  have hcop_st' : Int.gcd s' t' = 1 := by
    dsimp [s', t']; split_ifs
    · exact hcop_st
    · simpa using hcop_st
  let r : ℚ := (s' : ℚ) / (t' : ℚ)
  have hr_den_real : (r.den : ℝ) = |(t : ℝ)| := by
    have h1_int : (r.den : ℤ) = t' := rat_div_coprime_den_eq hcop_st' ht'_ge1
    have h1 : (r.den : ℝ) = (t' : ℝ) := by exact_mod_cast h1_int
    rw [h1]; dsimp [t']
    split_ifs with hp
    · exact (abs_of_pos (by exact_mod_cast hp)).symm
    · have hneg : (t : ℝ) < 0 := by exact_mod_cast (show t < 0 by omega)
      push_cast; exact (abs_of_neg hneg).symm
  have hr_val : (r : ℝ) = (s : ℝ) / (t : ℝ) := by
    dsimp [r, s', t']; push_cast; split_ifs
    · rfl
    · push_cast; rw [neg_div_neg_eq]
  refine ⟨r, e₁, e₂, he₁, he₂, ?_, ?_⟩
  · rw [hr_den_real]
    have hM3 : M ^ 3 ≤ R_mt ^ 3 * |(t : ℝ)| ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hM_le_Rt 3
    have h1 : |(q : ℝ)| ≤ (C_B * R_mt ^ 3) * |(t : ℝ)| ^ 3 := by
      calc |(q : ℝ)| ≤ C_B * M ^ 3 := hq_le_M3
        _ ≤ C_B * (R_mt ^ 3 * |(t : ℝ)| ^ 3) :=
            mul_le_mul_of_nonneg_left hM3 (by positivity)
        _ = (C_B * R_mt ^ 3) * |(t : ℝ)| ^ 3 := by ring
    have h2 : C_B * R_mt ^ 3 ≤ K₀ := by
      have hcr_le : C_B * R_mt ^ 3 ≤ C_B * R_mt ^ 3 * M_thr ^ 3 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_of_lt hM_thr_gt1))
      have hdiv_pos : 0 < C_B / (δ₀ * β_min) :=
        div_pos (lt_trans zero_lt_one hCB_gt1) (mul_pos hδ₀_pos hβ_min_pos)
      dsimp [K₀]; linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
  · rw [hr_val, hr_den_real]
    have hβ_ne : β_e ≠ 0 := fun h0 => by rw [h0, abs_zero] at hβ_ge; linarith
    have ht_real_ne : (t : ℝ) ≠ 0 := by exact_mod_cast ht_ne
    have hdiff : (s : ℝ) / (t : ℝ) - splitPellRoot a b q₀ u₀ v₀ (e₁ : ℝ) (e₂ : ℝ) =
        L / (β_e * (t : ℝ)) := by
      dsimp [splitPellRoot, L, splitPellLinearForm, β_e, α_e]
      change (s : ℝ) / (t : ℝ) - α_e / β_e = (β_e * (s : ℝ) - α_e * (t : ℝ)) / (β_e * (t : ℝ))
      rw [div_sub_div _ _ ht_real_ne hβ_ne,
        div_eq_div_iff (mul_ne_zero ht_real_ne hβ_ne) (mul_ne_zero hβ_ne ht_real_ne)]
      ring
    rw [hdiff, abs_div, abs_mul]
    have hdenom : δ₀ * β_min * |(t : ℝ)| ^ 3 ≤ (|β_e| * |(t : ℝ)|) * (δ₀ * M ^ 2) := by
      have ht2 : |(t : ℝ)| ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
      have hbt : β_min * |(t : ℝ)| ^ 3 ≤ |β_e| * |(t : ℝ)| * M ^ 2 := by
        calc β_min * |(t : ℝ)| ^ 3 = (β_min * |(t : ℝ)|) * |(t : ℝ)| ^ 2 := by ring
          _ ≤ (|β_e| * |(t : ℝ)|) * M ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hβ_ge (abs_nonneg _)) ht2
                (sq_nonneg _) (by positivity)
      calc δ₀ * β_min * |(t : ℝ)| ^ 3 = δ₀ * (β_min * |(t : ℝ)| ^ 3) := by ring
        _ ≤ δ₀ * (|β_e| * |(t : ℝ)| * M ^ 2) :=
            mul_le_mul_of_nonneg_left hbt (le_of_lt hδ₀_pos)
        _ = (|β_e| * |(t : ℝ)|) * (δ₀ * M ^ 2) := by ring
    have hbt_pos : 0 < |β_e| * |(t : ℝ)| :=
      mul_pos (lt_of_lt_of_le hβ_min_pos hβ_ge) ht_pos_abs
    have hstep1 : |L| / (|β_e| * |(t : ℝ)|) <
        (C_B * Real.sqrt ε) / ((|β_e| * |(t : ℝ)|) * (δ₀ * M ^ 2)) := by
      calc |L| / (|β_e| * |(t : ℝ)|)
          < (C_B * Real.sqrt ε / (δ₀ * M ^ 2)) / (|β_e| * |(t : ℝ)|) :=
            div_lt_div_of_pos_right hL_lt hbt_pos
        _ = (C_B * Real.sqrt ε) / ((|β_e| * |(t : ℝ)|) * (δ₀ * M ^ 2)) := by
            rw [div_div, mul_comm (δ₀ * M ^ 2)]
    have hstep2 :
        (C_B * Real.sqrt ε) / ((|β_e| * |(t : ℝ)|) * (δ₀ * M ^ 2)) ≤
          ((C_B / (δ₀ * β_min)) * Real.sqrt ε) / |(t : ℝ)| ^ 3 := by
      calc (C_B * Real.sqrt ε) / ((|β_e| * |(t : ℝ)|) * (δ₀ * M ^ 2))
          ≤ (C_B * Real.sqrt ε) / (δ₀ * β_min * |(t : ℝ)| ^ 3) :=
            div_le_div_of_nonneg_left (by positivity)
              (mul_pos (mul_pos hδ₀_pos hβ_min_pos) (pow_pos ht_pos_abs 3)) hdenom
        _ = ((C_B / (δ₀ * β_min)) * Real.sqrt ε) / |(t : ℝ)| ^ 3 := by
            rw [div_mul_eq_mul_div, div_div]
    have hK_lt : C_B / (δ₀ * β_min) < K₀ := by
      dsimp [K₀]
      have : 0 < C_B * R_mt ^ 3 * M_thr ^ 3 := by positivity
      linarith
    have hstep3 :
        ((C_B / (δ₀ * β_min)) * Real.sqrt ε) / |(t : ℝ)| ^ 3 <
          (K₀ * Real.sqrt ε) / |(t : ℝ)| ^ 3 :=
      div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_right hK_lt (Real.sqrt_pos.mpr hε_pos))
        (pow_pos ht_pos_abs 3)
    exact lt_trans (lt_of_lt_of_le hstep1 hstep2) hstep3

private lemma not_isSquare_two_three_six :
    ¬ IsSquare (2 : ℕ) ∧ ¬ IsSquare (3 : ℕ) ∧ ¬ IsSquare (2 * 3 : ℕ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    rcases k with _ | _ | _ | k
    all_goals simp [Nat.add_mul, Nat.mul_add] at hk
    omega
  · rintro ⟨k, hk⟩
    rcases k with _ | _ | _ | k
    all_goals simp [Nat.add_mul, Nat.mul_add] at hk
    omega
  · rintro ⟨k, hk⟩
    rcases k with _ | _ | _ | k
    all_goals simp [Nat.add_mul, Nat.mul_add] at hk
    omega

/-- **Pencil-Slope Escape on `(√2, √3)` under Sub-Cubic Irrationality**:
for every nontrivial split-Pell conic basepoint `(q₀, u₀, v₀)` (`q₀ ≠ 0`, `u₀ ≠ 0 ∨ v₀ ≠ 0`), if
none of the four degree-4 biquadratic roots `splitPellRoot 2 3 q₀ u₀ v₀ (±1) (±1) ∈ ℚ(√2, √3)`
admits cubic super-Liouville rational approximations (`o(1 / r.den³)`), then there exist `ε₀ > 0`
and `Q_min : ℕ` such that every integer solution `(q, p₁, p₂)` on the conic with `Q_min ≤ q.natAbs`
satisfies `ε₀ * |(q : ℝ)| ≤ |((p₁² - 2 q²)(p₂² - 3 q²) : ℝ)|`. -/
theorem sqrt2_sqrt3_pencil_conic_escape_of_subcubic_irrationality
    {q₀ u₀ v₀ : ℤ} (hq₀ : q₀ ≠ 0) (huv : u₀ ≠ 0 ∨ v₀ ≠ 0)
    (hsub : ∀ e₁ e₂ : ℤ, (e₁ = 1 ∨ e₁ = -1) → (e₂ = 1 ∨ e₂ = -1) →
      ∃ η > (0 : ℝ), ∃ T₀ : ℕ, ∀ r : ℚ, T₀ ≤ r.den →
        η / (r.den : ℝ) ^ 3 ≤ |(r : ℝ) - splitPellRoot 2 3 q₀ u₀ v₀ (e₁ : ℝ) (e₂ : ℝ)|) :
    ∃ ε₀ > (0 : ℝ), ∃ Q_min : ℕ,
      ∀ {q p₁ p₂ : ℤ}, Q_min ≤ q.natAbs →
        splitPellA 3 q₀ v₀ * (p₁ ^ 2 - 2 * q ^ 2) +
          splitPellB 2 q₀ u₀ * (p₂ ^ 2 - 3 * q ^ 2) = 0 →
        ε₀ * |(q : ℝ)| ≤ |(((p₁ ^ 2 - 2 * q ^ 2) * (p₂ ^ 2 - 3 * q ^ 2) : ℤ) : ℝ)| := by
  obtain ⟨h2, h3, h6⟩ := not_isSquare_two_three_six
  obtain ⟨K₀, hK₀_pos, hbar⟩ :=
    splitPellConic_super_liouville_cubic_barrier h2 h3 h6 hq₀ huv
  obtain ⟨η₁, hη₁, T₁, hT₁⟩ := hsub 1 1 (Or.inl rfl) (Or.inl rfl)
  obtain ⟨η₂, hη₂, T₂, hT₂⟩ := hsub 1 (-1) (Or.inl rfl) (Or.inr rfl)
  obtain ⟨η₃, hη₃, T₃, hT₃⟩ := hsub (-1) 1 (Or.inr rfl) (Or.inl rfl)
  obtain ⟨η₄, hη₄, T₄, hT₄⟩ := hsub (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  let η : ℝ := min (min η₁ η₂) (min η₃ η₄)
  have hη_pos : 0 < η := lt_min (lt_min hη₁ hη₂) (lt_min hη₃ hη₄)
  let T₀ : ℕ := max (max T₁ T₂) (max T₃ T₄)
  let ε₀ : ℝ := min 1 ((η / (2 * K₀)) ^ 2)
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (pow_pos (div_pos hη_pos (by positivity)) 2)
  have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
  let Q_min : ℕ := Nat.ceil (K₀ + K₀ * (T₀ : ℝ) ^ 3) + 1
  refine ⟨ε₀, hε₀_pos, Q_min, ?_⟩
  intro q p₁ p₂ hq_min hconic
  have hq_ne : q ≠ 0 := by
    intro h0
    have hq0_nat : q.natAbs = 0 := by simp [h0]
    have hQ_pos : 1 ≤ Q_min := by dsimp [Q_min]; omega
    omega
  have hq_abs_ge : K₀ + K₀ * (T₀ : ℝ) ^ 3 < |(q : ℝ)| := by
    have h1 : (Q_min : ℝ) ≤ (q.natAbs : ℝ) := by exact_mod_cast hq_min
    have h2 : (q.natAbs : ℝ) = |(q : ℝ)| := by simp
    have hceil : K₀ + K₀ * (T₀ : ℝ) ^ 3 ≤ (Nat.ceil (K₀ + K₀ * (T₀ : ℝ) ^ 3) : ℝ) :=
      Nat.le_ceil _
    dsimp [Q_min] at h1; push_cast at h1; linarith
  have hq_ge_K : K₀ ≤ |(q : ℝ)| := by
    have : 0 ≤ K₀ * (T₀ : ℝ) ^ 3 := by positivity
    linarith
  by_contra hlt; push Not at hlt
  have hconic' :
      splitPellA 3 q₀ v₀ * (p₁ ^ 2 - ((2 : ℕ) : ℤ) * q ^ 2) +
        splitPellB 2 q₀ u₀ * (p₂ ^ 2 - ((3 : ℕ) : ℤ) * q ^ 2) = 0 := by
    simpa using hconic
  have hlt' :
      |(((p₁ ^ 2 - ((2 : ℕ) : ℤ) * q ^ 2) * (p₂ ^ 2 - ((3 : ℕ) : ℤ) * q ^ 2) : ℤ) : ℝ)| <
        ε₀ * |(q : ℝ)| := by
    simpa using hlt
  obtain ⟨r, e₁, e₂, he₁, he₂, hr_den_bd, hr_app⟩ :=
    hbar hε₀_pos hε₀_le1 hq_ne hconic' hq_ge_K hlt'
  have hT_le_den : T₀ ≤ r.den := by
    by_contra hden_lt; push Not at hden_lt
    have hden_le : (r.den : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast (le_of_lt hden_lt)
    have h3 : (r.den : ℝ) ^ 3 ≤ (T₀ : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hden_le 3
    have : |(q : ℝ)| ≤ K₀ * (T₀ : ℝ) ^ 3 :=
      le_trans hr_den_bd (mul_le_mul_of_nonneg_left h3 (le_of_lt hK₀_pos))
    linarith
  have hKsqrt : K₀ * Real.sqrt ε₀ < η := by
    have hsq_le : Real.sqrt ε₀ ≤ η / (2 * K₀) := by
      have h1 : ε₀ ≤ (η / (2 * K₀)) ^ 2 := min_le_right _ _
      calc Real.sqrt ε₀ ≤ Real.sqrt ((η / (2 * K₀)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = η / (2 * K₀) := Real.sqrt_sq (by positivity)
    calc K₀ * Real.sqrt ε₀ ≤ K₀ * (η / (2 * K₀)) :=
          mul_le_mul_of_nonneg_left hsq_le (le_of_lt hK₀_pos)
      _ = η / 2 := by field_simp [ne_of_gt hK₀_pos]
      _ < η := by linarith
  have hden3_pos : (0 : ℝ) < (r.den : ℝ) ^ 3 :=
    pow_pos (by exact_mod_cast r.den_pos) 3
  have happ_eta : |(r : ℝ) - splitPellRoot 2 3 q₀ u₀ v₀ (e₁ : ℝ) (e₂ : ℝ)| <
      η / (r.den : ℝ) ^ 3 :=
    lt_trans hr_app (div_lt_div_of_pos_right hKsqrt hden3_pos)
  rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
  · have hlo := hT₁ r (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT_le_den)
    have hη_le : η ≤ η₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith [div_le_div_of_nonneg_right hη_le (le_of_lt hden3_pos)]
  · have hlo := hT₂ r (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT_le_den)
    have hη_le : η ≤ η₂ := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith [div_le_div_of_nonneg_right hη_le (le_of_lt hden3_pos)]
  · have hlo := hT₃ r (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT_le_den)
    have hη_le : η ≤ η₃ := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith [div_le_div_of_nonneg_right hη_le (le_of_lt hden3_pos)]
  · have hlo := hT₄ r (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT_le_den)
    have hη_le : η ≤ η₄ := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith [div_le_div_of_nonneg_right hη_le (le_of_lt hden3_pos)]

/-! ## Section 2: Universal Ostrowski Numeration Sandwich & Dual Trailing-Zero Valuation Equivalence -/

/-- Structural top-down greedy Ostrowski digit extractor from rank `k` down to `0`. -/
def ostrowskiDigitsAux (b : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, q, m => if m = 0 then q else 0
  | k + 1, q, m =>
      if m = k + 1 then q / cfDen b (k + 1)
      else ostrowskiDigitsAux b k (q % cfDen b (k + 1)) m

/-- Canonical `m`-th Ostrowski digit of `q : ℕ` with respect to partial quotients `b : ℕ → ℕ`. -/
def ostrowskiDigit (b : ℕ → ℕ) (q m : ℕ) : ℕ :=
  ostrowskiDigitsAux b (q + 1) q m

private lemma cfDen_ge_add_two {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ n : ℕ, n + 2 ≤ cfDen b (n + 2)
  | 0 => by
      dsimp [cfDen]
      have h0 := hb 0
      have h1 := hb 1
      have : 1 ≤ b 1 * b 0 := Nat.mul_pos h1 h0
      omega
  | n + 1 => by
      have ih := cfDen_ge_add_two hb n
      have hpos : 1 ≤ cfDen b (n + 1) := (cfDen_pos hb (n + 1)).1
      have hbn : 1 ≤ b (n + 2) := hb (n + 2)
      have hrec : cfDen b (n + 1 + 2) = b (n + 2) * cfDen b (n + 2) + cfDen b (n + 1) := rfl
      have hmul : n + 2 ≤ b (n + 2) * cfDen b (n + 2) :=
        le_trans ih (Nat.le_mul_of_pos_left _ hbn)
      rw [hrec]; omega

private lemma cfDen_le_and_lt_succ {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    (∀ k : ℕ, cfDen b k ≤ cfDen b (k + 1)) ∧
      (∀ k : ℕ, 1 ≤ k → cfDen b k < cfDen b (k + 1)) := by
  have hlt : ∀ k : ℕ, 1 ≤ k → cfDen b k < cfDen b (k + 1) := by
    intro k hk
    rcases k with _ | m
    · omega
    · have hrec : cfDen b (m + 1 + 1) = b (m + 1) * cfDen b (m + 1) + cfDen b m := rfl
      have hpos : 1 ≤ cfDen b m := (cfDen_pos hb m).1
      have hmul : cfDen b (m + 1) ≤ b (m + 1) * cfDen b (m + 1) :=
        Nat.le_mul_of_pos_left _ (hb (m + 1))
      rw [hrec]; omega
  refine ⟨fun k => ?_, hlt⟩
  rcases k with _ | m
  · dsimp [cfDen]; exact hb 0
  · exact le_of_lt (hlt (m + 1) (by omega))

private lemma cfDen_mono {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ {a c : ℕ}, a ≤ c → cfDen b a ≤ cfDen b c := by
  intro a c
  induction c with
  | zero =>
      intro hle
      have ha0 : a = 0 := by omega
      subst ha0; exact le_rfl
  | succ j ih =>
      intro hle
      by_cases haj : a = j + 1
      · subst haj; exact le_rfl
      · exact le_trans (ih (by omega)) ((cfDen_le_and_lt_succ hb).1 j)

private lemma ostrowskiDigitsAux_spec {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ (k q : ℕ), q < cfDen b (k + 1) →
      (∀ m, k < m → ostrowskiDigitsAux b k q m = 0) ∧
      (∑ m ∈ Finset.range (k + 1), ostrowskiDigitsAux b k q m * cfDen b m = q) ∧
      ostrowskiDigitsAux b k q 0 < b 0 ∧
      (∀ m, 1 ≤ m → ostrowskiDigitsAux b k q m ≤ b m) ∧
      (∀ m, ostrowskiDigitsAux b k q (m + 1) = b (m + 1) → ostrowskiDigitsAux b k q m = 0) := by
  intro k
  induction k with
  | zero =>
      intro q hq
      have hq_lt : q < b 0 := by simpa [cfDen] using hq
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro m hm
        dsimp [ostrowskiDigitsAux]
        split_ifs with h0
        · omega
        · rfl
      · simp [ostrowskiDigitsAux, cfDen]
      · simpa [ostrowskiDigitsAux] using hq_lt
      · intro m hm
        dsimp [ostrowskiDigitsAux]
        split_ifs with h0
        · omega
        · omega
      · intro m hm
        dsimp [ostrowskiDigitsAux] at hm
        have := hb (m + 1)
        omega
  | succ j ih =>
      intro q hq
      let Q := cfDen b (j + 1)
      have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (cfDen_pos hb (j + 1)).1
      let d := q / Q
      let r := q % Q
      have hr_lt : r < Q := Nat.mod_lt q hQ_pos
      obtain ⟨hsup_r, hsum_r, hc0_r, hcap_r, hmark_r⟩ := ih r hr_lt
      have hrec : cfDen b (j + 2) = b (j + 1) * Q + cfDen b j := rfl
      have hQj_le : cfDen b j ≤ Q := (cfDen_le_and_lt_succ hb).1 j
      have hd_le : d ≤ b (j + 1) := by
        have hlt_mul : q < (b (j + 1) + 1) * Q := by
          calc q < cfDen b (j + 2) := hq
            _ = b (j + 1) * Q + cfDen b j := hrec
            _ ≤ b (j + 1) * Q + Q := Nat.add_le_add_left hQj_le _
            _ = (b (j + 1) + 1) * Q := by ring
        have hd_lt : d < b (j + 1) + 1 :=
          (Nat.div_lt_iff_lt_mul hQ_pos).mpr hlt_mul
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro m hm
        dsimp [ostrowskiDigitsAux]
        split_ifs with hmj
        · omega
        · exact hsup_r m (by omega)
      · rw [Finset.sum_range_succ]
        have htop : ostrowskiDigitsAux b (j + 1) q (j + 1) * cfDen b (j + 1) = d * Q := by
          dsimp [ostrowskiDigitsAux, d, Q]; simp
        have hlow :
            ∑ x ∈ Finset.range (j + 1), ostrowskiDigitsAux b (j + 1) q x * cfDen b x =
              ∑ x ∈ Finset.range (j + 1), ostrowskiDigitsAux b j r x * cfDen b x := by
          refine Finset.sum_congr rfl (fun x hx => ?_)
          have hne : x ≠ j + 1 := by have := Finset.mem_range.mp hx; omega
          dsimp [ostrowskiDigitsAux, r, Q]
          split_ifs with hxj
          · exact False.elim (hne hxj)
          · rfl
        rw [htop, hlow, hsum_r]
        have hdivmod := Nat.div_add_mod q Q
        dsimp [d, r]; linarith
      · exact hc0_r
      · intro m hm
        dsimp [ostrowskiDigitsAux]
        split_ifs with hmj
        · subst hmj; exact hd_le
        · exact hcap_r m hm
      · intro m hm
        by_cases htop : m + 1 = j + 1
        · have hmj : m = j := by omega
          subst hmj
          have hd_eq : d = b (m + 1) := by
            dsimp [ostrowskiDigitsAux] at hm
            simp at hm
            exact hm
          have hr_lt_prev : r < cfDen b m := by
            have hdivmod := Nat.div_add_mod q Q
            dsimp [d, r, Q] at hd_eq hdivmod hrec ⊢
            have hhq : q < b (m + 1) * cfDen b (m + 1) + cfDen b m := hq
            have h1 : cfDen b (m + 1) * b (m + 1) + q % cfDen b (m + 1) = q := by
              rw [← hd_eq]; exact hdivmod
            have h2 : b (m + 1) * cfDen b (m + 1) = cfDen b (m + 1) * b (m + 1) :=
              Nat.mul_comm _ _
            omega
          dsimp [ostrowskiDigitsAux]
          split_ifs with h1
          · omega
          · rcases m with _ | i
            · have hcf0 : cfDen b 0 = 1 := rfl
              rw [hcf0] at hr_lt_prev
              have hr0 : q % cfDen b 1 = 0 := by dsimp [r, Q] at hr_lt_prev; omega
              simp [ostrowskiDigitsAux, hr0]
            · dsimp [ostrowskiDigitsAux]
              simp only [↓reduceIte]
              exact Nat.div_eq_of_lt hr_lt_prev
        · have hmj_ne : m ≠ j := by omega
          have hm' : ostrowskiDigitsAux b j r (m + 1) = b (m + 1) := by
            simpa [ostrowskiDigitsAux, hmj_ne, r, Q] using hm
          by_cases hgt : j + 1 < m + 1
          · rw [hsup_r (m + 1) (by omega)] at hm'
            have := hb (m + 1); omega
          · have hne2 : m ≠ j + 1 := by omega
            simpa [ostrowskiDigitsAux, hne2, r, Q] using hmark_r m hm'

/-- **Canonical Ostrowski Numeration Theorem**:
for any partial-quotient sequence `b : ℕ → ℕ` with `∀ n, 1 ≤ b n` and every `q : ℕ`, the digits
`c_m = ostrowskiDigit b q m` reconstruct `q = ∑_{m < q + 2} c_m Q_m`, vanish for `m > q + 1`,
satisfy `c_0 < b_0` and `c_m ≤ b_m`, and obey Markov's non-carry exclusion rule
`c_{m+1} = b_{m+1} → c_m = 0`. -/
theorem ostrowskiDigit_spec {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (q : ℕ) :
    (∀ m, q + 1 < m → ostrowskiDigit b q m = 0) ∧
    (∑ m ∈ Finset.range (q + 2), ostrowskiDigit b q m * cfDen b m = q) ∧
    ostrowskiDigit b q 0 < b 0 ∧
    (∀ m, 1 ≤ m → ostrowskiDigit b q m ≤ b m) ∧
    (∀ m, ostrowskiDigit b q (m + 1) = b (m + 1) → ostrowskiDigit b q m = 0) := by
  have hlt : q < cfDen b (q + 2) :=
    lt_of_lt_of_le (by omega) (cfDen_ge_add_two hb q)
  exact ostrowskiDigitsAux_spec hb (q + 1) q hlt

private lemma ostrowskiDigitsAux_eq_of_lt {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ {k k' q : ℕ}, q < cfDen b (k + 1) → k ≤ k' →
      ostrowskiDigitsAux b k' q = ostrowskiDigitsAux b k q := by
  intro k k'
  induction k' with
  | zero =>
      intro q _ hle
      have hk0 : k = 0 := by omega
      subst hk0; rfl
  | succ j ih =>
      intro q hq hle
      by_cases hkj : k = j + 1
      · subst hkj; rfl
      · have hkj_le : k ≤ j := by omega
        have hle_den : cfDen b (k + 1) ≤ cfDen b (j + 1) :=
          cfDen_mono hb (by omega)
        have hq_j : q < cfDen b (j + 1) := lt_of_lt_of_le hq hle_den
        funext m
        dsimp [ostrowskiDigitsAux]
        split_ifs with hm
        · subst hm
          rw [Nat.div_eq_of_lt hq_j]
          exact ((ostrowskiDigitsAux_spec hb k q hq).1 (j + 1) (by omega)).symm
        · rw [Nat.mod_eq_of_lt hq_j]
          exact congrFun (ih hq hkj_le) m

open Classical in
/-- Trailing-zero Ostrowski valuation `v_b(q)`: index of the lowest nonzero Ostrowski digit of `q`. -/
noncomputable def ostrowskiValSeq (b : ℕ → ℕ) (q : ℕ) : ℕ :=
  if h : ∃ m, ostrowskiDigit b q m ≠ 0 then Nat.find h else 0

/-- Trailing-zero Ostrowski valuation `v_α(q)` with respect to the Gauss continued fraction of `α`. -/
noncomputable def ostrowskiVal (α : ℝ) (q : ℕ) : ℕ :=
  ostrowskiValSeq (gaussPQ (Int.fract α)) q

/-- For every `q ≥ 1`, `u = ostrowskiValSeq b q` is the unique lowest nonzero Ostrowski digit index
and forces the strict Markov non-carry cap `c_{u+1} + 1 ≤ b_{u+1}`. -/
theorem ostrowskiValSeq_spec {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) {q : ℕ} (hq : 1 ≤ q) :
    let u := ostrowskiValSeq b q
    1 ≤ ostrowskiDigit b q u ∧
      (∀ m < u, ostrowskiDigit b q m = 0) ∧
      ostrowskiDigit b q (u + 1) + 1 ≤ b (u + 1) := by
  classical
  obtain ⟨_, hsum, _, hcap, hmark⟩ := ostrowskiDigit_spec hb q
  have hex : ∃ m, ostrowskiDigit b q m ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ m ∈ Finset.range (q + 2), ostrowskiDigit b q m * cfDen b m = 0 :=
      Finset.sum_eq_zero (fun m _ => by rw [hall m, zero_mul])
    rw [hsum] at h0; omega
  have hu_ne_and_min :
      ostrowskiDigit b q (ostrowskiValSeq b q) ≠ 0 ∧
        ∀ m < ostrowskiValSeq b q, ostrowskiDigit b q m = 0 := by
    dsimp [ostrowskiValSeq]
    split_ifs with h
    · refine ⟨Nat.find_spec h, fun m hm => ?_⟩
      by_contra hne
      exact Nat.find_min h hm hne
    · exact False.elim (h hex)
  have hnext_le : ostrowskiDigit b q (ostrowskiValSeq b q + 1) ≤ b (ostrowskiValSeq b q + 1) :=
    hcap _ (by omega)
  have hnext_ne : ostrowskiDigit b q (ostrowskiValSeq b q + 1) ≠ b (ostrowskiValSeq b q + 1) :=
    fun heq => hu_ne_and_min.1 (hmark _ heq)
  exact ⟨Nat.pos_of_ne_zero hu_ne_and_min.1, hu_ne_and_min.2, by omega⟩

private lemma ostrowskiDigitsAux_zero :
    ∀ (b : ℕ → ℕ) (k m : ℕ), ostrowskiDigitsAux b k 0 m = 0
  | _, 0, m => by dsimp [ostrowskiDigitsAux]; split_ifs <;> rfl
  | b, k + 1, m => by
      dsimp [ostrowskiDigitsAux]
      split_ifs
      · exact Nat.zero_div _
      · exact ostrowskiDigitsAux_zero b k m

/-- Exact evaluation of `ostrowskiValSeq b` at convergent denominators `cfDen b m`. -/
theorem ostrowskiValSeq_cfDen {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    (∀ m, 1 ≤ m → ostrowskiValSeq b (cfDen b m) = m) ∧
      (∀ m, cfDen b (ostrowskiValSeq b (cfDen b m)) = cfDen b m) := by
  have hge1 : ∀ m, 1 ≤ m → ostrowskiValSeq b (cfDen b m) = m := by
    intro m hm
    have hQ_ge1 : 1 ≤ cfDen b m := (cfDen_pos hb m).1
    have hQ_lt : cfDen b m < cfDen b (m + 1) := (cfDen_le_and_lt_succ hb).2 m hm
    have hm_le : m ≤ cfDen b m + 1 := by
      rcases m with _ | j
      · omega
      · rcases j with _ | i
        · omega
        · have hge : i + 2 ≤ cfDen b (i + 1 + 1) := cfDen_ge_add_two hb i
          omega
    have hdig_eq : ostrowskiDigit b (cfDen b m) = ostrowskiDigitsAux b m (cfDen b m) :=
      ostrowskiDigitsAux_eq_of_lt hb hQ_lt hm_le
    rcases m with _ | j
    · omega
    · have hval_at : ∀ x, ostrowskiDigit b (cfDen b (j + 1)) x = if x = j + 1 then 1 else 0 := by
        intro x
        rw [hdig_eq]
        dsimp [ostrowskiDigitsAux]
        split_ifs with hx
        · exact Nat.div_self (lt_of_lt_of_le zero_lt_one hQ_ge1)
        · rw [Nat.mod_self]; exact ostrowskiDigitsAux_zero b j x
      obtain ⟨hu_pos, _, _⟩ := ostrowskiValSeq_spec hb hQ_ge1
      have hne : ostrowskiDigit b (cfDen b (j + 1)) (ostrowskiValSeq b (cfDen b (j + 1))) ≠ 0 := by
        omega
      rw [hval_at] at hne
      split_ifs at hne with hxj
      · exact hxj
      · exact False.elim (hne rfl)
  refine ⟨hge1, fun m => ?_⟩
  rcases m with _ | j
  · have hcf0 : cfDen b 0 = 1 := rfl
    rw [hcf0]
    by_cases hb0 : b 0 = 1
    · have hcf1 : cfDen b 1 = 1 := hb0
      rw [← hcf1, hge1 1 le_rfl]
    · have hb0_ge2 : 2 ≤ b 0 := by have := hb 0; omega
      have h1_lt : 1 < cfDen b 1 := by dsimp [cfDen]; omega
      have hdig0 : ostrowskiDigit b 1 = ostrowskiDigitsAux b 0 1 :=
        ostrowskiDigitsAux_eq_of_lt hb h1_lt (by omega)
      obtain ⟨hu_pos, _, _⟩ := ostrowskiValSeq_spec hb (q := 1) le_rfl
      rw [hdig0] at hu_pos
      dsimp [ostrowskiDigitsAux] at hu_pos
      split_ifs at hu_pos with hu0
      · rw [hu0]; rfl
      · omega
  · rw [hge1 (j + 1) (by omega)]

/-- Signed convergent remainder `δ_n = Q_n · cfReal b - P_n`. -/
noncomputable def cfSignedErr (b : ℕ → ℕ) (n : ℕ) : ℝ :=
  (cfDen b n : ℝ) * cfReal b - (cfNum b n : ℝ)

/-- Unsigned alternating convergent remainder `|δ_n| = (-1)^n (Q_n · cfReal b - P_n)`. -/
noncomputable def cfAbsErr (b : ℕ → ℕ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * cfSignedErr b n

private lemma cfAbsErr_mobius_eq_and_bounds {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (n : ℕ) :
    cfSignedErr b n = (-1 : ℝ) ^ n * cfAbsErr b n ∧
      0 < cfAbsErr b n ∧
      1 / (cfDen b (n + 2) : ℝ) < cfAbsErr b n ∧
      cfAbsErr b n < 1 / (cfDen b (n + 1) : ℝ) := by
  have hsign : cfSignedErr b n = (-1 : ℝ) ^ n * cfAbsErr b n := by
    dsimp [cfAbsErr]
    rw [← mul_assoc, ← pow_add, show n + n = 2 * n by omega, pow_mul]
    norm_num
  let θ : ℝ := cfReal (cfShift b (n + 1))
  have hθ : 0 < θ ∧ θ < 1 := cfReal_pos_and_lt_one (fun k => hb (n + 1 + k))
  have hQn1_pos : (0 : ℝ) < (cfDen b (n + 1) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (n + 1)).1
  have hQn_pos : (0 : ℝ) < (cfDen b n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb n).1
  let D : ℝ := (cfDen b (n + 1) : ℝ) + θ * (cfDen b n : ℝ)
  have hD_pos : 0 < D := add_pos hQn1_pos (mul_pos hθ.1 hQn_pos)
  have hexact : cfAbsErr b n = 1 / D := by
    dsimp [cfAbsErr, cfSignedErr]
    rw [cfReal_mobius hb n]
    change (-1 : ℝ) ^ n *
        ((cfDen b n : ℝ) * (((cfNum b (n + 1) : ℝ) + θ * (cfNum b n : ℝ)) / D) -
          (cfNum b n : ℝ)) = 1 / D
    have hdet : (cfNum b (n + 1) : ℝ) * (cfDen b n : ℝ) -
        (cfNum b n : ℝ) * (cfDen b (n + 1) : ℝ) = (-1 : ℝ) ^ n := by
      have hz := cf_det_alternating b n
      exact_mod_cast hz
    rw [eq_div_iff (ne_of_gt hD_pos)]
    have hmulD :
        ((cfDen b n : ℝ) * (((cfNum b (n + 1) : ℝ) + θ * (cfNum b n : ℝ)) / D) -
            (cfNum b n : ℝ)) * D = (-1 : ℝ) ^ n := by
      dsimp [D]
      have hD_ne : (cfDen b (n + 1) : ℝ) + θ * (cfDen b n : ℝ) ≠ 0 := ne_of_gt hD_pos
      calc ((cfDen b n : ℝ) *
                (((cfNum b (n + 1) : ℝ) + θ * (cfNum b n : ℝ)) /
                  ((cfDen b (n + 1) : ℝ) + θ * (cfDen b n : ℝ))) - (cfNum b n : ℝ)) *
              ((cfDen b (n + 1) : ℝ) + θ * (cfDen b n : ℝ))
          = (cfDen b n : ℝ) * (((cfNum b (n + 1) : ℝ) + θ * (cfNum b n : ℝ)) /
                ((cfDen b (n + 1) : ℝ) + θ * (cfDen b n : ℝ)) *
                ((cfDen b (n + 1) : ℝ) + θ * (cfDen b n : ℝ))) -
              (cfNum b n : ℝ) * ((cfDen b (n + 1) : ℝ) + θ * (cfDen b n : ℝ)) := by ring
        _ = (cfNum b (n + 1) : ℝ) * (cfDen b n : ℝ) -
              (cfNum b n : ℝ) * (cfDen b (n + 1) : ℝ) := by
            rw [div_mul_cancel₀ _ hD_ne]; ring
        _ = (-1 : ℝ) ^ n := hdet
    calc (-1 : ℝ) ^ n *
            ((cfDen b n : ℝ) * (((cfNum b (n + 1) : ℝ) + θ * (cfNum b n : ℝ)) / D) -
              (cfNum b n : ℝ)) * D
        = (-1 : ℝ) ^ n *
            (((cfDen b n : ℝ) * (((cfNum b (n + 1) : ℝ) + θ * (cfNum b n : ℝ)) / D) -
              (cfNum b n : ℝ)) * D) := by ring
      _ = (-1 : ℝ) ^ n * (-1 : ℝ) ^ n := by rw [hmulD]
      _ = 1 := by rw [← pow_add, show n + n = 2 * n by omega, pow_mul]; norm_num
  have hD_gt : (cfDen b (n + 1) : ℝ) < D := by
    dsimp [D]; linarith [mul_pos hθ.1 hQn_pos]
  have hD_lt_Qn2 : D < (cfDen b (n + 2) : ℝ) := by
    have hsum_le : cfDen b (n + 1) + cfDen b n ≤ cfDen b (n + 2) := by
      have hrec : cfDen b (n + 2) = b (n + 1) * cfDen b (n + 1) + cfDen b n := rfl
      have hmul : cfDen b (n + 1) ≤ b (n + 1) * cfDen b (n + 1) :=
        Nat.le_mul_of_pos_left _ (hb (n + 1))
      omega
    have hsum_real : (cfDen b (n + 1) : ℝ) + (cfDen b n : ℝ) ≤ (cfDen b (n + 2) : ℝ) := by
      exact_mod_cast hsum_le
    have hθQ : θ * (cfDen b n : ℝ) < (cfDen b n : ℝ) := by
      calc θ * (cfDen b n : ℝ) < 1 * (cfDen b n : ℝ) :=
            mul_lt_mul_of_pos_right hθ.2 hQn_pos
        _ = (cfDen b n : ℝ) := one_mul _
    dsimp [D]; linarith
  refine ⟨hsign, ?_, ?_, ?_⟩
  · rw [hexact]; exact div_pos one_pos hD_pos
  · rw [hexact]; exact one_div_lt_one_div_of_lt hD_pos hD_lt_Qn2
  · rw [hexact]; exact one_div_lt_one_div_of_lt hQn1_pos hD_gt

private lemma cfAbsErr_rec_and_base (b : ℕ → ℕ) :
    (∀ n : ℕ, cfAbsErr b n = (b (n + 1) : ℝ) * cfAbsErr b (n + 1) + cfAbsErr b (n + 2)) ∧
      cfAbsErr b 0 = cfReal b ∧
      (b 0 : ℝ) * cfAbsErr b 0 + cfAbsErr b 1 = 1 := by
  refine ⟨fun n => ?_, ?_, ?_⟩
  · have hsrec : cfSignedErr b (n + 2) =
        (b (n + 1) : ℝ) * cfSignedErr b (n + 1) + cfSignedErr b n := by
      dsimp [cfSignedErr, cfDen, cfNum]; push_cast; ring
    dsimp [cfAbsErr]
    rw [hsrec, pow_succ (-1 : ℝ) (n + 1), pow_succ (-1 : ℝ) n]
    ring
  · dsimp [cfAbsErr, cfSignedErr, cfDen, cfNum]; ring
  · dsimp [cfAbsErr, cfSignedErr, cfDen, cfNum]; ring

private lemma cfAbsErr_step2_sum_lt {b c : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    (hc : ∀ m, 1 ≤ m → c m ≤ b m) :
    ∀ (J s : ℕ), 1 ≤ s →
      ∑ j ∈ Finset.range J, (c (s + 2 * j) : ℝ) * cfAbsErr b (s + 2 * j) <
        cfAbsErr b (s - 1) := by
  have hle : ∀ (J s : ℕ), 1 ≤ s →
      (∑ j ∈ Finset.range J, (c (s + 2 * j) : ℝ) * cfAbsErr b (s + 2 * j)) +
        cfAbsErr b (s + 2 * J - 1) ≤ cfAbsErr b (s - 1) := by
    intro J
    induction J with
    | zero =>
        intro s _; simp
    | succ i ih =>
        intro s hs
        rw [Finset.sum_range_succ]
        have hpos_step : 0 ≤ cfAbsErr b (s + 2 * i) :=
          le_of_lt (cfAbsErr_mobius_eq_and_bounds hb (s + 2 * i)).2.1
        have hci : (c (s + 2 * i) : ℝ) ≤ (b (s + 2 * i) : ℝ) := by
          exact_mod_cast hc (s + 2 * i) (by omega)
        have hidx1 : (s + 2 * i - 1) + 1 = s + 2 * i := by omega
        have hidx2 : (s + 2 * i - 1) + 2 = s + 2 * (i + 1) - 1 := by omega
        have hrec := (cfAbsErr_rec_and_base b).1 (s + 2 * i - 1)
        rw [hidx1, hidx2] at hrec
        have hterm :
            (c (s + 2 * i) : ℝ) * cfAbsErr b (s + 2 * i) + cfAbsErr b (s + 2 * (i + 1) - 1) ≤
              cfAbsErr b (s + 2 * i - 1) := by
          rw [hrec]
          exact add_le_add (mul_le_mul_of_nonneg_right hci hpos_step) le_rfl
        calc (∑ x ∈ Finset.range i, (c (s + 2 * x) : ℝ) * cfAbsErr b (s + 2 * x) +
                (c (s + 2 * i) : ℝ) * cfAbsErr b (s + 2 * i)) +
              cfAbsErr b (s + 2 * (i + 1) - 1)
            = (∑ x ∈ Finset.range i, (c (s + 2 * x) : ℝ) * cfAbsErr b (s + 2 * x)) +
                ((c (s + 2 * i) : ℝ) * cfAbsErr b (s + 2 * i) +
                  cfAbsErr b (s + 2 * (i + 1) - 1)) := by ring
          _ ≤ (∑ x ∈ Finset.range i, (c (s + 2 * x) : ℝ) * cfAbsErr b (s + 2 * x)) +
                cfAbsErr b (s + 2 * i - 1) := add_le_add le_rfl hterm
          _ ≤ cfAbsErr b (s - 1) := ih s hs
  intro J s hs
  have hpos : 0 < cfAbsErr b (s + 2 * J - 1) :=
    (cfAbsErr_mobius_eq_and_bounds hb (s + 2 * J - 1)).2.1
  linarith [hle J s hs]

private lemma sum_range_two_mul (f : ℕ → ℝ) :
    ∀ K : ℕ, ∑ i ∈ Finset.range (2 * K), f i =
      ∑ j ∈ Finset.range K, (f (2 * j) + f (2 * j + 1))
  | 0 => by simp
  | k + 1 => by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ,
        sum_range_two_mul f k, Finset.sum_range_succ]
      ring

private lemma nearestIntDist_of_signed_unit_interval {z S : ℝ} {P : ℤ} {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hS0 : 0 < S) (hS1 : S < 1)
    (heq : z - (P : ℝ) = ε * S) :
    min S (1 - S) ≤ nearestIntDist z ∧ nearestIntDist z ≤ S := by
  have hup : nearestIntDist z ≤ S := by
    have h1 := nearestIntDist_le_abs_sub_int z P
    rw [heq, abs_mul] at h1
    have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [hε_abs, one_mul, abs_of_pos hS0] at h1
    exact h1
  refine ⟨?_, hup⟩
  unfold nearestIntDist
  let k : ℤ := P - round z
  have hz_sub : z - (round z : ℝ) = (k : ℝ) + ε * S := by
    dsimp [k]; push_cast; linarith
  rw [hz_sub]
  rcases hε with rfl | rfl
  · rw [one_mul]
    by_cases hk0 : k = 0
    · rw [hk0]; simp [abs_of_pos hS0]
    · by_cases hkm1 : k = -1
      · rw [hkm1]; push_cast
        have : |(-1 : ℝ) + S| = 1 - S := by
          rw [show (-1 : ℝ) + S = -(1 - S) by ring, abs_neg, abs_of_pos (by linarith)]
        rw [this]; exact min_le_right _ _
      · have hk_cases : 1 ≤ k ∨ k ≤ -2 := by omega
        rcases hk_cases with hge1 | hle2
        · have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge1
          rw [abs_of_pos (by linarith)]
          exact le_trans (min_le_left _ _) (by linarith)
        · have hk_r : (k : ℝ) ≤ -2 := by exact_mod_cast hle2
          rw [abs_of_neg (by linarith)]
          exact le_trans (min_le_left _ _) (by linarith)
  · rw [neg_one_mul]
    by_cases hk0 : k = 0
    · rw [hk0]; simp [abs_of_pos hS0]
    · by_cases hk1 : k = 1
      · rw [hk1]; push_cast
        rw [show (1 : ℝ) + -S = 1 - S by ring, abs_of_pos (by linarith)]
        exact min_le_right _ _
      · have hk_cases : 2 ≤ k ∨ k ≤ -1 := by omega
        rcases hk_cases with hge2 | hlem1
        · have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge2
          rw [abs_of_pos (by linarith)]
          exact le_trans (min_le_left _ _) (by linarith)
        · have hk_r : (k : ℝ) ≤ -1 := by exact_mod_cast hlem1
          rw [abs_of_neg (by linarith)]
          exact le_trans (min_le_left _ _) (by linarith)

/-- **Universal Ostrowski Sandwich on `cfReal b`**:
for any partial-quotient sequence `b : ℕ → ℕ` (`∀ n, 1 ≤ b n`) and every `q ≥ 1`, setting
`u = ostrowskiValSeq b q` gives
`1 / Q_{u+3} < cfAbsErr b (u + 1) < ‖q · cfReal b‖ < 1 / Q_u`. -/
theorem ostrowski_cfReal_sandwich {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) {q : ℕ} (hq : 1 ≤ q) :
    let u := ostrowskiValSeq b q
    1 / (cfDen b (u + 3) : ℝ) < cfAbsErr b (u + 1) ∧
      cfAbsErr b (u + 1) < nearestIntDist ((q : ℝ) * cfReal b) ∧
      nearestIntDist ((q : ℝ) * cfReal b) < 1 / (cfDen b u : ℝ) := by
  dsimp only
  obtain ⟨hsup, hsum_q, hc0_lt, hcap, _⟩ := ostrowskiDigit_spec hb q
  obtain ⟨hu_pos, hu_min, hnext_cap⟩ := ostrowskiValSeq_spec hb hq
  generalize hu_eq : ostrowskiValSeq b q = u at hu_pos hu_min hnext_cap ⊢
  have hu_le : u ≤ q + 1 := by
    by_contra hgt; push Not at hgt
    have h0 := hsup u hgt
    omega
  let K : ℕ := q + 2
  have hq_ext : ∑ m ∈ Finset.range (u + 2 * K), ostrowskiDigit b q m * cfDen b m = q := by
    rw [show u + 2 * K = (q + 2) + (u + 2 * K - (q + 2)) by dsimp [K]; omega,
      Finset.sum_range_add]
    have htail0 : ∑ x ∈ Finset.range (u + 2 * K - (q + 2)),
        ostrowskiDigit b q (q + 2 + x) * cfDen b (q + 2 + x) = 0 :=
      Finset.sum_eq_zero (fun x _ => by rw [hsup (q + 2 + x) (by omega), zero_mul])
    rw [htail0, add_zero]
    exact hsum_q
  let P_int : ℤ := ∑ m ∈ Finset.range (u + 2 * K),
    (ostrowskiDigit b q m : ℤ) * (cfNum b m : ℤ)
  let E_even : ℝ := ∑ j ∈ Finset.range K,
    (ostrowskiDigit b q (u + 2 * j) : ℝ) * cfAbsErr b (u + 2 * j)
  let E_odd : ℝ := ∑ j ∈ Finset.range K,
    (ostrowskiDigit b q (u + 2 * j + 1) : ℝ) * cfAbsErr b (u + 2 * j + 1)
  let S_u : ℝ := E_even - E_odd
  have hdecomp : (q : ℝ) * cfReal b - (P_int : ℝ) = (-1 : ℝ) ^ u * S_u := by
    have hq_r : (q : ℝ) =
        ∑ m ∈ Finset.range (u + 2 * K), (ostrowskiDigit b q m : ℝ) * (cfDen b m : ℝ) := by
      exact_mod_cast hq_ext.symm
    have hP_r : (P_int : ℝ) =
        ∑ m ∈ Finset.range (u + 2 * K), (ostrowskiDigit b q m : ℝ) * (cfNum b m : ℝ) := by
      dsimp [P_int]; push_cast; rfl
    have hsum1 : (q : ℝ) * cfReal b - (P_int : ℝ) =
        ∑ m ∈ Finset.range (u + 2 * K), (ostrowskiDigit b q m : ℝ) * cfSignedErr b m := by
      rw [hq_r, hP_r, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      dsimp [cfSignedErr]; ring
    rw [hsum1, Finset.sum_range_add]
    have hpre0 : ∑ m ∈ Finset.range u, (ostrowskiDigit b q m : ℝ) * cfSignedErr b m = 0 :=
      Finset.sum_eq_zero (fun m hm => by
        rw [hu_min m (Finset.mem_range.mp hm)]; simp)
    rw [hpre0, zero_add, sum_range_two_mul]
    have hpair :
        ∑ j ∈ Finset.range K,
            ((ostrowskiDigit b q (u + 2 * j) : ℝ) * cfSignedErr b (u + 2 * j) +
              (ostrowskiDigit b q (u + (2 * j + 1)) : ℝ) * cfSignedErr b (u + (2 * j + 1))) =
          ∑ j ∈ Finset.range K,
            (-1 : ℝ) ^ u * ((ostrowskiDigit b q (u + 2 * j) : ℝ) * cfAbsErr b (u + 2 * j) -
              (ostrowskiDigit b q (u + 2 * j + 1) : ℝ) * cfAbsErr b (u + 2 * j + 1)) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [(cfAbsErr_mobius_eq_and_bounds hb (u + 2 * j)).1,
        (cfAbsErr_mobius_eq_and_bounds hb (u + (2 * j + 1))).1]
      have hp1 : (-1 : ℝ) ^ (u + 2 * j) = (-1 : ℝ) ^ u := by
        rw [pow_add, pow_mul]; norm_num
      have hp2 : (-1 : ℝ) ^ (u + (2 * j + 1)) = -((-1 : ℝ) ^ u) := by
        rw [show u + (2 * j + 1) = (u + 2 * j) + 1 by omega, pow_succ, hp1]; ring
      rw [hp1, hp2, show u + (2 * j + 1) = u + 2 * j + 1 by omega]
      ring
    rw [hpair, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hEven_lo : cfAbsErr b u ≤ E_even := by
    have hK_succ : K = (q + 1) + 1 := rfl
    dsimp [E_even]
    rw [hK_succ, Finset.sum_range_succ' _ (q + 1)]
    have htail_nn : 0 ≤ ∑ k ∈ Finset.range (q + 1),
        (ostrowskiDigit b q (u + 2 * (k + 1)) : ℝ) * cfAbsErr b (u + 2 * (k + 1)) :=
      Finset.sum_nonneg (fun k _ => mul_nonneg (Nat.cast_nonneg _)
        (le_of_lt (cfAbsErr_mobius_eq_and_bounds hb _).2.1))
    have hcu1 : (1 : ℝ) ≤ (ostrowskiDigit b q u : ℝ) := by exact_mod_cast hu_pos
    have hdu_pos : 0 < cfAbsErr b u := (cfAbsErr_mobius_eq_and_bounds hb u).2.1
    simp only [Nat.mul_zero, Nat.add_zero]
    calc cfAbsErr b u = 1 * cfAbsErr b u := (one_mul _).symm
      _ ≤ (ostrowskiDigit b q u : ℝ) * cfAbsErr b u :=
          mul_le_mul_of_nonneg_right hcu1 (le_of_lt hdu_pos)
      _ ≤ _ := le_add_of_nonneg_left htail_nn
  have hEven_hi : E_even < (ostrowskiDigit b q u : ℝ) * cfAbsErr b u + cfAbsErr b (u + 1) := by
    have hK_succ : K = (q + 1) + 1 := rfl
    dsimp [E_even]
    rw [hK_succ, Finset.sum_range_succ' _ (q + 1)]
    simp only [Nat.mul_zero, Nat.add_zero]
    have htail :
        ∑ k ∈ Finset.range (q + 1),
            (ostrowskiDigit b q (u + 2 * (k + 1)) : ℝ) * cfAbsErr b (u + 2 * (k + 1)) =
          ∑ k ∈ Finset.range (q + 1),
            (ostrowskiDigit b q ((u + 2) + 2 * k) : ℝ) * cfAbsErr b ((u + 2) + 2 * k) :=
      Finset.sum_congr rfl (fun k _ => by
        rw [show u + 2 * (k + 1) = (u + 2) + 2 * k by omega])
    rw [htail]
    have hlt := cfAbsErr_step2_sum_lt hb hcap (q + 1) (u + 2) (by omega)
    rw [show u + 2 - 1 = u + 1 by omega] at hlt
    linarith
  have hOdd_nn : 0 ≤ E_odd :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _)
      (le_of_lt (cfAbsErr_mobius_eq_and_bounds hb _).2.1))
  have hOdd_hi : E_odd < cfAbsErr b u - cfAbsErr b (u + 1) := by
    have hK_succ : K = (q + 1) + 1 := rfl
    dsimp [E_odd]
    rw [hK_succ, Finset.sum_range_succ' _ (q + 1)]
    simp only [Nat.mul_zero, Nat.add_zero]
    have htail :
        ∑ k ∈ Finset.range (q + 1),
            (ostrowskiDigit b q (u + 2 * (k + 1) + 1) : ℝ) * cfAbsErr b (u + 2 * (k + 1) + 1) =
          ∑ k ∈ Finset.range (q + 1),
            (ostrowskiDigit b q ((u + 3) + 2 * k) : ℝ) * cfAbsErr b ((u + 3) + 2 * k) :=
      Finset.sum_congr rfl (fun k _ => by
        rw [show u + 2 * (k + 1) + 1 = (u + 3) + 2 * k by omega])
    rw [htail]
    have hlt := cfAbsErr_step2_sum_lt hb hcap (q + 1) (u + 3) (by omega)
    rw [show u + 3 - 1 = u + 2 by omega] at hlt
    have hnext_r : (ostrowskiDigit b q (u + 1) : ℝ) ≤ (b (u + 1) : ℝ) - 1 := by
      have : ((ostrowskiDigit b q (u + 1) + 1 : ℕ) : ℝ) ≤ (b (u + 1) : ℝ) := by
        exact_mod_cast hnext_cap
      push_cast at this; linarith
    have hdu1_pos : 0 < cfAbsErr b (u + 1) := (cfAbsErr_mobius_eq_and_bounds hb (u + 1)).2.1
    have hrec_u := (cfAbsErr_rec_and_base b).1 u
    have hmul_le : (ostrowskiDigit b q (u + 1) : ℝ) * cfAbsErr b (u + 1) ≤
        ((b (u + 1) : ℝ) - 1) * cfAbsErr b (u + 1) :=
      mul_le_mul_of_nonneg_right hnext_r (le_of_lt hdu1_pos)
    linarith
  have hSu_lo : cfAbsErr b (u + 1) < S_u := by
    dsimp [S_u]; linarith
  have hSu_hi_gen : S_u < (ostrowskiDigit b q u : ℝ) * cfAbsErr b u + cfAbsErr b (u + 1) := by
    dsimp [S_u]; linarith
  have hsign_pm : (-1 : ℝ) ^ u = 1 ∨ (-1 : ℝ) ^ u = -1 := neg_one_pow_eq_or ℝ u
  have h1_lt_err : 1 / (cfDen b (u + 3) : ℝ) < cfAbsErr b (u + 1) :=
    (cfAbsErr_mobius_eq_and_bounds hb (u + 1)).2.2.1
  refine ⟨h1_lt_err, ?_⟩
  rcases u with _ | u1
  · have hc0_r : (ostrowskiDigit b q 0 : ℝ) ≤ (b 0 : ℝ) - 1 := by
      have : ((ostrowskiDigit b q 0 + 1 : ℕ) : ℝ) ≤ (b 0 : ℝ) := by exact_mod_cast hc0_lt
      push_cast at this; linarith
    have hd0_pos : 0 < cfAbsErr b 0 := (cfAbsErr_mobius_eq_and_bounds hb 0).2.1
    have hbase01 := (cfAbsErr_rec_and_base b).2.2
    have hSu_lt_1mx : S_u < 1 - cfAbsErr b 0 := by
      have hmul0 : (ostrowskiDigit b q 0 : ℝ) * cfAbsErr b 0 ≤ ((b 0 : ℝ) - 1) * cfAbsErr b 0 :=
        mul_le_mul_of_nonneg_right hc0_r (le_of_lt hd0_pos)
      linarith
    have hSu_pos : 0 < S_u := lt_trans (cfAbsErr_mobius_eq_and_bounds hb 1).2.1 hSu_lo
    have hSu_lt1 : S_u < 1 := by linarith
    obtain ⟨hmin_le, _⟩ :=
      nearestIntDist_of_signed_unit_interval hsign_pm hSu_pos hSu_lt1 hdecomp
    have hd1_lt_d0 : cfAbsErr b 1 < cfAbsErr b 0 := by
      have hr0 := (cfAbsErr_rec_and_base b).1 0
      have hb1_ge1 : (1 : ℝ) ≤ (b 1 : ℝ) := by exact_mod_cast hb 1
      have hd1_pos : 0 < cfAbsErr b 1 := (cfAbsErr_mobius_eq_and_bounds hb 1).2.1
      have hd2_pos : 0 < cfAbsErr b 2 := (cfAbsErr_mobius_eq_and_bounds hb 2).2.1
      have : cfAbsErr b 1 ≤ (b 1 : ℝ) * cfAbsErr b 1 :=
        le_mul_of_one_le_left (le_of_lt hd1_pos) hb1_ge1
      linarith
    have hd1_lt_min : cfAbsErr b 1 < min S_u (1 - S_u) :=
      lt_min hSu_lo (by linarith)
    refine ⟨lt_of_lt_of_le hd1_lt_min hmin_le, ?_⟩
    have hcf0 : (cfDen b 0 : ℝ) = 1 := by dsimp [cfDen]; norm_num
    rw [hcf0, div_one]
    exact lt_of_le_of_lt (nearestIntDist_le_half _) (by norm_num)
  · rcases u1 with _ | u2
    · have hc1_r : (ostrowskiDigit b q 1 : ℝ) ≤ (b 1 : ℝ) := by exact_mod_cast hcap 1 le_rfl
      have hd1_pos : 0 < cfAbsErr b 1 := (cfAbsErr_mobius_eq_and_bounds hb 1).2.1
      have hr0 := (cfAbsErr_rec_and_base b).1 0
      have hSu_lt_d0 : S_u < cfAbsErr b 0 := by
        have : (ostrowskiDigit b q 1 : ℝ) * cfAbsErr b 1 ≤ (b 1 : ℝ) * cfAbsErr b 1 :=
          mul_le_mul_of_nonneg_right hc1_r (le_of_lt hd1_pos)
        linarith
      have hd0_lt_inv : cfAbsErr b 0 < 1 / (cfDen b 1 : ℝ) :=
        (cfAbsErr_mobius_eq_and_bounds hb 0).2.2.2
      have hQ1_ge1 : (1 : ℝ) ≤ (cfDen b 1 : ℝ) := by exact_mod_cast (cfDen_pos hb 1).1
      have hinv_le1 : 1 / (cfDen b 1 : ℝ) ≤ 1 :=
        div_le_one_of_le₀ hQ1_ge1 (Nat.cast_nonneg _)
      have hSu_pos : 0 < S_u := lt_trans (cfAbsErr_mobius_eq_and_bounds hb 2).2.1 hSu_lo
      have hSu_lt1 : S_u < 1 := lt_of_lt_of_le (lt_trans hSu_lt_d0 hd0_lt_inv) hinv_le1
      obtain ⟨hmin_le, hnd_le⟩ :=
        nearestIntDist_of_signed_unit_interval hsign_pm hSu_pos hSu_lt1 hdecomp
      have hd2_lt_1md0 : cfAbsErr b 2 < 1 - cfAbsErr b 0 := by
        have hbase01 := (cfAbsErr_rec_and_base b).2.2
        have hb0_ge1 : (1 : ℝ) ≤ (b 0 : ℝ) := by exact_mod_cast hb 0
        have hd0_pos : 0 < cfAbsErr b 0 := (cfAbsErr_mobius_eq_and_bounds hb 0).2.1
        have h1md0_ge_d1 : cfAbsErr b 1 ≤ 1 - cfAbsErr b 0 := by
          have : cfAbsErr b 0 ≤ (b 0 : ℝ) * cfAbsErr b 0 :=
            le_mul_of_one_le_left (le_of_lt hd0_pos) hb0_ge1
          linarith
        have hr1 := (cfAbsErr_rec_and_base b).1 1
        have hb2_ge1 : (1 : ℝ) ≤ (b 2 : ℝ) := by exact_mod_cast hb 2
        have hd2_pos : 0 < cfAbsErr b 2 := (cfAbsErr_mobius_eq_and_bounds hb 2).2.1
        have hd3_pos : 0 < cfAbsErr b 3 := (cfAbsErr_mobius_eq_and_bounds hb 3).2.1
        have : cfAbsErr b 2 ≤ (b 2 : ℝ) * cfAbsErr b 2 :=
          le_mul_of_one_le_left (le_of_lt hd2_pos) hb2_ge1
        linarith
      have hd2_lt_min : cfAbsErr b 2 < min S_u (1 - S_u) :=
        lt_min hSu_lo (by linarith)
      exact ⟨lt_of_lt_of_le hd2_lt_min hmin_le,
        lt_of_le_of_lt hnd_le (lt_trans hSu_lt_d0 hd0_lt_inv)⟩
    · have hcm_r : (ostrowskiDigit b q (u2 + 2) : ℝ) ≤ (b (u2 + 2) : ℝ) := by
        exact_mod_cast hcap (u2 + 2) (by omega)
      have hdm_pos : 0 < cfAbsErr b (u2 + 2) := (cfAbsErr_mobius_eq_and_bounds hb (u2 + 2)).2.1
      have hrec_prev := (cfAbsErr_rec_and_base b).1 (u2 + 1)
      have hSu_lt_prev : S_u < cfAbsErr b (u2 + 1) := by
        have : (ostrowskiDigit b q (u2 + 2) : ℝ) * cfAbsErr b (u2 + 2) ≤
            (b (u2 + 2) : ℝ) * cfAbsErr b (u2 + 2) :=
          mul_le_mul_of_nonneg_right hcm_r (le_of_lt hdm_pos)
        linarith
      have hprev_lt_inv : cfAbsErr b (u2 + 1) < 1 / (cfDen b (u2 + 2) : ℝ) :=
        (cfAbsErr_mobius_eq_and_bounds hb (u2 + 1)).2.2.2
      have hQ_ge2 : (2 : ℝ) ≤ (cfDen b (u2 + 2) : ℝ) := by
        have hnat : u2 + 2 ≤ cfDen b (u2 + 2) := cfDen_ge_add_two hb u2
        exact_mod_cast (show 2 ≤ cfDen b (u2 + 2) by omega)
      have hinv_le_half : 1 / (cfDen b (u2 + 2) : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le two_pos hQ_ge2
      have hSu_pos : 0 < S_u :=
        lt_trans (cfAbsErr_mobius_eq_and_bounds hb (u2 + 3)).2.1 hSu_lo
      have hSu_lt_half : S_u < 1 / 2 :=
        lt_of_lt_of_le (lt_trans hSu_lt_prev hprev_lt_inv) hinv_le_half
      obtain ⟨hmin_le, hnd_le⟩ :=
        nearestIntDist_of_signed_unit_interval hsign_pm hSu_pos (by linarith) hdecomp
      have hmin_eq : min S_u (1 - S_u) = S_u := min_eq_left (by linarith)
      rw [hmin_eq] at hmin_le
      exact ⟨lt_of_lt_of_le hSu_lo hmin_le,
        lt_of_le_of_lt hnd_le (lt_trans hSu_lt_prev hprev_lt_inv)⟩

private lemma fract_irrational_bounds {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) :
    (∀ r : ℚ, (r : ℝ) ≠ Int.fract α) ∧ 0 < Int.fract α ∧ Int.fract α < 1 := by
  have hfirr : ∀ r : ℚ, (r : ℝ) ≠ Int.fract α := by
    intro r hr
    apply hirr (r + (⌊α⌋ : ℚ))
    push_cast
    rw [hr]
    exact Int.fract_add_floor α
  have hf_nn : 0 ≤ Int.fract α := Int.fract_nonneg α
  have hf_pos : 0 < Int.fract α :=
    lt_of_le_of_ne hf_nn (by simpa using hfirr 0)
  exact ⟨hfirr, hf_pos, Int.fract_lt_one α⟩

/-- **Universal Ostrowski Nearest-Integer Sandwich on `ℝ \ ℚ`**:
for **every** irrational `α ∈ ℝ \ ℚ` (with zero `Bad(ℝ)` hypothesis) and **every** `q ≥ 1`, the
Ostrowski trailing-zero valuation `u = ostrowskiVal α q` satisfies the strict two-sided bound
`1 / Q_{u+3}(α) < ‖q α‖ < 1 / Q_u(α)`. -/
theorem ostrowski_nearestIntDist_sandwich {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α)
    {q : ℕ} (hq : 1 ≤ q) :
    let u := ostrowskiVal α q
    1 / (gaussConvDen α (u + 3) : ℝ) < nearestIntDist ((q : ℝ) * α) ∧
      nearestIntDist ((q : ℝ) * α) < 1 / (gaussConvDen α u : ℝ) := by
  obtain ⟨hfirr, hf0, hf1⟩ := fract_irrational_bounds hirr
  let b := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  have hcf : cfReal b = Int.fract α := cfReal_gaussPQ_eq hfirr hf0 hf1
  have hnd_eq : nearestIntDist ((q : ℝ) * α) = nearestIntDist ((q : ℝ) * cfReal b) := by
    rw [hcf]
    have hsplit : (q : ℝ) * α = (q : ℝ) * Int.fract α + (((q : ℤ) * ⌊α⌋ : ℤ) : ℝ) := by
      have h1 := Int.fract_add_floor α
      push_cast
      calc (q : ℝ) * α = (q : ℝ) * (Int.fract α + (⌊α⌋ : ℝ)) := by rw [h1]
        _ = (q : ℝ) * Int.fract α + (q : ℝ) * (⌊α⌋ : ℝ) := by ring
    rw [hsplit, nearestIntDist_add_int]
  obtain ⟨h1, h2, h3⟩ := ostrowski_cfReal_sandwich hb hq
  rw [hnd_eq]
  exact ⟨lt_trans h1 h2, h3⟩

/-- **Universal Dual Ostrowski Product Sandwich on `(ℝ \ ℚ)²`**:
for **every** pair of irrationals `α, β ∈ ℝ \ ℚ` and **every** `q ≥ 1`,
`q / (Q_{v_α(q)+3}(α) · Q_{v_β(q)+3}(β)) < q ‖q α‖ ‖q β‖ < q / (Q_{v_α(q)}(α) · Q_{v_β(q)}(β))`. -/
theorem dual_ostrowski_product_sandwich {α β : ℝ}
    (hα : ∀ r : ℚ, (r : ℝ) ≠ α) (hβ : ∀ r : ℚ, (r : ℝ) ≠ β)
    {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) / ((gaussConvDen α (ostrowskiVal α q + 3) : ℝ) *
        (gaussConvDen β (ostrowskiVal β q + 3) : ℝ)) <
      (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) ∧
    (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) <
      (q : ℝ) / ((gaussConvDen α (ostrowskiVal α q) : ℝ) *
        (gaussConvDen β (ostrowskiVal β q) : ℝ)) := by
  obtain ⟨hα_lo, hα_hi⟩ := ostrowski_nearestIntDist_sandwich hα hq
  obtain ⟨hβ_lo, hβ_hi⟩ := ostrowski_nearestIntDist_sandwich hβ hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hq
  obtain ⟨hfα, hfα0, hfα1⟩ := fract_irrational_bounds hα
  obtain ⟨hfβ, hfβ0, hfβ1⟩ := fract_irrational_bounds hβ
  have hbα := gaussPQ_ge_one hfα hfα0 hfα1
  have hbβ := gaussPQ_ge_one hfβ hfβ0 hfβ1
  have hQα3_pos : (0 : ℝ) < (gaussConvDen α (ostrowskiVal α q + 3) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hbα _).1
  have hQβ3_pos : (0 : ℝ) < (gaussConvDen β (ostrowskiVal β q + 3) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hbβ _).1
  have hprod_lo :
      (1 / (gaussConvDen α (ostrowskiVal α q + 3) : ℝ)) *
          (1 / (gaussConvDen β (ostrowskiVal β q + 3) : ℝ)) <
        nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) :=
    mul_lt_mul'' hα_lo hβ_lo (le_of_lt (div_pos one_pos hQα3_pos))
      (le_of_lt (div_pos one_pos hQβ3_pos))
  have hprod_hi :
      nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) <
        (1 / (gaussConvDen α (ostrowskiVal α q) : ℝ)) *
          (1 / (gaussConvDen β (ostrowskiVal β q) : ℝ)) :=
    mul_lt_mul'' hα_hi hβ_hi (nearestIntDist_nonneg _) (nearestIntDist_nonneg _)
  refine ⟨?_, ?_⟩
  · calc (q : ℝ) / ((gaussConvDen α (ostrowskiVal α q + 3) : ℝ) *
            (gaussConvDen β (ostrowskiVal β q + 3) : ℝ))
        = (q : ℝ) * ((1 / (gaussConvDen α (ostrowskiVal α q + 3) : ℝ)) *
            (1 / (gaussConvDen β (ostrowskiVal β q + 3) : ℝ))) := by ring
      _ < (q : ℝ) * (nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β)) :=
          mul_lt_mul_of_pos_left hprod_lo hq_pos
      _ = (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) := by ring
  · calc (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β)
        = (q : ℝ) * (nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β)) := by ring
      _ < (q : ℝ) * ((1 / (gaussConvDen α (ostrowskiVal α q) : ℝ)) *
            (1 / (gaussConvDen β (ostrowskiVal β q) : ℝ))) :=
          mul_lt_mul_of_pos_left hprod_hi hq_pos
      _ = (q : ℝ) / ((gaussConvDen α (ostrowskiVal α q) : ℝ) *
            (gaussConvDen β (ostrowskiVal β q) : ℝ)) := by ring

/-- **Complete Dual Ostrowski Trailing-Zero Valuation Equivalence on `Bad(ℝ)²`**:
for every badly approximable pair `(α, β) ∈ Bad(ℝ)²`, `LittlewoodPair α β` holds **if and only if**
`liminf_{q → ∞} q / (Q_{v_α(q)}(α) · Q_{v_β(q)}(β)) = 0`. -/
theorem littlewoodPair_bad_iff_dual_ostrowski_valuation {α β : ℝ}
    (hbadα : IsBadlyApproxReal α) (hbadβ : IsBadlyApproxReal β) :
    LittlewoodPair α β ↔
      ∀ ε > (0 : ℝ), ∀ N : ℕ, ∃ q ≥ max N 1,
        (q : ℝ) < ε * (gaussConvDen α (ostrowskiVal α q) : ℝ) *
          (gaussConvDen β (ostrowskiVal β q) : ℝ) := by
  obtain ⟨hα, M_α, _, hMα⟩ := (isBadlyApproxReal_iff_bounded_gaussPQ α).mp hbadα
  obtain ⟨hβ, M_β, _, hMβ⟩ := (isBadlyApproxReal_iff_bounded_gaussPQ β).mp hbadβ
  obtain ⟨hfα, hfα0, hfα1⟩ := fract_irrational_bounds hα
  obtain ⟨hfβ, hfβ0, hfβ1⟩ := fract_irrational_bounds hβ
  have hbα := gaussPQ_ge_one hfα hfα0 hfα1
  have hbβ := gaussPQ_ge_one hfβ hfβ0 hfβ1
  let R : ℝ := ((M_α + 1 : ℕ) : ℝ) ^ 3 * ((M_β + 1 : ℕ) : ℝ) ^ 3
  have hR_pos : 0 < R := by dsimp [R]; positivity
  constructor
  · intro hLP ε hε N
    obtain ⟨q, hq_geN, hq_ge1, hLP_q⟩ := hLP (ε / R) (div_pos hε hR_pos) N
    obtain ⟨hlo, _⟩ := dual_ostrowski_product_sandwich hα hβ hq_ge1
    have hq_lt_div :
        (q : ℝ) / ((gaussConvDen α (ostrowskiVal α q + 3) : ℝ) *
          (gaussConvDen β (ostrowskiVal β q + 3) : ℝ)) < ε / R :=
      lt_trans hlo hLP_q
    have hQα_step : (gaussConvDen α (ostrowskiVal α q + 3) : ℝ) ≤
        ((M_α + 1 : ℕ) : ℝ) ^ 3 * (gaussConvDen α (ostrowskiVal α q) : ℝ) := by
      have hnat := cfDen_add_le_pow_mul hbα hMα (ostrowskiVal α q) 3
      exact_mod_cast hnat
    have hQβ_step : (gaussConvDen β (ostrowskiVal β q + 3) : ℝ) ≤
        ((M_β + 1 : ℕ) : ℝ) ^ 3 * (gaussConvDen β (ostrowskiVal β q) : ℝ) := by
      have hnat := cfDen_add_le_pow_mul hbβ hMβ (ostrowskiVal β q) 3
      exact_mod_cast hnat
    have hQα3_pos : (0 : ℝ) < (gaussConvDen α (ostrowskiVal α q + 3) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hbα _).1
    have hQβ3_pos : (0 : ℝ) < (gaussConvDen β (ostrowskiVal β q + 3) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hbβ _).1
    have hmul_step :
        (gaussConvDen α (ostrowskiVal α q + 3) : ℝ) *
            (gaussConvDen β (ostrowskiVal β q + 3) : ℝ) ≤
          R * ((gaussConvDen α (ostrowskiVal α q) : ℝ) *
            (gaussConvDen β (ostrowskiVal β q) : ℝ)) := by
      calc (gaussConvDen α (ostrowskiVal α q + 3) : ℝ) *
              (gaussConvDen β (ostrowskiVal β q + 3) : ℝ)
          ≤ (((M_α + 1 : ℕ) : ℝ) ^ 3 * (gaussConvDen α (ostrowskiVal α q) : ℝ)) *
              (((M_β + 1 : ℕ) : ℝ) ^ 3 * (gaussConvDen β (ostrowskiVal β q) : ℝ)) :=
            mul_le_mul hQα_step hQβ_step (le_of_lt hQβ3_pos) (by positivity)
        _ = R * ((gaussConvDen α (ostrowskiVal α q) : ℝ) *
              (gaussConvDen β (ostrowskiVal β q) : ℝ)) := by dsimp [R]; ring
    have h1 : (q : ℝ) < (ε / R) *
        ((gaussConvDen α (ostrowskiVal α q + 3) : ℝ) *
          (gaussConvDen β (ostrowskiVal β q + 3) : ℝ)) :=
      (div_lt_iff₀ (mul_pos hQα3_pos hQβ3_pos)).mp hq_lt_div
    have h2 : (ε / R) * ((gaussConvDen α (ostrowskiVal α q + 3) : ℝ) *
          (gaussConvDen β (ostrowskiVal β q + 3) : ℝ)) ≤
        ε * (gaussConvDen α (ostrowskiVal α q) : ℝ) *
          (gaussConvDen β (ostrowskiVal β q) : ℝ) := by
      calc (ε / R) * ((gaussConvDen α (ostrowskiVal α q + 3) : ℝ) *
              (gaussConvDen β (ostrowskiVal β q + 3) : ℝ))
          ≤ (ε / R) * (R * ((gaussConvDen α (ostrowskiVal α q) : ℝ) *
              (gaussConvDen β (ostrowskiVal β q) : ℝ))) :=
            mul_le_mul_of_nonneg_left hmul_step (le_of_lt (div_pos hε hR_pos))
        _ = ε * (gaussConvDen α (ostrowskiVal α q) : ℝ) *
              (gaussConvDen β (ostrowskiVal β q) : ℝ) := by
            field_simp [ne_of_gt hR_pos]
    exact ⟨q, max_le hq_geN hq_ge1, lt_of_lt_of_le h1 h2⟩
  · intro hval ε hε N
    obtain ⟨q, hq_max, hq_lt⟩ := hval ε hε N
    have hq_geN : N ≤ q := le_trans (le_max_left _ _) hq_max
    have hq_ge1 : 1 ≤ q := le_trans (le_max_right _ _) hq_max
    obtain ⟨_, hhi⟩ := dual_ostrowski_product_sandwich hα hβ hq_ge1
    have hQα_pos : (0 : ℝ) < (gaussConvDen α (ostrowskiVal α q) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hbα _).1
    have hQβ_pos : (0 : ℝ) < (gaussConvDen β (ostrowskiVal β q) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hbβ _).1
    have hdiv_lt :
        (q : ℝ) / ((gaussConvDen α (ostrowskiVal α q) : ℝ) *
          (gaussConvDen β (ostrowskiVal β q) : ℝ)) < ε := by
      rw [div_lt_iff₀ (mul_pos hQα_pos hQβ_pos)]
      linarith
    exact ⟨q, hq_geN, hq_ge1, lt_trans hhi hdiv_lt⟩

/-- **Specialization to `(√2, √3)`**: `LittlewoodPair √2 √3` is unconditionally equivalent to the
dual Ostrowski trailing-zero valuation criterion
`∀ ε > 0, ∀ N, ∃ q ≥ max N 1, q < ε · Q_{v_{√2}(q)}(√2) · Q_{v_{√3}(q)}(√3)`. -/
theorem littlewoodPair_sqrt2_sqrt3_iff_dual_ostrowski_valuation :
    LittlewoodPair (Real.sqrt 2) (Real.sqrt 3) ↔
      ∀ ε > (0 : ℝ), ∀ N : ℕ, ∃ q ≥ max N 1,
        (q : ℝ) < ε * (gaussConvDen (Real.sqrt 2) (ostrowskiVal (Real.sqrt 2) q) : ℝ) *
          (gaussConvDen (Real.sqrt 3) (ostrowskiVal (Real.sqrt 3) q) : ℝ) := by
  obtain ⟨h2, h3, _⟩ := not_isSquare_two_three_six
  exact littlewoodPair_bad_iff_dual_ostrowski_valuation
    (by simpa using (isBadlyApproxReal_sqrt h2).2)
    (by simpa using (isBadlyApproxReal_sqrt h3).2)

/-- **Unconditional Cross-Convergent Ostrowski Valuation Forcing on `(ℝ \ ℚ)²`**:
for **any** pair of irrationals `α, β ∈ ℝ \ ℚ` (without requiring `Bad(ℝ)`), if the `β`-Ostrowski
trailing-zero valuation `ostrowskiVal β (gaussConvDen α m)` along the `α`-convergent denominators
is unbounded, then `LittlewoodPair α β` holds unconditionally. -/
theorem littlewoodPair_of_unbounded_cross_convergent_ostrowskiVal {α β : ℝ}
    (hα : ∀ r : ℚ, (r : ℝ) ≠ α) (hβ : ∀ r : ℚ, (r : ℝ) ≠ β)
    (hunb : ∀ V N : ℕ, ∃ m ≥ N, V ≤ ostrowskiVal β (gaussConvDen α m)) :
    LittlewoodPair α β := by
  obtain ⟨hfα, hfα0, hfα1⟩ := fract_irrational_bounds hα
  obtain ⟨hfβ, hfβ0, hfβ1⟩ := fract_irrational_bounds hβ
  have hbα := gaussPQ_ge_one hfα hfα0 hfα1
  have hbβ := gaussPQ_ge_one hfβ hfβ0 hfβ1
  intro ε hε N
  obtain ⟨V, hV⟩ := exists_nat_gt (1 / ε)
  obtain ⟨m, hm_ge, hV_le⟩ := hunb (V + 2) (max N 2)
  have hm_ge2 : 2 ≤ m := le_trans (le_max_right _ _) hm_ge
  have hq_ge_m : m ≤ gaussConvDen α m := by
    have := cfDen_ge_add_two hbα (m - 2)
    dsimp [gaussConvDen]
    rw [show m - 2 + 2 = m by omega] at this
    exact this
  have hq_geN : N ≤ gaussConvDen α m :=
    le_trans (le_trans (le_max_left _ _) hm_ge) hq_ge_m
  have hq_ge1 : 1 ≤ gaussConvDen α m := le_trans (by omega) hq_ge_m
  have hval_α : gaussConvDen α (ostrowskiVal α (gaussConvDen α m)) = gaussConvDen α m :=
    (ostrowskiValSeq_cfDen hbα).2 m
  obtain ⟨_, hhi⟩ := dual_ostrowski_product_sandwich hα hβ hq_ge1
  rw [hval_α] at hhi
  have hq_pos : (0 : ℝ) < (gaussConvDen α m : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one hq_ge1
  have hQβ_ge : V + 2 ≤ gaussConvDen β (ostrowskiVal β (gaussConvDen α m)) := by
    let w := ostrowskiVal β (gaussConvDen α m)
    have hw_ge2 : 2 ≤ w := by dsimp [w]; omega
    have h2 := cfDen_ge_add_two hbβ (w - 2)
    have hidx : w - 2 + 2 = w := by omega
    rw [hidx] at h2
    change V + 2 ≤ cfDen (gaussPQ (Int.fract β)) w
    omega
  have hQβ_gt : 1 / ε < (gaussConvDen β (ostrowskiVal β (gaussConvDen α m)) : ℝ) :=
    lt_of_lt_of_le hV
      (by exact_mod_cast (show V ≤ gaussConvDen β (ostrowskiVal β (gaussConvDen α m)) by omega))
  have hQβ_pos : (0 : ℝ) < (gaussConvDen β (ostrowskiVal β (gaussConvDen α m)) : ℝ) :=
    lt_trans (div_pos one_pos hε) hQβ_gt
  have hdiv_eq :
      (gaussConvDen α m : ℝ) /
          ((gaussConvDen α m : ℝ) *
            (gaussConvDen β (ostrowskiVal β (gaussConvDen α m)) : ℝ)) =
        1 / (gaussConvDen β (ostrowskiVal β (gaussConvDen α m)) : ℝ) := by
    field_simp [ne_of_gt hq_pos, ne_of_gt hQβ_pos]
  rw [hdiv_eq] at hhi
  have hinv_lt : 1 / (gaussConvDen β (ostrowskiVal β (gaussConvDen α m)) : ℝ) < ε :=
    (one_div_lt hQβ_pos hε).mpr hQβ_gt
  exact ⟨gaussConvDen α m, hq_geN, hq_ge1, lt_trans hhi hinv_lt⟩

/-- **Uniform Cross-Convergent Ostrowski Trailing-Zero Cap for Any Putative Counterexample**:
if `¬ LittlewoodPair α β`, then there exist `V_max, N₀ : ℕ` uniformly capping **both** cross
valuations `ostrowskiVal β (gaussConvDen α m) ≤ V_max` (`∀ m ≥ N₀`) and
`ostrowskiVal α (gaussConvDen β n) ≤ V_max` (`∀ n ≥ N₀`). -/
theorem cross_convergent_ostrowskiVal_bounded_of_not_littlewoodPair {α β : ℝ}
    (hnot : ¬ LittlewoodPair α β) :
    ∃ V_max N₀ : ℕ,
      (∀ m ≥ N₀, ostrowskiVal β (gaussConvDen α m) ≤ V_max) ∧
      (∀ n ≥ N₀, ostrowskiVal α (gaussConvDen β n) ≤ V_max) := by
  have hbadα : IsBadlyApproxReal α := by
    by_contra hnb
    exact hnot (littlewoodPair_of_not_isBadlyApproxReal_left hnb β)
  have hbadβ : IsBadlyApproxReal β := by
    by_contra hnb
    exact hnot (littlewoodPair_of_not_isBadlyApproxReal_right α hnb)
  have hα := ((isBadlyApproxReal_iff_bounded_gaussPQ α).mp hbadα).1
  have hβ := ((isBadlyApproxReal_iff_bounded_gaussPQ β).mp hbadβ).1
  have h1 : ¬ (∀ V N : ℕ, ∃ m ≥ N, V ≤ ostrowskiVal β (gaussConvDen α m)) :=
    fun hunb => hnot (littlewoodPair_of_unbounded_cross_convergent_ostrowskiVal hα hβ hunb)
  have h2 : ¬ (∀ V N : ℕ, ∃ n ≥ N, V ≤ ostrowskiVal α (gaussConvDen β n)) :=
    fun hunb => hnot (littlewoodPair_comm
      (littlewoodPair_of_unbounded_cross_convergent_ostrowskiVal hβ hα hunb))
  push Not at h1 h2
  rcases h1 with ⟨V₁, N₁, hcap₁⟩
  rcases h2 with ⟨V₂, N₂, hcap₂⟩
  refine ⟨max V₁ V₂, max N₁ N₂, ?_, ?_⟩
  · intro m hm
    have hlt := hcap₁ m (le_trans (le_max_left _ _) hm)
    exact le_trans (by omega) (le_max_left V₁ V₂)
  · intro n hn
    have hlt := hcap₂ n (le_trans (le_max_right _ _) hn)
    exact le_trans (by omega) (le_max_right V₁ V₂)

end TruthMines.LittlewoodConjecture
