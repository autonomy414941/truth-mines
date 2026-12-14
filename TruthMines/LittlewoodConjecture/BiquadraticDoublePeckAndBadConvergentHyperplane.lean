import TruthMines.LittlewoodConjecture.ContinuedFractionBadCharacterizationAndPrimalPell
import TruthMines.LittlewoodConjecture.BiquadraticNormBarrierAndNonGaloisCubicPeck

/-!
# Walsh–Hadamard Double-Cancellation `O(1 / log q)` Biquadratic Theorem and Universal Gauss-Convergent Rational Hyperplane Annihilation on `Bad(ℝ)²`

This module attacks the structural interface between degree-4 biquadratic unit orbits in
`ℚ(√a, √b)` (`(√2, √3, √6)`) and non-periodic continued-fraction convergent trajectories on
`Bad(ℝ)²`:

1. **Walsh–Hadamard Leading-Cancellation Multiplier Classification in `ℚ(√a, √b)`
   (`biquadratic_walsh_hadamard_multiplier_classification`)**:
   - Classifies all rational algebraic multipliers `ν = m₀ + m₁ √a + m₂ √b + m₃ √(a b) ∈ ℚ(√a, √b)`
     acting on balanced positive-signature units `ε_{+-} ≈ ε_{-+} ≈ ε_{--}`:
     * Simultaneous leading cancellation in `(√a, √b)` (`ν_{-+} + ν_{--} = 0` and
       `ν_{+-} + ν_{--} = 0`) holds **if and only if** `m₀ = m₁ = m₂ = 0` (so `ν = m₃ √(a b)` is
       unique up to rational scaling).
     * Simultaneous leading cancellation across all three `(√a, √b, √(a b))` holds **if and only if**
       `ν = 0`, proving that double cancellation is the maximal algebraic cancellation possible in
       `ℚ(√a, √b)`.

2. **Scale-Forcing 2D Simultaneous Dirichlet Balancing & Sharp Double-Cancellation `O(1 / log q)`
   Biquadratic Theorem (`exists_dirichlet_2d_pos_linear_diff_lt_large`,
   `biquadratic_double_peck_logarithmic_bound`, `sqrt2_sqrt3_sqrt6_double_peck_logarithmic_bound`)**:
   - Constructs rank-3 positive-norm Pell unit towers `U_a^P U_b^Q U_{ab}^R ∈ ℤ[√a, √b, √(a b)]×`
     for all `a, b : ℕ` with `¬ IsSquare a`, `¬ IsSquare b`, `¬ IsSquare (a b)` via Lagrange's
     Pell theorem (`exists_pell_unit`), proves `ℚ`-linear independence of `log lam_a` and `log lam_b`
     from 4-element `ℚ`-linear independence of `{1, √a, √b, √(a b)}`, and combines 2D simultaneous
     Dirichlet balancing on `{0, …, M²}` with the `ν = √a` Walsh–Hadamard double cancellation to
     prove the full-logarithm bound
     `q · ‖q √a‖ · ‖q √b‖ · ‖q √(a b)‖ ≤ C / log q`
     for infinitely many `q ≥ 2` (squaring generic degree-4 Peck's `O((log q)⁻¹/²)` decay rate to
     `O(1 / log q)` and pairing with our Phase 13 `Bad₃` lower bound
     `1 ≤ 189 (a b)⁴ q max(‖q √a‖, ‖q √b‖, ‖q √(a b)‖)³`).

3. **Universal Gauss-Convergent Rational Cluster Theorem & 2D Convergent-Window Rational Hyperplane
   Annihilation on `Bad(ℝ)²` (`littlewoodPair_of_gauss_convergent_rat_cluster`,
   `gauss_convergent_cluster_cubic_irrationality`,
   `littlewoodPair_of_bad_convergent_rat_hyperplane`,
   `bad_convergent_rat_hyperplane_repulsion`)**:
   - Proves that for **every** irrational `α ∈ ℝ \ ℚ` and **every** `β ∈ ℝ`, if the Gauss
     convergent phases `{Q_m(α) β mod 1}` accumulate at **any** rational `r ∈ ℚ`, then
     `LittlewoodPair α β` holds unconditionally; contrapositively, every cluster point `θ` of
     `{Q_m(α) β mod 1}` for a putative counterexample is strictly irrational with Roth-type cubic
     Diophantine repulsion `|θ - r| ≥ η₀ / r.den³` from every `r ∈ ℚ`.
   - Extends quadratic Pell rational-subtorus elimination without periodicity to **every**
     `α ∈ Bad(ℝ)`: for every `(c₀, c₁) ∈ ℤ² \ {(0, 0)}` and every `r ∈ ℚ`,
     `|c₀ Q_m(α) + c₁ Q_{m+1}(α)|` diverges linearly with `Q_m(α)`, and accumulation of
     `(Q_m(α) β, Q_{m+1}(α) β)` on the rational affine hyperplane `c₀ u + c₁ v ≡ r (mod 1)`
     unconditionally implies `LittlewoodPair α β`.
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Walsh–Hadamard Multiplier Classification & Double-Cancellation `O(1 / log q)` Biquadratic Theorem -/

/-- Real embedding `(s₁, s₂)` of a rational biquadratic element
`m₀ + m₁ √a + m₂ √b + m₃ √(a b) ∈ ℚ(√a, √b)`. -/
noncomputable def biquadraticRatEmbed (a b : ℕ) (s₁ s₂ : ℝ) (m : ℚ × ℚ × ℚ × ℚ) : ℝ :=
  (m.1 : ℝ) + s₁ * (m.2.1 : ℝ) * Real.sqrt (a : ℝ) +
    s₂ * (m.2.2.1 : ℝ) * Real.sqrt (b : ℝ) +
    (s₁ * s₂) * (m.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)

/-- **Walsh–Hadamard Leading-Cancellation Multiplier Classification in `ℚ(√a, √b)`**:
for `¬ IsSquare a`, `¬ IsSquare b`, `¬ IsSquare (a b)` and `ν = (m₀, m₁, m₂, m₃) ∈ ℚ⁴`:
1. `ν_{-+} + ν_{--} = 0` and `ν_{+-} + ν_{--} = 0` (simultaneous leading cancellation in `(√a, √b)`)
   holds **if and only if** `m₀ = 0 ∧ m₁ = 0 ∧ m₂ = 0` (`ν = m₃ √(a b)`).
2. Simultaneous leading cancellation in all three `(√a, √b, √(a b))` holds **if and only if**
   `ν = (0, 0, 0, 0)`. -/
theorem biquadratic_walsh_hadamard_multiplier_classification {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    (m : ℚ × ℚ × ℚ × ℚ) :
    let ν_pm := biquadraticRatEmbed a b 1 (-1) m
    let ν_mp := biquadraticRatEmbed a b (-1) 1 m
    let ν_mm := biquadraticRatEmbed a b (-1) (-1) m
    ((ν_mp + ν_mm = 0 ∧ ν_pm + ν_mm = 0) ↔
        (m.1 = 0 ∧ m.2.1 = 0 ∧ m.2.2.1 = 0)) ∧
      ((ν_mp + ν_mm = 0 ∧ ν_pm + ν_mm = 0 ∧ ν_pm + ν_mp = 0) ↔
        m = (0, 0, 0, 0)) := by
  rcases m with ⟨m₀, m₁, m₂, m₃⟩
  dsimp only
  have h_two :
      (biquadraticRatEmbed a b (-1) 1 (m₀, m₁, m₂, m₃) +
          biquadraticRatEmbed a b (-1) (-1) (m₀, m₁, m₂, m₃) = 0 ∧
        biquadraticRatEmbed a b 1 (-1) (m₀, m₁, m₂, m₃) +
          biquadraticRatEmbed a b (-1) (-1) (m₀, m₁, m₂, m₃) = 0) ↔
        (m₀ = 0 ∧ m₁ = 0 ∧ m₂ = 0) := by
    constructor
    · rintro ⟨h1, h2⟩
      unfold biquadraticRatEmbed at h1 h2
      dsimp only at h1 h2
      have hrel1 : ((2 * m₀ : ℚ) : ℝ) + ((-2 * m₁ : ℚ) : ℝ) * Real.sqrt (a : ℝ) +
          ((0 : ℚ) : ℝ) * Real.sqrt (b : ℝ) +
          ((0 : ℚ) : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) = 0 := by
        push_cast; linarith
      obtain ⟨hm₀2, hm₁2, _, _⟩ :=
        biquadratic_four_rat_linear_independent ha hb hab (2 * m₀) (-2 * m₁) 0 0 hrel1
      have hm₀ : m₀ = 0 := by linarith
      have hm₁ : m₁ = 0 := by linarith
      have hrel2 : ((2 * m₀ : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt (a : ℝ) +
          ((-2 * m₂ : ℚ) : ℝ) * Real.sqrt (b : ℝ) +
          ((0 : ℚ) : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) = 0 := by
        push_cast; linarith
      obtain ⟨_, _, hm₂2, _⟩ :=
        biquadratic_four_rat_linear_independent ha hb hab (2 * m₀) 0 (-2 * m₂) 0 hrel2
      exact ⟨hm₀, hm₁, by linarith⟩
    · rintro ⟨rfl, rfl, rfl⟩
      unfold biquadraticRatEmbed; dsimp only; push_cast
      exact ⟨by ring, by ring⟩
  refine ⟨h_two, ?_⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨hm₀, hm₁, hm₂⟩ := h_two.mp ⟨h1, h2⟩
    subst hm₀; subst hm₁; subst hm₂
    unfold biquadraticRatEmbed at h3; dsimp only at h3
    have hrel3 : ((0 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt (a : ℝ) +
        ((0 : ℚ) : ℝ) * Real.sqrt (b : ℝ) +
        ((-2 * m₃ : ℚ) : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) = 0 := by
      push_cast; linear_combination h3
    obtain ⟨_, _, _, hm₃2⟩ :=
      biquadratic_four_rat_linear_independent ha hb hab 0 0 0 (-2 * m₃) hrel3
    have hm₃ : m₃ = 0 := by linarith
    rw [hm₃]
  · rintro h0
    rcases Prod.mk.inj h0 with ⟨rfl, h0'⟩
    rcases Prod.mk.inj h0' with ⟨rfl, h0''⟩
    rcases Prod.mk.inj h0'' with ⟨rfl, rfl⟩
    unfold biquadraticRatEmbed; dsimp only; push_cast
    exact ⟨by ring, by ring, by ring⟩

/-- Homogeneous 2D simultaneous Dirichlet linear-difference balancing on `{0, …, M²}`:
for any `u, v₁, v₂ > 0` and integer grid parameter `M ≥ 1`, there exist `P, Q, R : ℕ` with
`1 ≤ P ≤ M * M`, `Q v₁ ≤ P u + v₁`, `R v₂ ≤ P u + v₂`, `|Q v₁ - P u| < v₁ / M`, and
`|R v₂ - P u| < v₂ / M`. -/
theorem exists_dirichlet_2d_pos_linear_diff_lt {u v₁ v₂ : ℝ}
    (hu : 0 < u) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) {M : ℕ} (hM : 1 ≤ M) :
    ∃ P Q R : ℕ, 1 ≤ P ∧ P ≤ M * M ∧
      (Q : ℝ) * v₁ ≤ (P : ℝ) * u + v₁ ∧
      (R : ℝ) * v₂ ≤ (P : ℝ) * u + v₂ ∧
      |(Q : ℝ) * v₁ - (P : ℝ) * u| < v₁ / (M : ℝ) ∧
      |(R : ℝ) * v₂ - (P : ℝ) * u| < v₂ / (M : ℝ) := by
  let α₁ : ℝ := u / v₁
  let α₂ : ℝ := u / v₂
  have hα₁ : 0 < α₁ := div_pos hu hv₁
  have hα₂ : 0 < α₂ := div_pos hu hv₂
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  let frac₁ : ℕ → ℝ := fun k => (k : ℝ) * α₁ - (⌊(k : ℝ) * α₁⌋₊ : ℝ)
  let frac₂ : ℕ → ℝ := fun k => (k : ℝ) * α₂ - (⌊(k : ℝ) * α₂⌋₊ : ℝ)
  have hfrac_mem : ∀ (α : ℝ), 0 < α → ∀ k : ℕ,
      0 ≤ (k : ℝ) * α - (⌊(k : ℝ) * α⌋₊ : ℝ) ∧
        (k : ℝ) * α - (⌊(k : ℝ) * α⌋₊ : ℝ) < 1 := by
    intro α hα k
    have hk0 : 0 ≤ (k : ℝ) * α := mul_nonneg (Nat.cast_nonneg k) hα.le
    exact ⟨sub_nonneg.mpr (Nat.floor_le hk0), sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩
  have hfloor_lt : ∀ (f : ℕ → ℝ), (∀ k, 0 ≤ f k ∧ f k < 1) → ∀ k : ℕ,
      ⌊(M : ℝ) * f k⌋₊ ≤ M - 1 := by
    intro f hf k
    have hlt : (M : ℝ) * f k < (M : ℝ) := by
      calc (M : ℝ) * f k < (M : ℝ) * 1 := mul_lt_mul_of_pos_left (hf k).2 hM_pos
        _ = (M : ℝ) := mul_one _
    have hnat_lt : ⌊(M : ℝ) * f k⌋₊ < M :=
      (Nat.floor_lt (mul_nonneg hM_pos.le (hf k).1)).mpr hlt
    omega
  let bin : Fin (M * M + 1) → Fin M × Fin M := fun i =>
    (⟨min (M - 1) ⌊(M : ℝ) * frac₁ i.1⌋₊, by omega⟩,
     ⟨min (M - 1) ⌊(M : ℝ) * frac₂ i.1⌋₊, by omega⟩)
  have hcard : Fintype.card (Fin M × Fin M) < Fintype.card (Fin (M * M + 1)) := by
    simp
  obtain ⟨i, j, hij, hbin⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard
  have hbin₁ : min (M - 1) ⌊(M : ℝ) * frac₁ i.1⌋₊ = min (M - 1) ⌊(M : ℝ) * frac₁ j.1⌋₊ :=
    congrArg (Fin.val ∘ Prod.fst) hbin
  have hbin₂ : min (M - 1) ⌊(M : ℝ) * frac₂ i.1⌋₊ = min (M - 1) ⌊(M : ℝ) * frac₂ j.1⌋₊ :=
    congrArg (Fin.val ∘ Prod.snd) hbin
  rw [Nat.min_eq_right (hfloor_lt frac₁ (hfrac_mem α₁ hα₁) i.1),
    Nat.min_eq_right (hfloor_lt frac₁ (hfrac_mem α₁ hα₁) j.1)] at hbin₁
  rw [Nat.min_eq_right (hfloor_lt frac₂ (hfrac_mem α₂ hα₂) i.1),
    Nat.min_eq_right (hfloor_lt frac₂ (hfrac_mem α₂ hα₂) j.1)] at hbin₂
  have hbin_diff : ∀ (f : ℕ → ℝ), (∀ k, 0 ≤ f k ∧ f k < 1) →
      ⌊(M : ℝ) * f i.1⌋₊ = ⌊(M : ℝ) * f j.1⌋₊ → |f j.1 - f i.1| < 1 / (M : ℝ) := by
    intro f hf hfl_eq
    let b : ℕ := ⌊(M : ℝ) * f i.1⌋₊
    have hi_lo : (b : ℝ) ≤ (M : ℝ) * f i.1 := Nat.floor_le (mul_nonneg hM_pos.le (hf i.1).1)
    have hi_hi : (M : ℝ) * f i.1 < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    have hj_lo : (b : ℝ) ≤ (M : ℝ) * f j.1 := by
      dsimp [b]; rw [hfl_eq]; exact Nat.floor_le (mul_nonneg hM_pos.le (hf j.1).1)
    have hj_hi : (M : ℝ) * f j.1 < (b : ℝ) + 1 := by
      dsimp [b]; rw [hfl_eq]; exact Nat.lt_floor_add_one _
    have habs : |(M : ℝ) * (f j.1 - f i.1)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hM_pos] at habs
    exact (lt_div_iff₀' hM_pos).mpr habs
  have hdiff₁ := hbin_diff frac₁ (hfrac_mem α₁ hα₁) hbin₁
  have hdiff₂ := hbin_diff frac₂ (hfrac_mem α₂ hα₂) hbin₂
  have hstep : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → k₂ ≤ M * M →
      |frac₁ k₂ - frac₁ k₁| < 1 / (M : ℝ) →
      |frac₂ k₂ - frac₂ k₁| < 1 / (M : ℝ) →
      ∃ P Q R : ℕ, 1 ≤ P ∧ P ≤ M * M ∧
        (Q : ℝ) * v₁ ≤ (P : ℝ) * u + v₁ ∧ (R : ℝ) * v₂ ≤ (P : ℝ) * u + v₂ ∧
        |(Q : ℝ) * v₁ - (P : ℝ) * u| < v₁ / (M : ℝ) ∧
        |(R : ℝ) * v₂ - (P : ℝ) * u| < v₂ / (M : ℝ) := by
    intro k₁ k₂ hlt hk₂_le hd₁ hd₂
    let P : ℕ := k₂ - k₁
    have hmono₁ : ⌊(k₁ : ℝ) * α₁⌋₊ ≤ ⌊(k₂ : ℝ) * α₁⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) hα₁.le)
    have hmono₂ : ⌊(k₁ : ℝ) * α₂⌋₊ ≤ ⌊(k₂ : ℝ) * α₂⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) hα₂.le)
    let Q : ℕ := ⌊(k₂ : ℝ) * α₁⌋₊ - ⌊(k₁ : ℝ) * α₁⌋₊
    let R : ℕ := ⌊(k₂ : ℝ) * α₂⌋₊ - ⌊(k₁ : ℝ) * α₂⌋₊
    have hcoord : ∀ {v : ℝ} (hv : 0 < v) {X : ℕ}
        (hfeq : (P : ℝ) * (u / v) - (X : ℝ) =
          ((k₂ : ℝ) * (u / v) - (⌊(k₂ : ℝ) * (u / v)⌋₊ : ℝ)) -
            ((k₁ : ℝ) * (u / v) - (⌊(k₁ : ℝ) * (u / v)⌋₊ : ℝ)))
        (hd : |((k₂ : ℝ) * (u / v) - (⌊(k₂ : ℝ) * (u / v)⌋₊ : ℝ)) -
            ((k₁ : ℝ) * (u / v) - (⌊(k₁ : ℝ) * (u / v)⌋₊ : ℝ))| < 1 / (M : ℝ)),
        (X : ℝ) * v ≤ (P : ℝ) * u + v ∧ |(X : ℝ) * v - (P : ℝ) * u| < v / (M : ℝ) := by
      intro v hv X hfeq hd
      have h1M : 1 / (M : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hM) hM_pos.le
      have hXα : (X : ℝ) ≤ (P : ℝ) * (u / v) + 1 := by linarith [(abs_lt.mp hd).1]
      have hmul_le := mul_le_mul_of_nonneg_right hXα hv.le
      have heq_le : ((P : ℝ) * (u / v) + 1) * v = (P : ℝ) * u + v := by field_simp [ne_of_gt hv]
      have habs_mul : |(X : ℝ) - (P : ℝ) * (u / v)| * v < (1 / (M : ℝ)) * v := by
        have hneg : (X : ℝ) - (P : ℝ) * (u / v) = -((P : ℝ) * (u / v) - (X : ℝ)) := by ring
        rw [hneg, abs_neg, hfeq]
        exact mul_lt_mul_of_pos_right hd hv
      have hlhs : |(X : ℝ) - (P : ℝ) * (u / v)| * v = |(X : ℝ) * v - (P : ℝ) * u| := by
        calc |(X : ℝ) - (P : ℝ) * (u / v)| * v
            = |(X : ℝ) - (P : ℝ) * (u / v)| * |v| := by rw [abs_of_pos hv]
          _ = |((X : ℝ) - (P : ℝ) * (u / v)) * v| := (abs_mul _ _).symm
          _ = |(X : ℝ) * v - (P : ℝ) * u| := by congr 1; field_simp [ne_of_gt hv]
      rw [hlhs, one_div_mul_eq_div] at habs_mul
      exact ⟨by linarith, habs_mul⟩
    have hc₁ := hcoord hv₁ (X := Q)
      (by dsimp [P, Q, α₁] at *; rw [Nat.cast_sub hlt.le, Nat.cast_sub hmono₁]; ring) hd₁
    have hc₂ := hcoord hv₂ (X := R)
      (by dsimp [P, R, α₂] at *; rw [Nat.cast_sub hlt.le, Nat.cast_sub hmono₂]; ring) hd₂
    exact ⟨P, Q, R, by omega, by omega, hc₁.1, hc₂.1, hc₁.2, hc₂.2⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hstep hlt (by omega) hdiff₁ hdiff₂
  · exact hstep hgt (by omega) (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])

/-- Scale-forcing 2D simultaneous Dirichlet balancing: under `ℚ`-linear independence of `u, v₁ > 0`,
choosing a sufficiently large grid parameter `M ≥ max M_min 1` forces `P_min ≤ P ≤ M * M`. -/
theorem exists_dirichlet_2d_pos_linear_diff_lt_large {u v₁ v₂ : ℝ}
    (hu : 0 < u) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hind : ∀ p q : ℕ, 1 ≤ p → (p : ℝ) * u ≠ (q : ℝ) * v₁)
    (P_min M_min : ℕ) :
    ∃ M P Q R : ℕ, max M_min 1 ≤ M ∧ P_min ≤ P ∧ P ≤ M * M ∧
      (Q : ℝ) * v₁ ≤ (P : ℝ) * u + v₁ ∧
      (R : ℝ) * v₂ ≤ (P : ℝ) * u + v₂ ∧
      |(Q : ℝ) * v₁ - (P : ℝ) * u| < v₁ / (M : ℝ) ∧
      |(R : ℝ) * v₂ - (P : ℝ) * u| < v₂ / (M : ℝ) := by
  by_cases hP : P_min ≤ 1
  · let M : ℕ := max M_min 1
    obtain ⟨P, Q, R, hP1, hPM, hQ, hR, hd₁, hd₂⟩ :=
      exists_dirichlet_2d_pos_linear_diff_lt hu hv₁ hv₂ (le_max_right M_min 1)
    exact ⟨M, P, Q, R, le_rfl, hP.trans hP1, hPM, hQ, hR, hd₁, hd₂⟩
  · let Q_cap : ℕ := ⌊(P_min : ℝ) * (u / v₁)⌋₊ + 2
    let S : Finset (ℕ × ℕ) := (Finset.Icc 1 (P_min - 1)) ×ˢ (Finset.Icc 0 Q_cap)
    have hS_ne : S.Nonempty := ⟨(1, 0), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩⟩
    let μ : ℝ := S.inf' hS_ne (fun pq => |(pq.2 : ℝ) * v₁ - (pq.1 : ℝ) * u|)
    have hμ_pos : 0 < μ := by
      rw [Finset.lt_inf'_iff]
      intro pq hpq
      have hp1 : 1 ≤ pq.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpq).1).1
      exact abs_pos.mpr (sub_ne_zero.mpr (hind pq.1 pq.2 hp1).symm)
    let M : ℕ := max (max M_min 1) (⌊v₁ / μ⌋₊ + 1)
    have hM_ge : max M_min 1 ≤ M := le_max_left _ _
    have hM1 : 1 ≤ M := (le_max_right M_min 1).trans hM_ge
    have hvM_lt : v₁ / (M : ℝ) < μ := by
      have hM_gt : v₁ / μ < (M : ℝ) :=
        (Nat.lt_floor_add_one (v₁ / μ)).trans_le (by exact_mod_cast (le_max_right (max M_min 1) _))
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
      rw [div_lt_iff₀ hM_pos]
      have hmul := mul_lt_mul_of_pos_left hM_gt hμ_pos
      rwa [mul_div_cancel₀ _ (ne_of_gt hμ_pos)] at hmul
    obtain ⟨P, Q, R, hP1, hPM, hQ, hR, hd₁, hd₂⟩ :=
      exists_dirichlet_2d_pos_linear_diff_lt hu hv₁ hv₂ hM1
    have hP_ge : P_min ≤ P := by
      by_contra hlt
      have hPP : P ≤ P_min - 1 := by omega
      have hQ_le : Q ≤ Q_cap := by
        have hQv : (Q : ℝ) * v₁ ≤ (P_min : ℝ) * u + v₁ := by
          have hP_r : (P : ℝ) ≤ (P_min : ℝ) := by exact_mod_cast (by omega : P ≤ P_min)
          nlinarith
        have hQ_div : (Q : ℝ) ≤ (P_min : ℝ) * (u / v₁) + 1 := by
          rw [← mul_le_mul_iff_left₀ hv₁]
          have heq : ((P_min : ℝ) * (u / v₁) + 1) * v₁ = (P_min : ℝ) * u + v₁ := by
            field_simp [ne_of_gt hv₁]
          linarith
        have hfloor : (P_min : ℝ) * (u / v₁) < (⌊(P_min : ℝ) * (u / v₁)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hQ_lt : (Q : ℝ) < (Q_cap : ℝ) := by dsimp [Q_cap]; push_cast; linarith
        exact le_of_lt (by exact_mod_cast hQ_lt)
      have hmem : (P, Q) ∈ S := Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hP1, hPP⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le Q, hQ_le⟩⟩
      have hle : μ ≤ |(Q : ℝ) * v₁ - (P : ℝ) * u| :=
        Finset.inf'_le (fun pq : ℕ × ℕ => |(pq.2 : ℝ) * v₁ - (pq.1 : ℝ) * u|) hmem
      linarith
    exact ⟨M, P, Q, R, hM_ge, hP_ge, hPM, hQ, hR, hd₁, hd₂⟩

/-- Ring exponentiation in `ℤ[√a, √b, √(a b)]`. -/
def biquadraticPow (a b : ℕ) (x : ℤ × ℤ × ℤ × ℤ) : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 0, 0)
  | n + 1 => biquadraticMul a b (biquadraticPow a b x n) x

theorem biquadraticEmbed_mul_eq (a b : ℕ) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (x y : ℤ × ℤ × ℤ × ℤ) :
    biquadraticEmbed a b s₁ s₂ (biquadraticMul a b x y) =
      biquadraticEmbed a b s₁ s₂ x * biquadraticEmbed a b s₁ s₂ y := by
  have ha_sq : (Real.sqrt (a : ℝ)) ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
  have hb_sq : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
  dsimp [biquadraticEmbed, biquadraticMul]
  push_cast
  calc ((x.1 : ℝ) * (y.1 : ℝ) + (a : ℝ) * (x.2.1 : ℝ) * (y.2.1 : ℝ) +
          (b : ℝ) * (x.2.2.1 : ℝ) * (y.2.2.1 : ℝ) +
          (a : ℝ) * (b : ℝ) * (x.2.2.2 : ℝ) * (y.2.2.2 : ℝ)) +
        s₁ * ((x.1 : ℝ) * (y.2.1 : ℝ) + (x.2.1 : ℝ) * (y.1 : ℝ) +
          (b : ℝ) * (x.2.2.1 : ℝ) * (y.2.2.2 : ℝ) +
          (b : ℝ) * (x.2.2.2 : ℝ) * (y.2.2.1 : ℝ)) * Real.sqrt (a : ℝ) +
        s₂ * ((x.1 : ℝ) * (y.2.2.1 : ℝ) + (a : ℝ) * (x.2.1 : ℝ) * (y.2.2.2 : ℝ) +
          (x.2.2.1 : ℝ) * (y.1 : ℝ) + (a : ℝ) * (x.2.2.2 : ℝ) * (y.2.1 : ℝ)) *
          Real.sqrt (b : ℝ) +
        s₁ * s₂ * ((x.1 : ℝ) * (y.2.2.2 : ℝ) + (x.2.1 : ℝ) * (y.2.2.1 : ℝ) +
          (x.2.2.1 : ℝ) * (y.2.1 : ℝ) + (x.2.2.2 : ℝ) * (y.1 : ℝ)) *
          Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)
      = ((x.1 : ℝ) * (y.1 : ℝ) +
          s₁ ^ 2 * (Real.sqrt (a : ℝ)) ^ 2 * (x.2.1 : ℝ) * (y.2.1 : ℝ) +
          s₂ ^ 2 * (Real.sqrt (b : ℝ)) ^ 2 * (x.2.2.1 : ℝ) * (y.2.2.1 : ℝ) +
          s₁ ^ 2 * s₂ ^ 2 * (Real.sqrt (a : ℝ)) ^ 2 * (Real.sqrt (b : ℝ)) ^ 2 *
            (x.2.2.2 : ℝ) * (y.2.2.2 : ℝ)) +
        s₁ * ((x.1 : ℝ) * (y.2.1 : ℝ) + (x.2.1 : ℝ) * (y.1 : ℝ) +
          s₂ ^ 2 * (Real.sqrt (b : ℝ)) ^ 2 *
            ((x.2.2.1 : ℝ) * (y.2.2.2 : ℝ) + (x.2.2.2 : ℝ) * (y.2.2.1 : ℝ))) *
          Real.sqrt (a : ℝ) +
        s₂ * ((x.1 : ℝ) * (y.2.2.1 : ℝ) + (x.2.2.1 : ℝ) * (y.1 : ℝ) +
          s₁ ^ 2 * (Real.sqrt (a : ℝ)) ^ 2 *
            ((x.2.1 : ℝ) * (y.2.2.2 : ℝ) + (x.2.2.2 : ℝ) * (y.2.1 : ℝ))) *
          Real.sqrt (b : ℝ) +
        s₁ * s₂ * ((x.1 : ℝ) * (y.2.2.2 : ℝ) + (x.2.1 : ℝ) * (y.2.2.1 : ℝ) +
          (x.2.2.1 : ℝ) * (y.2.1 : ℝ) + (x.2.2.2 : ℝ) * (y.1 : ℝ)) *
          Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) := by
        rw [hs₁, hs₂, ha_sq, hb_sq]; ring
    _ = ((x.1 : ℝ) + s₁ * (x.2.1 : ℝ) * Real.sqrt (a : ℝ) +
          s₂ * (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ) +
          s₁ * s₂ * (x.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) *
        ((y.1 : ℝ) + s₁ * (y.2.1 : ℝ) * Real.sqrt (a : ℝ) +
          s₂ * (y.2.2.1 : ℝ) * Real.sqrt (b : ℝ) +
          s₁ * s₂ * (y.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) := by
        ring

theorem biquadraticEmbed_pow (a b : ℕ) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (x : ℤ × ℤ × ℤ × ℤ) (n : ℕ) :
    biquadraticEmbed a b s₁ s₂ (biquadraticPow a b x n) =
      (biquadraticEmbed a b s₁ s₂ x) ^ n := by
  induction n with
  | zero => unfold biquadraticPow biquadraticEmbed; simp
  | succ k ih => rw [biquadraticPow, biquadraticEmbed_mul_eq a b hs₁ hs₂, ih, pow_succ]

private lemma biquadraticPow_first_subring {a b : ℕ}
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    ∀ n : ℕ, 1 ≤ (biquadraticPow a b (u, v, 0, 0) n).1 ∧
      (1 ≤ n → 1 ≤ (biquadraticPow a b (u, v, 0, 0) n).2.1) ∧
      0 ≤ (biquadraticPow a b (u, v, 0, 0) n).2.1 ∧
      (biquadraticPow a b (u, v, 0, 0) n).2.2 = (0, 0) := by
  intro n
  induction n with
  | zero =>
    unfold biquadraticPow
    exact ⟨le_rfl, fun h => absurd h (by omega), le_rfl, rfl⟩
  | succ k ih =>
    obtain ⟨h0, _, h1_nn, h22⟩ := ih
    rcases hp : biquadraticPow a b (u, v, 0, 0) k with ⟨x₀, x₁, x₂, x₃⟩
    rw [hp] at h0 h1_nn h22
    dsimp only at h0 h1_nn h22
    rcases Prod.mk.inj h22 with ⟨rfl, rfl⟩
    rw [biquadraticPow, hp]
    unfold biquadraticMul; dsimp only
    have ha_z : (0 : ℤ) ≤ (a : ℤ) := by exact_mod_cast (Nat.zero_le a)
    have hmul0 : 0 ≤ (a : ℤ) * x₁ * v := mul_nonneg (mul_nonneg ha_z h1_nn) (by omega)
    have hmul1 : 1 ≤ x₀ * u := by nlinarith
    have hmul2 : 1 ≤ x₀ * v + x₁ * u := by nlinarith
    exact ⟨by linarith, fun _ => by linarith, by linarith, by simp⟩

private lemma biquadraticPow_second_subring (a b : ℕ) (u v : ℤ) :
    ∀ n : ℕ, (biquadraticPow a b (u, 0, v, 0) n).2.1 = 0 ∧
      (biquadraticPow a b (u, 0, v, 0) n).2.2.2 = 0 := by
  intro n
  induction n with
  | zero => unfold biquadraticPow; exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases hp : biquadraticPow a b (u, 0, v, 0) k with ⟨x₀, x₁, x₂, x₃⟩
    rw [hp] at ih; dsimp only at ih
    rcases ih with ⟨rfl, rfl⟩
    rw [biquadraticPow, hp]
    unfold biquadraticMul; dsimp only
    exact ⟨by ring, by ring⟩

private lemma biquadratic_log_inj_on_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : Real.log x = Real.log y) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exfalso; exact absurd h (ne_of_lt (Real.log_lt_log hx hlt))
  · exact heq
  · exfalso; exact absurd h (ne_of_gt (Real.log_lt_log hy hgt))

/-- **`ℚ`-Linear Independence of Quadratic Pell Unit Logarithms in `ℚ(√a, √b)`**:
if `¬ IsSquare a`, `¬ IsSquare b`, `¬ IsSquare (a b)` and `u_a, v_a ≥ 1`, `u_b, v_b ≥ 1`, then
`log (u_a + v_a √a)` and `log (u_b + v_b √b)` are `ℚ`-linearly independent over positive
exponents (`P · 2 log lam_a ≠ Q · 2 log lam_b` for all `P ≥ 1, Q : ℕ`). -/
theorem biquadratic_pell_log_rat_linear_independent {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {u_a v_a u_b v_b : ℤ} (hua : 2 ≤ u_a) (hva : 1 ≤ v_a)
    (hub : 2 ≤ u_b) (hvb : 1 ≤ v_b) :
    ∀ P Q : ℕ, 1 ≤ P →
      (P : ℝ) * (2 * Real.log ((u_a : ℝ) + (v_a : ℝ) * Real.sqrt (a : ℝ))) ≠
        (Q : ℝ) * (2 * Real.log ((u_b : ℝ) + (v_b : ℝ) * Real.sqrt (b : ℝ))) := by
  intro P Q hP heq
  set lam_a : ℝ := (u_a : ℝ) + (v_a : ℝ) * Real.sqrt (a : ℝ)
  set lam_b : ℝ := (u_b : ℝ) + (v_b : ℝ) * Real.sqrt (b : ℝ)
  have hlama_pos : 0 < lam_a := by
    have : (2 : ℝ) ≤ (u_a : ℝ) := by exact_mod_cast hua
    have : (0 : ℝ) ≤ (v_a : ℝ) * Real.sqrt (a : ℝ) :=
      mul_nonneg (by exact_mod_cast (by omega : 0 ≤ v_a)) (Real.sqrt_nonneg _)
    dsimp [lam_a]; linarith
  have hlamb_pos : 0 < lam_b := by
    have : (2 : ℝ) ≤ (u_b : ℝ) := by exact_mod_cast hub
    have : (0 : ℝ) ≤ (v_b : ℝ) * Real.sqrt (b : ℝ) :=
      mul_nonneg (by exact_mod_cast (by omega : 0 ≤ v_b)) (Real.sqrt_nonneg _)
    dsimp [lam_b]; linarith
  have hlog_eq : Real.log (lam_a ^ P) = Real.log (lam_b ^ Q) := by
    rw [Real.log_pow, Real.log_pow]; linarith
  have hpow_eq : lam_a ^ P = lam_b ^ Q :=
    biquadratic_log_inj_on_pos (pow_pos hlama_pos P) (pow_pos hlamb_pos Q) hlog_eq
  have hemb_a : biquadraticEmbed a b 1 1 (biquadraticPow a b (u_a, v_a, 0, 0) P) = lam_a ^ P := by
    rw [biquadraticEmbed_pow a b (by norm_num) (by norm_num)]
    unfold biquadraticEmbed; dsimp [lam_a]; simp
  have hemb_b : biquadraticEmbed a b 1 1 (biquadraticPow a b (u_b, 0, v_b, 0) Q) = lam_b ^ Q := by
    rw [biquadraticEmbed_pow a b (by norm_num) (by norm_num)]
    unfold biquadraticEmbed; dsimp [lam_b]; simp
  obtain ⟨_, hA1_ge, _, hA22⟩ := biquadraticPow_first_subring (a := a) (b := b) (by omega : 1 ≤ u_a) hva P
  obtain ⟨hB1_eq, hB3_eq⟩ := biquadraticPow_second_subring a b u_b v_b Q
  rcases hA : biquadraticPow a b (u_a, v_a, 0, 0) P with ⟨A₀, A₁, A₂, A₃⟩
  rcases hB : biquadraticPow a b (u_b, 0, v_b, 0) Q with ⟨B₀, B₁, B₂, B₃⟩
  rw [hA] at hemb_a hA1_ge hA22
  rw [hB] at hemb_b hB1_eq hB3_eq
  dsimp only at hA1_ge hA22 hB1_eq hB3_eq
  rcases Prod.mk.inj hA22 with ⟨rfl, rfl⟩
  subst hB1_eq; subst hB3_eq
  have hA₁_pos : 1 ≤ A₁ := hA1_ge hP
  have hrel : (((A₀ - B₀ : ℤ) : ℚ) : ℝ) + (((A₁ : ℤ) : ℚ) : ℝ) * Real.sqrt (a : ℝ) +
      (((-B₂ : ℤ) : ℚ) : ℝ) * Real.sqrt (b : ℝ) +
      ((0 : ℚ) : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) = 0 := by
    have heq_emb : biquadraticEmbed a b 1 1 (A₀, A₁, 0, 0) =
        biquadraticEmbed a b 1 1 (B₀, 0, B₂, 0) :=
      hemb_a.trans (hpow_eq.trans hemb_b.symm)
    unfold biquadraticEmbed at heq_emb; dsimp only at heq_emb
    push_cast; linear_combination heq_emb
  obtain ⟨_, hA₁0, _, _⟩ := biquadratic_four_rat_linear_independent ha hb hab
    ((A₀ - B₀ : ℤ) : ℚ) (A₁ : ℚ) ((-B₂ : ℤ) : ℚ) 0 hrel
  have : A₁ = 0 := by exact_mod_cast hA₁0
  omega

/-- **Walsh–Hadamard `ν = √a` Double-Cancellation Primal Error Identities**:
for any `ε = (e₀, e₁, e₂, e₃) ∈ ℤ[√a, √b, √(a b)]`, setting `q = a e₁`, `p₁ = a e₀`,
`p₂ = a b e₃`, and `p₃ = a b e₂` cancels the leading balanced-unit terms in **both** `√b`
(`ε_{+-} - ε_{--}`) and `√(a b)` (`ε_{+-} - ε_{-+}`) simultaneously. -/
theorem biquadratic_sqrt_a_multiplier_identities (a b : ℕ) (e : ℤ × ℤ × ℤ × ℤ) :
    let q_Z : ℤ := (a : ℤ) * e.2.1
    let p₁ : ℤ := (a : ℤ) * e.1
    let p₂ : ℤ := (a : ℤ) * (b : ℤ) * e.2.2.2
    let p₃ : ℤ := (a : ℤ) * (b : ℤ) * e.2.2.1
    let ε_pp := biquadraticEmbed a b 1 1 e
    let ε_pm := biquadraticEmbed a b 1 (-1) e
    let ε_mp := biquadraticEmbed a b (-1) 1 e
    let ε_mm := biquadraticEmbed a b (-1) (-1) e
    (q_Z : ℝ) = (Real.sqrt (a : ℝ) / 4) * (ε_pp + ε_pm - ε_mp - ε_mm) ∧
      (q_Z : ℝ) * Real.sqrt (a : ℝ) - (p₁ : ℝ) = -((a : ℝ) / 2) * (ε_mp + ε_mm) ∧
      (q_Z : ℝ) * Real.sqrt (b : ℝ) - (p₂ : ℝ) =
        ((Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) / 2) * (ε_pm - ε_mm) ∧
      (q_Z : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ) - (p₃ : ℝ) =
        (((a : ℝ) * Real.sqrt (b : ℝ)) / 2) * (ε_pm - ε_mp) := by
  have ha_sq : (Real.sqrt (a : ℝ)) ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
  have hb_sq : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
  dsimp only
  unfold biquadraticEmbed
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -((e.2.1 : ℝ)) * ha_sq
  · rw [← ha_sq]; ring
  · linear_combination -((e.2.1 : ℝ) * Real.sqrt (b : ℝ)) * ha_sq +
      ((e.2.2.2 : ℝ) * (b : ℝ)) * ha_sq +
      ((e.2.2.2 : ℝ) * (Real.sqrt (a : ℝ)) ^ 2) * hb_sq
  · rw [Real.sqrt_mul (Nat.cast_nonneg a)]
    linear_combination ((a : ℝ) * (e.2.2.1 : ℝ)) * hb_sq

private lemma pell_conjugate_eq_inv {d : ℕ} {u v : ℤ} (hu : 2 ≤ u) (hv : 1 ≤ v)
    (hnorm : u ^ 2 - (d : ℤ) * v ^ 2 = 1) :
    let lam_d := (u : ℝ) + (v : ℝ) * Real.sqrt (d : ℝ)
    2 < lam_d ∧ (u : ℝ) - (v : ℝ) * Real.sqrt (d : ℝ) = 1 / lam_d := by
  have hd_sq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  have hd1 : 1 ≤ d := by
    by_contra hd0; have h0 : d = 0 := by omega
    rw [h0] at hnorm; push_cast at hnorm
    have : 4 ≤ u ^ 2 := by nlinarith
    omega
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hu_r : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hv_r : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hlam_gt2 : 2 < (u : ℝ) + (v : ℝ) * Real.sqrt (d : ℝ) := by nlinarith
  have hnorm_r : (u : ℝ) ^ 2 - (d : ℝ) * (v : ℝ) ^ 2 = 1 := by exact_mod_cast hnorm
  dsimp only
  refine ⟨hlam_gt2, ?_⟩
  rw [eq_div_iff (by linarith)]
  linear_combination hnorm_r - (v : ℝ) ^ 2 * hd_sq

private lemma biquadratic_rank3_unit_conjugates (a b : ℕ)
    {u_a v_a u_b v_b u_ab v_ab : ℤ}
    (hua : 2 ≤ u_a) (hva : 1 ≤ v_a) (hna : u_a ^ 2 - (a : ℤ) * v_a ^ 2 = 1)
    (hub : 2 ≤ u_b) (hvb : 1 ≤ v_b) (hnb : u_b ^ 2 - (b : ℤ) * v_b ^ 2 = 1)
    (huab : 2 ≤ u_ab) (hvab : 1 ≤ v_ab)
    (hnab : u_ab ^ 2 - ((a * b : ℕ) : ℤ) * v_ab ^ 2 = 1)
    (P Q R : ℕ) :
    let e := biquadraticMul a b
      (biquadraticMul a b (biquadraticPow a b (u_a, v_a, 0, 0) P)
        (biquadraticPow a b (u_b, 0, v_b, 0) Q))
      (biquadraticPow a b (u_ab, 0, 0, v_ab) R)
    let lam_a := (u_a : ℝ) + (v_a : ℝ) * Real.sqrt (a : ℝ)
    let lam_b := (u_b : ℝ) + (v_b : ℝ) * Real.sqrt (b : ℝ)
    let lam_ab := (u_ab : ℝ) + (v_ab : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ)
    let ε_pp := biquadraticEmbed a b 1 1 e
    let ε_pm := biquadraticEmbed a b 1 (-1) e
    let ε_mp := biquadraticEmbed a b (-1) 1 e
    let ε_mm := biquadraticEmbed a b (-1) (-1) e
    2 < lam_a ∧ 2 < lam_b ∧ 2 < lam_ab ∧
      0 < ε_pp ∧ 0 < ε_pm ∧ 0 < ε_mp ∧ 0 < ε_mm ∧
      lam_a ^ P ≤ ε_pp ∧
      ε_pp * ε_pm * ε_mp * ε_mm = 1 ∧
      Real.log ε_pp = (P : ℝ) * Real.log lam_a + (Q : ℝ) * Real.log lam_b +
        (R : ℝ) * Real.log lam_ab ∧
      Real.log (ε_mp / ε_pm) = 2 * ((Q : ℝ) * Real.log lam_b - (P : ℝ) * Real.log lam_a) ∧
      Real.log (ε_mm / ε_pm) = 2 * ((R : ℝ) * Real.log lam_ab - (P : ℝ) * Real.log lam_a) := by
  obtain ⟨hlama_gt, hlama_inv⟩ := pell_conjugate_eq_inv hua hva hna
  obtain ⟨hlamb_gt, hlamb_inv⟩ := pell_conjugate_eq_inv hub hvb hnb
  obtain ⟨hlamab_gt, hlamab_inv⟩ := pell_conjugate_eq_inv huab hvab hnab
  set lam_a := (u_a : ℝ) + (v_a : ℝ) * Real.sqrt (a : ℝ)
  set lam_b := (u_b : ℝ) + (v_b : ℝ) * Real.sqrt (b : ℝ)
  set lam_ab := (u_ab : ℝ) + (v_ab : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ)
  have hab_sqrt : Real.sqrt ((a * b : ℕ) : ℝ) = Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a)]
  have hlama_pos : 0 < lam_a := by linarith
  have hlamb_pos : 0 < lam_b := by linarith
  have hlamab_pos : 0 < lam_ab := by linarith
  let e := biquadraticMul a b
    (biquadraticMul a b (biquadraticPow a b (u_a, v_a, 0, 0) P)
      (biquadraticPow a b (u_b, 0, v_b, 0) Q))
    (biquadraticPow a b (u_ab, 0, 0, v_ab) R)
  have he_pp : biquadraticEmbed a b 1 1 e = lam_a ^ P * lam_b ^ Q * lam_ab ^ R := by
    dsimp [e]
    rw [biquadraticEmbed_mul_eq a b (by norm_num) (by norm_num),
      biquadraticEmbed_mul_eq a b (by norm_num) (by norm_num),
      biquadraticEmbed_pow a b (by norm_num) (by norm_num),
      biquadraticEmbed_pow a b (by norm_num) (by norm_num),
      biquadraticEmbed_pow a b (by norm_num) (by norm_num)]
    unfold biquadraticEmbed; dsimp [lam_a, lam_b, lam_ab]; rw [hab_sqrt]; ring
  have he_pm : biquadraticEmbed a b 1 (-1) e = lam_a ^ P * (1 / lam_b) ^ Q * (1 / lam_ab) ^ R := by
    dsimp [e]
    rw [biquadraticEmbed_mul_eq a b (by norm_num) (by norm_num),
      biquadraticEmbed_mul_eq a b (by norm_num) (by norm_num),
      biquadraticEmbed_pow a b (by norm_num) (by norm_num),
      biquadraticEmbed_pow a b (by norm_num) (by norm_num),
      biquadraticEmbed_pow a b (by norm_num) (by norm_num)]
    have h1 : biquadraticEmbed a b 1 (-1) (u_a, v_a, 0, 0) = lam_a := by
      unfold biquadraticEmbed; dsimp [lam_a]; ring
    have h2 : biquadraticEmbed a b 1 (-1) (u_b, 0, v_b, 0) = 1 / lam_b := by
      rw [← hlamb_inv]; unfold biquadraticEmbed; ring
    have h3 : biquadraticEmbed a b 1 (-1) (u_ab, 0, 0, v_ab) = 1 / lam_ab := by
      rw [← hlamab_inv]; unfold biquadraticEmbed; dsimp only; rw [hab_sqrt]; ring
    rw [h1, h2, h3]
  have he_mp : biquadraticEmbed a b (-1) 1 e = (1 / lam_a) ^ P * lam_b ^ Q * (1 / lam_ab) ^ R := by
    dsimp [e]
    rw [biquadraticEmbed_mul_eq a b (by norm_num) (by norm_num),
      biquadraticEmbed_mul_eq a b (by norm_num) (by norm_num),
      biquadraticEmbed_pow a b (by norm_num) (by norm_num),
      biquadraticEmbed_pow a b (by norm_num) (by norm_num),
      biquadraticEmbed_pow a b (by norm_num) (by norm_num)]
    have h1 : biquadraticEmbed a b (-1) 1 (u_a, v_a, 0, 0) = 1 / lam_a := by
      rw [← hlama_inv]; unfold biquadraticEmbed; ring
    have h2 : biquadraticEmbed a b (-1) 1 (u_b, 0, v_b, 0) = lam_b := by
      unfold biquadraticEmbed; dsimp [lam_b]; ring
    have h3 : biquadraticEmbed a b (-1) 1 (u_ab, 0, 0, v_ab) = 1 / lam_ab := by
      rw [← hlamab_inv]; unfold biquadraticEmbed; dsimp only; rw [hab_sqrt]; ring
    rw [h1, h2, h3]
  have he_mm : biquadraticEmbed a b (-1) (-1) e = (1 / lam_a) ^ P * (1 / lam_b) ^ Q * lam_ab ^ R := by
    dsimp [e]
    rw [biquadraticEmbed_mul_eq a b (by norm_num) (by norm_num),
      biquadraticEmbed_mul_eq a b (by norm_num) (by norm_num),
      biquadraticEmbed_pow a b (by norm_num) (by norm_num),
      biquadraticEmbed_pow a b (by norm_num) (by norm_num),
      biquadraticEmbed_pow a b (by norm_num) (by norm_num)]
    have h1 : biquadraticEmbed a b (-1) (-1) (u_a, v_a, 0, 0) = 1 / lam_a := by
      rw [← hlama_inv]; unfold biquadraticEmbed; ring
    have h2 : biquadraticEmbed a b (-1) (-1) (u_b, 0, v_b, 0) = 1 / lam_b := by
      rw [← hlamb_inv]; unfold biquadraticEmbed; ring
    have h3 : biquadraticEmbed a b (-1) (-1) (u_ab, 0, 0, v_ab) = lam_ab := by
      unfold biquadraticEmbed; dsimp [lam_ab]; rw [hab_sqrt]; ring
    rw [h1, h2, h3]
  have hp_pp : 0 < biquadraticEmbed a b 1 1 e := by rw [he_pp]; positivity
  have hp_pm : 0 < biquadraticEmbed a b 1 (-1) e := by rw [he_pm]; positivity
  have hp_mp : 0 < biquadraticEmbed a b (-1) 1 e := by rw [he_mp]; positivity
  have hp_mm : 0 < biquadraticEmbed a b (-1) (-1) e := by rw [he_mm]; positivity
  dsimp only
  refine ⟨hlama_gt, hlamb_gt, hlamab_gt, hp_pp, hp_pm, hp_mp, hp_mm, ?_, ?_, ?_, ?_, ?_⟩
  · change lam_a ^ P ≤ biquadraticEmbed a b 1 1 e
    rw [he_pp]
    have h1 : 1 ≤ lam_b ^ Q := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ lam_ab ^ R := one_le_pow₀ (by linarith)
    calc lam_a ^ P = lam_a ^ P * 1 * 1 := by ring
      _ ≤ lam_a ^ P * lam_b ^ Q * lam_ab ^ R := by gcongr
  · change biquadraticEmbed a b 1 1 e * biquadraticEmbed a b 1 (-1) e *
      biquadraticEmbed a b (-1) 1 e * biquadraticEmbed a b (-1) (-1) e = 1
    rw [he_pp, he_pm, he_mp, he_mm]
    have ha_c : lam_a * (1 / lam_a) = 1 := mul_one_div_cancel (ne_of_gt hlama_pos)
    have hb_c : lam_b * (1 / lam_b) = 1 := mul_one_div_cancel (ne_of_gt hlamb_pos)
    have hab_c : lam_ab * (1 / lam_ab) = 1 := mul_one_div_cancel (ne_of_gt hlamab_pos)
    calc lam_a ^ P * lam_b ^ Q * lam_ab ^ R * (lam_a ^ P * (1 / lam_b) ^ Q * (1 / lam_ab) ^ R) *
          ((1 / lam_a) ^ P * lam_b ^ Q * (1 / lam_ab) ^ R) *
          ((1 / lam_a) ^ P * (1 / lam_b) ^ Q * lam_ab ^ R)
        = ((lam_a * (1 / lam_a)) ^ 2) ^ P * ((lam_b * (1 / lam_b)) ^ 2) ^ Q *
            ((lam_ab * (1 / lam_ab)) ^ 2) ^ R := by simp only [mul_pow, sq]; ring
      _ = 1 := by rw [ha_c, hb_c, hab_c]; norm_num
  · change Real.log (biquadraticEmbed a b 1 1 e) = _
    rw [he_pp, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
  · change Real.log (biquadraticEmbed a b (-1) 1 e / biquadraticEmbed a b 1 (-1) e) = _
    rw [Real.log_div (ne_of_gt hp_mp) (ne_of_gt hp_pm), he_mp, he_pm,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, Real.log_div one_ne_zero (ne_of_gt hlama_pos),
      Real.log_div one_ne_zero (ne_of_gt hlamb_pos),
      Real.log_div one_ne_zero (ne_of_gt hlamab_pos), Real.log_one]
    ring
  · change Real.log (biquadraticEmbed a b (-1) (-1) e / biquadraticEmbed a b 1 (-1) e) = _
    rw [Real.log_div (ne_of_gt hp_mm) (ne_of_gt hp_pm), he_mm, he_pm,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, Real.log_div one_ne_zero (ne_of_gt hlama_pos),
      Real.log_div one_ne_zero (ne_of_gt hlamb_pos),
      Real.log_div one_ne_zero (ne_of_gt hlamab_pos), Real.log_one]
    ring

private lemma biquadratic_balanced_polynomial_bounds
    {ε_pp ε_pm ε_mp ε_mm δ₁ δ₂ : ℝ}
    (hpp : 0 < ε_pp) (hpm : 0 < ε_pm) (hmp : 0 < ε_mp) (hmm : 0 < ε_mm)
    (hprod : ε_pp * ε_pm * ε_mp * ε_mm = 1)
    (hpp_ge4 : 4 ≤ ε_pp)
    (hδ₁ : δ₁ ≤ 1 / 4) (hδ₂ : δ₂ ≤ 1 / 4)
    (hlog₁ : |Real.log (ε_mp / ε_pm)| ≤ δ₁)
    (hlog₂ : |Real.log (ε_mm / ε_pm)| ≤ δ₂) :
    ε_pm ≤ 1 ∧ ε_mp + ε_mm ≤ 3 * ε_pm ∧
      |ε_pm - ε_mp| ≤ 2 * δ₁ * ε_pm ∧
      |ε_pm - ε_mm| ≤ 2 * δ₂ * ε_pm ∧
      |ε_pm - ε_mp - ε_mm| ≤ 4 ∧
      ε_pp * ε_pm ^ 3 ≤ 4 := by
  have hrat₁ : |ε_mp / ε_pm - 1| ≤ 2 * δ₁ :=
    abs_sub_one_le_two_mul_of_abs_log_le (div_pos hmp hpm) (by linarith) hlog₁
  have hrat₂ : |ε_mm / ε_pm - 1| ≤ 2 * δ₂ :=
    abs_sub_one_le_two_mul_of_abs_log_le (div_pos hmm hpm) (by linarith) hlog₂
  have hb₁ := abs_le.mp hrat₁
  have hb₂ := abs_le.mp hrat₂
  have hmp_lo : (1 / 2) * ε_pm ≤ ε_mp := by
    have : 1 / 2 ≤ ε_mp / ε_pm := by linarith
    have hm := mul_le_mul_of_nonneg_right this hpm.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hpm)] at hm
  have hmp_hi : ε_mp ≤ (3 / 2) * ε_pm := by
    have : ε_mp / ε_pm ≤ 3 / 2 := by linarith
    have hm := mul_le_mul_of_nonneg_right this hpm.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hpm)] at hm
  have hmm_lo : (1 / 2) * ε_pm ≤ ε_mm := by
    have : 1 / 2 ≤ ε_mm / ε_pm := by linarith
    have hm := mul_le_mul_of_nonneg_right this hpm.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hpm)] at hm
  have hmm_hi : ε_mm ≤ (3 / 2) * ε_pm := by
    have : ε_mm / ε_pm ≤ 3 / 2 := by linarith
    have hm := mul_le_mul_of_nonneg_right this hpm.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hpm)] at hm
  have hcube_le4 : ε_pp * ε_pm ^ 3 ≤ 4 := by
    have h1 : ε_pp * ε_pm * ((1 / 2) * ε_pm) ≤ ε_pp * ε_pm * ε_mp :=
      mul_le_mul_of_nonneg_left hmp_lo (by positivity)
    have h2 : ε_pp * ε_pm * ((1 / 2) * ε_pm) * ((1 / 2) * ε_pm) ≤
        ε_pp * ε_pm * ε_mp * ε_mm :=
      mul_le_mul h1 hmm_lo (by positivity) (by positivity)
    nlinarith
  have hpm_le1 : ε_pm ≤ 1 := by
    by_contra hgt1
    have hpm1 : 1 < ε_pm := not_le.mp hgt1
    have hpm3 : 1 < ε_pm ^ 3 := one_lt_pow₀ hpm1 (by omega)
    nlinarith
  have hdiff₁ : |ε_pm - ε_mp| ≤ 2 * δ₁ * ε_pm := by
    have hid : |ε_pm - ε_mp| = |ε_mp / ε_pm - 1| * ε_pm := by
      calc |ε_pm - ε_mp| = |ε_mp - ε_pm| := abs_sub_comm _ _
        _ = |(ε_mp / ε_pm - 1) * ε_pm| := by congr 1; field_simp [ne_of_gt hpm]
        _ = |ε_mp / ε_pm - 1| * |ε_pm| := abs_mul _ _
        _ = |ε_mp / ε_pm - 1| * ε_pm := by rw [abs_of_pos hpm]
    rw [hid]
    exact mul_le_mul_of_nonneg_right hrat₁ hpm.le
  have hdiff₂ : |ε_pm - ε_mm| ≤ 2 * δ₂ * ε_pm := by
    have hid : |ε_pm - ε_mm| = |ε_mm / ε_pm - 1| * ε_pm := by
      calc |ε_pm - ε_mm| = |ε_mm - ε_pm| := abs_sub_comm _ _
        _ = |(ε_mm / ε_pm - 1) * ε_pm| := by congr 1; field_simp [ne_of_gt hpm]
        _ = |ε_mm / ε_pm - 1| * |ε_pm| := abs_mul _ _
        _ = |ε_mm / ε_pm - 1| * ε_pm := by rw [abs_of_pos hpm]
    rw [hid]
    exact mul_le_mul_of_nonneg_right hrat₂ hpm.le
  refine ⟨hpm_le1, by linarith, hdiff₁, hdiff₂, ?_, hcube_le4⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma biquadratic_bernoulli_pow_ge (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : (1 + (k : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ k * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (k : ℝ) * δ ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg δ)
    linarith

private lemma biquadratic_nat_sqrt_le_cast {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsq : (Real.sqrt (d : ℝ)) ^ 2 ≤ (d : ℝ) ^ 2 := by
    rw [Real.sq_sqrt hd_pos.le]; nlinarith
  exact (abs_le_of_sq_le_sq' hsq hd_pos.le).2

private lemma biquadratic_2d_log_q_upper_bound
    {u v₁ v₂ P_r Q_r R_r M_r C_lead ε_pp q_r : ℝ}
    (hu : 0 < u) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hM1 : 1 ≤ M_r) (hPM : P_r ≤ M_r ^ 2)
    (hQv : Q_r * v₁ ≤ P_r * u + v₁) (hRv : R_r * v₂ ≤ P_r * u + v₂)
    (hC_pos : 0 < C_lead) (hε_pos : 0 < ε_pp) (hq_pos : 0 < q_r)
    (hq_hi : q_r ≤ C_lead * ε_pp)
    (hlog_pp : 2 * Real.log ε_pp = P_r * u + Q_r * v₁ + R_r * v₂) :
    Real.log q_r ≤ (max 0 (Real.log C_lead) + (3 * u + v₁ + v₂) + 1) * M_r ^ 2 := by
  have hM2_ge1 : 1 ≤ M_r ^ 2 := by nlinarith
  have hPu : P_r * u ≤ u * M_r ^ 2 := by
    calc P_r * u ≤ M_r ^ 2 * u := mul_le_mul_of_nonneg_right hPM hu.le
      _ = u * M_r ^ 2 := mul_comm _ _
  have hQv_M : Q_r * v₁ ≤ (u + v₁) * M_r ^ 2 := by
    have hv1_M : v₁ ≤ v₁ * M_r ^ 2 := le_mul_of_one_le_right hv₁.le hM2_ge1
    linarith
  have hRv_M : R_r * v₂ ≤ (u + v₂) * M_r ^ 2 := by
    have hv2_M : v₂ ≤ v₂ * M_r ^ 2 := le_mul_of_one_le_right hv₂.le hM2_ge1
    linarith
  have hlog_pp_le : Real.log ε_pp ≤ (3 * u + v₁ + v₂) * M_r ^ 2 := by
    have h0 : 0 ≤ (3 * u + v₁ + v₂) * M_r ^ 2 := by positivity
    linarith
  have hlog_q1 : Real.log q_r ≤ Real.log C_lead + Real.log ε_pp := by
    calc Real.log q_r ≤ Real.log (C_lead * ε_pp) := Real.log_le_log hq_pos hq_hi
      _ = Real.log C_lead + Real.log ε_pp := Real.log_mul (ne_of_gt hC_pos) (ne_of_gt hε_pos)
  have hm1 : Real.log C_lead ≤ max 0 (Real.log C_lead) := le_max_right _ _
  have hm0 : 0 ≤ max (0 : ℝ) (Real.log C_lead) := le_max_left _ _
  have hm_M : max (0 : ℝ) (Real.log C_lead) ≤ max 0 (Real.log C_lead) * M_r ^ 2 :=
    le_mul_of_one_le_right hm0 hM2_ge1
  have h1_le_M2 : 0 ≤ 1 * M_r ^ 2 := by positivity
  linarith

private lemma biquadratic_double_peck_scale_step {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {u_a v_a u_b v_b u_ab v_ab : ℤ}
    (hua : 2 ≤ u_a) (hva : 1 ≤ v_a) (hna : u_a ^ 2 - (a : ℤ) * v_a ^ 2 = 1)
    (hub : 2 ≤ u_b) (hvb : 1 ≤ v_b) (hnb : u_b ^ 2 - (b : ℤ) * v_b ^ 2 = 1)
    (huab : 2 ≤ u_ab) (hvab : 1 ≤ v_ab)
    (hnab : u_ab ^ 2 - ((a * b : ℕ) : ℤ) * v_ab ^ 2 = 1)
    (N : ℕ) :
    let lam_a := (u_a : ℝ) + (v_a : ℝ) * Real.sqrt (a : ℝ)
    let lam_b := (u_b : ℝ) + (v_b : ℝ) * Real.sqrt (b : ℝ)
    let lam_ab := (u_ab : ℝ) + (v_ab : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ)
    let u_log : ℝ := 2 * Real.log lam_a
    let v₁_log : ℝ := 2 * Real.log lam_b
    let v₂_log : ℝ := 2 * Real.log lam_ab
    let K_tot : ℝ := max 0 (Real.log (Real.sqrt (a : ℝ))) +
      (3 * u_log + v₁_log + v₂_log) + 1
    let C : ℝ := 6 * (a : ℝ) ^ 4 * (b : ℝ) ^ 2 * v₁_log * v₂_log * K_tot + 1
    ∃ q : ℕ, max N 2 ≤ q ∧
      (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (a : ℝ)) *
        nearestIntDist ((q : ℝ) * Real.sqrt (b : ℝ)) *
        nearestIntDist ((q : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ)) ≤
          C / Real.log (q : ℝ) := by
  have ha1 : 1 ≤ a := by by_contra h0; exact ha ⟨0, by omega⟩
  have hb1 : 1 ≤ b := by by_contra h0; exact hb ⟨0, by omega⟩
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hsqrta_ge1 : (1 : ℝ) ≤ Real.sqrt (a : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast ha1)
  have hsqrta_le : Real.sqrt (a : ℝ) ≤ (a : ℝ) := biquadratic_nat_sqrt_le_cast ha1
  have hsqrtb_le : Real.sqrt (b : ℝ) ≤ (b : ℝ) := biquadratic_nat_sqrt_le_cast hb1
  obtain ⟨hlama_gt2, _⟩ := pell_conjugate_eq_inv hua hva hna
  obtain ⟨hlamb_gt2, _⟩ := pell_conjugate_eq_inv hub hvb hnb
  obtain ⟨hlamab_gt2, _⟩ := pell_conjugate_eq_inv huab hvab hnab
  set lam_a := (u_a : ℝ) + (v_a : ℝ) * Real.sqrt (a : ℝ)
  set lam_b := (u_b : ℝ) + (v_b : ℝ) * Real.sqrt (b : ℝ)
  set lam_ab := (u_ab : ℝ) + (v_ab : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ)
  let u_log : ℝ := 2 * Real.log lam_a
  let v₁_log : ℝ := 2 * Real.log lam_b
  let v₂_log : ℝ := 2 * Real.log lam_ab
  have hu_pos : 0 < u_log := by
    dsimp [u_log]; exact mul_pos two_pos (Real.log_pos (by linarith))
  have hv₁_pos : 0 < v₁_log := by
    dsimp [v₁_log]; exact mul_pos two_pos (Real.log_pos (by linarith))
  have hv₂_pos : 0 < v₂_log := by
    dsimp [v₂_log]; exact mul_pos two_pos (Real.log_pos (by linarith))
  have hind := biquadratic_pell_log_rat_linear_independent ha hb hab hua hva hub hvb
  let P_min : ℕ := 4 * max N 2 + 8
  let M_min : ℕ := max (⌊4 * v₁_log⌋₊ + 1) (⌊4 * v₂_log⌋₊ + 1)
  obtain ⟨M, P, Q, R, hM_ge, hP_ge, hPM, hQ_le, hR_le, hdiff₁, hdiff₂⟩ :=
    exists_dirichlet_2d_pos_linear_diff_lt_large hu_pos hv₁_pos hv₂_pos hind P_min M_min
  have hM1 : 1 ≤ M := (le_max_right M_min 1).trans hM_ge
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hM_min_le : M_min ≤ M := (le_max_left M_min 1).trans hM_ge
  have hδ₁_le : v₁_log / (M : ℝ) ≤ 1 / 4 := by
    have hgt : 4 * v₁_log < (M : ℝ) :=
      (Nat.lt_floor_add_one (4 * v₁_log)).trans_le
        (by exact_mod_cast ((le_max_left _ _).trans hM_min_le))
    rw [div_le_iff₀ hM_pos]; linarith
  have hδ₂_le : v₂_log / (M : ℝ) ≤ 1 / 4 := by
    have hgt : 4 * v₂_log < (M : ℝ) :=
      (Nat.lt_floor_add_one (4 * v₂_log)).trans_le
        (by exact_mod_cast ((le_max_right _ _).trans hM_min_le))
    rw [div_le_iff₀ hM_pos]; linarith
  let e := biquadraticMul a b
    (biquadraticMul a b (biquadraticPow a b (u_a, v_a, 0, 0) P)
      (biquadraticPow a b (u_b, 0, v_b, 0) Q))
    (biquadraticPow a b (u_ab, 0, 0, v_ab) R)
  obtain ⟨_, _, _, hpp_pos, hpm_pos, hmp_pos, hmm_pos, hpp_pow, hprod, hlog_pp, hlog_mp, hlog_mm⟩ :=
    biquadratic_rank3_unit_conjugates a b hua hva hna hub hvb hnb huab hvab hnab P Q R
  set ε_pp := biquadraticEmbed a b 1 1 e
  set ε_pm := biquadraticEmbed a b 1 (-1) e
  set ε_mp := biquadraticEmbed a b (-1) 1 e
  set ε_mm := biquadraticEmbed a b (-1) (-1) e
  have hpp_gt_P : 1 + (P : ℝ) < ε_pp := by
    have hbern := biquadratic_bernoulli_pow_ge 1 zero_le_one P
    have h2_lt : (2 : ℝ) ^ P ≤ lam_a ^ P := pow_le_pow_left₀ (by norm_num) hlama_gt2.le P
    have h11 : (1 + 1 : ℝ) ^ P = (2 : ℝ) ^ P := by norm_num
    rw [h11] at hbern
    have hP1 : 1 ≤ P := (by dsimp [P_min]; omega : 1 ≤ P_min).trans hP_ge
    have hstrict : (2 : ℝ) ^ P < lam_a ^ P := pow_lt_pow_left₀ hlama_gt2 (by norm_num) (by omega)
    linarith
  have hP_ge_r : (4 * ((max N 2 : ℕ) : ℝ) + 8) ≤ (P : ℝ) := by
    have : P_min ≤ P := hP_ge
    dsimp [P_min] at this
    exact_mod_cast this
  have hpp_ge4 : 4 ≤ ε_pp := by
    have : (0 : ℝ) ≤ ((max N 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hlog₁_le : |Real.log (ε_mp / ε_pm)| ≤ v₁_log / (M : ℝ) := by
    rw [hlog_mp]
    have : 2 * ((Q : ℝ) * Real.log lam_b - (P : ℝ) * Real.log lam_a) =
        (Q : ℝ) * v₁_log - (P : ℝ) * u_log := by dsimp [u_log, v₁_log]; ring
    rw [this]; exact hdiff₁.le
  have hlog₂_le : |Real.log (ε_mm / ε_pm)| ≤ v₂_log / (M : ℝ) := by
    rw [hlog_mm]
    have : 2 * ((R : ℝ) * Real.log lam_ab - (P : ℝ) * Real.log lam_a) =
        (R : ℝ) * v₂_log - (P : ℝ) * u_log := by dsimp [u_log, v₂_log]; ring
    rw [this]; exact hdiff₂.le
  obtain ⟨hpm_le1, hsum_mp_mm, hsub_mp, hsub_mm, htail_le4, hcube_le4⟩ :=
    biquadratic_balanced_polynomial_bounds hpp_pos hpm_pos hmp_pos hmm_pos hprod hpp_ge4
      hδ₁_le hδ₂_le hlog₁_le hlog₂_le
  obtain ⟨hq_eq, hp₁_eq, hp₂_eq, hp₃_eq⟩ := biquadratic_sqrt_a_multiplier_identities a b e
  set q_Z : ℤ := (a : ℤ) * e.2.1
  set p₁ : ℤ := (a : ℤ) * e.1
  set p₂ : ℤ := (a : ℤ) * (b : ℤ) * e.2.2.2
  set p₃ : ℤ := (a : ℤ) * (b : ℤ) * e.2.2.1
  have hqZ_lo : ((max N 2 : ℕ) : ℝ) ≤ (q_Z : ℝ) := by
    have h1 : ε_pp - 4 ≤ ε_pp + ε_pm - ε_mp - ε_mm := by
      have := (abs_le.mp htail_le4).1; linarith
    have h2 : 4 * ((max N 2 : ℕ) : ℝ) ≤ ε_pp - 4 := by linarith
    have h3 : ((max N 2 : ℕ) : ℝ) ≤ (1 / 4) * (ε_pp + ε_pm - ε_mp - ε_mm) := by linarith
    calc ((max N 2 : ℕ) : ℝ)
        = 1 * ((max N 2 : ℕ) : ℝ) := (one_mul _).symm
      _ ≤ Real.sqrt (a : ℝ) * ((1 / 4) * (ε_pp + ε_pm - ε_mp - ε_mm)) :=
          mul_le_mul hsqrta_ge1 h3 (Nat.cast_nonneg _) (by positivity)
      _ = (q_Z : ℝ) := by rw [hq_eq]; ring
  have hqZ_hi : (q_Z : ℝ) ≤ Real.sqrt (a : ℝ) * ε_pp := by
    have h1 : ε_pp + ε_pm - ε_mp - ε_mm ≤ 4 * ε_pp := by linarith
    calc (q_Z : ℝ) = (Real.sqrt (a : ℝ) / 4) * (ε_pp + ε_pm - ε_mp - ε_mm) := hq_eq
      _ ≤ (Real.sqrt (a : ℝ) / 4) * (4 * ε_pp) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Real.sqrt (a : ℝ) * ε_pp := by ring
  have hqZ_nonneg : 0 ≤ q_Z := by
    have hr : (0 : ℝ) ≤ (q_Z : ℝ) := (Nat.cast_nonneg (max N 2)).trans hqZ_lo
    exact_mod_cast hr
  have hq_cast : (q_Z.toNat : ℝ) = (q_Z : ℝ) := by
    have hz : ((q_Z.toNat : ℤ) : ℝ) = (q_Z : ℝ) := by rw [Int.toNat_of_nonneg hqZ_nonneg]
    exact_mod_cast hz
  have hq_ge : max N 2 ≤ q_Z.toNat := by
    have hr : ((max N 2 : ℕ) : ℝ) ≤ (q_Z.toNat : ℝ) := hqZ_lo.trans_eq hq_cast.symm
    exact_mod_cast hr
  have hq_ge2 : (2 : ℝ) ≤ (q_Z.toNat : ℝ) := by exact_mod_cast ((le_max_right N 2).trans hq_ge)
  have hlog_q_pos : 0 < Real.log (q_Z.toNat : ℝ) :=
    lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log two_pos hq_ge2)
  have hPM_r : (P : ℝ) ≤ (M : ℝ) ^ 2 := by
    have h1 : (P : ℝ) ≤ ((M * M : ℕ) : ℝ) := Nat.cast_le.mpr hPM
    push_cast at h1
    simpa only [sq] using h1
  let K_tot : ℝ := max 0 (Real.log (Real.sqrt (a : ℝ))) +
    (3 * u_log + v₁_log + v₂_log) + 1
  have hlog_q_le : Real.log (q_Z.toNat : ℝ) ≤ K_tot * (M : ℝ) ^ 2 :=
    biquadratic_2d_log_q_upper_bound hu_pos hv₁_pos hv₂_pos
      (by exact_mod_cast hM1) hPM_r hQ_le hR_le
      (by positivity) hpp_pos (by linarith) (hq_cast ▸ hqZ_hi)
      (by rw [hlog_pp]; dsimp [u_log, v₁_log, v₂_log]; ring)
  have hd_a : nearestIntDist ((q_Z.toNat : ℝ) * Real.sqrt (a : ℝ)) ≤
      ((3 * (a : ℝ)) / 2) * ε_pm := by
    calc nearestIntDist ((q_Z.toNat : ℝ) * Real.sqrt (a : ℝ))
        ≤ |(q_Z.toNat : ℝ) * Real.sqrt (a : ℝ) - (p₁ : ℝ)| := nearestIntDist_le_abs_sub_int _ p₁
      _ = ((a : ℝ) / 2) * (ε_mp + ε_mm) := by
          rw [hq_cast, hp₁_eq, neg_mul, abs_neg, abs_mul,
            abs_of_pos (by positivity : 0 < (a : ℝ) / 2),
            abs_of_pos (add_pos hmp_pos hmm_pos)]
      _ ≤ ((a : ℝ) / 2) * (3 * ε_pm) := mul_le_mul_of_nonneg_left hsum_mp_mm (by positivity)
      _ = ((3 * (a : ℝ)) / 2) * ε_pm := by ring
  have hd_b : nearestIntDist ((q_Z.toNat : ℝ) * Real.sqrt (b : ℝ)) ≤
      (a : ℝ) * (b : ℝ) * (v₂_log / (M : ℝ)) * ε_pm := by
    have hcoeff : (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) / 2 ≤ ((a : ℝ) * (b : ℝ)) / 2 := by
      have : Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) ≤ (a : ℝ) * (b : ℝ) :=
        mul_le_mul hsqrta_le hsqrtb_le (Real.sqrt_nonneg _) ha_pos.le
      linarith
    calc nearestIntDist ((q_Z.toNat : ℝ) * Real.sqrt (b : ℝ))
        ≤ |(q_Z.toNat : ℝ) * Real.sqrt (b : ℝ) - (p₂ : ℝ)| := nearestIntDist_le_abs_sub_int _ p₂
      _ = ((Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) / 2) * |ε_pm - ε_mm| := by
          rw [hq_cast, hp₂_eq, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (((a : ℝ) * (b : ℝ)) / 2) * (2 * (v₂_log / (M : ℝ)) * ε_pm) :=
          mul_le_mul hcoeff hsub_mm (abs_nonneg _) (by positivity)
      _ = (a : ℝ) * (b : ℝ) * (v₂_log / (M : ℝ)) * ε_pm := by ring
  have hd_ab : nearestIntDist ((q_Z.toNat : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ)) ≤
      (a : ℝ) * (b : ℝ) * (v₁_log / (M : ℝ)) * ε_pm := by
    have hcoeff : ((a : ℝ) * Real.sqrt (b : ℝ)) / 2 ≤ ((a : ℝ) * (b : ℝ)) / 2 := by
      have : (a : ℝ) * Real.sqrt (b : ℝ) ≤ (a : ℝ) * (b : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrtb_le ha_pos.le
      linarith
    calc nearestIntDist ((q_Z.toNat : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ))
        ≤ |(q_Z.toNat : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ) - (p₃ : ℝ)| :=
          nearestIntDist_le_abs_sub_int _ p₃
      _ = (((a : ℝ) * Real.sqrt (b : ℝ)) / 2) * |ε_pm - ε_mp| := by
          rw [hq_cast, hp₃_eq, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (((a : ℝ) * (b : ℝ)) / 2) * (2 * (v₁_log / (M : ℝ)) * ε_pm) :=
          mul_le_mul hcoeff hsub_mp (abs_nonneg _) (by positivity)
      _ = (a : ℝ) * (b : ℝ) * (v₁_log / (M : ℝ)) * ε_pm := by ring
  have hq_le_a : (q_Z.toNat : ℝ) ≤ (a : ℝ) * ε_pp := by
    calc (q_Z.toNat : ℝ) ≤ Real.sqrt (a : ℝ) * ε_pp := hq_cast ▸ hqZ_hi
      _ ≤ (a : ℝ) * ε_pp := mul_le_mul_of_nonneg_right hsqrta_le hpp_pos.le
  have hprod1 : (q_Z.toNat : ℝ) * nearestIntDist ((q_Z.toNat : ℝ) * Real.sqrt (a : ℝ)) ≤
      ((a : ℝ) * ε_pp) * (((3 * (a : ℝ)) / 2) * ε_pm) :=
    mul_le_mul hq_le_a hd_a (nearestIntDist_nonneg _) (by positivity)
  have hprod2 : (q_Z.toNat : ℝ) * nearestIntDist ((q_Z.toNat : ℝ) * Real.sqrt (a : ℝ)) *
      nearestIntDist ((q_Z.toNat : ℝ) * Real.sqrt (b : ℝ)) ≤
      (((a : ℝ) * ε_pp) * (((3 * (a : ℝ)) / 2) * ε_pm)) *
        ((a : ℝ) * (b : ℝ) * (v₂_log / (M : ℝ)) * ε_pm) :=
    mul_le_mul hprod1 hd_b (nearestIntDist_nonneg _) (by positivity)
  have hprod3 : (q_Z.toNat : ℝ) * nearestIntDist ((q_Z.toNat : ℝ) * Real.sqrt (a : ℝ)) *
      nearestIntDist ((q_Z.toNat : ℝ) * Real.sqrt (b : ℝ)) *
      nearestIntDist ((q_Z.toNat : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ)) ≤
      ((((a : ℝ) * ε_pp) * (((3 * (a : ℝ)) / 2) * ε_pm)) *
        ((a : ℝ) * (b : ℝ) * (v₂_log / (M : ℝ)) * ε_pm)) *
        ((a : ℝ) * (b : ℝ) * (v₁_log / (M : ℝ)) * ε_pm) :=
    mul_le_mul hprod2 hd_ab (nearestIntDist_nonneg _) (by positivity)
  have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := sq_pos_of_pos hM_pos
  have hrhs_eq :
      ((((a : ℝ) * ε_pp) * (((3 * (a : ℝ)) / 2) * ε_pm)) *
        ((a : ℝ) * (b : ℝ) * (v₂_log / (M : ℝ)) * ε_pm)) *
        ((a : ℝ) * (b : ℝ) * (v₁_log / (M : ℝ)) * ε_pm) =
      (((3 / 2 : ℝ) * (a : ℝ) ^ 4 * (b : ℝ) ^ 2 * v₁_log * v₂_log) / (M : ℝ) ^ 2) *
        (ε_pp * ε_pm ^ 3) := by
    field_simp [ne_of_gt hM_pos]
  rw [hrhs_eq] at hprod3
  have hM2_inv : 1 / (M : ℝ) ^ 2 ≤ K_tot / Real.log (q_Z.toNat : ℝ) := by
    rw [div_le_div_iff₀ hM2_pos hlog_q_pos]; linarith
  refine ⟨q_Z.toNat, hq_ge, ?_⟩
  calc (q_Z.toNat : ℝ) * nearestIntDist ((q_Z.toNat : ℝ) * Real.sqrt (a : ℝ)) *
        nearestIntDist ((q_Z.toNat : ℝ) * Real.sqrt (b : ℝ)) *
        nearestIntDist ((q_Z.toNat : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ))
      ≤ (((3 / 2 : ℝ) * (a : ℝ) ^ 4 * (b : ℝ) ^ 2 * v₁_log * v₂_log) / (M : ℝ) ^ 2) * 4 :=
        hprod3.trans (mul_le_mul_of_nonneg_left hcube_le4 (by positivity))
    _ = (6 * (a : ℝ) ^ 4 * (b : ℝ) ^ 2 * v₁_log * v₂_log) * (1 / (M : ℝ) ^ 2) := by ring
    _ ≤ (6 * (a : ℝ) ^ 4 * (b : ℝ) ^ 2 * v₁_log * v₂_log) *
          (K_tot / Real.log (q_Z.toNat : ℝ)) :=
        mul_le_mul_of_nonneg_left hM2_inv (by positivity)
    _ = (6 * (a : ℝ) ^ 4 * (b : ℝ) ^ 2 * v₁_log * v₂_log * K_tot) /
          Real.log (q_Z.toNat : ℝ) := by ring
    _ ≤ (6 * (a : ℝ) ^ 4 * (b : ℝ) ^ 2 * v₁_log * v₂_log * K_tot + 1) /
          Real.log (q_Z.toNat : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hlog_q_pos.le

/-- **Unconditional Double-Cancellation `O(1 / log q)` Biquadratic Theorem Across All Surd Triples
`(√a, √b, √(a b))` (`¬ IsSquare a`, `¬ IsSquare b`, `¬ IsSquare (a b)`)**:
combining rank-3 Pell unit balancing with the Klein-four `ν = √a` Walsh–Hadamard double
cancellation yields infinitely many denominators `q ≥ 2` satisfying
`q · ‖q √a‖ · ‖q √b‖ · ‖q √(a b)‖ ≤ C / log q` (squaring generic degree-4 Peck's
`O((log q)⁻¹/²)` decay rate to `O(1 / log q)`). -/
theorem biquadratic_double_peck_logarithmic_bound {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ q : ℕ,
      max N 2 ≤ q ∧
        (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (a : ℝ)) *
          nearestIntDist ((q : ℝ) * Real.sqrt (b : ℝ)) *
          nearestIntDist ((q : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ)) ≤
            C / Real.log (q : ℝ) := by
  obtain ⟨u_a, v_a, hua, hva, hna⟩ := exists_pell_unit ha
  obtain ⟨u_b, v_b, hub, hvb, hnb⟩ := exists_pell_unit hb
  obtain ⟨u_ab, v_ab, huab, hvab, hnab⟩ := exists_pell_unit hab
  obtain ⟨hlama_gt2, _⟩ := pell_conjugate_eq_inv hua hva hna
  obtain ⟨hlamb_gt2, _⟩ := pell_conjugate_eq_inv hub hvb hnb
  obtain ⟨hlamab_gt2, _⟩ := pell_conjugate_eq_inv huab hvab hnab
  have ha1 : 1 ≤ a := by by_contra h0; exact ha ⟨0, by omega⟩
  have hb1 : 1 ≤ b := by by_contra h0; exact hb ⟨0, by omega⟩
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  let lam_a := (u_a : ℝ) + (v_a : ℝ) * Real.sqrt (a : ℝ)
  let lam_b := (u_b : ℝ) + (v_b : ℝ) * Real.sqrt (b : ℝ)
  let lam_ab := (u_ab : ℝ) + (v_ab : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ)
  let u_log : ℝ := 2 * Real.log lam_a
  let v₁_log : ℝ := 2 * Real.log lam_b
  let v₂_log : ℝ := 2 * Real.log lam_ab
  let K_tot : ℝ := max 0 (Real.log (Real.sqrt (a : ℝ))) +
    (3 * u_log + v₁_log + v₂_log) + 1
  let C : ℝ := 6 * (a : ℝ) ^ 4 * (b : ℝ) ^ 2 * v₁_log * v₂_log * K_tot + 1
  have hu_pos : 0 < u_log := mul_pos two_pos (Real.log_pos (by dsimp [lam_a]; linarith))
  have hv₁_pos : 0 < v₁_log := mul_pos two_pos (Real.log_pos (by dsimp [lam_b]; linarith))
  have hv₂_pos : 0 < v₂_log := mul_pos two_pos (Real.log_pos (by dsimp [lam_ab]; linarith))
  have hK_pos : 0 < K_tot := by
    have : 0 ≤ max (0 : ℝ) (Real.log (Real.sqrt (a : ℝ))) := le_max_left _ _
    dsimp [K_tot]; linarith
  have hC_pos : 0 < C := by dsimp [C]; positivity
  exact ⟨C, hC_pos, fun N =>
    biquadratic_double_peck_scale_step ha hb hab hua hva hna hub hvb hnb huab hvab hnab N⟩

/-- **Quantitative `O(1 / log q)` Double-Cancellation Theorem for `(√2, √3, √6)`**:
matching our Phase 13 3D repulsion lower bound `1 ≤ 244944 q max(‖q √2‖, ‖q √3‖, ‖q √6‖)³`,
there exists `C > 0` such that infinitely many `q ≥ 2` satisfy
`q · ‖q √2‖ · ‖q √3‖ · ‖q √6‖ ≤ C / log q`. -/
theorem sqrt2_sqrt3_sqrt6_double_peck_logarithmic_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ q : ℕ,
      max N 2 ≤ q ∧
        (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt 2) *
          nearestIntDist ((q : ℝ) * Real.sqrt 3) *
          nearestIntDist ((q : ℝ) * Real.sqrt 6) ≤
            C / Real.log (q : ℝ) := by
  have h2 : ¬ IsSquare (2 : ℕ) := by
    rintro ⟨k, hk⟩
    have hk2 : k ≤ 2 := by nlinarith
    interval_cases k <;> simp_all
  have h3 : ¬ IsSquare (3 : ℕ) := by
    rintro ⟨k, hk⟩
    have hk2 : k ≤ 2 := by nlinarith
    interval_cases k <;> simp_all
  have h6 : ¬ IsSquare (2 * 3 : ℕ) := by
    rintro ⟨k, hk⟩
    have hk3 : k ≤ 3 := by nlinarith
    interval_cases k <;> simp_all
  simpa using biquadratic_double_peck_logarithmic_bound h2 h3 h6

/-- **Unconditional 3D Multiplicative Littlewood Decay Across All Biquadratic Surd Triples
`(√a, √b, √(a b))`**:
for every `¬ IsSquare a`, `¬ IsSquare b`, `¬ IsSquare (a b)` and every `ε > 0`, `N ∈ ℕ`, there
exists `q ≥ max N 1` such that `q · ‖q √a‖ · ‖q √b‖ · ‖q √(a b)‖ < ε`. -/
theorem littlewoodTriple_biquadratic_surds {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b)) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ q : ℕ,
      N ≤ q ∧ 1 ≤ q ∧
        (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (a : ℝ)) *
          nearestIntDist ((q : ℝ) * Real.sqrt (b : ℝ)) *
          nearestIntDist ((q : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ)) < ε := by
  obtain ⟨C, _, hpeck⟩ := biquadratic_double_peck_logarithmic_bound ha hb hab
  intro ε hε N
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let k : ℕ := ⌊C / (ε * Real.log 2)⌋₊ + 2
  obtain ⟨q, hq_ge, hq_bd⟩ := hpeck (max N (2 ^ k))
  have hN_le : N ≤ q := (le_max_left N (2 ^ k)).trans ((le_max_left _ 2).trans hq_ge)
  have hq1 : 1 ≤ q := (by omega : 1 ≤ 2).trans ((le_max_right _ 2).trans hq_ge)
  have h2k_r : (2 : ℝ) ^ k ≤ (q : ℝ) :=
    by exact_mod_cast ((le_max_right N (2 ^ k)).trans ((le_max_left _ 2).trans hq_ge))
  have hlog_ge : (k : ℝ) * Real.log 2 ≤ Real.log (q : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos two_pos k) h2k_r
  have hC_lt : C < ε * Real.log (q : ℝ) := by
    have hk_gt : C / (ε * Real.log 2) < (k : ℝ) := by
      have hfl := Nat.lt_floor_add_one (C / (ε * Real.log 2))
      have hk_eq : (k : ℝ) = (⌊C / (ε * Real.log 2)⌋₊ : ℝ) + 2 := by dsimp [k]; push_cast; rfl
      linarith
    have hmul := mul_lt_mul_of_pos_right hk_gt (mul_pos hε hlog2)
    rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos hε hlog2))] at hmul
    nlinarith
  have hlog_q_pos : 0 < Real.log (q : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by dsimp [k]; positivity
    exact lt_of_lt_of_le (mul_pos hk_pos hlog2) hlog_ge
  exact ⟨q, hN_le, hq1, lt_of_le_of_lt hq_bd ((div_lt_iff₀ hlog_q_pos).mpr hC_lt)⟩

/-- Unconditional 3D Littlewood decay for `(√2, √3, √6)`. -/
theorem littlewoodTriple_sqrt2_sqrt3_sqrt6 :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ q : ℕ,
      N ≤ q ∧ 1 ≤ q ∧
        (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt 2) *
          nearestIntDist ((q : ℝ) * Real.sqrt 3) *
          nearestIntDist ((q : ℝ) * Real.sqrt 6) < ε := by
  have h2 : ¬ IsSquare (2 : ℕ) := by
    rintro ⟨k, hk⟩
    have hk2 : k ≤ 2 := by nlinarith
    interval_cases k <;> simp_all
  have h3 : ¬ IsSquare (3 : ℕ) := by
    rintro ⟨k, hk⟩
    have hk2 : k ≤ 2 := by nlinarith
    interval_cases k <;> simp_all
  have h6 : ¬ IsSquare (2 * 3 : ℕ) := by
    rintro ⟨k, hk⟩
    have hk3 : k ≤ 3 := by nlinarith
    interval_cases k <;> simp_all
  simpa using littlewoodTriple_biquadratic_surds h2 h3 h6

/-! ## Section 2: Universal Gauss-Convergent Rational Cluster Theorem & 2D Convergent-Window Rational Hyperplane Annihilation on `Bad(ℝ)²` -/

/-- Canonical `n`-th Gauss continued-fraction convergent denominator `Q_n(α)` of `α ∈ ℝ`
(defined via the Gauss expansion `gaussPQ (Int.fract α)`). -/
noncomputable def gaussConvDen (α : ℝ) (n : ℕ) : ℕ :=
  cfDen (gaussPQ (Int.fract α)) n

/-- Consecutive continued-fraction denominators `cfDen b n` and `cfDen b (n + 1)` are coprime
for every partial-quotient sequence `b : ℕ → ℕ`. -/
theorem cfDen_coprime_succ (b : ℕ → ℕ) (n : ℕ) :
    Nat.Coprime (cfDen b n) (cfDen b (n + 1)) := by
  apply Nat.dvd_one.mp
  have hdet := cf_det_alternating b n
  let g : ℕ := Nat.gcd (cfDen b n) (cfDen b (n + 1))
  have hg1 : (g : ℤ) ∣ (cfDen b n : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hg2 : (g : ℤ) ∣ (cfDen b (n + 1) : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hgdvd : (g : ℤ) ∣ (-1 : ℤ) ^ n := by
    rw [← hdet]
    exact dvd_sub (dvd_mul_of_dvd_right hg1 _) (dvd_mul_of_dvd_right hg2 _)
  have habs : g ∣ ((-1 : ℤ) ^ n).natAbs := Int.natCast_dvd.mp hgdvd
  have hone : ((-1 : ℤ) ^ n).natAbs = 1 := by
    rw [Int.natAbs_pow]; norm_num
  rwa [hone] at habs

theorem cfDen_le_mul_succ_of_le {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k) {M : ℕ}
    (hM : ∀ k, b k ≤ M) (n : ℕ) :
    cfDen b (n + 1) ≤ (M + 1) * cfDen b n := by
  rcases n with _ | m
  · dsimp [cfDen]; have := hM 0; omega
  · dsimp [cfDen]
    have hbm : b (m + 1) ≤ M := hM (m + 1)
    have hmono : cfDen b m ≤ cfDen b (m + 1) := cfDen_mono_succ hb m
    calc b (m + 1) * cfDen b (m + 1) + cfDen b m
        ≤ M * cfDen b (m + 1) + cfDen b (m + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hbm) hmono
      _ = (M + 1) * cfDen b (m + 1) := by ring

theorem cfDen_add_le_pow_mul {b : ℕ → ℕ} (hb : ∀ j, 1 ≤ b j) {M : ℕ}
    (hM : ∀ j, b j ≤ M) (m k : ℕ) :
    cfDen b (m + k) ≤ (M + 1) ^ k * cfDen b m := by
  induction k with
  | zero => simp
  | succ j ih =>
    calc cfDen b (m + (j + 1))
        = cfDen b ((m + j) + 1) := by ring_nf
      _ ≤ (M + 1) * cfDen b (m + j) := cfDen_le_mul_succ_of_le hb hM (m + j)
      _ ≤ (M + 1) * ((M + 1) ^ j * cfDen b m) := Nat.mul_le_mul_left _ ih
      _ = (M + 1) ^ (j + 1) * cfDen b m := by rw [pow_succ']; ring

private lemma fract_irrational_and_Ioo {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) :
    0 < Int.fract α ∧ Int.fract α < 1 ∧ (∀ r : ℚ, (r : ℝ) ≠ Int.fract α) := by
  have hnn : 0 ≤ Int.fract α := Int.fract_nonneg α
  have hlt1 : Int.fract α < 1 := Int.fract_lt_one α
  have hirr_f : ∀ r : ℚ, (r : ℝ) ≠ Int.fract α := by
    intro r hr
    apply hirr (r + (⌊α⌋ : ℚ))
    have hf := Int.floor_add_fract α
    push_cast; linarith
  have hne0 : Int.fract α ≠ 0 := fun h0 => hirr_f 0 (by simpa using h0.symm)
  exact ⟨lt_of_le_of_ne hnn hne0.symm, hlt1, hirr_f⟩

private lemma nearestIntDist_mul_fract_eq (q : ℕ) (α : ℝ) :
    nearestIntDist ((q : ℝ) * Int.fract α) = nearestIntDist ((q : ℝ) * α) := by
  have hsplit : (q : ℝ) * Int.fract α = (q : ℝ) * α - (((q : ℤ) * ⌊α⌋ : ℤ) : ℝ) := by
    have hf := congrArg ((q : ℝ) * ·) (Int.floor_add_fract α)
    push_cast; linarith
  rw [hsplit, nearestIntDist_sub_int]

/-- Fundamental properties of `gaussConvDen α n` for every irrational `α ∈ ℝ \ ℚ`:
`1 ≤ Q_n(α)`, `n ≤ Q_n(α)`, `Coprime Q_n(α) Q_{n+1}(α)`, and
`Q_n(α) · ‖Q_n(α) α‖ < 1 / gaussPQ(fract α)_n ≤ 1`. -/
theorem gaussConvDen_spec {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) (n : ℕ) :
    1 ≤ gaussConvDen α n ∧
      n ≤ gaussConvDen α n ∧
      Nat.Coprime (gaussConvDen α n) (gaussConvDen α (n + 1)) ∧
      (gaussConvDen α n : ℝ) * nearestIntDist ((gaussConvDen α n : ℝ) * α) <
        1 / (gaussPQ (Int.fract α) n : ℝ) ∧
      (gaussConvDen α n : ℝ) * nearestIntDist ((gaussConvDen α n : ℝ) * α) < 1 := by
  obtain ⟨hf0, hf1, hfirr⟩ := fract_irrational_and_Ioo hirr
  have hb1 : ∀ k, 1 ≤ gaussPQ (Int.fract α) k := gaussPQ_ge_one hfirr hf0 hf1
  have hcf_eq : cfReal (gaussPQ (Int.fract α)) = Int.fract α := cfReal_gaussPQ_eq hfirr hf0 hf1
  obtain ⟨hpos1, hge_n⟩ := cfDen_pos hb1 n
  have hlt_pq := cfDen_mul_nearestIntDist_lt_inv_pq hb1 n
  rw [hcf_eq, nearestIntDist_mul_fract_eq] at hlt_pq
  have hinv_le1 : 1 / (gaussPQ (Int.fract α) n : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hb1 n) (Nat.cast_nonneg _)
  exact ⟨hpos1, hge_n, cfDen_coprime_succ _ n, hlt_pq, lt_of_lt_of_le hlt_pq hinv_le1⟩

private lemma nearestIntDist_den_natAbs_mul_le (s : ℤ) (β : ℝ) (r : ℚ) :
    nearestIntDist (((r.den * s.natAbs : ℕ) : ℝ) * β) ≤
      (r.den : ℝ) * nearestIntDist ((s : ℝ) * β - (r : ℝ)) := by
  have hnatAbs : (r.den * s.natAbs : ℕ) = ((r.den : ℤ) * s).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hr_eq : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by
    have hdiv : (r.num : ℝ) / (r.den : ℝ) = (r : ℝ) := by exact_mod_cast Rat.num_div_den r
    have hden_ne : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
    rw [← hdiv]; field_simp [hden_ne]
  have hid : (((r.den : ℤ) * s : ℤ) : ℝ) * β =
      (r.den : ℝ) * ((s : ℝ) * β - (r : ℝ)) + (r.num : ℝ) := by
    push_cast; linear_combination hr_eq
  rw [hnatAbs, nearestIntDist_natAbs_mul, hid, nearestIntDist_add_int]
  exact nearestIntDist_nat_mul_le r.den ((s : ℝ) * β - (r : ℝ))

/-- **Universal 1D Gauss-Convergent Rational Cluster Criterion**:
for **every** irrational `α ∈ ℝ \ ℚ`, **every** `β ∈ ℝ`, and **every** rational `r ∈ ℚ`, if the
Gauss convergent multiples `{Q_m(α) β}` accumulate modulo `1` at `r`
(`∀ δ > 0, ∀ M : ℕ, ∃ m ≥ M, ‖Q_m(α) β - r‖ < δ`), then `LittlewoodPair α β` holds
unconditionally. -/
theorem littlewoodPair_of_gauss_convergent_rat_cluster {α β : ℝ}
    (hirr : ∀ q : ℚ, (q : ℝ) ≠ α) (r : ℚ)
    (hcluster : ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
      nearestIntDist ((gaussConvDen α m : ℝ) * β - (r : ℝ)) < δ) :
    LittlewoodPair α β := by
  intro ε hε N
  have hD1 : 1 ≤ r.den := Nat.pos_of_ne_zero r.den_nz
  have hD_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast hD1
  have hD3_pos : (0 : ℝ) < (r.den : ℝ) ^ 3 := pow_pos hD_pos 3
  obtain ⟨m, hm_ge, hdist⟩ := hcluster (ε / (r.den : ℝ) ^ 3) (div_pos hε hD3_pos) N
  obtain ⟨hQ1, hQm, _, _, hQ_err⟩ := gaussConvDen_spec hirr m
  let q : ℕ := r.den * gaussConvDen α m
  have hq_ge : N ≤ q := hm_ge.trans (hQm.trans (Nat.le_mul_of_pos_left _ hD1))
  have hq1 : 1 ≤ q := Nat.mul_pos hD1 hQ1
  have hd_α : (q : ℝ) * nearestIntDist ((q : ℝ) * α) < (r.den : ℝ) ^ 2 := by
    have hmul : nearestIntDist ((q : ℝ) * α) ≤
        (r.den : ℝ) * nearestIntDist ((gaussConvDen α m : ℝ) * α) := by
      dsimp [q]; push_cast
      rw [mul_assoc]
      exact nearestIntDist_nat_mul_le r.den _
    calc (q : ℝ) * nearestIntDist ((q : ℝ) * α)
        ≤ ((r.den : ℝ) * (gaussConvDen α m : ℝ)) *
            ((r.den : ℝ) * nearestIntDist ((gaussConvDen α m : ℝ) * α)) := by
          exact (mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg q)).trans_eq (by dsimp [q]; push_cast; rfl)
      _ = (r.den : ℝ) ^ 2 *
            ((gaussConvDen α m : ℝ) * nearestIntDist ((gaussConvDen α m : ℝ) * α)) := by ring
      _ < (r.den : ℝ) ^ 2 * 1 := mul_lt_mul_of_pos_left hQ_err (sq_pos_of_pos hD_pos)
      _ = (r.den : ℝ) ^ 2 := mul_one _
  have hd_β : nearestIntDist ((q : ℝ) * β) ≤
      (r.den : ℝ) * nearestIntDist ((gaussConvDen α m : ℝ) * β - (r : ℝ)) := by
    have hs := nearestIntDist_den_natAbs_mul_le (gaussConvDen α m : ℤ) β r
    simpa [q] using hs
  refine ⟨q, hq_ge, hq1, ?_⟩
  have hprod_le : (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) ≤
      (r.den : ℝ) ^ 3 * nearestIntDist ((gaussConvDen α m : ℝ) * β - (r : ℝ)) := by
    calc (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β)
        ≤ (r.den : ℝ) ^ 2 *
            ((r.den : ℝ) * nearestIntDist ((gaussConvDen α m : ℝ) * β - (r : ℝ))) :=
          mul_le_mul hd_α.le hd_β (nearestIntDist_nonneg _) (by positivity)
      _ = (r.den : ℝ) ^ 3 * nearestIntDist ((gaussConvDen α m : ℝ) * β - (r : ℝ)) := by ring
  have hstrict : (r.den : ℝ) ^ 3 * nearestIntDist ((gaussConvDen α m : ℝ) * β - (r : ℝ)) < ε := by
    calc (r.den : ℝ) ^ 3 * nearestIntDist ((gaussConvDen α m : ℝ) * β - (r : ℝ))
        < (r.den : ℝ) ^ 3 * (ε / (r.den : ℝ) ^ 3) := mul_lt_mul_of_pos_left hdist hD3_pos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hD3_pos)
  exact lt_of_le_of_lt hprod_le hstrict

/-- **Roth-Type Cubic Diophantine Repulsion of Gauss-Convergent Cluster Points for Putative
Counterexamples**:
if `α ∈ ℝ \ ℚ`, `β ∈ ℝ`, and `∀ q ≥ N₀, η₀ ≤ q · ‖q α‖ · ‖q β‖` (`η₀ > 0`), then:
1. Every Gauss convergent `Q_m(α) ≥ N₀` satisfies `‖Q_m(α) β - r‖ ≥ η₀ / r.den³` for all `r ∈ ℚ`.
2. Every cluster point `θ ∈ ℝ` of `{Q_m(α) β mod 1}` satisfies `‖θ - r‖ ≥ η₀ / r.den³` (and
   hence `|θ - r| ≥ η₀ / r.den³`, so `θ ∉ ℚ` and `θ` has Diophantine exponent `≤ 3`). -/
theorem gauss_convergent_cluster_cubic_irrationality {α β η₀ : ℝ}
    (hirr : ∀ q : ℚ, (q : ℝ) ≠ α) {N₀ : ℕ}
    (hlow : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β)) :
    (∀ (m : ℕ) (r : ℚ), N₀ ≤ gaussConvDen α m →
        η₀ / (r.den : ℝ) ^ 3 ≤ nearestIntDist ((gaussConvDen α m : ℝ) * β - (r : ℝ))) ∧
      (∀ θ : ℝ,
        (∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
          nearestIntDist ((gaussConvDen α m : ℝ) * β - θ) < δ) →
        ∀ r : ℚ, η₀ / (r.den : ℝ) ^ 3 ≤ nearestIntDist (θ - (r : ℝ)) ∧
          η₀ / (r.den : ℝ) ^ 3 ≤ |θ - (r : ℝ)|) := by
  have hpt : ∀ (m : ℕ) (r : ℚ), N₀ ≤ gaussConvDen α m →
      η₀ / (r.den : ℝ) ^ 3 ≤ nearestIntDist ((gaussConvDen α m : ℝ) * β - (r : ℝ)) := by
    intro m r hm_ge
    have hD1 : 1 ≤ r.den := Nat.pos_of_ne_zero r.den_nz
    have hD_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast hD1
    have hD3_pos : (0 : ℝ) < (r.den : ℝ) ^ 3 := pow_pos hD_pos 3
    obtain ⟨hQ1, _, _, _, hQ_err⟩ := gaussConvDen_spec hirr m
    let q : ℕ := r.den * gaussConvDen α m
    have hq_ge : N₀ ≤ q := hm_ge.trans (Nat.le_mul_of_pos_left _ hD1)
    have hq1 : 1 ≤ q := Nat.mul_pos hD1 hQ1
    have hlo := hlow q hq_ge hq1
    have hd_α : (q : ℝ) * nearestIntDist ((q : ℝ) * α) ≤ (r.den : ℝ) ^ 2 := by
      have hmul : nearestIntDist ((q : ℝ) * α) ≤
          (r.den : ℝ) * nearestIntDist ((gaussConvDen α m : ℝ) * α) := by
        dsimp [q]; push_cast; rw [mul_assoc]; exact nearestIntDist_nat_mul_le r.den _
      calc (q : ℝ) * nearestIntDist ((q : ℝ) * α)
          ≤ ((r.den : ℝ) * (gaussConvDen α m : ℝ)) *
              ((r.den : ℝ) * nearestIntDist ((gaussConvDen α m : ℝ) * α)) := by
            exact (mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg q)).trans_eq (by dsimp [q]; push_cast; rfl)
        _ = (r.den : ℝ) ^ 2 *
              ((gaussConvDen α m : ℝ) * nearestIntDist ((gaussConvDen α m : ℝ) * α)) := by ring
        _ ≤ (r.den : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hQ_err.le (by positivity)
        _ = (r.den : ℝ) ^ 2 := mul_one _
    have hd_β : nearestIntDist ((q : ℝ) * β) ≤
        (r.den : ℝ) * nearestIntDist ((gaussConvDen α m : ℝ) * β - (r : ℝ)) := by
      simpa [q] using nearestIntDist_den_natAbs_mul_le (gaussConvDen α m : ℤ) β r
    have hhi : (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) ≤
        (r.den : ℝ) ^ 3 * nearestIntDist ((gaussConvDen α m : ℝ) * β - (r : ℝ)) := by
      calc (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β)
          ≤ (r.den : ℝ) ^ 2 *
              ((r.den : ℝ) * nearestIntDist ((gaussConvDen α m : ℝ) * β - (r : ℝ))) :=
            mul_le_mul hd_α hd_β (nearestIntDist_nonneg _) (by positivity)
        _ = (r.den : ℝ) ^ 3 * nearestIntDist ((gaussConvDen α m : ℝ) * β - (r : ℝ)) := by ring
    exact (div_le_iff₀' hD3_pos).mpr (hlo.trans hhi)
  refine ⟨hpt, ?_⟩
  intro θ hcl r
  have hdist_ge : η₀ / (r.den : ℝ) ^ 3 ≤ nearestIntDist (θ - (r : ℝ)) := by
    by_contra hlt
    let δ : ℝ := (η₀ / (r.den : ℝ) ^ 3 - nearestIntDist (θ - (r : ℝ))) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith [not_le.mp hlt]
    obtain ⟨m, hm_ge, hm_cl⟩ := hcl δ hδ N₀
    have hQm : N₀ ≤ gaussConvDen α m := hm_ge.trans (gaussConvDen_spec hirr m).2.1
    have hrep := hpt m r hQm
    have htri : nearestIntDist ((gaussConvDen α m : ℝ) * β - (r : ℝ)) ≤
        nearestIntDist ((gaussConvDen α m : ℝ) * β - θ) + nearestIntDist (θ - (r : ℝ)) := by
      have hid : (gaussConvDen α m : ℝ) * β - (r : ℝ) =
          ((gaussConvDen α m : ℝ) * β - θ) + (θ - (r : ℝ)) := by ring
      rw [hid]; exact nearestIntDist_add_le _ _
    dsimp [δ] at hm_cl
    linarith
  exact ⟨hdist_ge, hdist_ge.trans (by simpa using nearestIntDist_le_abs_sub_int (θ - (r : ℝ)) 0)⟩

/-- **Linear Divergence & Uniform Diophantine Control of 2D Gauss-Convergent Windows on `Bad(ℝ)`**:
for every `α ∈ Bad(ℝ)` (`c_α > 0`, Gauss partial quotients `≤ M_α`), every nonzero covector
`(c₀, c₁) ∈ ℤ² \ {(0, 0)}`, and every index `m > c₀.natAbs + c₁.natAbs`, the integer combination
`q'_m = |c₀ Q_m(α) + c₁ Q_{m+1}(α)|` satisfies:
1. `1 ≤ q'_m`,
2. `(c_α / (|c₀| + |c₁|)) · Q_m(α) ≤ q'_m` (automatic linear divergence without periodicity), and
3. `q'_m · ‖q'_m α‖ < (|c₀| + (M_α + 1) |c₁|) · (|c₀| + |c₁|)`. -/
theorem bad_convergent_window_bounds {α c_α : ℝ}
    (hbad_low : ∀ q : ℕ, 1 ≤ q → c_α ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * α))
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ α)
    {M_α : ℕ} (hM_α : ∀ n : ℕ, gaussPQ (Int.fract α) n ≤ M_α)
    {c₀ c₁ : ℤ} (hc_ne : c₀ ≠ 0 ∨ c₁ ≠ 0) {m : ℕ}
    (hm_gt : c₀.natAbs + c₁.natAbs < m) :
    let s : ℤ := c₀ * (gaussConvDen α m : ℤ) + c₁ * (gaussConvDen α (m + 1) : ℤ)
    let q' : ℕ := s.natAbs
    1 ≤ q' ∧
      (c_α / (|(c₀ : ℝ)| + |(c₁ : ℝ)|)) * (gaussConvDen α m : ℝ) ≤ (q' : ℝ) ∧
      (q' : ℝ) * nearestIntDist ((q' : ℝ) * α) <
        (|(c₀ : ℝ)| + ((M_α + 1 : ℕ) : ℝ) * |(c₁ : ℝ)|) * (|(c₀ : ℝ)| + |(c₁ : ℝ)|) := by
  obtain ⟨hf0, hf1, hfirr⟩ := fract_irrational_and_Ioo hirr
  have hb1 : ∀ k, 1 ≤ gaussPQ (Int.fract α) k := gaussPQ_ge_one hfirr hf0 hf1
  obtain ⟨hQ1, hQm, hcop, _, hQ_err⟩ := gaussConvDen_spec hirr m
  obtain ⟨hQ1_next, _, _, _, hQ_next_err⟩ := gaussConvDen_spec hirr (m + 1)
  have hmono : gaussConvDen α m ≤ gaussConvDen α (m + 1) := cfDen_mono_succ hb1 m
  set Q₀ := gaussConvDen α m
  set Q₁ := gaussConvDen α (m + 1)
  let s : ℤ := c₀ * (Q₀ : ℤ) + c₁ * (Q₁ : ℤ)
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hdvd1 : Q₀ ∣ c₁.natAbs * Q₁ := by
      have hz : (Q₀ : ℤ) ∣ c₁ * (Q₁ : ℤ) := ⟨-c₀, by dsimp [s] at hs0; linarith⟩
      have habs : Q₀ ∣ (c₁ * (Q₁ : ℤ)).natAbs := Int.natCast_dvd.mp hz
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at habs
    have hdvd0 : Q₁ ∣ c₀.natAbs * Q₀ := by
      have hz : (Q₁ : ℤ) ∣ c₀ * (Q₀ : ℤ) := ⟨-c₁, by dsimp [s] at hs0; linarith⟩
      have habs : Q₁ ∣ (c₀ * (Q₀ : ℤ)).natAbs := Int.natCast_dvd.mp hz
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at habs
    have hc₁_dvd : Q₀ ∣ c₁.natAbs := hcop.dvd_of_dvd_mul_right hdvd1
    have hc₀_dvd : Q₁ ∣ c₀.natAbs := hcop.symm.dvd_of_dvd_mul_right hdvd0
    have hc₁0 : c₁.natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt hc₁_dvd (lt_of_le_of_lt (Nat.le_add_left _ _) (hm_gt.trans_le hQm))
    have hc₀0 : c₀.natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt hc₀_dvd
        (lt_of_le_of_lt (Nat.le_add_right _ _) (hm_gt.trans_le (hQm.trans hmono)))
    rcases hc_ne with h0 | h1
    · exact h0 (Int.natAbs_eq_zero.mp hc₀0)
    · exact h1 (Int.natAbs_eq_zero.mp hc₁0)
  have hq'_ge1 : 1 ≤ s.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hs_ne)
  have hc_sum_pos : 0 < |(c₀ : ℝ)| + |(c₁ : ℝ)| := by
    rcases hc_ne with h0 | h1
    · have : 0 < |(c₀ : ℝ)| := abs_pos.mpr (by exact_mod_cast h0)
      linarith [abs_nonneg (c₁ : ℝ)]
    · have : 0 < |(c₁ : ℝ)| := abs_pos.mpr (by exact_mod_cast h1)
      linarith [abs_nonneg (c₀ : ℝ)]
  have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ1
  have hQ₁_pos : (0 : ℝ) < (Q₁ : ℝ) := by exact_mod_cast hQ1_next
  have hQ₀_le_Q₁ : (Q₀ : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast hmono
  have herr_s : nearestIntDist ((s.natAbs : ℝ) * α) <
      (|(c₀ : ℝ)| + |(c₁ : ℝ)|) / (Q₀ : ℝ) := by
    have h1 : nearestIntDist ((Q₀ : ℝ) * α) < 1 / (Q₀ : ℝ) := (lt_div_iff₀' hQ₀_pos).mpr hQ_err
    have h2 : nearestIntDist ((Q₁ : ℝ) * α) < 1 / (Q₁ : ℝ) :=
      (lt_div_iff₀' hQ₁_pos).mpr hQ_next_err
    have h2' : nearestIntDist ((Q₁ : ℝ) * α) < 1 / (Q₀ : ℝ) :=
      lt_of_lt_of_le h2 (one_div_le_one_div_of_le hQ₀_pos hQ₀_le_Q₁)
    rw [nearestIntDist_natAbs_mul]
    have hsplit : (s : ℝ) * α = (c₀ : ℝ) * ((Q₀ : ℝ) * α) + (c₁ : ℝ) * ((Q₁ : ℝ) * α) := by
      dsimp [s]; push_cast; ring
    rw [hsplit]
    have hsub1 : nearestIntDist ((c₀ : ℝ) * ((Q₀ : ℝ) * α)) ≤
        |(c₀ : ℝ)| * nearestIntDist ((Q₀ : ℝ) * α) := nearestIntDist_int_mul_le c₀ _
    have hsub2 : nearestIntDist ((c₁ : ℝ) * ((Q₁ : ℝ) * α)) ≤
        |(c₁ : ℝ)| * nearestIntDist ((Q₁ : ℝ) * α) := nearestIntDist_int_mul_le c₁ _
    have htri := (nearestIntDist_add_le _ _).trans (add_le_add hsub1 hsub2)
    have hstrict : |(c₀ : ℝ)| * nearestIntDist ((Q₀ : ℝ) * α) +
        |(c₁ : ℝ)| * nearestIntDist ((Q₁ : ℝ) * α) <
        |(c₀ : ℝ)| * (1 / (Q₀ : ℝ)) + |(c₁ : ℝ)| * (1 / (Q₀ : ℝ)) := by
      rcases hc_ne with hc0_ne | hc1_ne
      · have hp0 : 0 < |(c₀ : ℝ)| := abs_pos.mpr (by exact_mod_cast hc0_ne)
        exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 hp0)
          (mul_le_mul_of_nonneg_left h2'.le (abs_nonneg _))
      · have hp1 : 0 < |(c₁ : ℝ)| := abs_pos.mpr (by exact_mod_cast hc1_ne)
        exact add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left h1.le (abs_nonneg _))
          (mul_lt_mul_of_pos_left h2' hp1)
    calc nearestIntDist ((c₀ : ℝ) * ((Q₀ : ℝ) * α) + (c₁ : ℝ) * ((Q₁ : ℝ) * α))
        < |(c₀ : ℝ)| * (1 / (Q₀ : ℝ)) + |(c₁ : ℝ)| * (1 / (Q₀ : ℝ)) := lt_of_le_of_lt htri hstrict
      _ = (|(c₀ : ℝ)| + |(c₁ : ℝ)|) / (Q₀ : ℝ) := by ring
  have hdiv_lo : (c_α / (|(c₀ : ℝ)| + |(c₁ : ℝ)|)) * (Q₀ : ℝ) ≤ (s.natAbs : ℝ) := by
    have hbad_q := hbad_low s.natAbs hq'_ge1
    have hle : c_α ≤ (s.natAbs : ℝ) * ((|(c₀ : ℝ)| + |(c₁ : ℝ)|) / (Q₀ : ℝ)) :=
      hbad_q.trans (mul_le_mul_of_nonneg_left herr_s.le (Nat.cast_nonneg _))
    have hmul := mul_le_mul_of_nonneg_right hle hQ₀_pos.le
    have hrhs : (s.natAbs : ℝ) * ((|(c₀ : ℝ)| + |(c₁ : ℝ)|) / (Q₀ : ℝ)) * (Q₀ : ℝ) =
        (|(c₀ : ℝ)| + |(c₁ : ℝ)|) * (s.natAbs : ℝ) := by
      field_simp [ne_of_gt hQ₀_pos]
    rw [hrhs] at hmul
    rw [div_mul_eq_mul_div, div_le_iff₀' hc_sum_pos]
    exact hmul
  have hQ₁_le : (Q₁ : ℝ) ≤ ((M_α + 1 : ℕ) : ℝ) * (Q₀ : ℝ) := by
    exact_mod_cast cfDen_le_mul_succ_of_le hb1 hM_α m
  have hq'_hi : (s.natAbs : ℝ) ≤ (|(c₀ : ℝ)| + ((M_α + 1 : ℕ) : ℝ) * |(c₁ : ℝ)|) * (Q₀ : ℝ) := by
    have habs_s : (s.natAbs : ℝ) = |(s : ℝ)| := by
      calc (s.natAbs : ℝ) = ((s.natAbs : ℤ) : ℝ) := (Int.cast_natCast _).symm
        _ = ((|s| : ℤ) : ℝ) := by rw [Int.natCast_natAbs]
        _ = |(s : ℝ)| := Int.cast_abs
    rw [habs_s]
    calc |(s : ℝ)| = |(c₀ : ℝ) * (Q₀ : ℝ) + (c₁ : ℝ) * (Q₁ : ℝ)| := by dsimp [s]; push_cast; rfl
      _ ≤ |(c₀ : ℝ) * (Q₀ : ℝ)| + |(c₁ : ℝ) * (Q₁ : ℝ)| := abs_add_le _ _
      _ = |(c₀ : ℝ)| * (Q₀ : ℝ) + |(c₁ : ℝ)| * (Q₁ : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_pos hQ₀_pos, abs_of_pos hQ₁_pos]
      _ ≤ |(c₀ : ℝ)| * (Q₀ : ℝ) + |(c₁ : ℝ)| * (((M_α + 1 : ℕ) : ℝ) * (Q₀ : ℝ)) :=
          by gcongr
      _ = (|(c₀ : ℝ)| + ((M_α + 1 : ℕ) : ℝ) * |(c₁ : ℝ)|) * (Q₀ : ℝ) := by ring
  have hq'_pos : (0 : ℝ) < (s.natAbs : ℝ) := by exact_mod_cast hq'_ge1
  have hprod_lt : (s.natAbs : ℝ) * nearestIntDist ((s.natAbs : ℝ) * α) <
      (|(c₀ : ℝ)| + ((M_α + 1 : ℕ) : ℝ) * |(c₁ : ℝ)|) * (|(c₀ : ℝ)| + |(c₁ : ℝ)|) := by
    calc (s.natAbs : ℝ) * nearestIntDist ((s.natAbs : ℝ) * α)
        < (s.natAbs : ℝ) * ((|(c₀ : ℝ)| + |(c₁ : ℝ)|) / (Q₀ : ℝ)) :=
          mul_lt_mul_of_pos_left herr_s hq'_pos
      _ ≤ ((|(c₀ : ℝ)| + ((M_α + 1 : ℕ) : ℝ) * |(c₁ : ℝ)|) * (Q₀ : ℝ)) *
            ((|(c₀ : ℝ)| + |(c₁ : ℝ)|) / (Q₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right hq'_hi (by positivity)
      _ = (|(c₀ : ℝ)| + ((M_α + 1 : ℕ) : ℝ) * |(c₁ : ℝ)|) * (|(c₀ : ℝ)| + |(c₁ : ℝ)|) := by
          field_simp [ne_of_gt hQ₀_pos]
  exact ⟨hq'_ge1, hdiv_lo, hprod_lt⟩

/-- **Universal 2D Convergent-Window Rational Hyperplane Annihilation on `Bad(ℝ)`**:
for **every** `α ∈ Bad(ℝ)` (no periodicity or quadratic hypothesis!), **every** `β ∈ ℝ`, **every**
nonzero integer covector `(c₀, c₁) ∈ ℤ² \ {(0, 0)}`, and **every** rational offset `r ∈ ℚ`, if
the 2D Gauss-convergent phase trajectory `(Q_m(α) β, Q_{m+1}(α) β)` accumulates on the rational
affine hyperplane `c₀ u + c₁ v ≡ r (mod 1)`, then `LittlewoodPair α β` holds unconditionally. -/
theorem littlewoodPair_of_bad_convergent_rat_hyperplane {α β : ℝ}
    (hbad : IsBadlyApproxReal α) {c₀ c₁ : ℤ} (hc_ne : c₀ ≠ 0 ∨ c₁ ≠ 0) (r : ℚ)
    (hcluster : ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
      nearestIntDist
        ((((c₀ * (gaussConvDen α m : ℤ) + c₁ * (gaussConvDen α (m + 1) : ℤ)) : ℤ) : ℝ) * β -
          (r : ℝ)) < δ) :
    LittlewoodPair α β := by
  obtain ⟨hirr, ⟨M_α, _, hM_α⟩⟩ := (isBadlyApproxReal_iff_bounded_gaussPQ α).mp hbad
  rcases hbad with ⟨c_α, hc_pos, hbad_low⟩
  intro ε hε N
  have hD1 : 1 ≤ r.den := Nat.pos_of_ne_zero r.den_nz
  have hD_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast hD1
  have hc_sum_pos : 0 < |(c₀ : ℝ)| + |(c₁ : ℝ)| := by
    rcases hc_ne with h0 | h1
    · have : 0 < |(c₀ : ℝ)| := abs_pos.mpr (by exact_mod_cast h0); linarith [abs_nonneg (c₁ : ℝ)]
    · have : 0 < |(c₁ : ℝ)| := abs_pos.mpr (by exact_mod_cast h1); linarith [abs_nonneg (c₀ : ℝ)]
  let K_win : ℝ := (r.den : ℝ) ^ 3 *
    (|(c₀ : ℝ)| + ((M_α + 1 : ℕ) : ℝ) * |(c₁ : ℝ)|) * (|(c₀ : ℝ)| + |(c₁ : ℝ)|)
  have hK_pos : 0 < K_win := by
    have h1 : 0 < |(c₀ : ℝ)| + ((M_α + 1 : ℕ) : ℝ) * |(c₁ : ℝ)| := by
      have hm1 : (1 : ℝ) ≤ ((M_α + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos M_α)
      have : |(c₁ : ℝ)| ≤ ((M_α + 1 : ℕ) : ℝ) * |(c₁ : ℝ)| :=
        le_mul_of_one_le_left (abs_nonneg _) hm1
      linarith
    dsimp [K_win]; positivity
  let M_thresh : ℕ := max (c₀.natAbs + c₁.natAbs + 1)
    (⌊((N : ℝ) * (|(c₀ : ℝ)| + |(c₁ : ℝ)|)) / c_α⌋₊ + 1)
  obtain ⟨m, hm_ge, hdist⟩ := hcluster (ε / K_win) (div_pos hε hK_pos) M_thresh
  have hm_gt : c₀.natAbs + c₁.natAbs < m :=
    lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hm_ge)
  obtain ⟨hq'_ge1, hdiv_lo, hprod_lt⟩ :=
    bad_convergent_window_bounds hbad_low hirr hM_α hc_ne hm_gt
  let s : ℤ := c₀ * (gaussConvDen α m : ℤ) + c₁ * (gaussConvDen α (m + 1) : ℤ)
  let q : ℕ := r.den * s.natAbs
  have hQm : (M_thresh : ℝ) ≤ (gaussConvDen α m : ℝ) := by
    exact_mod_cast (hm_ge.trans (gaussConvDen_spec hirr m).2.1)
  have hN_le_q' : (N : ℝ) ≤ (s.natAbs : ℝ) := by
    have hgt : ((N : ℝ) * (|(c₀ : ℝ)| + |(c₁ : ℝ)|)) / c_α < (gaussConvDen α m : ℝ) := by
      have hfl := Nat.lt_floor_add_one (((N : ℝ) * (|(c₀ : ℝ)| + |(c₁ : ℝ)|)) / c_α)
      have hle_m : (((⌊((N : ℝ) * (|(c₀ : ℝ)| + |(c₁ : ℝ)|)) / c_α⌋₊ + 1 : ℕ) : ℝ)) ≤
          (gaussConvDen α m : ℝ) :=
        (Nat.cast_le.mpr (le_max_right (c₀.natAbs + c₁.natAbs + 1) _)).trans hQm
      push_cast at hle_m
      linarith
    have hmul := mul_lt_mul_of_pos_left hgt (div_pos hc_pos hc_sum_pos)
    have hlhs : (c_α / (|(c₀ : ℝ)| + |(c₁ : ℝ)|)) *
        (((N : ℝ) * (|(c₀ : ℝ)| + |(c₁ : ℝ)|)) / c_α) = (N : ℝ) := by
      field_simp [ne_of_gt hc_pos, ne_of_gt hc_sum_pos]
    rw [hlhs] at hmul
    exact hmul.le.trans hdiv_lo
  have hq_ge : N ≤ q := by
    have h1 : N ≤ s.natAbs := by exact_mod_cast hN_le_q'
    exact h1.trans (Nat.le_mul_of_pos_left _ hD1)
  have hq1 : 1 ≤ q := Nat.mul_pos hD1 hq'_ge1
  have hd_α : (q : ℝ) * nearestIntDist ((q : ℝ) * α) ≤
      (r.den : ℝ) ^ 2 *
        ((|(c₀ : ℝ)| + ((M_α + 1 : ℕ) : ℝ) * |(c₁ : ℝ)|) * (|(c₀ : ℝ)| + |(c₁ : ℝ)|)) := by
    have hmul : nearestIntDist ((q : ℝ) * α) ≤
        (r.den : ℝ) * nearestIntDist ((s.natAbs : ℝ) * α) := by
      dsimp [q]; push_cast; rw [mul_assoc]; exact nearestIntDist_nat_mul_le r.den _
    calc (q : ℝ) * nearestIntDist ((q : ℝ) * α)
        ≤ ((r.den : ℝ) * (s.natAbs : ℝ)) *
            ((r.den : ℝ) * nearestIntDist ((s.natAbs : ℝ) * α)) := by
          exact (mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg q)).trans_eq (by dsimp [q]; push_cast; rfl)
      _ = (r.den : ℝ) ^ 2 * ((s.natAbs : ℝ) * nearestIntDist ((s.natAbs : ℝ) * α)) := by ring
      _ ≤ (r.den : ℝ) ^ 2 *
            ((|(c₀ : ℝ)| + ((M_α + 1 : ℕ) : ℝ) * |(c₁ : ℝ)|) * (|(c₀ : ℝ)| + |(c₁ : ℝ)|)) :=
          mul_le_mul_of_nonneg_left hprod_lt.le (by positivity)
  have hd_β : nearestIntDist ((q : ℝ) * β) ≤
      (r.den : ℝ) * nearestIntDist ((s : ℝ) * β - (r : ℝ)) :=
    nearestIntDist_den_natAbs_mul_le s β r
  refine ⟨q, hq_ge, hq1, ?_⟩
  have htot : (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) ≤
      K_win * nearestIntDist ((s : ℝ) * β - (r : ℝ)) := by
    calc (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β)
        ≤ ((r.den : ℝ) ^ 2 *
            ((|(c₀ : ℝ)| + ((M_α + 1 : ℕ) : ℝ) * |(c₁ : ℝ)|) * (|(c₀ : ℝ)| + |(c₁ : ℝ)|))) *
            ((r.den : ℝ) * nearestIntDist ((s : ℝ) * β - (r : ℝ))) :=
          mul_le_mul hd_α hd_β (nearestIntDist_nonneg _) (by positivity)
      _ = K_win * nearestIntDist ((s : ℝ) * β - (r : ℝ)) := by dsimp [K_win]; ring
  have hstrict : K_win * nearestIntDist ((s : ℝ) * β - (r : ℝ)) < ε := by
    calc K_win * nearestIntDist ((s : ℝ) * β - (r : ℝ))
        < K_win * (ε / K_win) := mul_lt_mul_of_pos_left hdist hK_pos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hK_pos)
  exact lt_of_le_of_lt htot hstrict

/-- **Multi-Step Ostrowski Convergent-Gap Exponential Repulsion on `Bad(ℝ)`**:
for any putative counterexample `(α, β)` with `α ∈ Bad(ℝ)` (`∀ n, gaussPQ (fract α) n ≤ M_α` and
`∀ q ≥ N₀, η₀ ≤ q · ‖q α‖ · ‖q β‖`), every multi-step convergent difference
`Q_{m+k}(α) - Q_m(α)` (`m ≥ N₀`, `k ≥ 2`) satisfies
`‖(Q_{m+k}(α) - Q_m(α)) β‖ ≥ η₀ / (1 + (M_α + 1)^k)`. -/
theorem bad_convergent_gap_difference_repulsion {α β η₀ : ℝ}
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) {M_α : ℕ}
    (hM_α : ∀ n : ℕ, gaussPQ (Int.fract α) n ≤ M_α) {N₀ : ℕ}
    (hlow : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β))
    {m k : ℕ} (hm : N₀ ≤ m) (hk : 2 ≤ k) :
    η₀ / (1 + ((M_α + 1 : ℕ) : ℝ) ^ k) ≤
      nearestIntDist ((((gaussConvDen α (m + k) - gaussConvDen α m : ℕ) : ℝ)) * β) := by
  obtain ⟨hf0, hf1, hfirr⟩ := fract_irrational_and_Ioo hirr
  have hb1 : ∀ j, 1 ≤ gaussPQ (Int.fract α) j := gaussPQ_ge_one hfirr hf0 hf1
  obtain ⟨hQm1, hQm_ge, _, _, hQm_err⟩ := gaussConvDen_spec hirr m
  obtain ⟨hQmk1, _, _, _, hQmk_err⟩ := gaussConvDen_spec hirr (m + k)
  have hstep2 : gaussConvDen α m + gaussConvDen α (m + 1) ≤ gaussConvDen α (m + 2) := by
    dsimp [gaussConvDen, cfDen]
    have hbm : 1 ≤ gaussPQ (Int.fract α) (m + 1) := hb1 (m + 1)
    have hmul : cfDen (gaussPQ (Int.fract α)) (m + 1) ≤
        gaussPQ (Int.fract α) (m + 1) * cfDen (gaussPQ (Int.fract α)) (m + 1) :=
      Nat.le_mul_of_pos_left _ hbm
    omega
  have hmono_iter : ∀ j : ℕ, gaussConvDen α (m + 2) ≤ gaussConvDen α (m + 2 + j) := by
    intro j
    induction j with
    | zero => simp
    | succ t ih => exact ih.trans (cfDen_mono_succ hb1 (m + 2 + t))
  have hQmk_ge : 2 * gaussConvDen α m ≤ gaussConvDen α (m + k) := by
    have h1 : gaussConvDen α m ≤ gaussConvDen α (m + 1) := cfDen_mono_succ hb1 m
    have h2 : gaussConvDen α (m + 2) ≤ gaussConvDen α (m + k) := by
      have hsub := hmono_iter (k - 2)
      have hk_eq : m + 2 + (k - 2) = m + k := by omega
      rwa [hk_eq] at hsub
    omega
  let q : ℕ := gaussConvDen α (m + k) - gaussConvDen α m
  have hq_ge_Qm : gaussConvDen α m ≤ q := by dsimp [q]; omega
  have hq_ge : N₀ ≤ q := hm.trans (hQm_ge.trans hq_ge_Qm)
  have hq1 : 1 ≤ q := hQm1.trans hq_ge_Qm
  have hlo := hlow q hq_ge hq1
  have hQm_pos : (0 : ℝ) < (gaussConvDen α m : ℝ) := by exact_mod_cast hQm1
  have hQmk_pos : (0 : ℝ) < (gaussConvDen α (m + k) : ℝ) := by exact_mod_cast hQmk1
  have hQmk_pow : (gaussConvDen α (m + k) : ℝ) ≤
      ((M_α + 1 : ℕ) : ℝ) ^ k * (gaussConvDen α m : ℝ) := by
    exact_mod_cast cfDen_add_le_pow_mul hb1 hM_α m k
  have hq_le : (q : ℝ) ≤ (gaussConvDen α (m + k) : ℝ) := by
    exact_mod_cast (Nat.sub_le (gaussConvDen α (m + k)) (gaussConvDen α m))
  have herr_q : nearestIntDist ((q : ℝ) * α) ≤
      1 / (gaussConvDen α (m + k) : ℝ) + 1 / (gaussConvDen α m : ℝ) := by
    have hle_sub : gaussConvDen α m ≤ gaussConvDen α (m + k) := by omega
    have hsplit : (q : ℝ) * α =
        (gaussConvDen α (m + k) : ℝ) * α + (-((gaussConvDen α m : ℝ) * α)) := by
      dsimp [q]; rw [Nat.cast_sub hle_sub]; ring
    rw [hsplit]
    calc nearestIntDist ((gaussConvDen α (m + k) : ℝ) * α + (-((gaussConvDen α m : ℝ) * α)))
        ≤ nearestIntDist ((gaussConvDen α (m + k) : ℝ) * α) +
            nearestIntDist (-((gaussConvDen α m : ℝ) * α)) := nearestIntDist_add_le _ _
      _ = nearestIntDist ((gaussConvDen α (m + k) : ℝ) * α) +
            nearestIntDist ((gaussConvDen α m : ℝ) * α) := by rw [nearestIntDist_neg]
      _ ≤ 1 / (gaussConvDen α (m + k) : ℝ) + 1 / (gaussConvDen α m : ℝ) :=
          add_le_add ((lt_div_iff₀' hQmk_pos).mpr hQmk_err).le
            ((lt_div_iff₀' hQm_pos).mpr hQm_err).le
  have hq_err_le : (q : ℝ) * nearestIntDist ((q : ℝ) * α) ≤ 1 + ((M_α + 1 : ℕ) : ℝ) ^ k := by
    calc (q : ℝ) * nearestIntDist ((q : ℝ) * α)
        ≤ (gaussConvDen α (m + k) : ℝ) *
            (1 / (gaussConvDen α (m + k) : ℝ) + 1 / (gaussConvDen α m : ℝ)) :=
          mul_le_mul hq_le herr_q (nearestIntDist_nonneg _) hQmk_pos.le
      _ = 1 + (gaussConvDen α (m + k) : ℝ) / (gaussConvDen α m : ℝ) := by
          field_simp [ne_of_gt hQmk_pos, ne_of_gt hQm_pos]
      _ ≤ 1 + ((M_α + 1 : ℕ) : ℝ) ^ k := by
          have : (gaussConvDen α (m + k) : ℝ) / (gaussConvDen α m : ℝ) ≤
              ((M_α + 1 : ℕ) : ℝ) ^ k := (div_le_iff₀ hQm_pos).mpr hQmk_pow
          linarith
  have hden_pos : 0 < 1 + ((M_α + 1 : ℕ) : ℝ) ^ k := by positivity
  have hhi : (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) ≤
      (1 + ((M_α + 1 : ℕ) : ℝ) ^ k) * nearestIntDist ((q : ℝ) * β) :=
    mul_le_mul_of_nonneg_right hq_err_le (nearestIntDist_nonneg _)
  exact (div_le_iff₀' hden_pos).mpr (hlo.trans hhi)

end TruthMines.LittlewoodConjecture
