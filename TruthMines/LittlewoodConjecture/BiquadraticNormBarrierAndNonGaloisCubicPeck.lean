import TruthMines.LittlewoodConjecture.TotallyRealCubicPeckAndTangentConic

/-!
# Biquadratic Degree-4 Norm Barrier, Simultaneous `(√2, √3, √6)` Repulsion & Non-Galois `S_3` Totally Real Cubic Peck Resolution

This module bridges the structural transition from degree-3 number fields (`[K : ℚ] = 3`) to
degree-4 biquadratic fields (`[K : ℚ] = 4`, specifically `ℚ(√2, √3)`) in
`TruthMines.LittlewoodConjecture`:

1. **Full 4-Element `ℚ`-Basis Independence, Heron–Norm Error Factorization, Simultaneous
   `(√a, √b, √(a b))` Repulsion & Bounded-Norm `q^{-1/6}` Exponential Cancellation Barrier**:
   - Upgrades 3-term `{1, √a, √b}` independence to full 4-element `ℚ`-linear independence of
     `{1, √a, √b, √(a b)}` (`biquadratic_four_rat_linear_independent`) whenever `¬ IsSquare a`,
     `¬ IsSquare b`, and `¬ IsSquare (a * b)`, yielding `|biquadraticNormFull a b x| ≥ 1` for every
     nonzero `x ∈ ℤ⁴` (`one_le_abs_biquadraticNormFull`).
   - Establishes the exact Heron-triangle error factorization (`biquadraticNormFull_heron_error_eq`)
     of the 4-conjugate biquadratic norm in terms of `(x₀, δ₁, δ₂, η)` (`δ₁ = x₀ - x₁ √a`,
     `δ₂ = x₀ - x₂ √b`, `η = x₀ - x₃ √(a b)`).
   - Proves unconditional 3D simultaneous Diophantine repulsion on `(√a, √b, √(a b))` and
     `(√2, √3, √6)` (`biquadratic_triple_repulsion_lower_bound`,
     `sqrt2_sqrt3_sqrt6_repulsion_lower_bound`), forcing `q · ‖q √6‖³ ≥ 1 / 244944` at every
     denominator `q ≥ 1` where `q · ‖q √2‖³ < 1 / 244944` and `q · ‖q √3‖³ < 1 / 244944`
     (`sqrt6_forced_large_of_sqrt2_sqrt3_small`).
   - Proves that bounded-norm elements (`|N(ξ)| ≤ B`) are expelled from the `√(a b)`-free plane
     once `q⁴ > 4 B` (`bounded_norm_forces_sqrt_ab_nonzero`) and must satisfy the degree-6
     exponential relative-cancellation barrier
     `q · min(|(ξ_{-+} + ξ_{--}) / ξ_{--}|, |(ξ_{+-} + ξ_{--}) / ξ_{--}|)⁶ ≤ C ε³`
     (`biquadratic_exponential_conjugate_cancellation_barrier`), contrasting sharply with the
     `O(1 / log q)` polynomial-in-`log q` unit balancing that suffices in degree 3.

2. **Unconditional Quantitative Peck `O(1 / log q)` Resolution Across Non-Galois `S_3` Totally
   Real Cubic Fields `ℚ(θ_a)` (`X³ - a² X + 1 = 0`, `a ≥ 2`, Including `Δ = 229` at `a = 2`)**:
   - Proves `(2 a³ - 1)² < 4 a⁶ - 27 < (2 a³)²` (`not_isSquare_s3_cubic_disc`), certifying
     non-square discriminant (`Gal ≅ S_3`, disjoint from all cyclic `C_3` and complex-cubic
     fields) for every `a ≥ 2`.
   - Replaces cyclic Galois differences by a universal **Cayley–Hamilton / Euler–Lagrange
     derivative-adjugate multiplier** inside `ℤ[θ_a]` that annihilates `ν₂ (A₁ - A₂) + ν₃ (A₁ - A₃)`
     without requiring `θ₂, θ₃ ∈ ℚ(θ_a)`.
   - Proves `peck_logarithmic_bound_non_galois_s3_cubic_field` (`q · ‖q α‖ · ‖q β‖ ≤ C / log q`)
     and `littlewoodPair_non_galois_s3_cubic_field` unconditionally for all `(α, β) ∈ ℚ(θ_a)²`
     (`a ≥ 2`), including the minimal non-Galois totally real cubic field of prime discriminant
     `Δ = 229` (`X³ - 4 X + 1 = 0`, `littlewoodPair_minimal_s3_cubic_disc229`).
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Biquadratic 4-Basis `ℚ`-Independence, Heron–Norm Repulsion & `q^{-1/6}` Barrier -/

private lemma rat_sq_ne_nat_of_not_isSquare {d : ℕ} (hd : ¬ IsSquare d)
    {p q : ℚ} (hq : q ≠ 0) : p ^ 2 ≠ (d : ℚ) * q ^ 2 := by
  intro heq
  let r : ℚ := p / q
  have hr_sq : r ^ 2 = (d : ℚ) := by
    dsimp [r]; rw [div_pow, heq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hq)]
  have hr_eq : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
  rw [← hr_eq, div_pow] at hr_sq
  have hden_ne : ((r.den : ℚ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast r.den_nz)
  have hmul_q : (r.num : ℚ) ^ 2 = (d : ℚ) * (r.den : ℚ) ^ 2 := (div_eq_iff hden_ne).mp hr_sq
  have hmul_z : r.num ^ 2 = (d : ℤ) * (r.den : ℤ) ^ 2 := by exact_mod_cast hmul_q
  have hmul_n : r.num.natAbs ^ 2 = d * r.den ^ 2 := by
    have habs := congrArg Int.natAbs hmul_z
    simpa [Int.natAbs_pow, Int.natAbs_mul] using habs
  have hcop2 : Nat.Coprime (r.num.natAbs ^ 2) (r.den ^ 2) := r.reduced.pow 2 2
  have hdvd : r.den ^ 2 ∣ r.num.natAbs ^ 2 := ⟨d, by rw [hmul_n, mul_comm]⟩
  have hden1 : r.den ^ 2 = 1 :=
    Nat.dvd_one.mp ((Nat.dvd_gcd hdvd (dvd_refl _)).trans (by rw [hcop2.gcd_eq_one]))
  rw [hden1, mul_one] at hmul_n
  exact hd ⟨r.num.natAbs, by rw [← sq, hmul_n]⟩

private lemma biquadratic_three_rat_linear_independent {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    (q₀ q₁ q₂ : ℚ)
    (hrel : (q₀ : ℝ) + (q₁ : ℝ) * Real.sqrt (a : ℝ) + (q₂ : ℝ) * Real.sqrt (b : ℝ) = 0) :
    q₀ = 0 ∧ q₁ = 0 ∧ q₂ = 0 := by
  let D : ℕ := q₀.den * q₁.den * q₂.den
  have h0 : (q₀.num : ℝ) / (q₀.den : ℝ) = (q₀ : ℝ) := by exact_mod_cast Rat.num_div_den q₀
  have h1 : (q₁.num : ℝ) / (q₁.den : ℝ) = (q₁ : ℝ) := by exact_mod_cast Rat.num_div_den q₁
  have h2 : (q₂.num : ℝ) / (q₂.den : ℝ) = (q₂ : ℝ) := by exact_mod_cast Rat.num_div_den q₂
  have hd0 : (q₀.den : ℝ) ≠ 0 := by exact_mod_cast q₀.den_nz
  have hd1 : (q₁.den : ℝ) ≠ 0 := by exact_mod_cast q₁.den_nz
  have hd2 : (q₂.den : ℝ) ≠ 0 := by exact_mod_cast q₂.den_nz
  let m : ℤ := q₀.num * (q₁.den : ℤ) * (q₂.den : ℤ)
  let u : ℤ := q₁.num * (q₀.den : ℤ) * (q₂.den : ℤ)
  let v : ℤ := q₂.num * (q₀.den : ℤ) * (q₁.den : ℤ)
  have hz : (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ) + (m : ℝ) = 0 := by
    have hmul := congrArg (fun z : ℝ => z * (D : ℝ)) hrel
    dsimp [D, m, u, v] at hmul ⊢
    rw [← h0, ← h1, ← h2] at hmul
    push_cast at hmul ⊢
    field_simp [hd0, hd1, hd2] at hmul
    linarith
  obtain ⟨hu, hv, hm⟩ := biquadratic_int_linear_independent ha hb hab hz
  have hz0 : (q₀.den : ℤ) ≠ 0 := by exact_mod_cast q₀.den_nz
  have hz1 : (q₁.den : ℤ) ≠ 0 := by exact_mod_cast q₁.den_nz
  have hz2 : (q₂.den : ℤ) ≠ 0 := by exact_mod_cast q₂.den_nz
  have hnum0 : q₀.num = 0 := by
    have : q₀.num * ((q₁.den : ℤ) * (q₂.den : ℤ)) = 0 := by dsimp [m] at hm; linarith
    exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero hz1 hz2)
  have hnum1 : q₁.num = 0 := by
    have : q₁.num * ((q₀.den : ℤ) * (q₂.den : ℤ)) = 0 := by dsimp [u] at hu; linarith
    exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero hz0 hz2)
  have hnum2 : q₂.num = 0 := by
    have : q₂.num * ((q₀.den : ℤ) * (q₁.den : ℤ)) = 0 := by dsimp [v] at hv; linarith
    exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero hz0 hz1)
  exact ⟨Rat.num_eq_zero.mp hnum0, Rat.num_eq_zero.mp hnum1, Rat.num_eq_zero.mp hnum2⟩

/-- **Full 4-Element `ℚ`-Linear Independence of `{1, √a, √b, √(a b)}`** for every biquadratic
pair (`¬ IsSquare a`, `¬ IsSquare b`, `¬ IsSquare (a * b)`). -/
theorem biquadratic_four_rat_linear_independent {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    (q₀ q₁ q₂ q₃ : ℚ)
    (hrel : (q₀ : ℝ) + (q₁ : ℝ) * Real.sqrt (a : ℝ) + (q₂ : ℝ) * Real.sqrt (b : ℝ) +
      (q₃ : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) = 0) :
    q₀ = 0 ∧ q₁ = 0 ∧ q₂ = 0 ∧ q₃ = 0 := by
  by_cases hq₃ : q₃ = 0
  · subst hq₃
    have h3 : (q₀ : ℝ) + (q₁ : ℝ) * Real.sqrt (a : ℝ) + (q₂ : ℝ) * Real.sqrt (b : ℝ) = 0 := by
      simpa using hrel
    obtain ⟨h0, h1, h2⟩ := biquadratic_three_rat_linear_independent ha hb hab q₀ q₁ q₂ h3
    exact ⟨h0, h1, h2, rfl⟩
  · exfalso
    have ha_sq : (Real.sqrt (a : ℝ)) ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
    have hb_sq : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
    have hiso : ((q₁ : ℝ) + (q₃ : ℝ) * Real.sqrt (b : ℝ)) * Real.sqrt (a : ℝ) =
        -((q₀ : ℝ) + (q₂ : ℝ) * Real.sqrt (b : ℝ)) := by linarith
    have hsq := congrArg (fun z : ℝ => z ^ 2) hiso
    have h3rel : (((a : ℚ) * q₁ ^ 2 + (a : ℚ) * (b : ℚ) * q₃ ^ 2 - q₀ ^ 2 - (b : ℚ) * q₂ ^ 2 : ℚ) : ℝ) +
        ((0 : ℚ) : ℝ) * Real.sqrt (a : ℝ) +
        ((2 * (a : ℚ) * q₁ * q₃ - 2 * q₀ * q₂ : ℚ) : ℝ) * Real.sqrt (b : ℝ) = 0 := by
      push_cast
      have hexp : ((q₁ : ℝ) + (q₃ : ℝ) * Real.sqrt (b : ℝ)) ^ 2 * (Real.sqrt (a : ℝ)) ^ 2 -
          (-((q₀ : ℝ) + (q₂ : ℝ) * Real.sqrt (b : ℝ))) ^ 2 = 0 := by
        linear_combination hsq
      rw [ha_sq] at hexp
      calc ((a : ℝ) * (q₁ : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) * (q₃ : ℝ) ^ 2 -
              (q₀ : ℝ) ^ 2 - (b : ℝ) * (q₂ : ℝ) ^ 2) +
            0 * Real.sqrt (a : ℝ) +
            (2 * (a : ℝ) * (q₁ : ℝ) * (q₃ : ℝ) - 2 * (q₀ : ℝ) * (q₂ : ℝ)) * Real.sqrt (b : ℝ)
          = ((q₁ : ℝ) + (q₃ : ℝ) * Real.sqrt (b : ℝ)) ^ 2 * (a : ℝ) -
              (-((q₀ : ℝ) + (q₂ : ℝ) * Real.sqrt (b : ℝ))) ^ 2 +
              ((a : ℝ) * (q₃ : ℝ) ^ 2 - (q₂ : ℝ) ^ 2) * ((b : ℝ) - (Real.sqrt (b : ℝ)) ^ 2) := by
            ring
        _ = 0 := by rw [hexp, hb_sq]; ring
    obtain ⟨heq1, _, heq2⟩ := biquadratic_three_rat_linear_independent ha hb hab _ 0 _ h3rel
    have hcross : q₀ * q₂ = (a : ℚ) * q₁ * q₃ := by linarith
    have hdiag : (a : ℚ) * q₁ ^ 2 + (a : ℚ) * (b : ℚ) * q₃ ^ 2 = q₀ ^ 2 + (b : ℚ) * q₂ ^ 2 := by
      linarith
    have ha_ne0 : a ≠ 0 := fun h0 => ha ⟨0, by omega⟩
    by_cases hq₂ : q₂ = 0
    · rw [hq₂, mul_zero] at hcross
      have hq₁ : q₁ = 0 := by
        have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha_ne0
        have : ((a : ℚ) * q₃) * q₁ = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero haq hq₃)
      rw [hq₁, hq₂] at hdiag
      have hab_sq : q₀ ^ 2 = ((a * b : ℕ) : ℚ) * q₃ ^ 2 := by push_cast; linarith
      exact rat_sq_ne_nat_of_not_isSquare hab hq₃ hab_sq
    · have hfac : (q₂ ^ 2 - (a : ℚ) * q₃ ^ 2) * ((b : ℚ) * q₂ ^ 2 - (a : ℚ) * q₁ ^ 2) = 0 := by
        linear_combination -q₂ ^ 2 * hdiag - (q₀ * q₂ + (a : ℚ) * q₁ * q₃) * hcross
      rcases mul_eq_zero.mp hfac with hf1 | hf2
      · exact rat_sq_ne_nat_of_not_isSquare ha hq₃ (by linarith)
      · have hab_sq : ((b : ℚ) * q₂) ^ 2 = ((a * b : ℕ) : ℚ) * q₁ ^ 2 := by
          push_cast; linear_combination (b : ℚ) * hf2
        have hq₁_ne : q₁ ≠ 0 := by
          intro h1; rw [h1] at hf2
          have hb_ne0 : (b : ℚ) ≠ 0 := by
            have : b ≠ 0 := fun h0 => hb ⟨0, by omega⟩
            exact_mod_cast this
          exact mul_ne_zero hb_ne0 (pow_ne_zero 2 hq₂) (by linarith)
        exact rat_sq_ne_nat_of_not_isSquare hab hq₁_ne hab_sq

/-- **Exact Heron-Triangle Error Factorization of the 4-Conjugate Biquadratic Norm**:
for `x = (x₀, x₁, x₂, x₃) ∈ ℤ⁴`, setting `δ₁ = x₀ - x₁ √a`, `δ₂ = x₀ - x₂ √b`, and
`η = x₀ - x₃ √a √b`, the integer norm `biquadraticNormFull a b x` factors into the four linear
error combinations `(4 x₀ - η - δ₁ - δ₂)(η - δ₁ + δ₂)(η + δ₁ - δ₂)(-η + δ₁ + δ₂)`. -/
theorem biquadraticNormFull_heron_error_eq (a b : ℕ) (x : ℤ × ℤ × ℤ × ℤ) :
    let δ₁ : ℝ := (x.1 : ℝ) - (x.2.1 : ℝ) * Real.sqrt (a : ℝ)
    let δ₂ : ℝ := (x.1 : ℝ) - (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ)
    let η : ℝ := (x.1 : ℝ) - (x.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)
    biquadraticEmbed a b 1 1 x = 4 * (x.1 : ℝ) - η - δ₁ - δ₂ ∧
      biquadraticEmbed a b 1 (-1) x = η - δ₁ + δ₂ ∧
      biquadraticEmbed a b (-1) 1 x = η + δ₁ - δ₂ ∧
      biquadraticEmbed a b (-1) (-1) x = -η + δ₁ + δ₂ ∧
      ((biquadraticNormFull a b x : ℤ) : ℝ) =
        (4 * (x.1 : ℝ) - η - δ₁ - δ₂) * (η - δ₁ + δ₂) *
          (η + δ₁ - δ₂) * (-η + δ₁ + δ₂) := by
  have ha_sq : (Real.sqrt (a : ℝ)) ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
  have hb_sq : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
  dsimp only
  have he1 : biquadraticEmbed a b 1 1 x =
      4 * (x.1 : ℝ) - ((x.1 : ℝ) - (x.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) -
        ((x.1 : ℝ) - (x.2.1 : ℝ) * Real.sqrt (a : ℝ)) -
        ((x.1 : ℝ) - (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ)) := by
    unfold biquadraticEmbed; ring
  have he2 : biquadraticEmbed a b 1 (-1) x =
      ((x.1 : ℝ) - (x.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) -
        ((x.1 : ℝ) - (x.2.1 : ℝ) * Real.sqrt (a : ℝ)) +
        ((x.1 : ℝ) - (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ)) := by
    unfold biquadraticEmbed; ring
  have he3 : biquadraticEmbed a b (-1) 1 x =
      ((x.1 : ℝ) - (x.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) +
        ((x.1 : ℝ) - (x.2.1 : ℝ) * Real.sqrt (a : ℝ)) -
        ((x.1 : ℝ) - (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ)) := by
    unfold biquadraticEmbed; ring
  have he4 : biquadraticEmbed a b (-1) (-1) x =
      -((x.1 : ℝ) - (x.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) +
        ((x.1 : ℝ) - (x.2.1 : ℝ) * Real.sqrt (a : ℝ)) +
        ((x.1 : ℝ) - (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ)) := by
    unfold biquadraticEmbed; ring
  refine ⟨he1, he2, he3, he4, ?_⟩
  rw [← he1, ← he2, ← he3, ← he4]
  let A₀ : ℝ := (x.1 : ℝ) ^ 2 + (a : ℝ) * (x.2.1 : ℝ) ^ 2 - (b : ℝ) * (x.2.2.1 : ℝ) ^ 2 -
    (a : ℝ) * (b : ℝ) * (x.2.2.2 : ℝ) ^ 2
  let A₁ : ℝ := 2 * ((x.1 : ℝ) * (x.2.1 : ℝ) - (b : ℝ) * (x.2.2.1 : ℝ) * (x.2.2.2 : ℝ))
  have hp1 : biquadraticEmbed a b 1 1 x * biquadraticEmbed a b 1 (-1) x =
      A₀ + A₁ * Real.sqrt (a : ℝ) := by
    dsimp [biquadraticEmbed, A₀, A₁]
    calc ((x.1 : ℝ) + 1 * (x.2.1 : ℝ) * Real.sqrt (a : ℝ) +
            1 * (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ) +
            1 * 1 * (x.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) *
          ((x.1 : ℝ) + 1 * (x.2.1 : ℝ) * Real.sqrt (a : ℝ) +
            (-1) * (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ) +
            1 * (-1) * (x.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ))
        = (x.1 : ℝ) ^ 2 + (Real.sqrt (a : ℝ)) ^ 2 * (x.2.1 : ℝ) ^ 2 -
            (Real.sqrt (b : ℝ)) ^ 2 * (x.2.2.1 : ℝ) ^ 2 -
            (Real.sqrt (a : ℝ)) ^ 2 * (Real.sqrt (b : ℝ)) ^ 2 * (x.2.2.2 : ℝ) ^ 2 +
            2 * ((x.1 : ℝ) * (x.2.1 : ℝ) -
              (Real.sqrt (b : ℝ)) ^ 2 * (x.2.2.1 : ℝ) * (x.2.2.2 : ℝ)) * Real.sqrt (a : ℝ) := by
          ring
      _ = _ := by rw [ha_sq, hb_sq]
  have hp2 : biquadraticEmbed a b (-1) 1 x * biquadraticEmbed a b (-1) (-1) x =
      A₀ - A₁ * Real.sqrt (a : ℝ) := by
    dsimp [biquadraticEmbed, A₀, A₁]
    calc ((x.1 : ℝ) + (-1) * (x.2.1 : ℝ) * Real.sqrt (a : ℝ) +
            1 * (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ) +
            (-1) * 1 * (x.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) *
          ((x.1 : ℝ) + (-1) * (x.2.1 : ℝ) * Real.sqrt (a : ℝ) +
            (-1) * (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ) +
            (-1) * (-1) * (x.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ))
        = (x.1 : ℝ) ^ 2 + (Real.sqrt (a : ℝ)) ^ 2 * (x.2.1 : ℝ) ^ 2 -
            (Real.sqrt (b : ℝ)) ^ 2 * (x.2.2.1 : ℝ) ^ 2 -
            (Real.sqrt (a : ℝ)) ^ 2 * (Real.sqrt (b : ℝ)) ^ 2 * (x.2.2.2 : ℝ) ^ 2 -
            2 * ((x.1 : ℝ) * (x.2.1 : ℝ) -
              (Real.sqrt (b : ℝ)) ^ 2 * (x.2.2.1 : ℝ) * (x.2.2.2 : ℝ)) * Real.sqrt (a : ℝ) := by
          ring
      _ = _ := by rw [ha_sq, hb_sq]
  calc ((biquadraticNormFull a b x : ℤ) : ℝ)
      = A₀ ^ 2 - (a : ℝ) * A₁ ^ 2 := by unfold biquadraticNormFull; dsimp [A₀, A₁]; push_cast; ring
    _ = (A₀ + A₁ * Real.sqrt (a : ℝ)) * (A₀ - A₁ * Real.sqrt (a : ℝ)) := by
          linear_combination -(A₁ ^ 2) * (-ha_sq)
    _ = biquadraticEmbed a b 1 1 x * biquadraticEmbed a b 1 (-1) x *
          biquadraticEmbed a b (-1) 1 x * biquadraticEmbed a b (-1) (-1) x := by
          rw [← hp1, ← hp2]; ring

/-- Non-vanishing and `|N(x)| ≥ 1` lower bound for the 4-conjugate biquadratic norm on every
non-zero `x ∈ ℤ⁴` when `¬ IsSquare a`, `¬ IsSquare b`, and `¬ IsSquare (a * b)`. -/
theorem one_le_abs_biquadraticNormFull {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {x : ℤ × ℤ × ℤ × ℤ} (hx : x ≠ (0, 0, 0, 0)) :
    (1 : ℤ) ≤ |biquadraticNormFull a b x| := by
  apply Int.one_le_abs
  intro hzero
  have hreal : ((biquadraticNormFull a b x : ℤ) : ℝ) = 0 := by rw [hzero, Int.cast_zero]
  obtain ⟨he1, he2, he3, he4, hprod⟩ := biquadraticNormFull_heron_error_eq a b x
  rw [← he1, ← he2, ← he3, ← he4] at hprod
  rw [hprod] at hreal
  have hembed_ne : ∀ (s₁ s₂ : ℤ), s₁ ^ 2 = 1 → s₂ ^ 2 = 1 →
      biquadraticEmbed a b (s₁ : ℝ) (s₂ : ℝ) x ≠ 0 := by
    intro s₁ s₂ hs₁ hs₂ hemb
    rcases x with ⟨x₀, x₁, x₂, x₃⟩
    have hrel : (((x₀ : ℤ) : ℚ) : ℝ) +
        (((s₁ * x₁ : ℤ) : ℚ) : ℝ) * Real.sqrt (a : ℝ) +
        (((s₂ * x₂ : ℤ) : ℚ) : ℝ) * Real.sqrt (b : ℝ) +
        (((s₁ * s₂ * x₃ : ℤ) : ℚ) : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) = 0 := by
      unfold biquadraticEmbed at hemb
      dsimp only at hemb
      push_cast; linarith
    obtain ⟨h0, h1, h2, h3⟩ := biquadratic_four_rat_linear_independent ha hb hab
      (x₀ : ℚ) ((s₁ * x₁ : ℤ) : ℚ) ((s₂ * x₂ : ℤ) : ℚ) ((s₁ * s₂ * x₃ : ℤ) : ℚ) hrel
    have hx₀ : x₀ = 0 := by exact_mod_cast h0
    have hs₁_ne : s₁ ≠ 0 := fun h => by rw [h] at hs₁; norm_num at hs₁
    have hs₂_ne : s₂ ≠ 0 := fun h => by rw [h] at hs₂; norm_num at hs₂
    have hx₁ : x₁ = 0 :=
      (mul_eq_zero.mp (by exact_mod_cast h1 : s₁ * x₁ = 0)).resolve_left hs₁_ne
    have hx₂ : x₂ = 0 :=
      (mul_eq_zero.mp (by exact_mod_cast h2 : s₂ * x₂ = 0)).resolve_left hs₂_ne
    have hx₃ : x₃ = 0 :=
      (mul_eq_zero.mp (by exact_mod_cast h3 : (s₁ * s₂) * x₃ = 0)).resolve_left
        (mul_ne_zero hs₁_ne hs₂_ne)
    exact hx (by rw [hx₀, hx₁, hx₂, hx₃])
  have hne1 : biquadraticEmbed a b ((1 : ℤ) : ℝ) ((1 : ℤ) : ℝ) x ≠ 0 :=
    hembed_ne 1 1 (by norm_num) (by norm_num)
  have hne2 : biquadraticEmbed a b ((1 : ℤ) : ℝ) ((-1 : ℤ) : ℝ) x ≠ 0 :=
    hembed_ne 1 (-1) (by norm_num) (by norm_num)
  have hne3 : biquadraticEmbed a b ((-1 : ℤ) : ℝ) ((1 : ℤ) : ℝ) x ≠ 0 :=
    hembed_ne (-1) 1 (by norm_num) (by norm_num)
  have hne4 : biquadraticEmbed a b ((-1 : ℤ) : ℝ) ((-1 : ℤ) : ℝ) x ≠ 0 :=
    hembed_ne (-1) (-1) (by norm_num) (by norm_num)
  push_cast at hne1 hne2 hne3 hne4
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hne1 hne2) hne3) hne4 hreal

/-- **Unconditional Simultaneous 3D Biquadratic Repulsion Theorem**:
for every biquadratic pair `(a, b)` (`¬ IsSquare a`, `¬ IsSquare b`, `¬ IsSquare (a * b)`) and
every integer `q ≥ 1`,
`1 ≤ 189 · (a b)⁴ · q · max(‖q √a‖, ‖q √b‖, ‖q √(a b)‖)³`. -/
theorem biquadratic_triple_repulsion_lower_bound {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {q : ℕ} (hq : 1 ≤ q) :
    let M := max (nearestIntDist ((q : ℝ) * Real.sqrt (a : ℝ)))
      (max (nearestIntDist ((q : ℝ) * Real.sqrt (b : ℝ)))
        (nearestIntDist ((q : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ))))
    (1 : ℝ) ≤ 189 * ((a * b : ℕ) : ℝ) ^ 4 * (q : ℝ) * M ^ 3 := by
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (fun h0 => ha ⟨0, by omega⟩)
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => hb ⟨0, by omega⟩)
  have hab1 : 1 ≤ a * b := Nat.mul_pos ha1 hb1
  let r₁ : ℤ := round ((q : ℝ) * Real.sqrt (a : ℝ))
  let r₂ : ℤ := round ((q : ℝ) * Real.sqrt (b : ℝ))
  let r₃ : ℤ := round ((q : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ))
  let x : ℤ × ℤ × ℤ × ℤ := (((a * b * q : ℕ) : ℤ), (b : ℤ) * r₁, (a : ℤ) * r₂, r₃)
  have hx_ne : x ≠ (0, 0, 0, 0) := by
    intro h0
    have hx1 : ((a * b * q : ℕ) : ℤ) = 0 := congrArg Prod.fst h0
    have : 1 ≤ a * b * q := Nat.mul_pos hab1 hq
    omega
  have hnorm1 : (1 : ℝ) ≤ |((biquadraticNormFull a b x : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast one_le_abs_biquadraticNormFull ha hb hab hx_ne
  obtain ⟨_, _, _, _, hheron⟩ := biquadraticNormFull_heron_error_eq a b x
  set δ₁ : ℝ := (x.1 : ℝ) - (x.2.1 : ℝ) * Real.sqrt (a : ℝ)
  set δ₂ : ℝ := (x.1 : ℝ) - (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ)
  set η : ℝ := (x.1 : ℝ) - (x.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)
  let M : ℝ := max (nearestIntDist ((q : ℝ) * Real.sqrt (a : ℝ)))
    (max (nearestIntDist ((q : ℝ) * Real.sqrt (b : ℝ)))
      (nearestIntDist ((q : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ))))
  have hM0 : 0 ≤ M := le_trans (nearestIntDist_nonneg _) (le_max_left _ _)
  have hM_half : M ≤ 1 / 2 := max_le (nearestIntDist_le_half _)
    (max_le (nearestIntDist_le_half _) (nearestIntDist_le_half _))
  have hsqrt_le : ∀ n : ℕ, 1 ≤ n → Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    intro n hn
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : (Real.sqrt (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg n), sq]
      simpa using mul_le_mul_of_nonneg_right hn_r (Nat.cast_nonneg n)
    exact (abs_le_of_sq_le_sq' hsq (Nat.cast_nonneg n)).2
  have hδ₁_le : |δ₁| ≤ ((a * b : ℕ) : ℝ) * M := by
    have hid : δ₁ = (b : ℝ) * Real.sqrt (a : ℝ) *
        ((q : ℝ) * Real.sqrt (a : ℝ) - (r₁ : ℝ)) := by
      dsimp [δ₁, x]
      have ha_sq : (Real.sqrt (a : ℝ)) ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
      push_cast
      linear_combination (b : ℝ) * (q : ℝ) * (-ha_sq)
    rw [hid, abs_mul, abs_of_nonneg (by positivity)]
    change (b : ℝ) * Real.sqrt (a : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (a : ℝ)) ≤ _
    have h1 : (b : ℝ) * Real.sqrt (a : ℝ) ≤ ((a * b : ℕ) : ℝ) := by
      calc (b : ℝ) * Real.sqrt (a : ℝ) ≤ (b : ℝ) * (a : ℝ) :=
            mul_le_mul_of_nonneg_left (hsqrt_le a ha1) (Nat.cast_nonneg b)
        _ = ((a * b : ℕ) : ℝ) := by push_cast; ring
    have h2 : nearestIntDist ((q : ℝ) * Real.sqrt (a : ℝ)) ≤ M := le_max_left _ _
    exact mul_le_mul h1 h2 (nearestIntDist_nonneg _) (Nat.cast_nonneg _)
  have hδ₂_le : |δ₂| ≤ ((a * b : ℕ) : ℝ) * M := by
    have hid : δ₂ = (a : ℝ) * Real.sqrt (b : ℝ) *
        ((q : ℝ) * Real.sqrt (b : ℝ) - (r₂ : ℝ)) := by
      dsimp [δ₂, x]
      have hb_sq : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
      push_cast
      linear_combination (a : ℝ) * (q : ℝ) * (-hb_sq)
    rw [hid, abs_mul, abs_of_nonneg (by positivity)]
    change (a : ℝ) * Real.sqrt (b : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (b : ℝ)) ≤ _
    have h1 : (a : ℝ) * Real.sqrt (b : ℝ) ≤ ((a * b : ℕ) : ℝ) := by
      calc (a : ℝ) * Real.sqrt (b : ℝ) ≤ (a : ℝ) * (b : ℝ) :=
            mul_le_mul_of_nonneg_left (hsqrt_le b hb1) (Nat.cast_nonneg a)
        _ = ((a * b : ℕ) : ℝ) := by push_cast; ring
    have h2 : nearestIntDist ((q : ℝ) * Real.sqrt (b : ℝ)) ≤ M :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact mul_le_mul h1 h2 (nearestIntDist_nonneg _) (Nat.cast_nonneg _)
  have hη_le : |η| ≤ ((a * b : ℕ) : ℝ) * M := by
    have hmul_sqrt : Real.sqrt ((a * b : ℕ) : ℝ) = Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) := by
      push_cast; exact Real.sqrt_mul (Nat.cast_nonneg a) (b : ℝ)
    have hid : η = Real.sqrt ((a * b : ℕ) : ℝ) *
        ((q : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ) - (r₃ : ℝ)) := by
      dsimp [η, x]
      have hab_sq : (Real.sqrt ((a * b : ℕ) : ℝ)) ^ 2 = ((a * b : ℕ) : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg (a * b))
      rw [mul_assoc (r₃ : ℝ), ← hmul_sqrt]
      push_cast at hab_sq ⊢
      linear_combination (q : ℝ) * (-hab_sq)
    rw [hid, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    change Real.sqrt ((a * b : ℕ) : ℝ) *
      nearestIntDist ((q : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ)) ≤ _
    have h1 : Real.sqrt ((a * b : ℕ) : ℝ) ≤ ((a * b : ℕ) : ℝ) := hsqrt_le (a * b) hab1
    have h2 : nearestIntDist ((q : ℝ) * Real.sqrt ((a * b : ℕ) : ℝ)) ≤ M :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact mul_le_mul h1 h2 (nearestIntDist_nonneg _) (Nat.cast_nonneg _)
  have hf1 : |4 * (x.1 : ℝ) - η - δ₁ - δ₂| ≤ 7 * ((a * b : ℕ) : ℝ) * (q : ℝ) := by
    have hx1 : (x.1 : ℝ) = ((a * b : ℕ) : ℝ) * (q : ℝ) := by dsimp [x]; push_cast; ring
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hab_M : ((a * b : ℕ) : ℝ) * M ≤ ((a * b : ℕ) : ℝ) * (q : ℝ) :=
      mul_le_mul_of_nonneg_left (hM_half.trans (by linarith)) (Nat.cast_nonneg _)
    have hb_η := abs_le.mp (hη_le.trans hab_M)
    have hb_1 := abs_le.mp (hδ₁_le.trans hab_M)
    have hb_2 := abs_le.mp (hδ₂_le.trans hab_M)
    rw [hx1]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hf2 : |η - δ₁ + δ₂| ≤ 3 * ((a * b : ℕ) : ℝ) * M := by
    have hb_η := abs_le.mp hη_le
    have hb_1 := abs_le.mp hδ₁_le
    have hb_2 := abs_le.mp hδ₂_le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hf3 : |η + δ₁ - δ₂| ≤ 3 * ((a * b : ℕ) : ℝ) * M := by
    have hb_η := abs_le.mp hη_le
    have hb_1 := abs_le.mp hδ₁_le
    have hb_2 := abs_le.mp hδ₂_le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hf4 : |-η + δ₁ + δ₂| ≤ 3 * ((a * b : ℕ) : ℝ) * M := by
    have hb_η := abs_le.mp hη_le
    have hb_1 := abs_le.mp hδ₁_le
    have hb_2 := abs_le.mp hδ₂_le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  dsimp only
  calc (1 : ℝ) ≤ |((biquadraticNormFull a b x : ℤ) : ℝ)| := hnorm1
    _ = |4 * (x.1 : ℝ) - η - δ₁ - δ₂| * |η - δ₁ + δ₂| *
          |η + δ₁ - δ₂| * |-η + δ₁ + δ₂| := by
        rw [hheron, abs_mul, abs_mul, abs_mul]
    _ ≤ (7 * ((a * b : ℕ) : ℝ) * (q : ℝ)) * (3 * ((a * b : ℕ) : ℝ) * M) *
          (3 * ((a * b : ℕ) : ℝ) * M) * (3 * ((a * b : ℕ) : ℝ) * M) := by
        have h3M : 0 ≤ 3 * ((a * b : ℕ) : ℝ) * M := by positivity
        have h7q : 0 ≤ 7 * ((a * b : ℕ) : ℝ) * (q : ℝ) := by positivity
        exact mul_le_mul
          (mul_le_mul (mul_le_mul hf1 hf2 (abs_nonneg _) h7q) hf3 (abs_nonneg _) (by positivity))
          hf4 (abs_nonneg _) (by positivity)
    _ = 189 * ((a * b : ℕ) : ℝ) ^ 4 * (q : ℝ) * M ^ 3 := by ring

/-- Concrete `(√2, √3, √6)` triple simultaneous repulsion bound (`189 · 6⁴ = 244944`) and
composite-root repulsion forcing whenever `q · ‖q √2‖³ < 1 / 244944` and
`q · ‖q √3‖³ < 1 / 244944`. -/
theorem sqrt2_sqrt3_sqrt6_repulsion_and_forcing {q : ℕ} (hq : 1 ≤ q) :
    ((1 : ℝ) ≤ 244944 * (q : ℝ) *
      (max (nearestIntDist ((q : ℝ) * Real.sqrt 2))
        (max (nearestIntDist ((q : ℝ) * Real.sqrt 3))
          (nearestIntDist ((q : ℝ) * Real.sqrt 6)))) ^ 3) ∧
    (244944 * (q : ℝ) * (nearestIntDist ((q : ℝ) * Real.sqrt 2)) ^ 3 < 1 →
      244944 * (q : ℝ) * (nearestIntDist ((q : ℝ) * Real.sqrt 3)) ^ 3 < 1 →
      1 ≤ 244944 * (q : ℝ) * (nearestIntDist ((q : ℝ) * Real.sqrt 6)) ^ 3) := by
  have h2 : ¬ IsSquare (2 : ℕ) := by
    rintro ⟨k, hk⟩
    have : k ≤ 1 := by nlinarith
    interval_cases k <;> omega
  have h3 : ¬ IsSquare (3 : ℕ) := by
    rintro ⟨k, hk⟩
    have : k ≤ 1 := by nlinarith
    interval_cases k <;> omega
  have hrep := biquadratic_triple_repulsion_lower_bound h2 h3 not_isSquare_six hq
  dsimp only at hrep
  have hrep6 : (1 : ℝ) ≤ 244944 * (q : ℝ) *
      (max (nearestIntDist ((q : ℝ) * Real.sqrt 2))
        (max (nearestIntDist ((q : ℝ) * Real.sqrt 3))
          (nearestIntDist ((q : ℝ) * Real.sqrt 6)))) ^ 3 := by
    simpa [show ((2 * 3 : ℕ) : ℝ) = 6 by norm_num,
      show (189 : ℝ) * 6 ^ 4 = 244944 by norm_num] using hrep
  refine ⟨hrep6, ?_⟩
  intro hlt2 hlt3
  rcases le_total (nearestIntDist ((q : ℝ) * Real.sqrt 3))
      (nearestIntDist ((q : ℝ) * Real.sqrt 6)) with h36 | h63
  · rw [max_eq_right h36] at hrep6
    rcases le_total (nearestIntDist ((q : ℝ) * Real.sqrt 2))
        (nearestIntDist ((q : ℝ) * Real.sqrt 6)) with h26 | h62
    · rwa [max_eq_right h26] at hrep6
    · rw [max_eq_left h62] at hrep6; linarith
  · rw [max_eq_left h63] at hrep6
    rcases le_total (nearestIntDist ((q : ℝ) * Real.sqrt 2))
        (nearestIntDist ((q : ℝ) * Real.sqrt 3)) with h23 | h32
    · rw [max_eq_right h23] at hrep6; linarith
    · rw [max_eq_left h32] at hrep6; linarith

/-- **Bounded-Norm Expulsion from the `√(a b)`-Free Plane (`x₃ ≠ 0`)**:
any `x = (q_z, x₁, x₂, x₃) ∈ ℤ⁴` (`q_z ≥ 2`) of bounded norm `|biquadraticNormFull a b x| ≤ B`
with `|q_z - x₁ √a| ≤ 1 / 2`, `|q_z - x₂ √b| ≤ 1 / 2`, and `4 B < q_z⁴` must satisfy `x₃ ≠ 0`. -/
theorem bounded_norm_forces_sqrt_ab_nonzero (a b : ℕ) {x : ℤ × ℤ × ℤ × ℤ} {B : ℤ}
    (hq2 : 2 ≤ x.1)
    (hB : |biquadraticNormFull a b x| ≤ B)
    (hδ₁ : |(x.1 : ℝ) - (x.2.1 : ℝ) * Real.sqrt (a : ℝ)| ≤ 1 / 2)
    (hδ₂ : |(x.1 : ℝ) - (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ)| ≤ 1 / 2)
    (hgt : 4 * B < x.1 ^ 4) :
    x.2.2.2 ≠ 0 := by
  intro hx3
  obtain ⟨_, _, _, _, hheron⟩ := biquadraticNormFull_heron_error_eq a b x
  set δ₁ : ℝ := (x.1 : ℝ) - (x.2.1 : ℝ) * Real.sqrt (a : ℝ)
  set δ₂ : ℝ := (x.1 : ℝ) - (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ)
  set η : ℝ := (x.1 : ℝ) - (x.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)
  have hη_eq : η = (x.1 : ℝ) := by dsimp [η]; rw [hx3]; simp
  have hq_r : (2 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hq2
  have hb1 := abs_le.mp hδ₁
  have hb2 := abs_le.mp hδ₂
  have hf1 : 2 * (x.1 : ℝ) ≤ |4 * (x.1 : ℝ) - η - δ₁ - δ₂| := by
    rw [hη_eq, abs_of_nonneg (by linarith)]; linarith
  have hf2 : (1 / 2) * (x.1 : ℝ) ≤ |η - δ₁ + δ₂| := by
    rw [hη_eq, abs_of_nonneg (by linarith)]; linarith
  have hf3 : (1 / 2) * (x.1 : ℝ) ≤ |η + δ₁ - δ₂| := by
    rw [hη_eq, abs_of_nonneg (by linarith)]; linarith
  have hf4 : (1 / 2) * (x.1 : ℝ) ≤ |-η + δ₁ + δ₂| := by
    have hneg : -η + δ₁ + δ₂ ≤ 0 := by rw [hη_eq]; linarith
    rw [abs_of_nonpos hneg, hη_eq]; linarith
  have hnorm_ge : (1 / 4) * (x.1 : ℝ) ^ 4 ≤ |((biquadraticNormFull a b x : ℤ) : ℝ)| := by
    rw [hheron, abs_mul, abs_mul, abs_mul]
    calc (1 / 4) * (x.1 : ℝ) ^ 4
        = (2 * (x.1 : ℝ)) * ((1 / 2) * (x.1 : ℝ)) * ((1 / 2) * (x.1 : ℝ)) *
            ((1 / 2) * (x.1 : ℝ)) := by ring
      _ ≤ |4 * (x.1 : ℝ) - η - δ₁ - δ₂| * |η - δ₁ + δ₂| *
            |η + δ₁ - δ₂| * |-η + δ₁ + δ₂| := by
          exact mul_le_mul
            (mul_le_mul (mul_le_mul hf1 hf2 (by positivity) (abs_nonneg _))
              hf3 (by positivity) (by positivity))
            hf4 (by positivity) (by positivity)
  have hB_r : |((biquadraticNormFull a b x : ℤ) : ℝ)| ≤ (B : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast hB
  have hgt_r : 4 * (B : ℝ) < (x.1 : ℝ) ^ 4 := by exact_mod_cast hgt
  linarith

/-- **Degree-4 Exponential Relative-Cancellation Barrier (`q^{-1/6}`)**:
for every nonzero `x = (q_z, x₁, x₂, x₃) ∈ ℤ⁴` (`q_z ≥ 1`) in `ℤ[√a, √b, √(a b)]` whose Pell
errors `δ₁ = q_z - x₁ √a` and `δ₂ = q_z - x₂ √b` satisfy `54 q_z |δ₁|³ < 1`, `54 q_z |δ₂|³ < 1`,
and `q_z |δ₁| |δ₂| ≤ ε`, the fourth conjugate `ξ_{--}` satisfies `1 ≤ 54 q_z |ξ_{--}|³` (`ξ_{--} ≠ 0`)
and the relative conjugate cancellation satisfies
`q_z · min(|(ξ_{-+} + ξ_{--}) / ξ_{--}|, |(ξ_{+-} + ξ_{--}) / ξ_{--}|)⁶ ≤ 186624 ε³`. -/
theorem biquadratic_exponential_conjugate_cancellation_barrier {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {x : ℤ × ℤ × ℤ × ℤ} {ε : ℝ}
    (hq1 : 1 ≤ x.1) (hε0 : 0 ≤ ε)
    (hδ₁_small : 54 * (x.1 : ℝ) * |(x.1 : ℝ) - (x.2.1 : ℝ) * Real.sqrt (a : ℝ)| ^ 3 < 1)
    (hδ₂_small : 54 * (x.1 : ℝ) * |(x.1 : ℝ) - (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ)| ^ 3 < 1)
    (hprod_ε : (x.1 : ℝ) * |(x.1 : ℝ) - (x.2.1 : ℝ) * Real.sqrt (a : ℝ)| *
      |(x.1 : ℝ) - (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ)| ≤ ε) :
    let ξ_mp := biquadraticEmbed a b (-1) 1 x
    let ξ_pm := biquadraticEmbed a b 1 (-1) x
    let ξ_mm := biquadraticEmbed a b (-1) (-1) x
    (1 ≤ 54 * (x.1 : ℝ) * |ξ_mm| ^ 3) ∧
      (x.1 : ℝ) * (min |(ξ_mp + ξ_mm) / ξ_mm| |(ξ_pm + ξ_mm) / ξ_mm|) ^ 6 ≤ 186624 * ε ^ 3 := by
  have hx_ne : x ≠ (0, 0, 0, 0) := fun h0 => by
    have : x.1 = 0 := congrArg Prod.fst h0
    omega
  have hnorm1 : (1 : ℝ) ≤ |((biquadraticNormFull a b x : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast one_le_abs_biquadraticNormFull ha hb hab hx_ne
  obtain ⟨he1, he2, he3, he4, hheron⟩ := biquadraticNormFull_heron_error_eq a b x
  set δ₁ : ℝ := (x.1 : ℝ) - (x.2.1 : ℝ) * Real.sqrt (a : ℝ)
  set δ₂ : ℝ := (x.1 : ℝ) - (x.2.2.1 : ℝ) * Real.sqrt (b : ℝ)
  set η : ℝ := (x.1 : ℝ) - (x.2.2.2 : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)
  set ξ_mp : ℝ := biquadraticEmbed a b (-1) 1 x
  set ξ_pm : ℝ := biquadraticEmbed a b 1 (-1) x
  set ξ_mm : ℝ := biquadraticEmbed a b (-1) (-1) x
  have hq_r : (1 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hq1
  have hξ_lower : 1 ≤ 54 * (x.1 : ℝ) * |ξ_mm| ^ 3 := by
    by_contra hlt
    have hlt' : 54 * (x.1 : ℝ) * |ξ_mm| ^ 3 < 1 := not_le.mp hlt
    let M : ℝ := max |ξ_mm| (max |δ₁| |δ₂|)
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
    have hM3_lt : 54 * (x.1 : ℝ) * M ^ 3 < 1 := by
      rcases le_total |δ₁| |δ₂| with h12 | h21
      · dsimp [M]; rw [max_eq_right h12]
        rcases le_total |ξ_mm| |δ₂| with hm2 | h2m
        · rw [max_eq_right hm2]; exact hδ₂_small
        · rw [max_eq_left h2m]; exact hlt'
      · dsimp [M]; rw [max_eq_left h21]
        rcases le_total |ξ_mm| |δ₁| with hm1 | h1m
        · rw [max_eq_right hm1]; exact hδ₁_small
        · rw [max_eq_left h1m]; exact hlt'
    have hM_lt_third : M < 1 / 3 := by
      by_contra hge
      have hge' : 1 / 3 ≤ M := not_lt.mp hge
      have hcube : (1 / 27 : ℝ) ≤ M ^ 3 := by
        have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) hge' 3
        norm_num at h3
        exact h3
      nlinarith
    have h1_id : 4 * (x.1 : ℝ) - η - δ₁ - δ₂ = 4 * (x.1 : ℝ) + ξ_mm - 2 * δ₁ - 2 * δ₂ := by
      rw [he4]; ring
    have h2_id : η - δ₁ + δ₂ = -ξ_mm + 2 * δ₂ := by rw [he4]; ring
    have h3_id : η + δ₁ - δ₂ = -ξ_mm + 2 * δ₁ := by rw [he4]; ring
    have h4_id : -η + δ₁ + δ₂ = ξ_mm := he4.symm
    have h_abs1 : |4 * (x.1 : ℝ) - η - δ₁ - δ₂| ≤ 6 * (x.1 : ℝ) := by
      rw [h1_id]
      have hξ_le : |ξ_mm| ≤ M := le_max_left _ _
      have hd1_le : |δ₁| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have hd2_le : |δ₂| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      have hb_m := abs_le.mp hξ_le
      have hb_1 := abs_le.mp hd1_le
      have hb_2 := abs_le.mp hd2_le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h_abs2 : |η - δ₁ + δ₂| ≤ 3 * M := by
      rw [h2_id]
      have hξ_le : |ξ_mm| ≤ M := le_max_left _ _
      have hd2_le : |δ₂| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      have hb_m := abs_le.mp hξ_le
      have hb_2 := abs_le.mp hd2_le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h_abs3 : |η + δ₁ - δ₂| ≤ 3 * M := by
      rw [h3_id]
      have hξ_le : |ξ_mm| ≤ M := le_max_left _ _
      have hd1_le : |δ₁| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have hb_m := abs_le.mp hξ_le
      have hb_1 := abs_le.mp hd1_le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h_abs4 : |-η + δ₁ + δ₂| ≤ M := by
      rw [h4_id]; exact le_max_left _ _
    have hprod_le : |((biquadraticNormFull a b x : ℤ) : ℝ)| ≤ 54 * (x.1 : ℝ) * M ^ 3 := by
      rw [hheron, abs_mul, abs_mul, abs_mul]
      calc |4 * (x.1 : ℝ) - η - δ₁ - δ₂| * |η - δ₁ + δ₂| *
            |η + δ₁ - δ₂| * |-η + δ₁ + δ₂|
          ≤ (6 * (x.1 : ℝ)) * (3 * M) * (3 * M) * M := by
            exact mul_le_mul
              (mul_le_mul (mul_le_mul h_abs1 h_abs2 (abs_nonneg _) (by positivity))
                h_abs3 (abs_nonneg _) (by positivity))
              h_abs4 (abs_nonneg _) (by positivity)
        _ = 54 * (x.1 : ℝ) * M ^ 3 := by ring
    linarith
  refine ⟨hξ_lower, ?_⟩
  have hξ_pos : 0 < |ξ_mm| := by
    by_contra h0
    have hz : |ξ_mm| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
    rw [hz] at hξ_lower; norm_num at hξ_lower
  have hsum_mp : ξ_mp + ξ_mm = 2 * δ₁ := by rw [he3, he4]; ring
  have hsum_pm : ξ_pm + ξ_mm = 2 * δ₂ := by rw [he2, he4]; ring
  let m_δ : ℝ := min |δ₁| |δ₂|
  have hmδ0 : 0 ≤ m_δ := le_min (abs_nonneg _) (abs_nonneg _)
  have hmin_eq : min |(ξ_mp + ξ_mm) / ξ_mm| |(ξ_pm + ξ_mm) / ξ_mm| = (2 * m_δ) / |ξ_mm| := by
    rw [hsum_mp, hsum_pm, abs_div, abs_div, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rcases le_total |δ₁| |δ₂| with h12 | h21
    · have hdiv_le : (2 * |δ₁|) / |ξ_mm| ≤ (2 * |δ₂|) / |ξ_mm| :=
        div_le_div_of_nonneg_right (by linarith) hξ_pos.le
      dsimp [m_δ]; rw [min_eq_left h12, min_eq_left hdiv_le]
    · have hdiv_le : (2 * |δ₂|) / |ξ_mm| ≤ (2 * |δ₁|) / |ξ_mm| :=
        div_le_div_of_nonneg_right (by linarith) hξ_pos.le
      dsimp [m_δ]; rw [min_eq_right h21, min_eq_right hdiv_le]
  rw [hmin_eq, div_pow]
  have hmδ_sq : (x.1 : ℝ) * m_δ ^ 2 ≤ ε := by
    have hsq_le : m_δ ^ 2 ≤ |δ₁| * |δ₂| := by
      have h1 : m_δ ≤ |δ₁| := min_le_left _ _
      have h2 : m_δ ≤ |δ₂| := min_le_right _ _
      rw [sq]; exact mul_le_mul h1 h2 hmδ0 (abs_nonneg _)
    calc (x.1 : ℝ) * m_δ ^ 2 ≤ (x.1 : ℝ) * (|δ₁| * |δ₂|) :=
          mul_le_mul_of_nonneg_left hsq_le (by linarith)
      _ = (x.1 : ℝ) * |δ₁| * |δ₂| := by ring
      _ ≤ ε := hprod_ε
  have hmδ_6 : (x.1 : ℝ) ^ 3 * m_δ ^ 6 ≤ ε ^ 3 := by
    have hcube : ((x.1 : ℝ) * m_δ ^ 2) ^ 3 ≤ ε ^ 3 :=
      pow_le_pow_left₀ (by positivity) hmδ_sq 3
    linarith [show ((x.1 : ℝ) * m_δ ^ 2) ^ 3 = (x.1 : ℝ) ^ 3 * m_δ ^ 6 by ring]
  have hξ_6 : 1 ≤ 2916 * (x.1 : ℝ) ^ 2 * |ξ_mm| ^ 6 := by
    have hsq := mul_le_mul hξ_lower hξ_lower zero_le_one (by positivity)
    linarith [show (54 * (x.1 : ℝ) * |ξ_mm| ^ 3) * (54 * (x.1 : ℝ) * |ξ_mm| ^ 3) =
      2916 * (x.1 : ℝ) ^ 2 * |ξ_mm| ^ 6 by ring]
  have hξ6_pos : 0 < |ξ_mm| ^ 6 := pow_pos hξ_pos 6
  rw [mul_div_assoc', div_le_iff₀ hξ6_pos]
  have hq2_pos : 0 < (x.1 : ℝ) ^ 2 := by positivity
  rw [← mul_le_mul_iff_left₀ hq2_pos]
  calc ((x.1 : ℝ) * (2 * m_δ) ^ 6) * (x.1 : ℝ) ^ 2
      = 64 * ((x.1 : ℝ) ^ 3 * m_δ ^ 6) := by ring
    _ ≤ 64 * ε ^ 3 := mul_le_mul_of_nonneg_left hmδ_6 (by norm_num)
    _ = (64 * ε ^ 3) * 1 := (mul_one _).symm
    _ ≤ (64 * ε ^ 3) * (2916 * (x.1 : ℝ) ^ 2 * |ξ_mm| ^ 6) :=
        mul_le_mul_of_nonneg_left hξ_6 (by positivity)
    _ = (186624 * ε ^ 3 * |ξ_mm| ^ 6) * (x.1 : ℝ) ^ 2 := by ring

/-! ## Section 2: Unconditional Quantitative Peck `O(1 / log q)` Resolution Across Non-Galois `S_3` Totally Real Cubic Fields `ℚ(θ_a)` (`X³ - a² X + 1 = 0`, `a ≥ 2`) -/

/-- **Non-Square Discriminant Certification (`Gal ≅ S_3`)**:
for every `a ≥ 2`, the discriminant `Δ_a = 4 a⁶ - 27` of `X³ - a² X + 1` satisfies
`(2 a³ - 1)² < 4 a⁶ - 27 < (2 a³)²` and is therefore never a square in `ℕ` (or `ℚ`),
guaranteeing non-abelian Galois group `S_3` disjoint from all cyclic `C_3` cubic fields. -/
theorem not_isSquare_s3_cubic_disc {a : ℕ} (ha : 2 ≤ a) :
    ¬ IsSquare (4 * a ^ 6 - 27) := by
  rintro ⟨k, hk⟩
  have ha3 : 8 ≤ a ^ 3 := by
    simpa using Nat.pow_le_pow_left ha 3
  have ha6 : 64 ≤ a ^ 6 := by
    simpa using Nat.pow_le_pow_left ha 6
  let M : ℕ := 2 * a ^ 3
  have hM16 : 16 ≤ M := by dsimp [M]; omega
  have h_lo : (M - 1) ^ 2 < 4 * a ^ 6 - 27 := by
    have hsub : ((M - 1 : ℕ) : ℤ) ^ 2 < ((4 * a ^ 6 - 27 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      dsimp [M]
      have ha3_z : (8 : ℤ) ≤ (a : ℤ) ^ 3 := by exact_mod_cast ha3
      have hsq_eq : ((2 * a ^ 3 : ℕ) - (1 : ℕ) : ℤ) ^ 2 =
          4 * (a : ℤ) ^ 6 - 4 * (a : ℤ) ^ 3 + 1 := by push_cast; ring
      have hrhs_eq : ((4 * a ^ 6 : ℕ) - (27 : ℕ) : ℤ) = 4 * (a : ℤ) ^ 6 - 27 := by
        push_cast; ring
      linarith
    exact_mod_cast hsub
  have h_hi : 4 * a ^ 6 - 27 < M ^ 2 := by
    have hM2 : M ^ 2 = 4 * a ^ 6 := by dsimp [M]; ring
    omega
  rw [← sq] at hk
  by_cases hle : k ≤ M - 1
  · have : k ^ 2 ≤ (M - 1) ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  · have hge : M ≤ k := by omega
    have : M ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hge 2
    omega

/-- Non-Galois `S_3` totally real cubic polynomial `g_a(x) = x³ - a² x + 1` (`a ≥ 2`). -/
def s3CubicPoly (a : ℕ) (x : ℝ) : ℝ :=
  x ^ 3 - ((a : ℝ) ^ 2) * x + 1

private lemma exists_s3CubicRoot1 {a : ℕ} (ha : 2 ≤ a) :
    ∃ θ : ℝ, (a : ℝ) - 1 / (a : ℝ) < θ ∧ θ < (a : ℝ) ∧ s3CubicPoly a θ = 0 := by
  have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  let L : ℝ := (a : ℝ) - 1 / (a : ℝ)
  have hLa : L ≤ (a : ℝ) := by dsimp [L]; linarith [div_pos zero_lt_one ha_pos]
  have hfL_neg : s3CubicPoly a L < 0 := by
    have hmul : (a : ℝ) ^ 3 * s3CubicPoly a L < 0 := by
      unfold s3CubicPoly; dsimp [L]
      field_simp [ne_of_gt ha_pos]
      have ha2 : (4 : ℝ) ≤ (a : ℝ) ^ 2 := by nlinarith
      have ha3 : (8 : ℝ) ≤ (a : ℝ) ^ 3 := by nlinarith
      nlinarith
    by_contra hge
    have hge0 : 0 ≤ s3CubicPoly a L := not_lt.mp hge
    linarith [mul_nonneg (pow_nonneg ha_pos.le 3) hge0]
  have hfa_pos : 0 < s3CubicPoly a (a : ℝ) := by
    unfold s3CubicPoly; ring_nf; norm_num
  have hcont : ContinuousOn (s3CubicPoly a) (Set.Icc L (a : ℝ)) := by
    unfold s3CubicPoly; fun_prop
  have h0_mem : (0 : ℝ) ∈ s3CubicPoly a '' Set.Icc L (a : ℝ) :=
    intermediate_value_Icc hLa hcont ⟨hfL_neg.le, hfa_pos.le⟩
  rcases h0_mem with ⟨θ, ⟨hLθ, hθa⟩, hθ0⟩
  have hneL : θ ≠ L := fun h => by rw [h] at hθ0; linarith
  have hnea : θ ≠ (a : ℝ) := fun h => by rw [h] at hθ0; linarith
  exact ⟨θ, lt_of_le_of_ne hLθ hneL.symm, lt_of_le_of_ne hθa hnea, hθ0⟩

/-- Primary real root `θ₁ ∈ (a - 1/a, a)` of `x³ - a² x + 1 = 0` (`a ≥ 2`). -/
noncomputable def s3CubicRoot1 (a : ℕ) : ℝ :=
  if ha : 2 ≤ a then Classical.choose (exists_s3CubicRoot1 ha) else 0

/-- Second real root `θ₂ = (-θ₁ + √(4 a² - 3 θ₁²)) / 2 ∈ (0, 1/2)` of `x³ - a² x + 1 = 0`. -/
noncomputable def s3CubicRoot2 (a : ℕ) : ℝ :=
  (-s3CubicRoot1 a + Real.sqrt (4 * (a : ℝ) ^ 2 - 3 * (s3CubicRoot1 a) ^ 2)) / 2

/-- Third real root `θ₃ = (-θ₁ - √(4 a² - 3 θ₁²)) / 2 ∈ (-a - 1, -3/2)` of `x³ - a² x + 1 = 0`. -/
noncomputable def s3CubicRoot3 (a : ℕ) : ℝ :=
  (-s3CubicRoot1 a - Real.sqrt (4 * (a : ℝ) ^ 2 - 3 * (s3CubicRoot1 a) ^ 2)) / 2

theorem s3CubicRoot1_spec {a : ℕ} (ha : 2 ≤ a) :
    (a : ℝ) - 1 / (a : ℝ) < s3CubicRoot1 a ∧
      s3CubicRoot1 a < (a : ℝ) ∧
      s3CubicPoly a (s3CubicRoot1 a) = 0 := by
  unfold s3CubicRoot1
  simp only [ha, ↓reduceDIte]
  exact Classical.choose_spec (exists_s3CubicRoot1 ha)

theorem s3CubicRoots_vieta_and_bounds {a : ℕ} (ha : 2 ≤ a) :
    let θ₁ := s3CubicRoot1 a
    let θ₂ := s3CubicRoot2 a
    let θ₃ := s3CubicRoot3 a
    (3 / 2 : ℝ) ≤ θ₁ ∧ θ₁ < (a : ℝ) ∧
      0 < (a : ℝ) - θ₁ ∧ (a : ℝ) - θ₁ < 1 / 2 ∧
      0 < θ₂ ∧ θ₂ < 1 / 2 ∧
      θ₃ < -3 / 2 ∧
      s3CubicPoly a θ₂ = 0 ∧ s3CubicPoly a θ₃ = 0 ∧
      θ₁ + θ₂ + θ₃ = 0 ∧
      θ₁ * θ₂ + θ₂ * θ₃ + θ₃ * θ₁ = -((a : ℝ) ^ 2) ∧
      θ₁ * θ₂ * θ₃ = -1 := by
  obtain ⟨hlo, hhi, hp1⟩ := s3CubicRoot1_spec ha
  have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have h1a_le : 1 / (a : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos ha_r
  have hθ₁_ge : (3 / 2 : ℝ) ≤ s3CubicRoot1 a := by linarith
  have ha_sub_pos : 0 < (a : ℝ) - s3CubicRoot1 a := by linarith
  have ha_sub_lt : (a : ℝ) - s3CubicRoot1 a < 1 / 2 := by linarith
  set Δ_r : ℝ := 4 * (a : ℝ) ^ 2 - 3 * (s3CubicRoot1 a) ^ 2
  have hΔ_gt : (s3CubicRoot1 a) ^ 2 < Δ_r := by dsimp [Δ_r]; nlinarith
  have hΔ_pos : 0 < Δ_r := by nlinarith
  have hsqrt_gt : s3CubicRoot1 a < Real.sqrt Δ_r := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ s3CubicRoot1 a)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hΔ_gt
  have hsq_Δ : (Real.sqrt Δ_r) ^ 2 = Δ_r := Real.sq_sqrt hΔ_pos.le
  have hθ₂_pos : 0 < s3CubicRoot2 a := by
    unfold s3CubicRoot2; change 0 < (-s3CubicRoot1 a + Real.sqrt Δ_r) / 2; linarith
  have hθ₃_lt : s3CubicRoot3 a < -3 / 2 := by
    unfold s3CubicRoot3; change (-s3CubicRoot1 a - Real.sqrt Δ_r) / 2 < -3 / 2; linarith
  have hsum : s3CubicRoot1 a + s3CubicRoot2 a + s3CubicRoot3 a = 0 := by
    unfold s3CubicRoot2 s3CubicRoot3; ring
  have hprod23 : s3CubicRoot2 a * s3CubicRoot3 a = (s3CubicRoot1 a) ^ 2 - (a : ℝ) ^ 2 := by
    unfold s3CubicRoot2 s3CubicRoot3
    change ((-s3CubicRoot1 a + Real.sqrt Δ_r) / 2) *
      ((-s3CubicRoot1 a - Real.sqrt Δ_r) / 2) = _
    linear_combination -(1 / 4 : ℝ) * hsq_Δ
  have hsym2 : s3CubicRoot1 a * s3CubicRoot2 a + s3CubicRoot2 a * s3CubicRoot3 a +
      s3CubicRoot3 a * s3CubicRoot1 a = -((a : ℝ) ^ 2) := by
    linear_combination hprod23 + s3CubicRoot1 a * hsum
  have hprod : s3CubicRoot1 a * s3CubicRoot2 a * s3CubicRoot3 a = -1 := by
    unfold s3CubicPoly at hp1
    calc s3CubicRoot1 a * s3CubicRoot2 a * s3CubicRoot3 a
        = s3CubicRoot1 a * (s3CubicRoot2 a * s3CubicRoot3 a) := by ring
      _ = s3CubicRoot1 a * ((s3CubicRoot1 a) ^ 2 - (a : ℝ) ^ 2) := by rw [hprod23]
      _ = -1 := by linear_combination hp1
  have hθ₂_lt : s3CubicRoot2 a < 1 / 2 := by
    have hmul_gt : (9 / 4 : ℝ) < s3CubicRoot1 a * (-s3CubicRoot3 a) := by nlinarith
    have hmul_eq : s3CubicRoot2 a * (s3CubicRoot1 a * (-s3CubicRoot3 a)) = 1 := by
      linear_combination -hprod
    nlinarith
  have hquad : ∀ x : ℝ, (x - s3CubicRoot2 a) * (x - s3CubicRoot3 a) =
      x ^ 2 + s3CubicRoot1 a * x + ((s3CubicRoot1 a) ^ 2 - (a : ℝ) ^ 2) := by
    intro x
    linear_combination -x * hsum + hprod23
  have hfac : ∀ x : ℝ, s3CubicPoly a x =
      (x - s3CubicRoot1 a) * (x - s3CubicRoot2 a) * (x - s3CubicRoot3 a) := by
    intro x
    rw [mul_assoc, hquad x]
    unfold s3CubicPoly at hp1 ⊢
    linear_combination hp1
  have hp2 : s3CubicPoly a (s3CubicRoot2 a) = 0 := by rw [hfac]; ring
  have hp3 : s3CubicPoly a (s3CubicRoot3 a) = 0 := by rw [hfac]; ring
  exact ⟨hθ₁_ge, hhi, ha_sub_pos, ha_sub_lt, hθ₂_pos, hθ₂_lt, hθ₃_lt,
    hp2, hp3, hsum, hsym2, hprod⟩

private lemma s3_no_rat_root {a : ℕ} (ha : 2 ≤ a) (r : ℚ) :
    r ^ 3 + (0 : ℚ) * r ^ 2 + (-((a : ℚ) ^ 2)) * r + (1 : ℚ) ≠ 0 := by
  intro heq
  have hr_eq : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
  rw [← hr_eq] at heq
  have hden_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hmul_q : (r.num : ℚ) ^ 3 - (a : ℚ) ^ 2 * (r.num : ℚ) * (r.den : ℚ) ^ 2 +
      (r.den : ℚ) ^ 3 = 0 := by
    have h := congrArg (fun z : ℚ => z * (r.den : ℚ) ^ 3) heq
    field_simp [hden_ne] at h
    linarith
  let p : ℤ := r.num
  let q : ℤ := (r.den : ℤ)
  have hmul_z : p ^ 3 - (a : ℤ) ^ 2 * p * q ^ 2 + q ^ 3 = 0 := by
    dsimp [p, q]; exact_mod_cast hmul_q
  have hdvd_den : r.den ∣ r.num.natAbs ^ 3 := by
    have hzdvd : (r.den : ℤ) ∣ p ^ 3 :=
      ⟨(a : ℤ) ^ 2 * p * q - q ^ 2, by dsimp [q] at hmul_z ⊢; linarith⟩
    have habs : r.den ∣ (p ^ 3).natAbs := Int.natCast_dvd.mp hzdvd
    simpa [p, Int.natAbs_pow] using habs
  have hcop : Nat.Coprime (r.num.natAbs ^ 3) r.den := r.reduced.pow_left 3
  have hden1 : r.den = 1 :=
    Nat.dvd_one.mp ((Nat.dvd_gcd hdvd_den (dvd_refl _)).trans (by rw [hcop.gcd_eq_one]))
  have hq1 : q = 1 := by dsimp [q]; rw [hden1]; rfl
  rw [hq1] at hmul_z
  have hdvd_p : r.num.natAbs ∣ 1 := by
    have hzdvd : p ∣ (1 : ℤ) := ⟨(a : ℤ) ^ 2 - p ^ 2, by linarith⟩
    simpa [p] using Int.natAbs_dvd_natAbs.mpr hzdvd
  have hp_abs1 : r.num.natAbs = 1 := Nat.dvd_one.mp hdvd_p
  have ha2_ge : (4 : ℤ) ≤ (a : ℤ) ^ 2 := by
    have ha_z : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    nlinarith
  rcases Int.natAbs_eq p with hp_pos | hp_neg
  · have hp1 : p = 1 := by dsimp [p] at hp_pos ⊢; rw [hp_pos, hp_abs1]; rfl
    rw [hp1] at hmul_z; linarith
  · have hpm1 : p = -1 := by dsimp [p] at hp_neg ⊢; rw [hp_neg, hp_abs1]; rfl
    rw [hpm1] at hmul_z; linarith

/-- **`ℚ`-Linear Independence of `{1, θ_a, θ_a²}`** for every `X³ - a² X + 1 = 0` (`a ≥ 2`). -/
theorem s3_rat_linear_independent {a : ℕ} (ha : 2 ≤ a) (r : ℝ)
    (hr : s3CubicPoly a r = 0)
    (c₀ c₁ c₂ : ℚ)
    (hrel : (c₀ : ℝ) + (c₁ : ℝ) * r + (c₂ : ℝ) * r ^ 2 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  unfold s3CubicPoly at hr
  refine monic_cubic_rat_linear_independent (A := 0) (B := -((a : ℚ) ^ 2)) (C := 1)
    ?_ (s3_no_rat_root ha) c₀ c₁ c₂ hrel
  push_cast; linarith

/-- Ring multiplication on `ℤ[θ_a] ≃ ℤ³` modulo `θ³ = a² θ - 1`. -/
def s3IntMul (a : ℕ) (c d : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let e₃ : ℤ := c.2.1 * d.2.2 + c.2.2 * d.2.1
  let e₄ : ℤ := c.2.2 * d.2.2
  (c.1 * d.1 - e₃,
   c.1 * d.2.1 + c.2.1 * d.1 + (a : ℤ) ^ 2 * e₃ - e₄,
   c.1 * d.2.2 + c.2.1 * d.2.1 + c.2.2 * d.1 + (a : ℤ) ^ 2 * e₄)

def s3IntPow (a : ℕ) (c : ℤ × ℤ × ℤ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | n + 1 => s3IntMul a (s3IntPow a c n) c

def s3IntAdd (c d : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (c.1 + d.1, c.2.1 + d.2.1, c.2.2 + d.2.2)

def s3IntScale (k : ℤ) (c : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (k * c.1, k * c.2.1, k * c.2.2)

/-- Exact integer field trace `Tr_{ℚ(θ_a)/ℚ}(c₀ + c₁ θ + c₂ θ²) = 3 c₀ + 2 a² c₂`. -/
def s3Trace (a : ℕ) (c : ℤ × ℤ × ℤ) : ℤ :=
  3 * c.1 + 2 * (a : ℤ) ^ 2 * c.2.2

theorem evalShanks_s3IntMul {a : ℕ} {x : ℝ} (hx : s3CubicPoly a x = 0)
    (c d : ℤ × ℤ × ℤ) :
    evalShanks x (s3IntMul a c d) = evalShanks x c * evalShanks x d := by
  unfold evalShanks s3IntMul s3CubicPoly at *
  dsimp only; push_cast
  linear_combination
    -(((c.2.1 : ℝ) * (d.2.2 : ℝ) + (c.2.2 : ℝ) * (d.2.1 : ℝ)) +
      (c.2.2 : ℝ) * (d.2.2 : ℝ) * x) * hx

theorem evalShanks_s3IntPow {a : ℕ} {x : ℝ} (hx : s3CubicPoly a x = 0)
    (c : ℤ × ℤ × ℤ) (n : ℕ) :
    evalShanks x (s3IntPow a c n) = (evalShanks x c) ^ n := by
  induction n with
  | zero => unfold s3IntPow evalShanks; simp
  | succ k ih => rw [s3IntPow, evalShanks_s3IntMul hx, ih, pow_succ]

theorem evalShanks_s3IntAdd (x : ℝ) (c d : ℤ × ℤ × ℤ) :
    evalShanks x (s3IntAdd c d) = evalShanks x c + evalShanks x d := by
  unfold evalShanks s3IntAdd; push_cast; ring

theorem evalShanks_s3IntScale (x : ℝ) (k : ℤ) (c : ℤ × ℤ × ℤ) :
    evalShanks x (s3IntScale k c) = (k : ℝ) * evalShanks x c := by
  unfold evalShanks s3IntScale; push_cast; ring

theorem s3Trace_eq_sum_conjugates {a : ℕ} (ha : 2 ≤ a) (c : ℤ × ℤ × ℤ) :
    (s3Trace a c : ℝ) =
      evalShanks (s3CubicRoot1 a) c + evalShanks (s3CubicRoot2 a) c +
        evalShanks (s3CubicRoot3 a) c := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hsum, hsym2, _⟩ := s3CubicRoots_vieta_and_bounds ha
  unfold s3Trace evalShanks
  push_cast
  linear_combination
    -(c.2.1 : ℝ) * hsum - (c.2.2 : ℝ) * ((s3CubicRoot1 a + s3CubicRoot2 a + s3CubicRoot3 a) * hsum - 2 * hsym2)

/-- **Universal Cayley–Hamilton / Euler–Lagrange Derivative-Adjugate Multiplier** in `ℤ[θ_a]`:
without requiring `ℚ(θ_a)` to be Galois, constructs `ν₀ ∈ ℤ[θ_a]` purely from traces and ring
multiplication so that `ν₀₁ ≠ 0` and `ν₀₂ (A₁ - A₂) + ν₀₃ (A₁ - A₃) = 0` identically. -/
def s3EulerAdjugate (a : ℕ) (A : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let A_sq := s3IntMul a A A
  let t₁ : ℤ := s3Trace a A
  let s₂ : ℤ := s3Trace a A_sq
  let G := s3IntAdd (s3IntAdd (s3IntScale 6 A_sq) (s3IntScale (-4 * t₁) A)) (t₁ ^ 2 - s₂, 0, 0)
  let G_sq := s3IntMul a G G
  let u₁ : ℤ := s3Trace a G
  let v₂ : ℤ := s3Trace a G_sq
  s3IntAdd (s3IntAdd (s3IntScale 2 G_sq) (s3IntScale (-2 * u₁) G)) (u₁ ^ 2 - v₂, 0, 0)

theorem s3EulerAdjugate_cancel_and_nonzero {a : ℕ} (ha : 2 ≤ a) (A : ℤ × ℤ × ℤ)
    (hnonrat : A.2.1 ≠ 0 ∨ A.2.2 ≠ 0) :
    let ν₀ := s3EulerAdjugate a A
    let A₁ := evalShanks (s3CubicRoot1 a) A
    let A₂ := evalShanks (s3CubicRoot2 a) A
    let A₃ := evalShanks (s3CubicRoot3 a) A
    evalShanks (s3CubicRoot1 a) ν₀ ≠ 0 ∧
      evalShanks (s3CubicRoot2 a) ν₀ * (A₁ - A₂) +
        evalShanks (s3CubicRoot3 a) ν₀ * (A₁ - A₃) = 0 := by
  have hp1 := (s3CubicRoot1_spec ha).2.2
  obtain ⟨h1_ge, _, _, _, h2_pos, h2_lt, h3_lt, hp2, hp3, hsum, _, _⟩ :=
    s3CubicRoots_vieta_and_bounds ha
  set θ₁ := s3CubicRoot1 a
  set θ₂ := s3CubicRoot2 a
  set θ₃ := s3CubicRoot3 a
  set A₁ := evalShanks θ₁ A
  set A₂ := evalShanks θ₂ A
  set A₃ := evalShanks θ₃ A
  let A_sq := s3IntMul a A A
  let t₁ : ℤ := s3Trace a A
  let s₂ : ℤ := s3Trace a A_sq
  let G := s3IntAdd (s3IntAdd (s3IntScale 6 A_sq) (s3IntScale (-4 * t₁) A)) (t₁ ^ 2 - s₂, 0, 0)
  have ht₁ : (t₁ : ℝ) = A₁ + A₂ + A₃ := s3Trace_eq_sum_conjugates ha A
  have hs₂ : (s₂ : ℝ) = A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2 := by
    dsimp [s₂, A_sq]
    rw [s3Trace_eq_sum_conjugates ha, evalShanks_s3IntMul hp1,
      evalShanks_s3IntMul hp2, evalShanks_s3IntMul hp3]
    ring
  have hconst : ∀ (k : ℤ) (x : ℝ), evalShanks x (k, 0, 0) = (k : ℝ) := by
    intro k x; unfold evalShanks; push_cast; ring
  have hG1 : evalShanks θ₁ G = 2 * (A₁ - A₂) * (A₁ - A₃) := by
    dsimp [G]; rw [evalShanks_s3IntAdd, evalShanks_s3IntAdd, evalShanks_s3IntScale,
      evalShanks_s3IntScale, hconst, evalShanks_s3IntMul hp1]
    push_cast; rw [ht₁, hs₂]; ring
  have hG2 : evalShanks θ₂ G = 2 * (A₂ - A₁) * (A₂ - A₃) := by
    dsimp [G]; rw [evalShanks_s3IntAdd, evalShanks_s3IntAdd, evalShanks_s3IntScale,
      evalShanks_s3IntScale, hconst, evalShanks_s3IntMul hp2]
    push_cast; rw [ht₁, hs₂]; ring
  have hG3 : evalShanks θ₃ G = 2 * (A₃ - A₁) * (A₃ - A₂) := by
    dsimp [G]; rw [evalShanks_s3IntAdd, evalShanks_s3IntAdd, evalShanks_s3IntScale,
      evalShanks_s3IntScale, hconst, evalShanks_s3IntMul hp3]
    push_cast; rw [ht₁, hs₂]; ring
  let G_sq := s3IntMul a G G
  let u₁ : ℤ := s3Trace a G
  let v₂ : ℤ := s3Trace a G_sq
  set G₁ := evalShanks θ₁ G
  set G₂ := evalShanks θ₂ G
  set G₃ := evalShanks θ₃ G
  have hu₁ : (u₁ : ℝ) = G₁ + G₂ + G₃ := s3Trace_eq_sum_conjugates ha G
  have hv₂ : (v₂ : ℝ) = G₁ ^ 2 + G₂ ^ 2 + G₃ ^ 2 := by
    dsimp [v₂, G_sq]
    rw [s3Trace_eq_sum_conjugates ha, evalShanks_s3IntMul hp1,
      evalShanks_s3IntMul hp2, evalShanks_s3IntMul hp3]
    ring
  have hν1 : evalShanks θ₁ (s3EulerAdjugate a A) = 2 * G₂ * G₃ := by
    change evalShanks θ₁ (s3IntAdd (s3IntAdd (s3IntScale 2 G_sq) (s3IntScale (-2 * u₁) G))
      (u₁ ^ 2 - v₂, 0, 0)) = _
    rw [evalShanks_s3IntAdd, evalShanks_s3IntAdd, evalShanks_s3IntScale,
      evalShanks_s3IntScale, hconst, evalShanks_s3IntMul hp1]
    push_cast; rw [hu₁, hv₂]; ring
  have hν2 : evalShanks θ₂ (s3EulerAdjugate a A) = 2 * G₁ * G₃ := by
    change evalShanks θ₂ (s3IntAdd (s3IntAdd (s3IntScale 2 G_sq) (s3IntScale (-2 * u₁) G))
      (u₁ ^ 2 - v₂, 0, 0)) = _
    rw [evalShanks_s3IntAdd, evalShanks_s3IntAdd, evalShanks_s3IntScale,
      evalShanks_s3IntScale, hconst, evalShanks_s3IntMul hp2]
    push_cast; rw [hu₁, hv₂]; ring
  have hν3 : evalShanks θ₃ (s3EulerAdjugate a A) = 2 * G₁ * G₂ := by
    change evalShanks θ₃ (s3IntAdd (s3IntAdd (s3IntScale 2 G_sq) (s3IntScale (-2 * u₁) G))
      (u₁ ^ 2 - v₂, 0, 0)) = _
    rw [evalShanks_s3IntAdd, evalShanks_s3IntAdd, evalShanks_s3IntScale,
      evalShanks_s3IntScale, hconst, evalShanks_s3IntMul hp3]
    push_cast; rw [hu₁, hv₂]; ring
  have hdiff_ne : ∀ (r s t : ℝ), r ≠ s → r + s + t = 0 → s3CubicPoly a t = 0 →
      evalShanks r A - evalShanks s A ≠ 0 := by
    intro r s t hrs hsum_rst ht heq
    rcases A with ⟨c₀, c₁, c₂⟩
    dsimp only at hnonrat
    have hfac : evalShanks r (c₀, c₁, c₂) - evalShanks s (c₀, c₁, c₂) =
        (r - s) * ((c₁ : ℝ) - (c₂ : ℝ) * t) := by
      unfold evalShanks; dsimp only
      linear_combination (c₂ : ℝ) * (r - s) * hsum_rst
    rw [hfac] at heq
    have hlin : (c₁ : ℝ) - (c₂ : ℝ) * t = 0 :=
      (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hrs)
    have hrel : (((c₁ : ℤ) : ℚ) : ℝ) + (((-c₂ : ℤ) : ℚ) : ℝ) * t +
        ((0 : ℚ) : ℝ) * t ^ 2 = 0 := by push_cast; linarith
    obtain ⟨hc₁0, hc₂0, _⟩ := s3_rat_linear_independent ha t ht
      (c₁ : ℚ) ((-c₂ : ℤ) : ℚ) 0 hrel
    have hz1 : c₁ = 0 := by exact_mod_cast hc₁0
    have hz2 : c₂ = 0 := neg_eq_zero.mp (by exact_mod_cast hc₂0)
    rcases hnonrat with h1 | h2
    · exact h1 hz1
    · exact h2 hz2
  have hA21 : A₂ - A₁ ≠ 0 := hdiff_ne θ₂ θ₁ θ₃ (by linarith) (by linarith) hp3
  have hA23 : A₂ - A₃ ≠ 0 := hdiff_ne θ₂ θ₃ θ₁ (by linarith) (by linarith) hp1
  have hA31 : A₃ - A₁ ≠ 0 := hdiff_ne θ₃ θ₁ θ₂ (by linarith) (by linarith) hp2
  have hA32 : A₃ - A₂ ≠ 0 := sub_ne_zero.mpr (fun h => hA23 (sub_eq_zero.mpr h.symm))
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [hν1, hG2, hG3]
    exact mul_ne_zero (mul_ne_zero two_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero hA21) hA23))
      (mul_ne_zero (mul_ne_zero two_ne_zero hA31) hA32)
  · rw [hν2, hν3, hG1, hG2, hG3]
    ring

/-- Six times the cubic field norm `6 N_{ℚ(θ_a)/ℚ}(c) = Tr(c)³ - 3 Tr(c) Tr(c²) + 2 Tr(c³)`. -/
def s3SixNorm (a : ℕ) (c : ℤ × ℤ × ℤ) : ℤ :=
  let c₂ := s3IntMul a c c
  let c₃ := s3IntMul a c₂ c
  (s3Trace a c) ^ 3 - 3 * (s3Trace a c) * (s3Trace a c₂) + 2 * (s3Trace a c₃)

private lemma s3SixNorm_eq_six_mul_prod {a : ℕ} (ha : 2 ≤ a) (c : ℤ × ℤ × ℤ) :
    (s3SixNorm a c : ℝ) =
      6 * evalShanks (s3CubicRoot1 a) c * evalShanks (s3CubicRoot2 a) c *
        evalShanks (s3CubicRoot3 a) c := by
  have hp1 := (s3CubicRoot1_spec ha).2.2
  obtain ⟨_, _, _, _, _, _, _, hp2, hp3, _, _, _⟩ := s3CubicRoots_vieta_and_bounds ha
  unfold s3SixNorm
  push_cast
  rw [s3Trace_eq_sum_conjugates ha c,
    s3Trace_eq_sum_conjugates ha (s3IntMul a c c),
    s3Trace_eq_sum_conjugates ha (s3IntMul a (s3IntMul a c c) c),
    evalShanks_s3IntMul hp1, evalShanks_s3IntMul hp2, evalShanks_s3IntMul hp3,
    evalShanks_s3IntMul hp1, evalShanks_s3IntMul hp2, evalShanks_s3IntMul hp3,
    evalShanks_s3IntMul hp1, evalShanks_s3IntMul hp2, evalShanks_s3IntMul hp3]
  ring

private lemma evalShanks_s3_injective {a : ℕ} (ha : 2 ≤ a) {r : ℝ}
    (hr : s3CubicPoly a r = 0) {c d : ℤ × ℤ × ℤ}
    (h : evalShanks r c = evalShanks r d) : c = d := by
  rcases c with ⟨c₀, c₁, c₂⟩
  rcases d with ⟨d₀, d₁, d₂⟩
  have hrel : (((c₀ - d₀ : ℤ) : ℚ) : ℝ) +
      (((c₁ - d₁ : ℤ) : ℚ) : ℝ) * r +
      (((c₂ - d₂ : ℤ) : ℚ) : ℝ) * r ^ 2 = 0 := by
    unfold evalShanks at h; dsimp only at h; push_cast; linarith
  obtain ⟨h0, h1, h2⟩ := s3_rat_linear_independent ha r hr
    ((c₀ - d₀ : ℤ) : ℚ) ((c₁ - d₁ : ℤ) : ℚ) ((c₂ - d₂ : ℤ) : ℚ) hrel
  have hz0 : c₀ = d₀ := sub_eq_zero.mp (by exact_mod_cast h0)
  have hz1 : c₁ = d₁ := sub_eq_zero.mp (by exact_mod_cast h1)
  have hz2 : c₂ = d₂ := sub_eq_zero.mp (by exact_mod_cast h2)
  rw [hz0, hz1, hz2]

/-- Multiplication in the degree-6 splitting ring `ℤ[X, Y] / (X³ - a² X + 1, Y² + X Y + X² - a²)`. -/
private def s3SplitMul (a : ℕ)
    (p q : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) :=
  let p₁q₁ := s3IntMul a p.2 q.2
  (s3IntAdd (s3IntMul a p.1 q.1) (s3IntMul a p₁q₁ (4 * (a : ℤ) ^ 2 - 3 * (a : ℤ) ^ 2, 0, -1)),
   s3IntAdd (s3IntAdd (s3IntMul a p.1 q.2) (s3IntMul a p.2 q.1))
     (s3IntMul a p₁q₁ (0, -1, 0)))

private def s3SplitPow (a : ℕ) (p : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :
    ℕ → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => ((1, 0, 0), (0, 0, 0))
  | n + 1 => s3SplitMul a (s3SplitPow a p n) p

private def evalS3Split (x y : ℝ) (p : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) : ℝ :=
  evalShanks x p.1 + evalShanks x p.2 * y

private lemma evalS3Split_mul {a : ℕ} {x y : ℝ}
    (hx : s3CubicPoly a x = 0) (hy : y ^ 2 + x * y + (x ^ 2 - (a : ℝ) ^ 2) = 0)
    (p q : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :
    evalS3Split x y (s3SplitMul a p q) = evalS3Split x y p * evalS3Split x y q := by
  unfold evalS3Split s3SplitMul
  dsimp only
  rw [evalShanks_s3IntAdd, evalShanks_s3IntAdd, evalShanks_s3IntAdd,
    evalShanks_s3IntMul hx, evalShanks_s3IntMul hx, evalShanks_s3IntMul hx,
    evalShanks_s3IntMul hx, evalShanks_s3IntMul hx, evalShanks_s3IntMul hx,
    evalShanks_s3IntMul hx]
  have hc1 : evalShanks x (4 * (a : ℤ) ^ 2 - 3 * (a : ℤ) ^ 2, 0, -1) = (a : ℝ) ^ 2 - x ^ 2 := by
    unfold evalShanks; push_cast; ring
  have hc2 : evalShanks x (0, -1, 0) = -x := by unfold evalShanks; push_cast; ring
  rw [hc1, hc2]
  linear_combination -(evalShanks x p.2 * evalShanks x q.2) * hy

private lemma evalS3Split_pow {a : ℕ} {x y : ℝ}
    (hx : s3CubicPoly a x = 0) (hy : y ^ 2 + x * y + (x ^ 2 - (a : ℝ) ^ 2) = 0)
    (p : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) (n : ℕ) :
    evalS3Split x y (s3SplitPow a p n) = (evalS3Split x y p) ^ n := by
  induction n with
  | zero => unfold s3SplitPow evalS3Split evalShanks; simp
  | succ k ih => rw [s3SplitPow, evalS3Split_mul hx hy, ih, pow_succ]

private lemma evalS3Split_injective {a : ℕ} (ha : 2 ≤ a)
    {p q : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)}
    (h : evalS3Split (s3CubicRoot1 a) (s3CubicRoot2 a) p =
      evalS3Split (s3CubicRoot1 a) (s3CubicRoot2 a) q) : p = q := by
  have hp1 := (s3CubicRoot1_spec ha).2.2
  obtain ⟨_, _, _, _, _, _, _, hp2, hp3, hsum, hsym2, hprod⟩ := s3CubicRoots_vieta_and_bounds ha
  set θ₁ := s3CubicRoot1 a
  set θ₂ := s3CubicRoot2 a
  set θ₃ := s3CubicRoot3 a
  let c₀ := shanksIntSub p.1 q.1
  let c₁ := shanksIntSub p.2 q.2
  have hsub0 : evalShanks θ₁ c₀ + evalShanks θ₁ c₁ * θ₂ = 0 := by
    dsimp [c₀, c₁]
    rw [evalShanks_shanksIntSub, evalShanks_shanksIntSub]
    unfold evalS3Split at h; linarith
  by_cases hc₁ : c₁ = (0, 0, 0)
  · have hc₁_eval : evalShanks θ₁ c₁ = 0 := by rw [hc₁]; unfold evalShanks; simp
    rw [hc₁_eval, zero_mul, add_zero] at hsub0
    have hc₀ : c₀ = (0, 0, 0) :=
      evalShanks_s3_injective ha hp1 (hsub0.trans (by unfold evalShanks; simp))
    rcases p with ⟨⟨p00, p01, p02⟩, ⟨p10, p11, p12⟩⟩
    rcases q with ⟨⟨q00, q01, q02⟩, ⟨q10, q11, q12⟩⟩
    dsimp only [c₀, c₁] at hc₀ hc₁
    unfold shanksIntSub at hc₀ hc₁
    have h00 : p00 = q00 := by have := congrArg Prod.fst hc₀; dsimp at this; omega
    have h01 : p01 = q01 := by have := congrArg (Prod.fst ∘ Prod.snd) hc₀; dsimp at this; omega
    have h02 : p02 = q02 := by have := congrArg (Prod.snd ∘ Prod.snd) hc₀; dsimp at this; omega
    have h10 : p10 = q10 := by have := congrArg Prod.fst hc₁; dsimp at this; omega
    have h11 : p11 = q11 := by have := congrArg (Prod.fst ∘ Prod.snd) hc₁; dsimp at this; omega
    have h12 : p12 = q12 := by have := congrArg (Prod.snd ∘ Prod.snd) hc₁; dsimp at this; omega
    rw [h00, h01, h02, h10, h11, h12]
  · exfalso
    let H : ℤ × ℤ × ℤ := s3IntAdd (s3IntScale 2 c₀) (s3IntScale (-1) (s3IntMul a (0, 1, 0) c₁))
    have hH_sq_1 : evalShanks θ₁ (s3IntMul a H H) =
        evalShanks θ₁ (s3IntMul a (s3IntMul a c₁ c₁) (4 * (a : ℤ) ^ 2, 0, -3)) := by
      rw [evalShanks_s3IntMul hp1, evalShanks_s3IntMul hp1, evalShanks_s3IntMul hp1]
      have hH_eval : evalShanks θ₁ H = 2 * evalShanks θ₁ c₀ - θ₁ * evalShanks θ₁ c₁ := by
        dsimp [H]; rw [evalShanks_s3IntAdd, evalShanks_s3IntScale, evalShanks_s3IntScale,
          evalShanks_s3IntMul hp1]
        unfold evalShanks; push_cast; ring
      have hdisc_eval : evalShanks θ₁ (4 * (a : ℤ) ^ 2, 0, -3) =
          4 * (a : ℝ) ^ 2 - 3 * θ₁ ^ 2 := by unfold evalShanks; push_cast; ring
      have h2θ₂ : 2 * θ₂ + θ₁ = Real.sqrt (4 * (a : ℝ) ^ 2 - 3 * θ₁ ^ 2) := by
        dsimp [θ₂, θ₁]; unfold s3CubicRoot2; ring
      have hΔ_nonneg : 0 ≤ 4 * (a : ℝ) ^ 2 - 3 * θ₁ ^ 2 := by
        have hlt := (s3CubicRoot1_spec ha).2.1
        have hpos : 0 < θ₁ := lt_of_lt_of_le (by norm_num) (s3CubicRoots_vieta_and_bounds ha).1
        nlinarith
      have hsq_rel : (2 * θ₂ + θ₁) ^ 2 = 4 * (a : ℝ) ^ 2 - 3 * θ₁ ^ 2 := by
        rw [h2θ₂, Real.sq_sqrt hΔ_nonneg]
      rw [hH_eval, hdisc_eval]
      linear_combination
        4 * (evalShanks θ₁ c₀ - (θ₁ + θ₂) * evalShanks θ₁ c₁) * hsub0 +
        (evalShanks θ₁ c₁) ^ 2 * hsq_rel
    have hH_eq : s3IntMul a H H = s3IntMul a (s3IntMul a c₁ c₁) (4 * (a : ℤ) ^ 2, 0, -3) :=
      evalShanks_s3_injective ha hp1 hH_sq_1
    have hH_sq_2 := congrArg (evalShanks θ₂) hH_eq
    have hH_sq_3 := congrArg (evalShanks θ₃) hH_eq
    rw [evalShanks_s3IntMul hp2, evalShanks_s3IntMul hp2, evalShanks_s3IntMul hp2] at hH_sq_2
    rw [evalShanks_s3IntMul hp3, evalShanks_s3IntMul hp3, evalShanks_s3IntMul hp3] at hH_sq_3
    have hd_all : ∀ x : ℝ, evalShanks x (4 * (a : ℤ) ^ 2, 0, -3) =
        4 * (a : ℝ) ^ 2 - 3 * x ^ 2 := fun x => by unfold evalShanks; push_cast; ring
    rw [hd_all] at hH_sq_2 hH_sq_3
    have hdisc_prod : (4 * (a : ℝ) ^ 2 - 3 * θ₁ ^ 2) * (4 * (a : ℝ) ^ 2 - 3 * θ₂ ^ 2) *
        (4 * (a : ℝ) ^ 2 - 3 * θ₃ ^ 2) = ((4 * a ^ 6 - 27 : ℕ) : ℝ) := by
      have ha6 : 27 ≤ 4 * a ^ 6 := by
        have : 64 ≤ a ^ 6 := by simpa using Nat.pow_le_pow_left ha 6
        omega
      rw [Nat.cast_sub ha6]; push_cast
      have he1 : θ₁ ^ 2 + θ₂ ^ 2 + θ₃ ^ 2 = 2 * (a : ℝ) ^ 2 := by
        linear_combination (θ₁ + θ₂ + θ₃) * hsum - 2 * hsym2
      have he2 : θ₁ ^ 2 * θ₂ ^ 2 + θ₂ ^ 2 * θ₃ ^ 2 + θ₃ ^ 2 * θ₁ ^ 2 = (a : ℝ) ^ 4 := by
        linear_combination (θ₁ * θ₂ + θ₂ * θ₃ + θ₃ * θ₁ - (a : ℝ) ^ 2) * hsym2 -
          2 * θ₁ * θ₂ * θ₃ * hsum
      have he3 : θ₁ ^ 2 * θ₂ ^ 2 * θ₃ ^ 2 = 1 := by
        linear_combination (θ₁ * θ₂ * θ₃ - 1) * hprod
      linear_combination
        -48 * (a : ℝ) ^ 4 * he1 + 36 * (a : ℝ) ^ 2 * he2 - 27 * he3
    have hnorm_sq_r : ((s3SixNorm a H : ℤ) : ℝ) ^ 2 =
        ((4 * a ^ 6 - 27 : ℕ) : ℝ) * ((s3SixNorm a c₁ : ℤ) : ℝ) ^ 2 := by
      rw [s3SixNorm_eq_six_mul_prod ha H, s3SixNorm_eq_six_mul_prod ha c₁, ← hdisc_prod]
      have h1_sq : (evalShanks θ₁ H) ^ 2 = (evalShanks θ₁ c₁) ^ 2 * (4 * (a : ℝ) ^ 2 - 3 * θ₁ ^ 2) := by
        have h1 := hH_sq_1
        rw [evalShanks_s3IntMul hp1, evalShanks_s3IntMul hp1, evalShanks_s3IntMul hp1, hd_all] at h1
        calc (evalShanks θ₁ H) ^ 2 = evalShanks θ₁ H * evalShanks θ₁ H := sq _
          _ = (evalShanks θ₁ c₁) ^ 2 * (4 * (a : ℝ) ^ 2 - 3 * θ₁ ^ 2) := by rw [h1]; ring
      calc (6 * evalShanks θ₁ H * evalShanks θ₂ H * evalShanks θ₃ H) ^ 2
          = 36 * (evalShanks θ₁ H) ^ 2 * (evalShanks θ₂ H * evalShanks θ₂ H) *
              (evalShanks θ₃ H * evalShanks θ₃ H) := by ring
        _ = ((4 * (a : ℝ) ^ 2 - 3 * θ₁ ^ 2) * (4 * (a : ℝ) ^ 2 - 3 * θ₂ ^ 2) *
              (4 * (a : ℝ) ^ 2 - 3 * θ₃ ^ 2)) *
              (6 * evalShanks θ₁ c₁ * evalShanks θ₂ c₁ * evalShanks θ₃ c₁) ^ 2 := by
            rw [h1_sq, hH_sq_2, hH_sq_3]; ring
    have hnorm_sq_q : ((s3SixNorm a H : ℤ) : ℚ) ^ 2 =
        ((4 * a ^ 6 - 27 : ℕ) : ℚ) * ((s3SixNorm a c₁ : ℤ) : ℚ) ^ 2 := by
      have hr : ((((s3SixNorm a H : ℤ) : ℚ) ^ 2 : ℚ) : ℝ) =
          ((((4 * a ^ 6 - 27 : ℕ) : ℚ) * ((s3SixNorm a c₁ : ℤ) : ℚ) ^ 2 : ℚ) : ℝ) := by
        push_cast; exact hnorm_sq_r
      exact_mod_cast hr
    have hc₁_norm_ne : ((s3SixNorm a c₁ : ℤ) : ℚ) ≠ 0 := by
      intro h0
      have hr0 : (s3SixNorm a c₁ : ℝ) = 0 := by exact_mod_cast h0
      rw [s3SixNorm_eq_six_mul_prod ha c₁] at hr0
      have hne1 : evalShanks θ₁ c₁ ≠ 0 := fun h1 =>
        hc₁ (evalShanks_s3_injective ha hp1 (h1.trans (by unfold evalShanks; simp)))
      have hne2 : evalShanks θ₂ c₁ ≠ 0 := fun h2 =>
        hc₁ (evalShanks_s3_injective ha hp2 (h2.trans (by unfold evalShanks; simp)))
      have hne3 : evalShanks θ₃ c₁ ≠ 0 := fun h3 =>
        hc₁ (evalShanks_s3_injective ha hp3 (h3.trans (by unfold evalShanks; simp)))
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hne1) hne2) hne3 hr0
    exact rat_sq_ne_nat_of_not_isSquare (not_isSquare_s3_cubic_disc ha) hc₁_norm_ne hnorm_sq_q

/-- Logarithmic slopes `u_log = 2(log(-θ₃) - log θ₂)` and `v_log = 2(log(a - θ₃) - log(a - θ₂))`
for rank-2 positive-signature unit balancing in non-Galois `S_3` cubic fields `ℚ(θ_a)` (`a ≥ 2`). -/
noncomputable def s3LogU (a : ℕ) : ℝ :=
  2 * (Real.log (-s3CubicRoot3 a) - Real.log (s3CubicRoot2 a))

noncomputable def s3LogV (a : ℕ) : ℝ :=
  2 * (Real.log ((a : ℝ) - s3CubicRoot3 a) - Real.log ((a : ℝ) - s3CubicRoot2 a))

private lemma s3_log_inj_on_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : Real.log x = Real.log y) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exfalso; exact absurd h (ne_of_lt (Real.log_lt_log hx hlt))
  · exact heq
  · exfalso; exact absurd h (ne_of_gt (Real.log_lt_log hy hgt))

theorem s3LogUV_pos_and_indep {a : ℕ} (ha : 2 ≤ a) :
    0 < s3LogU a ∧ 0 < s3LogV a ∧
      (∀ P Q : ℕ, 1 ≤ P → (P : ℝ) * s3LogU a ≠ (Q : ℝ) * s3LogV a) := by
  have hp1 := (s3CubicRoot1_spec ha).2.2
  obtain ⟨h1_ge, _, ha1_pos, ha1_lt, h2_pos, h2_lt, h3_lt, hp2, hp3, hsum, hsym2, _⟩ :=
    s3CubicRoots_vieta_and_bounds ha
  set θ₁ := s3CubicRoot1 a
  set θ₂ := s3CubicRoot2 a
  set θ₃ := s3CubicRoot3 a
  have hu_pos : 0 < s3LogU a := by
    unfold s3LogU
    have : Real.log θ₂ < Real.log (-θ₃) := Real.log_lt_log h2_pos (by linarith)
    linarith
  have hv_pos : 0 < s3LogV a := by
    unfold s3LogV
    have : Real.log ((a : ℝ) - θ₂) < Real.log ((a : ℝ) - θ₃) :=
      Real.log_lt_log (by linarith) (by linarith)
    linarith
  refine ⟨hu_pos, hv_pos, ?_⟩
  intro P Q hP heq
  have hQ1 : 1 ≤ Q := by
    by_contra hQ0
    have hQ_eq0 : Q = 0 := by omega
    rw [hQ_eq0, Nat.cast_zero, zero_mul] at heq
    have : (0 : ℝ) < (P : ℝ) * s3LogU a :=
      mul_pos (by exact_mod_cast (by omega : 0 < P)) hu_pos
    linarith
  have hlog_eq : Real.log ((-θ₃) ^ P * ((a : ℝ) - θ₂) ^ Q) =
      Real.log (θ₂ ^ P * ((a : ℝ) - θ₃) ^ Q) := by
    have h3_pos : 0 < -θ₃ := by linarith
    have ha2_pos : 0 < (a : ℝ) - θ₂ := by linarith
    have ha3_pos : 0 < (a : ℝ) - θ₃ := by linarith
    rw [Real.log_mul (ne_of_gt (pow_pos h3_pos P)) (ne_of_gt (pow_pos ha2_pos Q)),
      Real.log_mul (ne_of_gt (pow_pos h2_pos P)) (ne_of_gt (pow_pos ha3_pos Q)),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    unfold s3LogU s3LogV at heq
    linarith
  have hpow_eq : (-θ₃) ^ P * ((a : ℝ) - θ₂) ^ Q = θ₂ ^ P * ((a : ℝ) - θ₃) ^ Q :=
    s3_log_inj_on_pos
      (mul_pos (pow_pos (by linarith) P) (pow_pos (by linarith) Q))
      (mul_pos (pow_pos h2_pos P) (pow_pos (by linarith) Q))
      hlog_eq
  have hy12 : θ₂ ^ 2 + θ₁ * θ₂ + (θ₁ ^ 2 - (a : ℝ) ^ 2) = 0 := by
    linear_combination (θ₁ + θ₂) * hsum - hsym2
  have hy31 : θ₁ ^ 2 + θ₃ * θ₁ + (θ₃ ^ 2 - (a : ℝ) ^ 2) = 0 := by
    linear_combination (θ₃ + θ₁) * hsum - hsym2
  let lhs_el : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) :=
    s3SplitMul a (s3SplitPow a ((0, 1, 0), (1, 0, 0)) P)
      (s3SplitPow a (((a : ℤ), 0, 0), (-1, 0, 0)) Q)
  let rhs_el : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) :=
    s3SplitMul a (s3SplitPow a ((0, 0, 0), (1, 0, 0)) P)
      (s3SplitPow a (((a : ℤ), 1, 0), (1, 0, 0)) Q)
  have hlhs_12 : evalS3Split θ₁ θ₂ lhs_el = (-θ₃) ^ P * ((a : ℝ) - θ₂) ^ Q := by
    dsimp [lhs_el]
    rw [evalS3Split_mul hp1 hy12, evalS3Split_pow hp1 hy12, evalS3Split_pow hp1 hy12]
    have h1 : evalS3Split θ₁ θ₂ ((0, 1, 0), (1, 0, 0)) = -θ₃ := by
      unfold evalS3Split evalShanks; push_cast; linear_combination hsum
    have h2 : evalS3Split θ₁ θ₂ (((a : ℤ), 0, 0), (-1, 0, 0)) = (a : ℝ) - θ₂ := by
      unfold evalS3Split evalShanks; push_cast; ring
    rw [h1, h2]
  have hrhs_12 : evalS3Split θ₁ θ₂ rhs_el = θ₂ ^ P * ((a : ℝ) - θ₃) ^ Q := by
    dsimp [rhs_el]
    rw [evalS3Split_mul hp1 hy12, evalS3Split_pow hp1 hy12, evalS3Split_pow hp1 hy12]
    have h1 : evalS3Split θ₁ θ₂ ((0, 0, 0), (1, 0, 0)) = θ₂ := by
      unfold evalS3Split evalShanks; push_cast; ring
    have h2 : evalS3Split θ₁ θ₂ (((a : ℤ), 1, 0), (1, 0, 0)) = (a : ℝ) - θ₃ := by
      unfold evalS3Split evalShanks; push_cast; linear_combination hsum
    rw [h1, h2]
  have hel_eq : lhs_el = rhs_el :=
    evalS3Split_injective ha (hlhs_12.trans (hpow_eq.trans hrhs_12.symm))
  have h31 := congrArg (evalS3Split θ₃ θ₁) hel_eq
  dsimp [lhs_el, rhs_el] at h31
  rw [evalS3Split_mul hp3 hy31, evalS3Split_pow hp3 hy31, evalS3Split_pow hp3 hy31,
    evalS3Split_mul hp3 hy31, evalS3Split_pow hp3 hy31, evalS3Split_pow hp3 hy31] at h31
  have hb1 : evalS3Split θ₃ θ₁ ((0, 1, 0), (1, 0, 0)) = -θ₂ := by
    unfold evalS3Split evalShanks; push_cast; linear_combination hsum
  have hb2 : evalS3Split θ₃ θ₁ (((a : ℤ), 0, 0), (-1, 0, 0)) = (a : ℝ) - θ₁ := by
    unfold evalS3Split evalShanks; push_cast; ring
  have hb3 : evalS3Split θ₃ θ₁ ((0, 0, 0), (1, 0, 0)) = θ₁ := by
    unfold evalS3Split evalShanks; push_cast; ring
  have hb4 : evalS3Split θ₃ θ₁ (((a : ℤ), 1, 0), (1, 0, 0)) = (a : ℝ) - θ₂ := by
    unfold evalS3Split evalShanks; push_cast; linear_combination hsum
  rw [hb1, hb2, hb3, hb4] at h31
  have habs31 := congrArg abs h31
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_pow,
    abs_neg, abs_of_pos h2_pos, abs_of_pos ha1_pos,
    abs_of_pos (by linarith : 0 < θ₁), abs_of_pos (by linarith : 0 < (a : ℝ) - θ₂)] at habs31
  have hlt1 : θ₂ ^ P < θ₁ ^ P := pow_lt_pow_left₀ (by linarith) h2_pos.le (by omega)
  have hlt2 : ((a : ℝ) - θ₁) ^ Q < ((a : ℝ) - θ₂) ^ Q :=
    pow_lt_pow_left₀ (by linarith) ha1_pos.le (by omega)
  have hprod_lt : θ₂ ^ P * ((a : ℝ) - θ₁) ^ Q < θ₁ ^ P * ((a : ℝ) - θ₂) ^ Q :=
    mul_lt_mul'' hlt1 hlt2 (pow_nonneg h2_pos.le P) (pow_nonneg ha1_pos.le Q)
  linarith

/-- Rank-2 positive-signature unit `(θ²)^P · ((a θ + θ²)²)^Q ∈ ℤ[θ_a]×` in non-Galois `S_3`
cubic fields `X³ - a² X + 1 = 0` (`a ≥ 2`), where `a θ + θ² = 1 / (a - θ)`. -/
def s3PosUnit (a P Q : ℕ) : ℤ × ℤ × ℤ :=
  let η_sq := s3IntMul a (0, 1, 0) (0, 1, 0)
  let ω := (0, (a : ℤ), 1)
  let ω_sq := s3IntMul a ω ω
  s3IntMul a (s3IntPow a η_sq P) (s3IntPow a ω_sq Q)

private lemma evalShanks_s3Omega {a : ℕ} {x : ℝ}
    (hx : s3CubicPoly a x = 0) (hne : (a : ℝ) - x ≠ 0) :
    evalShanks x (0, (a : ℤ), 1) = 1 / ((a : ℝ) - x) := by
  rw [eq_div_iff hne]
  unfold evalShanks s3CubicPoly at *
  push_cast
  linear_combination -hx

theorem s3PosUnit_conjugates {a : ℕ} (ha : 2 ≤ a) (P Q : ℕ) :
    let ε := s3PosUnit a P Q
    let θ₁ := s3CubicRoot1 a
    let θ₂ := s3CubicRoot2 a
    let θ₃ := s3CubicRoot3 a
    evalShanks θ₁ ε = (θ₁ ^ 2) ^ P * ((1 / ((a : ℝ) - θ₁)) ^ 2) ^ Q ∧
      evalShanks θ₂ ε = (θ₂ ^ 2) ^ P * ((1 / ((a : ℝ) - θ₂)) ^ 2) ^ Q ∧
      evalShanks θ₃ ε = (θ₃ ^ 2) ^ P * ((1 / ((a : ℝ) - θ₃)) ^ 2) ^ Q ∧
      0 < evalShanks θ₁ ε ∧ 0 < evalShanks θ₂ ε ∧ 0 < evalShanks θ₃ ε ∧
      evalShanks θ₁ ε * evalShanks θ₂ ε * evalShanks θ₃ ε = 1 := by
  have hp1 := (s3CubicRoot1_spec ha).2.2
  obtain ⟨h1_ge, _, ha1_pos, _, h2_pos, h2_lt, h3_lt, hp2, hp3, hsum, hsym2, hprod⟩ :=
    s3CubicRoots_vieta_and_bounds ha
  set θ₁ := s3CubicRoot1 a
  set θ₂ := s3CubicRoot2 a
  set θ₃ := s3CubicRoot3 a
  have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha2_pos : 0 < (a : ℝ) - θ₂ := by linarith
  have ha3_pos : 0 < (a : ℝ) - θ₃ := by linarith
  have hη : ∀ x : ℝ, evalShanks x (0, 1, 0) = x := fun x => by unfold evalShanks; simp
  have he1 : evalShanks θ₁ (s3PosUnit a P Q) =
      (θ₁ ^ 2) ^ P * ((1 / ((a : ℝ) - θ₁)) ^ 2) ^ Q := by
    unfold s3PosUnit
    rw [evalShanks_s3IntMul hp1, evalShanks_s3IntPow hp1, evalShanks_s3IntPow hp1,
      evalShanks_s3IntMul hp1, evalShanks_s3IntMul hp1, hη,
      evalShanks_s3Omega hp1 (ne_of_gt ha1_pos)]
    ring
  have he2 : evalShanks θ₂ (s3PosUnit a P Q) =
      (θ₂ ^ 2) ^ P * ((1 / ((a : ℝ) - θ₂)) ^ 2) ^ Q := by
    unfold s3PosUnit
    rw [evalShanks_s3IntMul hp2, evalShanks_s3IntPow hp2, evalShanks_s3IntPow hp2,
      evalShanks_s3IntMul hp2, evalShanks_s3IntMul hp2, hη,
      evalShanks_s3Omega hp2 (ne_of_gt ha2_pos)]
    ring
  have he3 : evalShanks θ₃ (s3PosUnit a P Q) =
      (θ₃ ^ 2) ^ P * ((1 / ((a : ℝ) - θ₃)) ^ 2) ^ Q := by
    unfold s3PosUnit
    rw [evalShanks_s3IntMul hp3, evalShanks_s3IntPow hp3, evalShanks_s3IntPow hp3,
      evalShanks_s3IntMul hp3, evalShanks_s3IntMul hp3, hη,
      evalShanks_s3Omega hp3 (ne_of_gt ha3_pos)]
    ring
  have hpos1 : 0 < (θ₁ ^ 2) ^ P * ((1 / ((a : ℝ) - θ₁)) ^ 2) ^ Q :=
    mul_pos (pow_pos (sq_pos_of_pos (by linarith)) P)
      (pow_pos (sq_pos_of_pos (div_pos zero_lt_one ha1_pos)) Q)
  have hpos2 : 0 < (θ₂ ^ 2) ^ P * ((1 / ((a : ℝ) - θ₂)) ^ 2) ^ Q :=
    mul_pos (pow_pos (sq_pos_of_pos h2_pos) P)
      (pow_pos (sq_pos_of_pos (div_pos zero_lt_one ha2_pos)) Q)
  have hpos3 : 0 < (θ₃ ^ 2) ^ P * ((1 / ((a : ℝ) - θ₃)) ^ 2) ^ Q :=
    mul_pos (pow_pos (sq_pos_of_ne_zero (by linarith)) P)
      (pow_pos (sq_pos_of_pos (div_pos zero_lt_one ha3_pos)) Q)
  have ha_prod : ((a : ℝ) - θ₁) * ((a : ℝ) - θ₂) * ((a : ℝ) - θ₃) = 1 := by
    linear_combination -(a : ℝ) ^ 2 * hsum + (a : ℝ) * hsym2 - hprod
  dsimp only
  refine ⟨he1, he2, he3, he1.symm ▸ hpos1, he2.symm ▸ hpos2, he3.symm ▸ hpos3, ?_⟩
  rw [he1, he2, he3]
  have hω_prod : (1 / ((a : ℝ) - θ₁)) * (1 / ((a : ℝ) - θ₂)) * (1 / ((a : ℝ) - θ₃)) = 1 := by
    field_simp [ne_of_gt ha1_pos, ne_of_gt ha2_pos, ne_of_gt ha3_pos]
    exact ha_prod.symm
  calc (θ₁ ^ 2) ^ P * ((1 / ((a : ℝ) - θ₁)) ^ 2) ^ Q *
        ((θ₂ ^ 2) ^ P * ((1 / ((a : ℝ) - θ₂)) ^ 2) ^ Q) *
        ((θ₃ ^ 2) ^ P * ((1 / ((a : ℝ) - θ₃)) ^ 2) ^ Q)
      = ((θ₁ * θ₂ * θ₃) ^ 2) ^ P *
          (((1 / ((a : ℝ) - θ₁)) * (1 / ((a : ℝ) - θ₂)) * (1 / ((a : ℝ) - θ₃))) ^ 2) ^ Q := by
          ring
    _ = 1 := by rw [hprod, hω_prod]; norm_num

private lemma s3_bernoulli_pow_ge (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : (1 + (k : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ k * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (k : ℝ) * δ ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg δ)
    linarith

theorem s3PosUnit_log_and_bounds {a : ℕ} (ha : 2 ≤ a) (P Q : ℕ) :
    let ε := s3PosUnit a P Q
    let θ₁ := s3CubicRoot1 a
    (((θ₁ ^ 2) ^ P) ≤ evalShanks θ₁ ε) ∧
      Real.log (evalShanks θ₁ ε) =
        2 * (P : ℝ) * Real.log θ₁ +
          2 * (Q : ℝ) * (-Real.log ((a : ℝ) - θ₁)) ∧
      Real.log (evalShanks (s3CubicRoot2 a) ε / evalShanks (s3CubicRoot3 a) ε) =
        (Q : ℝ) * s3LogV a - (P : ℝ) * s3LogU a := by
  obtain ⟨h1_ge, _, ha1_pos, ha1_lt, h2_pos, h2_lt, h3_lt, _, _, _, _, _⟩ :=
    s3CubicRoots_vieta_and_bounds ha
  obtain ⟨he1, he2, he3, _, hpos2, hpos3, _⟩ := s3PosUnit_conjugates ha P Q
  have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hθ1_pos : 0 < s3CubicRoot1 a := by linarith
  have ha2_pos : 0 < (a : ℝ) - s3CubicRoot2 a := by linarith
  have ha3_pos : 0 < (a : ℝ) - s3CubicRoot3 a := by linarith
  have h3_neg_pos : 0 < -s3CubicRoot3 a := by linarith
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [he1]
    have hinv_ge1 : 1 ≤ (1 / ((a : ℝ) - s3CubicRoot1 a)) ^ 2 := by
      have hdiv : 1 ≤ 1 / ((a : ℝ) - s3CubicRoot1 a) :=
        (one_le_div ha1_pos).mpr (by linarith)
      nlinarith
    exact le_mul_of_one_le_right (pow_nonneg (sq_nonneg _) P) (one_le_pow₀ hinv_ge1)
  · rw [he1, Real.log_mul (ne_of_gt (pow_pos (sq_pos_of_pos hθ1_pos) P))
      (ne_of_gt (pow_pos (sq_pos_of_pos (div_pos zero_lt_one ha1_pos)) Q)),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_div one_ne_zero (ne_of_gt ha1_pos), Real.log_one]
    push_cast; ring
  · have h3_sq : (s3CubicRoot3 a) ^ 2 = (-s3CubicRoot3 a) ^ 2 := by ring
    rw [Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos3), he2, he3, h3_sq,
      Real.log_mul (ne_of_gt (pow_pos (sq_pos_of_pos h2_pos) P))
        (ne_of_gt (pow_pos (sq_pos_of_pos (div_pos zero_lt_one ha2_pos)) Q)),
      Real.log_mul (ne_of_gt (pow_pos (sq_pos_of_pos h3_neg_pos) P))
        (ne_of_gt (pow_pos (sq_pos_of_pos (div_pos zero_lt_one ha3_pos)) Q)),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_div one_ne_zero (ne_of_gt ha2_pos),
      Real.log_div one_ne_zero (ne_of_gt ha3_pos), Real.log_one]
    unfold s3LogU s3LogV
    push_cast; ring

theorem s3PosUnit_balanced_decay {a : ℕ} (ha : 2 ≤ a) {P Q H : ℕ}
    (hH : 1 ≤ H) (hvH : s3LogV a / (H : ℝ) ≤ 1 / 4)
    (hdiff : |(Q : ℝ) * s3LogV a - (P : ℝ) * s3LogU a| < s3LogV a / (H : ℝ)) :
    let ε := s3PosUnit a P Q
    let ε₁ := evalShanks (s3CubicRoot1 a) ε
    let ε₂ := evalShanks (s3CubicRoot2 a) ε
    let ε₃ := evalShanks (s3CubicRoot3 a) ε
    ε₃ ≤ 2 / Real.sqrt ε₁ ∧
      ε₂ ≤ 3 / Real.sqrt ε₁ ∧
      |ε₂ - ε₃| ≤ (4 * s3LogV a) / (Real.sqrt ε₁ * (H : ℝ)) := by
  obtain ⟨_, _, _, hpos1, hpos2, hpos3, hprod⟩ := s3PosUnit_conjugates ha P Q
  obtain ⟨_, _, hlog_ratio⟩ := s3PosUnit_log_and_bounds ha P Q
  set ε₁ := evalShanks (s3CubicRoot1 a) (s3PosUnit a P Q)
  set ε₂ := evalShanks (s3CubicRoot2 a) (s3PosUnit a P Q)
  set ε₃ := evalShanks (s3CubicRoot3 a) (s3PosUnit a P Q)
  let δ : ℝ := s3LogV a / (H : ℝ)
  have hlog_le : |Real.log (ε₂ / ε₃)| ≤ δ := by rw [hlog_ratio]; exact le_of_lt hdiff
  have hrat_sub : |ε₂ / ε₃ - 1| ≤ 2 * δ :=
    abs_sub_one_le_two_mul_of_abs_log_le (div_pos hpos2 hpos3) (by dsimp [δ]; linarith) hlog_le
  have hrat_bounds : -2 * δ ≤ ε₂ / ε₃ - 1 ∧ ε₂ / ε₃ - 1 ≤ 2 * δ := by
    have h := abs_le.mp hrat_sub; exact ⟨by linarith, h.2⟩
  have hrat_lo : 1 / 2 ≤ ε₂ / ε₃ := by dsimp [δ] at hrat_bounds; linarith
  have hrat_hi : ε₂ / ε₃ ≤ 3 / 2 := by dsimp [δ] at hrat_bounds; linarith
  have hε₂_lo : (1 / 2) * ε₃ ≤ ε₂ := by
    have := mul_le_mul_of_nonneg_right hrat_lo (le_of_lt hpos3)
    rwa [div_mul_cancel₀ _ (ne_of_gt hpos3)] at this
  have hε₂_hi : ε₂ ≤ (3 / 2) * ε₃ := by
    have := mul_le_mul_of_nonneg_right hrat_hi (le_of_lt hpos3)
    rwa [div_mul_cancel₀ _ (ne_of_gt hpos3)] at this
  have hsqrt_pos : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hpos1
  have hε₃_bound : ε₃ ≤ 2 / Real.sqrt ε₁ := by
    have hprod_lo : (1 / 2) * ε₁ * ε₃ ^ 2 ≤ 1 := by
      have hmul : ε₁ * ((1 / 2) * ε₃) * ε₃ ≤ ε₁ * ε₂ * ε₃ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hε₂_lo (le_of_lt hpos1)) (le_of_lt hpos3)
      nlinarith
    have hsq_le : ε₃ ^ 2 ≤ (2 / Real.sqrt ε₁) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hpos1), le_div_iff₀ hpos1]
      nlinarith
    exact (abs_le_of_sq_le_sq' hsq_le (le_of_lt (div_pos two_pos hsqrt_pos))).2
  have hε₂_bound : ε₂ ≤ 3 / Real.sqrt ε₁ := by
    calc ε₂ ≤ (3 / 2) * ε₃ := hε₂_hi
      _ ≤ (3 / 2) * (2 / Real.sqrt ε₁) := mul_le_mul_of_nonneg_left hε₃_bound (by norm_num)
      _ = 3 / Real.sqrt ε₁ := by ring
  have hdiff_bound : |ε₂ - ε₃| ≤ (4 * s3LogV a) / (Real.sqrt ε₁ * (H : ℝ)) := by
    have hid : |ε₂ - ε₃| = ε₃ * |ε₂ / ε₃ - 1| := by
      calc |ε₂ - ε₃| = |(ε₂ / ε₃ - 1) * ε₃| := by congr 1; field_simp [ne_of_gt hpos3]
        _ = |ε₂ / ε₃ - 1| * |ε₃| := abs_mul _ _
        _ = ε₃ * |ε₂ / ε₃ - 1| := by rw [abs_of_pos hpos3, mul_comm]
    rw [hid]
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    calc ε₃ * |ε₂ / ε₃ - 1|
        ≤ (2 / Real.sqrt ε₁) * (2 * δ) :=
          mul_le_mul hε₃_bound hrat_sub (abs_nonneg _) (div_pos two_pos hsqrt_pos).le
      _ = (4 * s3LogV a) / (Real.sqrt ε₁ * (H : ℝ)) := by
          dsimp [δ]; field_simp [ne_of_gt hsqrt_pos, ne_of_gt hH_pos]; ring
  exact ⟨hε₃_bound, hε₂_bound, hdiff_bound⟩

theorem s3_trace_primal_error_identities {a : ℕ} (ha : 2 ≤ a)
    {D : ℕ} (hD : 1 ≤ D) (A B ε ν : ℤ × ℤ × ℤ)
    (hν_cancel : evalShanks (s3CubicRoot2 a) ν *
        (evalShanks (s3CubicRoot1 a) A - evalShanks (s3CubicRoot2 a) A) +
      evalShanks (s3CubicRoot3 a) ν *
        (evalShanks (s3CubicRoot1 a) A - evalShanks (s3CubicRoot3 a) A) = 0) :
    let q_Z : ℤ := (D : ℤ) * s3Trace a (s3IntMul a ν ε)
    let p₁ : ℤ := s3Trace a (s3IntMul a (s3IntMul a ν ε) A)
    let p₂ : ℤ := s3Trace a (s3IntMul a (s3IntMul a ν ε) B)
    let θ₁ := s3CubicRoot1 a
    let θ₂ := s3CubicRoot2 a
    let θ₃ := s3CubicRoot3 a
    (q_Z : ℝ) = (D : ℝ) *
        (evalShanks θ₁ ν * evalShanks θ₁ ε + evalShanks θ₂ ν * evalShanks θ₂ ε +
          evalShanks θ₃ ν * evalShanks θ₃ ε) ∧
      (q_Z : ℝ) * (evalShanks θ₁ A / (D : ℝ)) - (p₁ : ℝ) =
        evalShanks θ₂ ν * (evalShanks θ₁ A - evalShanks θ₂ A) *
          (evalShanks θ₂ ε - evalShanks θ₃ ε) ∧
      (q_Z : ℝ) * (evalShanks θ₁ B / (D : ℝ)) - (p₂ : ℝ) =
        evalShanks θ₂ ν * (evalShanks θ₁ B - evalShanks θ₂ B) * evalShanks θ₂ ε +
          evalShanks θ₃ ν * (evalShanks θ₁ B - evalShanks θ₃ B) * evalShanks θ₃ ε := by
  have hp1 := (s3CubicRoot1_spec ha).2.2
  obtain ⟨_, _, _, _, _, _, _, hp2, hp3, _, _, _⟩ := s3CubicRoots_vieta_and_bounds ha
  have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  dsimp only
  have hq : (((D : ℤ) * s3Trace a (s3IntMul a ν ε) : ℤ) : ℝ) =
      (D : ℝ) * (evalShanks (s3CubicRoot1 a) ν * evalShanks (s3CubicRoot1 a) ε +
        evalShanks (s3CubicRoot2 a) ν * evalShanks (s3CubicRoot2 a) ε +
        evalShanks (s3CubicRoot3 a) ν * evalShanks (s3CubicRoot3 a) ε) := by
    rw [Int.cast_mul, Int.cast_natCast, s3Trace_eq_sum_conjugates ha,
      evalShanks_s3IntMul hp1, evalShanks_s3IntMul hp2, evalShanks_s3IntMul hp3]
  refine ⟨hq, ?_, ?_⟩
  · rw [hq, s3Trace_eq_sum_conjugates ha,
      evalShanks_s3IntMul hp1, evalShanks_s3IntMul hp2, evalShanks_s3IntMul hp3,
      evalShanks_s3IntMul hp1, evalShanks_s3IntMul hp2, evalShanks_s3IntMul hp3]
    field_simp [hD_ne]
    linear_combination (evalShanks (s3CubicRoot3 a) ε) * hν_cancel
  · rw [hq, s3Trace_eq_sum_conjugates ha,
      evalShanks_s3IntMul hp1, evalShanks_s3IntMul hp2, evalShanks_s3IntMul hp3,
      evalShanks_s3IntMul hp1, evalShanks_s3IntMul hp2, evalShanks_s3IntMul hp3]
    field_simp [hD_ne]
    ring

private lemma s3_peck_product_cancel_bound {D_r ν₁ ε₁ H_r K_tot q_r d_α d_β C_α C_β : ℝ}
    (hD : 0 < D_r) (hν₁ : 0 < ν₁) (hε₁ : 0 < ε₁) (hH : 0 < H_r)
    (hq_le : q_r ≤ 2 * D_r * ν₁ * ε₁)
    (hlog_pos : 0 < Real.log q_r) (hlog_le : Real.log q_r ≤ K_tot * H_r)
    (hdα0 : 0 ≤ d_α) (hCα0 : 0 ≤ C_α) (hdα : d_α ≤ C_α / (Real.sqrt ε₁ * H_r))
    (hdβ0 : 0 ≤ d_β) (hCβ0 : 0 ≤ C_β) (hdβ : d_β ≤ C_β / Real.sqrt ε₁) :
    q_r * d_α * d_β ≤ (2 * D_r * ν₁ * C_α * C_β * K_tot + 1) / Real.log q_r := by
  have hsqrt_pos : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hε₁
  have hprod1 : q_r * d_α ≤ (2 * D_r * ν₁ * ε₁) * (C_α / (Real.sqrt ε₁ * H_r)) :=
    mul_le_mul hq_le hdα hdα0 (by positivity)
  have hprod2 : q_r * d_α * d_β ≤
      ((2 * D_r * ν₁ * ε₁) * (C_α / (Real.sqrt ε₁ * H_r))) * (C_β / Real.sqrt ε₁) :=
    mul_le_mul hprod1 hdβ hdβ0 (by positivity)
  have hcancel : ((2 * D_r * ν₁ * ε₁) * (C_α / (Real.sqrt ε₁ * H_r))) * (C_β / Real.sqrt ε₁) =
      (2 * D_r * ν₁ * C_α * C_β) / H_r := by
    field_simp [ne_of_gt hsqrt_pos, ne_of_gt hH]
    rw [Real.sq_sqrt (le_of_lt hε₁)]
    ring
  rw [hcancel] at hprod2
  have hH_inv : 1 / H_r ≤ K_tot / Real.log q_r := by
    rw [div_le_div_iff₀ hH hlog_pos]; linarith
  have hC0 : 0 ≤ 2 * D_r * ν₁ * C_α * C_β := by positivity
  calc q_r * d_α * d_β
      ≤ (2 * D_r * ν₁ * C_α * C_β) / H_r := hprod2
    _ = (2 * D_r * ν₁ * C_α * C_β) * (1 / H_r) := div_eq_mul_one_div _ _
    _ ≤ (2 * D_r * ν₁ * C_α * C_β) * (K_tot / Real.log q_r) :=
        mul_le_mul_of_nonneg_left hH_inv hC0
    _ = (2 * D_r * ν₁ * C_α * C_β * K_tot) / Real.log q_r := by ring
    _ ≤ (2 * D_r * ν₁ * C_α * C_β * K_tot + 1) / Real.log q_r :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog_pos)

private lemma s3_log_q_upper_bound {u v P_r Q_r H_r L1 Ldiff C_lead ε₁ q_r : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hH1 : 1 ≤ H_r) (hPH : P_r ≤ H_r)
    (hQv : Q_r * v ≤ P_r * u + v) (hL1 : 0 < L1) (hLd : 0 < Ldiff)
    (hC_pos : 0 < C_lead) (hε_pos : 0 < ε₁) (hq_pos : 0 < q_r)
    (hq_hi : q_r ≤ C_lead * ε₁)
    (hlog_ε : Real.log ε₁ = 2 * P_r * L1 + 2 * Q_r * Ldiff) :
    Real.log q_r ≤
      (max 0 (Real.log C_lead) + (2 * L1 + 2 * ((u + v) / v) * Ldiff) + 1) * H_r := by
  have hPH_u : P_r * u + v ≤ (u + v) * H_r := by nlinarith
  have hQ_le : Q_r ≤ ((u + v) / v) * H_r := by
    rw [← mul_le_mul_iff_left₀ hv]
    have heq : ((u + v) / v * H_r) * v = (u + v) * H_r := by field_simp [ne_of_gt hv]
    rw [heq]; exact hQv.trans hPH_u
  have hlog_ε_le : Real.log ε₁ ≤ (2 * L1 + 2 * ((u + v) / v) * Ldiff) * H_r := by
    rw [hlog_ε]
    have h1 : 2 * P_r * L1 ≤ 2 * H_r * L1 := by nlinarith
    have h2 : 2 * Q_r * Ldiff ≤ 2 * (((u + v) / v) * H_r) * Ldiff := by nlinarith
    linarith
  have hlog_q : Real.log q_r ≤ Real.log C_lead + Real.log ε₁ := by
    calc Real.log q_r ≤ Real.log (C_lead * ε₁) := Real.log_le_log hq_pos hq_hi
      _ = Real.log C_lead + Real.log ε₁ := Real.log_mul (ne_of_gt hC_pos) (ne_of_gt hε_pos)
  have hmax1 : Real.log C_lead ≤ max 0 (Real.log C_lead) := le_max_right _ _
  have hmax0 : 0 ≤ max (0 : ℝ) (Real.log C_lead) := le_max_left _ _
  have hmax_H : max (0 : ℝ) (Real.log C_lead) ≤ max 0 (Real.log C_lead) * H_r :=
    le_mul_of_one_le_right hmax0 hH1
  linarith

private lemma peck_scale_step_s3 {a : ℕ} (ha : 2 ≤ a)
    {D : ℕ} (hD : 1 ≤ D) (A B ν : ℤ × ℤ × ℤ)
    (hν₁_pos : 0 < evalShanks (s3CubicRoot1 a) ν)
    (hν_cancel : evalShanks (s3CubicRoot2 a) ν *
        (evalShanks (s3CubicRoot1 a) A - evalShanks (s3CubicRoot2 a) A) +
      evalShanks (s3CubicRoot3 a) ν *
        (evalShanks (s3CubicRoot1 a) A - evalShanks (s3CubicRoot3 a) A) = 0)
    (N : ℕ) :
    let θ₁ := s3CubicRoot1 a
    let A₁ := evalShanks θ₁ A
    let A₂ := evalShanks (s3CubicRoot2 a) A
    let B₁ := evalShanks θ₁ B
    let B₂ := evalShanks (s3CubicRoot2 a) B
    let B₃ := evalShanks (s3CubicRoot3 a) B
    let ν₁ := evalShanks θ₁ ν
    let ν₂ := evalShanks (s3CubicRoot2 a) ν
    let ν₃ := evalShanks (s3CubicRoot3 a) ν
    let K_log : ℝ := 2 * Real.log θ₁ +
      2 * ((s3LogU a + s3LogV a) / s3LogV a) * (-Real.log ((a : ℝ) - θ₁))
    let K_tot : ℝ := max 0 (Real.log (2 * (D : ℝ) * ν₁)) + K_log + 1
    let C_α : ℝ := |ν₂ * (A₁ - A₂)| * (4 * s3LogV a)
    let C_β : ℝ := (|ν₂ * (B₁ - B₂)| + |ν₃ * (B₁ - B₃)|) * 3
    let C : ℝ := 2 * (D : ℝ) * ν₁ * C_α * C_β * K_tot + 1
    ∃ q : ℕ, max N 2 ≤ q ∧
      (q : ℝ) * nearestIntDist ((q : ℝ) * (A₁ / (D : ℝ))) *
        nearestIntDist ((q : ℝ) * (B₁ / (D : ℝ))) ≤ C / Real.log (q : ℝ) := by
  obtain ⟨h1_ge, _, ha1_pos, ha1_lt, _, _, _, _, _, _, _, _⟩ :=
    s3CubicRoots_vieta_and_bounds ha
  have h1 : 1 < s3CubicRoot1 a := by linarith
  have hLdiff_pos : 0 < -Real.log ((a : ℝ) - s3CubicRoot1 a) := by
    have hlt0 : Real.log ((a : ℝ) - s3CubicRoot1 a) < Real.log 1 :=
      Real.log_lt_log ha1_pos (by linarith)
    rw [Real.log_one] at hlt0; linarith
  obtain ⟨hu_pos, hv_pos, hind⟩ := s3LogUV_pos_and_indep ha
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  set ν₁ := evalShanks (s3CubicRoot1 a) ν
  set ν₂ := evalShanks (s3CubicRoot2 a) ν
  set ν₃ := evalShanks (s3CubicRoot3 a) ν
  set A₁ := evalShanks (s3CubicRoot1 a) A
  set A₂ := evalShanks (s3CubicRoot2 a) A
  set B₁ := evalShanks (s3CubicRoot1 a) B
  set B₂ := evalShanks (s3CubicRoot2 a) B
  set B₃ := evalShanks (s3CubicRoot3 a) B
  have hδ_θ_pos : 0 < (s3CubicRoot1 a) ^ 2 - 1 := by
    have : 1 * 1 < s3CubicRoot1 a * s3CubicRoot1 a := mul_lt_mul'' h1 h1 zero_le_one zero_le_one
    linarith
  obtain ⟨H, P, Q, hH_min, hMP, hPH, hQ_le, hdiff⟩ :=
    exists_dirichlet_pos_linear_diff_lt_large hu_pos hv_pos hind
      (⌊(1 + (6 * (|ν₂| + |ν₃|)) / ν₁ +
        (2 * ((max N 2 : ℕ) : ℝ)) / ((D : ℝ) * ν₁)) / ((s3CubicRoot1 a) ^ 2 - 1)⌋₊ + 1)
      (⌊4 * s3LogV a⌋₊ + 1)
  have hH1 : 1 ≤ H := (le_max_right _ 1).trans hH_min
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hvH : s3LogV a / (H : ℝ) ≤ 1 / 4 := by
    have hgt : 4 * s3LogV a < (H : ℝ) :=
      (Nat.lt_floor_add_one (4 * s3LogV a)).trans_le
        (by exact_mod_cast ((le_max_left _ 1).trans hH_min))
    rw [div_le_iff₀ hH_pos]; linarith
  set ε₁ := evalShanks (s3CubicRoot1 a) (s3PosUnit a P Q)
  set ε₂ := evalShanks (s3CubicRoot2 a) (s3PosUnit a P Q)
  set ε₃ := evalShanks (s3CubicRoot3 a) (s3PosUnit a P Q)
  obtain ⟨_, _, _, hε₁_pos, hε₂_pos, hε₃_pos, _⟩ := s3PosUnit_conjugates ha P Q
  obtain ⟨hε₁_pow, hlog_ε₁, _⟩ := s3PosUnit_log_and_bounds ha P Q
  obtain ⟨hε₃_bd, hε₂_bd, hdiff_bd⟩ := s3PosUnit_balanced_decay ha hH1 hvH hdiff
  have hε₁_gt_E : 1 + (6 * (|ν₂| + |ν₃|)) / ν₁ +
      (2 * ((max N 2 : ℕ) : ℝ)) / ((D : ℝ) * ν₁) < ε₁ := by
    let M₀ : ℕ := ⌊(1 + (6 * (|ν₂| + |ν₃|)) / ν₁ +
      (2 * ((max N 2 : ℕ) : ℝ)) / ((D : ℝ) * ν₁)) / ((s3CubicRoot1 a) ^ 2 - 1)⌋₊ + 1
    have hMP_r : (M₀ : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr hMP
    have hM_gt : (1 + (6 * (|ν₂| + |ν₃|)) / ν₁ +
        (2 * ((max N 2 : ℕ) : ℝ)) / ((D : ℝ) * ν₁)) / ((s3CubicRoot1 a) ^ 2 - 1) < (P : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((1 + (6 * (|ν₂| + |ν₃|)) / ν₁ +
        (2 * ((max N 2 : ℕ) : ℝ)) / ((D : ℝ) * ν₁)) / ((s3CubicRoot1 a) ^ 2 - 1))
      have hM₀_eq : (M₀ : ℝ) = (⌊(1 + (6 * (|ν₂| + |ν₃|)) / ν₁ +
        (2 * ((max N 2 : ℕ) : ℝ)) / ((D : ℝ) * ν₁)) / ((s3CubicRoot1 a) ^ 2 - 1)⌋₊ : ℝ) + 1 := by
        dsimp [M₀]; push_cast; rfl
      linarith
    have hPδ := mul_lt_mul_of_pos_right hM_gt hδ_θ_pos
    rw [div_mul_cancel₀ _ (ne_of_gt hδ_θ_pos)] at hPδ
    have hbern := s3_bernoulli_pow_ge ((s3CubicRoot1 a) ^ 2 - 1) hδ_θ_pos.le P
    rw [show 1 + ((s3CubicRoot1 a) ^ 2 - 1) = (s3CubicRoot1 a) ^ 2 by ring] at hbern
    linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt ε₁ := by
    have h1_le : 1 ≤ ε₁ := by
      have : 0 ≤ (6 * (|ν₂| + |ν₃|)) / ν₁ + (2 * ((max N 2 : ℕ) : ℝ)) / ((D : ℝ) * ν₁) := by
        positivity
      linarith
    simpa using Real.sqrt_le_sqrt h1_le
  have herr_tail : |ν₂ * ε₂ + ν₃ * ε₃| ≤ 3 * (|ν₂| + |ν₃|) := by
    have h2 : ε₂ ≤ 3 := hε₂_bd.trans (div_le_self (by norm_num) hsqrt_ge1)
    have h3 : ε₃ ≤ 3 := hε₃_bd.trans ((div_le_self (by norm_num) hsqrt_ge1).trans (by norm_num))
    calc |ν₂ * ε₂ + ν₃ * ε₃| ≤ |ν₂ * ε₂| + |ν₃ * ε₃| := abs_add_le _ _
      _ = |ν₂| * ε₂ + |ν₃| * ε₃ := by
          rw [abs_mul, abs_mul, abs_of_pos hε₂_pos, abs_of_pos hε₃_pos]
      _ ≤ |ν₂| * 3 + |ν₃| * 3 := by gcongr
      _ = 3 * (|ν₂| + |ν₃|) := by ring
  have htail_half : 3 * (|ν₂| + |ν₃|) ≤ (1 / 2) * ν₁ * ε₁ := by
    have h1_E : (6 * (|ν₂| + |ν₃|)) / ν₁ ≤ ε₁ := by
      have : 0 ≤ (2 * ((max N 2 : ℕ) : ℝ)) / ((D : ℝ) * ν₁) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1_E hν₁_pos.le
    rw [mul_div_cancel₀ _ (ne_of_gt hν₁_pos)] at hmul
    linarith
  have hhalf_ge_N : ((max N 2 : ℕ) : ℝ) ≤ (1 / 2) * (D : ℝ) * ν₁ * ε₁ := by
    have h2_E : (2 * ((max N 2 : ℕ) : ℝ)) / ((D : ℝ) * ν₁) ≤ ε₁ := by
      have : 0 ≤ (6 * (|ν₂| + |ν₃|)) / ν₁ := by positivity
      linarith
    have hDν : 0 < (D : ℝ) * ν₁ := mul_pos hD_pos hν₁_pos
    have hmul := mul_le_mul_of_nonneg_left h2_E hDν.le
    rw [mul_div_cancel₀ _ (ne_of_gt hDν)] at hmul
    linarith
  obtain ⟨hq_eq, hp₁_eq, hp₂_eq⟩ :=
    s3_trace_primal_error_identities ha hD A B (s3PosUnit a P Q) ν hν_cancel
  set q_Z : ℤ := (D : ℤ) * s3Trace a (s3IntMul a ν (s3PosUnit a P Q))
  set p₁ : ℤ := s3Trace a (s3IntMul a (s3IntMul a ν (s3PosUnit a P Q)) A)
  set p₂ : ℤ := s3Trace a (s3IntMul a (s3IntMul a ν (s3PosUnit a P Q)) B)
  have hνε_pos : 0 < ν₁ * ε₁ := mul_pos hν₁_pos hε₁_pos
  have hqZ_lo : ((max N 2 : ℕ) : ℝ) ≤ (q_Z : ℝ) := by
    have hsum_lo : (1 / 2) * ν₁ * ε₁ ≤ ν₁ * ε₁ + ν₂ * ε₂ + ν₃ * ε₃ := by
      linarith [(abs_le.mp herr_tail).1]
    have hmul := mul_le_mul_of_nonneg_left hsum_lo hD_pos.le
    rw [hq_eq]; linarith
  have hqZ_hi : (q_Z : ℝ) ≤ 2 * (D : ℝ) * ν₁ * ε₁ := by
    have hsum_hi : ν₁ * ε₁ + ν₂ * ε₂ + ν₃ * ε₃ ≤ 2 * ν₁ * ε₁ := by
      linarith [(abs_le.mp herr_tail).2]
    have hmul := mul_le_mul_of_nonneg_left hsum_hi hD_pos.le
    rw [hq_eq]; linarith
  have hqZ_nonneg : 0 ≤ q_Z := by
    have hr : (0 : ℝ) ≤ (q_Z : ℝ) := (Nat.cast_nonneg (max N 2)).trans hqZ_lo
    exact_mod_cast hr
  have hq_cast : (q_Z.toNat : ℝ) = (q_Z : ℝ) := by
    have hz : ((q_Z.toNat : ℤ) : ℝ) = (q_Z : ℝ) := by rw [Int.toNat_of_nonneg hqZ_nonneg]
    exact_mod_cast hz
  have hq_ge : max N 2 ≤ q_Z.toNat := by
    have hr : ((max N 2 : ℕ) : ℝ) ≤ (q_Z.toNat : ℝ) := hqZ_lo.trans_eq hq_cast.symm
    exact_mod_cast hr
  have hq_ge2 : (2 : ℝ) ≤ (q_Z.toNat : ℝ) :=
    by exact_mod_cast ((le_max_right N 2).trans hq_ge)
  have hlog_q_pos : 0 < Real.log (q_Z.toNat : ℝ) :=
    lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log two_pos hq_ge2)
  have hlog_q_le := s3_log_q_upper_bound hu_pos hv_pos
    (by exact_mod_cast hH1 : (1 : ℝ) ≤ (H : ℝ)) (Nat.cast_le.mpr hPH) hQ_le
    (Real.log_pos h1) hLdiff_pos
    (by positivity : 0 < 2 * (D : ℝ) * ν₁) hε₁_pos (by linarith : 0 < (q_Z.toNat : ℝ))
    (hq_cast ▸ hqZ_hi) hlog_ε₁
  have hd_α : nearestIntDist ((q_Z.toNat : ℝ) * (A₁ / (D : ℝ))) ≤
      (|ν₂ * (A₁ - A₂)| * (4 * s3LogV a)) / (Real.sqrt ε₁ * (H : ℝ)) := by
    calc nearestIntDist ((q_Z.toNat : ℝ) * (A₁ / (D : ℝ)))
        ≤ |(q_Z.toNat : ℝ) * (A₁ / (D : ℝ)) - (p₁ : ℝ)| := nearestIntDist_le_abs_sub_int _ p₁
      _ = |ν₂ * (A₁ - A₂)| * |ε₂ - ε₃| := by rw [hq_cast, hp₁_eq, abs_mul]
      _ ≤ |ν₂ * (A₁ - A₂)| * ((4 * s3LogV a) / (Real.sqrt ε₁ * (H : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiff_bd (abs_nonneg _)
      _ = (|ν₂ * (A₁ - A₂)| * (4 * s3LogV a)) / (Real.sqrt ε₁ * (H : ℝ)) := by ring
  have hd_β : nearestIntDist ((q_Z.toNat : ℝ) * (B₁ / (D : ℝ))) ≤
      ((|ν₂ * (B₁ - B₂)| + |ν₃ * (B₁ - B₃)|) * 3) / Real.sqrt ε₁ := by
    have hsqrt_pos : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hε₁_pos
    have h3_le3 : ε₃ ≤ 3 / Real.sqrt ε₁ :=
      hε₃_bd.trans (div_le_div_of_nonneg_right (by norm_num) hsqrt_pos.le)
    calc nearestIntDist ((q_Z.toNat : ℝ) * (B₁ / (D : ℝ)))
        ≤ |(q_Z.toNat : ℝ) * (B₁ / (D : ℝ)) - (p₂ : ℝ)| := nearestIntDist_le_abs_sub_int _ p₂
      _ = |ν₂ * (B₁ - B₂) * ε₂ + ν₃ * (B₁ - B₃) * ε₃| := by rw [hq_cast, hp₂_eq]
      _ ≤ |ν₂ * (B₁ - B₂) * ε₂| + |ν₃ * (B₁ - B₃) * ε₃| := abs_add_le _ _
      _ = |ν₂ * (B₁ - B₂)| * ε₂ + |ν₃ * (B₁ - B₃)| * ε₃ := by
          have h2p : 0 < ε₂ := hε₂_pos
          have h3p : 0 < ε₃ := hε₃_pos
          rw [abs_mul (ν₂ * (B₁ - B₂)) ε₂, abs_mul (ν₃ * (B₁ - B₃)) ε₃,
            abs_of_pos h2p, abs_of_pos h3p]
      _ ≤ |ν₂ * (B₁ - B₂)| * (3 / Real.sqrt ε₁) +
            |ν₃ * (B₁ - B₃)| * (3 / Real.sqrt ε₁) := by gcongr
      _ = ((|ν₂ * (B₁ - B₂)| + |ν₃ * (B₁ - B₃)|) * 3) / Real.sqrt ε₁ := by ring
  refine ⟨q_Z.toNat, hq_ge, ?_⟩
  exact s3_peck_product_cancel_bound hD_pos hν₁_pos hε₁_pos hH_pos
    (hq_cast ▸ hqZ_hi) hlog_q_pos hlog_q_le
    (nearestIntDist_nonneg _) (by positivity) hd_α (nearestIntDist_nonneg _) (by positivity) hd_β

private lemma peck_logarithmic_bound_s3_int {a : ℕ} (ha : 2 ≤ a)
    {D : ℕ} (hD : 1 ≤ D) (A B : ℤ × ℤ × ℤ) (hnonrat : A.2.1 ≠ 0 ∨ A.2.2 ≠ 0) :
    let α := evalShanks (s3CubicRoot1 a) A / (D : ℝ)
    let β := evalShanks (s3CubicRoot1 a) B / (D : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ q : ℕ,
      max N 2 ≤ q ∧
        (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) ≤
          C / Real.log (q : ℝ) := by
  let ν₀ : ℤ × ℤ × ℤ := s3EulerAdjugate a A
  let ν : ℤ × ℤ × ℤ := if 0 < evalShanks (s3CubicRoot1 a) ν₀ then ν₀ else s3IntScale (-1) ν₀
  have hν_props : 0 < evalShanks (s3CubicRoot1 a) ν ∧
      evalShanks (s3CubicRoot2 a) ν *
        (evalShanks (s3CubicRoot1 a) A - evalShanks (s3CubicRoot2 a) A) +
      evalShanks (s3CubicRoot3 a) ν *
        (evalShanks (s3CubicRoot1 a) A - evalShanks (s3CubicRoot3 a) A) = 0 := by
    obtain ⟨hne, hcancel⟩ := s3EulerAdjugate_cancel_and_nonzero ha A hnonrat
    dsimp only [ν]
    split_ifs with hpos
    · exact ⟨hpos, hcancel⟩
    · rw [evalShanks_s3IntScale, evalShanks_s3IntScale, evalShanks_s3IntScale]
      have hlt := lt_of_le_of_ne (not_lt.mp hpos) hne
      push_cast
      exact ⟨by linarith, by linear_combination -hcancel⟩
  obtain ⟨hν₁_pos, hν_cancel⟩ := hν_props
  obtain ⟨h1_ge, _, ha1_pos, ha1_lt, _, _, _, _, _, _, _, _⟩ :=
    s3CubicRoots_vieta_and_bounds ha
  obtain ⟨hu_pos, hv_pos, _⟩ := s3LogUV_pos_and_indep ha
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  let θ₁ := s3CubicRoot1 a
  let A₁ := evalShanks θ₁ A
  let A₂ := evalShanks (s3CubicRoot2 a) A
  let B₁ := evalShanks θ₁ B
  let B₂ := evalShanks (s3CubicRoot2 a) B
  let B₃ := evalShanks (s3CubicRoot3 a) B
  let ν₁ := evalShanks θ₁ ν
  let ν₂ := evalShanks (s3CubicRoot2 a) ν
  let ν₃ := evalShanks (s3CubicRoot3 a) ν
  let K_log : ℝ := 2 * Real.log θ₁ +
    2 * ((s3LogU a + s3LogV a) / s3LogV a) * (-Real.log ((a : ℝ) - θ₁))
  let K_tot : ℝ := max 0 (Real.log (2 * (D : ℝ) * ν₁)) + K_log + 1
  let C_α : ℝ := |ν₂ * (A₁ - A₂)| * (4 * s3LogV a)
  let C_β : ℝ := (|ν₂ * (B₁ - B₂)| + |ν₃ * (B₁ - B₃)|) * 3
  let C : ℝ := 2 * (D : ℝ) * ν₁ * C_α * C_β * K_tot + 1
  have hK_log_pos : 0 < K_log := by
    have hlog1 : 0 < Real.log θ₁ := Real.log_pos (by dsimp [θ₁]; linarith)
    have hlogd : 0 < -Real.log ((a : ℝ) - θ₁) := by
      have hlt0 : Real.log ((a : ℝ) - θ₁) < Real.log 1 :=
        Real.log_lt_log ha1_pos (by dsimp [θ₁]; linarith)
      rw [Real.log_one] at hlt0; linarith
    dsimp [K_log]; positivity
  have hK_tot_pos : 0 < K_tot := by
    have : 0 ≤ max (0 : ℝ) (Real.log (2 * (D : ℝ) * ν₁)) := le_max_left _ _
    dsimp [K_tot]; linarith
  have hC_pos : 0 < C := by
    have hCα0 : 0 ≤ C_α := by dsimp [C_α]; positivity
    have hCβ0 : 0 ≤ C_β := by dsimp [C_β]; positivity
    dsimp [C]; positivity
  refine ⟨C, hC_pos, fun N => peck_scale_step_s3 ha hD A B ν hν₁_pos hν_cancel N⟩

/-- **Unconditional Quantitative Peck `O(1 / log q)` Theorem Across Non-Galois `S_3` Totally Real
Cubic Fields `ℚ(θ_a)` (`X³ - a² X + 1 = 0`, `a ≥ 2`, `Gal(L / ℚ) ≅ S_3`)**:
for every pair `(α, β) ∈ ℚ(θ_a)²`, there exists a positive constant `C > 0` such that infinitely
many integer denominators `q ≥ 2` satisfy `q · ‖q α‖ · ‖q β‖ ≤ C / log q`. -/
theorem peck_logarithmic_bound_non_galois_s3_cubic_field {a : ℕ} (ha : 2 ≤ a)
    (r₀ r₁ r₂ s₀ s₁ s₂ : ℚ) :
    let θ := s3CubicRoot1 a
    let α := (r₀ : ℝ) + (r₁ : ℝ) * θ + (r₂ : ℝ) * θ ^ 2
    let β := (s₀ : ℝ) + (s₁ : ℝ) * θ + (s₂ : ℝ) * θ ^ 2
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ q : ℕ,
      max N 2 ≤ q ∧
        (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β) ≤
          C / Real.log (q : ℝ) := by
  dsimp only
  by_cases hr : r₁ = 0 ∧ r₂ = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    intro N
    let q : ℕ := (max N 2) * r₀.den
    have hden_pos : 1 ≤ r₀.den := Nat.pos_of_ne_zero r₀.den_nz
    have hq_ge : max N 2 ≤ q := Nat.le_mul_of_pos_right _ hden_pos
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast ((le_max_right N 2).trans hq_ge)
    have hlog_pos : 0 < Real.log (q : ℝ) :=
      lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log two_pos hq_ge2)
    have hα_eq : (r₀ : ℝ) + (r₁ : ℝ) * s3CubicRoot1 a + (r₂ : ℝ) * (s3CubicRoot1 a) ^ 2 =
        (r₀ : ℝ) := by rw [hr.1, hr.2]; simp
    have hqα_int : (q : ℝ) * (r₀ : ℝ) = (((max N 2 : ℤ) * r₀.num : ℤ) : ℝ) := by
      have hr_rat : ((r₀.num : ℚ) / (r₀.den : ℚ)) = r₀ := Rat.num_div_den r₀
      have hr_real : (r₀.num : ℝ) / (r₀.den : ℝ) = (r₀ : ℝ) := by exact_mod_cast hr_rat
      have hden_ne : (r₀.den : ℝ) ≠ 0 := by exact_mod_cast r₀.den_nz
      dsimp [q]; push_cast
      rw [← hr_real]; field_simp [hden_ne]
    refine ⟨q, hq_ge, ?_⟩
    rw [hα_eq, hqα_int, nearestIntDist_intCast, mul_zero, zero_mul]
    exact div_nonneg zero_le_one hlog_pos.le
  · let D_r : ℕ := r₀.den * r₁.den * r₂.den
    let D_s : ℕ := s₀.den * s₁.den * s₂.den
    let D : ℕ := D_r * D_s
    have hDr_pos : 1 ≤ D_r :=
      Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero r₀.den_nz) (Nat.pos_of_ne_zero r₁.den_nz))
        (Nat.pos_of_ne_zero r₂.den_nz)
    have hDs_pos : 1 ≤ D_s :=
      Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero s₀.den_nz) (Nat.pos_of_ne_zero s₁.den_nz))
        (Nat.pos_of_ne_zero s₂.den_nz)
    have hD1 : 1 ≤ D := Nat.mul_pos hDr_pos hDs_pos
    let A : ℤ × ℤ × ℤ :=
      (r₀.num * (r₁.den : ℤ) * (r₂.den : ℤ) * (D_s : ℤ),
       r₁.num * (r₀.den : ℤ) * (r₂.den : ℤ) * (D_s : ℤ),
       r₂.num * (r₀.den : ℤ) * (r₁.den : ℤ) * (D_s : ℤ))
    let B : ℤ × ℤ × ℤ :=
      (s₀.num * (s₁.den : ℤ) * (s₂.den : ℤ) * (D_r : ℤ),
       s₁.num * (s₀.den : ℤ) * (s₂.den : ℤ) * (D_r : ℤ),
       s₂.num * (s₀.den : ℤ) * (s₁.den : ℤ) * (D_r : ℤ))
    have hnonrat : A.2.1 ≠ 0 ∨ A.2.2 ≠ 0 := by
      have hr12 : r₁ ≠ 0 ∨ r₂ ≠ 0 := by
        by_cases h1 : r₁ = 0
        · exact Or.inr (fun h2 => hr ⟨h1, h2⟩)
        · exact Or.inl h1
      have hDs_z : (D_s : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
      have hr0_z : (r₀.den : ℤ) ≠ 0 := by exact_mod_cast r₀.den_nz
      have hr1_z : (r₁.den : ℤ) ≠ 0 := by exact_mod_cast r₁.den_nz
      have hr2_z : (r₂.den : ℤ) ≠ 0 := by exact_mod_cast r₂.den_nz
      rcases hr12 with h1 | h2
      · left
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Rat.num_ne_zero.mpr h1) hr0_z) hr2_z) hDs_z
      · right
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Rat.num_ne_zero.mpr h2) hr0_z) hr1_z) hDs_z
    have hA_eval : evalShanks (s3CubicRoot1 a) A / (D : ℝ) =
        (r₀ : ℝ) + (r₁ : ℝ) * s3CubicRoot1 a + (r₂ : ℝ) * (s3CubicRoot1 a) ^ 2 := by
      have h0 : (r₀.num : ℝ) / (r₀.den : ℝ) = (r₀ : ℝ) := by exact_mod_cast Rat.num_div_den r₀
      have h1 : (r₁.num : ℝ) / (r₁.den : ℝ) = (r₁ : ℝ) := by exact_mod_cast Rat.num_div_den r₁
      have h2 : (r₂.num : ℝ) / (r₂.den : ℝ) = (r₂ : ℝ) := by exact_mod_cast Rat.num_div_den r₂
      have hd0 : (r₀.den : ℝ) ≠ 0 := by exact_mod_cast r₀.den_nz
      have hd1 : (r₁.den : ℝ) ≠ 0 := by exact_mod_cast r₁.den_nz
      have hd2 : (r₂.den : ℝ) ≠ 0 := by exact_mod_cast r₂.den_nz
      have hds : (D_s : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
      unfold evalShanks; dsimp [A, D, D_r]
      rw [← h0, ← h1, ← h2]
      push_cast; field_simp [hd0, hd1, hd2, hds]
    have hB_eval : evalShanks (s3CubicRoot1 a) B / (D : ℝ) =
        (s₀ : ℝ) + (s₁ : ℝ) * s3CubicRoot1 a + (s₂ : ℝ) * (s3CubicRoot1 a) ^ 2 := by
      have h0 : (s₀.num : ℝ) / (s₀.den : ℝ) = (s₀ : ℝ) := by exact_mod_cast Rat.num_div_den s₀
      have h1 : (s₁.num : ℝ) / (s₁.den : ℝ) = (s₁ : ℝ) := by exact_mod_cast Rat.num_div_den s₁
      have h2 : (s₂.num : ℝ) / (s₂.den : ℝ) = (s₂ : ℝ) := by exact_mod_cast Rat.num_div_den s₂
      have hd0 : (s₀.den : ℝ) ≠ 0 := by exact_mod_cast s₀.den_nz
      have hd1 : (s₁.den : ℝ) ≠ 0 := by exact_mod_cast s₁.den_nz
      have hd2 : (s₂.den : ℝ) ≠ 0 := by exact_mod_cast s₂.den_nz
      have hdr : (D_r : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
      unfold evalShanks; dsimp [B, D, D_s]
      rw [← h0, ← h1, ← h2]
      push_cast; field_simp [hd0, hd1, hd2, hdr]
    rw [← hA_eval, ← hB_eval]
    exact peck_logarithmic_bound_s3_int ha hD1 A B hnonrat

/-- **Unconditional Resolution of `LittlewoodPair` Across Non-Galois `S_3` Totally Real Cubic
Fields `ℚ(θ_a)` (`X³ - a² X + 1 = 0`, `a ≥ 2`)**:
every pair `(α, β) ∈ ℚ(θ_a)²` satisfies `liminf_{q → ∞} q · ‖q α‖ · ‖q β‖ = 0`. -/
theorem littlewoodPair_non_galois_s3_cubic_field {a : ℕ} (ha : 2 ≤ a)
    (r₀ r₁ r₂ s₀ s₁ s₂ : ℚ) :
    let θ := s3CubicRoot1 a
    LittlewoodPair ((r₀ : ℝ) + (r₁ : ℝ) * θ + (r₂ : ℝ) * θ ^ 2)
      ((s₀ : ℝ) + (s₁ : ℝ) * θ + (s₂ : ℝ) * θ ^ 2) := by
  dsimp only
  obtain ⟨C, hC_pos, hpeck⟩ :=
    peck_logarithmic_bound_non_galois_s3_cubic_field ha r₀ r₁ r₂ s₀ s₁ s₂
  intro ε hε N
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let k : ℕ := ⌊C / (ε * Real.log 2)⌋₊ + 2
  obtain ⟨q, hq_ge, hq_bd⟩ := hpeck (max N (2 ^ k))
  have hN_le : N ≤ q := (le_max_left N (2 ^ k)).trans ((le_max_left _ 2).trans hq_ge)
  have hq1 : 1 ≤ q := (by omega : 1 ≤ 2).trans ((le_max_right _ 2).trans hq_ge)
  have h2k_le : 2 ^ k ≤ q := (le_max_right N (2 ^ k)).trans ((le_max_left _ 2).trans hq_ge)
  have h2k_r : (2 : ℝ) ^ k ≤ (q : ℝ) := by exact_mod_cast h2k_le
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
  have hdiv_lt : C / Real.log (q : ℝ) < ε := (div_lt_iff₀ hlog_q_pos).mpr hC_lt
  exact ⟨q, hN_le, hq1, lt_of_le_of_lt hq_bd hdiv_lt⟩

/-- **Minimal Prime-Discriminant Totally Real Non-Galois `S_3` Cubic Field (`Δ = 229`)**:
for `a = 2`, `X³ - 4 X + 1 = 0` has prime non-square discriminant `4 · 2⁶ - 27 = 229`
(`Gal ≅ S_3`, disjoint from every cyclic cubic field) and satisfies `LittlewoodPair` across
every pair `(α, β) ∈ ℚ(θ₂)²`. -/
theorem littlewoodPair_minimal_prime_disc229_s3_cubic (r₀ r₁ r₂ s₀ s₁ s₂ : ℚ) :
    let θ := s3CubicRoot1 2
    LittlewoodPair ((r₀ : ℝ) + (r₁ : ℝ) * θ + (r₂ : ℝ) * θ ^ 2)
      ((s₀ : ℝ) + (s₁ : ℝ) * θ + (s₂ : ℝ) * θ ^ 2) :=
  littlewoodPair_non_galois_s3_cubic_field (by norm_num) r₀ r₁ r₂ s₀ s₁ s₂

end TruthMines.LittlewoodConjecture
