import TruthMines.LittlewoodConjecture.PellToralDynamics

/-!
# Multiplicative Perron–Khintchine Dual Transference and Exact Biquadratic Quartic-Norm Equivalence

This module establishes two major structural equivalences for the 1930 real Littlewood conjecture
(`LittlewoodStatement` and concrete biquadratic algebraic pairs such as `(√2, √3)`):

1. **Universal Pairwise Multiplicative Dual Transference (`littlewoodPair_iff_dualLittlewoodPair`,
   `littlewoodStatement_iff_dualLittlewood`)**:
   proves unconditionally for **every** pair `(x, y) ∈ ℝ²` that the primal simultaneous
   homogeneous Littlewood statement
   `liminf_{q → ∞} q · ‖q x‖ · ‖q y‖ = 0`
   holds if and only if the dual multiplicative linear-form Littlewood statement
   `liminf_{max(|u|, |v|) → ∞} max(|u|, 1) · max(|v|, 1) · ‖u x + v y‖ = 0`
   (`DualLittlewoodPair x y`) holds, via elementary geometry-of-numbers finite pigeonhole
   constructions in both directions:
   - *Primal → Dual* (`littlewoodPair_to_dualLittlewoodPair`): combines the universal `SL₃(ℝ)/SL₃(ℤ)`
     positive diagonal cone equivalence (`littlewoodPair_iff_sl3_positive_cone`) with ray
     interpolation `δ e^{s₁ + s₂} = q` and modular box pigeonhole on
     `Fin (U + 1) × Fin (V + 1) → Fin q` (`(i p₁ + j p₂) mod q`).
   - *Dual → Primal* (`dualLittlewoodPair_to_littlewoodPair`): reduces to the `ℚ`-independent
     `Bad(ℝ)²` hard core, orients `1 ≤ v ≤ |u|`, and applies 2D mixed fractional/modular pigeonhole
     on `Fin (K v + 1) → Fin K × Fin v` (`(⌊K fract(i x)⌋₊, (i m₀ - u ⌊i x⌋) mod v)`).

2. **Exact Biquadratic Quartic-Norm Diophantine Reformulation & Bounded-Offset Rigidity
   (`littlewoodPair_biquadratic_iff_quartic_diophantine`,
   `littlewoodPair_sqrt2_sqrt3_iff_quartic_diophantine`,
   `dual_inhomogeneous_offset_lower_bound_biquadratic`,
   `dual_inhomogeneous_offset_lower_bound_sqrt2_sqrt3`)**:
   via the 4-conjugate Galois norm
   `N_{ℚ(√a, √b)/ℚ}(m - u √a - v √b) = (m² - a u² - b v²)² - 4 a b u² v²`:
   - proves for every biquadratic pair `(√a, √b)` (`¬ IsSquare a`, `¬ IsSquare b`,
     `¬ IsSquare (a * b)`) the explicit Liouville–Littlewood bounded-offset barrier
     `|u| · |v| · |u √a + v √b - m| ≥ 1 / (3 (2 √a + 1)(2 √b + 1) max(|m|, 1))` for all
     `u, v ∈ ℤ \ {0}` and `m ∈ ℤ`, forcing `|round(u_k √a + v_k √b)| → ∞` along any dual witness
     sequence and ruling out all bounded-offset cancellation schemes `u √a - w √b ≈ m₀`;
   - proves that `LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)` is **equivalent** to the purely
     elementary integer-polynomial Diophantine statement:
     `∀ ε > 0, ∀ N : ℕ, ∃ u v m ≥ 1, N ≤ max u v ∧ |(m² - 2 u² - 3 v²)² - 24 u² v²| < ε m`.
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Multiplicative Dual Littlewood Predicate & Symmetry -/

/-- Multiplicative dual linear-form Littlewood property for `(x, y) ∈ ℝ²`:
`liminf_{max(|u|, |v|) → ∞} max(|u|, 1) · max(|v|, 1) · ‖u x + v y‖ = 0`. -/
def DualLittlewoodPair (x y : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ u v : ℤ,
      N ≤ max u.natAbs v.natAbs ∧
      (u ≠ 0 ∨ v ≠ 0) ∧
      max |(u : ℝ)| 1 * max |(v : ℝ)| 1 * nearestIntDist ((u : ℝ) * x + (v : ℝ) * y) < ε

/-- Global dual multiplicative Littlewood statement across all `(x, y) ∈ ℝ²`. -/
def DualLittlewoodStatement : Prop :=
  ∀ x y : ℝ, DualLittlewoodPair x y

theorem dualLittlewoodPair_comm {x y : ℝ} (h : DualLittlewoodPair x y) :
    DualLittlewoodPair y x := by
  intro ε hε N
  rcases h ε hε N with ⟨u, v, hN, hnz, hlt⟩
  refine ⟨v, u, ?_, hnz.symm, ?_⟩
  · simpa [Nat.max_comm] using hN
  · have hmul : max |(v : ℝ)| 1 * max |(u : ℝ)| 1 = max |(u : ℝ)| 1 * max |(v : ℝ)| 1 :=
      mul_comm _ _
    have hadd : (v : ℝ) * y + (u : ℝ) * x = (u : ℝ) * x + (v : ℝ) * y := add_comm _ _
    rw [hmul, hadd]
    exact hlt

/-! ## Section 2: Primal-to-Dual Multiplicative Transference -/

private lemma exists_dual_of_sl3_witness {x y η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 2)
    {t₁ t₂ : ℝ} {q₀ p₁₀ p₂₀ : ℤ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hnz : q₀ ≠ 0 ∨ p₁₀ ≠ 0 ∨ p₂₀ ≠ 0)
    (h0 : Real.exp (-(t₁ + t₂)) * |(q₀ : ℝ)| < η ^ 2)
    (h1 : Real.exp t₁ * |(p₁₀ : ℝ) - (q₀ : ℝ) * x| < η ^ 2)
    (h2 : Real.exp t₂ * |(p₂₀ : ℝ) - (q₀ : ℝ) * y| < η ^ 2) :
    ∃ u v : ℤ,
      (u ≠ 0 ∨ v ≠ 0) ∧
      max |(u : ℝ)| 1 * max |(v : ℝ)| 1 * nearestIntDist ((u : ℝ) * x + (v : ℝ) * y) < η := by
  have hη2_pos : 0 < η ^ 2 := sq_pos_of_pos hη_pos
  have hη2_le : η ^ 2 ≤ 1 / 4 := by nlinarith
  have hq₀_ne : q₀ ≠ 0 := by
    intro hq0
    subst hq0
    have hexp₁ : (1 : ℝ) ≤ Real.exp t₁ := Real.one_le_exp ht₁
    have hexp₂ : (1 : ℝ) ≤ Real.exp t₂ := Real.one_le_exp ht₂
    have hp₁_lt : |(p₁₀ : ℝ)| < 1 := by
      have h1' : Real.exp t₁ * |(p₁₀ : ℝ)| < η ^ 2 := by simpa using h1
      nlinarith [abs_nonneg (p₁₀ : ℝ)]
    have hp₂_lt : |(p₂₀ : ℝ)| < 1 := by
      have h2' : Real.exp t₂ * |(p₂₀ : ℝ)| < η ^ 2 := by simpa using h2
      nlinarith [abs_nonneg (p₂₀ : ℝ)]
    have hp₁0 : p₁₀ = 0 := by
      by_contra hp
      have : (1 : ℝ) ≤ |(p₁₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hp
      linarith
    have hp₂0 : p₂₀ = 0 := by
      by_contra hp
      have : (1 : ℝ) ≤ |(p₂₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hp
      linarith
    rcases hnz with h | h | h
    · exact h rfl
    · exact h hp₁0
    · exact h hp₂0
  obtain ⟨q, p₁, p₂, hq_pos, hq_ge1, h0', h1', h2'⟩ :
      ∃ q p₁ p₂ : ℤ, 0 < q ∧ (1 : ℝ) ≤ (q : ℝ) ∧
        Real.exp (-(t₁ + t₂)) * (q : ℝ) < η ^ 2 ∧
        Real.exp t₁ * |(p₁ : ℝ) - (q : ℝ) * x| < η ^ 2 ∧
        Real.exp t₂ * |(p₂ : ℝ) - (q : ℝ) * y| < η ^ 2 := by
    by_cases hge : 0 ≤ q₀
    · have hqp : 0 < q₀ := lt_of_le_of_ne hge (Ne.symm hq₀_ne)
      have hqg1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ q₀ by omega)
      have hqa : (q₀ : ℝ) = |(q₀ : ℝ)| := (abs_of_nonneg (by exact_mod_cast hge)).symm
      exact ⟨q₀, p₁₀, p₂₀, hqp, hqg1, by rwa [hqa], h1, h2⟩
    · have hqp : 0 < -q₀ := by omega
      have hqg1 : (1 : ℝ) ≤ ((-q₀ : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ -q₀ by omega)
      have hqa : ((-q₀ : ℤ) : ℝ) = |(q₀ : ℝ)| := by
        push_cast; exact (abs_of_neg (by exact_mod_cast lt_of_not_ge hge)).symm
      have hp1 : |((-p₁₀ : ℤ) : ℝ) - ((-q₀ : ℤ) : ℝ) * x| = |(p₁₀ : ℝ) - (q₀ : ℝ) * x| := by
        push_cast; rw [show -(p₁₀ : ℝ) - -(q₀ : ℝ) * x = -((p₁₀ : ℝ) - (q₀ : ℝ) * x) by ring, abs_neg]
      have hp2 : |((-p₂₀ : ℤ) : ℝ) - ((-q₀ : ℤ) : ℝ) * y| = |(p₂₀ : ℝ) - (q₀ : ℝ) * y| := by
        push_cast; rw [show -(p₂₀ : ℝ) - -(q₀ : ℝ) * y = -((p₂₀ : ℝ) - (q₀ : ℝ) * y) by ring, abs_neg]
      exact ⟨-q₀, -p₁₀, -p₂₀, hqp, hqg1, by rwa [hqa], by rwa [hp1], by rwa [hp2]⟩
  have hη2_half : η ^ 2 ≤ (1 / 2) * η := by
    calc η ^ 2 = η * η := sq η
      _ ≤ (1 / 2) * η := mul_le_mul_of_nonneg_right hη_le (le_of_lt hη_pos)
  have hη3_half : 2 * η ^ 3 ≤ (1 / 2) * η := by
    calc 2 * η ^ 3 = (2 * η ^ 2) * η := by ring
      _ ≤ (2 * (1 / 4)) * η :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2_le (by norm_num)) (le_of_lt hη_pos)
      _ = (1 / 2) * η := by ring
  have hratio_gt1 : 1 < (q : ℝ) / η ^ 2 := by
    rw [one_lt_div hη2_pos]
    linarith
  have hratio_lt_exp : (q : ℝ) / η ^ 2 < Real.exp (t₁ + t₂) := by
    rw [div_lt_iff₀ hη2_pos]
    calc (q : ℝ) = Real.exp (t₁ + t₂) * (Real.exp (-(t₁ + t₂)) * (q : ℝ)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ < Real.exp (t₁ + t₂) * η ^ 2 :=
          mul_lt_mul_of_pos_left h0' (Real.exp_pos _)
  have hlog_pos : 0 < Real.log ((q : ℝ) / η ^ 2) := Real.log_pos hratio_gt1
  have hlog_lt : Real.log ((q : ℝ) / η ^ 2) < t₁ + t₂ := by
    calc Real.log ((q : ℝ) / η ^ 2)
        < Real.log (Real.exp (t₁ + t₂)) :=
          Real.log_lt_log (by positivity) hratio_lt_exp
      _ = t₁ + t₂ := Real.log_exp _
  have ht_sum_pos : 0 < t₁ + t₂ := lt_trans hlog_pos hlog_lt
  let θ : ℝ := Real.log ((q : ℝ) / η ^ 2) / (t₁ + t₂)
  have hθ_pos : 0 < θ := div_pos hlog_pos ht_sum_pos
  have hθ_lt1 : θ < 1 := (div_lt_one ht_sum_pos).mpr hlog_lt
  let s₁ : ℝ := θ * t₁
  let s₂ : ℝ := θ * t₂
  have hs₁_nonneg : 0 ≤ s₁ := mul_nonneg (le_of_lt hθ_pos) ht₁
  have hs₂_nonneg : 0 ≤ s₂ := mul_nonneg (le_of_lt hθ_pos) ht₂
  have hs₁_le : s₁ ≤ t₁ := by
    dsimp only [s₁]; exact mul_le_of_le_one_left ht₁ (le_of_lt hθ_lt1)
  have hs₂_le : s₂ ≤ t₂ := by
    dsimp only [s₂]; exact mul_le_of_le_one_left ht₂ (le_of_lt hθ_lt1)
  have hs_sum : s₁ + s₂ = Real.log ((q : ℝ) / η ^ 2) := by
    calc s₁ + s₂ = θ * (t₁ + t₂) := by dsimp [s₁, s₂]; ring
      _ = Real.log ((q : ℝ) / η ^ 2) := div_mul_cancel₀ _ (ne_of_gt ht_sum_pos)
  have hexp_sum : (η * Real.exp s₁) * (η * Real.exp s₂) = (q : ℝ) := by
    calc (η * Real.exp s₁) * (η * Real.exp s₂)
        = η ^ 2 * Real.exp (s₁ + s₂) := by rw [Real.exp_add]; ring
      _ = η ^ 2 * ((q : ℝ) / η ^ 2) := by
          rw [hs_sum, Real.exp_log (div_pos (by positivity) hη2_pos)]
      _ = (q : ℝ) := mul_div_cancel₀ _ (ne_of_gt hη2_pos)
  have hd₁_lt : |(p₁ : ℝ) - (q : ℝ) * x| ≤ η ^ 2 * Real.exp (-s₁) := by
    have hle_exp : Real.exp s₁ * |(p₁ : ℝ) - (q : ℝ) * x| ≤ η ^ 2 :=
      le_of_lt (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs₁_le) (abs_nonneg _)) h1')
    calc |(p₁ : ℝ) - (q : ℝ) * x|
        = (Real.exp s₁ * |(p₁ : ℝ) - (q : ℝ) * x|) * Real.exp (-s₁) := by
          rw [mul_comm (Real.exp s₁), mul_assoc, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, mul_one]
      _ ≤ η ^ 2 * Real.exp (-s₁) :=
          mul_le_mul_of_nonneg_right hle_exp (le_of_lt (Real.exp_pos _))
  have hd₂_lt : |(p₂ : ℝ) - (q : ℝ) * y| ≤ η ^ 2 * Real.exp (-s₂) := by
    have hle_exp : Real.exp s₂ * |(p₂ : ℝ) - (q : ℝ) * y| ≤ η ^ 2 :=
      le_of_lt (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs₂_le) (abs_nonneg _)) h2')
    calc |(p₂ : ℝ) - (q : ℝ) * y|
        = (Real.exp s₂ * |(p₂ : ℝ) - (q : ℝ) * y|) * Real.exp (-s₂) := by
          rw [mul_comm (Real.exp s₂), mul_assoc, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, mul_one]
      _ ≤ η ^ 2 * Real.exp (-s₂) :=
          mul_le_mul_of_nonneg_right hle_exp (le_of_lt (Real.exp_pos _))
  let A : ℝ := η * Real.exp s₁
  let B : ℝ := η * Real.exp s₂
  have hA_pos : 0 < A := mul_pos hη_pos (Real.exp_pos _)
  have hB_pos : 0 < B := mul_pos hη_pos (Real.exp_pos _)
  let U : ℕ := ⌊A⌋₊
  let V : ℕ := ⌊B⌋₊
  have hU_le : (U : ℝ) ≤ A := Nat.floor_le (le_of_lt hA_pos)
  have hV_le : (V : ℝ) ≤ B := Nat.floor_le (le_of_lt hB_pos)
  have hA_lt : A < ((U + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one A
  have hB_lt : B < ((V + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one B
  let qNat : ℕ := q.toNat
  have hqNat_cast_int : (qNat : ℤ) = q := Int.toNat_of_nonneg (le_of_lt hq_pos)
  have hqNat_cast_real : (qNat : ℝ) = (q : ℝ) := by exact_mod_cast hqNat_cast_int
  have hcard_lt : qNat < (U + 1) * (V + 1) := by
    have hreal : (qNat : ℝ) < (((U + 1) * (V + 1) : ℕ) : ℝ) := by
      rw [hqNat_cast_real, ← hexp_sum, Nat.cast_mul]
      exact mul_lt_mul'' hA_lt hB_lt (le_of_lt hA_pos) (le_of_lt hB_pos)
    exact_mod_cast hreal
  let Φ : Fin (U + 1) × Fin (V + 1) → Fin qNat := fun w =>
    let z : ℤ := (w.1.1 : ℤ) * p₁ + (w.2.1 : ℤ) * p₂
    ⟨(z % q).toNat, by
      have hmod_nonneg : 0 ≤ z % q := Int.emod_nonneg z (ne_of_gt hq_pos)
      have hmod_lt : z % q < q := Int.emod_lt_of_pos z hq_pos
      have htoNat : ((z % q).toNat : ℤ) < (qNat : ℤ) := by
        rw [Int.toNat_of_nonneg hmod_nonneg, hqNat_cast_int]
        exact hmod_lt
      exact_mod_cast htoNat⟩
  have hfintype_lt : Fintype.card (Fin qNat) < Fintype.card (Fin (U + 1) × Fin (V + 1)) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using hcard_lt
  obtain ⟨u, v, m, huv_nz, hu_le_A, hv_le_B, hlin_real⟩ :
      ∃ u v m : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ |(u : ℝ)| ≤ A ∧ |(v : ℝ)| ≤ B ∧
        (u : ℝ) * (p₁ : ℝ) + (v : ℝ) * (p₂ : ℝ) = (q : ℝ) * (m : ℝ) := by
    obtain ⟨w₁, w₂, hw_ne, hΦ_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hfintype_lt
    let u : ℤ := (w₁.1.1 : ℤ) - (w₂.1.1 : ℤ)
    let v : ℤ := (w₁.2.1 : ℤ) - (w₂.2.1 : ℤ)
    have huv_nz : u ≠ 0 ∨ v ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hw_ne
      ext
      · have : (w₁.1.1 : ℤ) = (w₂.1.1 : ℤ) := sub_eq_zero.mp hboth.1
        exact_mod_cast this
      · have : (w₁.2.1 : ℤ) = (w₂.2.1 : ℤ) := sub_eq_zero.mp hboth.2
        exact_mod_cast this
    have hu_le_U : |u| ≤ (U : ℤ) := by
      have h1_le : w₁.1.1 ≤ U := Nat.lt_succ_iff.mp w₁.1.2
      have h2_le : w₂.1.1 ≤ U := Nat.lt_succ_iff.mp w₂.1.2
      rw [abs_le]
      constructor <;> dsimp only [u] <;> omega
    have hv_le_V : |v| ≤ (V : ℤ) := by
      have h1_le : w₁.2.1 ≤ V := Nat.lt_succ_iff.mp w₁.2.2
      have h2_le : w₂.2.1 ≤ V := Nat.lt_succ_iff.mp w₂.2.2
      rw [abs_le]
      constructor <;> dsimp only [v] <;> omega
    have hu_le_A : |(u : ℝ)| ≤ A := le_trans (by exact_mod_cast hu_le_U) hU_le
    have hv_le_B : |(v : ℝ)| ≤ B := le_trans (by exact_mod_cast hv_le_V) hV_le
    let z₁ : ℤ := (w₁.1.1 : ℤ) * p₁ + (w₁.2.1 : ℤ) * p₂
    let z₂ : ℤ := (w₂.1.1 : ℤ) * p₁ + (w₂.2.1 : ℤ) * p₂
    have hmod_eq : z₁ % q = z₂ % q := by
      have hval : (z₁ % q).toNat = (z₂ % q).toNat := congrArg Fin.val hΦ_eq
      have hto : ((z₁ % q).toNat : ℤ) = ((z₂ % q).toNat : ℤ) := by exact_mod_cast hval
      rwa [Int.toNat_of_nonneg (Int.emod_nonneg z₁ (ne_of_gt hq_pos)),
        Int.toNat_of_nonneg (Int.emod_nonneg z₂ (ne_of_gt hq_pos))] at hto
    let m : ℤ := z₁ / q - z₂ / q
    have hlin_int : u * p₁ + v * p₂ = q * m := by
      have hd1 := Int.mul_ediv_add_emod z₁ q
      have hd2 := Int.mul_ediv_add_emod z₂ q
      have hz_diff : u * p₁ + v * p₂ = z₁ - z₂ := by dsimp only [u, v, z₁, z₂]; ring
      rw [hz_diff]
      dsimp only [m]
      linarith
    exact ⟨u, v, m, huv_nz, hu_le_A, hv_le_B, by exact_mod_cast hlin_int⟩
  have hq_dist :
      (q : ℝ) * nearestIntDist ((u : ℝ) * x + (v : ℝ) * y) ≤
        |(u : ℝ)| * |(p₁ : ℝ) - (q : ℝ) * x| + |(v : ℝ)| * |(p₂ : ℝ) - (q : ℝ) * y| := by
    have hle_m : nearestIntDist ((u : ℝ) * x + (v : ℝ) * y) ≤
        |((u : ℝ) * x + (v : ℝ) * y) - (m : ℝ)| := nearestIntDist_le_abs_sub_int _ m
    have hq_pos_real : (0 : ℝ) < (q : ℝ) := by linarith
    have hid :
        (q : ℝ) * (((u : ℝ) * x + (v : ℝ) * y) - (m : ℝ)) =
          -((u : ℝ) * ((p₁ : ℝ) - (q : ℝ) * x)) - (v : ℝ) * ((p₂ : ℝ) - (q : ℝ) * y) := by
      linarith
    calc (q : ℝ) * nearestIntDist ((u : ℝ) * x + (v : ℝ) * y)
        ≤ (q : ℝ) * |((u : ℝ) * x + (v : ℝ) * y) - (m : ℝ)| :=
          mul_le_mul_of_nonneg_left hle_m (le_of_lt hq_pos_real)
      _ = |(q : ℝ) * (((u : ℝ) * x + (v : ℝ) * y) - (m : ℝ))| := by
          rw [abs_mul, abs_of_pos hq_pos_real]
      _ = |-((u : ℝ) * ((p₁ : ℝ) - (q : ℝ) * x)) - (v : ℝ) * ((p₂ : ℝ) - (q : ℝ) * y)| := by
          rw [hid]
      _ ≤ |-((u : ℝ) * ((p₁ : ℝ) - (q : ℝ) * x))| + |(v : ℝ) * ((p₂ : ℝ) - (q : ℝ) * y)| :=
          abs_sub _ _
      _ = |(u : ℝ)| * |(p₁ : ℝ) - (q : ℝ) * x| + |(v : ℝ)| * |(p₂ : ℝ) - (q : ℝ) * y| := by
          rw [abs_neg, abs_mul, abs_mul]
  let d₁ : ℝ := |(p₁ : ℝ) - (q : ℝ) * x|
  let d₂ : ℝ := |(p₂ : ℝ) - (q : ℝ) * y|
  have hprod_q :
      (q : ℝ) * (max |(u : ℝ)| 1 * max |(v : ℝ)| 1 *
        nearestIntDist ((u : ℝ) * x + (v : ℝ) * y)) ≤ (1 / 2) * η * (q : ℝ) := by
    have hstep1 :
        (q : ℝ) * (max |(u : ℝ)| 1 * max |(v : ℝ)| 1 *
          nearestIntDist ((u : ℝ) * x + (v : ℝ) * y)) ≤
          max |(u : ℝ)| 1 * max |(v : ℝ)| 1 * (|(u : ℝ)| * d₁ + |(v : ℝ)| * d₂) := by
      have hrew :
          (q : ℝ) * (max |(u : ℝ)| 1 * max |(v : ℝ)| 1 *
            nearestIntDist ((u : ℝ) * x + (v : ℝ) * y)) =
            (max |(u : ℝ)| 1 * max |(v : ℝ)| 1) *
              ((q : ℝ) * nearestIntDist ((u : ℝ) * x + (v : ℝ) * y)) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hq_dist (by positivity)
    refine le_trans hstep1 ?_
    have hexp_s1_ge1 : (1 : ℝ) ≤ Real.exp s₁ := Real.one_le_exp hs₁_nonneg
    have hexp_s2_ge1 : (1 : ℝ) ≤ Real.exp s₂ := Real.one_le_exp hs₂_nonneg
    have hAd₁ : A ^ 2 * d₁ ≤ η ^ 4 * Real.exp s₁ := by
      calc A ^ 2 * d₁ ≤ A ^ 2 * (η ^ 2 * Real.exp (-s₁)) :=
            mul_le_mul_of_nonneg_left hd₁_lt (sq_nonneg A)
        _ = η ^ 4 * (Real.exp s₁ * (Real.exp s₁ * Real.exp (-s₁))) := by dsimp [A]; ring
        _ = η ^ 4 * Real.exp s₁ := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hBd₂ : B ^ 2 * d₂ ≤ η ^ 4 * Real.exp s₂ := by
      calc B ^ 2 * d₂ ≤ B ^ 2 * (η ^ 2 * Real.exp (-s₂)) :=
            mul_le_mul_of_nonneg_left hd₂_lt (sq_nonneg B)
        _ = η ^ 4 * (Real.exp s₂ * (Real.exp s₂ * Real.exp (-s₂))) := by dsimp [B]; ring
        _ = η ^ 4 * Real.exp s₂ := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    by_cases hu0 : u = 0
    · have hv0 : v ≠ 0 := huv_nz.resolve_left (not_not.mpr hu0)
      have hv_ge1 : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs hv0
      have hmax_v : max |(v : ℝ)| 1 = |(v : ℝ)| := max_eq_left hv_ge1
      rw [hu0, Int.cast_zero, abs_zero, max_eq_right zero_le_one, zero_mul, zero_add,
        one_mul, hmax_v]
      have hv2 : |(v : ℝ)| * (|(v : ℝ)| * d₂) ≤ B ^ 2 * d₂ := by
        have hsq : |(v : ℝ)| ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith [abs_nonneg (v : ℝ)]) hv_le_B
        calc |(v : ℝ)| * (|(v : ℝ)| * d₂) = |(v : ℝ)| ^ 2 * d₂ := by ring
          _ ≤ B ^ 2 * d₂ := mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
      calc |(v : ℝ)| * (|(v : ℝ)| * d₂)
          ≤ η ^ 4 * Real.exp s₂ := le_trans hv2 hBd₂
        _ ≤ η ^ 4 * (Real.exp s₁ * Real.exp s₂) := by
            have : Real.exp s₂ ≤ Real.exp s₁ * Real.exp s₂ :=
              le_mul_of_one_le_left (le_of_lt (Real.exp_pos _)) hexp_s1_ge1
            exact mul_le_mul_of_nonneg_left this (by positivity)
        _ = η ^ 2 * (q : ℝ) := by
            rw [← hexp_sum]; ring
        _ ≤ (1 / 2) * η * (q : ℝ) := by
            exact mul_le_mul_of_nonneg_right hη2_half (by linarith)
    · by_cases hv0 : v = 0
      · have hu_ge1 : (1 : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast Int.one_le_abs hu0
        have hmax_u : max |(u : ℝ)| 1 = |(u : ℝ)| := max_eq_left hu_ge1
        rw [hv0, Int.cast_zero, abs_zero, max_eq_right zero_le_one, zero_mul, add_zero,
          mul_one, hmax_u]
        have hu2 : |(u : ℝ)| * (|(u : ℝ)| * d₁) ≤ A ^ 2 * d₁ := by
          have hsq : |(u : ℝ)| ^ 2 ≤ A ^ 2 := sq_le_sq' (by linarith [abs_nonneg (u : ℝ)]) hu_le_A
          calc |(u : ℝ)| * (|(u : ℝ)| * d₁) = |(u : ℝ)| ^ 2 * d₁ := by ring
            _ ≤ A ^ 2 * d₁ := mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
        calc |(u : ℝ)| * (|(u : ℝ)| * d₁)
            ≤ η ^ 4 * Real.exp s₁ := le_trans hu2 hAd₁
          _ ≤ η ^ 4 * (Real.exp s₁ * Real.exp s₂) := by
              have : Real.exp s₁ ≤ Real.exp s₁ * Real.exp s₂ :=
                le_mul_of_one_le_right (le_of_lt (Real.exp_pos _)) hexp_s2_ge1
              exact mul_le_mul_of_nonneg_left this (by positivity)
          _ = η ^ 2 * (q : ℝ) := by
              rw [← hexp_sum]; ring
          _ ≤ (1 / 2) * η * (q : ℝ) := by
              exact mul_le_mul_of_nonneg_right hη2_half (by linarith)
      · have hu_ge1 : (1 : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast Int.one_le_abs hu0
        have hv_ge1 : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs hv0
        rw [max_eq_left hu_ge1, max_eq_left hv_ge1]
        have hterm1 : |(u : ℝ)| ^ 2 * |(v : ℝ)| * d₁ ≤ (A ^ 2 * d₁) * B := by
          have hsq : |(u : ℝ)| ^ 2 ≤ A ^ 2 := sq_le_sq' (by linarith [abs_nonneg (u : ℝ)]) hu_le_A
          have h12 : |(u : ℝ)| ^ 2 * d₁ ≤ A ^ 2 * d₁ :=
            mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
          calc |(u : ℝ)| ^ 2 * |(v : ℝ)| * d₁
              = (|(u : ℝ)| ^ 2 * d₁) * |(v : ℝ)| := by ring
            _ ≤ (A ^ 2 * d₁) * B :=
                mul_le_mul h12 hv_le_B (abs_nonneg _) (mul_nonneg (sq_nonneg A) (abs_nonneg _))
        have hterm2 : |(u : ℝ)| * |(v : ℝ)| ^ 2 * d₂ ≤ A * (B ^ 2 * d₂) := by
          have hsq : |(v : ℝ)| ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith [abs_nonneg (v : ℝ)]) hv_le_B
          have h12 : |(v : ℝ)| ^ 2 * d₂ ≤ B ^ 2 * d₂ :=
            mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
          calc |(u : ℝ)| * |(v : ℝ)| ^ 2 * d₂
              = |(u : ℝ)| * (|(v : ℝ)| ^ 2 * d₂) := by ring
            _ ≤ A * (B ^ 2 * d₂) :=
                mul_le_mul hu_le_A h12 (by positivity) (le_of_lt hA_pos)
        calc |(u : ℝ)| * |(v : ℝ)| * (|(u : ℝ)| * d₁ + |(v : ℝ)| * d₂)
            = |(u : ℝ)| ^ 2 * |(v : ℝ)| * d₁ + |(u : ℝ)| * |(v : ℝ)| ^ 2 * d₂ := by ring
          _ ≤ (A ^ 2 * d₁) * B + A * (B ^ 2 * d₂) := add_le_add hterm1 hterm2
          _ ≤ (η ^ 4 * Real.exp s₁) * B + A * (η ^ 4 * Real.exp s₂) :=
              add_le_add
                (mul_le_mul_of_nonneg_right hAd₁ (le_of_lt hB_pos))
                (mul_le_mul_of_nonneg_left hBd₂ (le_of_lt hA_pos))
          _ = 2 * η ^ 3 * ((η * Real.exp s₁) * (η * Real.exp s₂)) := by dsimp [A, B]; ring
          _ = 2 * η ^ 3 * (q : ℝ) := by rw [hexp_sum]
          _ ≤ (1 / 2) * η * (q : ℝ) := by
              exact mul_le_mul_of_nonneg_right hη3_half (by linarith)
  refine ⟨u, v, huv_nz, ?_⟩
  have hlt_q :
      (q : ℝ) * (max |(u : ℝ)| 1 * max |(v : ℝ)| 1 *
        nearestIntDist ((u : ℝ) * x + (v : ℝ) * y)) < (q : ℝ) * η := by
    have hhalf_lt : (1 / 2) * η * (q : ℝ) < (q : ℝ) * η := by
      have h1 : (1 / 2) * η < η := by linarith
      calc (1 / 2) * η * (q : ℝ) < η * (q : ℝ) := mul_lt_mul_of_pos_right h1 (by linarith)
        _ = (q : ℝ) * η := mul_comm _ _
    exact lt_of_le_of_lt hprod_q hhalf_lt
  exact lt_of_mul_lt_mul_left hlt_q (by linarith)

/-- **Primal-to-Dual Multiplicative Transference**:
for every `(x, y) ∈ ℝ²`, `LittlewoodPair x y → DualLittlewoodPair x y`. -/
theorem littlewoodPair_to_dualLittlewoodPair {x y : ℝ} (hxy : LittlewoodPair x y) :
    DualLittlewoodPair x y := by
  intro ε hε N
  by_cases hdep : ∃ u₀ v₀ : ℤ, (u₀ ≠ 0 ∨ v₀ ≠ 0) ∧
      nearestIntDist ((u₀ : ℝ) * x + (v₀ : ℝ) * y) = 0
  · rcases hdep with ⟨u₀, v₀, hnz₀, hdist₀⟩
    let k : ℕ := max N 1
    have hk1 : 1 ≤ k := le_max_right N 1
    have hkN : N ≤ k := le_max_left N 1
    let u : ℤ := (k : ℤ) * u₀
    let v : ℤ := (k : ℤ) * v₀
    have hmax_ge1 : 1 ≤ max u₀.natAbs v₀.natAbs := by
      rcases hnz₀ with hu | hv
      · exact le_trans (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hu)) (le_max_left _ _)
      · exact le_trans (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hv)) (le_max_right _ _)
    have hN_le : N ≤ max u.natAbs v.natAbs := by
      have hu_abs : u.natAbs = k * u₀.natAbs := by
        dsimp [u]; rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hv_abs : v.natAbs = k * v₀.natAbs := by
        dsimp [v]; rw [Int.natAbs_mul, Int.natAbs_natCast]
      rw [hu_abs, hv_abs]
      rcases le_total u₀.natAbs v₀.natAbs with hle | hle
      · rw [max_eq_right (Nat.mul_le_mul_left k hle)]
        have : 1 ≤ v₀.natAbs := by rwa [max_eq_right hle] at hmax_ge1
        exact le_trans hkN (Nat.le_mul_of_pos_right k this)
      · rw [max_eq_left (Nat.mul_le_mul_left k hle)]
        have : 1 ≤ u₀.natAbs := by rwa [max_eq_left hle] at hmax_ge1
        exact le_trans hkN (Nat.le_mul_of_pos_right k this)
    have huv_nz : u ≠ 0 ∨ v ≠ 0 := by
      have hk_ne : (k : ℤ) ≠ 0 := by omega
      rcases hnz₀ with hu | hv
      · exact Or.inl (mul_ne_zero hk_ne hu)
      · exact Or.inr (mul_ne_zero hk_ne hv)
    have hdist0 : nearestIntDist ((u : ℝ) * x + (v : ℝ) * y) = 0 := by
      apply le_antisymm _ (nearestIntDist_nonneg _)
      have hrew : (u : ℝ) * x + (v : ℝ) * y = (k : ℝ) * ((u₀ : ℝ) * x + (v₀ : ℝ) * y) := by
        dsimp [u, v]; push_cast; ring
      rw [hrew]
      calc nearestIntDist ((k : ℝ) * ((u₀ : ℝ) * x + (v₀ : ℝ) * y))
          ≤ (k : ℝ) * nearestIntDist ((u₀ : ℝ) * x + (v₀ : ℝ) * y) := nearestIntDist_nat_mul_le k _
        _ = 0 := by rw [hdist₀, mul_zero]
    refine ⟨u, v, hN_le, huv_nz, ?_⟩
    rw [hdist0, mul_zero]
    exact hε
  · have hpos_all : ∀ u₀ v₀ : ℤ, (u₀ ≠ 0 ∨ v₀ ≠ 0) →
        0 < max |(u₀ : ℝ)| 1 * max |(v₀ : ℝ)| 1 *
          nearestIntDist ((u₀ : ℝ) * x + (v₀ : ℝ) * y) := by
      intro u₀ v₀ hnz₀
      have hne : nearestIntDist ((u₀ : ℝ) * x + (v₀ : ℝ) * y) ≠ 0 :=
        fun h0 => hdep ⟨u₀, v₀, hnz₀, h0⟩
      have hd_pos : 0 < nearestIntDist ((u₀ : ℝ) * x + (v₀ : ℝ) * y) :=
        lt_of_le_of_ne (nearestIntDist_nonneg _) (Ne.symm hne)
      exact mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
        (lt_of_lt_of_le zero_lt_one (le_max_right _ _))) hd_pos
    let g : ℤ × ℤ → ℝ := fun p =>
      max |(p.1 : ℝ)| 1 * max |(p.2 : ℝ)| 1 * nearestIntDist ((p.1 : ℝ) * x + (p.2 : ℝ) * y)
    by_cases hN1 : 1 ≤ N
    · let B : Finset (ℤ × ℤ) :=
        ((Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ (Finset.Icc (-(N : ℤ)) (N : ℤ))).filter
          (fun p => p.1 ≠ 0 ∨ p.2 ≠ 0)
      have hB_ne : B.Nonempty := by
        refine ⟨(1, 0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, Or.inl one_ne_zero⟩⟩
        · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hinf_pos : 0 < B.inf' hB_ne g := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        exact hpos_all p.1 p.2 (Finset.mem_filter.mp hp).2
      let μ : ℝ := min ε (B.inf' hB_ne g)
      have hμ_pos : 0 < μ := lt_min hε hinf_pos
      let η : ℝ := min (1 / 2) μ
      have hη_pos : 0 < η := lt_min (by norm_num) hμ_pos
      have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
      have hη_le_μ : η ≤ μ := min_le_right _ _
      have hcone := (littlewoodPair_iff_sl3_positive_cone x y).mp hxy (η ^ 2) (sq_pos_of_pos hη_pos)
      rcases hcone with ⟨t₁, t₂, q₀, p₁₀, p₂₀, ht₁, ht₂, hnz, h0, h1, h2⟩
      rcases exists_dual_of_sl3_witness hη_pos hη_le_half ht₁ ht₂ hnz h0 h1 h2 with
        ⟨u, v, huv_nz, hlt_η⟩
      have hlt_μ : g (u, v) < μ := lt_of_lt_of_le hlt_η hη_le_μ
      have hN_le : N ≤ max u.natAbs v.natAbs := by
        by_contra hlt_N
        have hu_abs : u.natAbs < N := lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge hlt_N)
        have hv_abs : v.natAbs < N := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hlt_N)
        have hmem : (u, v) ∈ B := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, huv_nz⟩
          · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hge : B.inf' hB_ne g ≤ g (u, v) := Finset.inf'_le g hmem
        have hμ_le : μ ≤ B.inf' hB_ne g := min_le_right _ _
        linarith
      exact ⟨u, v, hN_le, huv_nz, lt_of_lt_of_le hlt_μ (min_le_left _ _)⟩
    · have hN0 : N = 0 := by omega
      subst hN0
      let η : ℝ := min (1 / 2) ε
      have hη_pos : 0 < η := lt_min (by norm_num) hε
      have hcone := (littlewoodPair_iff_sl3_positive_cone x y).mp hxy (η ^ 2) (sq_pos_of_pos hη_pos)
      rcases hcone with ⟨t₁, t₂, q₀, p₁₀, p₂₀, ht₁, ht₂, hnz, h0, h1, h2⟩
      rcases exists_dual_of_sl3_witness hη_pos (min_le_left _ _) ht₁ ht₂ hnz h0 h1 h2 with
        ⟨u, v, huv_nz, hlt_η⟩
      exact ⟨u, v, Nat.zero_le _, huv_nz, lt_of_lt_of_le hlt_η (min_le_right _ _)⟩

/-! ## Section 3: Dual-to-Primal Multiplicative Transference & Universal Equivalence -/

private lemma exists_primal_of_oriented_dual {x' y' ε' : ℝ} {u v : ℤ}
    (hε' : 0 < ε') (hv1 : 1 ≤ v) (hvu : v ≤ |u|)
    (hΔ_pos : 0 < nearestIntDist ((u : ℝ) * x' + (v : ℝ) * y'))
    (hprod : |(u : ℝ)| * (v : ℝ) * nearestIntDist ((u : ℝ) * x' + (v : ℝ) * y') <
      (min ε' 1 / 4) ^ 2) :
    ∃ q : ℕ, 1 ≤ q ∧
      (q : ℝ) * nearestIntDist ((q : ℝ) * x') * nearestIntDist ((q : ℝ) * y') < ε' := by
  let Δ : ℝ := nearestIntDist ((u : ℝ) * x' + (v : ℝ) * y')
  let m₀ : ℤ := round ((u : ℝ) * x' + (v : ℝ) * y')
  let δ₀ : ℝ := (u : ℝ) * x' + (v : ℝ) * y' - (m₀ : ℝ)
  have hδ₀_abs : |δ₀| = Δ := rfl
  let η : ℝ := min ε' 1 / 4
  have hη_pos : 0 < η := div_pos (lt_min hε' zero_lt_one) (by norm_num)
  have hη_le_quarter : η ≤ 1 / 4 := by
    dsimp [η]
    have : min ε' 1 ≤ 1 := min_le_right _ _
    linarith
  have hη_le_eps : 3 * η < ε' := by
    dsimp [η]
    have : min ε' 1 ≤ ε' := min_le_left _ _
    linarith
  have hv_ge1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
  have hv_pos : (0 : ℝ) < (v : ℝ) := by linarith
  have hvu_real : (v : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast hvu
  have hu_ge1 : (1 : ℝ) ≤ |(u : ℝ)| := le_trans hv_ge1 hvu_real
  have hvΔ_pos : 0 < (v : ℝ) * Δ := mul_pos hv_pos hΔ_pos
  have huvΔ_pos : 0 < |(u : ℝ)| * (v : ℝ) * Δ := mul_pos (by positivity) hΔ_pos
  let S : ℝ := Real.sqrt (|(u : ℝ)| / ((v : ℝ) * Δ))
  let P : ℝ := Real.sqrt (|(u : ℝ)| * (v : ℝ) * Δ)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (div_pos (by linarith) hvΔ_pos)
  have hP_pos : 0 < P := Real.sqrt_pos.mpr huvΔ_pos
  have hP_lt_η : P < η := by
    calc P = Real.sqrt (|(u : ℝ)| * (v : ℝ) * Δ) := rfl
      _ < Real.sqrt (η ^ 2) := Real.sqrt_lt_sqrt (le_of_lt huvΔ_pos) hprod
      _ = η := Real.sqrt_sq (le_of_lt hη_pos)
  have hS_ge1 : (1 : ℝ) ≤ S := by
    have hdiv_ge1 : (1 : ℝ) ≤ |(u : ℝ)| / ((v : ℝ) * Δ) := by
      rw [one_le_div hvΔ_pos]
      have hη2_le : η ^ 2 ≤ 1 := by nlinarith
      have hprod' : |(u : ℝ)| * (v : ℝ) * Δ < η ^ 2 := hprod
      have hmul_le : (v : ℝ) * Δ ≤ |(u : ℝ)| * (v : ℝ) * Δ := by
        have := le_mul_of_one_le_left (le_of_lt hvΔ_pos) hu_ge1
        linarith
      linarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ S := Real.sqrt_le_sqrt hdiv_ge1
  have hv_ne : (v : ℝ) ≠ 0 := ne_of_gt hv_pos
  have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
  have hS_vΔ : S * ((v : ℝ) * Δ) = P := by
    have h1_nn : 0 ≤ S * ((v : ℝ) * Δ) := mul_nonneg (le_of_lt hS_pos) (le_of_lt hvΔ_pos)
    have h2_nn : 0 ≤ P := le_of_lt hP_pos
    apply (sq_eq_sq₀ h1_nn h2_nn).mp
    calc (S * ((v : ℝ) * Δ)) ^ 2
        = S ^ 2 * ((v : ℝ) * Δ) ^ 2 := by ring
      _ = (|(u : ℝ)| / ((v : ℝ) * Δ)) * ((v : ℝ) * Δ) ^ 2 := by
          rw [Real.sq_sqrt (le_of_lt (div_pos (by linarith) hvΔ_pos))]
      _ = |(u : ℝ)| * (v : ℝ) * Δ := by
          field_simp [hv_ne, hΔ_ne]
      _ = P ^ 2 := (Real.sq_sqrt (le_of_lt huvΔ_pos)).symm
  have hu_eq_SP : |(u : ℝ)| = S * P := by
    have h1_nn : 0 ≤ |(u : ℝ)| := abs_nonneg _
    have h2_nn : 0 ≤ S * P := mul_nonneg (le_of_lt hS_pos) (le_of_lt hP_pos)
    apply (sq_eq_sq₀ h1_nn h2_nn).mp
    calc |(u : ℝ)| ^ 2
        = (|(u : ℝ)| / ((v : ℝ) * Δ)) * (|(u : ℝ)| * (v : ℝ) * Δ) := by
          field_simp [hv_ne, hΔ_ne]
      _ = S ^ 2 * P ^ 2 := by
          rw [Real.sq_sqrt (le_of_lt (div_pos (by linarith) hvΔ_pos)),
            Real.sq_sqrt (le_of_lt huvΔ_pos)]
      _ = (S * P) ^ 2 := by ring
  let K : ℕ := ⌊S⌋₊
  have hK1 : 1 ≤ K := Nat.le_floor (by simpa using hS_ge1)
  have hK_ge1_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hK_pos_real : (0 : ℝ) < (K : ℝ) := by linarith
  have hK_le_S : (K : ℝ) ≤ S := Nat.floor_le (le_of_lt hS_pos)
  have hS_lt_2K : S < 2 * (K : ℝ) := by
    have hlt1 : S < (K : ℝ) + 1 := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one S
    linarith
  let vNat : ℕ := v.toNat
  have hvNat_int : (vNat : ℤ) = v := Int.toNat_of_nonneg (by omega)
  have hvNat_real : (vNat : ℝ) = (v : ℝ) := by exact_mod_cast hvNat_int
  have hvNat_pos : 0 < vNat := by
    have : (0 : ℤ) < (vNat : ℤ) := by rw [hvNat_int]; omega
    exact_mod_cast this
  let R : ℕ → ℤ := fun n => (n : ℤ) * m₀ - u * ⌊(n : ℝ) * x'⌋
  let Ψ : Fin (K * vNat + 1) → Fin K × Fin vNat := fun w =>
    (⟨⌊(K : ℝ) * Int.fract ((w.1 : ℝ) * x')⌋₊, by
        rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg K) (Int.fract_nonneg _))]
        exact mul_lt_of_lt_one_right hK_pos_real (Int.fract_lt_one _)⟩,
     ⟨(R w.1 % v).toNat, by
        have hnn : 0 ≤ R w.1 % v := Int.emod_nonneg _ (by omega)
        have hlt : R w.1 % v < v := Int.emod_lt_of_pos _ (by omega)
        have hto : ((R w.1 % v).toNat : ℤ) < (vNat : ℤ) := by
          rw [Int.toNat_of_nonneg hnn, hvNat_int]; exact hlt
        exact_mod_cast hto⟩)
  have hcard_lt : Fintype.card (Fin K × Fin vNat) < Fintype.card (Fin (K * vNat + 1)) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  obtain ⟨w₁, w₂, hw_ne, hΨ_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt Ψ hcard_lt
  have hw_val_ne : w₁.1 ≠ w₂.1 := fun h => hw_ne (Fin.ext h)
  let i : ℕ := if w₁.1 < w₂.1 then w₂.1 else w₁.1
  let j : ℕ := if w₁.1 < w₂.1 then w₁.1 else w₂.1
  have hji : j < i := by
    dsimp [i, j]
    split_ifs with hlt
    · exact hlt
    · exact lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hw_val_ne)
  have hi_le : i ≤ K * vNat := by
    dsimp [i]
    split_ifs
    · exact Nat.lt_succ_iff.mp w₂.2
    · exact Nat.lt_succ_iff.mp w₁.2
  have hbin_eq :
      ⌊(K : ℝ) * Int.fract ((i : ℝ) * x')⌋₊ = ⌊(K : ℝ) * Int.fract ((j : ℝ) * x')⌋₊ := by
    have h1 : ⌊(K : ℝ) * Int.fract ((w₁.1 : ℝ) * x')⌋₊ =
        ⌊(K : ℝ) * Int.fract ((w₂.1 : ℝ) * x')⌋₊ :=
      congrArg (fun p => p.1.1) hΨ_eq
    dsimp [i, j]
    split_ifs
    · exact h1.symm
    · exact h1
  have hmod_eq : R i % v = R j % v := by
    have h2 : (R w₁.1 % v).toNat = (R w₂.1 % v).toNat :=
      congrArg (fun p => p.2.1) hΨ_eq
    have h2z : ((R w₁.1 % v).toNat : ℤ) = ((R w₂.1 % v).toNat : ℤ) := by exact_mod_cast h2
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))] at h2z
    dsimp [i, j]
    split_ifs
    · exact h2z.symm
    · exact h2z
  let q : ℕ := i - j
  have hq1 : 1 ≤ q := by dsimp [q]; omega
  have hq_le : q ≤ K * vNat := by dsimp [q]; omega
  have hq_real_le : (q : ℝ) ≤ (K : ℝ) * (v : ℝ) := by
    have h1 : (q : ℝ) ≤ ((K * vNat : ℕ) : ℝ) := by exact_mod_cast hq_le
    rwa [Nat.cast_mul, hvNat_real] at h1
  have hq_real_eq : (q : ℝ) = (i : ℝ) - (j : ℝ) := by
    dsimp [q]; rw [Nat.cast_sub (le_of_lt hji)]
  have hq_int_eq : (q : ℤ) = (i : ℤ) - (j : ℤ) := by
    dsimp [q]; omega
  let p₁ : ℤ := ⌊(i : ℝ) * x'⌋ - ⌊(j : ℝ) * x'⌋
  have hp₁_real : (p₁ : ℝ) = (⌊(i : ℝ) * x'⌋ : ℝ) - (⌊(j : ℝ) * x'⌋ : ℝ) := by
    dsimp only [p₁]; rw [Int.cast_sub]
  let θ : ℝ := (q : ℝ) * x' - (p₁ : ℝ)
  have hθ_fract : θ = Int.fract ((i : ℝ) * x') - Int.fract ((j : ℝ) * x') := by
    have hi_f := Int.floor_add_fract ((i : ℝ) * x')
    have hj_f := Int.floor_add_fract ((j : ℝ) * x')
    dsimp only [θ]
    rw [hq_real_eq, hp₁_real]
    linarith
  have hKθ_lt1 : (K : ℝ) * |θ| < 1 := by
    let b : ℕ := ⌊(K : ℝ) * Int.fract ((i : ℝ) * x')⌋₊
    have hi_lo : (b : ℝ) ≤ (K : ℝ) * Int.fract ((i : ℝ) * x') :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (Int.fract_nonneg _))
    have hi_hi : (K : ℝ) * Int.fract ((i : ℝ) * x') < (b : ℝ) + 1 := by
      simpa [b, Nat.cast_add, Nat.cast_one] using
        Nat.lt_floor_add_one ((K : ℝ) * Int.fract ((i : ℝ) * x'))
    have hj_lo : (b : ℝ) ≤ (K : ℝ) * Int.fract ((j : ℝ) * x') := by
      have : (⌊(K : ℝ) * Int.fract ((j : ℝ) * x')⌋₊ : ℝ) ≤
          (K : ℝ) * Int.fract ((j : ℝ) * x') :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (Int.fract_nonneg _))
      rwa [← hbin_eq] at this
    have hj_hi : (K : ℝ) * Int.fract ((j : ℝ) * x') < (b : ℝ) + 1 := by
      have : (K : ℝ) * Int.fract ((j : ℝ) * x') <
          (⌊(K : ℝ) * Int.fract ((j : ℝ) * x')⌋₊ : ℝ) + 1 := by
        simpa [Nat.cast_add, Nat.cast_one] using
          Nat.lt_floor_add_one ((K : ℝ) * Int.fract ((j : ℝ) * x'))
      rwa [← hbin_eq] at this
    have habs_lt1 : |(K : ℝ) * θ| < 1 := by
      rw [hθ_fract, mul_sub, abs_lt]
      constructor <;> linarith
    rwa [abs_mul, abs_of_pos hK_pos_real] at habs_lt1
  have hθ_lt_invK : |θ| < 1 / (K : ℝ) := by
    rw [lt_div_iff₀' hK_pos_real]
    exact hKθ_lt1
  have hqx_le_v : (q : ℝ) * nearestIntDist ((q : ℝ) * x') ≤ (v : ℝ) := by
    have hdist_le_θ : nearestIntDist ((q : ℝ) * x') ≤ |θ| :=
      nearestIntDist_le_abs_sub_int ((q : ℝ) * x') p₁
    have hmulK :
        (K : ℝ) * ((q : ℝ) * nearestIntDist ((q : ℝ) * x')) ≤ (K : ℝ) * (v : ℝ) := by
      calc (K : ℝ) * ((q : ℝ) * nearestIntDist ((q : ℝ) * x'))
          ≤ (K : ℝ) * ((K : ℝ) * (v : ℝ) * |θ|) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hK_pos_real)
            exact mul_le_mul hq_real_le hdist_le_θ (nearestIntDist_nonneg _) (by positivity)
        _ = (K : ℝ) * (v : ℝ) * ((K : ℝ) * |θ|) := by ring
        _ ≤ (K : ℝ) * (v : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (le_of_lt hKθ_lt1) (by positivity)
        _ = (K : ℝ) * (v : ℝ) := mul_one _
    exact le_of_mul_le_mul_left hmulK hK_pos_real
  let p₂ : ℤ := R i / v - R j / v
  have hvp₂_int : v * p₂ = (q : ℤ) * m₀ - u * p₁ := by
    have hd1 := Int.mul_ediv_add_emod (R i) v
    have hd2 := Int.mul_ediv_add_emod (R j) v
    have hR_diff : R i - R j = (q : ℤ) * m₀ - u * p₁ := by
      dsimp only [R, p₁]
      rw [hq_int_eq]
      ring
    have hdiv_diff : v * p₂ = R i - R j := by
      dsimp only [p₂]
      linarith
    exact hdiv_diff.trans hR_diff
  have hvp₂_real : (v : ℝ) * (p₂ : ℝ) = (q : ℝ) * (m₀ : ℝ) - (u : ℝ) * (p₁ : ℝ) := by
    have hcast := congrArg (fun z : ℤ => (z : ℝ)) hvp₂_int
    push_cast at hcast
    exact hcast
  have hvqy_le :
      (v : ℝ) * nearestIntDist ((q : ℝ) * y') ≤ (q : ℝ) * Δ + |(u : ℝ)| * |θ| := by
    have hdist_p₂ : nearestIntDist ((q : ℝ) * y') ≤ |(q : ℝ) * y' - (p₂ : ℝ)| :=
      nearestIntDist_le_abs_sub_int _ p₂
    have hid :
        (v : ℝ) * ((q : ℝ) * y' - (p₂ : ℝ)) = (q : ℝ) * δ₀ - (u : ℝ) * θ := by
      dsimp only [δ₀, θ]
      linarith
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    calc (v : ℝ) * nearestIntDist ((q : ℝ) * y')
        ≤ (v : ℝ) * |(q : ℝ) * y' - (p₂ : ℝ)| :=
          mul_le_mul_of_nonneg_left hdist_p₂ (le_of_lt hv_pos)
      _ = |(v : ℝ) * ((q : ℝ) * y' - (p₂ : ℝ))| := by
          rw [abs_mul, abs_of_pos hv_pos]
      _ = |(q : ℝ) * δ₀ - (u : ℝ) * θ| := by rw [hid]
      _ ≤ |(q : ℝ) * δ₀| + |(u : ℝ) * θ| := abs_sub _ _
      _ = (q : ℝ) * Δ + |(u : ℝ)| * |θ| := by
          rw [abs_mul, abs_of_nonneg hq_nn, hδ₀_abs, abs_mul]
  have htriple_le :
      (q : ℝ) * nearestIntDist ((q : ℝ) * x') * nearestIntDist ((q : ℝ) * y') ≤
        (q : ℝ) * Δ + |(u : ℝ)| * |θ| := by
    have hmul_v :
        (v : ℝ) * ((q : ℝ) * nearestIntDist ((q : ℝ) * x') * nearestIntDist ((q : ℝ) * y')) ≤
          (v : ℝ) * ((q : ℝ) * Δ + |(u : ℝ)| * |θ|) := by
      calc (v : ℝ) * ((q : ℝ) * nearestIntDist ((q : ℝ) * x') * nearestIntDist ((q : ℝ) * y'))
          = ((q : ℝ) * nearestIntDist ((q : ℝ) * x')) *
              ((v : ℝ) * nearestIntDist ((q : ℝ) * y')) := by ring
        _ ≤ (v : ℝ) * ((q : ℝ) * Δ + |(u : ℝ)| * |θ|) :=
            mul_le_mul hqx_le_v hvqy_le (mul_nonneg (le_of_lt hv_pos) (nearestIntDist_nonneg _)) (le_of_lt hv_pos)
    exact le_of_mul_le_mul_left hmul_v hv_pos
  have hterm1_lt : (q : ℝ) * Δ < η := by
    calc (q : ℝ) * Δ ≤ ((K : ℝ) * (v : ℝ)) * Δ :=
          mul_le_mul_of_nonneg_right hq_real_le (le_of_lt hΔ_pos)
      _ = (K : ℝ) * ((v : ℝ) * Δ) := by ring
      _ ≤ S * ((v : ℝ) * Δ) := mul_le_mul_of_nonneg_right hK_le_S (le_of_lt hvΔ_pos)
      _ = P := hS_vΔ
      _ < η := hP_lt_η
  have hterm2_lt : |(u : ℝ)| * |θ| < 2 * η := by
    calc |(u : ℝ)| * |θ|
        < |(u : ℝ)| * (1 / (K : ℝ)) :=
          mul_lt_mul_of_pos_left hθ_lt_invK (by linarith)
      _ = (S * P) / (K : ℝ) := by rw [hu_eq_SP]; ring
      _ < (2 * (K : ℝ) * P) / (K : ℝ) := by
          apply div_lt_div_of_pos_right _ hK_pos_real
          exact mul_lt_mul_of_pos_right hS_lt_2K hP_pos
      _ = 2 * P := by
          have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos_real
          field_simp [hK_ne]
      _ < 2 * η := by linarith
  refine ⟨q, hq1, ?_⟩
  linarith

/-- **Dual-to-Primal Multiplicative Transference**:
for every `(x, y) ∈ ℝ²`, `DualLittlewoodPair x y → LittlewoodPair x y`. -/
theorem dualLittlewoodPair_to_littlewoodPair {x y : ℝ} (hdual : DualLittlewoodPair x y) :
    LittlewoodPair x y := by
  by_cases hx : IsBadlyApproxReal x
  · by_cases hy : IsBadlyApproxReal y
    · by_cases hdep : ∃ a b c : ℚ, (a ≠ 0 ∨ b ≠ 0) ∧ (a : ℝ) * x + (b : ℝ) * y + (c : ℝ) = 0
      · rcases hdep with ⟨a, b, c, hab, hrel⟩
        exact littlewoodPair_of_rat_linear_dependent hab hrel
      · have hsmall_all : ∀ ε' : ℝ, 0 < ε' →
            ∃ q : ℕ, 1 ≤ q ∧
              (q : ℝ) * nearestIntDist ((q : ℝ) * x) * nearestIntDist ((q : ℝ) * y) < ε' := by
          rcases hx with ⟨c₁, hc₁, hbad₁⟩
          rcases hy with ⟨c₂, hc₂, hbad₂⟩
          let c : ℝ := min c₁ c₂
          have hc_pos : 0 < c := lt_min hc₁ hc₂
          intro ε' hε'
          let ε₁ : ℝ := min c ((min ε' 1 / 4) ^ 2)
          have hε₁_pos : 0 < ε₁ :=
            lt_min hc_pos (sq_pos_of_pos (div_pos (lt_min hε' zero_lt_one) (by norm_num)))
          rcases hdual ε₁ hε₁_pos 1 with ⟨u₀, v₀, _, hnz₀, hlt₀⟩
          have hu₀_ne : u₀ ≠ 0 := by
            intro hu0
            subst hu0
            have hv₀_ne : v₀ ≠ 0 := hnz₀.resolve_left (fun h => h rfl)
            have hv_ge1 : 1 ≤ v₀.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hv₀_ne)
            have hv_real_ge1 : (1 : ℝ) ≤ |(v₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hv₀_ne
            have habs_eq : |(v₀ : ℝ)| = (v₀.natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            have hdist_eq : nearestIntDist ((0 : ℝ) * x + (v₀ : ℝ) * y) =
                nearestIntDist ((v₀.natAbs : ℝ) * y) := by
              rw [zero_mul, zero_add, nearestIntDist_natAbs_mul]
            have hge_c₂ : c₂ ≤ max |(0 : ℝ)| 1 * max |(v₀ : ℝ)| 1 *
                nearestIntDist (((0 : ℤ) : ℝ) * x + (v₀ : ℝ) * y) := by
              rw [Int.cast_zero, abs_zero, max_eq_right zero_le_one, one_mul,
                max_eq_left hv_real_ge1, habs_eq, hdist_eq]
              exact hbad₂ v₀.natAbs hv_ge1
            have hε₁_le_c : ε₁ ≤ c := min_le_left _ _
            have hlt₀' : max |(0 : ℝ)| 1 * max |(v₀ : ℝ)| 1 *
                nearestIntDist (((0 : ℤ) : ℝ) * x + (v₀ : ℝ) * y) < ε₁ := by
              simpa using hlt₀
            linarith [le_trans (min_le_right c₁ c₂) hge_c₂]
          have hv₀_ne : v₀ ≠ 0 := by
            intro hv0
            subst hv0
            have hu_ge1 : 1 ≤ u₀.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hu₀_ne)
            have hu_real_ge1 : (1 : ℝ) ≤ |(u₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hu₀_ne
            have habs_eq : |(u₀ : ℝ)| = (u₀.natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            have hdist_eq : nearestIntDist ((u₀ : ℝ) * x + (0 : ℝ) * y) =
                nearestIntDist ((u₀.natAbs : ℝ) * x) := by
              rw [zero_mul, add_zero, nearestIntDist_natAbs_mul]
            have hge_c₁ : c₁ ≤ max |(u₀ : ℝ)| 1 * max |(0 : ℝ)| 1 *
                nearestIntDist ((u₀ : ℝ) * x + ((0 : ℤ) : ℝ) * y) := by
              rw [Int.cast_zero, abs_zero, max_eq_right zero_le_one, mul_one,
                max_eq_left hu_real_ge1, habs_eq, hdist_eq]
              exact hbad₁ u₀.natAbs hu_ge1
            have hε₁_le_c : ε₁ ≤ c := min_le_left _ _
            have hlt₀' : max |(u₀ : ℝ)| 1 * max |(0 : ℝ)| 1 *
                nearestIntDist ((u₀ : ℝ) * x + ((0 : ℤ) : ℝ) * y) < ε₁ := by
              simpa using hlt₀
            linarith [le_trans (min_le_left c₁ c₂) hge_c₁]
          have hΔ₀_pos : 0 < nearestIntDist ((u₀ : ℝ) * x + (v₀ : ℝ) * y) := by
            have hne : nearestIntDist ((u₀ : ℝ) * x + (v₀ : ℝ) * y) ≠ 0 := by
              intro h0
              apply hdep
              let m₀ : ℤ := round ((u₀ : ℝ) * x + (v₀ : ℝ) * y)
              have heq_m₀ : (u₀ : ℝ) * x + (v₀ : ℝ) * y - (m₀ : ℝ) = 0 :=
                sub_eq_zero.mpr (sub_eq_zero.mp (abs_eq_zero.mp h0))
              refine ⟨(u₀ : ℚ), (v₀ : ℚ), (-m₀ : ℚ), Or.inl (by exact_mod_cast hu₀_ne), ?_⟩
              push_cast
              linarith
            exact lt_of_le_of_ne (nearestIntDist_nonneg _) (Ne.symm hne)
          have hu₀_ge1 : (1 : ℝ) ≤ |(u₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hu₀_ne
          have hv₀_ge1 : (1 : ℝ) ≤ |(v₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hv₀_ne
          have hprod₀ :
              |(u₀ : ℝ)| * |(v₀ : ℝ)| * nearestIntDist ((u₀ : ℝ) * x + (v₀ : ℝ) * y) <
                (min ε' 1 / 4) ^ 2 := by
            have hrew : max |(u₀ : ℝ)| 1 * max |(v₀ : ℝ)| 1 = |(u₀ : ℝ)| * |(v₀ : ℝ)| := by
              rw [max_eq_left hu₀_ge1, max_eq_left hv₀_ge1]
            rw [← hrew]
            exact lt_of_lt_of_le hlt₀ (min_le_right _ _)
          rcases le_total |v₀| |u₀| with hvu | huv
          · let u : ℤ := if 0 ≤ v₀ then u₀ else -u₀
            let v : ℤ := if 0 ≤ v₀ then v₀ else -v₀
            have hv1 : 1 ≤ v := by
              have : 1 ≤ |v₀| := Int.one_le_abs hv₀_ne
              dsimp [v]; split_ifs with hge
              · rwa [abs_of_nonneg hge] at this
              · rwa [abs_of_neg (lt_of_not_ge hge)] at this
            have hv_eq_abs : v = |v₀| := by
              dsimp [v]; split_ifs with hge
              · exact (abs_of_nonneg hge).symm
              · exact (abs_of_neg (lt_of_not_ge hge)).symm
            have hu_abs_eq : |u| = |u₀| := by
              dsimp [u]; split_ifs <;> simp
            have hvu' : v ≤ |u| := by rwa [hv_eq_abs, hu_abs_eq]
            have hdist_eq :
                nearestIntDist ((u : ℝ) * x + (v : ℝ) * y) =
                  nearestIntDist ((u₀ : ℝ) * x + (v₀ : ℝ) * y) := by
              dsimp [u, v]
              split_ifs
              · rfl
              · push_cast
                rw [show -(u₀ : ℝ) * x + -(v₀ : ℝ) * y = -((u₀ : ℝ) * x + (v₀ : ℝ) * y) by ring,
                  nearestIntDist_neg]
            have hu_real_abs : |(u : ℝ)| = |(u₀ : ℝ)| := by exact_mod_cast hu_abs_eq
            have hv_real_eq : (v : ℝ) = |(v₀ : ℝ)| := by exact_mod_cast hv_eq_abs
            have hΔ_pos : 0 < nearestIntDist ((u : ℝ) * x + (v : ℝ) * y) := by
              rwa [hdist_eq]
            have hprod :
                |(u : ℝ)| * (v : ℝ) * nearestIntDist ((u : ℝ) * x + (v : ℝ) * y) <
                  (min ε' 1 / 4) ^ 2 := by
              rwa [hdist_eq, hu_real_abs, hv_real_eq]
            exact exists_primal_of_oriented_dual hε' hv1 hvu' hΔ_pos hprod
          · let u : ℤ := if 0 ≤ u₀ then v₀ else -v₀
            let v : ℤ := if 0 ≤ u₀ then u₀ else -u₀
            have hv1 : 1 ≤ v := by
              have : 1 ≤ |u₀| := Int.one_le_abs hu₀_ne
              dsimp [v]; split_ifs with hge
              · rwa [abs_of_nonneg hge] at this
              · rwa [abs_of_neg (lt_of_not_ge hge)] at this
            have hv_eq_abs : v = |u₀| := by
              dsimp [v]; split_ifs with hge
              · exact (abs_of_nonneg hge).symm
              · exact (abs_of_neg (lt_of_not_ge hge)).symm
            have hu_abs_eq : |u| = |v₀| := by
              dsimp [u]; split_ifs <;> simp
            have hvu' : v ≤ |u| := by rwa [hv_eq_abs, hu_abs_eq]
            have hdist_eq :
                nearestIntDist ((u : ℝ) * y + (v : ℝ) * x) =
                  nearestIntDist ((u₀ : ℝ) * x + (v₀ : ℝ) * y) := by
              dsimp [u, v]
              split_ifs
              · rw [add_comm]
              · push_cast
                rw [show -(v₀ : ℝ) * y + -(u₀ : ℝ) * x = -((u₀ : ℝ) * x + (v₀ : ℝ) * y) by ring,
                  nearestIntDist_neg]
            have hu_real_abs : |(u : ℝ)| = |(v₀ : ℝ)| := by exact_mod_cast hu_abs_eq
            have hv_real_eq : (v : ℝ) = |(u₀ : ℝ)| := by exact_mod_cast hv_eq_abs
            have hΔ_pos : 0 < nearestIntDist ((u : ℝ) * y + (v : ℝ) * x) := by
              rwa [hdist_eq]
            have hprod :
                |(u : ℝ)| * (v : ℝ) * nearestIntDist ((u : ℝ) * y + (v : ℝ) * x) <
                  (min ε' 1 / 4) ^ 2 := by
              rw [hdist_eq, hu_real_abs, hv_real_eq, mul_comm |(v₀ : ℝ)| |(u₀ : ℝ)|]
              exact hprod₀
            rcases exists_primal_of_oriented_dual hε' hv1 hvu' hΔ_pos hprod with ⟨q, hq1, hq_lt⟩
            refine ⟨q, hq1, ?_⟩
            linarith [show (q : ℝ) * nearestIntDist ((q : ℝ) * x) * nearestIntDist ((q : ℝ) * y) =
              (q : ℝ) * nearestIntDist ((q : ℝ) * y) * nearestIntDist ((q : ℝ) * x) by ring]
        intro ε hε N
        by_cases hN2 : 2 ≤ N
        · let S : Finset ℕ := Finset.Ico 1 N
          have hS_ne : S.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hN2⟩⟩
          let f : ℕ → ℝ := fun q =>
            (q : ℝ) * nearestIntDist ((q : ℝ) * x) * nearestIntDist ((q : ℝ) * y)
          have hinf_pos : 0 < S.inf' hS_ne f := by
            rw [Finset.lt_inf'_iff]
            intro q hq
            have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
            have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
            have hdx_pos : 0 < nearestIntDist ((q : ℝ) * x) :=
              lt_of_le_of_ne (nearestIntDist_nonneg _)
                (Ne.symm (isBadlyApproxReal_nearestIntDist_ne_zero hx hq1))
            have hdy_pos : 0 < nearestIntDist ((q : ℝ) * y) :=
              lt_of_le_of_ne (nearestIntDist_nonneg _)
                (Ne.symm (isBadlyApproxReal_nearestIntDist_ne_zero hy hq1))
            exact mul_pos (mul_pos hq_pos hdx_pos) hdy_pos
          let μ : ℝ := min ε (S.inf' hS_ne f)
          rcases hsmall_all μ (lt_min hε hinf_pos) with ⟨q, hq1, hfq_lt⟩
          have hqN : N ≤ q := by
            by_contra hltN
            have hmem : q ∈ S := Finset.mem_Ico.mpr ⟨hq1, lt_of_not_ge hltN⟩
            have hge : S.inf' hS_ne f ≤ f q := Finset.inf'_le f hmem
            have hμ_le : μ ≤ S.inf' hS_ne f := min_le_right _ _
            linarith
          exact ⟨q, hqN, hq1, lt_of_lt_of_le hfq_lt (min_le_left _ _)⟩
        · rcases hsmall_all ε hε with ⟨q, hq1, hfq_lt⟩
          exact ⟨q, by omega, hq1, hfq_lt⟩
    · exact littlewoodPair_of_not_isBadlyApproxReal_right x hy
  · exact littlewoodPair_of_not_isBadlyApproxReal_left hx y

/-- **Universal Pairwise Multiplicative Dual Transference Theorem**:
on all of `ℝ²`, `LittlewoodPair x y ↔ DualLittlewoodPair x y`. -/
theorem littlewoodPair_iff_dualLittlewoodPair (x y : ℝ) :
    LittlewoodPair x y ↔ DualLittlewoodPair x y :=
  ⟨littlewoodPair_to_dualLittlewoodPair, dualLittlewoodPair_to_littlewoodPair⟩

/-- **Global Equivalence Between Primal and Dual Multiplicative Littlewood Conjectures**:
`LittlewoodStatement ↔ DualLittlewoodStatement`. -/
theorem littlewoodStatement_iff_dualLittlewood :
    LittlewoodStatement ↔ DualLittlewoodStatement :=
  ⟨fun h x y => (littlewoodPair_iff_dualLittlewoodPair x y).mp (h x y),
   fun h x y => (littlewoodPair_iff_dualLittlewoodPair x y).mpr (h x y)⟩

/-- Specialization of dual multiplicative transference to `(√2, √3)`. -/
theorem littlewoodPair_sqrt2_sqrt3_iff_dual :
    LittlewoodPair (Real.sqrt 2) (Real.sqrt 3) ↔
      DualLittlewoodPair (Real.sqrt 2) (Real.sqrt 3) :=
  littlewoodPair_iff_dualLittlewoodPair (Real.sqrt 2) (Real.sqrt 3)

/-! ## Section 4: Exact Biquadratic Quartic-Norm Equivalence & Bounded-Offset Rigidity -/

/-- Exact 4-conjugate integer Galois norm of `m - u √a - v √b` in `ℤ[√a, √b]`:
`N(m - u √a - v √b) = (m² - a u² - b v²)² - 4 a b u² v²`. -/
def biquadraticNorm (a b : ℕ) (u v m : ℤ) : ℤ :=
  (m ^ 2 - (a : ℤ) * u ^ 2 - (b : ℤ) * v ^ 2) ^ 2 - 4 * (a : ℤ) * (b : ℤ) * u ^ 2 * v ^ 2

/-- Explicit Liouville–Littlewood bounded-offset constant for `(√a, √b)`. -/
noncomputable def biquadraticDualConst (a b : ℕ) : ℝ :=
  3 * (2 * Real.sqrt (a : ℝ) + 1) * (2 * Real.sqrt (b : ℝ) + 1)

theorem biquadraticNorm_natAbs (a b : ℕ) (u v m : ℤ) :
    biquadraticNorm a b (u.natAbs : ℤ) (v.natAbs : ℤ) (m.natAbs : ℤ) =
      biquadraticNorm a b u v m := by
  dsimp [biquadraticNorm]
  simp only [Int.natAbs_sq]

theorem biquadraticNorm_cast_eq_four_factors (a b : ℕ) (u v m : ℤ) :
    ((biquadraticNorm a b u v m : ℤ) : ℝ) =
      ((m : ℝ) - (u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ)) *
      ((m : ℝ) - (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ)) *
      ((m : ℝ) + (u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ)) *
      ((m : ℝ) + (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ)) := by
  have ha_sq : (Real.sqrt (a : ℝ)) ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
  have hb_sq : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
  symm
  calc ((m : ℝ) - (u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ)) *
        ((m : ℝ) - (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ)) *
        ((m : ℝ) + (u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ)) *
        ((m : ℝ) + (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ))
      = ((m : ℝ) ^ 2 - (Real.sqrt (a : ℝ)) ^ 2 * (u : ℝ) ^ 2 -
          (Real.sqrt (b : ℝ)) ^ 2 * (v : ℝ) ^ 2) ^ 2 -
          4 * (Real.sqrt (a : ℝ)) ^ 2 * (Real.sqrt (b : ℝ)) ^ 2 * (u : ℝ) ^ 2 * (v : ℝ) ^ 2 := by
        ring
    _ = ((biquadraticNorm a b u v m : ℤ) : ℝ) := by
        rw [ha_sq, hb_sq]
        dsimp [biquadraticNorm]
        push_cast
        ring

theorem biquadraticNorm_cast_eq_symm_roots (a b u v m : ℕ) :
    ((biquadraticNorm a b (u : ℤ) (v : ℤ) (m : ℤ) : ℤ) : ℝ) =
      ((m : ℝ) - ((u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ))) *
      ((m : ℝ) - |(u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ)|) *
      ((m : ℝ) + |(u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ)|) *
      ((m : ℝ) + ((u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ))) := by
  have ha_sq : (Real.sqrt (a : ℝ)) ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
  have hb_sq : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
  let A : ℝ := (u : ℝ) * Real.sqrt (a : ℝ)
  let B : ℝ := (v : ℝ) * Real.sqrt (b : ℝ)
  symm
  calc ((m : ℝ) - (A + B)) * ((m : ℝ) - |A - B|) * ((m : ℝ) + |A - B|) * ((m : ℝ) + (A + B))
      = ((m : ℝ) ^ 2 - (A + B) ^ 2) * ((m : ℝ) ^ 2 - |A - B| ^ 2) := by ring
    _ = ((m : ℝ) ^ 2 - (A + B) ^ 2) * ((m : ℝ) ^ 2 - (A - B) ^ 2) := by rw [sq_abs]
    _ = ((m : ℝ) ^ 2 - (Real.sqrt (a : ℝ)) ^ 2 * (u : ℝ) ^ 2 -
          (Real.sqrt (b : ℝ)) ^ 2 * (v : ℝ) ^ 2) ^ 2 -
          4 * (Real.sqrt (a : ℝ)) ^ 2 * (Real.sqrt (b : ℝ)) ^ 2 * (u : ℝ) ^ 2 * (v : ℝ) ^ 2 := by
        dsimp [A, B]; ring
    _ = ((biquadraticNorm a b (u : ℤ) (v : ℤ) (m : ℤ) : ℤ) : ℝ) := by
        rw [ha_sq, hb_sq]
        dsimp [biquadraticNorm]
        push_cast
        ring

private lemma exists_dual_witness_of_biquadraticNorm {a b u v m : ℕ}
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (hm1 : 1 ≤ m) :
    ∃ u' v' : ℤ,
      u'.natAbs = u ∧ v'.natAbs = v ∧
      (u' ≠ 0 ∨ v' ≠ 0) ∧
      (m : ℝ) * (max |(u' : ℝ)| 1 * max |(v' : ℝ)| 1 *
        nearestIntDist ((u' : ℝ) * Real.sqrt (a : ℝ) + (v' : ℝ) * Real.sqrt (b : ℝ))) ≤
        |((biquadraticNorm a b (u : ℤ) (v : ℤ) (m : ℤ) : ℤ) : ℝ)| := by
  have hsqrt_a_ge1 : (1 : ℝ) ≤ Real.sqrt (a : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast ha1)
  have hsqrt_b_ge1 : (1 : ℝ) ≤ Real.sqrt (b : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hb1)
  have hu_ge1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
  have hv_ge1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  let A : ℝ := (u : ℝ) * Real.sqrt (a : ℝ)
  let B : ℝ := (v : ℝ) * Real.sqrt (b : ℝ)
  have hA_ge_u : (u : ℝ) ≤ A := le_mul_of_one_le_right (by positivity) hsqrt_a_ge1
  have hB_ge_v : (v : ℝ) ≤ B := le_mul_of_one_le_right (by positivity) hsqrt_b_ge1
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  let r₁ : ℝ := A + B
  let r₂ : ℝ := |A - B|
  have hr₂_nn : 0 ≤ r₂ := abs_nonneg _
  have hr₂_le_r₁ : r₂ ≤ r₁ := by
    dsimp [r₁, r₂]
    rw [abs_le]
    constructor <;> linarith
  have hdiff_eq : r₁ - r₂ = 2 * min A B := by
    dsimp [r₁, r₂]
    rcases le_total B A with hBA | hAB
    · rw [abs_of_nonneg (sub_nonneg.mpr hBA), min_eq_right hBA]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr hAB), min_eq_left hAB]; ring
  have hsum_eq : r₁ + r₂ = 2 * max A B := by
    dsimp [r₁, r₂]
    rcases le_total B A with hBA | hAB
    · rw [abs_of_nonneg (sub_nonneg.mpr hBA), max_eq_left hBA]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr hAB), max_eq_right hAB]; ring
  have hminmax_mul : min A B * max A B = A * B := by
    rcases le_total B A with hBA | hAB
    · rw [min_eq_right hBA, max_eq_left hBA, mul_comm]
    · rw [min_eq_left hAB, max_eq_right hAB]
  have huv_le_AB : (u : ℝ) * (v : ℝ) ≤ A * B :=
    mul_le_mul hA_ge_u hB_ge_v (by positivity) (le_of_lt hA_pos)
  have hfac_abs :
      |((biquadraticNorm a b (u : ℤ) (v : ℤ) (m : ℤ) : ℤ) : ℝ)| =
        |(m : ℝ) - r₁| * |(m : ℝ) - r₂| * |(m : ℝ) + r₂| * |(m : ℝ) + r₁| := by
    rw [biquadraticNorm_cast_eq_symm_roots]
    simp only [r₁, r₂, A, B, abs_mul]
  rcases le_or_gt ((r₁ + r₂) / 2) (m : ℝ) with hm_ge | hm_lt
  · have hf2 : min A B ≤ |(m : ℝ) - r₂| := by
      have : min A B ≤ (m : ℝ) - r₂ := by linarith
      exact le_trans this (le_abs_self _)
    have hf3 : max A B ≤ |(m : ℝ) + r₂| := by
      have : max A B ≤ (m : ℝ) + r₂ := by linarith
      exact le_trans this (le_abs_self _)
    have hf4 : (m : ℝ) ≤ |(m : ℝ) + r₁| := by
      have : (m : ℝ) ≤ (m : ℝ) + r₁ := by linarith
      exact le_trans this (le_abs_self _)
    have hother3 :
        (m : ℝ) * ((u : ℝ) * (v : ℝ)) ≤
          |(m : ℝ) - r₂| * |(m : ℝ) + r₂| * |(m : ℝ) + r₁| := by
      have hmin_pos : 0 ≤ min A B := le_min (le_of_lt hA_pos) (le_of_lt hB_pos)
      have hmax_pos : 0 ≤ max A B := le_trans (le_of_lt hA_pos) (le_max_left A B)
      calc (m : ℝ) * ((u : ℝ) * (v : ℝ))
          ≤ (m : ℝ) * (A * B) := mul_le_mul_of_nonneg_left huv_le_AB (by linarith)
        _ = (min A B * max A B) * (m : ℝ) := by rw [hminmax_mul]; ring
        _ ≤ (|(m : ℝ) - r₂| * |(m : ℝ) + r₂|) * |(m : ℝ) + r₁| := by
            refine mul_le_mul (mul_le_mul hf2 hf3 hmax_pos (abs_nonneg _)) hf4
              (by linarith) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |(m : ℝ) - r₂| * |(m : ℝ) + r₂| * |(m : ℝ) + r₁| := by ring
    refine ⟨(u : ℤ), (v : ℤ), Int.natAbs_natCast u, Int.natAbs_natCast v,
      Or.inl (by omega), ?_⟩
    have hu_cast : |((u : ℤ) : ℝ)| = (u : ℝ) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg u)]
    have hv_cast : |((v : ℤ) : ℝ)| = (v : ℝ) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg v)]
    rw [hu_cast, hv_cast, max_eq_left hu_ge1, max_eq_left hv_ge1]
    have hdist :
        nearestIntDist (((u : ℤ) : ℝ) * Real.sqrt (a : ℝ) + ((v : ℤ) : ℝ) * Real.sqrt (b : ℝ)) ≤
          |(m : ℝ) - r₁| := by
      rw [Int.cast_natCast, Int.cast_natCast, abs_sub_comm]
      exact nearestIntDist_le_abs_sub_int r₁ (m : ℤ)
    calc (m : ℝ) * ((u : ℝ) * (v : ℝ) *
          nearestIntDist (((u : ℤ) : ℝ) * Real.sqrt (a : ℝ) + ((v : ℤ) : ℝ) * Real.sqrt (b : ℝ)))
        ≤ (m : ℝ) * ((u : ℝ) * (v : ℝ) * |(m : ℝ) - r₁|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdist (by positivity)) (by linarith)
      _ = |(m : ℝ) - r₁| * ((m : ℝ) * ((u : ℝ) * (v : ℝ))) := by ring
      _ ≤ |(m : ℝ) - r₁| * (|(m : ℝ) - r₂| * |(m : ℝ) + r₂| * |(m : ℝ) + r₁|) :=
          mul_le_mul_of_nonneg_left hother3 (abs_nonneg _)
      _ = |((biquadraticNorm a b (u : ℤ) (v : ℤ) (m : ℤ) : ℤ) : ℝ)| := by
          rw [hfac_abs]; ring
  · have hf1 : min A B ≤ |(m : ℝ) - r₁| := by
      have : min A B ≤ r₁ - (m : ℝ) := by linarith
      rw [abs_sub_comm]
      exact le_trans this (le_abs_self _)
    have hf3 : (m : ℝ) ≤ |(m : ℝ) + r₂| := by
      have : (m : ℝ) ≤ (m : ℝ) + r₂ := by linarith
      exact le_trans this (le_abs_self _)
    have hf4 : max A B ≤ |(m : ℝ) + r₁| := by
      have : max A B ≤ (m : ℝ) + r₁ := by linarith
      exact le_trans this (le_abs_self _)
    have hother3 :
        (m : ℝ) * ((u : ℝ) * (v : ℝ)) ≤
          |(m : ℝ) - r₁| * |(m : ℝ) + r₂| * |(m : ℝ) + r₁| := by
      have hmin_pos : 0 ≤ min A B := le_min (le_of_lt hA_pos) (le_of_lt hB_pos)
      calc (m : ℝ) * ((u : ℝ) * (v : ℝ))
          ≤ (m : ℝ) * (A * B) := mul_le_mul_of_nonneg_left huv_le_AB (by linarith)
        _ = (min A B * (m : ℝ)) * max A B := by rw [← hminmax_mul]; ring
        _ ≤ (|(m : ℝ) - r₁| * |(m : ℝ) + r₂|) * |(m : ℝ) + r₁| := by
            refine mul_le_mul (mul_le_mul hf1 hf3 (by linarith) (abs_nonneg _)) hf4
              (le_trans (le_of_lt hA_pos) (le_max_left A B))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |(m : ℝ) - r₁| * |(m : ℝ) + r₂| * |(m : ℝ) + r₁| := by ring
    rcases le_total B A with hBA | hAB
    · let u' : ℤ := (u : ℤ)
      let v' : ℤ := -(v : ℤ)
      refine ⟨u', v', Int.natAbs_natCast u, by dsimp [v']; simp,
        Or.inl (by dsimp [u']; omega), ?_⟩
      have hu_cast : |(u' : ℝ)| = (u : ℝ) := by
        dsimp [u']; rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg u)]
      have hv_cast : |(v' : ℝ)| = (v : ℝ) := by
        dsimp [v']; rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg v)]
      rw [hu_cast, hv_cast, max_eq_left hu_ge1, max_eq_left hv_ge1]
      have hr₂_eq : (u' : ℝ) * Real.sqrt (a : ℝ) + (v' : ℝ) * Real.sqrt (b : ℝ) = r₂ := by
        dsimp [u', v', r₂, A, B]
        rw [abs_of_nonneg (sub_nonneg.mpr hBA), Int.cast_neg, Int.cast_natCast, Int.cast_natCast]
        ring
      have hdist :
          nearestIntDist ((u' : ℝ) * Real.sqrt (a : ℝ) + (v' : ℝ) * Real.sqrt (b : ℝ)) ≤
            |(m : ℝ) - r₂| := by
        rw [hr₂_eq, abs_sub_comm]
        exact nearestIntDist_le_abs_sub_int r₂ (m : ℤ)
      calc (m : ℝ) * ((u : ℝ) * (v : ℝ) *
            nearestIntDist ((u' : ℝ) * Real.sqrt (a : ℝ) + (v' : ℝ) * Real.sqrt (b : ℝ)))
          ≤ (m : ℝ) * ((u : ℝ) * (v : ℝ) * |(m : ℝ) - r₂|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdist (by positivity)) (by linarith)
        _ = |(m : ℝ) - r₂| * ((m : ℝ) * ((u : ℝ) * (v : ℝ))) := by ring
        _ ≤ |(m : ℝ) - r₂| * (|(m : ℝ) - r₁| * |(m : ℝ) + r₂| * |(m : ℝ) + r₁|) :=
            mul_le_mul_of_nonneg_left hother3 (abs_nonneg _)
        _ = |((biquadraticNorm a b (u : ℤ) (v : ℤ) (m : ℤ) : ℤ) : ℝ)| := by
            rw [hfac_abs]; ring
    · let u' : ℤ := -(u : ℤ)
      let v' : ℤ := (v : ℤ)
      refine ⟨u', v', by dsimp [u']; simp, Int.natAbs_natCast v,
        Or.inr (by dsimp [v']; omega), ?_⟩
      have hu_cast : |(u' : ℝ)| = (u : ℝ) := by
        dsimp [u']; rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg u)]
      have hv_cast : |(v' : ℝ)| = (v : ℝ) := by
        dsimp [v']; rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg v)]
      rw [hu_cast, hv_cast, max_eq_left hu_ge1, max_eq_left hv_ge1]
      have hr₂_eq : (u' : ℝ) * Real.sqrt (a : ℝ) + (v' : ℝ) * Real.sqrt (b : ℝ) = r₂ := by
        dsimp [u', v', r₂, A, B]
        rw [abs_of_nonpos (sub_nonpos.mpr hAB), Int.cast_neg, Int.cast_natCast, Int.cast_natCast]
        ring
      have hdist :
          nearestIntDist ((u' : ℝ) * Real.sqrt (a : ℝ) + (v' : ℝ) * Real.sqrt (b : ℝ)) ≤
            |(m : ℝ) - r₂| := by
        rw [hr₂_eq, abs_sub_comm]
        exact nearestIntDist_le_abs_sub_int r₂ (m : ℤ)
      calc (m : ℝ) * ((u : ℝ) * (v : ℝ) *
            nearestIntDist ((u' : ℝ) * Real.sqrt (a : ℝ) + (v' : ℝ) * Real.sqrt (b : ℝ)))
          ≤ (m : ℝ) * ((u : ℝ) * (v : ℝ) * |(m : ℝ) - r₂|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdist (by positivity)) (by linarith)
        _ = |(m : ℝ) - r₂| * ((m : ℝ) * ((u : ℝ) * (v : ℝ))) := by ring
        _ ≤ |(m : ℝ) - r₂| * (|(m : ℝ) - r₁| * |(m : ℝ) + r₂| * |(m : ℝ) + r₁|) :=
            mul_le_mul_of_nonneg_left hother3 (abs_nonneg _)
        _ = |((biquadraticNorm a b (u : ℤ) (v : ℤ) (m : ℤ) : ℤ) : ℝ)| := by
            rw [hfac_abs]; ring

/-- **Unconditional Sufficient Quartic-Norm Criterion for `LittlewoodPair √a √b`**:
for any `a, b ≥ 1`, if `|(m² - a u² - b v²)² - 4 a b u² v²| < ε m` admits arbitrarily large
positive natural solutions `u, v, m ≥ 1` (`max u v ≥ N`), then `LittlewoodPair √a √b` holds. -/
theorem littlewoodPair_sqrt_of_quartic_diophantine {a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hquartic : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ u v m : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ m ∧ N ≤ max u v ∧
        |((biquadraticNorm a b (u : ℤ) (v : ℤ) (m : ℤ) : ℤ) : ℝ)| < ε * (m : ℝ)) :
    LittlewoodPair (Real.sqrt (a : ℝ)) (Real.sqrt (b : ℝ)) := by
  rw [littlewoodPair_iff_dualLittlewoodPair]
  intro ε hε N
  rcases hquartic ε hε N with ⟨u, v, m, hu1, hv1, hm1, hN, hlt⟩
  rcases exists_dual_witness_of_biquadraticNorm ha1 hb1 hu1 hv1 hm1 with
    ⟨u', v', hu_abs, hv_abs, hnz, hle⟩
  refine ⟨u', v', ?_, hnz, ?_⟩
  · rwa [hu_abs, hv_abs]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hmul_lt :
        (m : ℝ) * (max |(u' : ℝ)| 1 * max |(v' : ℝ)| 1 *
          nearestIntDist ((u' : ℝ) * Real.sqrt (a : ℝ) + (v' : ℝ) * Real.sqrt (b : ℝ))) <
          (m : ℝ) * ε := by
      calc (m : ℝ) * (max |(u' : ℝ)| 1 * max |(v' : ℝ)| 1 *
            nearestIntDist ((u' : ℝ) * Real.sqrt (a : ℝ) + (v' : ℝ) * Real.sqrt (b : ℝ)))
          ≤ |((biquadraticNorm a b (u : ℤ) (v : ℤ) (m : ℤ) : ℤ) : ℝ)| := hle
        _ < ε * (m : ℝ) := hlt
        _ = (m : ℝ) * ε := mul_comm _ _
    exact lt_of_mul_lt_mul_left hmul_lt (le_of_lt hm_pos)

/-- **`ℤ`-Linear Independence of `{1, √a, √b}` for Biquadratic Pairs**:
whenever `¬ IsSquare a`, `¬ IsSquare b`, and `¬ IsSquare (a * b)`, no nontrivial integer linear
relation `u √a + v √b + m = 0` exists. -/
theorem biquadratic_int_linear_independent {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {u v m : ℤ}
    (hrel : (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ) + (m : ℝ) = 0) :
    u = 0 ∧ v = 0 ∧ m = 0 := by
  have ha_sq : (Real.sqrt (a : ℝ)) ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
  have hb_sq : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
  have hsq1 :
      (2 * (m : ℝ) * (u : ℝ)) * Real.sqrt (a : ℝ) =
        (b : ℝ) * (v : ℝ) ^ 2 - (m : ℝ) ^ 2 - (a : ℝ) * (u : ℝ) ^ 2 := by
    have hside : (m : ℝ) + (u : ℝ) * Real.sqrt (a : ℝ) = -((v : ℝ) * Real.sqrt (b : ℝ)) := by
      linarith
    have h2 : ((m : ℝ) + (u : ℝ) * Real.sqrt (a : ℝ)) ^ 2 = (-((v : ℝ) * Real.sqrt (b : ℝ))) ^ 2 :=
      congrArg (fun t => t ^ 2) hside
    have hexp :
        (m : ℝ) ^ 2 + 2 * (m : ℝ) * (u : ℝ) * Real.sqrt (a : ℝ) +
          (Real.sqrt (a : ℝ)) ^ 2 * (u : ℝ) ^ 2 =
          (Real.sqrt (b : ℝ)) ^ 2 * (v : ℝ) ^ 2 := by
      linarith [show ((m : ℝ) + (u : ℝ) * Real.sqrt (a : ℝ)) ^ 2 =
        (m : ℝ) ^ 2 + 2 * (m : ℝ) * (u : ℝ) * Real.sqrt (a : ℝ) +
        (Real.sqrt (a : ℝ)) ^ 2 * (u : ℝ) ^ 2 by ring,
        show (-((v : ℝ) * Real.sqrt (b : ℝ))) ^ 2 =
        (Real.sqrt (b : ℝ)) ^ 2 * (v : ℝ) ^ 2 by ring]
    rw [ha_sq, hb_sq] at hexp
    linarith
  have hmu0 : 2 * m * u = 0 := by
    by_contra hne
    have hq1 : 1 ≤ (2 * m * u).natAbs :=
      Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hne)
    let P : ℤ := (b : ℤ) * v ^ 2 - m ^ 2 - (a : ℤ) * u ^ 2
    have hsq2_real :
        ((P ^ 2 - (a : ℤ) * (2 * m * u) ^ 2 : ℤ) : ℝ) = 0 := by
      dsimp [P]
      push_cast
      have hsq_both := congrArg (fun t => t ^ 2) hsq1
      have hrew : ((2 * (m : ℝ) * (u : ℝ)) * Real.sqrt (a : ℝ)) ^ 2 =
          (a : ℝ) * (2 * (m : ℝ) * (u : ℝ)) ^ 2 := by
        calc ((2 * (m : ℝ) * (u : ℝ)) * Real.sqrt (a : ℝ)) ^ 2
            = (Real.sqrt (a : ℝ)) ^ 2 * (2 * (m : ℝ) * (u : ℝ)) ^ 2 := by ring
          _ = (a : ℝ) * (2 * (m : ℝ) * (u : ℝ)) ^ 2 := by rw [ha_sq]
      rw [hrew] at hsq_both
      linarith
    have hsq2_int : P ^ 2 - (a : ℤ) * ((2 * m * u).natAbs : ℤ) ^ 2 = 0 := by
      rw [Int.natAbs_sq]
      exact_mod_cast hsq2_real
    exact int_sq_sub_mul_sq_ne_zero ha P hq1 hsq2_int
  have hm_or_u : m = 0 ∨ u = 0 := by
    rcases mul_eq_zero.mp hmu0 with h2m | hu
    · exact Or.inl (by omega)
    · exact Or.inr hu
  rcases hm_or_u with hm0 | hu0
  · subst hm0
    have hrel0 : (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ) = 0 := by
      simpa using hrel
    have hu_eq : u = 0 := by
      by_contra hu_ne
      have hq1 : 1 ≤ u.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hu_ne)
      have hside : (u : ℝ) * Real.sqrt (a : ℝ) = -((v : ℝ) * Real.sqrt (b : ℝ)) := by linarith
      have hsq_ab_real : ((((b : ℤ) * v) ^ 2 - ((a * b : ℕ) : ℤ) * u ^ 2 : ℤ) : ℝ) = 0 := by
        push_cast
        have h2 := congrArg (fun t => t ^ 2) hside
        have hL : ((u : ℝ) * Real.sqrt (a : ℝ)) ^ 2 = (a : ℝ) * (u : ℝ) ^ 2 := by
          calc ((u : ℝ) * Real.sqrt (a : ℝ)) ^ 2 = (Real.sqrt (a : ℝ)) ^ 2 * (u : ℝ) ^ 2 := by ring
            _ = (a : ℝ) * (u : ℝ) ^ 2 := by rw [ha_sq]
        have hR : (-((v : ℝ) * Real.sqrt (b : ℝ))) ^ 2 = (b : ℝ) * (v : ℝ) ^ 2 := by
          calc (-((v : ℝ) * Real.sqrt (b : ℝ))) ^ 2 = (Real.sqrt (b : ℝ)) ^ 2 * (v : ℝ) ^ 2 := by ring
            _ = (b : ℝ) * (v : ℝ) ^ 2 := by rw [hb_sq]
        rw [hL, hR] at h2
        nlinarith
      have hsq_ab_int : ((b : ℤ) * v) ^ 2 - ((a * b : ℕ) : ℤ) * (u.natAbs : ℤ) ^ 2 = 0 := by
        rw [Int.natAbs_sq]
        exact_mod_cast hsq_ab_real
      exact int_sq_sub_mul_sq_ne_zero hab ((b : ℤ) * v) hq1 hsq_ab_int
    subst hu_eq
    have hv_zero_real : (v : ℝ) * Real.sqrt (b : ℝ) = 0 := by simpa using hrel0
    have hsqrt_b_ne : Real.sqrt (b : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast (Nat.pos_of_ne_zero (fun h0 => hb ⟨0, by omega⟩))))
    have hv_real : (v : ℝ) = 0 := (mul_eq_zero.mp hv_zero_real).resolve_right hsqrt_b_ne
    exact ⟨rfl, by exact_mod_cast hv_real, rfl⟩
  · subst hu0
    have hrel0 : (v : ℝ) * Real.sqrt (b : ℝ) + (m : ℝ) = 0 := by simpa using hrel
    have hv_eq : v = 0 := by
      by_contra hv_ne
      have hq1 : 1 ≤ v.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hv_ne)
      have hside : (m : ℝ) = -((v : ℝ) * Real.sqrt (b : ℝ)) := by linarith
      have hsq_b_real : ((m ^ 2 - (b : ℤ) * v ^ 2 : ℤ) : ℝ) = 0 := by
        push_cast
        have h2 := congrArg (fun t => t ^ 2) hside
        have hR : (-((v : ℝ) * Real.sqrt (b : ℝ))) ^ 2 = (b : ℝ) * (v : ℝ) ^ 2 := by
          calc (-((v : ℝ) * Real.sqrt (b : ℝ))) ^ 2 = (Real.sqrt (b : ℝ)) ^ 2 * (v : ℝ) ^ 2 := by ring
            _ = (b : ℝ) * (v : ℝ) ^ 2 := by rw [hb_sq]
        rw [hR] at h2
        linarith
      have hsq_b_int : m ^ 2 - (b : ℤ) * (v.natAbs : ℤ) ^ 2 = 0 := by
        rw [Int.natAbs_sq]
        exact_mod_cast hsq_b_real
      exact int_sq_sub_mul_sq_ne_zero hb m hq1 hsq_b_int
    subst hv_eq
    have hm_real : (m : ℝ) = 0 := by simpa using hrel
    exact ⟨rfl, rfl, by exact_mod_cast hm_real⟩

/-- Strict anisotropy of the quartic Galois norm `biquadraticNorm a b u v m` on `ℤ³ \ {0}` for
biquadratic pairs `(√a, √b)`. -/
theorem biquadraticNorm_ne_zero {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {u v m : ℤ} (hnz : u ≠ 0 ∨ v ≠ 0 ∨ m ≠ 0) :
    biquadraticNorm a b u v m ≠ 0 := by
  intro h0
  have hreal : ((biquadraticNorm a b u v m : ℤ) : ℝ) = 0 := by exact_mod_cast h0
  rw [biquadraticNorm_cast_eq_four_factors] at hreal
  rcases mul_eq_zero.mp hreal with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · have hrel : ((-u : ℤ) : ℝ) * Real.sqrt (a : ℝ) + ((-v : ℤ) : ℝ) * Real.sqrt (b : ℝ) + (m : ℝ) = 0 := by
          push_cast; linarith
        rcases biquadratic_int_linear_independent ha hb hab hrel with ⟨hu, hv, hm⟩
        rcases hnz with h | h | h
        · exact h (neg_eq_zero.mp hu)
        · exact h (neg_eq_zero.mp hv)
        · exact h hm
      · have hrel : ((-u : ℤ) : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ) + (m : ℝ) = 0 := by
          push_cast; linarith
        rcases biquadratic_int_linear_independent ha hb hab hrel with ⟨hu, hv, hm⟩
        rcases hnz with h | h | h
        · exact h (neg_eq_zero.mp hu)
        · exact h hv
        · exact h hm
    · have hrel : (u : ℝ) * Real.sqrt (a : ℝ) + ((-v : ℤ) : ℝ) * Real.sqrt (b : ℝ) + (m : ℝ) = 0 := by
        push_cast; linarith
      rcases biquadratic_int_linear_independent ha hb hab hrel with ⟨hu, hv, hm⟩
      rcases hnz with h | h | h
      · exact h hu
      · exact h (neg_eq_zero.mp hv)
      · exact h hm
  · have hrel : (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ) + (m : ℝ) = 0 := by
      linarith
    rcases biquadratic_int_linear_independent ha hb hab hrel with ⟨hu, hv, hm⟩
    rcases hnz with h | h | h
    · exact h hu
    · exact h hv
    · exact h hm

private lemma biquadraticNorm_upper_bound_of_small_delta {a b : ℕ}
    {u v m : ℤ} (hu : u ≠ 0) (hv : v ≠ 0) (hm : m ≠ 0)
    (hδ : |(u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ) - (m : ℝ)| ≤ 1 / 2) :
    |((biquadraticNorm a b u v m : ℤ) : ℝ)| ≤
      biquadraticDualConst a b * |(m : ℝ)| *
        (|(u : ℝ)| * |(v : ℝ)| *
          |(u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ) - (m : ℝ)|) := by
  let δ : ℝ := (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ) - (m : ℝ)
  have hu_ge1 : (1 : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast Int.one_le_abs hu
  have hv_ge1 : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs hv
  have hm_ge1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have h1 : |(m : ℝ) - (u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ)| = |δ| := by
    dsimp [δ]; rw [show (m : ℝ) - (u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ) =
      -((u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ) - (m : ℝ)) by ring, abs_neg]
  have h2 : |(m : ℝ) - (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ)| ≤
      (2 * Real.sqrt (b : ℝ) + 1) * |(v : ℝ)| := by
    have hid : (m : ℝ) - (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ) =
        2 * (v : ℝ) * Real.sqrt (b : ℝ) - δ := by dsimp [δ]; ring
    calc |(m : ℝ) - (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ)|
        = |2 * (v : ℝ) * Real.sqrt (b : ℝ) - δ| := by rw [hid]
      _ ≤ |2 * (v : ℝ) * Real.sqrt (b : ℝ)| + |δ| := abs_sub _ _
      _ = 2 * Real.sqrt (b : ℝ) * |(v : ℝ)| + |δ| := by
          rw [show 2 * (v : ℝ) * Real.sqrt (b : ℝ) = (2 * Real.sqrt (b : ℝ)) * (v : ℝ) by ring,
            abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ 2 * Real.sqrt (b : ℝ) * |(v : ℝ)| + |(v : ℝ)| := by linarith
      _ = (2 * Real.sqrt (b : ℝ) + 1) * |(v : ℝ)| := by ring
  have h3 : |(m : ℝ) + (u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ)| ≤
      (2 * Real.sqrt (a : ℝ) + 1) * |(u : ℝ)| := by
    have hid : (m : ℝ) + (u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ) =
        2 * (u : ℝ) * Real.sqrt (a : ℝ) - δ := by dsimp [δ]; ring
    calc |(m : ℝ) + (u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ)|
        = |2 * (u : ℝ) * Real.sqrt (a : ℝ) - δ| := by rw [hid]
      _ ≤ |2 * (u : ℝ) * Real.sqrt (a : ℝ)| + |δ| := abs_sub _ _
      _ = 2 * Real.sqrt (a : ℝ) * |(u : ℝ)| + |δ| := by
          rw [show 2 * (u : ℝ) * Real.sqrt (a : ℝ) = (2 * Real.sqrt (a : ℝ)) * (u : ℝ) by ring,
            abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ 2 * Real.sqrt (a : ℝ) * |(u : ℝ)| + |(u : ℝ)| := by linarith
      _ = (2 * Real.sqrt (a : ℝ) + 1) * |(u : ℝ)| := by ring
  have h4 : |(m : ℝ) + (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ)| ≤
      3 * |(m : ℝ)| := by
    have hid : (m : ℝ) + (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ) =
        2 * (m : ℝ) + δ := by dsimp [δ]; ring
    calc |(m : ℝ) + (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ)|
        = |2 * (m : ℝ) + δ| := by rw [hid]
      _ ≤ |2 * (m : ℝ)| + |δ| := abs_add_le _ _
      _ = 2 * |(m : ℝ)| + |δ| := by rw [abs_mul, abs_of_nonneg (by norm_num)]
      _ ≤ 3 * |(m : ℝ)| := by linarith
  rw [biquadraticNorm_cast_eq_four_factors, abs_mul, abs_mul, abs_mul, h1]
  have h23 :
      |(m : ℝ) - (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ)| *
        |(m : ℝ) + (u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ)| ≤
        ((2 * Real.sqrt (b : ℝ) + 1) * |(v : ℝ)|) *
          ((2 * Real.sqrt (a : ℝ) + 1) * |(u : ℝ)|) :=
    mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
  have h234 :
      |(m : ℝ) - (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ)| *
        |(m : ℝ) + (u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ)| *
        |(m : ℝ) + (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ)| ≤
        ((2 * Real.sqrt (b : ℝ) + 1) * |(v : ℝ)|) *
          ((2 * Real.sqrt (a : ℝ) + 1) * |(u : ℝ)|) * (3 * |(m : ℝ)|) :=
    mul_le_mul h23 h4 (abs_nonneg _) (by positivity)
  calc |δ| * |(m : ℝ) - (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ)| *
        |(m : ℝ) + (u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ)| *
        |(m : ℝ) + (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ)|
      = |δ| * (|(m : ℝ) - (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ)| *
          |(m : ℝ) + (u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ)| *
          |(m : ℝ) + (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ)|) := by ring
    _ ≤ |δ| * (((2 * Real.sqrt (b : ℝ) + 1) * |(v : ℝ)|) *
          ((2 * Real.sqrt (a : ℝ) + 1) * |(u : ℝ)|) * (3 * |(m : ℝ)|)) :=
        mul_le_mul_of_nonneg_left h234 (abs_nonneg δ)
    _ = biquadraticDualConst a b * |(m : ℝ)| * (|(u : ℝ)| * |(v : ℝ)| * |δ|) := by
        dsimp [biquadraticDualConst]; ring

/-- **Liouville–Littlewood Bounded-Offset Rigidity for Biquadratic Pairs**:
for every biquadratic pair `(√a, √b)` (`¬ IsSquare a`, `¬ IsSquare b`, `¬ IsSquare (a * b)`),
every `u, v ∈ ℤ \ {0}`, and every `m ∈ ℤ`,
`|u| · |v| · |u √a + v √b - m| ≥ 1 / (biquadraticDualConst a b · max(|m|, 1))`.
In particular, along any dual Littlewood witness sequence `(u_k, v_k)` for `(√a, √b)`,
`|round(u_k √a + v_k √b)| → ∞`, ruling out all bounded-offset cancellation schemes. -/
theorem dual_inhomogeneous_offset_lower_bound_biquadratic {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {u v : ℤ} (hu : u ≠ 0) (hv : v ≠ 0) (m : ℤ) :
    1 / (biquadraticDualConst a b * max |(m : ℝ)| 1) ≤
      |(u : ℝ)| * |(v : ℝ)| *
        |(u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ) - (m : ℝ)| := by
  let δ : ℝ := (u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ) - (m : ℝ)
  have hu_ge1 : (1 : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast Int.one_le_abs hu
  have hv_ge1 : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs hv
  have hmax_ge1 : (1 : ℝ) ≤ max |(m : ℝ)| 1 := le_max_right _ _
  have hC_ge3 : (3 : ℝ) ≤ biquadraticDualConst a b := by
    dsimp [biquadraticDualConst]
    have ha_nn : 0 ≤ Real.sqrt (a : ℝ) := Real.sqrt_nonneg _
    have hb_nn : 0 ≤ Real.sqrt (b : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hdenom_pos : 0 < biquadraticDualConst a b * max |(m : ℝ)| 1 := by positivity
  rw [div_le_iff₀ hdenom_pos]
  by_cases hhalf : (1 / 2 : ℝ) ≤ |δ|
  · have hprod_ge_half : (1 / 2 : ℝ) ≤ |(u : ℝ)| * |(v : ℝ)| * |δ| := by
      have huv_ge1 : (1 : ℝ) ≤ |(u : ℝ)| * |(v : ℝ)| := by nlinarith
      nlinarith
    nlinarith
  · have hδ_le : |δ| ≤ 1 / 2 := le_of_lt (lt_of_not_ge hhalf)
    by_cases hm0 : m = 0
    · subst hm0
      rw [Int.cast_zero, abs_zero, max_eq_right zero_le_one, mul_one]
      have hnz_ab : (a : ℤ) * u ^ 2 - (b : ℤ) * v ^ 2 ≠ 0 := by
        intro heq
        have hq1 : 1 ≤ u.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hu)
        have hmul_b : ((b : ℤ) * v) ^ 2 - ((a * b : ℕ) : ℤ) * (u.natAbs : ℤ) ^ 2 = 0 := by
          rw [Int.natAbs_sq, Nat.cast_mul]
          calc ((b : ℤ) * v) ^ 2 - (a : ℤ) * (b : ℤ) * u ^ 2
              = -(b : ℤ) * ((a : ℤ) * u ^ 2 - (b : ℤ) * v ^ 2) := by ring
            _ = 0 := by rw [heq, mul_zero]
        exact int_sq_sub_mul_sq_ne_zero hab ((b : ℤ) * v) hq1 hmul_b
      have hone : (1 : ℝ) ≤ |((a : ℤ) * u ^ 2 - (b : ℤ) * v ^ 2 : ℝ)| := by
        exact_mod_cast Int.one_le_abs hnz_ab
      have ha_sq : (Real.sqrt (a : ℝ)) ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
      have hb_sq : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
      have hfac :
          ((a : ℤ) * u ^ 2 - (b : ℤ) * v ^ 2 : ℝ) =
            ((u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ)) * δ := by
        dsimp [δ]
        rw [Int.cast_zero, sub_zero]
        calc (a : ℝ) * (u : ℝ) ^ 2 - (b : ℝ) * (v : ℝ) ^ 2
            = (Real.sqrt (a : ℝ)) ^ 2 * (u : ℝ) ^ 2 - (Real.sqrt (b : ℝ)) ^ 2 * (v : ℝ) ^ 2 := by
              rw [ha_sq, hb_sq]
          _ = ((u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ)) *
                ((u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ)) := by ring
      have hconj_le :
          |(u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ)| ≤
            (2 * Real.sqrt (a : ℝ) + 1) * |(u : ℝ)| := by
        have hid : (u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ) =
            2 * (u : ℝ) * Real.sqrt (a : ℝ) - δ := by
          dsimp [δ]; rw [Int.cast_zero]; ring
        calc |(u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ)|
            = |2 * (u : ℝ) * Real.sqrt (a : ℝ) - δ| := by rw [hid]
          _ ≤ |2 * (u : ℝ) * Real.sqrt (a : ℝ)| + |δ| := abs_sub _ _
          _ = 2 * Real.sqrt (a : ℝ) * |(u : ℝ)| + |δ| := by
              rw [show 2 * (u : ℝ) * Real.sqrt (a : ℝ) = (2 * Real.sqrt (a : ℝ)) * (u : ℝ) by ring,
                abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ (2 * Real.sqrt (a : ℝ) + 1) * |(u : ℝ)| := by linarith
      have h1_le_small : (1 : ℝ) ≤ (2 * Real.sqrt (a : ℝ) + 1) * (|(u : ℝ)| * |(v : ℝ)| * |δ|) := by
        calc (1 : ℝ) ≤ |((a : ℤ) * u ^ 2 - (b : ℤ) * v ^ 2 : ℝ)| := hone
          _ = |(u : ℝ) * Real.sqrt (a : ℝ) - (v : ℝ) * Real.sqrt (b : ℝ)| * |δ| := by
              rw [hfac, abs_mul]
          _ ≤ ((2 * Real.sqrt (a : ℝ) + 1) * |(u : ℝ)|) * |δ| :=
              mul_le_mul_of_nonneg_right hconj_le (abs_nonneg δ)
          _ ≤ ((2 * Real.sqrt (a : ℝ) + 1) * |(u : ℝ)|) * (|(v : ℝ)| * |δ|) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg δ) hv_ge1) (by positivity)
          _ = (2 * Real.sqrt (a : ℝ) + 1) * (|(u : ℝ)| * |(v : ℝ)| * |δ|) := by ring
      have hconst_le : 2 * Real.sqrt (a : ℝ) + 1 ≤ biquadraticDualConst a b := by
        dsimp [biquadraticDualConst]
        have ha_nn : 0 ≤ Real.sqrt (a : ℝ) := Real.sqrt_nonneg _
        have hb_nn : 0 ≤ Real.sqrt (b : ℝ) := Real.sqrt_nonneg _
        nlinarith
      have hmul : (2 * Real.sqrt (a : ℝ) + 1) * (|(u : ℝ)| * |(v : ℝ)| * |δ|) ≤
          |(u : ℝ)| * |(v : ℝ)| * |(u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ) - 0| *
            biquadraticDualConst a b := by
        have hm1 := mul_le_mul_of_nonneg_right hconst_le
          (show 0 ≤ |(u : ℝ)| * |(v : ℝ)| * |δ| by positivity)
        have heq_δ : |δ| = |(u : ℝ) * Real.sqrt (a : ℝ) + (v : ℝ) * Real.sqrt (b : ℝ) - 0| := by
          dsimp [δ]; rw [Int.cast_zero]
        rw [← heq_δ]
        linarith
      exact le_trans h1_le_small hmul
    · have hm_ge1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      rw [max_eq_left hm_ge1]
      have hnorm_nz : biquadraticNorm a b u v m ≠ 0 :=
        biquadraticNorm_ne_zero ha hb hab (Or.inl hu)
      have hone_norm : (1 : ℝ) ≤ |((biquadraticNorm a b u v m : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hnorm_nz
      have hup := biquadraticNorm_upper_bound_of_small_delta (a := a) (b := b) hu hv hm0 hδ_le
      linarith

/-- **Exact Purely Integer-Polynomial Quartic Diophantine Equivalence for Biquadratic Pairs**:
for every biquadratic pair `(√a, √b)` (`1 ≤ a, b`, `¬ IsSquare a`, `¬ IsSquare b`,
`¬ IsSquare (a * b)`), `LittlewoodPair √a √b` holds **if and only if**
`|(m² - a u² - b v²)² - 4 a b u² v²| < ε m` has solutions `u, v, m ≥ 1` with `max u v ≥ N`
for every `ε > 0` and `N ∈ ℕ`. -/
theorem littlewoodPair_biquadratic_iff_quartic_diophantine {a b : ℕ}
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b)) :
    LittlewoodPair (Real.sqrt (a : ℝ)) (Real.sqrt (b : ℝ)) ↔
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
        ∃ u v m : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ m ∧ N ≤ max u v ∧
          |((biquadraticNorm a b (u : ℤ) (v : ℤ) (m : ℤ) : ℤ) : ℝ)| < ε * (m : ℝ) := by
  constructor
  · intro hLP ε hε N
    have hdual : DualLittlewoodPair (Real.sqrt (a : ℝ)) (Real.sqrt (b : ℝ)) :=
      (littlewoodPair_iff_dualLittlewoodPair _ _).mp hLP
    rcases (isBadlyApproxReal_sqrt ha).2 with ⟨c₁, hc₁, hbad₁⟩
    rcases (isBadlyApproxReal_sqrt hb).2 with ⟨c₂, hc₂, hbad₂⟩
    let c : ℝ := min c₁ c₂
    have hc_pos : 0 < c := lt_min hc₁ hc₂
    have hC_ge3 : (3 : ℝ) ≤ biquadraticDualConst a b := by
      dsimp [biquadraticDualConst]
      have ha_nn : 0 ≤ Real.sqrt (a : ℝ) := Real.sqrt_nonneg _
      have hb_nn : 0 ≤ Real.sqrt (b : ℝ) := Real.sqrt_nonneg _
      nlinarith
    have hC_pos : 0 < biquadraticDualConst a b := by linarith
    let ε₁ : ℝ := min c (min (1 / (2 * biquadraticDualConst a b))
      (ε / (2 * biquadraticDualConst a b)))
    have hε₁_pos : 0 < ε₁ :=
      lt_min hc_pos (lt_min (div_pos one_pos (by linarith)) (div_pos hε (by linarith)))
    rcases hdual ε₁ hε₁_pos N with ⟨u₀, v₀, hN₀, hnz₀, hlt₀⟩
    have hu₀_ne : u₀ ≠ 0 := by
      intro hu0
      subst hu0
      have hv₀_ne : v₀ ≠ 0 := hnz₀.resolve_left (fun h => h rfl)
      have hv_ge1 : 1 ≤ v₀.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hv₀_ne)
      have hv_real_ge1 : (1 : ℝ) ≤ |(v₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hv₀_ne
      have habs_eq : |(v₀ : ℝ)| = (v₀.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hge_c₂ : c₂ ≤ max |(0 : ℝ)| 1 * max |(v₀ : ℝ)| 1 *
          nearestIntDist (((0 : ℤ) : ℝ) * Real.sqrt (a : ℝ) + (v₀ : ℝ) * Real.sqrt (b : ℝ)) := by
        rw [Int.cast_zero, abs_zero, max_eq_right zero_le_one, one_mul, max_eq_left hv_real_ge1,
          habs_eq, zero_mul, zero_add, ← nearestIntDist_natAbs_mul]
        exact hbad₂ v₀.natAbs hv_ge1
      have hε₁_le_c : ε₁ ≤ c := min_le_left _ _
      have hlt₀' : max |(0 : ℝ)| 1 * max |(v₀ : ℝ)| 1 *
          nearestIntDist (((0 : ℤ) : ℝ) * Real.sqrt (a : ℝ) + (v₀ : ℝ) * Real.sqrt (b : ℝ)) < ε₁ := by
        simpa using hlt₀
      linarith [le_trans (min_le_right c₁ c₂) hge_c₂]
    have hv₀_ne : v₀ ≠ 0 := by
      intro hv0
      subst hv0
      have hu_ge1 : 1 ≤ u₀.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hu₀_ne)
      have hu_real_ge1 : (1 : ℝ) ≤ |(u₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hu₀_ne
      have habs_eq : |(u₀ : ℝ)| = (u₀.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hge_c₁ : c₁ ≤ max |(u₀ : ℝ)| 1 * max |(0 : ℝ)| 1 *
          nearestIntDist ((u₀ : ℝ) * Real.sqrt (a : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt (b : ℝ)) := by
        rw [Int.cast_zero, abs_zero, max_eq_right zero_le_one, mul_one, max_eq_left hu_real_ge1,
          habs_eq, zero_mul, add_zero, ← nearestIntDist_natAbs_mul]
        exact hbad₁ u₀.natAbs hu_ge1
      have hε₁_le_c : ε₁ ≤ c := min_le_left _ _
      have hlt₀' : max |(u₀ : ℝ)| 1 * max |(0 : ℝ)| 1 *
          nearestIntDist ((u₀ : ℝ) * Real.sqrt (a : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt (b : ℝ)) < ε₁ := by
        simpa using hlt₀
      linarith [le_trans (min_le_left c₁ c₂) hge_c₁]
    let m₀ : ℤ := round ((u₀ : ℝ) * Real.sqrt (a : ℝ) + (v₀ : ℝ) * Real.sqrt (b : ℝ))
    have hu₀_ge1 : (1 : ℝ) ≤ |(u₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hu₀_ne
    have hv₀_ge1 : (1 : ℝ) ≤ |(v₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hv₀_ne
    have hprod_lt :
        |(u₀ : ℝ)| * |(v₀ : ℝ)| *
          |(u₀ : ℝ) * Real.sqrt (a : ℝ) + (v₀ : ℝ) * Real.sqrt (b : ℝ) - (m₀ : ℝ)| < ε₁ := by
      simpa [max_eq_left hu₀_ge1, max_eq_left hv₀_ge1, nearestIntDist, m₀] using hlt₀
    have hm₀_ne : m₀ ≠ 0 := by
      intro hm0
      have hlow :=
        dual_inhomogeneous_offset_lower_bound_biquadratic ha hb hab hu₀_ne hv₀_ne 0
      rw [Int.cast_zero, abs_zero, max_eq_right zero_le_one, mul_one] at hlow
      have hε₁_le_inv : ε₁ ≤ 1 / (2 * biquadraticDualConst a b) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hhalf_lt : 1 / (2 * biquadraticDualConst a b) < 1 / biquadraticDualConst a b := by
        apply div_lt_div_of_pos_left one_pos hC_pos
        linarith
      have hprod_lt0 :
          |(u₀ : ℝ)| * |(v₀ : ℝ)| *
            |(u₀ : ℝ) * Real.sqrt (a : ℝ) + (v₀ : ℝ) * Real.sqrt (b : ℝ) - 0| < ε₁ := by
        simpa [hm0] using hprod_lt
      linarith
    have hδ_le_half :
        |(u₀ : ℝ) * Real.sqrt (a : ℝ) + (v₀ : ℝ) * Real.sqrt (b : ℝ) - (m₀ : ℝ)| ≤ 1 / 2 :=
      nearestIntDist_le_half _
    have hup :=
      biquadraticNorm_upper_bound_of_small_delta (a := a) (b := b) hu₀_ne hv₀_ne hm₀_ne hδ_le_half
    let u : ℕ := u₀.natAbs
    let v : ℕ := v₀.natAbs
    let m : ℕ := m₀.natAbs
    have hu1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hu₀_ne)
    have hv1 : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hv₀_ne)
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hm₀_ne)
    have hm_real : (m : ℝ) = |(m₀ : ℝ)| := by
      dsimp [m]; rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    refine ⟨u, v, m, hu1, hv1, hm1, hN₀, ?_⟩
    rw [← hm_real] at hup
    dsimp only [u, v]
    rw [show (m : ℤ) = (m₀.natAbs : ℤ) from rfl, biquadraticNorm_natAbs]
    have hε₁_le_eps : ε₁ ≤ ε / (2 * biquadraticDualConst a b) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    calc |((biquadraticNorm a b u₀ v₀ m₀ : ℤ) : ℝ)|
        ≤ biquadraticDualConst a b * (m : ℝ) *
            (|(u₀ : ℝ)| * |(v₀ : ℝ)| *
              |(u₀ : ℝ) * Real.sqrt (a : ℝ) + (v₀ : ℝ) * Real.sqrt (b : ℝ) - (m₀ : ℝ)|) := hup
      _ < biquadraticDualConst a b * (m : ℝ) * ε₁ :=
          mul_lt_mul_of_pos_left hprod_lt (mul_pos hC_pos hm_pos)
      _ ≤ biquadraticDualConst a b * (m : ℝ) * (ε / (2 * biquadraticDualConst a b)) :=
          mul_le_mul_of_nonneg_left hε₁_le_eps (le_of_lt (mul_pos hC_pos hm_pos))
      _ = (ε / 2) * (m : ℝ) := by
          have hC_ne : biquadraticDualConst a b ≠ 0 := ne_of_gt hC_pos
          field_simp [hC_ne]
      _ < ε * (m : ℝ) := by nlinarith
  · exact littlewoodPair_sqrt_of_quartic_diophantine ha1 hb1

theorem not_isSquare_six : ¬ IsSquare (6 : ℕ) := by
  rintro ⟨r, hr⟩
  have hle : r ≤ 3 := by nlinarith
  interval_cases r <;> omega

/-- **Liouville–Littlewood Bounded-Offset Rigidity for `(√2, √3)`**:
for all `u, v ∈ ℤ \ {0}` and `m ∈ ℤ`,
`|u| · |v| · |u √2 + v √3 - m| ≥ 1 / (biquadraticDualConst 2 3 · max(|m|, 1))`. -/
theorem dual_inhomogeneous_offset_lower_bound_sqrt2_sqrt3
    {u v : ℤ} (hu : u ≠ 0) (hv : v ≠ 0) (m : ℤ) :
    1 / (biquadraticDualConst 2 3 * max |(m : ℝ)| 1) ≤
      |(u : ℝ)| * |(v : ℝ)| *
        |(u : ℝ) * Real.sqrt 2 + (v : ℝ) * Real.sqrt 3 - (m : ℝ)| := by
  simpa using
    dual_inhomogeneous_offset_lower_bound_biquadratic (a := 2) (b := 3)
      not_isSquare_two not_isSquare_three not_isSquare_six hu hv m

/-- **Exact Purely Integer-Polynomial Quartic Diophantine Equivalence for `(√2, √3)`**:
`LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)` holds **if and only if** for every `ε > 0` and
every `N : ℕ`, there exist positive natural numbers `u, v, m ≥ 1` with `N ≤ max u v` such that
`|(m² - 2 u² - 3 v²)² - 24 u² v²| < ε m`. -/
theorem littlewoodPair_sqrt2_sqrt3_iff_quartic_diophantine :
    LittlewoodPair (Real.sqrt 2) (Real.sqrt 3) ↔
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
        ∃ u v m : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ m ∧ N ≤ max u v ∧
          |(((m : ℤ) ^ 2 - 2 * (u : ℤ) ^ 2 - 3 * (v : ℤ) ^ 2) ^ 2 -
            24 * (u : ℤ) ^ 2 * (v : ℤ) ^ 2 : ℝ)| < ε * (m : ℝ) := by
  have hmain :=
    littlewoodPair_biquadratic_iff_quartic_diophantine (a := 2) (b := 3)
      (by omega) (by omega) not_isSquare_two not_isSquare_three not_isSquare_six
  simpa [biquadraticNorm, show (4 : ℤ) * 2 * 3 = 24 by norm_num] using hmain

end TruthMines.LittlewoodConjecture
