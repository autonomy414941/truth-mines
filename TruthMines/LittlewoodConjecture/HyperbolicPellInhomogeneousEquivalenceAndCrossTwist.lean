import TruthMines.LittlewoodConjecture.CauchyDavenportOstrowskiCoveringAndInhomogeneous

/-!
# Hyperbolic Pell–Inhomogeneous Three-Way Equivalence and Multi-Denominator Cross-Twist Transference

This module uncovers an exact `SL₂(ℤ)` hyperbolic Binet duality connecting the 2D Pell toral orbit
`((Q_k β mod 1), (P_k β mod 1)) ∈ 𝕋²` of any real quadratic surd `√d` (`¬ IsSquare d`) directly to
1D twisted inhomogeneous Diophantine approximation `|M| · ‖M √d - β‖` (`β ∉ Bad_{√d}`) and to the
shifted Pell norm form `d M² - (K + β)²`:

1. **Exact `SL₂(ℤ)` Hyperbolic Pell–Inhomogeneous Binet & Shifted-Norm Duality
   (`pell_hyperbolic_forward_binet_and_norm`, `pell_hyperbolic_inverse_binet_and_norm`)**:
   - For any Pell tower `(P_k, Q_k)` (`P_k + Q_k √d = λ^k`, `P_k - Q_k √d = λ̄^k`), proves the
     exact forward identity (`R₁ = P_k M - Q_k K`, `R₂ = d Q_k M - P_k K`):
     `2 √d (Q_k β - R₁) = λ^k ((K + β) - M √d) - λ̄^k ((K + β) + M √d)`,
     `2 (P_k β - R₂) = λ^k ((K + β) - M √d) + λ̄^k ((K + β) + M √d)`,
     `d (Q_k β - R₁)² - (P_k β - R₂)² = d M² - (K + β)²` (when `u² - d v² = 1`),
     and its exact inverse duality (`M_k = P_k R₁ - Q_k R₂`, `K_k = d Q_k R₁ - P_k R₂`):
     `M_k √d - (K_k + β) = -λ̄^k (η_k + √d ε_k)` and `d M_k² - (K_k + β)² = d ε_k² - η_k²`.

2. **Quantitative Log-Free Hyperbolic Pell Balancing (`pell_hyperbolic_balancing_step`)**:
   - Balancing the unstable growth `(ε / m) λ^k` against stable contraction `(3 m √d) λ̄^k` at the
     first Pell threshold `m √(3 √d / ε) ≤ λ^k` proves without `Real.log` that any 1D twisted
     inhomogeneous hit `m ‖m √d ∓ β‖ < ε` (`0 < ε ≤ 1`, `m ≥ 1`) produces a Pell index `k ≥ 1`
     with `(m : ℝ) / ((2 √d + 1) √ε) ≤ Q_k`, simultaneous 2D toral clustering
     `‖Q_k β‖, ‖P_k β‖ = O(√ε)`, and homogeneous Littlewood decay
     `Q_k ‖Q_k √d‖ ‖Q_k β‖ ≤ ((λ + 1) / (2 √d (√d + 1))) √(3 √d ε)`.

3. **Complete Bidirectional Three-Way Equivalence & `(√2, √3)` Reduction
   (`twistedInhomogeneousDecay_iff_shiftedPellNormCollapse`,
   `pellToralOriginCluster_and_littlewoodPair_of_twistedInhomogeneousDecay`,
   `pellToralOriginCluster_iff_twistedInhomogeneousDecay`,
   `biquadratic_pell_inhomogeneous_three_way_equivalence`,
   `sqrt2_sqrt3_pell_inhomogeneous_three_way_equivalence`,
   `littlewoodPair_sqrt2_sqrt3_of_twistedInhomogeneousDecay`)**:
   - Proves `TwistedInhomogeneousDecay d β ↔ ShiftedPellNormCollapse d β` unconditionally on all
     `β ∈ ℝ`, proves `PellToralOriginCluster d u v β ↔ TwistedInhomogeneousDecay d β` across every
     `β ∉ ℤ[√d]`, and establishes that either `TwistedInhomogeneousDecay 2 √3` (unbounded zero runs
     in the base-`√2` Ostrowski expansion of `√3`) or `TwistedInhomogeneousDecay 3 √2`
     unconditionally resolves `LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)`.

4. **Multi-Denominator Weighted Linear-Form Criterion
   (`littlewoodPair_sqrt_of_weighted_linear_form_decay`,
   `littlewoodPair_sqrt2_sqrt3_of_weighted_linear_form_decay`)**:
   - Scales `β ↦ n β` and `Q ↦ n Q_k` to prove that
     `liminf_{(m, n) → ∞} n⁴ m min(‖m √d - n β‖, ‖m √d + n β‖) = 0` unconditionally implies
     `LittlewoodPair (Real.sqrt d) β`.
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Exact `SL₂(ℤ)` Hyperbolic Pell–Inhomogeneous Binet & Shifted-Norm Duality -/

/-- **Forward Hyperbolic Pell–Inhomogeneous Binet & Shifted-Norm Identity**:
for any `d : ℕ`, integers `u, v, M, K : ℤ`, step `k : ℕ`, and real `β : ℝ`, setting
`P_k = pellNum d u v k`, `Q_k = pellDen d u v k`, `R₁ = P_k M - Q_k K`, and
`R₂ = d Q_k M - P_k K`:
1. `2 √d (Q_k β - R₁) = λ^k ((K + β) - M √d) - λ̄^k ((K + β) + M √d)`,
2. `2 (P_k β - R₂) = λ^k ((K + β) - M √d) + λ̄^k ((K + β) + M √d)`, and
3. when `u² - d v² = 1`, `d (Q_k β - R₁)² - (P_k β - R₂)² = d M² - (K + β)²`. -/
theorem pell_hyperbolic_forward_binet_and_norm (d : ℕ) (u v M K : ℤ) (k : ℕ) (β : ℝ) :
    let P_k := pellNum (d : ℤ) u v k
    let Q_k := pellDen (d : ℤ) u v k
    let R₁ : ℤ := P_k * M - Q_k * K
    let R₂ : ℤ := (d : ℤ) * Q_k * M - P_k * K
    let s : ℝ := Real.sqrt (d : ℝ)
    let lam : ℝ := pellEigen d u v
    let lamBar : ℝ := pellConj d u v
    2 * s * ((Q_k : ℝ) * β - (R₁ : ℝ)) =
        lam ^ k * (((K : ℝ) + β) - (M : ℝ) * s) -
          lamBar ^ k * (((K : ℝ) + β) + (M : ℝ) * s) ∧
      2 * ((P_k : ℝ) * β - (R₂ : ℝ)) =
        lam ^ k * (((K : ℝ) + β) - (M : ℝ) * s) +
          lamBar ^ k * (((K : ℝ) + β) + (M : ℝ) * s) ∧
      (u ^ 2 - (d : ℤ) * v ^ 2 = 1 →
        (d : ℝ) * ((Q_k : ℝ) * β - (R₁ : ℝ)) ^ 2 - ((P_k : ℝ) * β - (R₂ : ℝ)) ^ 2 =
          (d : ℝ) * (M : ℝ) ^ 2 - ((K : ℝ) + β) ^ 2) := by
  dsimp only
  let P_k := pellNum (d : ℤ) u v k
  let Q_k := pellDen (d : ℤ) u v k
  let s : ℝ := Real.sqrt (d : ℝ)
  have hs2 : s ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  have hplus := pell_binet_plus d u v k
  have hminus := pell_binet_minus d u v k
  have h1 :
      2 * s * ((Q_k : ℝ) * β - ((P_k * M - Q_k * K : ℤ) : ℝ)) =
        (pellEigen d u v) ^ k * (((K : ℝ) + β) - (M : ℝ) * s) -
          (pellConj d u v) ^ k * (((K : ℝ) + β) + (M : ℝ) * s) := by
    rw [← hplus, ← hminus]
    push_cast
    ring
  have h2 :
      2 * ((P_k : ℝ) * β - (((d : ℤ) * Q_k * M - P_k * K : ℤ) : ℝ)) =
        (pellEigen d u v) ^ k * (((K : ℝ) + β) - (M : ℝ) * s) +
          (pellConj d u v) ^ k * (((K : ℝ) + β) + (M : ℝ) * s) := by
    rw [← hplus, ← hminus]
    push_cast
    calc 2 * ((P_k : ℝ) * β - ((d : ℝ) * (Q_k : ℝ) * (M : ℝ) - (P_k : ℝ) * (K : ℝ)))
        = 2 * ((P_k : ℝ) * β - (s ^ 2 * (Q_k : ℝ) * (M : ℝ) - (P_k : ℝ) * (K : ℝ))) := by
            rw [hs2]
      _ = ((P_k : ℝ) + (Q_k : ℝ) * s) * (((K : ℝ) + β) - (M : ℝ) * s) +
            ((P_k : ℝ) - (Q_k : ℝ) * s) * (((K : ℝ) + β) + (M : ℝ) * s) := by ring
  refine ⟨h1, h2, fun hunit => ?_⟩
  have hprod_one : (pellEigen d u v) ^ k * (pellConj d u v) ^ k = 1 := by
    rw [← mul_pow, pellEigen_mul_pellConj hunit, one_pow]
  have hfour :
      4 * ((d : ℝ) * ((Q_k : ℝ) * β - ((P_k * M - Q_k * K : ℤ) : ℝ)) ^ 2 -
          ((P_k : ℝ) * β - (((d : ℤ) * Q_k * M - P_k * K : ℤ) : ℝ)) ^ 2) =
        4 * ((d : ℝ) * (M : ℝ) ^ 2 - ((K : ℝ) + β) ^ 2) := by
    calc 4 * ((d : ℝ) * ((Q_k : ℝ) * β - ((P_k * M - Q_k * K : ℤ) : ℝ)) ^ 2 -
            ((P_k : ℝ) * β - (((d : ℤ) * Q_k * M - P_k * K : ℤ) : ℝ)) ^ 2)
        = (2 * s * ((Q_k : ℝ) * β - ((P_k * M - Q_k * K : ℤ) : ℝ))) ^ 2 -
            (2 * ((P_k : ℝ) * β - (((d : ℤ) * Q_k * M - P_k * K : ℤ) : ℝ))) ^ 2 := by
            rw [← hs2]; ring
      _ = ((pellEigen d u v) ^ k * (((K : ℝ) + β) - (M : ℝ) * s) -
              (pellConj d u v) ^ k * (((K : ℝ) + β) + (M : ℝ) * s)) ^ 2 -
            ((pellEigen d u v) ^ k * (((K : ℝ) + β) - (M : ℝ) * s) +
              (pellConj d u v) ^ k * (((K : ℝ) + β) + (M : ℝ) * s)) ^ 2 := by
            rw [h1, h2]
      _ = -4 * ((pellEigen d u v) ^ k * (pellConj d u v) ^ k) *
            (((K : ℝ) + β) ^ 2 - s ^ 2 * (M : ℝ) ^ 2) := by ring
      _ = 4 * ((d : ℝ) * (M : ℝ) ^ 2 - ((K : ℝ) + β) ^ 2) := by
            rw [hprod_one, hs2]; ring
  linarith

/-- **Inverse Hyperbolic Pell–Inhomogeneous Binet & Shifted-Norm Identity**:
for any `d : ℕ` and Pell unit `(u, v)` (`u² - d v² = 1`), step `k : ℕ`, integers `R₁, R₂ : ℤ`,
and real `β : ℝ`, setting `P_k = pellNum d u v k`, `Q_k = pellDen d u v k`,
`ε_k = Q_k β - R₁`, `η_k = P_k β - R₂`, `M_k = P_k R₁ - Q_k R₂`, and
`K_k = d Q_k R₁ - P_k R₂`:
1. `M_k = Q_k η_k - P_k ε_k` and `K_k + β = P_k η_k - d Q_k ε_k`,
2. `M_k √d - (K_k + β) = -λ̄^k (η_k + √d ε_k)`,
3. `M_k √d + (K_k + β) = λ^k (η_k - √d ε_k)`, and
4. `d M_k² - (K_k + β)² = d ε_k² - η_k²`. -/
theorem pell_hyperbolic_inverse_binet_and_norm {d : ℕ} {u v : ℤ}
    (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1) (k : ℕ) (R₁ R₂ : ℤ) (β : ℝ) :
    let P_k := pellNum (d : ℤ) u v k
    let Q_k := pellDen (d : ℤ) u v k
    let ε_k : ℝ := (Q_k : ℝ) * β - (R₁ : ℝ)
    let η_k : ℝ := (P_k : ℝ) * β - (R₂ : ℝ)
    let M_k : ℤ := P_k * R₁ - Q_k * R₂
    let K_k : ℤ := (d : ℤ) * Q_k * R₁ - P_k * R₂
    let s : ℝ := Real.sqrt (d : ℝ)
    (M_k : ℝ) = (Q_k : ℝ) * η_k - (P_k : ℝ) * ε_k ∧
      (K_k : ℝ) + β = (P_k : ℝ) * η_k - (d : ℝ) * (Q_k : ℝ) * ε_k ∧
      (M_k : ℝ) * s - ((K_k : ℝ) + β) = -(pellConj d u v) ^ k * (η_k + s * ε_k) ∧
      (M_k : ℝ) * s + ((K_k : ℝ) + β) = (pellEigen d u v) ^ k * (η_k - s * ε_k) ∧
      (d : ℝ) * (M_k : ℝ) ^ 2 - ((K_k : ℝ) + β) ^ 2 = (d : ℝ) * ε_k ^ 2 - η_k ^ 2 := by
  dsimp only
  let P_k := pellNum (d : ℤ) u v k
  let Q_k := pellDen (d : ℤ) u v k
  let s : ℝ := Real.sqrt (d : ℝ)
  have hs2 : s ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  have hnorm_z : P_k ^ 2 - (d : ℤ) * Q_k ^ 2 = 1 := by
    dsimp [P_k, Q_k]; rw [pell_norm_pow, hunit, one_pow]
  have hnorm_r : (P_k : ℝ) ^ 2 - (d : ℝ) * (Q_k : ℝ) ^ 2 = 1 := by exact_mod_cast hnorm_z
  have hplus := pell_binet_plus d u v k
  have hminus := pell_binet_minus d u v k
  have hM : ((P_k * R₁ - Q_k * R₂ : ℤ) : ℝ) =
      (Q_k : ℝ) * ((P_k : ℝ) * β - (R₂ : ℝ)) - (P_k : ℝ) * ((Q_k : ℝ) * β - (R₁ : ℝ)) := by
    push_cast; ring
  have hK : (((d : ℤ) * Q_k * R₁ - P_k * R₂ : ℤ) : ℝ) + β =
      (P_k : ℝ) * ((P_k : ℝ) * β - (R₂ : ℝ)) -
        (d : ℝ) * (Q_k : ℝ) * ((Q_k : ℝ) * β - (R₁ : ℝ)) := by
    push_cast
    calc ((d : ℝ) * (Q_k : ℝ) * (R₁ : ℝ) - (P_k : ℝ) * (R₂ : ℝ)) + β
        = ((d : ℝ) * (Q_k : ℝ) * (R₁ : ℝ) - (P_k : ℝ) * (R₂ : ℝ)) + 1 * β := by ring
      _ = ((d : ℝ) * (Q_k : ℝ) * (R₁ : ℝ) - (P_k : ℝ) * (R₂ : ℝ)) +
            ((P_k : ℝ) ^ 2 - (d : ℝ) * (Q_k : ℝ) ^ 2) * β := by rw [hnorm_r]
      _ = (P_k : ℝ) * ((P_k : ℝ) * β - (R₂ : ℝ)) -
            (d : ℝ) * (Q_k : ℝ) * ((Q_k : ℝ) * β - (R₁ : ℝ)) := by ring
  have hK_s : (((d : ℤ) * Q_k * R₁ - P_k * R₂ : ℤ) : ℝ) + β =
      (P_k : ℝ) * ((P_k : ℝ) * β - (R₂ : ℝ)) -
        s ^ 2 * (Q_k : ℝ) * ((Q_k : ℝ) * β - (R₁ : ℝ)) := by
    rw [hs2]; exact hK
  change (P_k : ℝ) + (Q_k : ℝ) * s = (pellEigen d u v) ^ k at hplus
  change (P_k : ℝ) - (Q_k : ℝ) * s = (pellConj d u v) ^ k at hminus
  have hdiff :
      ((P_k * R₁ - Q_k * R₂ : ℤ) : ℝ) * s - ((((d : ℤ) * Q_k * R₁ - P_k * R₂ : ℤ) : ℝ) + β) =
        -(pellConj d u v) ^ k * (((P_k : ℝ) * β - (R₂ : ℝ)) + s * ((Q_k : ℝ) * β - (R₁ : ℝ))) := by
    rw [hM, hK_s, ← hminus]
    ring
  have hsum :
      ((P_k * R₁ - Q_k * R₂ : ℤ) : ℝ) * s + ((((d : ℤ) * Q_k * R₁ - P_k * R₂ : ℤ) : ℝ) + β) =
        (pellEigen d u v) ^ k * (((P_k : ℝ) * β - (R₂ : ℝ)) - s * ((Q_k : ℝ) * β - (R₁ : ℝ))) := by
    rw [hM, hK_s, ← hplus]
    ring
  have hprod_one : (pellConj d u v) ^ k * (pellEigen d u v) ^ k = 1 := by
    rw [← mul_pow, mul_comm, pellEigen_mul_pellConj hunit, one_pow]
  have hsq :
      (d : ℝ) * ((P_k * R₁ - Q_k * R₂ : ℤ) : ℝ) ^ 2 -
          ((((d : ℤ) * Q_k * R₁ - P_k * R₂ : ℤ) : ℝ) + β) ^ 2 =
        (d : ℝ) * ((Q_k : ℝ) * β - (R₁ : ℝ)) ^ 2 - ((P_k : ℝ) * β - (R₂ : ℝ)) ^ 2 := by
    calc (d : ℝ) * ((P_k * R₁ - Q_k * R₂ : ℤ) : ℝ) ^ 2 -
            ((((d : ℤ) * Q_k * R₁ - P_k * R₂ : ℤ) : ℝ) + β) ^ 2
        = (((P_k * R₁ - Q_k * R₂ : ℤ) : ℝ) * s -
              ((((d : ℤ) * Q_k * R₁ - P_k * R₂ : ℤ) : ℝ) + β)) *
            (((P_k * R₁ - Q_k * R₂ : ℤ) : ℝ) * s +
              ((((d : ℤ) * Q_k * R₁ - P_k * R₂ : ℤ) : ℝ) + β)) := by
            rw [← hs2]; ring
      _ = -((pellConj d u v) ^ k * (pellEigen d u v) ^ k) *
            (((P_k : ℝ) * β - (R₂ : ℝ)) ^ 2 - s ^ 2 * ((Q_k : ℝ) * β - (R₁ : ℝ)) ^ 2) := by
            rw [hdiff, hsum]; ring
      _ = (d : ℝ) * ((Q_k : ℝ) * β - (R₁ : ℝ)) ^ 2 - ((P_k : ℝ) * β - (R₂ : ℝ)) ^ 2 := by
            rw [hprod_one, hs2]; ring
  exact ⟨hM, hK, hdiff, hsum, hsq⟩

/-! ## Section 2: Quantitative Log-Free Hyperbolic Pell Balancing -/

private lemma nat_lt_two_pow_real : ∀ n : ℕ, (n : ℝ) < (2 : ℝ) ^ n
  | 0 => by norm_num
  | n + 1 => by
      have ih := nat_lt_two_pow_real n
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      push_cast
      rw [pow_succ]
      linarith

/-- **Quantitative Log-Free Hyperbolic Pell Balancing Theorem**:
for any non-square `d : ℕ`, Pell unit `(u, v)` (`u² - d v² = 1`, `1 ≤ u`, `1 ≤ v`), real `β : ℝ`,
positive integer `m ≥ 1`, and `0 < ε ≤ 1` such that either `m ‖m √d - β‖ < ε` or
`m ‖m √d + β‖ < ε`, there exists a Pell step `k ≥ 1` (`Q = (pellDen d u v k).toNat`,
`P = pellNum d u v k`) satisfying:
1. `1 ≤ Q` and `(m : ℝ) / ((2 √d + 1) √ε) ≤ Q`,
2. `‖Q β‖ ≤ ((λ + 1) / (2 √d)) √(3 √d ε)` and `‖P β‖ ≤ ((λ + 1) / 2) √(3 √d ε)`, and
3. `Q ‖Q √d‖ ‖Q β‖ ≤ ((λ + 1) / (2 √d (√d + 1))) √(3 √d ε)`. -/
theorem pell_hyperbolic_balancing_step {d : ℕ} (hd : ¬ IsSquare d)
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1)
    (β : ℝ) {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (hhit : (m : ℝ) * nearestIntDist ((m : ℝ) * Real.sqrt (d : ℝ) - β) < ε ∨
      (m : ℝ) * nearestIntDist ((m : ℝ) * Real.sqrt (d : ℝ) + β) < ε) :
    ∃ k : ℕ, 1 ≤ k ∧
      let Q := (pellDen (d : ℤ) u v k).toNat
      let P := pellNum (d : ℤ) u v k
      let s := Real.sqrt (d : ℝ)
      let lam := pellEigen d u v
      1 ≤ Q ∧
        (m : ℝ) / ((2 * s + 1) * Real.sqrt ε) ≤ (Q : ℝ) ∧
        nearestIntDist ((Q : ℝ) * β) ≤ ((lam + 1) / (2 * s)) * Real.sqrt (3 * s * ε) ∧
        nearestIntDist ((P : ℝ) * β) ≤ ((lam + 1) / 2) * Real.sqrt (3 * s * ε) ∧
        (Q : ℝ) * nearestIntDist ((Q : ℝ) * s) * nearestIntDist ((Q : ℝ) * β) ≤
          ((lam + 1) / (2 * s * (s + 1))) * Real.sqrt (3 * s * ε) := by
  classical
  have hd2 : 2 ≤ d := two_le_of_not_isSquare hd
  let s : ℝ := Real.sqrt (d : ℝ)
  have hs_gt1 : 1 < s := by
    dsimp [s]; rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (show 1 < d by omega))
  have hs_pos : 0 < s := lt_trans zero_lt_one hs_gt1
  have hs2 : s ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  let lam : ℝ := pellEigen d u v
  let lamBar : ℝ := pellConj d u v
  have hlam_gt2 : 2 < lam := two_lt_pellEigen hd hu hv
  have hlam_pos : 0 < lam := by linarith
  have hlamBar_pos : 0 < lamBar := (pellConj_pos_and_lt_half hd hu hv hunit).1
  have hlam_mul : lam * lamBar = 1 := pellEigen_mul_pellConj hunit
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨β₀, hβ₀_sign, hhit₀⟩ :
      ∃ β₀ : ℝ, (β₀ = β ∨ β₀ = -β) ∧ (m : ℝ) * nearestIntDist ((m : ℝ) * s - β₀) < ε := by
    rcases hhit with h1 | h2
    · exact ⟨β, Or.inl rfl, h1⟩
    · refine ⟨-β, Or.inr rfl, ?_⟩
      simpa [sub_neg_eq_add] using h2
  let K : ℤ := round ((m : ℝ) * s - β₀)
  let δ_plus : ℝ := |((K : ℝ) + β₀) - (m : ℝ) * s|
  let Δ_minus : ℝ := |((K : ℝ) + β₀) + (m : ℝ) * s|
  have hδ_eq : δ_plus = nearestIntDist ((m : ℝ) * s - β₀) := by
    dsimp [δ_plus, K, nearestIntDist]
    rw [← abs_neg]
    congr 1; ring
  have hδ_half : δ_plus ≤ 1 / 2 := by
    rw [hδ_eq]; exact nearestIntDist_le_half _
  let A : ℝ := ε / (m : ℝ)
  let B : ℝ := 3 * (m : ℝ) * s
  have hA_pos : 0 < A := div_pos hε_pos hm_pos
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hδ_le_A : δ_plus ≤ A := by
    dsimp [A]; rw [le_div_iff₀ hm_pos, mul_comm, hδ_eq]; exact le_of_lt hhit₀
  have hΔ_le_B : Δ_minus ≤ B := by
    have htri : Δ_minus ≤ 2 * (m : ℝ) * s + δ_plus := by
      have hid : ((K : ℝ) + β₀) + (m : ℝ) * s =
          2 * (m : ℝ) * s + (((K : ℝ) + β₀) - (m : ℝ) * s) := by ring
      dsimp [Δ_minus, δ_plus]
      rw [hid]
      exact (abs_add_le _ _).trans (by
        rw [abs_of_pos (by positivity)])
    have h1 : (1 / 2 : ℝ) ≤ (m : ℝ) * s := by
      calc (1 / 2 : ℝ) ≤ 1 * 1 := by norm_num
        _ ≤ (m : ℝ) * s := mul_le_mul hm_ge1 (le_of_lt hs_gt1) zero_le_one (le_of_lt hm_pos)
    dsimp [B]; linarith
  let T : ℝ := Real.sqrt (B / A)
  have hBA_gt1 : 1 < B / A := by
    have hA_le1 : A ≤ 1 := by
      dsimp [A]; rw [div_le_one hm_pos]; exact le_trans hε_le1 hm_ge1
    have hB_gt3 : 3 < B := by
      dsimp [B]
      have h1 : (1 : ℝ) < (m : ℝ) * s := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ < 1 * s := by linarith
          _ ≤ (m : ℝ) * s := mul_le_mul_of_nonneg_right hm_ge1 (le_of_lt hs_pos)
      linarith
    rw [one_lt_div hA_pos]; linarith
  have hT_gt1 : 1 < T := by
    dsimp [T]; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hBA_gt1
  have hT_pos : 0 < T := lt_trans zero_lt_one hT_gt1
  have hex : ∃ k : ℕ, T ≤ lam ^ k := by
    let n : ℕ := Nat.floor T + 1
    refine ⟨n, ?_⟩
    have h1 : T < (n : ℝ) := by
      dsimp [n]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one T
    have h2 : (n : ℝ) < (2 : ℝ) ^ n := nat_lt_two_pow_real n
    have h3 : (2 : ℝ) ^ n ≤ lam ^ n := pow_le_pow_left₀ (by norm_num) (le_of_lt hlam_gt2) n
    linarith
  let k : ℕ := Nat.find hex
  have hk_spec : T ≤ lam ^ k := Nat.find_spec hex
  have hk_ge1 : 1 ≤ k := by
    by_contra hk0; push Not at hk0
    have h0 : k = 0 := by omega
    rw [h0, pow_zero] at hk_spec
    linarith
  have hk_prev : lam ^ (k - 1) < T := by
    have hnot := Nat.find_min hex (show k - 1 < k by omega)
    linarith
  have hlam_k_lt : lam ^ k < lam * T := by
    have hidx : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hidx, pow_succ']
    exact mul_lt_mul_of_pos_left hk_prev hlam_pos
  have hlamBar_k_le : lamBar ^ k ≤ 1 / T := by
    have hprod_k : lam ^ k * lamBar ^ k = 1 := by rw [← mul_pow, hlam_mul, one_pow]
    rw [le_div_iff₀ hT_pos]
    calc lamBar ^ k * T ≤ lamBar ^ k * lam ^ k :=
          mul_le_mul_of_nonneg_left hk_spec (pow_nonneg (le_of_lt hlamBar_pos) k)
      _ = 1 := by rw [mul_comm, hprod_k]
  have hAB_eq : A * B = 3 * s * ε := by
    dsimp only [A, B]
    calc (ε / (m : ℝ)) * (3 * (m : ℝ) * s)
        = (3 * s) * ((ε / (m : ℝ)) * (m : ℝ)) := by ring
      _ = 3 * s * ε := by rw [div_mul_cancel₀ _ (ne_of_gt hm_pos), mul_assoc]
  have hAT_eq : A * T = Real.sqrt (3 * s * ε) := by
    have hsq_AT : (A * T) ^ 2 = 3 * s * ε := by
      dsimp only [T]
      rw [mul_pow, Real.sq_sqrt (le_of_lt (div_pos hB_pos hA_pos))]
      calc A ^ 2 * (B / A) = A * (A * (B / A)) := by ring
        _ = A * B := by rw [mul_div_cancel₀ _ (ne_of_gt hA_pos)]
        _ = 3 * s * ε := hAB_eq
    rw [← Real.sqrt_sq (mul_nonneg (le_of_lt hA_pos) (le_of_lt hT_pos)), hsq_AT]
  have hB_div_T : B * (1 / T) = Real.sqrt (3 * s * ε) := by
    have hT_ne : T ≠ 0 := ne_of_gt hT_pos
    have h1 : (A * T) * (B * (1 / T)) = A * B := by
      calc (A * T) * (B * (1 / T)) = (A * B) * (T * (1 / T)) := by ring
        _ = A * B := by rw [mul_one_div_cancel hT_ne, mul_one]
    rw [hAT_eq, hAB_eq] at h1
    have hrt_pos : 0 < Real.sqrt (3 * s * ε) := Real.sqrt_pos.mpr (by positivity)
    have h2 : Real.sqrt (3 * s * ε) * (B * (1 / T)) =
        Real.sqrt (3 * s * ε) * Real.sqrt (3 * s * ε) := by
      rw [Real.mul_self_sqrt (by positivity)]; exact h1
    exact mul_left_cancel₀ (ne_of_gt hrt_pos) h2
  have hsum_err :
      lam ^ k * δ_plus + lamBar ^ k * Δ_minus ≤ (lam + 1) * Real.sqrt (3 * s * ε) := by
    have hterm1 : lam ^ k * δ_plus ≤ lam * Real.sqrt (3 * s * ε) := by
      calc lam ^ k * δ_plus ≤ lam ^ k * A :=
            mul_le_mul_of_nonneg_left hδ_le_A (pow_nonneg (le_of_lt hlam_pos) k)
        _ ≤ (lam * T) * A := mul_le_mul_of_nonneg_right (le_of_lt hlam_k_lt) (le_of_lt hA_pos)
        _ = lam * (A * T) := by ring
        _ = lam * Real.sqrt (3 * s * ε) := by rw [hAT_eq]
    have hterm2 : lamBar ^ k * Δ_minus ≤ Real.sqrt (3 * s * ε) := by
      calc lamBar ^ k * Δ_minus ≤ lamBar ^ k * B :=
            mul_le_mul_of_nonneg_left hΔ_le_B (pow_nonneg (le_of_lt hlamBar_pos) k)
        _ ≤ (1 / T) * B := mul_le_mul_of_nonneg_right hlamBar_k_le (le_of_lt hB_pos)
        _ = B * (1 / T) := mul_comm _ _
        _ = Real.sqrt (3 * s * ε) := hB_div_T
    linarith
  obtain ⟨hfwd1, hfwd2, _⟩ := pell_hyperbolic_forward_binet_and_norm d u v (m : ℤ) K k β₀
  let P_k := pellNum (d : ℤ) u v k
  let Q_k := pellDen (d : ℤ) u v k
  let R₁ : ℤ := P_k * (m : ℤ) - Q_k * K
  let R₂ : ℤ := (d : ℤ) * Q_k * (m : ℤ) - P_k * K
  have hQ_abs :
      |(Q_k : ℝ) * β₀ - (R₁ : ℝ)| ≤ ((lam + 1) / (2 * s)) * Real.sqrt (3 * s * ε) := by
    have h2s_abs :
        2 * s * |(Q_k : ℝ) * β₀ - (R₁ : ℝ)| ≤ (lam + 1) * Real.sqrt (3 * s * ε) := by
      have habs_lhs : |2 * s * ((Q_k : ℝ) * β₀ - (R₁ : ℝ))| =
          2 * s * |(Q_k : ℝ) * β₀ - (R₁ : ℝ)| := by
        rw [abs_mul, abs_of_pos (mul_pos two_pos hs_pos)]
      rw [← habs_lhs, hfwd1]
      calc |lam ^ k * (((K : ℝ) + β₀) - ((m : ℤ) : ℝ) * s) -
              lamBar ^ k * (((K : ℝ) + β₀) + ((m : ℤ) : ℝ) * s)|
          ≤ |lam ^ k * (((K : ℝ) + β₀) - ((m : ℤ) : ℝ) * s)| +
              |lamBar ^ k * (((K : ℝ) + β₀) + ((m : ℤ) : ℝ) * s)| := abs_sub _ _
        _ = lam ^ k * δ_plus + lamBar ^ k * Δ_minus := by
              rw [Int.cast_natCast, abs_mul, abs_mul,
                abs_of_pos (pow_pos hlam_pos k), abs_of_pos (pow_pos hlamBar_pos k)]
        _ ≤ (lam + 1) * Real.sqrt (3 * s * ε) := hsum_err
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos two_pos hs_pos)]
    linarith
  have hP_abs :
      |(P_k : ℝ) * β₀ - (R₂ : ℝ)| ≤ ((lam + 1) / 2) * Real.sqrt (3 * s * ε) := by
    have h2_abs : 2 * |(P_k : ℝ) * β₀ - (R₂ : ℝ)| ≤ (lam + 1) * Real.sqrt (3 * s * ε) := by
      have habs_lhs : |2 * ((P_k : ℝ) * β₀ - (R₂ : ℝ))| =
          2 * |(P_k : ℝ) * β₀ - (R₂ : ℝ)| := by
        rw [abs_mul, abs_of_pos two_pos]
      rw [← habs_lhs, hfwd2]
      calc |lam ^ k * (((K : ℝ) + β₀) - ((m : ℤ) : ℝ) * s) +
              lamBar ^ k * (((K : ℝ) + β₀) + ((m : ℤ) : ℝ) * s)|
          ≤ |lam ^ k * (((K : ℝ) + β₀) - ((m : ℤ) : ℝ) * s)| +
              |lamBar ^ k * (((K : ℝ) + β₀) + ((m : ℤ) : ℝ) * s)| := abs_add_le _ _
        _ = lam ^ k * δ_plus + lamBar ^ k * Δ_minus := by
              rw [Int.cast_natCast, abs_mul, abs_mul,
                abs_of_pos (pow_pos hlam_pos k), abs_of_pos (pow_pos hlamBar_pos k)]
        _ ≤ (lam + 1) * Real.sqrt (3 * s * ε) := hsum_err
    linarith
  have hunit_sq : (u ^ 2 - (d : ℤ) * v ^ 2) ^ 2 = 1 := by rw [hunit, one_pow]
  obtain ⟨hQ_ge1, _, hQ_sqrt_le⟩ := pellDen_mul_nearestIntDist_sqrt_le hd2 hu hv hunit_sq hk_ge1
  let Q : ℕ := Q_k.toNat
  have hQ_pos_z : 1 ≤ Q_k :=
    le_trans (by exact_mod_cast hk_ge1)
      (pellNum_pos_and_pellDen_ge (by omega : 1 ≤ (d : ℤ)) hu hv k).2
  have hP_pos_z : 1 ≤ P_k :=
    (pellNum_pos_and_pellDen_ge (by omega : 1 ≤ (d : ℤ)) hu hv k).1
  have hQ_cast : (Q : ℝ) = (Q_k : ℝ) := by
    have hz : (Q : ℤ) = Q_k := Int.toNat_of_nonneg (by omega)
    exact_mod_cast hz
  have hsign_eq : ∀ z : ℝ, nearestIntDist (z * β) = nearestIntDist (z * β₀) := by
    intro z
    rcases hβ₀_sign with rfl | rfl
    · rfl
    · rw [mul_neg, nearestIntDist_neg]
  have hQβ_le : nearestIntDist ((Q : ℝ) * β) ≤ ((lam + 1) / (2 * s)) * Real.sqrt (3 * s * ε) := by
    rw [hQ_cast, hsign_eq]
    exact le_trans (nearestIntDist_le_abs_sub_int _ R₁) hQ_abs
  have hPβ_le : nearestIntDist ((P_k : ℝ) * β) ≤ ((lam + 1) / 2) * Real.sqrt (3 * s * ε) := by
    rw [hsign_eq]
    exact le_trans (nearestIntDist_le_abs_sub_int _ R₂) hP_abs
  have hPk_le_Qk : (P_k : ℝ) ≤ (s + 1) * (Q : ℝ) := by
    have hnorm_k : (P_k : ℝ) ^ 2 - s ^ 2 * (Q : ℝ) ^ 2 = 1 := by
      rw [hs2, hQ_cast]
      have hz : P_k ^ 2 - (d : ℤ) * Q_k ^ 2 = 1 := by
        dsimp [P_k, Q_k]; rw [pell_norm_pow, hunit, one_pow]
      exact_mod_cast hz
    have hQ1_r : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
    have hQ2_ge1 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := one_le_pow₀ hQ1_r
    have h2sQ2_nn : 0 ≤ 2 * s * (Q : ℝ) ^ 2 := by positivity
    have hexp : ((s + 1) * (Q : ℝ)) ^ 2 = s ^ 2 * (Q : ℝ) ^ 2 + 2 * s * (Q : ℝ) ^ 2 + (Q : ℝ) ^ 2 := by
      ring
    have hsq_le : (P_k : ℝ) ^ 2 ≤ ((s + 1) * (Q : ℝ)) ^ 2 := by linarith
    have hPk_nn : 0 ≤ (P_k : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ P_k by omega)
    have hrhs_nn : 0 ≤ (s + 1) * (Q : ℝ) := by positivity
    rw [← Real.sqrt_sq hPk_nn, ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hsq_le
  have hQ_lower : (m : ℝ) / ((2 * s + 1) * Real.sqrt ε) ≤ (Q : ℝ) := by
    have hT_ge : (m : ℝ) / Real.sqrt ε ≤ T := by
      have h1 : ((m : ℝ) / Real.sqrt ε) ^ 2 ≤ B / A := by
        rw [div_pow, Real.sq_sqrt (le_of_lt hε_pos)]
        dsimp [A, B]
        rw [div_div_eq_mul_div, mul_comm (3 * (m : ℝ) * s),
          show (m : ℝ) * (3 * (m : ℝ) * s) = (3 * s) * (m : ℝ) ^ 2 by ring]
        apply div_le_div_of_nonneg_right _ (le_of_lt hε_pos)
        calc (m : ℝ) ^ 2 = 1 * (m : ℝ) ^ 2 := (one_mul _).symm
          _ ≤ (3 * s) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      rw [← Real.sqrt_sq (div_nonneg (le_of_lt hm_pos) (Real.sqrt_nonneg ε))]
      exact Real.sqrt_le_sqrt h1
    have hlam_le_Q : lam ^ k ≤ (2 * s + 1) * (Q : ℝ) := by
      have hbp := pell_binet_plus d u v k
      change (P_k : ℝ) + (Q_k : ℝ) * s = lam ^ k at hbp
      rw [← hbp, ← hQ_cast]
      linarith
    have hm_div_le : (m : ℝ) / Real.sqrt ε ≤ (2 * s + 1) * (Q : ℝ) :=
      le_trans hT_ge (le_trans hk_spec hlam_le_Q)
    rw [div_le_iff₀ (mul_pos (by positivity) (Real.sqrt_pos.mpr hε_pos))]
    have hrew : (Q : ℝ) * ((2 * s + 1) * Real.sqrt ε) = ((2 * s + 1) * (Q : ℝ)) * Real.sqrt ε := by
      ring
    rw [hrew, ← div_le_iff₀ (Real.sqrt_pos.mpr hε_pos)]
    exact hm_div_le
  have hprod_le :
      (Q : ℝ) * nearestIntDist ((Q : ℝ) * s) * nearestIntDist ((Q : ℝ) * β) ≤
        ((lam + 1) / (2 * s * (s + 1))) * Real.sqrt (3 * s * ε) := by
    calc (Q : ℝ) * nearestIntDist ((Q : ℝ) * s) * nearestIntDist ((Q : ℝ) * β)
        ≤ (1 / (s + 1)) * (((lam + 1) / (2 * s)) * Real.sqrt (3 * s * ε)) :=
          mul_le_mul hQ_sqrt_le hQβ_le (nearestIntDist_nonneg _) (by positivity)
      _ = ((1 / (s + 1)) * ((lam + 1) / (2 * s))) * Real.sqrt (3 * s * ε) := (mul_assoc _ _ _).symm
      _ = ((lam + 1) / (2 * s * (s + 1))) * Real.sqrt (3 * s * ε) := by
          rw [div_mul_div_comm, one_mul, mul_comm (s + 1) (2 * s)]
  exact ⟨k, hk_ge1, hQ_ge1, hQ_lower, hQβ_le, hPβ_le, hprod_le⟩

/-! ## Section 3: Complete Bidirectional Three-Way Equivalence & `(√2, √3)` Reduction -/

/-- 1D twisted inhomogeneous Diophantine decay `liminf_{|M| → ∞} |M| · ‖M √d - β‖ = 0`
(i.e. `β ∉ Bad_{√d}`). -/
def TwistedInhomogeneousDecay (d : ℕ) (β : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ M₀ : ℕ, ∃ M : ℤ, M₀ ≤ M.natAbs ∧ 1 ≤ M.natAbs ∧
    (M.natAbs : ℝ) * nearestIntDist ((M : ℝ) * Real.sqrt (d : ℝ) - β) < ε

/-- Asymptotic collapse `liminf_{|M| → ∞} |d M² - (K + β)²| = 0` of the shifted Pell norm form. -/
def ShiftedPellNormCollapse (d : ℕ) (β : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ M₀ : ℕ, ∃ M K : ℤ, M₀ ≤ M.natAbs ∧ 1 ≤ M.natAbs ∧
    |(d : ℝ) * (M : ℝ) ^ 2 - ((K : ℝ) + β) ^ 2| < ε

/-- Simultaneous 2D Pell toral origin-clustering `liminf_{k → ∞} max(‖Q_k β‖, ‖P_k β‖) = 0`. -/
def PellToralOriginCluster (d : ℕ) (u v : ℤ) (β : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∀ K₀ : ℕ, ∃ k ≥ K₀, 1 ≤ k ∧
    max (nearestIntDist ((pellDen (d : ℤ) u v k : ℝ) * β))
      (nearestIntDist ((pellNum (d : ℤ) u v k : ℝ) * β)) < δ

private lemma int_cast_sq_eq_natAbs_cast_sq (M : ℤ) :
    (M : ℝ) ^ 2 = (M.natAbs : ℝ) ^ 2 := by
  rcases Int.natAbs_eq M with h | h
  · conv_lhs => rw [h]
    rw [Int.cast_natCast]
  · conv_lhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, neg_sq]

private lemma int_cast_abs_eq_natAbs_cast (M : ℤ) :
    |(M : ℝ)| = (M.natAbs : ℝ) := by
  rcases Int.natAbs_eq M with h | h
  · conv_lhs => rw [h]
    rw [Int.cast_natCast]
    exact abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)
  · conv_lhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, abs_neg]
    exact abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)

/-- **Unconditional Equivalence Between Twisted Inhomogeneous Decay & Shifted Pell Norm Collapse**:
for **every** non-square `d : ℕ` and **every** `β ∈ ℝ`,
`TwistedInhomogeneousDecay d β ↔ ShiftedPellNormCollapse d β`. -/
theorem twistedInhomogeneousDecay_iff_shiftedPellNormCollapse {d : ℕ} (hd : ¬ IsSquare d)
    (β : ℝ) :
    TwistedInhomogeneousDecay d β ↔ ShiftedPellNormCollapse d β := by
  have hd2 : 2 ≤ d := two_le_of_not_isSquare hd
  let s : ℝ := Real.sqrt (d : ℝ)
  have hs_gt1 : 1 < s := by
    dsimp [s]; rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (show 1 < d by omega))
  have hs_pos : 0 < s := lt_trans zero_lt_one hs_gt1
  have hs2 : s ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  constructor
  · intro htwist ε hε M₀
    obtain ⟨M, hM₀, hM1, hlt⟩ := htwist (ε / (3 * s)) (div_pos hε (by positivity)) M₀
    let K : ℤ := round ((M : ℝ) * s - β)
    let m : ℕ := M.natAbs
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM1
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm1_r
    have hdiff_eq : |(M : ℝ) * s - ((K : ℝ) + β)| = nearestIntDist ((M : ℝ) * s - β) := by
      dsimp only [K, nearestIntDist]
      congr 1; ring
    have hsum_le : |(M : ℝ) * s + ((K : ℝ) + β)| ≤ 3 * (m : ℝ) * s := by
      have hid : (M : ℝ) * s + ((K : ℝ) + β) =
          2 * (M : ℝ) * s - ((M : ℝ) * s - ((K : ℝ) + β)) := by ring
      have htri : |(M : ℝ) * s + ((K : ℝ) + β)| ≤
          |2 * (M : ℝ) * s| + |(M : ℝ) * s - ((K : ℝ) + β)| := by
        rw [hid]; exact abs_sub _ _
      have habs2 : |2 * (M : ℝ) * s| = 2 * (m : ℝ) * s := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, int_cast_abs_eq_natAbs_cast, abs_of_pos hs_pos]
      have hhalf : |(M : ℝ) * s - ((K : ℝ) + β)| ≤ 1 / 2 := by
        rw [hdiff_eq]; exact nearestIntDist_le_half _
      have hms : (1 / 2 : ℝ) ≤ (m : ℝ) * s := by
        calc (1 / 2 : ℝ) ≤ 1 * 1 := by norm_num
          _ ≤ (m : ℝ) * s := mul_le_mul hm1_r (le_of_lt hs_gt1) zero_le_one (le_of_lt hm_pos)
      linarith
    have hprod_lt : |(d : ℝ) * (M : ℝ) ^ 2 - ((K : ℝ) + β) ^ 2| < ε := by
      have hfac : (d : ℝ) * (M : ℝ) ^ 2 - ((K : ℝ) + β) ^ 2 =
          ((M : ℝ) * s - ((K : ℝ) + β)) * ((M : ℝ) * s + ((K : ℝ) + β)) := by
        rw [← hs2]; ring
      rw [hfac, abs_mul, hdiff_eq]
      have h3sm_ne : 3 * (m : ℝ) * s ≠ 0 := by positivity
      have h1 : nearestIntDist ((M : ℝ) * s - β) < ε / (3 * (m : ℝ) * s) := by
        have hlt' := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * s)).mp hlt
        rw [lt_div_iff₀ (by positivity)]
        dsimp [m]; linarith
      calc nearestIntDist ((M : ℝ) * s - β) * |(M : ℝ) * s + ((K : ℝ) + β)|
          ≤ nearestIntDist ((M : ℝ) * s - β) * (3 * (m : ℝ) * s) :=
            mul_le_mul_of_nonneg_left hsum_le (nearestIntDist_nonneg _)
        _ < (ε / (3 * (m : ℝ) * s)) * (3 * (m : ℝ) * s) :=
            mul_lt_mul_of_pos_right h1 (by positivity)
        _ = ε := div_mul_cancel₀ ε h3sm_ne
    exact ⟨M, K, hM₀, hM1, hprod_lt⟩
  · intro hnorm ε hε M₀
    obtain ⟨M, K, hM₀, hM1, hlt⟩ := hnorm ε hε M₀
    let m : ℕ := M.natAbs
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM1
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm1_r
    have hsum_pos : 0 < (m : ℝ) * s + |(K : ℝ) + β| :=
      add_pos_of_pos_of_nonneg (mul_pos hm_pos hs_pos) (abs_nonneg _)
    have hfac : |(d : ℝ) * (M : ℝ) ^ 2 - ((K : ℝ) + β) ^ 2| =
        |((m : ℝ) * s - |(K : ℝ) + β|)| * ((m : ℝ) * s + |(K : ℝ) + β|) := by
      have hid : (d : ℝ) * (M : ℝ) ^ 2 - ((K : ℝ) + β) ^ 2 =
          ((m : ℝ) * s - |(K : ℝ) + β|) * ((m : ℝ) * s + |(K : ℝ) + β|) := by
        have hsq1 : (d : ℝ) * (M : ℝ) ^ 2 = ((m : ℝ) * s) ^ 2 := by
          rw [int_cast_sq_eq_natAbs_cast_sq, ← hs2]; ring
        have hsq2 : ((K : ℝ) + β) ^ 2 = |(K : ℝ) + β| ^ 2 := (sq_abs _).symm
        rw [hsq1, hsq2]; ring
      rw [hid, abs_mul, abs_of_pos hsum_pos]
    have hm_lt_sum : (m : ℝ) < (m : ℝ) * s + |(K : ℝ) + β| := by
      have h1 : (m : ℝ) * 1 < (m : ℝ) * s := mul_lt_mul_of_pos_left hs_gt1 hm_pos
      have h2 : 0 ≤ |(K : ℝ) + β| := abs_nonneg _
      linarith
    have hm_err_lt : (m : ℝ) * |((m : ℝ) * s - |(K : ℝ) + β|)| < ε := by
      have h1 : |((m : ℝ) * s - |(K : ℝ) + β|)| * (m : ℝ) ≤
          |((m : ℝ) * s - |(K : ℝ) + β|)| * ((m : ℝ) * s + |(K : ℝ) + β|) :=
        mul_le_mul_of_nonneg_left (le_of_lt hm_lt_sum) (abs_nonneg _)
      rw [← hfac] at h1
      linarith
    by_cases hKβ : 0 ≤ (K : ℝ) + β
    · refine ⟨(m : ℤ), ?_, ?_, ?_⟩
      · simpa using hM₀
      · simpa using hM1
      · rw [Int.natAbs_natCast, Int.cast_natCast]
        have hnd : nearestIntDist ((m : ℝ) * s - β) ≤ |((m : ℝ) * s - |(K : ℝ) + β|)| := by
          rw [abs_of_nonneg hKβ]
          have hid : ((m : ℝ) * s - β) - (K : ℝ) = (m : ℝ) * s - ((K : ℝ) + β) := by ring
          have h := nearestIntDist_le_abs_sub_int ((m : ℝ) * s - β) K
          rwa [hid] at h
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnd (le_of_lt hm_pos)) hm_err_lt
    · push Not at hKβ
      let M' : ℤ := -(m : ℤ)
      refine ⟨M', ?_, ?_, ?_⟩
      · dsimp [M']; simpa using hM₀
      · dsimp [M']; simpa using hM1
      · have hM'_abs : M'.natAbs = m := by dsimp [M']; rw [Int.natAbs_neg, Int.natAbs_natCast]
        rw [hM'_abs]
        have hnd : nearestIntDist ((M' : ℝ) * s - β) ≤ |((m : ℝ) * s - |(K : ℝ) + β|)| := by
          rw [abs_of_neg hKβ]
          have hid : ((M' : ℝ) * s - β) - (K : ℝ) =
              -((m : ℝ) * s - (-((K : ℝ) + β))) := by
            dsimp [M']; push_cast; ring
          have h := nearestIntDist_le_abs_sub_int ((M' : ℝ) * s - β) K
          rw [hid, abs_neg] at h
          exact h
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnd (le_of_lt hm_pos)) hm_err_lt

private lemma pellDen_strictMono_pos {d u v : ℤ} (hd : 1 ≤ d) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → pellDen d u v k₁ < pellDen d u v k₂ := by
  have hstep : ∀ k : ℕ, pellDen d u v k < pellDen d u v (k + 1) := by
    intro k
    rcases pellNum_pos_and_pellDen_ge hd hu hv k with ⟨hP, hQ⟩
    have hQ0 : 0 ≤ pellDen d u v k := le_trans (Nat.cast_nonneg k) hQ
    rw [pellDen_succ]
    have h1 : 1 ≤ v * pellNum d u v k := by nlinarith
    have h2 : pellDen d u v k ≤ u * pellDen d u v k := by nlinarith
    omega
  intro k₁ k₂ hlt
  induction hlt with
  | refl => exact hstep k₁
  | @step j _ ih => exact lt_trans ih (hstep j)

private lemma mul_div_two_mul_cancel {C : ℝ} (x : ℝ) (hC : C ≠ 0) :
    C * (x / (2 * C)) = x / 2 := by
  field_simp [hC]

/-- **Unconditional Deduction: Twisted Inhomogeneous Decay Implies 2D Pell Origin-Clustering & Littlewood**:
for **every** non-square `d : ℕ`, **every** Pell unit `(u, v)` (`u² - d v² = 1`, `1 ≤ u`, `1 ≤ v`),
and **every** `β ∈ ℝ`, `TwistedInhomogeneousDecay d β` unconditionally implies both
`PellToralOriginCluster d u v β` and `LittlewoodPair (Real.sqrt d) β`. -/
theorem pellToralOriginCluster_and_littlewoodPair_of_twistedInhomogeneousDecay
    {d : ℕ} (hd : ¬ IsSquare d)
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1)
    {β : ℝ} (htwist : TwistedInhomogeneousDecay d β) :
    PellToralOriginCluster d u v β ∧ LittlewoodPair (Real.sqrt (d : ℝ)) β := by
  have hd2 : 2 ≤ d := two_le_of_not_isSquare hd
  let s : ℝ := Real.sqrt (d : ℝ)
  have hs_gt1 : 1 < s := by
    dsimp [s]; rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (show 1 < d by omega))
  have hs_pos : 0 < s := lt_trans zero_lt_one hs_gt1
  let lam : ℝ := pellEigen d u v
  have hlam_gt2 : 2 < lam := two_lt_pellEigen hd hu hv
  have hhit_from_M : ∀ {M : ℤ} {ε₀ : ℝ},
      (M.natAbs : ℝ) * nearestIntDist ((M : ℝ) * s - β) < ε₀ →
      (M.natAbs : ℝ) * nearestIntDist ((M.natAbs : ℝ) * s - β) < ε₀ ∨
        (M.natAbs : ℝ) * nearestIntDist ((M.natAbs : ℝ) * s + β) < ε₀ := by
    intro M ε₀ hlt
    rcases Int.natAbs_eq M with h | h
    · left
      have hcast : (M : ℝ) = (M.natAbs : ℝ) := by
        conv_lhs => rw [h]
        rw [Int.cast_natCast]
      have hsub : (M : ℝ) * s - β = (M.natAbs : ℝ) * s - β := by rw [hcast]
      rw [← hsub]
      exact hlt
    · right
      have hcast : (M : ℝ) = -(M.natAbs : ℝ) := by
        conv_lhs => rw [h]
        rw [Int.cast_neg, Int.cast_natCast]
      have hneg : (M : ℝ) * s - β = -((M.natAbs : ℝ) * s + β) := by rw [hcast]; ring
      rw [hneg, nearestIntDist_neg] at hlt
      exact hlt
  let C_max : ℝ := ((lam + 1) / 2) * Real.sqrt (3 * s) + 1
  have hC_pos : 0 < C_max := by dsimp [C_max]; positivity
  refine ⟨?_, ?_⟩
  · intro δ hδ K₀
    let ε₀ : ℝ := min 1 ((δ / (2 * C_max)) ^ 2)
    have hε₀_pos : 0 < ε₀ := lt_min one_pos (pow_pos (div_pos hδ (mul_pos two_pos hC_pos)) 2)
    have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
    let Q_K₀ : ℤ := pellDen (d : ℤ) u v K₀
    let M_need : ℕ := Nat.floor (((Q_K₀.natAbs : ℝ) + 1) * (2 * s + 1)) + 1
    obtain ⟨M, hM_ge, hM1, hM_lt⟩ := htwist ε₀ hε₀_pos M_need
    obtain ⟨k, hk1, _, hQ_lo, hQβ, hPβ, _⟩ :=
      pell_hyperbolic_balancing_step hd hu hv hunit β hM1 hε₀_pos hε₀_le1 (hhit_from_M hM_lt)
    let Q := (pellDen (d : ℤ) u v k).toNat
    have hQ_pos_z : 1 ≤ pellDen (d : ℤ) u v k :=
      le_trans (by exact_mod_cast hk1)
        (pellNum_pos_and_pellDen_ge (by omega : 1 ≤ (d : ℤ)) hu hv k).2
    have hQ_eq : (Q : ℝ) = (pellDen (d : ℤ) u v k : ℝ) := by
      have hz : (Q : ℤ) = pellDen (d : ℤ) u v k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast hz
    have hQ_gt_QK₀ : Q_K₀ < pellDen (d : ℤ) u v k := by
      have hrt_le1 : Real.sqrt ε₀ ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hε₀_le1
      have h1 : (M.natAbs : ℝ) / (2 * s + 1) ≤ (Q : ℝ) := by
        calc (M.natAbs : ℝ) / (2 * s + 1)
            ≤ (M.natAbs : ℝ) / ((2 * s + 1) * Real.sqrt ε₀) := by
              apply div_le_div_of_nonneg_left (Nat.cast_nonneg _)
                (mul_pos (by positivity) (Real.sqrt_pos.mpr hε₀_pos))
              calc (2 * s + 1) * Real.sqrt ε₀ ≤ (2 * s + 1) * 1 :=
                    mul_le_mul_of_nonneg_left hrt_le1 (by positivity)
                _ = 2 * s + 1 := mul_one _
          _ ≤ (Q : ℝ) := hQ_lo
      have h2 : (Q_K₀.natAbs : ℝ) < (M.natAbs : ℝ) / (2 * s + 1) := by
        rw [lt_div_iff₀ (by positivity)]
        have hfl := Nat.lt_floor_add_one (((Q_K₀.natAbs : ℝ) + 1) * (2 * s + 1))
        have hge_r : (M_need : ℝ) ≤ (M.natAbs : ℝ) := by exact_mod_cast hM_ge
        dsimp only [M_need] at hge_r
        rw [Nat.cast_add, Nat.cast_one] at hge_r
        linarith
      have h3 : (Q_K₀ : ℝ) ≤ (Q_K₀.natAbs : ℝ) := by
        have := le_abs_self (Q_K₀ : ℝ)
        rwa [int_cast_abs_eq_natAbs_cast] at this
      have h4 : (Q_K₀ : ℝ) < (pellDen (d : ℤ) u v k : ℝ) := by
        rw [← hQ_eq]; linarith
      exact_mod_cast h4
    have hk_ge_K₀ : K₀ ≤ k := by
      by_contra hlt_k; push Not at hlt_k
      have hmono := pellDen_strictMono_pos (by omega : 1 ≤ (d : ℤ)) hu hv hlt_k
      omega
    have hrt_factor : Real.sqrt (3 * s * ε₀) = Real.sqrt (3 * s) * Real.sqrt ε₀ :=
      Real.sqrt_mul (by positivity) ε₀
    have hrt_ε₀_le : Real.sqrt ε₀ ≤ δ / (2 * C_max) := by
      have hle : ε₀ ≤ (δ / (2 * C_max)) ^ 2 := min_le_right _ _
      rw [← Real.sqrt_sq (le_of_lt (div_pos hδ (mul_pos two_pos hC_pos)))]
      exact Real.sqrt_le_sqrt hle
    have hC_cancel : C_max * (δ / (2 * C_max)) = δ / 2 :=
      mul_div_two_mul_cancel δ (ne_of_gt hC_pos)
    have hQβ_lt : nearestIntDist ((pellDen (d : ℤ) u v k : ℝ) * β) < δ := by
      rw [← hQ_eq]
      have hcoeff_le : ((lam + 1) / (2 * s)) * Real.sqrt (3 * s) < C_max := by
        have h1 : (lam + 1) / (2 * s) ≤ (lam + 1) / 2 :=
          div_le_div_of_nonneg_left (by linarith) two_pos (by linarith)
        have h2 : ((lam + 1) / (2 * s)) * Real.sqrt (3 * s) ≤
            ((lam + 1) / 2) * Real.sqrt (3 * s) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        dsimp only [C_max]; linarith
      calc nearestIntDist ((Q : ℝ) * β)
          ≤ ((lam + 1) / (2 * s)) * Real.sqrt (3 * s * ε₀) := hQβ
        _ = (((lam + 1) / (2 * s)) * Real.sqrt (3 * s)) * Real.sqrt ε₀ := by
            rw [hrt_factor]; ring
        _ ≤ C_max * (δ / (2 * C_max)) :=
            mul_le_mul (le_of_lt hcoeff_le) hrt_ε₀_le (Real.sqrt_nonneg _) (le_of_lt hC_pos)
        _ = δ / 2 := hC_cancel
        _ < δ := half_lt_self hδ
    have hPβ_lt : nearestIntDist ((pellNum (d : ℤ) u v k : ℝ) * β) < δ := by
      have hcoeff_lt : ((lam + 1) / 2) * Real.sqrt (3 * s) < C_max := by
        dsimp only [C_max]; linarith
      calc nearestIntDist ((pellNum (d : ℤ) u v k : ℝ) * β)
          ≤ ((lam + 1) / 2) * Real.sqrt (3 * s * ε₀) := hPβ
        _ = (((lam + 1) / 2) * Real.sqrt (3 * s)) * Real.sqrt ε₀ := by
            rw [hrt_factor]; ring
        _ ≤ C_max * (δ / (2 * C_max)) :=
            mul_le_mul (le_of_lt hcoeff_lt) hrt_ε₀_le (Real.sqrt_nonneg _) (le_of_lt hC_pos)
        _ = δ / 2 := hC_cancel
        _ < δ := half_lt_self hδ
    exact ⟨k, hk_ge_K₀, hk1, max_lt hQβ_lt hPβ_lt⟩
  · intro η hη N₀
    let ε₀ : ℝ := min 1 ((η / (2 * C_max)) ^ 2)
    have hε₀_pos : 0 < ε₀ := lt_min one_pos (pow_pos (div_pos hη (mul_pos two_pos hC_pos)) 2)
    have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
    let M_need : ℕ := Nat.floor (((N₀ : ℝ) + 1) * (2 * s + 1)) + 1
    obtain ⟨M, hM_ge, hM1, hM_lt⟩ := htwist ε₀ hε₀_pos M_need
    obtain ⟨k, _, hQ1, hQ_lo, _, _, hprod⟩ :=
      pell_hyperbolic_balancing_step hd hu hv hunit β hM1 hε₀_pos hε₀_le1 (hhit_from_M hM_lt)
    let Q := (pellDen (d : ℤ) u v k).toNat
    have hrt_le1 : Real.sqrt ε₀ ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hε₀_le1
    have hQ_ge_N₀ : N₀ ≤ Q := by
      have h1 : (M.natAbs : ℝ) / (2 * s + 1) ≤ (Q : ℝ) := by
        calc (M.natAbs : ℝ) / (2 * s + 1)
            ≤ (M.natAbs : ℝ) / ((2 * s + 1) * Real.sqrt ε₀) := by
              apply div_le_div_of_nonneg_left (Nat.cast_nonneg _)
                (mul_pos (by positivity) (Real.sqrt_pos.mpr hε₀_pos))
              calc (2 * s + 1) * Real.sqrt ε₀ ≤ (2 * s + 1) * 1 :=
                    mul_le_mul_of_nonneg_left hrt_le1 (by positivity)
                _ = 2 * s + 1 := mul_one _
          _ ≤ (Q : ℝ) := hQ_lo
      have h2 : (N₀ : ℝ) < (M.natAbs : ℝ) / (2 * s + 1) := by
        rw [lt_div_iff₀ (by positivity)]
        have hfl := Nat.lt_floor_add_one (((N₀ : ℝ) + 1) * (2 * s + 1))
        have hge_r : (M_need : ℝ) ≤ (M.natAbs : ℝ) := by exact_mod_cast hM_ge
        dsimp only [M_need] at hge_r
        rw [Nat.cast_add, Nat.cast_one] at hge_r
        linarith
      have hlt_r : (N₀ : ℝ) < (Q : ℝ) := lt_of_lt_of_le h2 h1
      exact le_of_lt (by exact_mod_cast hlt_r)
    have hrt_factor : Real.sqrt (3 * s * ε₀) = Real.sqrt (3 * s) * Real.sqrt ε₀ :=
      Real.sqrt_mul (by positivity) ε₀
    have hrt_ε₀_le : Real.sqrt ε₀ ≤ η / (2 * C_max) := by
      have hle : ε₀ ≤ (η / (2 * C_max)) ^ 2 := min_le_right _ _
      rw [← Real.sqrt_sq (le_of_lt (div_pos hη (mul_pos two_pos hC_pos)))]
      exact Real.sqrt_le_sqrt hle
    have hcoeff_lt : ((lam + 1) / (2 * s * (s + 1))) * Real.sqrt (3 * s) < C_max := by
      have hden_ge2 : 2 ≤ 2 * s * (s + 1) := by
        have h1 : (2 : ℝ) ≤ 2 * s := by linarith
        calc (2 : ℝ) = 2 * 1 := by ring
          _ ≤ (2 * s) * (s + 1) := mul_le_mul h1 (by linarith) zero_le_one (by positivity)
      have h1 : (lam + 1) / (2 * s * (s + 1)) ≤ (lam + 1) / 2 :=
        div_le_div_of_nonneg_left (by linarith) two_pos hden_ge2
      have h2 : ((lam + 1) / (2 * s * (s + 1))) * Real.sqrt (3 * s) ≤
          ((lam + 1) / 2) * Real.sqrt (3 * s) :=
        mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      dsimp only [C_max]; linarith
    have hC_cancel_η : C_max * (η / (2 * C_max)) = η / 2 :=
      mul_div_two_mul_cancel η (ne_of_gt hC_pos)
    have hprod_lt :
        (Q : ℝ) * nearestIntDist ((Q : ℝ) * s) * nearestIntDist ((Q : ℝ) * β) < η := by
      calc (Q : ℝ) * nearestIntDist ((Q : ℝ) * s) * nearestIntDist ((Q : ℝ) * β)
          ≤ ((lam + 1) / (2 * s * (s + 1))) * Real.sqrt (3 * s * ε₀) := hprod
        _ = (((lam + 1) / (2 * s * (s + 1))) * Real.sqrt (3 * s)) * Real.sqrt ε₀ := by
            rw [hrt_factor]; ring
        _ ≤ C_max * (η / (2 * C_max)) :=
            mul_le_mul (le_of_lt hcoeff_lt) hrt_ε₀_le (Real.sqrt_nonneg _) (le_of_lt hC_pos)
        _ = η / 2 := hC_cancel_η
        _ < η := half_lt_self hη
    exact ⟨Q, hQ_ge_N₀, hQ1, hprod_lt⟩

/-- **Complete Bidirectional Equivalence Between 2D Pell Toral Origin-Clustering & 1D Twisted Inhomogeneous Decay**:
for every non-square `d : ℕ`, every Pell unit `(u, v)` (`u² - d v² = 1`, `1 ≤ u`, `1 ≤ v`), and
every `β ∉ ℤ[√d]` (`∀ m k₀ : ℤ, m √d - k₀ ≠ β`),
`PellToralOriginCluster d u v β ↔ TwistedInhomogeneousDecay d β`
(and hence also `↔ ShiftedPellNormCollapse d β`). -/
theorem pellToralOriginCluster_iff_twistedInhomogeneousDecay {d : ℕ} (hd : ¬ IsSquare d)
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1)
    {β : ℝ} (hnot_int : ∀ m k₀ : ℤ, (m : ℝ) * Real.sqrt (d : ℝ) - (k₀ : ℝ) ≠ β) :
    PellToralOriginCluster d u v β ↔ TwistedInhomogeneousDecay d β := by
  refine ⟨?_, fun h =>
    (pellToralOriginCluster_and_littlewoodPair_of_twistedInhomogeneousDecay hd hu hv hunit h).1⟩
  intro hcluster ε hε M₀
  have hd2 : 2 ≤ d := two_le_of_not_isSquare hd
  let s : ℝ := Real.sqrt (d : ℝ)
  have hs_gt1 : 1 < s := by
    dsimp [s]; rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (show 1 < d by omega))
  have hs_pos : 0 < s := lt_trans zero_lt_one hs_gt1
  let lam : ℝ := pellEigen d u v
  let lamBar : ℝ := pellConj d u v
  have hlam_pos : 0 < lam := lt_trans two_pos (two_lt_pellEigen hd hu hv)
  obtain ⟨hlamBar_pos, hlamBar_lt_half⟩ := pellConj_pos_and_lt_half hd hu hv hunit
  have hlam_mul : lam * lamBar = 1 := pellEigen_mul_pellConj hunit
  let B : ℕ := max M₀ 1
  let I : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hI_ne : I.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  obtain ⟨M_min, hM_min_mem, hM_min_le⟩ :=
    Finset.exists_min_image I (fun M : ℤ => nearestIntDist ((M : ℝ) * s - β)) hI_ne
  let μ : ℝ := nearestIntDist ((M_min : ℝ) * s - β)
  have hμ_pos : 0 < μ := by
    refine lt_of_le_of_ne (nearestIntDist_nonneg _) (fun h0 => ?_)
    have habs0 : |((M_min : ℝ) * s - β) - (round ((M_min : ℝ) * s - β) : ℝ)| = 0 := h0.symm
    have hsub0 : ((M_min : ℝ) * s - β) - (round ((M_min : ℝ) * s - β) : ℝ) = 0 :=
      abs_eq_zero.mp habs0
    exact hnot_int M_min (round ((M_min : ℝ) * s - β)) (by linarith)
  let δ : ℝ := min (1 / 2) (Real.sqrt (ε / (2 * (1 + s))))
  have hδ_pos : 0 < δ :=
    lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos hε (by positivity)))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  let K₀ : ℕ := Nat.floor ((1 + s) / μ) + 1
  have hpow_lt_μ : (1 + s) * (1 / 2 : ℝ) ^ K₀ < μ := by
    have h1 : (1 + s) / μ < (K₀ : ℝ) := by
      dsimp only [K₀]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
    have h2 : (K₀ : ℝ) < (2 : ℝ) ^ K₀ := nat_lt_two_pow_real K₀
    have h3 : (1 + s) / μ < (2 : ℝ) ^ K₀ := lt_trans h1 h2
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ K₀ := pow_pos two_pos K₀
    have h4 : 1 + s < μ * (2 : ℝ) ^ K₀ := by
      rw [mul_comm]; exact (div_lt_iff₀ hμ_pos).mp h3
    have hpow_eq : (1 / 2 : ℝ) ^ K₀ = 1 / (2 : ℝ) ^ K₀ := one_div_pow 2 K₀
    rw [hpow_eq, mul_one_div, div_lt_iff₀ h2pow_pos]
    exact h4
  obtain ⟨k, hk_ge, hk1, hmax_lt⟩ := hcluster δ hδ_pos K₀
  let P_k : ℤ := pellNum (d : ℤ) u v k
  let Q_k : ℤ := pellDen (d : ℤ) u v k
  let R₁ : ℤ := round ((Q_k : ℝ) * β)
  let R₂ : ℤ := round ((P_k : ℝ) * β)
  let ε_k : ℝ := (Q_k : ℝ) * β - (R₁ : ℝ)
  let η_k : ℝ := (P_k : ℝ) * β - (R₂ : ℝ)
  let M_k : ℤ := P_k * R₁ - Q_k * R₂
  let K_k : ℤ := (d : ℤ) * Q_k * R₁ - P_k * R₂
  have hεk_lt : |ε_k| < δ := (max_lt_iff.mp hmax_lt).1
  have hηk_lt : |η_k| < δ := (max_lt_iff.mp hmax_lt).2
  obtain ⟨hMk_eq, _, hdiff_eq, _, _⟩ :=
    pell_hyperbolic_inverse_binet_and_norm hunit k R₁ R₂ β
  have hPQ_pos := pellNum_pos_and_pellDen_ge (by omega : 1 ≤ (d : ℤ)) hu hv k
  have hQk_pos : (1 : ℝ) ≤ (Q_k : ℝ) := by
    have : 1 ≤ Q_k := le_trans (by exact_mod_cast hk1) hPQ_pos.2
    exact_mod_cast this
  have hPk_pos : (1 : ℝ) ≤ (P_k : ℝ) := by exact_mod_cast hPQ_pos.1
  have hMk_le : (M_k.natAbs : ℝ) ≤ lam ^ k * δ := by
    rw [← int_cast_abs_eq_natAbs_cast, hMk_eq]
    have hQk_gt0 : (0 : ℝ) < (Q_k : ℝ) := lt_of_lt_of_le zero_lt_one hQk_pos
    have hPk_gt0 : (0 : ℝ) < (P_k : ℝ) := lt_of_lt_of_le zero_lt_one hPk_pos
    have htri : |(Q_k : ℝ) * η_k - (P_k : ℝ) * ε_k| ≤
        (Q_k : ℝ) * |η_k| + (P_k : ℝ) * |ε_k| := by
      calc |(Q_k : ℝ) * η_k - (P_k : ℝ) * ε_k|
          ≤ |(Q_k : ℝ) * η_k| + |(P_k : ℝ) * ε_k| := abs_sub _ _
        _ = (Q_k : ℝ) * |η_k| + (P_k : ℝ) * |ε_k| := by
            rw [abs_mul, abs_mul, abs_of_pos hQk_gt0, abs_of_pos hPk_gt0]
    have hsum_lam : (Q_k : ℝ) + (P_k : ℝ) ≤ lam ^ k := by
      have hbp := pell_binet_plus d u v k
      change (P_k : ℝ) + (Q_k : ℝ) * s = lam ^ k at hbp
      have hQs : (Q_k : ℝ) ≤ (Q_k : ℝ) * s := by
        calc (Q_k : ℝ) = (Q_k : ℝ) * 1 := (mul_one _).symm
          _ ≤ (Q_k : ℝ) * s := mul_le_mul_of_nonneg_left (le_of_lt hs_gt1) (le_of_lt hQk_gt0)
      rw [← hbp]; linarith
    have hQη : (Q_k : ℝ) * |η_k| ≤ (Q_k : ℝ) * δ :=
      mul_le_mul_of_nonneg_left (le_of_lt hηk_lt) (le_of_lt hQk_gt0)
    have hPε : (P_k : ℝ) * |ε_k| ≤ (P_k : ℝ) * δ :=
      mul_le_mul_of_nonneg_left (le_of_lt hεk_lt) (le_of_lt hPk_gt0)
    calc |(Q_k : ℝ) * η_k - (P_k : ℝ) * ε_k|
        ≤ (Q_k : ℝ) * δ + (P_k : ℝ) * δ := by linarith
      _ = ((Q_k : ℝ) + (P_k : ℝ)) * δ := by ring
      _ ≤ lam ^ k * δ := mul_le_mul_of_nonneg_right hsum_lam (le_of_lt hδ_pos)
  have hnd_Mk_le : nearestIntDist ((M_k : ℝ) * s - β) ≤ lamBar ^ k * (1 + s) * δ := by
    have hid : ((M_k : ℝ) * s - β) - (K_k : ℝ) = (M_k : ℝ) * s - ((K_k : ℝ) + β) := by ring
    have h1 := nearestIntDist_le_abs_sub_int ((M_k : ℝ) * s - β) K_k
    rw [hid, hdiff_eq, neg_mul, abs_neg, abs_mul, abs_of_pos (pow_pos hlamBar_pos k)] at h1
    have h2 : |η_k + s * ε_k| ≤ (1 + s) * δ := by
      have hsε : s * |ε_k| ≤ s * δ := mul_le_mul_of_nonneg_left (le_of_lt hεk_lt) (le_of_lt hs_pos)
      calc |η_k + s * ε_k| ≤ |η_k| + |s * ε_k| := abs_add_le _ _
        _ = |η_k| + s * |ε_k| := by rw [abs_mul, abs_of_pos hs_pos]
        _ ≤ δ + s * δ := by linarith
        _ = (1 + s) * δ := by ring
    calc nearestIntDist ((M_k : ℝ) * s - β)
        ≤ lamBar ^ k * |η_k + s * ε_k| := h1
      _ ≤ lamBar ^ k * ((1 + s) * δ) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (le_of_lt hlamBar_pos) k)
      _ = lamBar ^ k * (1 + s) * δ := by ring
  have hMk_gt_B : B < M_k.natAbs := by
    by_contra hle_B; push Not at hle_B
    have hmem : M_k ∈ I := by
      simp only [I, Finset.mem_Icc]
      have habs : |M_k| ≤ (B : ℤ) := by
        have : (M_k.natAbs : ℤ) ≤ (B : ℤ) := by exact_mod_cast hle_B
        rwa [Int.natCast_natAbs] at this
      exact abs_le.mp habs
    have hμ_le : μ ≤ nearestIntDist ((M_k : ℝ) * s - β) := hM_min_le M_k hmem
    have hpow_le : lamBar ^ k ≤ (1 / 2 : ℝ) ^ K₀ := by
      calc lamBar ^ k ≤ (1 / 2 : ℝ) ^ k :=
            pow_le_pow_left₀ (le_of_lt hlamBar_pos) (le_of_lt hlamBar_lt_half) k
        _ ≤ (1 / 2 : ℝ) ^ K₀ :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge
    have hδ_le1 : δ ≤ 1 := le_trans hδ_le_half (by norm_num)
    have hlt_μ : nearestIntDist ((M_k : ℝ) * s - β) < μ := by
      calc nearestIntDist ((M_k : ℝ) * s - β)
          ≤ lamBar ^ k * (1 + s) * δ := hnd_Mk_le
        _ ≤ (1 / 2 : ℝ) ^ K₀ * (1 + s) * 1 := by
            have h1 : lamBar ^ k * (1 + s) ≤ (1 / 2 : ℝ) ^ K₀ * (1 + s) :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
            exact mul_le_mul h1 hδ_le1 (le_of_lt hδ_pos) (by positivity)
        _ = (1 + s) * (1 / 2 : ℝ) ^ K₀ := by ring
        _ < μ := hpow_lt_μ
    linarith
  have hprod_lt : (M_k.natAbs : ℝ) * nearestIntDist ((M_k : ℝ) * s - β) < ε := by
    have hδ_sq : δ ^ 2 ≤ ε / (2 * (1 + s)) := by
      have hle : δ ≤ Real.sqrt (ε / (2 * (1 + s))) := min_le_right _ _
      calc δ ^ 2 ≤ (Real.sqrt (ε / (2 * (1 + s)))) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt hδ_pos) hle 2
        _ = ε / (2 * (1 + s)) := Real.sq_sqrt (le_of_lt (div_pos hε (by positivity)))
    have hlam_k_one : lam ^ k * lamBar ^ k = 1 := by rw [← mul_pow, hlam_mul, one_pow]
    have h1s_ne : 1 + s ≠ 0 := by positivity
    calc (M_k.natAbs : ℝ) * nearestIntDist ((M_k : ℝ) * s - β)
        ≤ (lam ^ k * δ) * (lamBar ^ k * (1 + s) * δ) :=
          mul_le_mul hMk_le hnd_Mk_le (nearestIntDist_nonneg _) (by positivity)
      _ = (lam ^ k * lamBar ^ k) * (1 + s) * δ ^ 2 := by ring
      _ = (1 + s) * δ ^ 2 := by rw [hlam_k_one, one_mul]
      _ ≤ (1 + s) * (ε / (2 * (1 + s))) :=
          mul_le_mul_of_nonneg_left hδ_sq (by positivity)
      _ = ε / 2 := mul_div_two_mul_cancel ε h1s_ne
      _ < ε := half_lt_self hε
  exact ⟨M_k, le_trans (le_max_left M₀ 1) (le_of_lt hMk_gt_B),
    le_trans (le_max_right M₀ 1) (le_of_lt hMk_gt_B), hprod_lt⟩

/-- **Biquadratic Three-Way Hyperbolic Pell–Inhomogeneous Equivalence & Littlewood Resolution**:
for any distinct non-square surds `(√a, √b)` with `¬ IsSquare (a * b)` and any Pell unit `(u, v)`
(`u² - a v² = 1`, `1 ≤ u`, `1 ≤ v`):
1. `PellToralOriginCluster a u v √b ↔ TwistedInhomogeneousDecay a √b`,
2. `TwistedInhomogeneousDecay a √b ↔ ShiftedPellNormCollapse a √b`, and
3. `TwistedInhomogeneousDecay a √b ∨ TwistedInhomogeneousDecay b √a → LittlewoodPair √a √b`. -/
theorem biquadratic_pell_inhomogeneous_three_way_equivalence {a b : ℕ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hunit : u ^ 2 - (a : ℤ) * v ^ 2 = 1) :
    (PellToralOriginCluster a u v (Real.sqrt (b : ℝ)) ↔
        TwistedInhomogeneousDecay a (Real.sqrt (b : ℝ))) ∧
      (TwistedInhomogeneousDecay a (Real.sqrt (b : ℝ)) ↔
        ShiftedPellNormCollapse a (Real.sqrt (b : ℝ))) ∧
      (TwistedInhomogeneousDecay a (Real.sqrt (b : ℝ)) ∨
        TwistedInhomogeneousDecay b (Real.sqrt (a : ℝ)) →
        LittlewoodPair (Real.sqrt (a : ℝ)) (Real.sqrt (b : ℝ))) := by
  have hnot_int : ∀ m k₀ : ℤ,
      (m : ℝ) * Real.sqrt (a : ℝ) - (k₀ : ℝ) ≠ Real.sqrt (b : ℝ) := by
    intro m k₀ heq
    have hz : (m : ℝ) * Real.sqrt (a : ℝ) + ((-1 : ℤ) : ℝ) * Real.sqrt (b : ℝ) + ((-k₀ : ℤ) : ℝ) = 0 := by
      push_cast; linarith
    obtain ⟨_, hv0, _⟩ := biquadratic_int_linear_independent ha hb hab hz
    omega
  refine ⟨pellToralOriginCluster_iff_twistedInhomogeneousDecay ha hu hv hunit hnot_int,
    twistedInhomogeneousDecay_iff_shiftedPellNormCollapse ha (Real.sqrt (b : ℝ)), ?_⟩
  rintro (ht_a | ht_b)
  · exact (pellToralOriginCluster_and_littlewoodPair_of_twistedInhomogeneousDecay
      ha hu hv hunit ht_a).2
  · obtain ⟨ub, vb, hub, hvb, hunit_b⟩ := exists_pell_unit hb
    have hlp_ba : LittlewoodPair (Real.sqrt (b : ℝ)) (Real.sqrt (a : ℝ)) :=
      (pellToralOriginCluster_and_littlewoodPair_of_twistedInhomogeneousDecay
        hb (by omega) hvb hunit_b ht_b).2
    intro η hη N₀
    obtain ⟨q, hqN, hq1, hlt⟩ := hlp_ba η hη N₀
    exact ⟨q, hqN, hq1, by simpa [mul_assoc, mul_comm, mul_left_comm] using hlt⟩

/-- **Specialization to `(√2, √3)` with Canonical Pell Unit `(3, 2)` (`3² - 2 · 2² = 1`)**:
`PellToralOriginCluster 2 3 2 √3 ↔ TwistedInhomogeneousDecay 2 √3 ↔ ShiftedPellNormCollapse 2 √3`,
and either `TwistedInhomogeneousDecay 2 √3` or `TwistedInhomogeneousDecay 3 √2` unconditionally
proves `LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)`. -/
theorem sqrt2_sqrt3_pell_inhomogeneous_three_way_equivalence :
    (PellToralOriginCluster 2 3 2 (Real.sqrt 3) ↔
        TwistedInhomogeneousDecay 2 (Real.sqrt 3)) ∧
      (TwistedInhomogeneousDecay 2 (Real.sqrt 3) ↔
        ShiftedPellNormCollapse 2 (Real.sqrt 3)) ∧
      (TwistedInhomogeneousDecay 2 (Real.sqrt 3) ∨
        TwistedInhomogeneousDecay 3 (Real.sqrt 2) →
        LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)) := by
  have hnot2 : ¬ IsSquare (2 : ℕ) := by
    rintro ⟨k, hk⟩; rcases k with _ | _ | _ | k
    all_goals simp [Nat.add_mul, Nat.mul_add] at hk
    omega
  have hnot3 : ¬ IsSquare (3 : ℕ) := by
    rintro ⟨k, hk⟩; rcases k with _ | _ | _ | k
    all_goals simp [Nat.add_mul, Nat.mul_add] at hk
    omega
  have hnot6 : ¬ IsSquare (2 * 3 : ℕ) := by
    rintro ⟨k, hk⟩; rcases k with _ | _ | _ | _ | k
    all_goals simp [Nat.add_mul, Nat.mul_add] at hk
    omega
  simpa using biquadratic_pell_inhomogeneous_three_way_equivalence hnot2 hnot3 hnot6
    (u := 3) (v := 2) (by omega) (by omega) (by norm_num)

/-! ## Section 4: Multi-Denominator Weighted Linear-Form Criterion -/

/-- **Multi-Denominator Weighted Linear-Form Criterion for `(√d, β)`**:
for **every** non-square `d : ℕ` and **every** `β ∈ ℝ`, if
`∀ ε > 0, ∀ M₀ : ℕ, ∃ m ≥ M₀, 1 ≤ m ∧ ∃ n ≥ 1, n⁴ m min(‖m √d - n β‖, ‖m √d + n β‖) < ε`,
then `LittlewoodPair (Real.sqrt d) β` holds unconditionally. -/
theorem littlewoodPair_sqrt_of_weighted_linear_form_decay {d : ℕ} (hd : ¬ IsSquare d)
    {β : ℝ}
    (hdecay : ∀ ε > (0 : ℝ), ∀ M₀ : ℕ, ∃ m ≥ M₀, 1 ≤ m ∧ ∃ n : ℕ, 1 ≤ n ∧
      (n : ℝ) ^ 4 * (m : ℝ) *
        min (nearestIntDist ((m : ℝ) * Real.sqrt (d : ℝ) - (n : ℝ) * β))
          (nearestIntDist ((m : ℝ) * Real.sqrt (d : ℝ) + (n : ℝ) * β)) < ε) :
    LittlewoodPair (Real.sqrt (d : ℝ)) β := by
  obtain ⟨u, v, hu2, hv1, hunit⟩ := exists_pell_unit hd
  have hu1 : 1 ≤ u := by omega
  let s : ℝ := Real.sqrt (d : ℝ)
  have hd2 : 2 ≤ d := two_le_of_not_isSquare hd
  have hs_gt1 : 1 < s := by
    dsimp [s]; rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (show 1 < d by omega))
  have hs_pos : 0 < s := lt_trans zero_lt_one hs_gt1
  let lam : ℝ := pellEigen d u v
  have hlam_gt2 : 2 < lam := two_lt_pellEigen hd hu1 hv1
  let C₀ : ℝ := ((lam + 1) / (2 * s * (s + 1))) * Real.sqrt (3 * s) + 1
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  intro η hη N₀
  let ε₀ : ℝ := min 1 ((η / (2 * C₀)) ^ 2)
  have hε₀_pos : 0 < ε₀ := lt_min one_pos (pow_pos (div_pos hη (mul_pos two_pos hC₀_pos)) 2)
  have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
  let M_need : ℕ := Nat.floor (((N₀ : ℝ) + 1) * (2 * s + 1)) + 1
  obtain ⟨m, hm_ge, hm1, n, hn1, hlt_w⟩ := hdecay ε₀ hε₀_pos M_need
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_ge1
  have hn4_pos : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos hn_pos 4
  have hn4_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn_ge1
  let ε_n : ℝ := ε₀ / (n : ℝ) ^ 4
  have hεn_pos : 0 < ε_n := div_pos hε₀_pos hn4_pos
  have hεn_le1 : ε_n ≤ 1 := le_trans (div_le_self (le_of_lt hε₀_pos) hn4_ge1) hε₀_le1
  have hmin_lt :
      (m : ℝ) * min (nearestIntDist ((m : ℝ) * s - (n : ℝ) * β))
          (nearestIntDist ((m : ℝ) * s + (n : ℝ) * β)) < ε_n := by
    dsimp [ε_n]; rw [lt_div_iff₀ hn4_pos]; linarith
  have hhit_n :
      (m : ℝ) * nearestIntDist ((m : ℝ) * s - ((n : ℝ) * β)) < ε_n ∨
        (m : ℝ) * nearestIntDist ((m : ℝ) * s + ((n : ℝ) * β)) < ε_n := by
    rcases le_total (nearestIntDist ((m : ℝ) * s - (n : ℝ) * β))
        (nearestIntDist ((m : ℝ) * s + (n : ℝ) * β)) with hle | hle
    · left; rwa [min_eq_left hle] at hmin_lt
    · right; rwa [min_eq_right hle] at hmin_lt
  obtain ⟨k, hk1, hQ1, hQ_lo, hQnβ, _, _⟩ :=
    pell_hyperbolic_balancing_step hd hu1 hv1 hunit ((n : ℝ) * β) hm1 hεn_pos hεn_le1 hhit_n
  let Q : ℕ := (pellDen (d : ℤ) u v k).toNat
  let Q' : ℕ := n * Q
  have hQ'1 : 1 ≤ Q' := Nat.mul_le_mul hn1 hQ1
  have hQ'_ge_N₀ : N₀ ≤ Q' := by
    have hrt_le1 : Real.sqrt ε_n ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hεn_le1
    have h1 : (m : ℝ) / (2 * s + 1) ≤ (Q : ℝ) := by
      calc (m : ℝ) / (2 * s + 1)
          ≤ (m : ℝ) / ((2 * s + 1) * Real.sqrt ε_n) := by
            apply div_le_div_of_nonneg_left (Nat.cast_nonneg _)
              (mul_pos (by positivity) (Real.sqrt_pos.mpr hεn_pos))
            calc (2 * s + 1) * Real.sqrt ε_n ≤ (2 * s + 1) * 1 :=
                  mul_le_mul_of_nonneg_left hrt_le1 (by positivity)
              _ = 2 * s + 1 := mul_one _
        _ ≤ (Q : ℝ) := hQ_lo
    have h2 : (N₀ : ℝ) < (m : ℝ) / (2 * s + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      have hfl := Nat.lt_floor_add_one (((N₀ : ℝ) + 1) * (2 * s + 1))
      have hge_r : (M_need : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      dsimp only [M_need] at hge_r
      rw [Nat.cast_add, Nat.cast_one] at hge_r
      linarith
    have hN_lt_Q : (N₀ : ℝ) < (Q : ℝ) := lt_of_lt_of_le h2 h1
    have hQ_le_Q' : Q ≤ Q' := Nat.le_mul_of_pos_left Q hn1
    exact le_trans (le_of_lt (by exact_mod_cast hN_lt_Q)) hQ_le_Q'
  have hunit_sq : (u ^ 2 - (d : ℤ) * v ^ 2) ^ 2 = 1 := by rw [hunit, one_pow]
  have hQ_sqrt := (pellDen_mul_nearestIntDist_sqrt_le hd2 hu1 hv1 hunit_sq hk1).2.2
  have hscale_nd :
      nearestIntDist ((n : ℝ) * (Q : ℝ) * s) ≤ (n : ℝ) * nearestIntDist ((Q : ℝ) * s) := by
    rw [mul_assoc]
    exact nearestIntDist_nat_mul_le n ((Q : ℝ) * s)
  have hQ'_sqrt : (Q' : ℝ) * nearestIntDist ((Q' : ℝ) * s) ≤ (n : ℝ) ^ 2 / (s + 1) := by
    have hQ'_cast : (Q' : ℝ) = (n : ℝ) * (Q : ℝ) := by dsimp only [Q']; exact Nat.cast_mul n Q
    rw [hQ'_cast]
    calc ((n : ℝ) * (Q : ℝ)) * nearestIntDist (((n : ℝ) * (Q : ℝ)) * s)
        ≤ ((n : ℝ) * (Q : ℝ)) * ((n : ℝ) * nearestIntDist ((Q : ℝ) * s)) :=
          mul_le_mul_of_nonneg_left hscale_nd (by positivity)
      _ = (n : ℝ) ^ 2 * ((Q : ℝ) * nearestIntDist ((Q : ℝ) * s)) := by ring
      _ ≤ (n : ℝ) ^ 2 * (1 / (s + 1)) :=
          mul_le_mul_of_nonneg_left hQ_sqrt (sq_nonneg _)
      _ = (n : ℝ) ^ 2 / (s + 1) := by ring
  have hQ'β_eq : nearestIntDist ((Q' : ℝ) * β) = nearestIntDist ((Q : ℝ) * ((n : ℝ) * β)) := by
    have hQ'_cast : (Q' : ℝ) = (n : ℝ) * (Q : ℝ) := by dsimp only [Q']; exact Nat.cast_mul n Q
    rw [hQ'_cast]; ring_nf
  have hrt_εn : Real.sqrt (3 * s * ε_n) = Real.sqrt (3 * s) * Real.sqrt ε₀ / (n : ℝ) ^ 2 := by
    dsimp only [ε_n]
    have hn4_sq : (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 := by ring
    rw [mul_div_assoc', Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      hn4_sq, Real.sqrt_sq (sq_nonneg _)]
  have hrt_ε₀_le : Real.sqrt ε₀ ≤ η / (2 * C₀) := by
    have hle : ε₀ ≤ (η / (2 * C₀)) ^ 2 := min_le_right _ _
    rw [← Real.sqrt_sq (le_of_lt (div_pos hη (mul_pos two_pos hC₀_pos)))]
    exact Real.sqrt_le_sqrt hle
  have hcoeff_lt : ((lam + 1) / (2 * s * (s + 1))) * Real.sqrt (3 * s) < C₀ := by
    dsimp only [C₀]; linarith
  have hC₀_cancel : C₀ * (η / (2 * C₀)) = η / 2 :=
    mul_div_two_mul_cancel η (ne_of_gt hC₀_pos)
  have hn2_cancel :
      ((n : ℝ) ^ 2 / (s + 1)) * (((lam + 1) / (2 * s)) *
          (Real.sqrt (3 * s) * Real.sqrt ε₀ / (n : ℝ) ^ 2)) =
        (((lam + 1) / (2 * s * (s + 1))) * Real.sqrt (3 * s)) * Real.sqrt ε₀ := by
    have hn2_ne : (n : ℝ) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hn_pos)
    calc ((n : ℝ) ^ 2 / (s + 1)) * (((lam + 1) / (2 * s)) *
            (Real.sqrt (3 * s) * Real.sqrt ε₀ / (n : ℝ) ^ 2))
        = ((1 / (s + 1)) * ((lam + 1) / (2 * s))) *
            (((n : ℝ) ^ 2 * (Real.sqrt (3 * s) * Real.sqrt ε₀ / (n : ℝ) ^ 2))) := by ring
      _ = ((1 / (s + 1)) * ((lam + 1) / (2 * s))) *
            (Real.sqrt (3 * s) * Real.sqrt ε₀) := by
            rw [mul_div_cancel₀ _ hn2_ne]
      _ = (((lam + 1) / (2 * s * (s + 1))) * Real.sqrt (3 * s)) * Real.sqrt ε₀ := by
            rw [div_mul_div_comm, one_mul]; ring
  have hprod_lt :
      (Q' : ℝ) * nearestIntDist ((Q' : ℝ) * s) * nearestIntDist ((Q' : ℝ) * β) < η := by
    rw [hQ'β_eq]
    calc (Q' : ℝ) * nearestIntDist ((Q' : ℝ) * s) * nearestIntDist ((Q : ℝ) * ((n : ℝ) * β))
        ≤ ((n : ℝ) ^ 2 / (s + 1)) *
            (((lam + 1) / (2 * s)) * Real.sqrt (3 * s * ε_n)) :=
          mul_le_mul hQ'_sqrt hQnβ (nearestIntDist_nonneg _) (by positivity)
      _ = (((lam + 1) / (2 * s * (s + 1))) * Real.sqrt (3 * s)) * Real.sqrt ε₀ := by
          rw [hrt_εn]; exact hn2_cancel
      _ ≤ C₀ * (η / (2 * C₀)) :=
          mul_le_mul (le_of_lt hcoeff_lt) hrt_ε₀_le (Real.sqrt_nonneg _) (le_of_lt hC₀_pos)
      _ = η / 2 := hC₀_cancel
      _ < η := half_lt_self hη
  exact ⟨Q', hQ'_ge_N₀, hQ'1, hprod_lt⟩

/-- **Specialization to `(√2, √3)` of the Multi-Denominator Weighted Linear-Form Criterion**:
if either `liminf_{(m, n) → ∞} n⁴ m min(‖m √2 - n √3‖, ‖m √2 + n √3‖) = 0` or
`liminf_{(m, n) → ∞} n⁴ m min(‖m √3 - n √2‖, ‖m √3 + n √2‖) = 0`, then
`LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)` holds unconditionally. -/
theorem littlewoodPair_sqrt2_sqrt3_of_weighted_linear_form_decay
    (hdecay :
      (∀ ε > (0 : ℝ), ∀ M₀ : ℕ, ∃ m ≥ M₀, 1 ≤ m ∧ ∃ n : ℕ, 1 ≤ n ∧
        (n : ℝ) ^ 4 * (m : ℝ) *
          min (nearestIntDist ((m : ℝ) * Real.sqrt 2 - (n : ℝ) * Real.sqrt 3))
            (nearestIntDist ((m : ℝ) * Real.sqrt 2 + (n : ℝ) * Real.sqrt 3)) < ε) ∨
      (∀ ε > (0 : ℝ), ∀ M₀ : ℕ, ∃ m ≥ M₀, 1 ≤ m ∧ ∃ n : ℕ, 1 ≤ n ∧
        (n : ℝ) ^ 4 * (m : ℝ) *
          min (nearestIntDist ((m : ℝ) * Real.sqrt 3 - (n : ℝ) * Real.sqrt 2))
            (nearestIntDist ((m : ℝ) * Real.sqrt 3 + (n : ℝ) * Real.sqrt 2)) < ε)) :
    LittlewoodPair (Real.sqrt 2) (Real.sqrt 3) := by
  have hnot2 : ¬ IsSquare (2 : ℕ) := by
    rintro ⟨k, hk⟩; rcases k with _ | _ | _ | k
    all_goals simp [Nat.add_mul, Nat.mul_add] at hk
    omega
  have hnot3 : ¬ IsSquare (3 : ℕ) := by
    rintro ⟨k, hk⟩; rcases k with _ | _ | _ | k
    all_goals simp [Nat.add_mul, Nat.mul_add] at hk
    omega
  rcases hdecay with h23 | h32
  · simpa using littlewoodPair_sqrt_of_weighted_linear_form_decay hnot2 h23
  · have hlp32 : LittlewoodPair (Real.sqrt 3) (Real.sqrt 2) := by
      simpa using littlewoodPair_sqrt_of_weighted_linear_form_decay hnot3 h32
    intro η hη N₀
    obtain ⟨q, hqN, hq1, hlt⟩ := hlp32 η hη N₀
    exact ⟨q, hqN, hq1, by simpa [mul_assoc, mul_comm, mul_left_comm] using hlt⟩

end TruthMines.LittlewoodConjecture
