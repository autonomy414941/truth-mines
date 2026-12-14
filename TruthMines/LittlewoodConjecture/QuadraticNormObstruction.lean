import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.IntermediateValue
import TruthMines.LittlewoodConjecture.PellToralDynamics

/-!
# Boundary-Geodesic Degeneration, `ℤ[√d] \ {0}` Multi-Endomorphism Obstruction, and Total Disconnectedness

This module develops the exact boundary-geodesic degeneration and multi-endomorphism rigidity
theory for Littlewood's 1930 conjecture on quadratic-irrational pairs `(√d, β)` (and `(√2, √3)` in
particular):

1. **Exact Binet Identities & Galois-Norm Asymptotics for Rank-2 Pell Actions**
   (`pellAction_norm_eq`, `pellAction_prod_eq`, `pellActionDen_eventually_ge`):
   along the `SL₂(ℤ)` Pell orbit `(q_k, p_k) = A_d^k (c₀, c₁)` (`u² - d v² = 1`), the quadratic
   form `p_k² - d q_k² = c₁² - d c₀²` is strictly invariant, and
   `2 √d · q_k · (p_k - q_k √d) = (c₁² - d c₀²) - λ⁻²ᵏ (c₁ - c₀ √d)²` holds identically for all
   `k ≥ 0`. Unlike `O((|c₀| + |c₁|)²)` window bounds, the asymptotic factor
   `|c₁² - d c₀²| / (2 √d)` depends *only* on the algebraic norm `N_{ℚ(√d)/ℚ}(c₁ + c₀ √d)`.
2. **Sequential Compactness & Exact Boundary-Geodesic `ω`-Limit Obstruction**
   (`exists_pellOmegaLimit`, `omega_limit_mem_quadraticNormObstruction_of_lower_bound`,
   `littlewoodPair_sqrt_of_omega_limit_outside_obstruction`):
   every `β ∈ ℝ` admits a nonempty set of `ω`-limit points `θ ∈ [0, 1]²` of
   `(fract (P_k β), fract (Q_k β))`, and failure of `LittlewoodPair √d β` with lower bound `δ > 0`
   forces *every* `ω`-limit point into the norm-weighted obstruction set
   `QuadraticNormObstruction d (2 √d δ)`.
3. **Infinite-Rank Commutative `ℤ[√d] \ {0}` Endomorphism Semigroup Scaling**
   (`quadraticNormObstruction_quadEndoTorus`, `quadraticNormObstruction_unit_invariant`,
   `quadraticNormObstructionUnion_endomorphism_invariant`):
   every nonzero algebraic integer `μ = r + s √d ∈ ℤ[√d] \ {0}` acts as a commuting toral
   endomorphism mapping `QuadraticNormObstruction d ε₀` into
   `QuadraticNormObstruction d (ε₀ / |r² - d s²|)`, preserving `QuadraticNormObstruction d ε₀`
   for all units `|r² - d s²| = 1` (including negative-norm fundamental units) and leaving the
   rising union `QuadraticNormObstructionUnion d` invariant under the entire multiplicative
   semigroup `ℤ[√d] \ {0}`.
4. **1D Rational Subtorus Annihilation & Total Disconnectedness of Putative Exceptions**
   (`littlewoodPair_sqrt_of_omega_limit_rat_hyperplane`,
   `littlewoodPair_sqrt_of_nontrivial_preconnected_omega_limit`,
   `littlewoodPair_sqrt2_sqrt3_of_nontrivial_preconnected_omega_limit`):
   if *any* `ω`-limit point `θ` lies on *any* 1-dimensional rational affine hyperplane
   `a θ₁ + b θ₂ = c` (`(a, b) ∈ ℚ² \ {(0, 0)}`, `c ∈ ℚ`) — and hence whenever the `ω`-limit set
   contains *any* preconnected subset with at least two distinct points — `LittlewoodPair √d β`
   holds unconditionally.
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Exact Binet Identities and Galois-Norm Asymptotics for `SL₂(ℤ)` Pell Actions -/

theorem two_le_of_not_isSquare {d : ℕ} (hd : ¬ IsSquare d) : 2 ≤ d := by
  rcases d with _ | _ | d
  · exact False.elim (hd ⟨0, rfl⟩)
  · exact False.elim (hd ⟨1, rfl⟩)
  · omega

/-- Expanding Pell eigenvalue `λ = u + v √d`. -/
noncomputable def pellEigen (d : ℕ) (u v : ℤ) : ℝ :=
  (u : ℝ) + (v : ℝ) * Real.sqrt (d : ℝ)

/-- Contracting Galois-conjugate Pell eigenvalue `λ̄ = u - v √d`. -/
noncomputable def pellConj (d : ℕ) (u v : ℤ) : ℝ :=
  (u : ℝ) - (v : ℝ) * Real.sqrt (d : ℝ)

theorem pellEigen_mul_pellConj {d : ℕ} {u v : ℤ}
    (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1) :
    pellEigen d u v * pellConj d u v = 1 := by
  have hsq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  have hu : (u : ℝ) ^ 2 - (d : ℝ) * (v : ℝ) ^ 2 = 1 := by exact_mod_cast hunit
  calc pellEigen d u v * pellConj d u v
      = (u : ℝ) ^ 2 - (Real.sqrt (d : ℝ)) ^ 2 * (v : ℝ) ^ 2 := by
        dsimp [pellEigen, pellConj]; ring
    _ = (u : ℝ) ^ 2 - (d : ℝ) * (v : ℝ) ^ 2 := by rw [hsq]
    _ = 1 := hu

theorem two_lt_pellEigen {d : ℕ} (hd : ¬ IsSquare d) {u v : ℤ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) :
    2 < pellEigen d u v := by
  have hd2 : 2 ≤ d := two_le_of_not_isSquare hd
  have h1_lt_sd : (1 : ℝ) < Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (show 1 < d by omega))
  have hu_r : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hv_r : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hv_mul : (1 : ℝ) < (v : ℝ) * Real.sqrt (d : ℝ) := by nlinarith
  dsimp [pellEigen]
  linarith

theorem pellConj_pos_and_lt_half {d : ℕ} (hd : ¬ IsSquare d) {u v : ℤ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1) :
    0 < pellConj d u v ∧ pellConj d u v < 1 / 2 := by
  have hE : 2 < pellEigen d u v := two_lt_pellEigen hd hu hv
  have hE_pos : 0 < pellEigen d u v := by linarith
  have hmul : pellEigen d u v * pellConj d u v = 1 := pellEigen_mul_pellConj hunit
  have heq : pellConj d u v = 1 / pellEigen d u v := by
    rw [eq_div_iff hE_pos.ne', mul_comm]
    exact hmul
  rw [heq]
  exact ⟨one_div_pos.mpr hE_pos, one_div_lt_one_div_of_lt two_pos hE⟩

theorem pell_binet_plus (d : ℕ) (u v : ℤ) :
    ∀ k : ℕ,
      (pellNum (d : ℤ) u v k : ℝ) + (pellDen (d : ℤ) u v k : ℝ) * Real.sqrt (d : ℝ) =
        (pellEigen d u v) ^ k
  | 0 => by simp
  | k + 1 => by
    let s : ℝ := Real.sqrt (d : ℝ)
    have hs2 : s ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    rw [pellNum_succ, pellDen_succ, pow_succ, ← pell_binet_plus d u v k]
    dsimp [pellEigen]
    push_cast
    have hstep :
        ((u : ℝ) * (pellNum (d : ℤ) u v k : ℝ) + (d : ℝ) * (v : ℝ) * (pellDen (d : ℤ) u v k : ℝ)) +
          ((v : ℝ) * (pellNum (d : ℤ) u v k : ℝ) + (u : ℝ) * (pellDen (d : ℤ) u v k : ℝ)) * s =
        ((pellNum (d : ℤ) u v k : ℝ) + (pellDen (d : ℤ) u v k : ℝ) * s) * ((u : ℝ) + (v : ℝ) * s) +
          ((d : ℝ) - s ^ 2) * (v : ℝ) * (pellDen (d : ℤ) u v k : ℝ) := by ring
    change ((u : ℝ) * (pellNum (d : ℤ) u v k : ℝ) + (d : ℝ) * (v : ℝ) * (pellDen (d : ℤ) u v k : ℝ)) +
        ((v : ℝ) * (pellNum (d : ℤ) u v k : ℝ) + (u : ℝ) * (pellDen (d : ℤ) u v k : ℝ)) * s =
      ((pellNum (d : ℤ) u v k : ℝ) + (pellDen (d : ℤ) u v k : ℝ) * s) * ((u : ℝ) + (v : ℝ) * s)
    rw [hstep, hs2, sub_self, zero_mul, zero_mul, add_zero]

theorem pell_binet_minus (d : ℕ) (u v : ℤ) :
    ∀ k : ℕ,
      (pellNum (d : ℤ) u v k : ℝ) - (pellDen (d : ℤ) u v k : ℝ) * Real.sqrt (d : ℝ) =
        (pellConj d u v) ^ k
  | 0 => by simp
  | k + 1 => by
    let s : ℝ := Real.sqrt (d : ℝ)
    have hs2 : s ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    rw [pellNum_succ, pellDen_succ, pow_succ, ← pell_binet_minus d u v k]
    dsimp [pellConj]
    push_cast
    have hstep :
        ((u : ℝ) * (pellNum (d : ℤ) u v k : ℝ) + (d : ℝ) * (v : ℝ) * (pellDen (d : ℤ) u v k : ℝ)) -
          ((v : ℝ) * (pellNum (d : ℤ) u v k : ℝ) + (u : ℝ) * (pellDen (d : ℤ) u v k : ℝ)) * s =
        ((pellNum (d : ℤ) u v k : ℝ) - (pellDen (d : ℤ) u v k : ℝ) * s) * ((u : ℝ) - (v : ℝ) * s) +
          ((d : ℝ) - s ^ 2) * (v : ℝ) * (pellDen (d : ℤ) u v k : ℝ) := by ring
    change ((u : ℝ) * (pellNum (d : ℤ) u v k : ℝ) + (d : ℝ) * (v : ℝ) * (pellDen (d : ℤ) u v k : ℝ)) -
        ((v : ℝ) * (pellNum (d : ℤ) u v k : ℝ) + (u : ℝ) * (pellDen (d : ℤ) u v k : ℝ)) * s =
      ((pellNum (d : ℤ) u v k : ℝ) - (pellDen (d : ℤ) u v k : ℝ) * s) * ((u : ℝ) - (v : ℝ) * s)
    rw [hstep, hs2, sub_self, zero_mul, zero_mul, add_zero]

/-- Denominator coordinate `q_k = P_k c₀ + Q_k c₁` of `(q_k, p_k)ᵀ = A_d^k (c₀, c₁)ᵀ`. -/
def pellActionDen (d : ℕ) (u v c₀ c₁ : ℤ) (k : ℕ) : ℤ :=
  pellNum (d : ℤ) u v k * c₀ + pellDen (d : ℤ) u v k * c₁

/-- Numerator coordinate `p_k = d Q_k c₀ + P_k c₁` of `(q_k, p_k)ᵀ = A_d^k (c₀, c₁)ᵀ`. -/
def pellActionNum (d : ℕ) (u v c₀ c₁ : ℤ) (k : ℕ) : ℤ :=
  (d : ℤ) * pellDen (d : ℤ) u v k * c₀ + pellNum (d : ℤ) u v k * c₁

/-- **Exact Quadratic Norm-Form Invariance**:
along `(q_k, p_k)ᵀ = A_d^k (c₀, c₁)ᵀ` (`u² - d v² = 1`), `p_k² - d q_k² = c₁² - d c₀²` for all `k`. -/
theorem pellAction_norm_eq {d : ℕ} {u v : ℤ}
    (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1) (c₀ c₁ : ℤ) (k : ℕ) :
    (pellActionNum d u v c₀ c₁ k) ^ 2 - (d : ℤ) * (pellActionDen d u v c₀ c₁ k) ^ 2 =
      c₁ ^ 2 - (d : ℤ) * c₀ ^ 2 := by
  have hpell : (pellNum (d : ℤ) u v k) ^ 2 - (d : ℤ) * (pellDen (d : ℤ) u v k) ^ 2 = 1 := by
    rw [pell_norm_pow, hunit, one_pow]
  calc (pellActionNum d u v c₀ c₁ k) ^ 2 - (d : ℤ) * (pellActionDen d u v c₀ c₁ k) ^ 2
      = ((pellNum (d : ℤ) u v k) ^ 2 - (d : ℤ) * (pellDen (d : ℤ) u v k) ^ 2) *
          (c₁ ^ 2 - (d : ℤ) * c₀ ^ 2) := by
          dsimp [pellActionNum, pellActionDen]; ring
    _ = 1 * (c₁ ^ 2 - (d : ℤ) * c₀ ^ 2) := by rw [hpell]
    _ = c₁ ^ 2 - (d : ℤ) * c₀ ^ 2 := one_mul _

theorem pellAction_error_eq (d : ℕ) (u v c₀ c₁ : ℤ) (k : ℕ) :
    (pellActionNum d u v c₀ c₁ k : ℝ) -
        (pellActionDen d u v c₀ c₁ k : ℝ) * Real.sqrt (d : ℝ) =
      (pellConj d u v) ^ k * ((c₁ : ℝ) - (c₀ : ℝ) * Real.sqrt (d : ℝ)) := by
  let s : ℝ := Real.sqrt (d : ℝ)
  have hs2 : s ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  rw [← pell_binet_minus d u v k]
  dsimp [pellActionNum, pellActionDen]
  push_cast
  have hstep :
      ((d : ℝ) * (pellDen (d : ℤ) u v k : ℝ) * (c₀ : ℝ) +
          (pellNum (d : ℤ) u v k : ℝ) * (c₁ : ℝ)) -
        ((pellNum (d : ℤ) u v k : ℝ) * (c₀ : ℝ) +
          (pellDen (d : ℤ) u v k : ℝ) * (c₁ : ℝ)) * s =
      ((pellNum (d : ℤ) u v k : ℝ) - (pellDen (d : ℤ) u v k : ℝ) * s) *
          ((c₁ : ℝ) - (c₀ : ℝ) * s) +
        ((d : ℝ) - s ^ 2) * (pellDen (d : ℤ) u v k : ℝ) * (c₀ : ℝ) := by ring
  change ((d : ℝ) * (pellDen (d : ℤ) u v k : ℝ) * (c₀ : ℝ) +
        (pellNum (d : ℤ) u v k : ℝ) * (c₁ : ℝ)) -
      ((pellNum (d : ℤ) u v k : ℝ) * (c₀ : ℝ) +
        (pellDen (d : ℤ) u v k : ℝ) * (c₁ : ℝ)) * s =
    ((pellNum (d : ℤ) u v k : ℝ) - (pellDen (d : ℤ) u v k : ℝ) * s) *
      ((c₁ : ℝ) - (c₀ : ℝ) * s)
  rw [hstep, hs2, sub_self, zero_mul, zero_mul, add_zero]

theorem pellAction_expand_eq (d : ℕ) (u v c₀ c₁ : ℤ) (k : ℕ) :
    (pellActionNum d u v c₀ c₁ k : ℝ) +
        (pellActionDen d u v c₀ c₁ k : ℝ) * Real.sqrt (d : ℝ) =
      (pellEigen d u v) ^ k * ((c₁ : ℝ) + (c₀ : ℝ) * Real.sqrt (d : ℝ)) := by
  let s : ℝ := Real.sqrt (d : ℝ)
  have hs2 : s ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  rw [← pell_binet_plus d u v k]
  dsimp [pellActionNum, pellActionDen]
  push_cast
  have hstep :
      ((d : ℝ) * (pellDen (d : ℤ) u v k : ℝ) * (c₀ : ℝ) +
          (pellNum (d : ℤ) u v k : ℝ) * (c₁ : ℝ)) +
        ((pellNum (d : ℤ) u v k : ℝ) * (c₀ : ℝ) +
          (pellDen (d : ℤ) u v k : ℝ) * (c₁ : ℝ)) * s =
      ((pellNum (d : ℤ) u v k : ℝ) + (pellDen (d : ℤ) u v k : ℝ) * s) *
          ((c₁ : ℝ) + (c₀ : ℝ) * s) +
        ((d : ℝ) - s ^ 2) * (pellDen (d : ℤ) u v k : ℝ) * (c₀ : ℝ) := by ring
  change ((d : ℝ) * (pellDen (d : ℤ) u v k : ℝ) * (c₀ : ℝ) +
        (pellNum (d : ℤ) u v k : ℝ) * (c₁ : ℝ)) +
      ((pellNum (d : ℤ) u v k : ℝ) * (c₀ : ℝ) +
        (pellDen (d : ℤ) u v k : ℝ) * (c₁ : ℝ)) * s =
    ((pellNum (d : ℤ) u v k : ℝ) + (pellDen (d : ℤ) u v k : ℝ) * s) *
      ((c₁ : ℝ) + (c₀ : ℝ) * s)
  rw [hstep, hs2, sub_self, zero_mul, zero_mul, add_zero]

theorem pellActionDen_real_eq (d : ℕ) (u v c₀ c₁ : ℤ) (k : ℕ) :
    2 * Real.sqrt (d : ℝ) * (pellActionDen d u v c₀ c₁ k : ℝ) =
      (pellEigen d u v) ^ k * ((c₁ : ℝ) + (c₀ : ℝ) * Real.sqrt (d : ℝ)) -
        (pellConj d u v) ^ k * ((c₁ : ℝ) - (c₀ : ℝ) * Real.sqrt (d : ℝ)) := by
  have hp := pellAction_expand_eq d u v c₀ c₁ k
  have hm := pellAction_error_eq d u v c₀ c₁ k
  linarith

/-- **Exact Galois-Norm Product Identity**:
for every `k ≥ 0`, `2 √d · q_k · (p_k - q_k √d) = (c₁² - d c₀²) - λ̄²ᵏ (c₁ - c₀ √d)²`. -/
theorem pellAction_prod_eq {d : ℕ} {u v : ℤ}
    (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1) (c₀ c₁ : ℤ) (k : ℕ) :
    2 * Real.sqrt (d : ℝ) * (pellActionDen d u v c₀ c₁ k : ℝ) *
        ((pellActionNum d u v c₀ c₁ k : ℝ) -
          (pellActionDen d u v c₀ c₁ k : ℝ) * Real.sqrt (d : ℝ)) =
      ((c₁ : ℝ) ^ 2 - (d : ℝ) * (c₀ : ℝ) ^ 2) -
        (pellConj d u v) ^ (2 * k) * ((c₁ : ℝ) - (c₀ : ℝ) * Real.sqrt (d : ℝ)) ^ 2 := by
  let s : ℝ := Real.sqrt (d : ℝ)
  have hs2 : s ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  have hmul_k : (pellEigen d u v) ^ k * (pellConj d u v) ^ k = 1 := by
    rw [← mul_pow, pellEigen_mul_pellConj hunit, one_pow]
  have hden := pellActionDen_real_eq d u v c₀ c₁ k
  have herr := pellAction_error_eq d u v c₀ c₁ k
  calc 2 * s * (pellActionDen d u v c₀ c₁ k : ℝ) *
        ((pellActionNum d u v c₀ c₁ k : ℝ) - (pellActionDen d u v c₀ c₁ k : ℝ) * s)
      = ((pellEigen d u v) ^ k * ((c₁ : ℝ) + (c₀ : ℝ) * s) -
          (pellConj d u v) ^ k * ((c₁ : ℝ) - (c₀ : ℝ) * s)) *
        ((pellConj d u v) ^ k * ((c₁ : ℝ) - (c₀ : ℝ) * s)) := by
          rw [hden, herr]
    _ = ((pellEigen d u v) ^ k * (pellConj d u v) ^ k) * ((c₁ : ℝ) ^ 2 - s ^ 2 * (c₀ : ℝ) ^ 2) -
          ((pellConj d u v) ^ k) ^ 2 * ((c₁ : ℝ) - (c₀ : ℝ) * s) ^ 2 := by ring
    _ = ((c₁ : ℝ) ^ 2 - (d : ℝ) * (c₀ : ℝ) ^ 2) -
          (pellConj d u v) ^ (2 * k) * ((c₁ : ℝ) - (c₀ : ℝ) * s) ^ 2 := by
          rw [hmul_k, one_mul, hs2, ← pow_mul, mul_comm k 2]

theorem quad_linear_ne_zero {d : ℕ} (hd : ¬ IsSquare d) {c₀ c₁ : ℤ}
    (h : c₀ ≠ 0 ∨ c₁ ≠ 0) :
    (c₁ : ℝ) + (c₀ : ℝ) * Real.sqrt (d : ℝ) ≠ 0 := by
  intro h0
  by_cases hc₀ : c₀ = 0
  · subst hc₀
    have hc₁ : c₁ ≠ 0 := by
      rcases h with h_0 | h_1
      · exact False.elim (h_0 rfl)
      · exact h_1
    simp only [Int.cast_zero, zero_mul, add_zero] at h0
    exact hc₁ (by exact_mod_cast h0)
  · have hirr := irrational_of_isBadlyApproxReal (isBadlyApproxReal_sqrt hd).2
    have hc₀_ne : (c₀ : ℝ) ≠ 0 := by exact_mod_cast hc₀
    have hrat : ((-c₁ : ℚ) / (c₀ : ℚ) : ℝ) = Real.sqrt (d : ℝ) := by
      push_cast
      rw [div_eq_iff hc₀_ne]
      linarith
    exact hirr ((-c₁ : ℚ) / (c₀ : ℚ)) (by exact_mod_cast hrat)

theorem quad_norm_int_ne_zero {d : ℕ} (hd : ¬ IsSquare d) {c₀ c₁ : ℤ}
    (h : c₀ ≠ 0 ∨ c₁ ≠ 0) :
    c₁ ^ 2 - (d : ℤ) * c₀ ^ 2 ≠ 0 := by
  intro h0
  have hreal : (c₁ : ℝ) ^ 2 - (d : ℝ) * (c₀ : ℝ) ^ 2 = 0 := by exact_mod_cast h0
  have hs2 : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  have hfac : ((c₁ : ℝ) + (c₀ : ℝ) * Real.sqrt (d : ℝ)) *
      ((c₁ : ℝ) - (c₀ : ℝ) * Real.sqrt (d : ℝ)) = 0 := by
    calc ((c₁ : ℝ) + (c₀ : ℝ) * Real.sqrt (d : ℝ)) *
          ((c₁ : ℝ) - (c₀ : ℝ) * Real.sqrt (d : ℝ))
        = (c₁ : ℝ) ^ 2 - (Real.sqrt (d : ℝ)) ^ 2 * (c₀ : ℝ) ^ 2 := by ring
      _ = (c₁ : ℝ) ^ 2 - (d : ℝ) * (c₀ : ℝ) ^ 2 := by rw [hs2]
      _ = 0 := hreal
  rcases mul_eq_zero.mp hfac with hplus | hminus
  · exact quad_linear_ne_zero hd h hplus
  · have hneg : (-c₀ ≠ 0 ∨ c₁ ≠ 0) := by
      rcases h with hc₀ | hc₁
      · exact Or.inl (neg_ne_zero.mpr hc₀)
      · exact Or.inr hc₁
    apply quad_linear_ne_zero hd hneg
    push_cast
    linarith

private lemma nat_add_one_le_two_pow : ∀ k : ℕ, (k : ℝ) + 1 ≤ (2 : ℝ) ^ k
  | 0 => by norm_num
  | k + 1 => by
    have ih := nat_add_one_le_two_pow k
    rw [pow_succ]
    push_cast
    linarith

theorem pellActionDen_eventually_ge {d : ℕ} (hd : ¬ IsSquare d) {u v c₀ c₁ : ℤ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1)
    (hpos : 0 < (c₁ : ℝ) + (c₀ : ℝ) * Real.sqrt (d : ℝ)) (N : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (N : ℤ) ≤ pellActionDen d u v c₀ c₁ k := by
  have hd2 : 2 ≤ d := two_le_of_not_isSquare hd
  have hsd_pos : 0 < Real.sqrt (d : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))
  have hE : 2 < pellEigen d u v := two_lt_pellEigen hd hu hv
  rcases pellConj_pos_and_lt_half hd hu hv hunit with ⟨hC_pos, hC_lt⟩
  let αplus : ℝ := (c₁ : ℝ) + (c₀ : ℝ) * Real.sqrt (d : ℝ)
  let αminus : ℝ := (c₁ : ℝ) - (c₀ : ℝ) * Real.sqrt (d : ℝ)
  rcases exists_nat_gt ((2 * Real.sqrt (d : ℝ) * (N : ℝ) + |αminus|) / αplus) with ⟨K, hK⟩
  refine ⟨K, fun k hk => ?_⟩
  have hk_r : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpowE : (k : ℝ) + 1 ≤ (pellEigen d u v) ^ k :=
    le_trans (nat_add_one_le_two_pow k) (pow_le_pow_left₀ (by norm_num) hE.le k)
  have hpowC : (pellConj d u v) ^ k ≤ 1 := pow_le_one₀ hC_pos.le (by linarith)
  have hrem_le : (pellConj d u v) ^ k * αminus ≤ |αminus| := by
    calc (pellConj d u v) ^ k * αminus
        ≤ |(pellConj d u v) ^ k * αminus| := le_abs_self _
      _ = (pellConj d u v) ^ k * |αminus| := by
          rw [abs_mul, abs_of_pos (pow_pos hC_pos k)]
      _ ≤ 1 * |αminus| := mul_le_mul_of_nonneg_right hpowC (abs_nonneg _)
      _ = |αminus| := one_mul _
  have hden := pellActionDen_real_eq d u v c₀ c₁ k
  have hK_mul : 2 * Real.sqrt (d : ℝ) * (N : ℝ) + |αminus| < (K : ℝ) * αplus :=
    (div_lt_iff₀ hpos).mp hK
  have h2sd_le : 2 * Real.sqrt (d : ℝ) * (N : ℝ) ≤
      2 * Real.sqrt (d : ℝ) * (pellActionDen d u v c₀ c₁ k : ℝ) := by
    rw [hden]
    have h1 : ((k : ℝ) + 1) * αplus ≤ (pellEigen d u v) ^ k * αplus :=
      mul_le_mul_of_nonneg_right hpowE hpos.le
    have h2 : (K : ℝ) * αplus ≤ ((k : ℝ) + 1) * αplus :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    dsimp [αplus, αminus] at hK_mul h1 h2 hrem_le
    linarith
  have hN_le_real : (N : ℝ) ≤ (pellActionDen d u v c₀ c₁ k : ℝ) :=
    le_of_mul_le_mul_left h2sd_le (mul_pos two_pos hsd_pos)
  exact_mod_cast hN_le_real

/-! ## Section 2: Boundary-Geodesic `ω`-Limit Compactness and Norm-Weighted Obstruction -/

theorem nearestIntDist_neg_eq (x : ℝ) : nearestIntDist (-x) = nearestIntDist x := by
  have h1 : nearestIntDist (-x) ≤ nearestIntDist x := by
    simpa using nearestIntDist_int_mul_le (-1) x
  have h2 : nearestIntDist x ≤ nearestIntDist (-x) := by
    have := nearestIntDist_int_mul_le (-1) (-x)
    simpa using this
  linarith

theorem nearestIntDist_add_le_add_abs (a b : ℝ) :
    nearestIntDist (a + b) ≤ nearestIntDist a + |b| := by
  let m : ℤ := round a
  have hm : nearestIntDist a = |a - (m : ℝ)| := rfl
  calc nearestIntDist (a + b)
      ≤ |(a + b) - (m : ℝ)| := nearestIntDist_le_abs_sub_int (a + b) m
    _ = |(a - (m : ℝ)) + b| := by ring_nf
    _ ≤ |a - (m : ℝ)| + |b| := abs_add_le _ _
    _ = nearestIntDist a + |b| := by rw [hm]

/-- `θ ∈ [0, 1]²` is an `ω`-limit point of the Pell fractional-part orbit
`k ↦ (fract (P_k β), fract (Q_k β))`. -/
def IsPellOmegaLimit (d : ℕ) (u v : ℤ) (β : ℝ) (θ : ℝ × ℝ) : Prop :=
  θ.1 ∈ Set.Icc (0 : ℝ) 1 ∧ θ.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ η : ℝ, 0 < η → ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
      |Int.fract ((pellNum (d : ℤ) u v k : ℝ) * β) - θ.1| < η ∧
      |Int.fract ((pellDen (d : ℤ) u v k : ℝ) * β) - θ.2| < η

/-- **Unconditional Existence of Pell `ω`-Limit Points**:
by sequential compactness of `[0, 1]²`, every `β ∈ ℝ` admits at least one `ω`-limit point `θ`. -/
theorem exists_pellOmegaLimit (d : ℕ) (u v : ℤ) (β : ℝ) :
    ∃ θ : ℝ × ℝ, IsPellOmegaLimit d u v β θ := by
  have hmem₁ : ∀ k : ℕ,
      Int.fract ((pellNum (d : ℤ) u v k : ℝ) * β) ∈ Set.Icc (0 : ℝ) 1 :=
    fun k => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨θ₀, hθ₀, φ₁, hφ₁_mono, hφ₁_lim⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq hmem₁
  have hmem₂ : ∀ n : ℕ,
      Int.fract ((pellDen (d : ℤ) u v (φ₁ n) : ℝ) * β) ∈ Set.Icc (0 : ℝ) 1 :=
    fun n => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨θ₁, hθ₁, φ₂, hφ₂_mono, hφ₂_lim⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq hmem₂
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hlim₁ : Filter.Tendsto
      (fun m => Int.fract ((pellNum (d : ℤ) u v (φ m) : ℝ) * β))
      Filter.atTop (nhds θ₀) :=
    hφ₁_lim.comp hφ₂_mono.tendsto_atTop
  refine ⟨(θ₀, θ₁), hθ₀, hθ₁, ?_⟩
  intro η hη K
  rcases Metric.tendsto_atTop.mp hlim₁ η hη with ⟨M₁, hM₁⟩
  rcases Metric.tendsto_atTop.mp hφ₂_lim η hη with ⟨M₂, hM₂⟩
  let m : ℕ := max K (max M₁ M₂)
  have hmK : K ≤ m := le_max_left _ _
  have hm₁ : M₁ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm₂ : M₂ ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨φ m, le_trans hmK (hφ_mono.id_le m), ?_, ?_⟩
  · simpa [Real.dist_eq] using hM₁ m hm₁
  · simpa [φ, Real.dist_eq] using hM₂ m hm₂

/-- The norm-weighted obstruction set `K_d(ε₀) ⊆ ℝ²` associated with `ℚ(√d)`:
`|c₁² - d c₀²| · ‖c₀ θ₁ + c₁ θ₂‖ ≥ ε₀` for all `(c₀, c₁) ∈ ℤ² \ {(0, 0)}`. -/
def QuadraticNormObstruction (d : ℕ) (ε₀ : ℝ) : Set (ℝ × ℝ) :=
  { θ : ℝ × ℝ | ∀ c₀ c₁ : ℤ, (c₀ ≠ 0 ∨ c₁ ≠ 0) →
      ε₀ ≤ |((c₁ : ℝ) ^ 2 - (d : ℝ) * (c₀ : ℝ) ^ 2)| *
        nearestIntDist ((c₀ : ℝ) * θ.1 + (c₁ : ℝ) * θ.2) }

/-- Rising union `K_d = ⋃_{ε₀ > 0} K_d(ε₀)` of norm-weighted obstruction sets. -/
def QuadraticNormObstructionUnion (d : ℕ) : Set (ℝ × ℝ) :=
  { θ : ℝ × ℝ | ∃ ε₀ : ℝ, 0 < ε₀ ∧ θ ∈ QuadraticNormObstruction d ε₀ }

private lemma pellConj_even_pow_mul_eventually_lt {d : ℕ} (hd : ¬ IsSquare d) {u v : ℤ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1)
    {B τ : ℝ} (hB : 0 ≤ B) (hτ : 0 < τ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (pellConj d u v) ^ (2 * k) * B < τ := by
  rcases pellConj_pos_and_lt_half hd hu hv hunit with ⟨hC_pos, hC_lt⟩
  rcases exists_nat_gt (B / τ) with ⟨K, hK⟩
  refine ⟨K, fun k hk => ?_⟩
  have hk_r : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkp1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2pow : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := nat_add_one_le_two_pow k
  have hhalf_pow : (1 / 2 : ℝ) ^ k ≤ 1 / ((k : ℝ) + 1) := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le hkp1_pos h2pow
  have hC_2k_le_k : (pellConj d u v) ^ (2 * k) ≤ (pellConj d u v) ^ k :=
    pow_le_pow_of_le_one hC_pos.le (by linarith) (by omega)
  have hC_k_le_half : (pellConj d u v) ^ k ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_left₀ hC_pos.le hC_lt.le k
  have hC_le : (pellConj d u v) ^ (2 * k) ≤ 1 / ((k : ℝ) + 1) :=
    le_trans hC_2k_le_k (le_trans hC_k_le_half hhalf_pow)
  have hB_lt : B < τ * ((k : ℝ) + 1) := by
    have h1 : B < (K : ℝ) * τ := (div_lt_iff₀ hτ).mp hK
    nlinarith
  calc (pellConj d u v) ^ (2 * k) * B
      ≤ (1 / ((k : ℝ) + 1)) * B := mul_le_mul_of_nonneg_right hC_le hB
    _ = B / ((k : ℝ) + 1) := one_div_mul_eq_div _ _
    _ < τ := (div_lt_iff₀ hkp1_pos).mpr hB_lt

private lemma omega_limit_norm_bound_of_oriented {d : ℕ} (hd : ¬ IsSquare d) {u v : ℤ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1)
    {β δ : ℝ} {N₀ : ℕ} (_hδ : 0 < δ)
    (hlow : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      δ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ)) *
        nearestIntDist ((q : ℝ) * β))
    {θ : ℝ × ℝ} (hθ : IsPellOmegaLimit d u v β θ)
    {c₀ c₁ : ℤ} (hc : c₀ ≠ 0 ∨ c₁ ≠ 0)
    (hpos : 0 < (c₁ : ℝ) + (c₀ : ℝ) * Real.sqrt (d : ℝ)) :
    2 * Real.sqrt (d : ℝ) * δ ≤
      |((c₁ : ℝ) ^ 2 - (d : ℝ) * (c₀ : ℝ) ^ 2)| *
        nearestIntDist ((c₀ : ℝ) * θ.1 + (c₁ : ℝ) * θ.2) := by
  by_contra hlt_not
  have hlt : |((c₁ : ℝ) ^ 2 - (d : ℝ) * (c₀ : ℝ) ^ 2)| *
      nearestIntDist ((c₀ : ℝ) * θ.1 + (c₁ : ℝ) * θ.2) < 2 * Real.sqrt (d : ℝ) * δ :=
    lt_of_not_ge hlt_not
  have hd2 : 2 ≤ d := two_le_of_not_isSquare hd
  let s : ℝ := Real.sqrt (d : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))
  let A : ℝ := |((c₁ : ℝ) ^ 2 - (d : ℝ) * (c₀ : ℝ) ^ 2)|
  have hA_ne : ((c₁ : ℝ) ^ 2 - (d : ℝ) * (c₀ : ℝ) ^ 2) ≠ 0 := by
    exact_mod_cast quad_norm_int_ne_zero hd hc
  have hA_pos : 0 < A := abs_pos.mpr hA_ne
  let Dθ : ℝ := nearestIntDist ((c₀ : ℝ) * θ.1 + (c₁ : ℝ) * θ.2)
  let gap : ℝ := 2 * s * δ - A * Dθ
  have hgap_pos : 0 < gap := sub_pos.mpr hlt
  let B : ℝ := ((c₁ : ℝ) - (c₀ : ℝ) * s) ^ 2
  rcases pellActionDen_eventually_ge hd hu hv hunit hpos (max N₀ 1) with ⟨K₁, hK₁⟩
  rcases pellConj_even_pow_mul_eventually_lt hd hu hv hunit (sq_nonneg _)
    (half_pos hgap_pos) with ⟨K₂, hK₂⟩
  let denom : ℝ := A * (|(c₀ : ℝ)| + |(c₁ : ℝ)| + 1)
  have hdenom_pos : 0 < denom :=
    mul_pos hA_pos (by positivity)
  let η : ℝ := (gap / 2) / denom
  have hη_pos : 0 < η := div_pos (half_pos hgap_pos) hdenom_pos
  rcases hθ.2.2 η hη_pos (max K₁ K₂) with ⟨k, hk_max, hfr₁, hfr₂⟩
  have hk₁ : K₁ ≤ k := le_trans (le_max_left _ _) hk_max
  have hk₂ : K₂ ≤ k := le_trans (le_max_right _ _) hk_max
  have hqz_ge : ((max N₀ 1 : ℕ) : ℤ) ≤ pellActionDen d u v c₀ c₁ k := hK₁ k hk₁
  have hqz_pos : 1 ≤ pellActionDen d u v c₀ c₁ k :=
    le_trans (by exact_mod_cast le_max_right N₀ 1) hqz_ge
  let q : ℕ := (pellActionDen d u v c₀ c₁ k).toNat
  have hq_eq : (q : ℤ) = pellActionDen d u v c₀ c₁ k := Int.toNat_of_nonneg (by omega)
  have hq1 : 1 ≤ q := by omega
  have hqN₀ : N₀ ≤ q := by
    have : (N₀ : ℤ) ≤ (q : ℤ) :=
      le_trans (by exact_mod_cast le_max_left N₀ 1) (hq_eq.symm ▸ hqz_ge)
    exact_mod_cast this
  have hq_r : (q : ℝ) = (pellActionDen d u v c₀ c₁ k : ℝ) := by exact_mod_cast hq_eq
  have h2sq_dist :
      2 * s * (q : ℝ) * nearestIntDist ((q : ℝ) * s) ≤
        A + (pellConj d u v) ^ (2 * k) * B := by
    have hdist_le : nearestIntDist ((q : ℝ) * s) ≤
        |(pellActionNum d u v c₀ c₁ k : ℝ) - (q : ℝ) * s| := by
      rw [abs_sub_comm]
      exact nearestIntDist_le_abs_sub_int ((q : ℝ) * s) (pellActionNum d u v c₀ c₁ k)
    have h2sq_nonneg : 0 ≤ 2 * s * (q : ℝ) := by positivity
    calc 2 * s * (q : ℝ) * nearestIntDist ((q : ℝ) * s)
        ≤ 2 * s * (q : ℝ) * |(pellActionNum d u v c₀ c₁ k : ℝ) - (q : ℝ) * s| :=
          mul_le_mul_of_nonneg_left hdist_le h2sq_nonneg
      _ = |2 * s * (q : ℝ) * ((pellActionNum d u v c₀ c₁ k : ℝ) - (q : ℝ) * s)| := by
          rw [abs_mul, abs_of_nonneg h2sq_nonneg]
      _ = |((c₁ : ℝ) ^ 2 - (d : ℝ) * (c₀ : ℝ) ^ 2) - (pellConj d u v) ^ (2 * k) * B| := by
          rw [hq_r]
          exact congrArg abs (pellAction_prod_eq hunit c₀ c₁ k)
      _ ≤ A + |(pellConj d u v) ^ (2 * k) * B| := abs_sub _ _
      _ = A + (pellConj d u v) ^ (2 * k) * B := by
          have hC_pos := (pellConj_pos_and_lt_half hd hu hv hunit).1
          rw [abs_of_nonneg (mul_nonneg (pow_nonneg hC_pos.le _) (sq_nonneg _))]
  have hβ_dist :
      nearestIntDist ((q : ℝ) * β) ≤
        Dθ + (|(c₀ : ℝ)| + |(c₁ : ℝ)|) * η := by
    let m_int : ℤ := c₀ * ⌊(pellNum (d : ℤ) u v k : ℝ) * β⌋ +
      c₁ * ⌊(pellDen (d : ℤ) u v k : ℝ) * β⌋
    let err : ℝ := (c₀ : ℝ) * (Int.fract ((pellNum (d : ℤ) u v k : ℝ) * β) - θ.1) +
      (c₁ : ℝ) * (Int.fract ((pellDen (d : ℤ) u v k : ℝ) * β) - θ.2)
    have hdecomp : (q : ℝ) * β =
        (((c₀ : ℝ) * θ.1 + (c₁ : ℝ) * θ.2) + err) + (m_int : ℝ) := by
      rw [hq_r]
      dsimp only [pellActionDen, m_int, err, Int.fract]
      repeat rw [Int.cast_add]
      repeat rw [Int.cast_mul]
      ring
    have herr_le : |err| ≤ (|(c₀ : ℝ)| + |(c₁ : ℝ)|) * η := by
      calc |err|
          ≤ |(c₀ : ℝ) * (Int.fract ((pellNum (d : ℤ) u v k : ℝ) * β) - θ.1)| +
              |(c₁ : ℝ) * (Int.fract ((pellDen (d : ℤ) u v k : ℝ) * β) - θ.2)| :=
            abs_add_le _ _
        _ = |(c₀ : ℝ)| * |Int.fract ((pellNum (d : ℤ) u v k : ℝ) * β) - θ.1| +
              |(c₁ : ℝ)| * |Int.fract ((pellDen (d : ℤ) u v k : ℝ) * β) - θ.2| := by
            rw [abs_mul, abs_mul]
        _ ≤ |(c₀ : ℝ)| * η + |(c₁ : ℝ)| * η :=
            add_le_add
              (mul_le_mul_of_nonneg_left hfr₁.le (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hfr₂.le (abs_nonneg _))
        _ = (|(c₀ : ℝ)| + |(c₁ : ℝ)|) * η := by ring
    rw [hdecomp, nearestIntDist_add_int]
    exact le_trans (nearestIntDist_add_le_add_abs _ _) (add_le_add_right herr_le Dθ)
  have hA_term : A * nearestIntDist ((q : ℝ) * β) < A * Dθ + gap / 2 := by
    have h1 : A * nearestIntDist ((q : ℝ) * β) ≤ A * Dθ + A * ((|(c₀ : ℝ)| + |(c₁ : ℝ)|) * η) := by
      calc A * nearestIntDist ((q : ℝ) * β)
          ≤ A * (Dθ + (|(c₀ : ℝ)| + |(c₁ : ℝ)|) * η) :=
            mul_le_mul_of_nonneg_left hβ_dist hA_pos.le
        _ = A * Dθ + A * ((|(c₀ : ℝ)| + |(c₁ : ℝ)|) * η) := by ring
    have h2 : A * ((|(c₀ : ℝ)| + |(c₁ : ℝ)|) * η) < gap / 2 := by
      have hnum_lt : A * (|(c₀ : ℝ)| + |(c₁ : ℝ)|) < denom := by
        dsimp [denom]
        nlinarith [hA_pos]
      calc A * ((|(c₀ : ℝ)| + |(c₁ : ℝ)|) * η)
          = (A * (|(c₀ : ℝ)| + |(c₁ : ℝ)|)) * ((gap / 2) / denom) := by dsimp [η]; ring
        _ < denom * ((gap / 2) / denom) :=
            mul_lt_mul_of_pos_right hnum_lt (div_pos (half_pos hgap_pos) hdenom_pos)
        _ = gap / 2 := mul_div_cancel₀ _ hdenom_pos.ne'
    linarith
  have hB_term : ((pellConj d u v) ^ (2 * k) * B) * nearestIntDist ((q : ℝ) * β) < gap / 2 := by
    have hβ_le1 : nearestIntDist ((q : ℝ) * β) ≤ 1 :=
      le_trans (nearestIntDist_le_half _) (by norm_num)
    have hC_pos := (pellConj_pos_and_lt_half hd hu hv hunit).1
    have hCB_nonneg : 0 ≤ (pellConj d u v) ^ (2 * k) * B :=
      mul_nonneg (pow_nonneg hC_pos.le _) (sq_nonneg _)
    calc ((pellConj d u v) ^ (2 * k) * B) * nearestIntDist ((q : ℝ) * β)
        ≤ ((pellConj d u v) ^ (2 * k) * B) * 1 :=
          mul_le_mul_of_nonneg_left hβ_le1 hCB_nonneg
      _ = (pellConj d u v) ^ (2 * k) * B := mul_one _
      _ < gap / 2 := hK₂ k hk₂
  have hprod_lt :
      2 * s * ((q : ℝ) * nearestIntDist ((q : ℝ) * s) * nearestIntDist ((q : ℝ) * β)) <
        2 * s * δ := by
    have hmul :
        (2 * s * (q : ℝ) * nearestIntDist ((q : ℝ) * s)) * nearestIntDist ((q : ℝ) * β) ≤
          (A + (pellConj d u v) ^ (2 * k) * B) * nearestIntDist ((q : ℝ) * β) :=
      mul_le_mul_of_nonneg_right h2sq_dist (nearestIntDist_nonneg _)
    calc 2 * s * ((q : ℝ) * nearestIntDist ((q : ℝ) * s) * nearestIntDist ((q : ℝ) * β))
        = (2 * s * (q : ℝ) * nearestIntDist ((q : ℝ) * s)) * nearestIntDist ((q : ℝ) * β) := by
          ring
      _ ≤ A * nearestIntDist ((q : ℝ) * β) +
            ((pellConj d u v) ^ (2 * k) * B) * nearestIntDist ((q : ℝ) * β) := by
          linarith
      _ < (A * Dθ + gap / 2) + gap / 2 := add_lt_add hA_term hB_term
      _ = 2 * s * δ := by dsimp [gap]; ring
  have hlow_q := hlow q hqN₀ hq1
  have h2s_le : 2 * s * δ ≤
      2 * s * ((q : ℝ) * nearestIntDist ((q : ℝ) * s) * nearestIntDist ((q : ℝ) * β)) :=
    mul_le_mul_of_nonneg_left hlow_q (by positivity)
  linarith

/-- **Boundary-Geodesic `ω`-Limit Obstruction Theorem**:
if `q · ‖q √d‖ · ‖q β‖ ≥ δ > 0` for all `q ≥ max N₀ 1`, then *every* `ω`-limit point `θ` of
`(fract (P_k β), fract (Q_k β))` belongs to `QuadraticNormObstruction d (2 √d δ)`. -/
theorem omega_limit_mem_quadraticNormObstruction_of_lower_bound {d : ℕ} (hd : ¬ IsSquare d)
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1)
    {β δ : ℝ} {N₀ : ℕ} (hδ : 0 < δ)
    (hlow : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      δ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ)) *
        nearestIntDist ((q : ℝ) * β))
    {θ : ℝ × ℝ} (hθ : IsPellOmegaLimit d u v β θ) :
    θ ∈ QuadraticNormObstruction d (2 * Real.sqrt (d : ℝ) * δ) := by
  intro c₀ c₁ hc
  rcases lt_or_gt_of_ne (quad_linear_ne_zero hd hc) with hneg | hpos
  · have hc' : (-c₀ ≠ 0 ∨ -c₁ ≠ 0) := by
      rcases hc with hc₀ | hc₁
      · exact Or.inl (neg_ne_zero.mpr hc₀)
      · exact Or.inr (neg_ne_zero.mpr hc₁)
    have hpos' : 0 < ((-c₁ : ℤ) : ℝ) + ((-c₀ : ℤ) : ℝ) * Real.sqrt (d : ℝ) := by
      push_cast; linarith
    have hbound := omega_limit_norm_bound_of_oriented hd hu hv hunit hδ hlow hθ hc' hpos'
    have hnorm_eq : |(((-c₁ : ℤ) : ℝ) ^ 2 - (d : ℝ) * ((-c₀ : ℤ) : ℝ) ^ 2)| =
        |((c₁ : ℝ) ^ 2 - (d : ℝ) * (c₀ : ℝ) ^ 2)| := by
      push_cast; ring_nf
    have hdist_eq : nearestIntDist (((-c₀ : ℤ) : ℝ) * θ.1 + ((-c₁ : ℤ) : ℝ) * θ.2) =
        nearestIntDist ((c₀ : ℝ) * θ.1 + (c₁ : ℝ) * θ.2) := by
      have : ((-c₀ : ℤ) : ℝ) * θ.1 + ((-c₁ : ℤ) : ℝ) * θ.2 =
          -((c₀ : ℝ) * θ.1 + (c₁ : ℝ) * θ.2) := by push_cast; ring
      rw [this, nearestIntDist_neg_eq]
    rwa [hnorm_eq, hdist_eq] at hbound
  · exact omega_limit_norm_bound_of_oriented hd hu hv hunit hδ hlow hθ hc hpos

/-- If *any* `ω`-limit point `θ` of `(fract (P_k β), fract (Q_k β))` lies outside
`QuadraticNormObstructionUnion d`, then `LittlewoodPair √d β` holds. -/
theorem littlewoodPair_sqrt_of_omega_limit_outside_obstruction {d : ℕ} (hd : ¬ IsSquare d)
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1)
    {β : ℝ} {θ : ℝ × ℝ} (hθ : IsPellOmegaLimit d u v β θ)
    (hout : θ ∉ QuadraticNormObstructionUnion d) :
    LittlewoodPair (Real.sqrt (d : ℝ)) β := by
  by_contra hnot
  unfold LittlewoodPair at hnot
  push Not at hnot
  rcases hnot with ⟨δ, hδ, N₀, hlow⟩
  have hd2 : 2 ≤ d := two_le_of_not_isSquare hd
  have hsd_pos : 0 < Real.sqrt (d : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))
  have hmem := omega_limit_mem_quadraticNormObstruction_of_lower_bound hd hu hv hunit hδ hlow hθ
  exact hout ⟨2 * Real.sqrt (d : ℝ) * δ, mul_pos (mul_pos two_pos hsd_pos) hδ, hmem⟩

/-! ## Section 3: Commutative `ℤ[√d] \ {0}` Endomorphism Semigroup Scaling and Invariance -/

/-- Linear endomorphism of `ℝ²` induced by `μ = r + s √d ∈ ℤ[√d]`:
`(θ₁, θ₂) ↦ (r θ₁ + d s θ₂, s θ₁ + r θ₂)`. -/
def quadEndoMap (d : ℕ) (r s : ℤ) (θ : ℝ × ℝ) : ℝ × ℝ :=
  ((r : ℝ) * θ.1 + (d : ℝ) * (s : ℝ) * θ.2, (s : ℝ) * θ.1 + (r : ℝ) * θ.2)

/-- Toral endomorphism of `[0, 1)²` induced by `μ = r + s √d ∈ ℤ[√d]`. -/
noncomputable def quadEndoTorus (d : ℕ) (r s : ℤ) (θ : ℝ × ℝ) : ℝ × ℝ :=
  (Int.fract ((r : ℝ) * θ.1 + (d : ℝ) * (s : ℝ) * θ.2),
   Int.fract ((s : ℝ) * θ.1 + (r : ℝ) * θ.2))

theorem quadEndoMap_comp (d : ℕ) (r₁ s₁ r₂ s₂ : ℤ) (θ : ℝ × ℝ) :
    quadEndoMap d r₁ s₁ (quadEndoMap d r₂ s₂ θ) =
      quadEndoMap d (r₁ * r₂ + (d : ℤ) * s₁ * s₂) (r₁ * s₂ + s₁ * r₂) θ := by
  ext <;> dsimp only [quadEndoMap] <;> push_cast <;> ring

theorem quadEndoMap_comm (d : ℕ) (r₁ s₁ r₂ s₂ : ℤ) (θ : ℝ × ℝ) :
    quadEndoMap d r₁ s₁ (quadEndoMap d r₂ s₂ θ) =
      quadEndoMap d r₂ s₂ (quadEndoMap d r₁ s₁ θ) := by
  rw [quadEndoMap_comp, quadEndoMap_comp]
  congr 1 <;> ring

/-- **Exact Galois-Norm Scaling under `ℤ[√d] \ {0}`**:
for every nonzero `μ = r + s √d ∈ ℤ[√d] \ {0}`, `quadEndoMap d r s` maps
`QuadraticNormObstruction d ε₀` into `QuadraticNormObstruction d (ε₀ / |r² - d s²|)`. -/
theorem quadraticNormObstruction_quadEndoMap {d : ℕ} (hd : ¬ IsSquare d)
    {r s : ℤ} (hrs : r ≠ 0 ∨ s ≠ 0) {ε₀ : ℝ} {θ : ℝ × ℝ}
    (hθ : θ ∈ QuadraticNormObstruction d ε₀) :
    quadEndoMap d r s θ ∈
      QuadraticNormObstruction d (ε₀ / |((r : ℝ) ^ 2 - (d : ℝ) * (s : ℝ) ^ 2)|) := by
  intro c₀ c₁ hc
  let c₀' : ℤ := r * c₀ + s * c₁
  let c₁' : ℤ := (d : ℤ) * s * c₀ + r * c₁
  have hnorm_mul : (c₁') ^ 2 - (d : ℤ) * (c₀') ^ 2 =
      (r ^ 2 - (d : ℤ) * s ^ 2) * (c₁ ^ 2 - (d : ℤ) * c₀ ^ 2) := by
    dsimp only [c₀', c₁']; ring
  have hrs_Swap : s ≠ 0 ∨ r ≠ 0 := hrs.symm
  have hr_norm_ne : r ^ 2 - (d : ℤ) * s ^ 2 ≠ 0 := quad_norm_int_ne_zero hd hrs_Swap
  have hc_norm_ne : c₁ ^ 2 - (d : ℤ) * c₀ ^ 2 ≠ 0 := quad_norm_int_ne_zero hd hc
  have hc'_ne : c₀' ≠ 0 ∨ c₁' ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨h0, h1⟩
    have hprod_ne : (r ^ 2 - (d : ℤ) * s ^ 2) * (c₁ ^ 2 - (d : ℤ) * c₀ ^ 2) ≠ 0 :=
      mul_ne_zero hr_norm_ne hc_norm_ne
    rw [← hnorm_mul, h0, h1] at hprod_ne
    simp at hprod_ne
  have hθ_c' := hθ c₀' c₁' hc'_ne
  have hlin : (c₀ : ℝ) * (quadEndoMap d r s θ).1 + (c₁ : ℝ) * (quadEndoMap d r s θ).2 =
      (c₀' : ℝ) * θ.1 + (c₁' : ℝ) * θ.2 := by
    dsimp only [quadEndoMap, c₀', c₁']; push_cast; ring
  have hnorm_real : |((c₁' : ℝ) ^ 2 - (d : ℝ) * (c₀' : ℝ) ^ 2)| =
      |((r : ℝ) ^ 2 - (d : ℝ) * (s : ℝ) ^ 2)| *
        |((c₁ : ℝ) ^ 2 - (d : ℝ) * (c₀ : ℝ) ^ 2)| := by
    have hcast : (c₁' : ℝ) ^ 2 - (d : ℝ) * (c₀' : ℝ) ^ 2 =
        ((r : ℝ) ^ 2 - (d : ℝ) * (s : ℝ) ^ 2) *
          ((c₁ : ℝ) ^ 2 - (d : ℝ) * (c₀ : ℝ) ^ 2) := by
      exact_mod_cast hnorm_mul
    rw [hcast, abs_mul]
  have hr_abs_pos : 0 < |((r : ℝ) ^ 2 - (d : ℝ) * (s : ℝ) ^ 2)| :=
    abs_pos.mpr (by exact_mod_cast hr_norm_ne)
  rw [hlin]
  rw [hnorm_real, mul_assoc] at hθ_c'
  exact (div_le_iff₀' hr_abs_pos).mpr hθ_c'

/-- **Toral `ℤ[√d] \ {0}` Endomorphism Scaling Theorem**:
`quadEndoTorus d r s` maps `QuadraticNormObstruction d ε₀` into
`QuadraticNormObstruction d (ε₀ / |r² - d s²|)`. -/
theorem quadraticNormObstruction_quadEndoTorus {d : ℕ} (hd : ¬ IsSquare d)
    {r s : ℤ} (hrs : r ≠ 0 ∨ s ≠ 0) {ε₀ : ℝ} {θ : ℝ × ℝ}
    (hθ : θ ∈ QuadraticNormObstruction d ε₀) :
    quadEndoTorus d r s θ ∈
      QuadraticNormObstruction d (ε₀ / |((r : ℝ) ^ 2 - (d : ℝ) * (s : ℝ) ^ 2)|) := by
  have hmap := quadraticNormObstruction_quadEndoMap hd hrs hθ
  intro c₀ c₁ hc
  have h1 := hmap c₀ c₁ hc
  let m : ℤ := -(c₀ * ⌊(r : ℝ) * θ.1 + (d : ℝ) * (s : ℝ) * θ.2⌋ +
    c₁ * ⌊(s : ℝ) * θ.1 + (r : ℝ) * θ.2⌋)
  have hdiff : (c₀ : ℝ) * (quadEndoTorus d r s θ).1 + (c₁ : ℝ) * (quadEndoTorus d r s θ).2 =
      ((c₀ : ℝ) * (quadEndoMap d r s θ).1 + (c₁ : ℝ) * (quadEndoMap d r s θ).2) + (m : ℝ) := by
    dsimp only [quadEndoTorus, quadEndoMap, m, Int.fract]
    rw [Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_mul]
    ring
  rw [hdiff, nearestIntDist_add_int]
  exact h1

/-- Every unit `μ = r + s √d ∈ ℤ[√d]×` (`(r² - d s²)² = 1`, including norm `-1` fundamental units)
maps `QuadraticNormObstruction d ε₀` into itself. -/
theorem quadraticNormObstruction_unit_invariant {d : ℕ} (hd : ¬ IsSquare d)
    {r s : ℤ} (hunit : (r ^ 2 - (d : ℤ) * s ^ 2) ^ 2 = 1)
    {ε₀ : ℝ} {θ : ℝ × ℝ} (hθ : θ ∈ QuadraticNormObstruction d ε₀) :
    quadEndoTorus d r s θ ∈ QuadraticNormObstruction d ε₀ := by
  have hrs : r ≠ 0 ∨ s ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hr0, hs0⟩
    rw [hr0, hs0] at hunit
    norm_num at hunit
  have habs_eq : |((r : ℝ) ^ 2 - (d : ℝ) * (s : ℝ) ^ 2)| = 1 := by
    have hsq : ((r : ℝ) ^ 2 - (d : ℝ) * (s : ℝ) ^ 2) ^ 2 = 1 := by exact_mod_cast hunit
    have habs_sq : |((r : ℝ) ^ 2 - (d : ℝ) * (s : ℝ) ^ 2)| ^ 2 = 1 := by rwa [sq_abs]
    nlinarith [abs_nonneg (((r : ℝ) ^ 2 - (d : ℝ) * (s : ℝ) ^ 2))]
  have hscaled := quadraticNormObstruction_quadEndoTorus hd hrs hθ
  rwa [habs_eq, div_one] at hscaled

/-- **Infinite-Rank Multiplicative Semigroup Invariance**:
the rising union `QuadraticNormObstructionUnion d` is invariant under `quadEndoTorus d r s` for
*every* nonzero algebraic integer `r + s √d ∈ ℤ[√d] \ {0}`. -/
theorem quadraticNormObstructionUnion_endomorphism_invariant {d : ℕ} (hd : ¬ IsSquare d)
    {r s : ℤ} (hrs : r ≠ 0 ∨ s ≠ 0) {θ : ℝ × ℝ}
    (hθ : θ ∈ QuadraticNormObstructionUnion d) :
    quadEndoTorus d r s θ ∈ QuadraticNormObstructionUnion d := by
  rcases hθ with ⟨ε₀, hε₀, hmem⟩
  have hr_norm_ne : r ^ 2 - (d : ℤ) * s ^ 2 ≠ 0 := quad_norm_int_ne_zero hd hrs.symm
  have hr_abs_pos : 0 < |((r : ℝ) ^ 2 - (d : ℝ) * (s : ℝ) ^ 2)| :=
    abs_pos.mpr (by exact_mod_cast hr_norm_ne)
  exact ⟨ε₀ / |((r : ℝ) ^ 2 - (d : ℝ) * (s : ℝ) ^ 2)|, div_pos hε₀ hr_abs_pos,
    quadraticNormObstruction_quadEndoTorus hd hrs hmem⟩

private lemma fract_add_intCast (w : ℝ) (m : ℤ) : Int.fract (w + (m : ℝ)) = Int.fract w := by
  have hfl : ⌊w + (m : ℝ)⌋ = ⌊w⌋ + m := by
    rw [Int.floor_eq_iff, Int.cast_add]
    constructor <;> linarith [Int.floor_le w, Int.lt_floor_add_one w]
  dsimp only [Int.fract]
  rw [hfl, Int.cast_add]
  ring

private lemma fract_sub_eq_of_nearestIntDist_pos {z w : ℝ}
    (hz : 0 < nearestIntDist z)
    (hw : |w - z| < min (Int.fract z) (1 - Int.fract z)) :
    Int.fract w - Int.fract z = w - z := by
  have hfr_pos : 0 < Int.fract z := by
    have hle : nearestIntDist z ≤ |z - (⌊z⌋ : ℝ)| := nearestIntDist_le_abs_sub_int z ⌊z⌋
    have habs : |z - (⌊z⌋ : ℝ)| = Int.fract z := abs_of_nonneg (Int.fract_nonneg z)
    linarith
  have h1_sub_pos : 0 < 1 - Int.fract z := by linarith [Int.fract_lt_one z]
  have hw_lt1 : |w - z| < Int.fract z := lt_of_lt_of_le hw (min_le_left _ _)
  have hw_lt2 : |w - z| < 1 - Int.fract z := lt_of_lt_of_le hw (min_le_right _ _)
  rw [abs_lt] at hw_lt1 hw_lt2
  have hz_eq : z = (⌊z⌋ : ℝ) + Int.fract z := (Int.floor_add_fract z).symm
  have hlo : (⌊z⌋ : ℝ) ≤ w := by linarith
  have hhi : w < (⌊z⌋ : ℝ) + 1 := by linarith
  have hfl : ⌊w⌋ = ⌊z⌋ := Int.floor_eq_iff.mpr ⟨hlo, hhi⟩
  dsimp only [Int.fract]
  rw [hfl]
  ring

/-- Forward `quadEndoTorus d u v`-invariance of `IsPellOmegaLimit` at every obstruction point. -/
theorem isPellOmegaLimit_quadEndoTorus {d : ℕ} (hd : ¬ IsSquare d)
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v) {β : ℝ} {θ : ℝ × ℝ}
    (hθ : IsPellOmegaLimit d u v β θ)
    (hobs : θ ∈ QuadraticNormObstructionUnion d) :
    IsPellOmegaLimit d u v β (quadEndoTorus d u v θ) := by
  refine ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  rcases hobs with ⟨ε₀, hε₀, hmem⟩
  let z₁ : ℝ := (u : ℝ) * θ.1 + (d : ℝ) * (v : ℝ) * θ.2
  let z₂ : ℝ := (v : ℝ) * θ.1 + (u : ℝ) * θ.2
  have hz₁_pos : 0 < nearestIntDist z₁ := by
    have hc : u ≠ 0 ∨ (d : ℤ) * v ≠ 0 := Or.inl (by omega)
    have hle := hmem u ((d : ℤ) * v) hc
    have hlin : (u : ℝ) * θ.1 + (((d : ℤ) * v : ℤ) : ℝ) * θ.2 = z₁ := by
      dsimp [z₁]; push_cast; ring
    rw [hlin] at hle
    by_contra hnp
    have h0 : nearestIntDist z₁ = 0 := le_antisymm (le_of_not_gt hnp) (nearestIntDist_nonneg _)
    rw [h0, mul_zero] at hle
    linarith
  have hz₂_pos : 0 < nearestIntDist z₂ := by
    have hc : v ≠ 0 ∨ u ≠ 0 := Or.inr (by omega)
    have hle := hmem v u hc
    by_contra hnp
    have h0 : nearestIntDist z₂ = 0 := le_antisymm (le_of_not_gt hnp) (nearestIntDist_nonneg _)
    change ε₀ ≤ _ * nearestIntDist z₂ at hle
    rw [h0, mul_zero] at hle
    linarith
  have hρ₁ : 0 < min (Int.fract z₁) (1 - Int.fract z₁) := by
    apply lt_min
    · have hle := nearestIntDist_le_abs_sub_int z₁ ⌊z₁⌋
      rw [show z₁ - (⌊z₁⌋ : ℝ) = Int.fract z₁ from rfl,
        abs_of_nonneg (Int.fract_nonneg _)] at hle
      linarith
    · linarith [Int.fract_lt_one z₁]
  have hρ₂ : 0 < min (Int.fract z₂) (1 - Int.fract z₂) := by
    apply lt_min
    · have hle := nearestIntDist_le_abs_sub_int z₂ ⌊z₂⌋
      rw [show z₂ - (⌊z₂⌋ : ℝ) = Int.fract z₂ from rfl,
        abs_of_nonneg (Int.fract_nonneg _)] at hle
      linarith
    · linarith [Int.fract_lt_one z₂]
  intro η hη K
  let τ : ℝ := min η (min (min (Int.fract z₁) (1 - Int.fract z₁))
    (min (Int.fract z₂) (1 - Int.fract z₂)))
  have hτ_pos : 0 < τ := lt_min hη (lt_min hρ₁ hρ₂)
  have hd2 : 2 ≤ d := two_le_of_not_isSquare hd
  let L : ℝ := (u : ℝ) + (d : ℝ) * (v : ℝ) + 1
  have hL_pos : 0 < L := by
    have hu_r : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have hv_r : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    dsimp [L]; nlinarith
  rcases hθ.2.2 (τ / L) (div_pos hτ_pos hL_pos) K with ⟨k, hkK, h1, h2⟩
  refine ⟨k + 1, by omega, ?_, ?_⟩
  · let w₁ : ℝ := (u : ℝ) * Int.fract ((pellNum (d : ℤ) u v k : ℝ) * β) +
      (d : ℝ) * (v : ℝ) * Int.fract ((pellDen (d : ℤ) u v k : ℝ) * β)
    have hfr_eq : Int.fract ((pellNum (d : ℤ) u v (k + 1) : ℝ) * β) = Int.fract w₁ := by
      let m₁ : ℤ := u * ⌊(pellNum (d : ℤ) u v k : ℝ) * β⌋ +
        (d : ℤ) * v * ⌊(pellDen (d : ℤ) u v k : ℝ) * β⌋
      have hdecomp : (pellNum (d : ℤ) u v (k + 1) : ℝ) * β = w₁ + (m₁ : ℝ) := by
        rw [pellNum_succ]
        dsimp only [w₁, m₁, Int.fract]
        repeat rw [Int.cast_add]
        repeat rw [Int.cast_mul]
        rw [Int.cast_natCast]
        ring
      rw [hdecomp, fract_add_intCast]
    have hw₁_diff : |w₁ - z₁| < τ := by
      have hu_nn : 0 ≤ (u : ℝ) := by exact_mod_cast (show 0 ≤ u by omega)
      have hdv_nn : 0 ≤ (d : ℝ) * (v : ℝ) :=
        mul_nonneg (Nat.cast_nonneg d) (by exact_mod_cast (show 0 ≤ v by omega))
      calc |w₁ - z₁|
          = |(u : ℝ) * (Int.fract ((pellNum (d : ℤ) u v k : ℝ) * β) - θ.1) +
              ((d : ℝ) * (v : ℝ)) * (Int.fract ((pellDen (d : ℤ) u v k : ℝ) * β) - θ.2)| := by
            dsimp only [w₁, z₁]; ring_nf
        _ ≤ |(u : ℝ) * (Int.fract ((pellNum (d : ℤ) u v k : ℝ) * β) - θ.1)| +
              |((d : ℝ) * (v : ℝ)) * (Int.fract ((pellDen (d : ℤ) u v k : ℝ) * β) - θ.2)| :=
            abs_add_le _ _
        _ = (u : ℝ) * |Int.fract ((pellNum (d : ℤ) u v k : ℝ) * β) - θ.1| +
              ((d : ℝ) * (v : ℝ)) * |Int.fract ((pellDen (d : ℤ) u v k : ℝ) * β) - θ.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hu_nn, abs_of_nonneg hdv_nn]
        _ ≤ (u : ℝ) * (τ / L) + ((d : ℝ) * (v : ℝ)) * (τ / L) :=
            add_le_add (mul_le_mul_of_nonneg_left h1.le hu_nn)
              (mul_le_mul_of_nonneg_left h2.le hdv_nn)
        _ = ((u : ℝ) + (d : ℝ) * (v : ℝ)) * (τ / L) := by ring
        _ < L * (τ / L) :=
            mul_lt_mul_of_pos_right (by dsimp only [L]; linarith) (div_pos hτ_pos hL_pos)
        _ = τ := mul_div_cancel₀ _ hL_pos.ne'
    rw [hfr_eq]
    change |Int.fract w₁ - Int.fract z₁| < η
    rw [fract_sub_eq_of_nearestIntDist_pos hz₁_pos
      (lt_of_lt_of_le hw₁_diff (le_trans (min_le_right _ _) (min_le_left _ _)))]
    exact lt_of_lt_of_le hw₁_diff (min_le_left _ _)
  · let w₂ : ℝ := (v : ℝ) * Int.fract ((pellNum (d : ℤ) u v k : ℝ) * β) +
      (u : ℝ) * Int.fract ((pellDen (d : ℤ) u v k : ℝ) * β)
    have hfr_eq : Int.fract ((pellDen (d : ℤ) u v (k + 1) : ℝ) * β) = Int.fract w₂ := by
      let m₂ : ℤ := v * ⌊(pellNum (d : ℤ) u v k : ℝ) * β⌋ +
        u * ⌊(pellDen (d : ℤ) u v k : ℝ) * β⌋
      have hdecomp : (pellDen (d : ℤ) u v (k + 1) : ℝ) * β = w₂ + (m₂ : ℝ) := by
        rw [pellDen_succ]
        dsimp only [w₂, m₂, Int.fract]
        repeat rw [Int.cast_add]
        repeat rw [Int.cast_mul]
        ring
      rw [hdecomp, fract_add_intCast]
    have hw₂_diff : |w₂ - z₂| < τ := by
      have hu_nn : 0 ≤ (u : ℝ) := by exact_mod_cast (show 0 ≤ u by omega)
      have hv_nn : 0 ≤ (v : ℝ) := by exact_mod_cast (show 0 ≤ v by omega)
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
      calc |w₂ - z₂|
          = |(v : ℝ) * (Int.fract ((pellNum (d : ℤ) u v k : ℝ) * β) - θ.1) +
              (u : ℝ) * (Int.fract ((pellDen (d : ℤ) u v k : ℝ) * β) - θ.2)| := by
            dsimp only [w₂, z₂]; ring_nf
        _ ≤ |(v : ℝ) * (Int.fract ((pellNum (d : ℤ) u v k : ℝ) * β) - θ.1)| +
              |(u : ℝ) * (Int.fract ((pellDen (d : ℤ) u v k : ℝ) * β) - θ.2)| :=
            abs_add_le _ _
        _ = (v : ℝ) * |Int.fract ((pellNum (d : ℤ) u v k : ℝ) * β) - θ.1| +
              (u : ℝ) * |Int.fract ((pellDen (d : ℤ) u v k : ℝ) * β) - θ.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hv_nn, abs_of_nonneg hu_nn]
        _ ≤ (v : ℝ) * (τ / L) + (u : ℝ) * (τ / L) :=
            add_le_add (mul_le_mul_of_nonneg_left h1.le hv_nn)
              (mul_le_mul_of_nonneg_left h2.le hu_nn)
        _ = ((v : ℝ) + (u : ℝ)) * (τ / L) := by ring
        _ < L * (τ / L) :=
            mul_lt_mul_of_pos_right (by dsimp only [L]; nlinarith) (div_pos hτ_pos hL_pos)
        _ = τ := mul_div_cancel₀ _ hL_pos.ne'
    rw [hfr_eq]
    change |Int.fract w₂ - Int.fract z₂| < η
    rw [fract_sub_eq_of_nearestIntDist_pos hz₂_pos
      (lt_of_lt_of_le hw₂_diff (le_trans (min_le_right _ _) (min_le_right _ _)))]
    exact lt_of_lt_of_le hw₂_diff (min_le_left _ _)

/-! ## Section 4: 1D Rational Subtorus Annihilation and Total Disconnectedness of Exceptions -/

/-- Every point on a 1-dimensional rational affine hyperplane `a θ₁ + b θ₂ = c`
(`(a, b) ∈ ℚ² \ {(0, 0)}`, `c ∈ ℚ`) is excluded from `QuadraticNormObstructionUnion d`. -/
theorem not_mem_quadraticNormObstructionUnion_of_rat_hyperplane (d : ℕ)
    {θ : ℝ × ℝ} {a b c : ℚ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hrel : (a : ℝ) * θ.1 + (b : ℝ) * θ.2 = (c : ℝ)) :
    θ ∉ QuadraticNormObstructionUnion d := by
  rintro ⟨ε₀, hε₀, hmem⟩
  let c₀ : ℤ := a.num * (b.den : ℤ) * (c.den : ℤ)
  let c₁ : ℤ := b.num * (a.den : ℤ) * (c.den : ℤ)
  let m : ℤ := c.num * (a.den : ℤ) * (b.den : ℤ)
  have ha_den_ne : (a.den : ℤ) ≠ 0 := by exact_mod_cast a.den_nz
  have hb_den_ne : (b.den : ℤ) ≠ 0 := by exact_mod_cast b.den_nz
  have hc_den_ne : (c.den : ℤ) ≠ 0 := by exact_mod_cast c.den_nz
  have hc_ne : c₀ ≠ 0 ∨ c₁ ≠ 0 := by
    rcases hab with ha | hb
    · exact Or.inl (mul_ne_zero (mul_ne_zero (Rat.num_ne_zero.mpr ha) hb_den_ne) hc_den_ne)
    · exact Or.inr (mul_ne_zero (mul_ne_zero (Rat.num_ne_zero.mpr hb) ha_den_ne) hc_den_ne)
  have hlin_int : (c₀ : ℝ) * θ.1 + (c₁ : ℝ) * θ.2 = (m : ℝ) := by
    have ha_r : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_nz
    have hb_r : (b.den : ℝ) ≠ 0 := by exact_mod_cast b.den_nz
    have hc_r : (c.den : ℝ) ≠ 0 := by exact_mod_cast c.den_nz
    have hmul : ((a.den : ℝ) * (b.den : ℝ) * (c.den : ℝ)) *
        ((a : ℝ) * θ.1 + (b : ℝ) * θ.2) =
        ((a.den : ℝ) * (b.den : ℝ) * (c.den : ℝ)) * (c : ℝ) := by rw [hrel]
    rw [Rat.cast_def a, Rat.cast_def b, Rat.cast_def c] at hmul
    dsimp [c₀, c₁, m]
    push_cast
    field_simp [ha_r, hb_r, hc_r] at hmul
    linarith
  have hle := hmem c₀ c₁ hc_ne
  rw [hlin_int, nearestIntDist_intCast, mul_zero] at hle
  linarith

/-- **1D Rational Subtorus / Hyperplane Annihilation Theorem**:
if *any* `ω`-limit point `θ` of `(fract (P_k β), fract (Q_k β))` satisfies a nontrivial rational
affine relation `a θ₁ + b θ₂ = c` (`(a, b) ∈ ℚ² \ {(0, 0)}`), then `LittlewoodPair √d β` holds
unconditionally. -/
theorem littlewoodPair_sqrt_of_omega_limit_rat_hyperplane {d : ℕ} (hd : ¬ IsSquare d)
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1)
    {β : ℝ} {θ : ℝ × ℝ} (hθ : IsPellOmegaLimit d u v β θ)
    {a b c : ℚ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hrel : (a : ℝ) * θ.1 + (b : ℝ) * θ.2 = (c : ℝ)) :
    LittlewoodPair (Real.sqrt (d : ℝ)) β :=
  littlewoodPair_sqrt_of_omega_limit_outside_obstruction hd hu hv hunit hθ
    (not_mem_quadraticNormObstructionUnion_of_rat_hyperplane d hab hrel)

/-- **Topological Total-Disconnectedness Criterion**:
if the Pell `ω`-limit set `{θ | IsPellOmegaLimit d u v β θ}` contains *any* preconnected subset `C`
with at least two distinct points `x ≠ y`, then `LittlewoodPair √d β` holds unconditionally. -/
theorem littlewoodPair_sqrt_of_nontrivial_preconnected_omega_limit {d : ℕ} (hd : ¬ IsSquare d)
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1)
    {β : ℝ} {C : Set (ℝ × ℝ)}
    (hC_sub : C ⊆ { θ | IsPellOmegaLimit d u v β θ })
    (hC_pre : IsPreconnected C)
    {x y : ℝ × ℝ} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    LittlewoodPair (Real.sqrt (d : ℝ)) β := by
  have hcoord : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
    by_contra hboth
    push Not at hboth
    exact hxy (Prod.ext hboth.1 hboth.2)
  rcases hcoord with h1 | h2
  · rcases lt_or_gt_of_ne h1 with hlt | hgt
    · rcases exists_rat_btwn hlt with ⟨r, hxr, hry⟩
      have hmem : (r : ℝ) ∈ Prod.fst '' C :=
        hC_pre.intermediate_value hx hy continuous_fst.continuousOn ⟨hxr.le, hry.le⟩
      rcases hmem with ⟨θ, hθC, hθ1⟩
      exact littlewoodPair_sqrt_of_omega_limit_rat_hyperplane hd hu hv hunit (hC_sub hθC)
        (a := 1) (b := 0) (c := r) (Or.inl one_ne_zero) (by simp [hθ1])
    · rcases exists_rat_btwn hgt with ⟨r, hyr, hrx⟩
      have hmem : (r : ℝ) ∈ Prod.fst '' C :=
        hC_pre.intermediate_value hy hx continuous_fst.continuousOn ⟨hyr.le, hrx.le⟩
      rcases hmem with ⟨θ, hθC, hθ1⟩
      exact littlewoodPair_sqrt_of_omega_limit_rat_hyperplane hd hu hv hunit (hC_sub hθC)
        (a := 1) (b := 0) (c := r) (Or.inl one_ne_zero) (by simp [hθ1])
  · rcases lt_or_gt_of_ne h2 with hlt | hgt
    · rcases exists_rat_btwn hlt with ⟨r, hxr, hry⟩
      have hmem : (r : ℝ) ∈ Prod.snd '' C :=
        hC_pre.intermediate_value hx hy continuous_snd.continuousOn ⟨hxr.le, hry.le⟩
      rcases hmem with ⟨θ, hθC, hθ2⟩
      exact littlewoodPair_sqrt_of_omega_limit_rat_hyperplane hd hu hv hunit (hC_sub hθC)
        (a := 0) (b := 1) (c := r) (Or.inr one_ne_zero) (by simp [hθ2])
    · rcases exists_rat_btwn hgt with ⟨r, hyr, hrx⟩
      have hmem : (r : ℝ) ∈ Prod.snd '' C :=
        hC_pre.intermediate_value hy hx continuous_snd.continuousOn ⟨hyr.le, hrx.le⟩
      rcases hmem with ⟨θ, hθC, hθ2⟩
      exact littlewoodPair_sqrt_of_omega_limit_rat_hyperplane hd hu hv hunit (hC_sub hθC)
        (a := 0) (b := 1) (c := r) (Or.inr one_ne_zero) (by simp [hθ2])

/-- Any putative exception `(√d, β)` to Littlewood's conjecture has a nonempty, totally
disconnected Pell `ω`-limit set on `[0, 1]²`. -/
theorem isTotallyDisconnected_pellOmegaLimitSet_of_not_littlewoodPair
    {d : ℕ} (hd : ¬ IsSquare d)
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hunit : u ^ 2 - (d : ℤ) * v ^ 2 = 1)
    {β : ℝ} (hnot : ¬ LittlewoodPair (Real.sqrt (d : ℝ)) β) :
    IsTotallyDisconnected { θ : ℝ × ℝ | IsPellOmegaLimit d u v β θ } := by
  intro C hC_sub hC_pre x hx y hy
  by_contra hne
  exact hnot (littlewoodPair_sqrt_of_nontrivial_preconnected_omega_limit
    hd hu hv hunit hC_sub hC_pre hx hy hne)

/-- Specialization of 1D rational subtorus annihilation to `(√2, √3)` along the unit-norm Pell
generator `(u, v) = (3, 2)` (`3² - 2 · 2² = 1`). -/
theorem littlewoodPair_sqrt2_sqrt3_of_omega_limit_rat_hyperplane
    {θ : ℝ × ℝ} (hθ : IsPellOmegaLimit 2 3 2 (Real.sqrt 3) θ)
    {a b c : ℚ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hrel : (a : ℝ) * θ.1 + (b : ℝ) * θ.2 = (c : ℝ)) :
    LittlewoodPair (Real.sqrt 2) (Real.sqrt 3) := by
  simpa using littlewoodPair_sqrt_of_omega_limit_rat_hyperplane
    not_isSquare_two (u := 3) (v := 2) (by omega) (by omega) (by norm_num) hθ hab hrel

/-- Specialization of topological total-disconnectedness to `(√2, √3)`: any nontrivial
preconnected subset in the `(3 + 2√2)^k` Pell `ω`-limit set of `√3` implies
`LittlewoodPair √2 √3`. -/
theorem littlewoodPair_sqrt2_sqrt3_of_nontrivial_preconnected_omega_limit
    {C : Set (ℝ × ℝ)}
    (hC_sub : C ⊆ { θ | IsPellOmegaLimit 2 3 2 (Real.sqrt 3) θ })
    (hC_pre : IsPreconnected C)
    {x y : ℝ × ℝ} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    LittlewoodPair (Real.sqrt 2) (Real.sqrt 3) := by
  simpa using littlewoodPair_sqrt_of_nontrivial_preconnected_omega_limit
    not_isSquare_two (u := 3) (v := 2) (by omega) (by omega) (by norm_num)
    hC_sub hC_pre hx hy hxy

end TruthMines.LittlewoodConjecture
