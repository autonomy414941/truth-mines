import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fin.Basic
import TruthMines.LittlewoodConjecture.PellToralDynamics

/-!
# Rank-2 Pell Window Sublattices, 2D Dirichlet Thresholds, and Singular Toral Covector Decay

Moving beyond single Pell multiples `q = m Q_k`, this module analyzes the **rank-2 Pell window**
`q = |c₀ Q_k + c₁ Q_{k+1}|` (`(c₀, c₁) ∈ ℤ² \ {(0, 0)}`) associated with a quadratic surd `√d`
(`¬ IsSquare d`, `d ≥ 2`, Pell unit `u + v √d` with `(u² - d v²)² = 1`) and an arbitrary target
`β ∈ ℝ`:

1. **Rank-2 Pell Window Cancellation & Badly-Approximable Growth**
   (`pellWindow_upper_bound`, `pellWindow_lower_bound`): proves `Q_{k+1} ≤ (2 u + 1) Q_k` (`k ≥ 1`),
   deduces the scale-free cancellation bound
   `q · ‖q √d‖ ≤ ((2 u + 1) / (√d + 1)) · (|c₀| + |c₁|)²` (in which `Q_k` cancels identically),
   and uses `isBadlyApproxReal_sqrt` to prove that `q = |c₀ Q_k + c₁ Q_{k+1}|` grows arbitrarily
   large whenever `(|c₀| + |c₁|)² ≪ Q_k` without assuming `c₀ Q_k + c₁ Q_{k+1} ≠ 0` a priori.
2. **2D Dirichlet Box Principle on the Rank-2 Pell Window**
   (`exists_two_form_dirichlet`, `pellToral_rank2_window_uniform_bounded`): proves via finite
   pigeonhole on `Fin (M + 1) × Fin (M + 1) → Fin (M²)` that for every `(θ₀, θ₁) ∈ ℝ²` and `M ≥ 1`,
   some nonzero `(c₀, c₁)` with `|c₀|, |c₁| ≤ M` satisfies `‖c₀ θ₀ + c₁ θ₁‖ ≤ 1 / M²`, yielding
   arbitrarily large rank-2 Pell denominators `q = |c₀ Q_k + c₁ Q_{k+1}| ≥ N` achieving the exact
   `O(1)` threshold `q · ‖q √d‖ · ‖q β‖ ≤ 4 (2 u + 1) / (√d + 1)` at every height scale `M ≥ 1`.
3. **Singular Toral Covector Decay Criterion for `(√d, β)` and `(√2, √3)`**
   (`littlewoodPair_sqrt_of_pellToral_singular_decay`,
   `littlewoodPair_sqrt2_sqrt3_of_catMap_singular_decay`): proves that *any* `o(1)` improvement
   over Dirichlet's `(|c₀| + |c₁|)⁻²` bound on `‖c₀ (Q_k β) + c₁ (Q_{k+1} β)‖` in the sub-root
   regime `(|c₀| + |c₁|)² = o(Q_k)` implies `LittlewoodPair (Real.sqrt d) β` unconditionally
   (and in particular `LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)`).
-/

set_option autoImplicit false

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Consecutive Pell Ratio and Rank-2 Window Bounds -/

theorem pellDen_mono_succ {d u v : ℤ} (hd : 1 ≤ d) (hu : 1 ≤ u) (hv : 1 ≤ v) (k : ℕ) :
    pellDen d u v k ≤ pellDen d u v (k + 1) := by
  rcases pellNum_pos_and_pellDen_ge hd hu hv k with ⟨hP_pos, hQ_ge⟩
  have hQ0 : 0 ≤ pellDen d u v k := le_trans (Nat.cast_nonneg k) hQ_ge
  rw [pellDen_succ]
  have h1 : 1 ≤ v * pellNum d u v k := by nlinarith
  have h2 : pellDen d u v k ≤ u * pellDen d u v k := by nlinarith
  omega

theorem pellDen_succ_le_mul {d u v : ℤ} (hd : 1 ≤ d) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hunit : (u ^ 2 - d * v ^ 2) ^ 2 = 1) :
    ∀ {k : ℕ}, 1 ≤ k → pellDen d u v (k + 1) ≤ (2 * u + 1) * pellDen d u v k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m _ =>
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : pellDen d u v 1 = v := pellDen_one d u v
      have h2 : pellDen d u v 2 = 2 * u * v := by
        simp [pellDen_succ, pellNum_succ]
        ring
      rw [h1, h2]
      nlinarith
    · have heps : -1 ≤ u ^ 2 - d * v ^ 2 := by nlinarith
      have hmono : pellDen d u v m ≤ pellDen d u v (m + 1) := pellDen_mono_succ hd hu hv m
      have hQm0 : 0 ≤ pellDen d u v m :=
        le_trans (Nat.cast_nonneg m) (pellNum_pos_and_pellDen_ge hd hu hv m).2
      rw [show m + 1 + 1 = m + 2 by omega, pellDen_chebyshev]
      nlinarith

/-- Scale-free upper bound `q · ‖q √d‖ ≤ ((2 u + 1) / (√d + 1)) · (|c₀| + |c₁|)²` for rank-2 Pell
window denominators `q = |c₀ Q_k + c₁ Q_{k+1}|`. -/
theorem pellWindow_upper_bound {d : ℕ} (hd : 2 ≤ d)
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hunit : (u ^ 2 - (d : ℤ) * v ^ 2) ^ 2 = 1)
    {k : ℕ} (hk : 1 ≤ k) (c₀ c₁ : ℤ) :
    let Qk := pellDen (d : ℤ) u v k
    let Qk1 := pellDen (d : ℤ) u v (k + 1)
    let q := (c₀ * Qk + c₁ * Qk1).natAbs
    let S : ℝ := |(c₀ : ℝ)| + |(c₁ : ℝ)|
    (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ)) ≤
      ((2 * (u : ℝ) + 1) / (Real.sqrt (d : ℝ) + 1)) * S ^ 2 := by
  let Qk : ℤ := pellDen (d : ℤ) u v k
  let Qk1 : ℤ := pellDen (d : ℤ) u v (k + 1)
  let q_int : ℤ := c₀ * Qk + c₁ * Qk1
  let q : ℕ := q_int.natAbs
  let S : ℝ := |(c₀ : ℝ)| + |(c₁ : ℝ)|
  have hd1 : (1 : ℤ) ≤ (d : ℤ) := by omega
  rcases pellNum_pos_and_pellDen_ge hd1 hu hv k with ⟨_, hQk_ge⟩
  have hQk_pos : 1 ≤ Qk := le_trans (by exact_mod_cast hk) hQk_ge
  have hQk1_pos : 1 ≤ Qk1 := le_trans hQk_pos (pellDen_mono_succ hd1 hu hv k)
  have hQk_real_pos : (0 : ℝ) < (Qk : ℝ) := by exact_mod_cast hQk_pos
  have hQk1_real_pos : (0 : ℝ) < (Qk1 : ℝ) := by exact_mod_cast hQk1_pos
  have hQk1_le : (Qk1 : ℝ) ≤ (2 * (u : ℝ) + 1) * (Qk : ℝ) := by
    exact_mod_cast pellDen_succ_le_mul hd1 hu hv hunit hk
  have hq_cast : (q : ℝ) = |(q_int : ℝ)| := by
    dsimp [q]
    rw [← Int.cast_natCast, ← Int.cast_abs]
    exact_mod_cast Int.natCast_natAbs q_int
  have hsd_nonneg : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have hu_real : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hS_nonneg : 0 ≤ S := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hq_upper : (q : ℝ) ≤ (2 * (u : ℝ) + 1) * S * (Qk : ℝ) := by
    rw [hq_cast]
    have hexp : (q_int : ℝ) = (c₀ : ℝ) * (Qk : ℝ) + (c₁ : ℝ) * (Qk1 : ℝ) := by
      dsimp [q_int]; push_cast; ring
    rw [hexp]
    have hQk_le_mul : (Qk : ℝ) ≤ (2 * (u : ℝ) + 1) * (Qk : ℝ) := by
      calc (Qk : ℝ) = 1 * (Qk : ℝ) := (one_mul _).symm
        _ ≤ (2 * (u : ℝ) + 1) * (Qk : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hQk_real_pos.le
    calc |(c₀ : ℝ) * (Qk : ℝ) + (c₁ : ℝ) * (Qk1 : ℝ)|
        ≤ |(c₀ : ℝ) * (Qk : ℝ)| + |(c₁ : ℝ) * (Qk1 : ℝ)| := abs_add_le _ _
      _ = |(c₀ : ℝ)| * (Qk : ℝ) + |(c₁ : ℝ)| * (Qk1 : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_pos hQk_real_pos, abs_of_pos hQk1_real_pos]
      _ ≤ |(c₀ : ℝ)| * ((2 * (u : ℝ) + 1) * (Qk : ℝ)) +
            |(c₁ : ℝ)| * ((2 * (u : ℝ) + 1) * (Qk : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hQk_le_mul (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hQk1_le (abs_nonneg _))
      _ = (2 * (u : ℝ) + 1) * S * (Qk : ℝ) := by dsimp [S]; ring
  rcases pellDen_mul_nearestIntDist_sqrt_le hd hu hv hunit hk with ⟨_, _, hQk_dist⟩
  rcases pellDen_mul_nearestIntDist_sqrt_le hd hu hv hunit (by omega : 1 ≤ k + 1) with
    ⟨_, _, hQk1_dist⟩
  have hQk_toNat : ((Qk.toNat : ℕ) : ℝ) = (Qk : ℝ) := by
    have : (Qk.toNat : ℤ) = Qk := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hQk1_toNat : ((Qk1.toNat : ℕ) : ℝ) = (Qk1 : ℝ) := by
    have : (Qk1.toNat : ℤ) = Qk1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  change ((Qk.toNat : ℕ) : ℝ) * nearestIntDist (((Qk.toNat : ℕ) : ℝ) * Real.sqrt (d : ℝ)) ≤ _
    at hQk_dist
  change ((Qk1.toNat : ℕ) : ℝ) * nearestIntDist (((Qk1.toNat : ℕ) : ℝ) * Real.sqrt (d : ℝ)) ≤ _
    at hQk1_dist
  rw [hQk_toNat] at hQk_dist
  rw [hQk1_toNat] at hQk1_dist
  have hdist_Qk :
      nearestIntDist ((Qk : ℝ) * Real.sqrt (d : ℝ)) ≤
        1 / ((Real.sqrt (d : ℝ) + 1) * (Qk : ℝ)) := by
    rw [le_div_iff₀ (mul_pos (by linarith) hQk_real_pos)]
    have h1 : (Real.sqrt (d : ℝ) + 1) *
        ((Qk : ℝ) * nearestIntDist ((Qk : ℝ) * Real.sqrt (d : ℝ))) ≤ 1 := by
      rwa [le_div_iff₀ (by linarith : 0 < Real.sqrt (d : ℝ) + 1), mul_comm] at hQk_dist
    linarith [show nearestIntDist ((Qk : ℝ) * Real.sqrt (d : ℝ)) *
        ((Real.sqrt (d : ℝ) + 1) * (Qk : ℝ)) =
      (Real.sqrt (d : ℝ) + 1) * ((Qk : ℝ) * nearestIntDist ((Qk : ℝ) * Real.sqrt (d : ℝ))) by ring]
  have hdist_Qk1 :
      nearestIntDist ((Qk1 : ℝ) * Real.sqrt (d : ℝ)) ≤
        1 / ((Real.sqrt (d : ℝ) + 1) * (Qk : ℝ)) := by
    have h1 :
        nearestIntDist ((Qk1 : ℝ) * Real.sqrt (d : ℝ)) ≤
          1 / ((Real.sqrt (d : ℝ) + 1) * (Qk1 : ℝ)) := by
      rw [le_div_iff₀ (mul_pos (by linarith) hQk1_real_pos)]
      have h2 : (Real.sqrt (d : ℝ) + 1) *
          ((Qk1 : ℝ) * nearestIntDist ((Qk1 : ℝ) * Real.sqrt (d : ℝ))) ≤ 1 := by
        rwa [le_div_iff₀ (by linarith : 0 < Real.sqrt (d : ℝ) + 1), mul_comm] at hQk1_dist
      linarith [show nearestIntDist ((Qk1 : ℝ) * Real.sqrt (d : ℝ)) *
          ((Real.sqrt (d : ℝ) + 1) * (Qk1 : ℝ)) =
        (Real.sqrt (d : ℝ) + 1) * ((Qk1 : ℝ) * nearestIntDist ((Qk1 : ℝ) * Real.sqrt (d : ℝ))) by ring]
    refine le_trans h1 ?_
    apply one_div_le_one_div_of_le (mul_pos (by linarith) hQk_real_pos)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact_mod_cast pellDen_mono_succ hd1 hu hv k
  have hdist_q :
      nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ)) ≤
        S / ((Real.sqrt (d : ℝ) + 1) * (Qk : ℝ)) := by
    dsimp [q]
    rw [nearestIntDist_natAbs_mul]
    have hexp :
        (q_int : ℝ) * Real.sqrt (d : ℝ) =
          (c₀ : ℝ) * ((Qk : ℝ) * Real.sqrt (d : ℝ)) +
            (c₁ : ℝ) * ((Qk1 : ℝ) * Real.sqrt (d : ℝ)) := by
      dsimp [q_int]; push_cast; ring
    rw [hexp]
    calc nearestIntDist
          ((c₀ : ℝ) * ((Qk : ℝ) * Real.sqrt (d : ℝ)) +
            (c₁ : ℝ) * ((Qk1 : ℝ) * Real.sqrt (d : ℝ)))
        ≤ nearestIntDist ((c₀ : ℝ) * ((Qk : ℝ) * Real.sqrt (d : ℝ))) +
            nearestIntDist ((c₁ : ℝ) * ((Qk1 : ℝ) * Real.sqrt (d : ℝ))) :=
          nearestIntDist_add_le _ _
      _ ≤ |(c₀ : ℝ)| * nearestIntDist ((Qk : ℝ) * Real.sqrt (d : ℝ)) +
            |(c₁ : ℝ)| * nearestIntDist ((Qk1 : ℝ) * Real.sqrt (d : ℝ)) :=
          add_le_add (nearestIntDist_int_mul_le c₀ _) (nearestIntDist_int_mul_le c₁ _)
      _ ≤ |(c₀ : ℝ)| * (1 / ((Real.sqrt (d : ℝ) + 1) * (Qk : ℝ))) +
            |(c₁ : ℝ)| * (1 / ((Real.sqrt (d : ℝ) + 1) * (Qk : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left hdist_Qk (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hdist_Qk1 (abs_nonneg _))
      _ = S / ((Real.sqrt (d : ℝ) + 1) * (Qk : ℝ)) := by dsimp [S]; ring
  have hm :
      (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ)) ≤
        ((2 * (u : ℝ) + 1) * S * (Qk : ℝ)) * (S / ((Real.sqrt (d : ℝ) + 1) * (Qk : ℝ))) :=
    mul_le_mul hq_upper hdist_q (nearestIntDist_nonneg _)
      (mul_nonneg (mul_nonneg (by linarith) hS_nonneg) hQk_real_pos.le)
  refine le_trans hm (le_of_eq ?_)
  have hsd1_ne : Real.sqrt (d : ℝ) + 1 ≠ 0 := by linarith
  field_simp [hsd1_ne, hQk_real_pos.ne']; rfl

/-- Automatic `Bad(ℝ)` lower growth for rank-2 Pell window denominators `q = |c₀ Q_k + c₁ Q_{k+1}|`
in the sub-root window `(2 √d + 1) v² (|c₀| + |c₁|)² ≤ Q_k`. -/
theorem pellWindow_lower_bound {d : ℕ} (hd : 2 ≤ d) (hd_sq : ¬ IsSquare d)
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hunit : (u ^ 2 - (d : ℤ) * v ^ 2) ^ 2 = 1)
    {k : ℕ} (hk : 1 ≤ k) {c₀ c₁ : ℤ} (hc_nz : c₀ ≠ 0 ∨ c₁ ≠ 0)
    (hwin : (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) ^ 2 *
      (|(c₀ : ℝ)| + |(c₁ : ℝ)|) ^ 2 ≤ (pellDen (d : ℤ) u v k : ℝ)) :
    let Qk := pellDen (d : ℤ) u v k
    let Qk1 := pellDen (d : ℤ) u v (k + 1)
    let q := (c₀ * Qk + c₁ * Qk1).natAbs
    let S : ℝ := |(c₀ : ℝ)| + |(c₁ : ℝ)|
    1 ≤ q ∧
      (Qk : ℝ) / (2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) * S) ≤ (q : ℝ) := by
  let Qk : ℤ := pellDen (d : ℤ) u v k
  let Qk1 : ℤ := pellDen (d : ℤ) u v (k + 1)
  let q_int : ℤ := c₀ * Qk + c₁ * Qk1
  let q : ℕ := q_int.natAbs
  let S : ℝ := |(c₀ : ℝ)| + |(c₁ : ℝ)|
  have hd1 : (1 : ℤ) ≤ (d : ℤ) := by omega
  rcases pellNum_pos_and_pellDen_ge hd1 hu hv k with ⟨_, hQk_ge⟩
  have hQk_pos : 1 ≤ Qk := le_trans (by exact_mod_cast hk) hQk_ge
  have hQk_real_ge1 : (1 : ℝ) ≤ (Qk : ℝ) := by exact_mod_cast hQk_pos
  have hQk_real_pos : (0 : ℝ) < (Qk : ℝ) := by linarith
  have hq_cast : (q : ℝ) = |(q_int : ℝ)| := by
    dsimp [q]
    rw [← Int.cast_natCast, ← Int.cast_abs]
    exact_mod_cast Int.natCast_natAbs q_int
  have hS_ge1 : (1 : ℝ) ≤ S := by
    dsimp [S]
    rcases hc_nz with hc₀ | hc₁
    · have h1 : (1 : ℝ) ≤ |(c₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hc₀
      linarith [abs_nonneg (c₁ : ℝ)]
    · have h1 : (1 : ℝ) ≤ |(c₁ : ℝ)| := by exact_mod_cast Int.one_le_abs hc₁
      linarith [abs_nonneg (c₀ : ℝ)]
  have hsd_nonneg : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have hv_real : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  by_cases hc₁ : c₁ = 0
  · have hc₀ : c₀ ≠ 0 := by
      rcases hc_nz with h0 | h1
      · exact h0
      · exact absurd hc₁ h1
    have hc₀_ge1 : (1 : ℝ) ≤ |(c₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hc₀
    have hq_eq_c0 : (q : ℝ) = |(c₀ : ℝ)| * (Qk : ℝ) := by
      rw [hq_cast]
      dsimp [q_int]
      rw [hc₁, zero_mul, add_zero, Int.cast_mul, abs_mul, abs_of_pos hQk_real_pos]
    have hq_ge_Qk : (Qk : ℝ) ≤ (q : ℝ) := by
      rw [hq_eq_c0]
      calc (Qk : ℝ) = 1 * (Qk : ℝ) := (one_mul _).symm
        _ ≤ |(c₀ : ℝ)| * (Qk : ℝ) := mul_le_mul_of_nonneg_right hc₀_ge1 hQk_real_pos.le
    have hq1 : 1 ≤ q := by
      have : (1 : ℝ) ≤ (q : ℝ) := le_trans hQk_real_ge1 hq_ge_Qk
      exact_mod_cast this
    refine ⟨hq1, ?_⟩
    have hden_ge1 : (1 : ℝ) ≤ 2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) * S := by
      have h1 : (1 : ℝ) ≤ 2 * (2 * Real.sqrt (d : ℝ) + 1) := by linarith
      have h2 : (1 : ℝ) ≤ (v : ℝ) * S := one_le_mul_of_one_le_of_one_le hv_real hS_ge1
      have h3 : (1 : ℝ) ≤ (2 * (2 * Real.sqrt (d : ℝ) + 1)) * ((v : ℝ) * S) :=
        one_le_mul_of_one_le_of_one_le h1 h2
      linarith [show (2 * (2 * Real.sqrt (d : ℝ) + 1)) * ((v : ℝ) * S) =
        2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) * S by ring]
    calc (Qk : ℝ) / (2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) * S)
        ≤ (Qk : ℝ) / 1 := div_le_div_of_nonneg_left hQk_real_pos.le one_pos hden_ge1
      _ = (Qk : ℝ) := div_one _
      _ ≤ (q : ℝ) := hq_ge_Qk
  · let Pk : ℤ := pellNum (d : ℤ) u v k
    have hdecomp :
        (q_int : ℝ) =
          (Qk : ℝ) * (((c₀ + c₁ * u : ℤ) : ℝ) + ((c₁ * v : ℤ) : ℝ) * Real.sqrt (d : ℝ)) +
            ((c₁ * v : ℤ) : ℝ) * ((Pk : ℝ) - (Qk : ℝ) * Real.sqrt (d : ℝ)) := by
      dsimp [q_int, Qk, Qk1, Pk]
      rw [pellDen_succ]
      push_cast
      ring
    let m₁ : ℕ := (c₁ * v).natAbs
    have hc₁v_ne : c₁ * v ≠ 0 := mul_ne_zero hc₁ (by omega)
    have hm₁_pos : 1 ≤ m₁ := Int.natAbs_pos.mpr hc₁v_ne
    have hm₁_real_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁_pos
    have hm₁_cast : (m₁ : ℝ) = |((c₁ * v : ℤ) : ℝ)| := by
      dsimp [m₁]
      rw [← Int.cast_natCast, ← Int.cast_abs]
      exact_mod_cast Int.natCast_natAbs (c₁ * v)
    have hm₁_le : (m₁ : ℝ) ≤ (v : ℝ) * S := by
      rw [hm₁_cast, Int.cast_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (v : ℝ))]
      have hle_S : |(c₁ : ℝ)| ≤ S := by dsimp [S]; linarith [abs_nonneg (c₀ : ℝ)]
      calc |(c₁ : ℝ)| * (v : ℝ) = (v : ℝ) * |(c₁ : ℝ)| := mul_comm _ _
        _ ≤ (v : ℝ) * S := mul_le_mul_of_nonneg_left hle_S (by linarith)
    have hbad_m₁ := (isBadlyApproxReal_sqrt hd_sq).1 m₁ hm₁_pos
    have hform_ge_dist :
        nearestIntDist ((m₁ : ℝ) * Real.sqrt (d : ℝ)) ≤
          |((c₀ + c₁ * u : ℤ) : ℝ) + ((c₁ * v : ℤ) : ℝ) * Real.sqrt (d : ℝ)| := by
      by_cases hnonneg : 0 ≤ c₁ * v
      · have hcv : ((c₁ * v : ℤ) : ℝ) = (m₁ : ℝ) := by
          rw [hm₁_cast, abs_of_nonneg (by exact_mod_cast hnonneg)]
        rw [hcv]
        have heq :
            |((c₀ + c₁ * u : ℤ) : ℝ) + (m₁ : ℝ) * Real.sqrt (d : ℝ)| =
              |(m₁ : ℝ) * Real.sqrt (d : ℝ) - ((-(c₀ + c₁ * u) : ℤ) : ℝ)| := by
          push_cast; congr 1; ring
        rw [heq]
        exact nearestIntDist_le_abs_sub_int _ (-(c₀ + c₁ * u))
      · have hcv : ((c₁ * v : ℤ) : ℝ) = -(m₁ : ℝ) := by
          have hneg : ((c₁ * v : ℤ) : ℝ) < 0 := by exact_mod_cast (show c₁ * v < 0 by omega)
          rw [hm₁_cast, abs_of_neg hneg, neg_neg]
        rw [hcv]
        have heq :
            |((c₀ + c₁ * u : ℤ) : ℝ) + -(m₁ : ℝ) * Real.sqrt (d : ℝ)| =
              |(m₁ : ℝ) * Real.sqrt (d : ℝ) - ((c₀ + c₁ * u : ℤ) : ℝ)| := by
          rw [abs_sub_comm]; congr 1; ring
        rw [heq]
        exact nearestIntDist_le_abs_sub_int _ (c₀ + c₁ * u)
    have hmain_ge :
        (Qk : ℝ) / ((2 * Real.sqrt (d : ℝ) + 1) * (m₁ : ℝ)) ≤
          |(Qk : ℝ) * (((c₀ + c₁ * u : ℤ) : ℝ) + ((c₁ * v : ℤ) : ℝ) * Real.sqrt (d : ℝ))| := by
      rw [abs_mul, abs_of_pos hQk_real_pos]
      have h1 :
          1 / ((2 * Real.sqrt (d : ℝ) + 1) * (m₁ : ℝ)) ≤
            nearestIntDist ((m₁ : ℝ) * Real.sqrt (d : ℝ)) := by
        rw [div_le_iff₀ (mul_pos (by linarith) hm₁_real_pos)]
        have h2 : 1 ≤ (2 * Real.sqrt (d : ℝ) + 1) *
            ((m₁ : ℝ) * nearestIntDist ((m₁ : ℝ) * Real.sqrt (d : ℝ))) := by
          rwa [div_le_iff₀ (by linarith : 0 < 2 * Real.sqrt (d : ℝ) + 1), mul_comm] at hbad_m₁
        linarith [show nearestIntDist ((m₁ : ℝ) * Real.sqrt (d : ℝ)) *
            ((2 * Real.sqrt (d : ℝ) + 1) * (m₁ : ℝ)) =
          (2 * Real.sqrt (d : ℝ) + 1) *
            ((m₁ : ℝ) * nearestIntDist ((m₁ : ℝ) * Real.sqrt (d : ℝ))) by ring]
      calc (Qk : ℝ) / ((2 * Real.sqrt (d : ℝ) + 1) * (m₁ : ℝ))
          = (Qk : ℝ) * (1 / ((2 * Real.sqrt (d : ℝ) + 1) * (m₁ : ℝ))) := by ring
        _ ≤ (Qk : ℝ) * |((c₀ + c₁ * u : ℤ) : ℝ) + ((c₁ * v : ℤ) : ℝ) * Real.sqrt (d : ℝ)| :=
            mul_le_mul_of_nonneg_left (le_trans h1 hform_ge_dist) hQk_real_pos.le
    have hrem_le :
        |((c₁ * v : ℤ) : ℝ) * ((Pk : ℝ) - (Qk : ℝ) * Real.sqrt (d : ℝ))| ≤
          (m₁ : ℝ) / (2 * (Qk : ℝ)) := by
      rw [abs_mul, ← hm₁_cast]
      have hQP_real : (Qk : ℝ) ≤ (Pk : ℝ) := by
        exact_mod_cast pellDen_le_pellNum hd hu hv hunit hk
      have hsd_ge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ d by omega))
      have hQk_sd : (Qk : ℝ) ≤ (Qk : ℝ) * Real.sqrt (d : ℝ) := by
        calc (Qk : ℝ) = (Qk : ℝ) * 1 := (mul_one _).symm
          _ ≤ (Qk : ℝ) * Real.sqrt (d : ℝ) := mul_le_mul_of_nonneg_left hsd_ge1 hQk_real_pos.le
      have hsum_ge2 : 2 * (Qk : ℝ) ≤ (Pk : ℝ) + (Qk : ℝ) * Real.sqrt (d : ℝ) := by linarith
      have hsum_pos : 0 < (Pk : ℝ) + (Qk : ℝ) * Real.sqrt (d : ℝ) := by linarith
      have hnorm_abs : |(Pk : ℝ) ^ 2 - (d : ℝ) * (Qk : ℝ) ^ 2| = 1 := by
        have hsq_z : (Pk ^ 2 - (d : ℤ) * Qk ^ 2) ^ 2 = 1 := by
          dsimp [Pk, Qk]
          rw [pell_norm_pow, ← pow_mul, mul_comm k 2, pow_mul, hunit, one_pow]
        have hsq_r : ((Pk : ℝ) ^ 2 - (d : ℝ) * (Qk : ℝ) ^ 2) ^ 2 = 1 := by
          exact_mod_cast hsq_z
        have habs2 : |(Pk : ℝ) ^ 2 - (d : ℝ) * (Qk : ℝ) ^ 2| ^ 2 = 1 := by rwa [sq_abs]
        nlinarith [abs_nonneg ((Pk : ℝ) ^ 2 - (d : ℝ) * (Qk : ℝ) ^ 2)]
      have hsq_d : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
      have hprod1 :
          |(Pk : ℝ) - (Qk : ℝ) * Real.sqrt (d : ℝ)| *
            ((Pk : ℝ) + (Qk : ℝ) * Real.sqrt (d : ℝ)) = 1 := by
        have hfac :
            (Pk : ℝ) ^ 2 - (d : ℝ) * (Qk : ℝ) ^ 2 =
              ((Pk : ℝ) - (Qk : ℝ) * Real.sqrt (d : ℝ)) *
                ((Pk : ℝ) + (Qk : ℝ) * Real.sqrt (d : ℝ)) := by
          nth_rw 1 [← hsq_d]; ring
        calc |(Pk : ℝ) - (Qk : ℝ) * Real.sqrt (d : ℝ)| *
              ((Pk : ℝ) + (Qk : ℝ) * Real.sqrt (d : ℝ))
            = |(Pk : ℝ) - (Qk : ℝ) * Real.sqrt (d : ℝ)| *
                |(Pk : ℝ) + (Qk : ℝ) * Real.sqrt (d : ℝ)| := by rw [abs_of_pos hsum_pos]
          _ = |(Pk : ℝ) ^ 2 - (d : ℝ) * (Qk : ℝ) ^ 2| := by rw [hfac, abs_mul]
          _ = 1 := hnorm_abs
      have hpell_err :
          |(Pk : ℝ) - (Qk : ℝ) * Real.sqrt (d : ℝ)| ≤ 1 / (2 * (Qk : ℝ)) := by
        have heq :
            |(Pk : ℝ) - (Qk : ℝ) * Real.sqrt (d : ℝ)| =
              1 / ((Pk : ℝ) + (Qk : ℝ) * Real.sqrt (d : ℝ)) := by
          rw [eq_div_iff hsum_pos.ne']
          exact hprod1
        rw [heq]
        exact one_div_le_one_div_of_le (by linarith) hsum_ge2
      calc (m₁ : ℝ) * |(Pk : ℝ) - (Qk : ℝ) * Real.sqrt (d : ℝ)|
          ≤ (m₁ : ℝ) * (1 / (2 * (Qk : ℝ))) :=
            mul_le_mul_of_nonneg_left hpell_err hm₁_real_pos.le
        _ = (m₁ : ℝ) / (2 * (Qk : ℝ)) := by ring
    have herr_le_half :
        (m₁ : ℝ) / (2 * (Qk : ℝ)) ≤
          (Qk : ℝ) / (2 * (2 * Real.sqrt (d : ℝ) + 1) * (m₁ : ℝ)) := by
      rw [div_le_div_iff₀ (by linarith) (mul_pos (by linarith) hm₁_real_pos)]
      have hm₁_sq : (m₁ : ℝ) ^ 2 ≤ ((v : ℝ) * S) ^ 2 :=
        pow_le_pow_left₀ hm₁_real_pos.le hm₁_le 2
      have hQk_sq : (Qk : ℝ) ≤ (Qk : ℝ) ^ 2 := by
        calc (Qk : ℝ) = (Qk : ℝ) * 1 := (mul_one _).symm
          _ ≤ (Qk : ℝ) * (Qk : ℝ) := mul_le_mul_of_nonneg_left hQk_real_ge1 hQk_real_pos.le
          _ = (Qk : ℝ) ^ 2 := by ring
      calc (m₁ : ℝ) * (2 * (2 * Real.sqrt (d : ℝ) + 1) * (m₁ : ℝ))
          = 2 * ((2 * Real.sqrt (d : ℝ) + 1) * (m₁ : ℝ) ^ 2) := by ring
        _ ≤ 2 * ((2 * Real.sqrt (d : ℝ) + 1) * ((v : ℝ) * S) ^ 2) := by
            have := mul_le_mul_of_nonneg_left hm₁_sq (by linarith : 0 ≤ 2 * Real.sqrt (d : ℝ) + 1)
            linarith
        _ = 2 * ((2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) ^ 2 * S ^ 2) := by ring
        _ ≤ 2 * (Qk : ℝ) := mul_le_mul_of_nonneg_left hwin (by norm_num)
        _ ≤ 2 * (Qk : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hQk_sq (by norm_num)
        _ = (Qk : ℝ) * (2 * (Qk : ℝ)) := by ring
    have htri :
        |(Qk : ℝ) * (((c₀ + c₁ * u : ℤ) : ℝ) + ((c₁ * v : ℤ) : ℝ) * Real.sqrt (d : ℝ))| ≤
          |(q_int : ℝ)| +
            |((c₁ * v : ℤ) : ℝ) * ((Pk : ℝ) - (Qk : ℝ) * Real.sqrt (d : ℝ))| := by
      have hid :
          (Qk : ℝ) * (((c₀ + c₁ * u : ℤ) : ℝ) + ((c₁ * v : ℤ) : ℝ) * Real.sqrt (d : ℝ)) =
            (q_int : ℝ) +
              -(((c₁ * v : ℤ) : ℝ) * ((Pk : ℝ) - (Qk : ℝ) * Real.sqrt (d : ℝ))) := by
        linarith [hdecomp]
      calc |(Qk : ℝ) * (((c₀ + c₁ * u : ℤ) : ℝ) + ((c₁ * v : ℤ) : ℝ) * Real.sqrt (d : ℝ))|
          ≤ |(q_int : ℝ)| +
              |-(((c₁ * v : ℤ) : ℝ) * ((Pk : ℝ) - (Qk : ℝ) * Real.sqrt (d : ℝ)))| := by
            nth_rw 1 [hid]; exact abs_add_le _ _
        _ = |(q_int : ℝ)| +
              |((c₁ * v : ℤ) : ℝ) * ((Pk : ℝ) - (Qk : ℝ) * Real.sqrt (d : ℝ))| := by
            rw [abs_neg]
    have hq_ge_m₁ :
        (Qk : ℝ) / (2 * (2 * Real.sqrt (d : ℝ) + 1) * (m₁ : ℝ)) ≤ (q : ℝ) := by
      rw [hq_cast]
      have hhalf_sum :
          (Qk : ℝ) / ((2 * Real.sqrt (d : ℝ) + 1) * (m₁ : ℝ)) =
            2 * ((Qk : ℝ) / (2 * (2 * Real.sqrt (d : ℝ) + 1) * (m₁ : ℝ))) := by
        have hne1 : 2 * Real.sqrt (d : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hm₁_real_pos.ne', hne1]
      linarith
    have hden_pos : 0 < 2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) * S :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hq_ge_S :
        (Qk : ℝ) / (2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) * S) ≤ (q : ℝ) := by
      refine le_trans ?_ hq_ge_m₁
      apply div_le_div_of_nonneg_left hQk_real_pos.le (mul_pos (by linarith) hm₁_real_pos)
      calc 2 * (2 * Real.sqrt (d : ℝ) + 1) * (m₁ : ℝ)
          ≤ 2 * (2 * Real.sqrt (d : ℝ) + 1) * ((v : ℝ) * S) :=
            mul_le_mul_of_nonneg_left hm₁_le (by linarith)
        _ = 2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) * S := by ring
    have hq1 : 1 ≤ q := by
      by_contra hq0
      have h0 : q = 0 := by omega
      have hpos_lhs : 0 < (Qk : ℝ) / (2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) * S) :=
        div_pos hQk_real_pos hden_pos
      rw [h0, Nat.cast_zero] at hq_ge_S
      linarith
    exact ⟨hq1, hq_ge_S⟩

/-! ## Section 2: 2D Dirichlet Box Principle and Rank-2 Window Theorems -/

/-- **Two-Form Dirichlet Pigeonhole Theorem**:
For any `θ₀, θ₁ ∈ ℝ` and integer cutoff `M ≥ 1`, there exist `(c₀, c₁) ∈ ℤ² \ {(0, 0)}` with
`|c₀| ≤ M` and `|c₁| ≤ M` such that `‖c₀ θ₀ + c₁ θ₁‖ ≤ 1 / M²`. -/
theorem exists_two_form_dirichlet (θ₀ θ₁ : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    ∃ c₀ c₁ : ℤ,
      (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
      |c₀| ≤ (M : ℤ) ∧
      |c₁| ≤ (M : ℤ) ∧
      nearestIntDist ((c₀ : ℝ) * θ₀ + (c₁ : ℝ) * θ₁) ≤ 1 / ((M : ℝ) ^ 2) := by
  have hM2_pos : 0 < M ^ 2 := pow_pos (by omega) 2
  have hM2_real_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by exact_mod_cast hM2_pos
  let val : Fin (M + 1) × Fin (M + 1) → ℝ := fun p =>
    (p.1.1 : ℝ) * θ₀ + (p.2.1 : ℝ) * θ₁
  let bucket : Fin (M + 1) × Fin (M + 1) → Fin (M ^ 2) := fun p =>
    ⟨⌊((M : ℝ) ^ 2) * Int.fract (val p)⌋₊, by
      have hnn : 0 ≤ ((M : ℝ) ^ 2) * Int.fract (val p) :=
        mul_nonneg hM2_real_pos.le (Int.fract_nonneg _)
      rw [Nat.floor_lt hnn]
      calc ((M : ℝ) ^ 2) * Int.fract (val p)
          < ((M : ℝ) ^ 2) * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one _) hM2_real_pos
        _ = ((M ^ 2 : ℕ) : ℝ) := by push_cast; ring⟩
  have hcard : Fintype.card (Fin (M ^ 2)) < Fintype.card (Fin (M + 1) × Fin (M + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  obtain ⟨p, q, hpq_ne, hbucket_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  let c₀ : ℤ := (p.1.1 : ℤ) - (q.1.1 : ℤ)
  let c₁ : ℤ := (p.2.1 : ℤ) - (q.2.1 : ℤ)
  have hnz : c₀ ≠ 0 ∨ c₁ ≠ 0 := by
    by_contra hboth
    rcases not_or.mp hboth with ⟨h0, h1⟩
    have hp1 : p.1 = q.1 := Fin.ext (by omega)
    have hp2 : p.2 = q.2 := Fin.ext (by omega)
    exact hpq_ne (Prod.ext hp1 hp2)
  have hc₀_le : |c₀| ≤ (M : ℤ) := by
    have hp1 := p.1.2; have hq1 := q.1.2
    rw [abs_le]; dsimp [c₀]; constructor <;> omega
  have hc₁_le : |c₁| ≤ (M : ℤ) := by
    have hp2 := p.2.2; have hq2 := q.2.2
    rw [abs_le]; dsimp [c₁]; constructor <;> omega
  refine ⟨c₀, c₁, hnz, hc₀_le, hc₁_le, ?_⟩
  let b : ℕ := (bucket p).1
  have hb_eq_p : b = ⌊((M : ℝ) ^ 2) * Int.fract (val p)⌋₊ := rfl
  have hb_eq_q : b = ⌊((M : ℝ) ^ 2) * Int.fract (val q)⌋₊ := by
    dsimp [b]; rw [hbucket_eq]
  have hp_lo : (b : ℝ) ≤ ((M : ℝ) ^ 2) * Int.fract (val p) := by
    rw [hb_eq_p]
    exact Nat.floor_le (mul_nonneg hM2_real_pos.le (Int.fract_nonneg _))
  have hp_hi : ((M : ℝ) ^ 2) * Int.fract (val p) < (b : ℝ) + 1 := by
    rw [hb_eq_p]
    exact Nat.lt_floor_add_one _
  have hq_lo : (b : ℝ) ≤ ((M : ℝ) ^ 2) * Int.fract (val q) := by
    rw [hb_eq_q]
    exact Nat.floor_le (mul_nonneg hM2_real_pos.le (Int.fract_nonneg _))
  have hq_hi : ((M : ℝ) ^ 2) * Int.fract (val q) < (b : ℝ) + 1 := by
    rw [hb_eq_q]
    exact Nat.lt_floor_add_one _
  have hfract_diff :
      |Int.fract (val p) - Int.fract (val q)| ≤ 1 / ((M : ℝ) ^ 2) := by
    have hmul_le1 : |Int.fract (val p) - Int.fract (val q)| * ((M : ℝ) ^ 2) ≤ 1 := by
      rw [← abs_of_pos hM2_real_pos, ← abs_mul, abs_le]
      constructor <;> linarith
    rwa [le_div_iff₀ hM2_real_pos]
  have hval_diff :
      (c₀ : ℝ) * θ₀ + (c₁ : ℝ) * θ₁ =
        (Int.fract (val p) - Int.fract (val q)) +
          ((⌊val p⌋ - ⌊val q⌋ : ℤ) : ℝ) := by
    have hfp : Int.fract (val p) + (⌊val p⌋ : ℝ) = val p := Int.fract_add_floor (val p)
    have hfq : Int.fract (val q) + (⌊val q⌋ : ℝ) = val q := Int.fract_add_floor (val q)
    have hlin : (c₀ : ℝ) * θ₀ + (c₁ : ℝ) * θ₁ = val p - val q := by
      dsimp [c₀, c₁, val]; push_cast; ring
    push_cast
    linarith
  calc nearestIntDist ((c₀ : ℝ) * θ₀ + (c₁ : ℝ) * θ₁)
      ≤ |((c₀ : ℝ) * θ₀ + (c₁ : ℝ) * θ₁) - ((⌊val p⌋ - ⌊val q⌋ : ℤ) : ℝ)| :=
        nearestIntDist_le_abs_sub_int _ (⌊val p⌋ - ⌊val q⌋)
    _ = |Int.fract (val p) - Int.fract (val q)| := by
        rw [hval_diff]; congr 1; ring
    _ ≤ 1 / ((M : ℝ) ^ 2) := hfract_diff

/-- **Unconditional `O(1)` simultaneous bound inside the Rank-2 Pell Window**:
For every non-square `d ≥ 2` with Pell unit `(u, v)` (`u, v ≥ 1`, `(u² - d v²)² = 1`), every
`β ∈ ℝ`, every height cutoff `M ≥ 1`, and every denominator floor `N : ℕ`, there exist `k ≥ 1`
and `(c₀, c₁) ∈ ℤ² \ {(0, 0)}` (`|c₀|, |c₁| ≤ M`) such that
`q = (c₀ Q_k + c₁ Q_{k+1}).natAbs` satisfies `N ≤ q`, `1 ≤ q`, and
`q · ‖q √d‖ · ‖q β‖ ≤ 4 (2 u + 1) / (√d + 1)`. -/
theorem pellToral_rank2_window_uniform_bounded
    {d : ℕ} (hd : 2 ≤ d) (hd_sq : ¬ IsSquare d)
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hunit : (u ^ 2 - (d : ℤ) * v ^ 2) ^ 2 = 1)
    (β : ℝ) {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ∃ (k : ℕ) (c₀ c₁ : ℤ),
      1 ≤ k ∧
      (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
      |c₀| ≤ (M : ℤ) ∧
      |c₁| ≤ (M : ℤ) ∧
      let q := (c₀ * pellDen (d : ℤ) u v k + c₁ * pellDen (d : ℤ) u v (k + 1)).natAbs
      N ≤ q ∧ 1 ≤ q ∧
        (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ)) *
          nearestIntDist ((q : ℝ) * β) ≤
          (4 * (2 * (u : ℝ) + 1)) / (Real.sqrt (d : ℝ) + 1) := by
  let B_real : ℝ :=
    max ((2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) ^ 2 * (2 * (M : ℝ)) ^ 2)
      ((N : ℝ) * (2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) * (2 * (M : ℝ))))
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt B_real
  let k : ℕ := max k₀ 1
  have hk1 : 1 ≤ k := le_max_right k₀ 1
  have hB_le_Qk : B_real ≤ (pellDen (d : ℤ) u v k : ℝ) := by
    have hk_ge : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left k₀ 1
    have hQ_ge : (k : ℝ) ≤ (pellDen (d : ℤ) u v k : ℝ) := by
      exact_mod_cast (pellNum_pos_and_pellDen_ge (by omega : (1 : ℤ) ≤ (d : ℤ)) hu hv k).2
    linarith
  obtain ⟨c₀, c₁, hnz, hc₀_le, hc₁_le, hdir⟩ :=
    exists_two_form_dirichlet ((pellDen (d : ℤ) u v k : ℝ) * β)
      ((pellDen (d : ℤ) u v (k + 1) : ℝ) * β) hM
  let S : ℝ := |(c₀ : ℝ)| + |(c₁ : ℝ)|
  have hS_le : S ≤ 2 * (M : ℝ) := by
    have h0 : |(c₀ : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hc₀_le
    have h1 : |(c₁ : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hc₁_le
    dsimp [S]; linarith
  have hS_pos : 0 < S := by
    dsimp [S]
    rcases hnz with h0 | h1
    · have : (1 : ℝ) ≤ |(c₀ : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      linarith [abs_nonneg (c₁ : ℝ)]
    · have : (1 : ℝ) ≤ |(c₁ : ℝ)| := by exact_mod_cast Int.one_le_abs h1
      linarith [abs_nonneg (c₀ : ℝ)]
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hsd_nonneg : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have hwin :
      (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) ^ 2 * S ^ 2 ≤ (pellDen (d : ℤ) u v k : ℝ) := by
    have hS2 : S ^ 2 ≤ (2 * (M : ℝ)) ^ 2 := pow_le_pow_left₀ hS_pos.le hS_le 2
    have h1 : (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) ^ 2 * S ^ 2 ≤ B_real := by
      refine le_trans ?_ (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left hS2 (by positivity)
    linarith
  have hprod_sd := pellWindow_upper_bound hd hu hv hunit hk1 c₀ c₁
  rcases pellWindow_lower_bound hd hd_sq hu hv hunit hk1 hnz hwin with ⟨hq1, hq_ge_div⟩
  let q : ℕ := (c₀ * pellDen (d : ℤ) u v k + c₁ * pellDen (d : ℤ) u v (k + 1)).natAbs
  have hqN : N ≤ q := by
    have hN_real : (N : ℝ) ≤ (q : ℝ) := by
      have hden_le :
          2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) * S ≤
            2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) * (2 * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hS_le (by positivity)
      have hN_mul_le :
          (N : ℝ) * (2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) * S) ≤
            (pellDen (d : ℤ) u v k : ℝ) := by
        calc (N : ℝ) * (2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) * S)
            ≤ (N : ℝ) * (2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) * (2 * (M : ℝ))) :=
              mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg N)
          _ ≤ B_real := le_max_right _ _
          _ ≤ (pellDen (d : ℤ) u v k : ℝ) := hB_le_Qk
      have hN_le_div :
          (N : ℝ) ≤ (pellDen (d : ℤ) u v k : ℝ) /
            (2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) * S) :=
        (le_div_iff₀ (by positivity)).mpr hN_mul_le
      exact le_trans hN_le_div hq_ge_div
    exact_mod_cast hN_real
  refine ⟨k, c₀, c₁, hk1, hnz, hc₀_le, hc₁_le, hqN, hq1, ?_⟩
  have hq_beta : nearestIntDist ((q : ℝ) * β) ≤ 1 / ((M : ℝ) ^ 2) := by
    dsimp [q]
    rw [nearestIntDist_natAbs_mul]
    have hlin :
        ((c₀ * pellDen (d : ℤ) u v k + c₁ * pellDen (d : ℤ) u v (k + 1) : ℤ) : ℝ) * β =
          (c₀ : ℝ) * ((pellDen (d : ℤ) u v k : ℝ) * β) +
            (c₁ : ℝ) * ((pellDen (d : ℤ) u v (k + 1) : ℝ) * β) := by
      push_cast; ring
    rw [hlin]
    exact hdir
  have hu_real : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hS2_le : S ^ 2 ≤ 4 * (M : ℝ) ^ 2 := by
    calc S ^ 2 ≤ (2 * (M : ℝ)) ^ 2 := pow_le_pow_left₀ hS_pos.le hS_le 2
      _ = 4 * (M : ℝ) ^ 2 := by ring
  calc (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ)) * nearestIntDist ((q : ℝ) * β)
      ≤ (((2 * (u : ℝ) + 1) / (Real.sqrt (d : ℝ) + 1)) * S ^ 2) * (1 / ((M : ℝ) ^ 2)) :=
        mul_le_mul hprod_sd hq_beta (nearestIntDist_nonneg _) (by positivity)
    _ ≤ (((2 * (u : ℝ) + 1) / (Real.sqrt (d : ℝ) + 1)) * (4 * (M : ℝ) ^ 2)) *
          (1 / ((M : ℝ) ^ 2)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hS2_le (by positivity)
    _ = (4 * (2 * (u : ℝ) + 1)) / (Real.sqrt (d : ℝ) + 1) := by
        have hsd1_ne : Real.sqrt (d : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hsd1_ne, hM_pos.ne']

/-- **Singular Toral Covector Decay Criterion for `LittlewoodPair (Real.sqrt d) β`**:
If the hyperbolic toral orbit `w_k = (pellToralMap u (u² - d v²))^[k] (0, v β)` admits nonzero
integer covectors `(c₀, c₁)` in the sub-root window `B · (|c₀| + |c₁|)² ≤ Q_k` along which
`(|c₀| + |c₁|)² · ‖c₀ w_{k,1} + c₁ w_{k,2}‖ → 0` (any `o(1)` gain beyond the 2D Dirichlet bound),
then `LittlewoodPair (Real.sqrt d) β` holds unconditionally. -/
theorem littlewoodPair_sqrt_of_pellToral_singular_decay
    {d : ℕ} (hd : 2 ≤ d) (hd_sq : ¬ IsSquare d)
    {u v : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hunit : (u ^ 2 - (d : ℤ) * v ^ 2) ^ 2 = 1)
    {β : ℝ}
    (hdecay : ∀ (B : ℤ), 1 ≤ B → ∀ (δ : ℝ), 0 < δ → ∃ (k : ℕ) (c₀ c₁ : ℤ),
      1 ≤ k ∧
      (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
      B * (|c₀| + |c₁|) ^ 2 ≤ pellDen (d : ℤ) u v k ∧
      (|(c₀ : ℝ)| + |(c₁ : ℝ)|) ^ 2 *
        nearestIntDist
          ((c₀ : ℝ) * ((pellToralMap u (u ^ 2 - (d : ℤ) * v ^ 2))^[k] (0, (v : ℝ) * β)).1 +
            (c₁ : ℝ) * ((pellToralMap u (u ^ 2 - (d : ℤ) * v ^ 2))^[k] (0, (v : ℝ) * β)).2) < δ) :
    LittlewoodPair (Real.sqrt (d : ℝ)) β := by
  intro ε hε N
  have hsd_nonneg : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have hu_real : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hv_real : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  let B_real : ℝ :=
    max ((2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) ^ 2)
      ((max (N : ℝ) 1) * (2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ)))
  obtain ⟨B_nat, hB_nat⟩ := exists_nat_gt B_real
  let B : ℤ := max (B_nat : ℤ) 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
  have hB_ge_real : B_real ≤ (B : ℝ) := by
    have h1z : (B_nat : ℤ) ≤ B := le_max_left (B_nat : ℤ) 1
    have h1r : ((B_nat : ℤ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast h1z
    rw [Int.cast_natCast] at h1r
    linarith
  let K_factor : ℝ := (2 * (u : ℝ) + 1) / (Real.sqrt (d : ℝ) + 1)
  have hK_pos : 0 < K_factor := div_pos (by linarith) (by linarith)
  rcases hdecay B hB1 (ε / K_factor) (div_pos hε hK_pos) with
    ⟨k, c₀, c₁, hk1, hnz, hB_win, hlt_δ⟩
  let S_int : ℤ := |c₀| + |c₁|
  have hS_int1 : 1 ≤ S_int := by
    dsimp [S_int]
    rcases hnz with h0 | h1
    · have := Int.one_le_abs h0; have := abs_nonneg c₁; omega
    · have := Int.one_le_abs h1; have := abs_nonneg c₀; omega
  let S : ℝ := |(c₀ : ℝ)| + |(c₁ : ℝ)|
  have hS_eq : S = (S_int : ℝ) := by
    dsimp [S, S_int]; push_cast; rfl
  have hS_ge1 : (1 : ℝ) ≤ S := by rw [hS_eq]; exact_mod_cast hS_int1
  have hB_win_real : (B : ℝ) * S ^ 2 ≤ (pellDen (d : ℤ) u v k : ℝ) := by
    rw [hS_eq]; exact_mod_cast hB_win
  have hwin1 :
      (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) ^ 2 * S ^ 2 ≤ (pellDen (d : ℤ) u v k : ℝ) := by
    have h1 : (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) ^ 2 ≤ (B : ℝ) :=
      le_trans (le_max_left _ _) hB_ge_real
    calc (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) ^ 2 * S ^ 2
        ≤ (B : ℝ) * S ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg S)
      _ ≤ (pellDen (d : ℤ) u v k : ℝ) := hB_win_real
  have hprod_sd := pellWindow_upper_bound hd hu hv hunit hk1 c₀ c₁
  rcases pellWindow_lower_bound hd hd_sq hu hv hunit hk1 hnz hwin1 with ⟨hq1, hq_ge_div⟩
  let q : ℕ := (c₀ * pellDen (d : ℤ) u v k + c₁ * pellDen (d : ℤ) u v (k + 1)).natAbs
  have hqN : N ≤ q := by
    have hN_real : (N : ℝ) ≤ (q : ℝ) := by
      have hB2 : (max (N : ℝ) 1) * (2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ)) ≤ (B : ℝ) :=
        le_trans (le_max_right _ _) hB_ge_real
      have hS_le_S2 : S ≤ S ^ 2 := by
        calc S = S * 1 := (mul_one S).symm
          _ ≤ S * S := mul_le_mul_of_nonneg_left hS_ge1 (by linarith)
          _ = S ^ 2 := by ring
      have hN_mul :
          (N : ℝ) * (2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) * S) ≤
            (pellDen (d : ℤ) u v k : ℝ) := by
        calc (N : ℝ) * (2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) * S)
            ≤ (max (N : ℝ) 1) * (2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) * S) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ = ((max (N : ℝ) 1) * (2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ))) * S := by ring
          _ ≤ (B : ℝ) * S := mul_le_mul_of_nonneg_right hB2 (by linarith)
          _ ≤ (B : ℝ) * S ^ 2 := mul_le_mul_of_nonneg_left hS_le_S2 hB_pos.le
          _ ≤ (pellDen (d : ℤ) u v k : ℝ) := hB_win_real
      have hN_le_div :
          (N : ℝ) ≤ (pellDen (d : ℤ) u v k : ℝ) /
            (2 * (2 * Real.sqrt (d : ℝ) + 1) * (v : ℝ) * S) :=
        (le_div_iff₀ (by positivity)).mpr hN_mul
      exact le_trans hN_le_div hq_ge_div
    exact_mod_cast hN_real
  refine ⟨q, hqN, hq1, ?_⟩
  rw [pellToralMap_iter (d : ℤ) u v β k] at hlt_δ
  have hq_beta_eq :
      nearestIntDist ((q : ℝ) * β) =
        nearestIntDist
          ((c₀ : ℝ) * ((pellDen (d : ℤ) u v k : ℝ) * β) +
            (c₁ : ℝ) * ((pellDen (d : ℤ) u v (k + 1) : ℝ) * β)) := by
    dsimp [q]
    rw [nearestIntDist_natAbs_mul]
    congr 1
    push_cast
    ring
  calc (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt (d : ℝ)) * nearestIntDist ((q : ℝ) * β)
      ≤ (K_factor * S ^ 2) * nearestIntDist ((q : ℝ) * β) :=
        mul_le_mul_of_nonneg_right hprod_sd (nearestIntDist_nonneg _)
    _ = K_factor * (S ^ 2 *
          nearestIntDist
            ((c₀ : ℝ) * ((pellDen (d : ℤ) u v k : ℝ) * β) +
              (c₁ : ℝ) * ((pellDen (d : ℤ) u v (k + 1) : ℝ) * β))) := by
        rw [hq_beta_eq]; ring
    _ < K_factor * (ε / K_factor) := mul_lt_mul_of_pos_left hlt_δ hK_pos
    _ = ε := mul_div_cancel₀ ε hK_pos.ne'

/-- **Specialization to `(√2, √3)` (`d = 2, u = 1, v = 1`, cat map `(x, y) ↦ (y, 2 y + x)`)**:
Any `o(1)` improvement over the 2D Dirichlet threshold on `‖c₀ (Q_k √3) + c₁ (Q_{k+1} √3)‖` in
the sub-root window `B · (|c₀| + |c₁|)² ≤ Q_k` establishes
`LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)` unconditionally. -/
theorem littlewoodPair_sqrt2_sqrt3_of_catMap_singular_decay
    (hdecay : ∀ (B : ℤ), 1 ≤ B → ∀ (δ : ℝ), 0 < δ → ∃ (k : ℕ) (c₀ c₁ : ℤ),
      1 ≤ k ∧
      (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
      B * (|c₀| + |c₁|) ^ 2 ≤ pellDen 2 1 1 k ∧
      (|(c₀ : ℝ)| + |(c₁ : ℝ)|) ^ 2 *
        nearestIntDist
          ((c₀ : ℝ) * ((pellToralMap 1 (-1))^[k] (0, Real.sqrt 3)).1 +
            (c₁ : ℝ) * ((pellToralMap 1 (-1))^[k] (0, Real.sqrt 3)).2) < δ) :
    LittlewoodPair (Real.sqrt 2) (Real.sqrt 3) := by
  have hunit : ((1 : ℤ) ^ 2 - ((2 : ℕ) : ℤ) * (1 : ℤ) ^ 2) ^ 2 = 1 := by norm_num
  have heps : (1 : ℤ) ^ 2 - ((2 : ℕ) : ℤ) * (1 : ℤ) ^ 2 = -1 := by norm_num
  have hdecay' : ∀ (B : ℤ), 1 ≤ B → ∀ (δ : ℝ), 0 < δ → ∃ (k : ℕ) (c₀ c₁ : ℤ),
      1 ≤ k ∧
      (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
      B * (|c₀| + |c₁|) ^ 2 ≤ pellDen ((2 : ℕ) : ℤ) 1 1 k ∧
      (|(c₀ : ℝ)| + |(c₁ : ℝ)|) ^ 2 *
        nearestIntDist
          ((c₀ : ℝ) *
              ((pellToralMap 1 ((1 : ℤ) ^ 2 - ((2 : ℕ) : ℤ) * (1 : ℤ) ^ 2))^[k]
                (0, ((1 : ℤ) : ℝ) * Real.sqrt 3)).1 +
            (c₁ : ℝ) *
              ((pellToralMap 1 ((1 : ℤ) ^ 2 - ((2 : ℕ) : ℤ) * (1 : ℤ) ^ 2))^[k]
                (0, ((1 : ℤ) : ℝ) * Real.sqrt 3)).2) < δ := by
    simpa [heps] using hdecay
  simpa using littlewoodPair_sqrt_of_pellToral_singular_decay (le_rfl : 2 ≤ 2) not_isSquare_two
    le_rfl le_rfl hunit hdecay'

end TruthMines.LittlewoodConjecture
