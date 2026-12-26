module

public import TruthMines.Results.ArbitraryNormCubicKreiss.Defs
public import TruthMines.Results.ArbitraryNormCubicKreiss.SecondPower


/-!
# Pure-Analytic Large-`u` Cubic Kreiss Bound (`u ≥ 28`, all `k ≥ 3`)

Proves `‖A ^ k‖ ≤ (27 / 4) * K` unconditionally for every `K`-Kreiss-bounded (`1 ≤ K`) operator `A`
on any complex Banach space `E` annihilated by `(A - a • 1) * (A - b • 1) * (A - c • 1) = 0` with
`a = (ρ : ℂ)`, `0 < ρ < 1`, `‖b‖ ≤ ρ`, `‖c‖ ≤ ρ`, `‖a - b‖ ≤ ‖a - c‖`, `3 ≤ k`, and
`28 ≤ (k : ℝ) * (1 - ρ) / ρ`, using zero branch-and-bound certificates, zero square roots, and
zero transcendental functions.

## Regime Decomposition (`norm_pow_le_of_large_u`)

- **Newton / degree-6 binomial regime (`k ≤ 200` or `u ≥ (15 / 100) * k`)**: when `k ≤ 200` (so
  `1 - ρ ≥ 28 / (200 + 28)`) or `1 - ρ ≥ 3 / 23` (`u / k ≥ 0.15`), `ρ ^ k = (1 + u / k) ^ (-k)`
  bounded via `binom6_le_one_add_pow` decays fast enough to absorb the polynomial `O(k ^ 2)`
  divided-difference bound on symmetric probes around `a = ρ` (`norm_pow_le_of_newton_regimes`).
- **Cluster-adapted reflection regime (`k ≥ 200` and `28 ≤ u < (15 / 100) * k`, so `1 - ρ` is
  small)**: splits by root-cluster geometry at radii `4 * (1 - ρ)` and `2 * (1 - ρ)` so radial /
  reflection probes `reflProbe ρ x` placed at gap `~ (1 - ρ)` outside the unit disk maintain
  `≥ (1 - ρ)` chord separation across distinct clusters (`Case 1`: `‖a - c‖ ≤ 4 * (1 - ρ)`, all
  three roots clustered near `a`; `Cases 2–3`: `‖a - c‖ > 4 * (1 - ρ)` with one `2 * (1 - ρ)` pair
  `(a, b)` or `(b, c)`; `Case 4`: all pairwise distances `> 2 * (1 - ρ)`, yielding `(27 / 20) * K`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open TruthMines.Core.OperatorTheory.Kreiss

namespace TruthMines.Results.ArbitraryNormCubicKreiss

section BinomialBounds

/-- Degree-`6` binomial polynomial `∑_{j=0}^6 C(m, j) x^j`. -/
def binom6 (m : ℕ) (x : ℝ) : ℝ :=
  1 + (Nat.choose m 1 : ℝ) * x + (Nat.choose m 2 : ℝ) * x ^ 2 +
    (Nat.choose m 3 : ℝ) * x ^ 3 + (Nat.choose m 4 : ℝ) * x ^ 4 +
    (Nat.choose m 5 : ℝ) * x ^ 5 + (Nat.choose m 6 : ℝ) * x ^ 6

/-- Degree-`6` binomial lower bound `binom6 m x ≤ (1 + x) ^ m` for all `x ≥ 0` and `m : ℕ`. -/
theorem binom6_le_one_add_pow {x : ℝ} (hx : 0 ≤ x) :
    ∀ m : ℕ, binom6 m x ≤ (1 + x) ^ m
  | 0 => by simp [binom6]
  | m + 1 => by
    have ih := binom6_le_one_add_pow hx m
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + x)
    have hstep : binom6 (m + 1) x + (Nat.choose m 6 : ℝ) * x ^ 7 = binom6 m x * (1 + x) := by
      unfold binom6
      simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.cast_add, Nat.cast_one]
      ring
    have hrem : 0 ≤ (Nat.choose m 6 : ℝ) * x ^ 7 := by positivity
    calc binom6 (m + 1) x ≤ binom6 m x * (1 + x) := by linarith
      _ ≤ (1 + x) ^ m * (1 + x) := hmul
      _ = (1 + x) ^ (m + 1) := by rw [pow_succ]

/-- Single degree-`6` monomial lower bound `C(m, 6) * x ^ 6 ≤ (1 + x) ^ m` for `x ≥ 0`. -/
theorem mono6_le_one_add_pow {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (Nat.choose m 6 : ℝ) * x ^ 6 ≤ (1 + x) ^ m := by
  have hb := binom6_le_one_add_pow hx m
  unfold binom6 at hb
  have h0 : 0 ≤ 1 + (Nat.choose m 1 : ℝ) * x + (Nat.choose m 2 : ℝ) * x ^ 2 +
      (Nat.choose m 3 : ℝ) * x ^ 3 + (Nat.choose m 4 : ℝ) * x ^ 4 +
      (Nat.choose m 5 : ℝ) * x ^ 5 := by positivity
  linarith

private theorem choose_one_cast (m : ℕ) : (Nat.choose m 1 : ℝ) = (m : ℝ) := by
  simp

private theorem choose_two_cast : ∀ m : ℕ, 1 ≤ m →
    2 * (Nat.choose m 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1)
  | 0, h => by omega
  | 1, _ => by norm_num
  | m + 2, _ => by
    have ih := choose_two_cast (m + 1) (by omega)
    rw [show Nat.choose (m + 2) 2 = Nat.choose (m + 1) 1 + Nat.choose (m + 1) 2 from
      Nat.choose_succ_succ (m + 1) 1]
    push_cast [choose_one_cast] at ih ⊢
    linarith

private theorem choose_three_cast : ∀ m : ℕ, 2 ≤ m →
    6 * (Nat.choose m 3 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by norm_num
  | m + 3, _ => by
    have ih := choose_three_cast (m + 2) (by omega)
    have h2 := choose_two_cast (m + 2) (by omega)
    rw [show Nat.choose (m + 3) 3 = Nat.choose (m + 2) 2 + Nat.choose (m + 2) 3 from
      Nat.choose_succ_succ (m + 2) 2]
    push_cast at ih h2 ⊢
    linarith

private theorem choose_four_cast : ∀ m : ℕ, 3 ≤ m →
    24 * (Nat.choose m 4 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by norm_num
  | m + 4, _ => by
    have ih := choose_four_cast (m + 3) (by omega)
    have h3 := choose_three_cast (m + 3) (by omega)
    rw [show Nat.choose (m + 4) 4 = Nat.choose (m + 3) 3 + Nat.choose (m + 3) 4 from
      Nat.choose_succ_succ (m + 3) 3]
    push_cast at ih h3 ⊢
    linarith

private theorem choose_five_cast : ∀ m : ℕ, 4 ≤ m →
    120 * (Nat.choose m 5 : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * ((m : ℝ) - 4)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by norm_num
  | m + 5, _ => by
    have ih := choose_five_cast (m + 4) (by omega)
    have h4 := choose_four_cast (m + 4) (by omega)
    rw [show Nat.choose (m + 5) 5 = Nat.choose (m + 4) 4 + Nat.choose (m + 4) 5 from
      Nat.choose_succ_succ (m + 4) 4]
    push_cast at ih h4 ⊢
    linarith

theorem choose_six_cast : ∀ m : ℕ, 5 ≤ m →
    720 * (Nat.choose m 6 : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * ((m : ℝ) - 4) * ((m : ℝ) - 5)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by norm_num
  | m + 6, _ => by
    have ih := choose_six_cast (m + 5) (by omega)
    have h5 := choose_five_cast (m + 5) (by omega)
    rw [show Nat.choose (m + 6) 6 = Nat.choose (m + 5) 5 + Nat.choose (m + 5) 6 from
      Nat.choose_succ_succ (m + 5) 5]
    push_cast at ih h5 ⊢
    linarith

/-- For `200 ≤ k` and `k - 2 ≤ m`, `(Nat.choose m 6 : ℝ) / (k : ℝ) ^ 6 ≥ 1 / 900`. -/
private theorem choose_six_ge_pow_div_900 {k m : ℕ} (hk : 200 ≤ k) (hm : k - 2 ≤ m) :
    (k : ℝ) ^ 6 / 900 ≤ (Nat.choose m 6 : ℝ) := by
  have hmono : Nat.choose (k - 2) 6 ≤ Nat.choose m 6 := Nat.choose_le_choose 6 hm
  have hle_r : (Nat.choose (k - 2) 6 : ℝ) ≤ (Nat.choose m 6 : ℝ) := by exact_mod_cast hmono
  have hm5 : 5 ≤ k - 2 := by omega
  have hc6 := choose_six_cast (k - 2) hm5
  have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
  rw [hk2] at hc6
  have hk_r : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have f0 : (193 / 200 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 7 := by linarith
  have f1 : (193 / 200 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 2 := by linarith
  have f2 : (193 / 200 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 3 := by linarith
  have f3 : (193 / 200 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 4 := by linarith
  have f4 : (193 / 200 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 5 := by linarith
  have f5 : (193 / 200 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 6 := by linarith
  have hnn : (0 : ℝ) ≤ (193 / 200 : ℝ) * (k : ℝ) := by positivity
  have p2 : ((193 / 200 : ℝ) * (k : ℝ)) ^ 2 ≤ ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
    rw [sq]; exact mul_le_mul f1 f2 hnn (by linarith)
  have p3 : ((193 / 200 : ℝ) * (k : ℝ)) ^ 3 ≤
      ((k : ℝ) - 2) * ((k : ℝ) - 3) * ((k : ℝ) - 4) := by
    rw [pow_succ]; exact mul_le_mul p2 f3 hnn ((pow_nonneg hnn 2).trans p2)
  have p4 : ((193 / 200 : ℝ) * (k : ℝ)) ^ 4 ≤
      ((k : ℝ) - 2) * ((k : ℝ) - 3) * ((k : ℝ) - 4) * ((k : ℝ) - 5) := by
    rw [pow_succ]; exact mul_le_mul p3 f4 hnn ((pow_nonneg hnn 3).trans p3)
  have p5 : ((193 / 200 : ℝ) * (k : ℝ)) ^ 5 ≤
      ((k : ℝ) - 2) * ((k : ℝ) - 3) * ((k : ℝ) - 4) * ((k : ℝ) - 5) * ((k : ℝ) - 6) := by
    rw [pow_succ]; exact mul_le_mul p4 f5 hnn ((pow_nonneg hnn 4).trans p4)
  have p6 : ((193 / 200 : ℝ) * (k : ℝ)) ^ 6 ≤
      ((k : ℝ) - 2) * ((k : ℝ) - 3) * ((k : ℝ) - 4) * ((k : ℝ) - 5) * ((k : ℝ) - 6) *
        ((k : ℝ) - 7) := by
    rw [pow_succ]; exact mul_le_mul p5 f0 hnn ((pow_nonneg hnn 5).trans p5)
  have hrew : ((k : ℝ) - 2) * ((k : ℝ) - 2 - 1) * ((k : ℝ) - 2 - 2) *
      ((k : ℝ) - 2 - 3) * ((k : ℝ) - 2 - 4) * ((k : ℝ) - 2 - 5) =
      ((k : ℝ) - 2) * ((k : ℝ) - 3) * ((k : ℝ) - 4) * ((k : ℝ) - 5) *
        ((k : ℝ) - 6) * ((k : ℝ) - 7) := by ring
  rw [hrew] at hc6
  have hconst : (720 / 900 : ℝ) ≤ (193 / 200 : ℝ) ^ 6 := by norm_num
  have hpow6 : (720 / 900 : ℝ) * (k : ℝ) ^ 6 ≤ ((193 / 200 : ℝ) * (k : ℝ)) ^ 6 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hconst (by positivity)
  linarith

/-- For `200 ≤ k`, `k - 2 ≤ m`, and `0 < v`, `((k : ℝ) / ((k : ℝ) + v)) ^ m ≤ 900 / v ^ 6`. -/
private theorem inv_one_add_div_pow_le {v : ℝ} {k m : ℕ}
    (hv : 0 < v) (hk : 200 ≤ k) (hm : k - 2 ≤ m) :
    ((k : ℝ) / ((k : ℝ) + v)) ^ m ≤ 900 / v ^ 6 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkv_pos : (0 : ℝ) < (k : ℝ) + v := by linarith
  have h1 : (Nat.choose m 6 : ℝ) * (v / (k : ℝ)) ^ 6 ≤ (1 + v / (k : ℝ)) ^ m :=
    mono6_le_one_add_pow (by positivity) m
  have h2 : (k : ℝ) ^ 6 / 900 ≤ (Nat.choose m 6 : ℝ) := choose_six_ge_pow_div_900 hk hm
  have h3 : v ^ 6 / 900 ≤ (Nat.choose m 6 : ℝ) * (v / (k : ℝ)) ^ 6 := by
    have hdiv : (v / (k : ℝ)) ^ 6 = v ^ 6 / (k : ℝ) ^ 6 := div_pow v (k : ℝ) 6
    rw [hdiv]
    calc v ^ 6 / 900 = ((k : ℝ) ^ 6 / 900) * (v ^ 6 / (k : ℝ) ^ 6) := by
          field_simp [hk_pos.ne']
      _ ≤ (Nat.choose m 6 : ℝ) * (v ^ 6 / (k : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
  have hbase : 1 + v / (k : ℝ) = ((k : ℝ) + v) / (k : ℝ) := by field_simp [hk_pos.ne']
  rw [hbase] at h1
  have hprod : (((k : ℝ) / ((k : ℝ) + v)) ^ m) * ((((k : ℝ) + v) / (k : ℝ)) ^ m) = 1 := by
    rw [← mul_pow]
    have : ((k : ℝ) / ((k : ℝ) + v)) * (((k : ℝ) + v) / (k : ℝ)) = 1 := by
      field_simp [hk_pos.ne', hkv_pos.ne']
    rw [this, one_pow]
  have hv6 : 0 < v ^ 6 := by positivity
  rw [le_div_iff₀ hv6]
  have hle : v ^ 6 / 900 ≤ (((k : ℝ) + v) / (k : ℝ)) ^ m := h3.trans h1
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ ((k : ℝ) / ((k : ℝ) + v)) ^ m)
  rw [hprod] at hmul
  linarith

/-- For `200 ≤ k`, `k - 2 ≤ m`, and `0 < v ≤ k`, `(1 - v / k) ^ m ≤ 900 / v ^ 6`. -/
private theorem one_sub_div_pow_le {v : ℝ} {k m : ℕ}
    (hv : 0 < v) (hvk : v ≤ (k : ℝ)) (hk : 200 ≤ k) (hm : k - 2 ≤ m) :
    (1 - v / (k : ℝ)) ^ m ≤ 900 / v ^ 6 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkv_pos : (0 : ℝ) < (k : ℝ) + v := by linarith
  have hle_base : 1 - v / (k : ℝ) ≤ (k : ℝ) / ((k : ℝ) + v) := by
    rw [le_div_iff₀ hkv_pos]
    have : (1 - v / (k : ℝ)) * ((k : ℝ) + v) = (k : ℝ) - v ^ 2 / (k : ℝ) := by
      field_simp [hk_pos.ne']; ring
    rw [this]
    have : 0 ≤ v ^ 2 / (k : ℝ) := by positivity
    linarith
  have hnn : 0 ≤ 1 - v / (k : ℝ) := by
    rw [sub_nonneg, div_le_one hk_pos]; exact hvk
  exact (pow_le_pow_left₀ hnn hle_base m).trans (inv_one_add_div_pow_le hv hk hm)

end BinomialBounds
section ZeroProbeNewton

/-- Universal zero-probe Newton upper bound for cubic-annihilated Banach operators:
`‖A ^ k‖ ≤ ρ ^ (k - 2) * (ρ ^ 2 + k * ρ * (4 + ρ) + (k * (k - 1) / 2) * (27 / 4 + 8 * ρ + ρ ^ 2)) * K`
for all `2 ≤ k`, `1 ≤ K`, `‖a‖ ≤ ρ`, `‖b‖ ≤ ρ`, `‖c‖ ≤ ρ`. -/
private theorem norm_pow_le_newton_envelope
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {a b c : ℂ} {K ρ : ℝ} {k : ℕ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) *
      (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K)
    (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) (hc : ‖c‖ ≤ ρ) (hk2 : 2 ≤ k) :
    ‖A ^ k‖ ≤ ρ ^ (k - 2) *
      (ρ ^ 2 + (k : ℝ) * ρ * (4 + ρ) +
        ((k : ℝ) * ((k : ℝ) - 1) / 2) * (27 / 4 + 8 * ρ + ρ ^ 2)) * K := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg a).trans ha
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hid : ‖(1 : E →L[ℂ] E)‖ ≤ K := ContinuousLinearMap.norm_id_le.trans hK1
  have hA1 : ‖A‖ ≤ 4 * K := norm_le_four_mul_of_banach hK1 hA
  have hA2 : ‖A ^ 2‖ ≤ (27 / 4) * K := norm_sq_le_twentySeven_div_four_mul_of_banach hK1 hA
  have hU : ‖A - a • (1 : E →L[ℂ] E)‖ ≤ (4 + ρ) * K := by
    calc ‖A - a • (1 : E →L[ℂ] E)‖ ≤ ‖A‖ + ‖a • (1 : E →L[ℂ] E)‖ := norm_sub_le _ _
      _ = ‖A‖ + ‖a‖ * ‖(1 : E →L[ℂ] E)‖ := by rw [norm_smul]
      _ ≤ 4 * K + ρ * K := add_le_add hA1 (mul_le_mul ha hid (norm_nonneg _) hρ0)
      _ = (4 + ρ) * K := by ring
  have hV : ‖(A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E))‖ ≤
      (27 / 4 + 8 * ρ + ρ ^ 2) * K := by
    have hexp : (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) =
        A ^ 2 - (a + b) • A + (a * b) • (1 : E →L[ℂ] E) := by
      rw [sq]
      simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        smul_sub, smul_smul, add_smul, mul_comm b a]
      abel
    rw [hexp]
    have hab_add : ‖a + b‖ ≤ 2 * ρ := by linarith [norm_add_le a b]
    have hab_mul : ‖a * b‖ ≤ ρ ^ 2 := by
      rw [norm_mul, sq]; exact mul_le_mul ha hb (norm_nonneg _) hρ0
    calc ‖A ^ 2 - (a + b) • A + (a * b) • (1 : E →L[ℂ] E)‖
        ≤ ‖A ^ 2 - (a + b) • A‖ + ‖(a * b) • (1 : E →L[ℂ] E)‖ := norm_add_le _ _
      _ ≤ ‖A ^ 2‖ + ‖(a + b) • A‖ + ‖(a * b) • (1 : E →L[ℂ] E)‖ := by
          linarith [norm_sub_le (A ^ 2) ((a + b) • A)]
      _ = ‖A ^ 2‖ + ‖a + b‖ * ‖A‖ + ‖a * b‖ * ‖(1 : E →L[ℂ] E)‖ := by
          rw [norm_smul, norm_smul]
      _ ≤ (27 / 4) * K + (2 * ρ) * (4 * K) + ρ ^ 2 * K :=
          add_le_add (add_le_add hA2 (mul_le_mul hab_add hA1 (norm_nonneg _) (by positivity)))
            (mul_le_mul hab_mul hid (norm_nonneg _) (by positivity))
      _ = (27 / 4 + 8 * ρ + ρ ^ 2) * K := by ring
  have hdd1 : ‖dividedDiff a b k‖ ≤ (k : ℝ) * ρ ^ (k - 1) := norm_dividedDiff_le_mul ha hb k
  have hdd2 : ‖dividedDiff3 a b c k‖ ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * ρ ^ (k - 2) :=
    norm_dividedDiff3_le_mul ha hb hc k
  rw [cubic_newton_pow hfac k]
  have htri : ‖a ^ k • (1 : E →L[ℂ] E) + dividedDiff a b k • (A - a • 1) +
      dividedDiff3 a b c k • ((A - a • 1) * (A - b • 1))‖ ≤
      ‖a‖ ^ k * ‖(1 : E →L[ℂ] E)‖ + ‖dividedDiff a b k‖ * ‖A - a • (1 : E →L[ℂ] E)‖ +
        ‖dividedDiff3 a b c k‖ * ‖(A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E))‖ := by
    calc ‖a ^ k • (1 : E →L[ℂ] E) + dividedDiff a b k • (A - a • 1) +
            dividedDiff3 a b c k • ((A - a • 1) * (A - b • 1))‖
        ≤ ‖a ^ k • (1 : E →L[ℂ] E) + dividedDiff a b k • (A - a • 1)‖ +
            ‖dividedDiff3 a b c k • ((A - a • 1) * (A - b • 1))‖ := norm_add_le _ _
      _ ≤ ‖a ^ k • (1 : E →L[ℂ] E)‖ + ‖dividedDiff a b k • (A - a • 1)‖ +
            ‖dividedDiff3 a b c k • ((A - a • 1) * (A - b • 1))‖ := by
          linarith [norm_add_le (a ^ k • (1 : E →L[ℂ] E)) (dividedDiff a b k • (A - a • 1))]
      _ = ‖a‖ ^ k * ‖(1 : E →L[ℂ] E)‖ + ‖dividedDiff a b k‖ * ‖A - a • 1‖ +
            ‖dividedDiff3 a b c k‖ * ‖(A - a • 1) * (A - b • 1)‖ := by
          rw [norm_smul, norm_pow, norm_smul, norm_smul]
  have hpk : ρ ^ k = ρ ^ (k - 2) * ρ ^ 2 := by
    rw [← pow_add, show k - 2 + 2 = k by omega]
  have hpk1 : ρ ^ (k - 1) = ρ ^ (k - 2) * ρ := by
    rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
  have h1 : ‖a‖ ^ k * ‖(1 : E →L[ℂ] E)‖ ≤ (ρ ^ (k - 2) * ρ ^ 2) * K := by
    rw [← hpk]; exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha k) hid (norm_nonneg _)
      (pow_nonneg hρ0 k)
  have h2 : ‖dividedDiff a b k‖ * ‖A - a • (1 : E →L[ℂ] E)‖ ≤
      ((k : ℝ) * (ρ ^ (k - 2) * ρ)) * ((4 + ρ) * K) := by
    rw [← hpk1]; exact mul_le_mul hdd1 hU (norm_nonneg _) (by positivity)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have h3 : ‖dividedDiff3 a b c k‖ * ‖(A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E))‖ ≤
      (((k : ℝ) * ((k : ℝ) - 1) / 2) * ρ ^ (k - 2)) * ((27 / 4 + 8 * ρ + ρ ^ 2) * K) :=
    mul_le_mul hdd2 hV (norm_nonneg _)
      (mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num))
        (pow_nonneg hρ0 _))
  calc ‖a ^ k • (1 : E →L[ℂ] E) + dividedDiff a b k • (A - a • 1) +
          dividedDiff3 a b c k • ((A - a • 1) * (A - b • 1))‖
      ≤ (ρ ^ (k - 2) * ρ ^ 2) * K + ((k : ℝ) * (ρ ^ (k - 2) * ρ)) * ((4 + ρ) * K) +
          (((k : ℝ) * ((k : ℝ) - 1) / 2) * ρ ^ (k - 2)) * ((27 / 4 + 8 * ρ + ρ ^ 2) * K) := by
        linarith
    _ = ρ ^ (k - 2) *
          (ρ ^ 2 + (k : ℝ) * ρ * (4 + ρ) +
            ((k : ℝ) * ((k : ℝ) - 1) / 2) * (27 / 4 + 8 * ρ + ρ ^ 2)) * K := by ring

/-- Zero-probe Newton closes `3 ≤ k ≤ 200` for `u ≥ 28`, and all `200 ≤ k` for `u ≥ 0.15 * k`. -/
private theorem newton_envelope_le_small_k {ρ : ℝ} {k : ℕ}
    (hρ0 : 0 < ρ) (hk3 : 3 ≤ k) (hk7 : k ≤ 7)
    (hρ_le : ρ ≤ (k : ℝ) / ((k : ℝ) + 28)) :
    ρ ^ (k - 2) * (ρ ^ 2 + (k : ℝ) * ρ * (4 + ρ) +
      ((k : ℝ) * ((k : ℝ) - 1) / 2) * (27 / 4 + 8 * ρ + ρ ^ 2)) ≤ 27 / 4 := by
  interval_cases k
  · have hr : ρ ≤ 3 / 31 := by norm_num at hρ_le; exact hρ_le
    simp only [Nat.reduceSub, pow_one]
    nlinarith [sq_nonneg ρ, sq_nonneg (3 / 31 - ρ)]
  · have hr : ρ ≤ 1 / 8 := by norm_num at hρ_le; exact hρ_le
    have hp2 : ρ ^ 2 ≤ 1 / 64 := (sq_le_sq' (by linarith) hr).trans (by norm_num)
    simp only [Nat.reduceSub]
    nlinarith [sq_nonneg ρ]
  · have hr : ρ ≤ 5 / 33 := by norm_num at hρ_le; exact hρ_le
    have hp3 : ρ ^ 3 ≤ 125 / 35937 := (pow_le_pow_left₀ hρ0.le hr 3).trans (by norm_num)
    simp only [Nat.reduceSub]
    have h1 : ρ ^ 2 + (5 : ℝ) * ρ * (4 + ρ) + ((5 : ℝ) * ((5 : ℝ) - 1) / 2) * (27 / 4 + 8 * ρ + ρ ^ 2) ≤
        200 := by nlinarith [sq_nonneg ρ]
    nlinarith [pow_nonneg hρ0.le 3]
  · have hr : ρ ≤ 3 / 17 := by norm_num at hρ_le; exact hρ_le
    have hp4 : ρ ^ 4 ≤ 81 / 83521 := (pow_le_pow_left₀ hρ0.le hr 4).trans (by norm_num)
    simp only [Nat.reduceSub]
    have h1 : ρ ^ 2 + (6 : ℝ) * ρ * (4 + ρ) + ((6 : ℝ) * ((6 : ℝ) - 1) / 2) * (27 / 4 + 8 * ρ + ρ ^ 2) ≤
        300 := by nlinarith [sq_nonneg ρ]
    nlinarith [pow_nonneg hρ0.le 4]
  · have hr : ρ ≤ 1 / 5 := by norm_num at hρ_le; exact hρ_le
    have hp5 : ρ ^ 5 ≤ 1 / 3125 := (pow_le_pow_left₀ hρ0.le hr 5).trans (by norm_num)
    simp only [Nat.reduceSub]
    have h1 : ρ ^ 2 + (7 : ℝ) * ρ * (4 + ρ) + ((7 : ℝ) * ((7 : ℝ) - 1) / 2) * (27 / 4 + 8 * ρ + ρ ^ 2) ≤
        400 := by nlinarith [sq_nonneg ρ]
    nlinarith [pow_nonneg hρ0.le 5]

/-- For `a ≤ k` with `a ≥ 7` and `0 < a`, `((a - 7) / a)^6 * k^6 ≤ (k-7)*(k-6)*(k-5)*(k-4)*(k-3)*(k-2)`. -/
private theorem falling6_ge_ratio_pow {k : ℕ} {c : ℝ}
    (hc0 : 0 ≤ c) (hg : c * (k : ℝ) ≤ (k : ℝ) - 7) :
    c ^ 6 * (k : ℝ) ^ 6 ≤
      ((k : ℝ) - 2) * ((k : ℝ) - 2 - 1) * ((k : ℝ) - 2 - 2) *
        ((k : ℝ) - 2 - 3) * ((k : ℝ) - 2 - 4) * ((k : ℝ) - 2 - 5) := by
  have hck0 : 0 ≤ c * (k : ℝ) := by
    by_cases hk0 : (k : ℝ) = 0
    · simp [hk0]
    · have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      exact mul_nonneg hc0 this
  have f1 : c * (k : ℝ) ≤ (k : ℝ) - 2 := by linarith
  have f2 : c * (k : ℝ) ≤ (k : ℝ) - 2 - 1 := by linarith
  have f3 : c * (k : ℝ) ≤ (k : ℝ) - 2 - 2 := by linarith
  have f4 : c * (k : ℝ) ≤ (k : ℝ) - 2 - 3 := by linarith
  have f5 : c * (k : ℝ) ≤ (k : ℝ) - 2 - 4 := by linarith
  have f6 : c * (k : ℝ) ≤ (k : ℝ) - 2 - 5 := by linarith
  have p2 : (c * (k : ℝ)) ^ 2 ≤ ((k : ℝ) - 2) * ((k : ℝ) - 2 - 1) := by
    rw [sq]; exact mul_le_mul f1 f2 hck0 (by linarith)
  have p3 : (c * (k : ℝ)) ^ 3 ≤ ((k : ℝ) - 2) * ((k : ℝ) - 2 - 1) * ((k : ℝ) - 2 - 2) := by
    rw [pow_succ]; exact mul_le_mul p2 f3 hck0 ((pow_nonneg hck0 2).trans p2)
  have p4 : (c * (k : ℝ)) ^ 4 ≤
      ((k : ℝ) - 2) * ((k : ℝ) - 2 - 1) * ((k : ℝ) - 2 - 2) * ((k : ℝ) - 2 - 3) := by
    rw [pow_succ]; exact mul_le_mul p3 f4 hck0 ((pow_nonneg hck0 3).trans p3)
  have p5 : (c * (k : ℝ)) ^ 5 ≤
      ((k : ℝ) - 2) * ((k : ℝ) - 2 - 1) * ((k : ℝ) - 2 - 2) * ((k : ℝ) - 2 - 3) *
        ((k : ℝ) - 2 - 4) := by
    rw [pow_succ]; exact mul_le_mul p4 f5 hck0 ((pow_nonneg hck0 4).trans p4)
  have p6 : (c * (k : ℝ)) ^ 6 ≤
      ((k : ℝ) - 2) * ((k : ℝ) - 2 - 1) * ((k : ℝ) - 2 - 2) * ((k : ℝ) - 2 - 3) *
        ((k : ℝ) - 2 - 4) * ((k : ℝ) - 2 - 5) := by
    rw [pow_succ]; exact mul_le_mul p5 f6 hck0 ((pow_nonneg hck0 5).trans p5)
  rwa [mul_pow] at p6

private theorem newton_poly_le_8_to_200 {k : ℕ} (hk8 : 8 ≤ k) (hk200 : k ≤ 200) :
    1 + 5 * (k : ℝ) + (63 / 8) * (k : ℝ) * ((k : ℝ) - 1) ≤
      (27 / 4) * ((Nat.choose (k - 2) 6 : ℝ) * (28 / (k : ℝ)) ^ 6) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk6_pos : (0 : ℝ) < (k : ℝ) ^ 6 := by positivity
  have hc6_eq := choose_six_cast (k - 2) (by omega : 5 ≤ k - 2)
  have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
  rw [hk2_cast] at hc6_eq
  have h28_div : (28 / (k : ℝ)) ^ 6 = 481890304 / (k : ℝ) ^ 6 := by
    rw [div_pow]; norm_num
  rw [h28_div]
  have hrew_rhs : (27 / 4 : ℝ) * ((Nat.choose (k - 2) 6 : ℝ) * (481890304 / (k : ℝ) ^ 6)) =
      (3252759552 * (Nat.choose (k - 2) 6 : ℝ)) / (k : ℝ) ^ 6 := by ring
  rw [hrew_rhs, le_div_iff₀ hk6_pos]
  by_cases hk11 : k ≤ 11
  · have hk8_r : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
    have hk11_r : (k : ℝ) ≤ 11 := by exact_mod_cast hk11
    have hc6_ge1 : (1 : ℝ) ≤ (Nat.choose (k - 2) 6 : ℝ) := by
      have h2 : 1 ≤ Nat.choose (k - 2) 6 := by
        simpa using Nat.choose_le_choose 6 (by omega : 6 ≤ k - 2)
      exact_mod_cast h2
    have hnum_le : 1 + 5 * (k : ℝ) + (63 / 8) * (k : ℝ) * ((k : ℝ) - 1) ≤ 925 := by nlinarith
    have hk6_le : (k : ℝ) ^ 6 ≤ 1771561 :=
      (pow_le_pow_left₀ (by positivity) hk11_r 6).trans (by norm_num)
    have hmul : (1 + 5 * (k : ℝ) + (63 / 8) * (k : ℝ) * ((k : ℝ) - 1)) * (k : ℝ) ^ 6 ≤
        925 * 1771561 := mul_le_mul hnum_le hk6_le hk6_pos.le (by norm_num)
    linarith
  · by_cases hk24 : k ≤ 24
    · have hk12_r : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 12 ≤ k)
      have hk24_r : (k : ℝ) ≤ 24 := by exact_mod_cast hk24
      have hf := falling6_ge_ratio_pow (k := k) (c := 5 / 12) (by norm_num) (by linarith)
      have h5_12 : (5 / 12 : ℝ) ^ 6 = 15625 / 2985984 := by norm_num
      rw [h5_12] at hf
      have hnum_le : 1 + 5 * (k : ℝ) + (63 / 8) * (k : ℝ) * ((k : ℝ) - 1) ≤ 4500 := by nlinarith
      have hmul : (1 + 5 * (k : ℝ) + (63 / 8) * (k : ℝ) * ((k : ℝ) - 1)) * (k : ℝ) ^ 6 ≤
          4500 * (k : ℝ) ^ 6 := mul_le_mul_of_nonneg_right hnum_le hk6_pos.le
      linarith
    · have hk25_r : (25 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 25 ≤ k)
      have hk200_r : (k : ℝ) ≤ 200 := by exact_mod_cast hk200
      have hf := falling6_ge_ratio_pow (k := k) (c := 18 / 25) (by norm_num) (by linarith)
      have h18_25 : (18 / 25 : ℝ) ^ 6 = 34012224 / 244140625 := by norm_num
      rw [h18_25] at hf
      have hnum_le : 1 + 5 * (k : ℝ) + (63 / 8) * (k : ℝ) * ((k : ℝ) - 1) ≤ 315000 := by nlinarith
      have hmul : (1 + 5 * (k : ℝ) + (63 / 8) * (k : ℝ) * ((k : ℝ) - 1)) * (k : ℝ) ^ 6 ≤
          315000 * (k : ℝ) ^ 6 := mul_le_mul_of_nonneg_right hnum_le hk6_pos.le
      linarith

/-- Zero-probe Newton closes `3 ≤ k ≤ 200` for `u ≥ 28`, and all `200 ≤ k` for `u ≥ 0.15 * k`. -/
private theorem norm_pow_le_of_newton_regimes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {a b c : ℂ} {K ρ : ℝ} {k : ℕ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) *
      (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) (hc : ‖c‖ ≤ ρ) (hk3 : 3 ≤ k)
    (hu28 : 28 ≤ (k : ℝ) * (1 - ρ) / ρ)
    (hreg : k ≤ 200 ∨ (15 / 100 : ℝ) * (k : ℝ) ≤ (k : ℝ) * (1 - ρ) / ρ) :
    ‖A ^ k‖ ≤ (27 / 4) * K := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnewt := norm_pow_le_newton_envelope hfac hK1 hA ha hb hc (by omega : 2 ≤ k)
  have hu_mul : 28 * ρ ≤ (k : ℝ) * (1 - ρ) := (le_div_iff₀ hρ0).mp hu28
  have hρ_le : ρ ≤ (k : ℝ) / ((k : ℝ) + 28) := by
    rw [le_div_iff₀ (by linarith : 0 < (k : ℝ) + 28)]; linarith
  by_cases hk7 : k ≤ 7
  · exact hnewt.trans
      (mul_le_mul_of_nonneg_right (newton_envelope_le_small_k hρ0 hk3 hk7 hρ_le) hK0)
  · have hk8 : 8 ≤ k := by omega
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hbr_simple : ρ ^ 2 + (k : ℝ) * ρ * (4 + ρ) +
        ((k : ℝ) * ((k : ℝ) - 1) / 2) * (27 / 4 + 8 * ρ + ρ ^ 2) ≤
        1 + 5 * (k : ℝ) + (63 / 8) * (k : ℝ) * ((k : ℝ) - 1) := by
      have hp2 : ρ ^ 2 ≤ 1 := by nlinarith
      have hsub1 : (k : ℝ) * ρ * (4 + ρ) ≤ 5 * (k : ℝ) := by nlinarith
      have hsub2 : ((k : ℝ) * ((k : ℝ) - 1) / 2) * (27 / 4 + 8 * ρ + ρ ^ 2) ≤
          ((k : ℝ) * ((k : ℝ) - 1) / 2) * (63 / 4) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num))
      linarith
    by_cases hk200 : k ≤ 200
    · have hinv : 1 + 28 / (k : ℝ) ≤ ρ⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hρ0]
        have : (1 + 28 / (k : ℝ))⁻¹ = (k : ℝ) / ((k : ℝ) + 28) := by field_simp [hk_pos.ne']
        rwa [this]
      have hm6 : (Nat.choose (k - 2) 6 : ℝ) * (28 / (k : ℝ)) ^ 6 ≤ (ρ⁻¹) ^ (k - 2) :=
        (mono6_le_one_add_pow (by positivity) (k - 2)).trans
          (pow_le_pow_left₀ (by positivity) hinv (k - 2))
      have hprod1 : ρ ^ (k - 2) * (ρ⁻¹) ^ (k - 2) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hρ0.ne', one_pow]
      have hmul_ρ := mul_le_mul_of_nonneg_left hm6 (pow_nonneg hρ0.le (k - 2))
      rw [hprod1] at hmul_ρ
      have hpoly := newton_poly_le_8_to_200 hk8 hk200
      have hstep : ρ ^ (k - 2) * (1 + 5 * (k : ℝ) + (63 / 8) * (k : ℝ) * ((k : ℝ) - 1)) ≤
          27 / 4 := by
        calc ρ ^ (k - 2) * (1 + 5 * (k : ℝ) + (63 / 8) * (k : ℝ) * ((k : ℝ) - 1))
            ≤ ρ ^ (k - 2) * ((27 / 4) * ((Nat.choose (k - 2) 6 : ℝ) * (28 / (k : ℝ)) ^ 6)) :=
              mul_le_mul_of_nonneg_left hpoly (pow_nonneg hρ0.le _)
          _ = (27 / 4) * (ρ ^ (k - 2) * ((Nat.choose (k - 2) 6 : ℝ) * (28 / (k : ℝ)) ^ 6)) := by
              ring
          _ ≤ (27 / 4) * 1 := mul_le_mul_of_nonneg_left hmul_ρ (by norm_num)
          _ = 27 / 4 := mul_one _
      have htot : ρ ^ (k - 2) * (ρ ^ 2 + (k : ℝ) * ρ * (4 + ρ) +
          ((k : ℝ) * ((k : ℝ) - 1) / 2) * (27 / 4 + 8 * ρ + ρ ^ 2)) ≤ 27 / 4 :=
        (mul_le_mul_of_nonneg_left hbr_simple (pow_nonneg hρ0.le _)).trans hstep
      exact hnewt.trans (mul_le_mul_of_nonneg_right htot hK0)
    · have hu15 : (15 / 100 : ℝ) * (k : ℝ) ≤ (k : ℝ) * (1 - ρ) / ρ := hreg.resolve_left hk200
      have hk200' : 200 ≤ k := by omega
      have hk200_r : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk200'
      have hu15_mul : (15 / 100 : ℝ) * (k : ℝ) * ρ ≤ (k : ℝ) * (1 - ρ) :=
        (le_div_iff₀ hρ0).mp hu15
      have hinv : (115 / 100 : ℝ) ≤ ρ⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hρ0]; nlinarith
      have hm6 : (Nat.choose (k - 2) 6 : ℝ) * (15 / 100 : ℝ) ^ 6 ≤ (ρ⁻¹) ^ (k - 2) :=
        (mono6_le_one_add_pow (by norm_num : (0 : ℝ) ≤ 15 / 100) (k - 2)).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith) (k - 2))
      have hprod1 : ρ ^ (k - 2) * (ρ⁻¹) ^ (k - 2) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hρ0.ne', one_pow]
      have hmul_ρ := mul_le_mul_of_nonneg_left hm6 (pow_nonneg hρ0.le (k - 2))
      rw [hprod1] at hmul_ρ
      have hc6_ge : (k : ℝ) ^ 6 / 900 ≤ (Nat.choose (k - 2) 6 : ℝ) :=
        choose_six_ge_pow_div_900 hk200' le_rfl
      have hk2_le_k6 : (1600000000 : ℝ) * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 6 := by
        have h4 : (1600000000 : ℝ) ≤ (k : ℝ) ^ 4 :=
          (by norm_num : (1600000000 : ℝ) ≤ (200 : ℝ) ^ 4).trans
            (pow_le_pow_left₀ (by norm_num) hk200_r 4)
        calc (1600000000 : ℝ) * (k : ℝ) ^ 2 = (k : ℝ) ^ 2 * 1600000000 := by ring
          _ ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 4 := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = (k : ℝ) ^ 6 := by ring
      have hnum_k2 : 1 + 5 * (k : ℝ) + (63 / 8) * (k : ℝ) * ((k : ℝ) - 1) ≤ 9 * (k : ℝ) ^ 2 := by
        nlinarith
      have h15_6 : (15 / 100 : ℝ) ^ 6 = 729 / 64000000 := by norm_num
      have hpoly : 1 + 5 * (k : ℝ) + (63 / 8) * (k : ℝ) * ((k : ℝ) - 1) ≤
          (27 / 4) * ((Nat.choose (k - 2) 6 : ℝ) * (15 / 100 : ℝ) ^ 6) := by
        rw [h15_6]; linarith
      have hstep : ρ ^ (k - 2) * (1 + 5 * (k : ℝ) + (63 / 8) * (k : ℝ) * ((k : ℝ) - 1)) ≤
          27 / 4 := by
        calc ρ ^ (k - 2) * (1 + 5 * (k : ℝ) + (63 / 8) * (k : ℝ) * ((k : ℝ) - 1))
            ≤ ρ ^ (k - 2) * ((27 / 4) * ((Nat.choose (k - 2) 6 : ℝ) * (15 / 100 : ℝ) ^ 6)) :=
              mul_le_mul_of_nonneg_left hpoly (pow_nonneg hρ0.le _)
          _ = (27 / 4) * (ρ ^ (k - 2) * ((Nat.choose (k - 2) 6 : ℝ) * (15 / 100 : ℝ) ^ 6)) := by
              ring
          _ ≤ (27 / 4) * 1 := mul_le_mul_of_nonneg_left hmul_ρ (by norm_num)
          _ = 27 / 4 := mul_one _
      have htot : ρ ^ (k - 2) * (ρ ^ 2 + (k : ℝ) * ρ * (4 + ρ) +
          ((k : ℝ) * ((k : ℝ) - 1) / 2) * (27 / 4 + 8 * ρ + ρ ^ 2)) ≤ 27 / 4 :=
        (mul_le_mul_of_nonneg_left hbr_simple (pow_nonneg hρ0.le _)).trans hstep
      exact hnewt.trans (mul_le_mul_of_nonneg_right htot hK0)

end ZeroProbeNewton

section AsymptoticLargeU

private theorem cubic_fac_swap13 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a b c : ℂ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) *
      (A - c • (1 : E →L[ℂ] E)) = 0) :
    (A - c • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) *
      (A - a • (1 : E →L[ℂ] E)) = 0 := by
  calc (A - c • (1 : E →L[ℂ] E)) * (A - b • 1) * (A - a • 1)
      = ((A - b • 1) * (A - c • 1)) * (A - a • 1) := by rw [linear_factor_comm A c b]
    _ = (A - b • 1) * ((A - c • 1) * (A - a • 1)) := mul_assoc _ _ _
    _ = (A - b • 1) * ((A - a • 1) * (A - c • 1)) := by rw [linear_factor_comm A c a]
    _ = ((A - b • 1) * (A - a • 1)) * (A - c • 1) := (mul_assoc _ _ _).symm
    _ = (A - a • 1) * (A - b • 1) * (A - c • 1) := by rw [linear_factor_comm A b a]
    _ = 0 := hfac

/-- Unit radial direction of `x : ℂ` (defaulting to `1` at `0`). -/
private noncomputable def unitDir (x : ℂ) : ℂ :=
  if x = 0 then 1 else ((‖x‖⁻¹ : ℝ) : ℂ) * x

private theorem norm_unitDir (x : ℂ) : ‖unitDir x‖ = 1 := by
  unfold unitDir
  split_ifs with hx
  · simp
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

private theorem norm_mul_unitDir (x : ℂ) : (‖x‖ : ℂ) * unitDir x = x := by
  unfold unitDir
  split_ifs with hx
  · simp [hx]
  · rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),
      Complex.ofReal_one, one_mul]

private theorem norm_unitDir_sub {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖unitDir x - x‖ = 1 - ‖x‖ := by
  have hrew : unitDir x - x = ((1 - ‖x‖ : ℝ) : ℂ) * unitDir x := by
    calc unitDir x - x = 1 * unitDir x - (‖x‖ : ℂ) * unitDir x := by
          rw [one_mul, norm_mul_unitDir]
      _ = ((1 - ‖x‖ : ℝ) : ℂ) * unitDir x := by push_cast; ring
  rw [hrew, norm_mul, norm_unitDir, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]

/-- Upper ray probe `((1 + s/2) + i (s/2)) * e`. -/
private noncomputable def rayProbePlus (e : ℂ) (s : ℝ) : ℂ :=
  (((1 + s / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I) * e

/-- Lower ray probe `((1 + s/2) - i (s/2)) * e`. -/
private noncomputable def rayProbeMinus (e : ℂ) (s : ℝ) : ℂ :=
  (((1 + s / 2 : ℝ) : ℂ) - ((s / 2 : ℝ) : ℂ) * Complex.I) * e

private theorem re_le_norm_all (w : ℂ) : w.re ≤ ‖w‖ := by
  have hsq : w.re ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg w.im]
  nlinarith [norm_nonneg w]

private theorem one_add_half_le_norm_rayProbePlus {e : ℂ} {s : ℝ}
    (he : ‖e‖ = 1) : 1 + s / 2 ≤ ‖rayProbePlus e s‖ := by
  unfold rayProbePlus
  rw [norm_mul, he, mul_one]
  have hle := re_le_norm_all (((1 + s / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I)
  simpa using hle

private theorem one_add_half_le_norm_rayProbeMinus {e : ℂ} {s : ℝ}
    (he : ‖e‖ = 1) : 1 + s / 2 ≤ ‖rayProbeMinus e s‖ := by
  unfold rayProbeMinus
  rw [norm_mul, he, mul_one]
  have hle := re_le_norm_all (((1 + s / 2 : ℝ) : ℂ) - ((s / 2 : ℝ) : ℂ) * Complex.I)
  simpa using hle

private theorem norm_rayProbePlus_sub_Minus {e : ℂ} {s : ℝ}
    (he : ‖e‖ = 1) (hs : 0 < s) : ‖rayProbePlus e s - rayProbeMinus e s‖ = s := by
  have hsub : rayProbePlus e s - rayProbeMinus e s = (s : ℂ) * Complex.I * e := by
    unfold rayProbePlus rayProbeMinus; push_cast; ring
  rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
    Complex.norm_I, he, mul_one, mul_one]

private theorem norm_rayProbePlus_sub_self {e : ℂ} {s : ℝ}
    (he : ‖e‖ = 1) (hs : 0 < s) : ‖rayProbePlus e s - e‖ ≤ s := by
  have hsub : rayProbePlus e s - e = (((s / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I) * e := by
    unfold rayProbePlus; push_cast; ring
  rw [hsub, norm_mul, he, mul_one]
  calc ‖((s / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((s / 2 : ℝ) : ℂ)‖ + ‖((s / 2 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = s / 2 + s / 2 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
    _ = s := by ring

private theorem norm_rayProbeMinus_sub_self {e : ℂ} {s : ℝ}
    (he : ‖e‖ = 1) (hs : 0 < s) : ‖rayProbeMinus e s - e‖ ≤ s := by
  have hsub : rayProbeMinus e s - e = (((s / 2 : ℝ) : ℂ) - ((s / 2 : ℝ) : ℂ) * Complex.I) * e := by
    unfold rayProbeMinus; push_cast; ring
  rw [hsub, norm_mul, he, mul_one]
  calc ‖((s / 2 : ℝ) : ℂ) - ((s / 2 : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((s / 2 : ℝ) : ℂ)‖ + ‖((s / 2 : ℝ) : ℂ) * Complex.I‖ := norm_sub_le _ _
    _ = s / 2 + s / 2 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
    _ = s := by ring

private theorem norm_resolvent_rayProbe_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {K s : ℝ} {z : ℂ}
    (hA : IsKreissBounded A K) (hs : 0 < s) (hz : 1 + s / 2 ≤ ‖z‖) :
    z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ (2 / s) * K := by
  have hz1 : 1 < ‖z‖ := by linarith
  obtain ⟨hmem, hkr⟩ := hA z hz1
  refine ⟨hmem, ?_⟩
  have hle : (s / 2) * ‖resolvent A z‖ ≤ K := by
    have : (s / 2) * ‖resolvent A z‖ ≤ (‖z‖ - 1) * ‖resolvent A z‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    exact this.trans hkr
  rw [show (2 / s) * K = K / (s / 2) by ring, le_div_iff₀ (by linarith : 0 < s / 2)]
  linarith

/-- General 2-point ray bound: for `z₁ = rayProbePlus e s` and `z₂ = rayProbeMinus e s`
(`‖e‖ = 1`, `0 < s`). -/
private theorem norm_pow_le_ray_two_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {x₁ x₂ x₃ e : ℂ} {K s : ℝ} {k : ℕ}
    (hfac : (A - x₁ • (1 : E →L[ℂ] E)) * (A - x₂ • (1 : E →L[ℂ] E)) *
      (A - x₃ • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K)
    (he : ‖e‖ = 1) (hs : 0 < s) :
    ‖A ^ k‖ ≤
      (‖cubicPsi x₁ x₂ x₃ k (rayProbePlus e s) (rayProbeMinus e s)‖ +
        (2 / s ^ 2) *
          (‖cubicPhi x₁ x₂ x₃ k (rayProbeMinus e s)‖ *
              (‖rayProbePlus e s - x₁‖ * ‖rayProbePlus e s - x₂‖ * ‖rayProbePlus e s - x₃‖) +
            ‖cubicPhi x₁ x₂ x₃ k (rayProbePlus e s)‖ *
              (‖rayProbeMinus e s - x₁‖ * ‖rayProbeMinus e s - x₂‖ * ‖rayProbeMinus e s - x₃‖))) * K := by
  have hid : ‖(1 : E →L[ℂ] E)‖ ≤ K := ContinuousLinearMap.norm_id_le.trans hK1
  have hd12_norm : ‖rayProbePlus e s - rayProbeMinus e s‖ = s := norm_rayProbePlus_sub_Minus he hs
  have hd21_norm : ‖rayProbeMinus e s - rayProbePlus e s‖ = s := by
    rw [norm_sub_rev, hd12_norm]
  have h12 : rayProbePlus e s ≠ rayProbeMinus e s := by
    intro h; rw [h, sub_self, norm_zero] at hd12_norm; linarith
  obtain ⟨hz₁_mem, hz₁_res⟩ :=
    norm_resolvent_rayProbe_le hA hs (one_add_half_le_norm_rayProbePlus he)
  obtain ⟨hz₂_mem, hz₂_res⟩ :=
    norm_resolvent_rayProbe_le hA hs (one_add_half_le_norm_rayProbeMinus he)
  rw [cubic_resolvent_two_point hfac k h12 hz₁_mem hz₂_mem]
  have ht0 : ‖cubicPsi x₁ x₂ x₃ k (rayProbePlus e s) (rayProbeMinus e s) • (1 : E →L[ℂ] E)‖ ≤
      ‖cubicPsi x₁ x₂ x₃ k (rayProbePlus e s) (rayProbeMinus e s)‖ * K := by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left hid (norm_nonneg _)
  have ht_aux : ∀ (zp zw : ℂ), ‖zp - zw‖ = s → ‖resolvent A zp‖ ≤ (2 / s) * K →
      ‖(cubicPhi x₁ x₂ x₃ k zw * ((zp - x₁) * (zp - x₂) * (zp - x₃)) / (zp - zw)) •
        resolvent A zp‖ ≤
      ((2 / s ^ 2) * (‖cubicPhi x₁ x₂ x₃ k zw‖ *
        (‖zp - x₁‖ * ‖zp - x₂‖ * ‖zp - x₃‖))) * K := by
    intro zp zw hdist hres
    rw [norm_smul, norm_div, norm_mul, norm_mul, norm_mul, hdist]
    have hnn : 0 ≤ ‖cubicPhi x₁ x₂ x₃ k zw‖ * (‖zp - x₁‖ * ‖zp - x₂‖ * ‖zp - x₃‖) / s :=
      div_nonneg
        (mul_nonneg (norm_nonneg _)
          (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)))
        hs.le
    calc (‖cubicPhi x₁ x₂ x₃ k zw‖ * (‖zp - x₁‖ * ‖zp - x₂‖ * ‖zp - x₃‖) / s) * ‖resolvent A zp‖
        ≤ (‖cubicPhi x₁ x₂ x₃ k zw‖ * (‖zp - x₁‖ * ‖zp - x₂‖ * ‖zp - x₃‖) / s) * ((2 / s) * K) :=
          mul_le_mul_of_nonneg_left hres hnn
      _ = ((2 / s ^ 2) * (‖cubicPhi x₁ x₂ x₃ k zw‖ * (‖zp - x₁‖ * ‖zp - x₂‖ * ‖zp - x₃‖))) * K := by
          field_simp [hs.ne']
  have ht1 := ht_aux (rayProbePlus e s) (rayProbeMinus e s) hd12_norm hz₁_res
  have ht2 := ht_aux (rayProbeMinus e s) (rayProbePlus e s) hd21_norm hz₂_res
  have h1 := norm_add_le
    (cubicPsi x₁ x₂ x₃ k (rayProbePlus e s) (rayProbeMinus e s) • (1 : E →L[ℂ] E) +
      (cubicPhi x₁ x₂ x₃ k (rayProbeMinus e s) *
        ((rayProbePlus e s - x₁) * (rayProbePlus e s - x₂) * (rayProbePlus e s - x₃)) /
          (rayProbePlus e s - rayProbeMinus e s)) • resolvent A (rayProbePlus e s))
    ((cubicPhi x₁ x₂ x₃ k (rayProbePlus e s) *
        ((rayProbeMinus e s - x₁) * (rayProbeMinus e s - x₂) * (rayProbeMinus e s - x₃)) /
          (rayProbeMinus e s - rayProbePlus e s)) • resolvent A (rayProbeMinus e s))
  have h2 := norm_add_le
    (cubicPsi x₁ x₂ x₃ k (rayProbePlus e s) (rayProbeMinus e s) • (1 : E →L[ℂ] E))
    ((cubicPhi x₁ x₂ x₃ k (rayProbeMinus e s) *
        ((rayProbePlus e s - x₁) * (rayProbePlus e s - x₂) * (rayProbePlus e s - x₃)) /
          (rayProbePlus e s - rayProbeMinus e s)) • resolvent A (rayProbePlus e s))
  linarith

/-- Case 1 (`200 ≤ k`, `28 ≤ u`, `‖a - b‖ ≤ ‖a - c‖ ≤ 4 * (1 - ρ)`):
two-point interpolation around `e = 1` at scale `s = 1 - ρ` yields `‖A ^ k‖ ≤ (27 / 4) * K`. -/
private theorem norm_pow_le_case1_all_close
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {a b c : ℂ} {K ρ : ℝ} {k : ℕ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) *
      (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ha_eq : a = (ρ : ℂ)) (hb : ‖b‖ ≤ ρ) (hc : ‖c‖ ≤ ρ)
    (hab_le : ‖a - b‖ ≤ ‖a - c‖)
    (hk200 : 200 ≤ k) (hu28 : 28 ≤ (k : ℝ) * (1 - ρ) / ρ)
    (hdc : ‖a - c‖ ≤ 4 * (1 - ρ)) :
    ‖A ^ k‖ ≤ (27 / 4) * K := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hs : 0 < 1 - ρ := by linarith
  have hks_le_u : (k : ℝ) * (1 - ρ) ≤ (k : ℝ) * (1 - ρ) / ρ := by
    rw [le_div_iff₀ hρ0]; nlinarith [mul_pos hk_pos hs]
  have ha : ‖a‖ ≤ ρ := by
    rw [ha_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
  have he1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have h1a : ‖(1 : ℂ) - a‖ = 1 - ρ := by
    rw [ha_eq]
    have : (1 : ℂ) - (ρ : ℂ) = ((1 - ρ : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hz1a : ‖rayProbePlus 1 (1 - ρ) - a‖ ≤ 2 * (1 - ρ) := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (rayProbePlus 1 (1 - ρ)) (1 : ℂ) a
    have h2 := norm_rayProbePlus_sub_self he1 hs
    linarith
  have hz2a : ‖rayProbeMinus 1 (1 - ρ) - a‖ ≤ 2 * (1 - ρ) := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (rayProbeMinus 1 (1 - ρ)) (1 : ℂ) a
    have h2 := norm_rayProbeMinus_sub_self he1 hs
    linarith
  have hdb : ‖a - b‖ ≤ 4 * (1 - ρ) := hab_le.trans hdc
  have hz1b : ‖rayProbePlus 1 (1 - ρ) - b‖ ≤ 6 * (1 - ρ) := by
    have := norm_sub_le_norm_sub_add_norm_sub (rayProbePlus 1 (1 - ρ)) a b; linarith
  have hz2b : ‖rayProbeMinus 1 (1 - ρ) - b‖ ≤ 6 * (1 - ρ) := by
    have := norm_sub_le_norm_sub_add_norm_sub (rayProbeMinus 1 (1 - ρ)) a b; linarith
  have hz1c : ‖rayProbePlus 1 (1 - ρ) - c‖ ≤ 6 * (1 - ρ) := by
    have := norm_sub_le_norm_sub_add_norm_sub (rayProbePlus 1 (1 - ρ)) a c; linarith
  have hz2c : ‖rayProbeMinus 1 (1 - ρ) - c‖ ≤ 6 * (1 - ρ) := by
    have := norm_sub_le_norm_sub_add_norm_sub (rayProbeMinus 1 (1 - ρ)) a c; linarith
  have hdd1 : ‖dividedDiff b c k‖ ≤ (k : ℝ) * ρ ^ (k - 2) := by
    have h1 := norm_dividedDiff_le_mul hb hc k
    have h2 : ρ ^ (k - 1) ≤ ρ ^ (k - 2) := by
      have heq : ρ ^ (k - 1) = ρ ^ (k - 2) * ρ := by
        rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
      rw [heq]; nlinarith [pow_nonneg hρ0.le (k - 2)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hdd2 : ‖dividedDiff3 a b c k‖ ≤ ((k : ℝ) ^ 2 / 2) * ρ ^ (k - 2) := by
    have h1 := norm_dividedDiff3_le_mul ha hb hc k
    have h2 : (k : ℝ) * ((k : ℝ) - 1) / 2 ≤ (k : ℝ) ^ 2 / 2 := by nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hρ0.le _))
  have hbk : ‖b ^ k‖ ≤ ρ ^ (k - 2) := by
    rw [norm_pow]
    have h1 : ‖b‖ ^ k ≤ ρ ^ k := pow_le_pow_left₀ (norm_nonneg _) hb k
    have h2 : ρ ^ k ≤ ρ ^ (k - 2) := by
      have heq : ρ ^ k = ρ ^ (k - 2) * ρ ^ 2 := by
        rw [← pow_add, show k - 2 + 2 = k by omega]
      rw [heq]
      have : ρ ^ 2 ≤ 1 := by nlinarith
      nlinarith [pow_nonneg hρ0.le (k - 2)]
    exact h1.trans h2
  have hca : ‖c - a‖ ≤ 4 * (1 - ρ) := by rw [norm_sub_rev]; exact hdc
  have hpsi : ‖cubicPsi a b c k (rayProbePlus 1 (1 - ρ)) (rayProbeMinus 1 (1 - ρ))‖ ≤
      ρ ^ (k - 2) * (1 + 8 * ((k : ℝ) * (1 - ρ)) + 2 * ((k : ℝ) * (1 - ρ)) ^ 2) := by
    unfold cubicPsi
    have ht1 : ‖b ^ k + (c - a) * dividedDiff b c k‖ ≤
        ρ ^ (k - 2) + 4 * (1 - ρ) * ((k : ℝ) * ρ ^ (k - 2)) := by
      have hna := norm_add_le (b ^ k) ((c - a) * dividedDiff b c k)
      rw [norm_mul] at hna
      have hm := mul_le_mul hca hdd1 (norm_nonneg _) (by positivity)
      linarith
    have ht2 : ‖dividedDiff b c k *
        ((rayProbePlus 1 (1 - ρ) - a) + (rayProbeMinus 1 (1 - ρ) - a))‖ ≤
        ((k : ℝ) * ρ ^ (k - 2)) * (4 * (1 - ρ)) := by
      rw [norm_mul]
      have hsum : ‖(rayProbePlus 1 (1 - ρ) - a) + (rayProbeMinus 1 (1 - ρ) - a)‖ ≤ 4 * (1 - ρ) := by
        linarith [norm_add_le (rayProbePlus 1 (1 - ρ) - a) (rayProbeMinus 1 (1 - ρ) - a)]
      exact mul_le_mul hdd1 hsum (norm_nonneg _) (by positivity)
    have ht3 : ‖dividedDiff3 a b c k *
        ((rayProbePlus 1 (1 - ρ) - a) * (rayProbeMinus 1 (1 - ρ) - a))‖ ≤
        (((k : ℝ) ^ 2 / 2) * ρ ^ (k - 2)) * (4 * (1 - ρ) ^ 2) := by
      rw [norm_mul, norm_mul]
      have hprod : ‖rayProbePlus 1 (1 - ρ) - a‖ * ‖rayProbeMinus 1 (1 - ρ) - a‖ ≤
          4 * (1 - ρ) ^ 2 := by
        calc ‖rayProbePlus 1 (1 - ρ) - a‖ * ‖rayProbeMinus 1 (1 - ρ) - a‖
            ≤ (2 * (1 - ρ)) * (2 * (1 - ρ)) :=
              mul_le_mul hz1a hz2a (norm_nonneg _) (by positivity)
          _ = 4 * (1 - ρ) ^ 2 := by ring
      exact mul_le_mul hdd2 hprod (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    have h1 := norm_add_le
      ((b ^ k + (c - a) * dividedDiff b c k) -
        dividedDiff b c k * ((rayProbePlus 1 (1 - ρ) - a) + (rayProbeMinus 1 (1 - ρ) - a)))
      (dividedDiff3 a b c k * ((rayProbePlus 1 (1 - ρ) - a) * (rayProbeMinus 1 (1 - ρ) - a)))
    have h2 := norm_sub_le
      (b ^ k + (c - a) * dividedDiff b c k)
      (dividedDiff b c k * ((rayProbePlus 1 (1 - ρ) - a) + (rayProbeMinus 1 (1 - ρ) - a)))
    have hcomb : ρ ^ (k - 2) + 4 * (1 - ρ) * ((k : ℝ) * ρ ^ (k - 2)) +
        ((k : ℝ) * ρ ^ (k - 2)) * (4 * (1 - ρ)) +
        (((k : ℝ) ^ 2 / 2) * ρ ^ (k - 2)) * (4 * (1 - ρ) ^ 2) =
        ρ ^ (k - 2) * (1 + 8 * ((k : ℝ) * (1 - ρ)) + 2 * ((k : ℝ) * (1 - ρ)) ^ 2) := by ring
    linarith
  have hphi_prod : ∀ zp zw : ℂ,
      ‖zw - a‖ ≤ 2 * (1 - ρ) → ‖zp - a‖ ≤ 2 * (1 - ρ) →
      ‖zp - b‖ ≤ 6 * (1 - ρ) → ‖zp - c‖ ≤ 6 * (1 - ρ) →
      ‖cubicPhi a b c k zw‖ * (‖zp - a‖ * ‖zp - b‖ * ‖zp - c‖) ≤
        (ρ ^ (k - 2) * ((k : ℝ) + (k : ℝ) ^ 2 * (1 - ρ))) * (72 * (1 - ρ) ^ 3) := by
    intro zp zw hzw hpa hpb hpc
    have hphi : ‖cubicPhi a b c k zw‖ ≤ ρ ^ (k - 2) * ((k : ℝ) + (k : ℝ) ^ 2 * (1 - ρ)) := by
      unfold cubicPhi
      calc ‖dividedDiff b c k - dividedDiff3 a b c k * (zw - a)‖
          ≤ ‖dividedDiff b c k‖ + ‖dividedDiff3 a b c k‖ * ‖zw - a‖ := by
            rw [← norm_mul]; exact norm_sub_le _ _
        _ ≤ (k : ℝ) * ρ ^ (k - 2) + (((k : ℝ) ^ 2 / 2) * ρ ^ (k - 2)) * (2 * (1 - ρ)) :=
            add_le_add hdd1 (mul_le_mul hdd2 hzw (norm_nonneg _) (by positivity))
        _ = ρ ^ (k - 2) * ((k : ℝ) + (k : ℝ) ^ 2 * (1 - ρ)) := by ring
    have hp12 : ‖zp - a‖ * ‖zp - b‖ ≤ 12 * (1 - ρ) ^ 2 := by
      calc ‖zp - a‖ * ‖zp - b‖ ≤ (2 * (1 - ρ)) * (6 * (1 - ρ)) :=
            mul_le_mul hpa hpb (norm_nonneg _) (by positivity)
        _ = 12 * (1 - ρ) ^ 2 := by ring
    have hp123 : ‖zp - a‖ * ‖zp - b‖ * ‖zp - c‖ ≤ 72 * (1 - ρ) ^ 3 := by
      calc ‖zp - a‖ * ‖zp - b‖ * ‖zp - c‖ ≤ (12 * (1 - ρ) ^ 2) * (6 * (1 - ρ)) :=
            mul_le_mul hp12 hpc (norm_nonneg _) (by positivity)
        _ = 72 * (1 - ρ) ^ 3 := by ring
    exact mul_le_mul hphi hp123
      (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) (by positivity)
  have hr1 := hphi_prod (rayProbePlus 1 (1 - ρ)) (rayProbeMinus 1 (1 - ρ)) hz2a hz1a hz1b hz1c
  have hr2 := hphi_prod (rayProbeMinus 1 (1 - ρ)) (rayProbePlus 1 (1 - ρ)) hz1a hz2a hz2b hz2c
  have hray := norm_pow_le_ray_two_point hfac hK1 hA he1 hs (k := k)
  have hks2 : ((k : ℝ) * (1 - ρ)) ^ 2 ≤ ((k : ℝ) * (1 - ρ) / ρ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hks_le_u 2
  have hsum_le : ‖cubicPsi a b c k (rayProbePlus 1 (1 - ρ)) (rayProbeMinus 1 (1 - ρ))‖ +
      (2 / (1 - ρ) ^ 2) *
        (‖cubicPhi a b c k (rayProbeMinus 1 (1 - ρ))‖ *
            (‖rayProbePlus 1 (1 - ρ) - a‖ * ‖rayProbePlus 1 (1 - ρ) - b‖ *
              ‖rayProbePlus 1 (1 - ρ) - c‖) +
          ‖cubicPhi a b c k (rayProbePlus 1 (1 - ρ))‖ *
            (‖rayProbeMinus 1 (1 - ρ) - a‖ * ‖rayProbeMinus 1 (1 - ρ) - b‖ *
              ‖rayProbeMinus 1 (1 - ρ) - c‖)) ≤
      ρ ^ (k - 2) * (1 + 296 * ((k : ℝ) * (1 - ρ) / ρ) + 290 * ((k : ℝ) * (1 - ρ) / ρ) ^ 2) := by
    have hres : (2 / (1 - ρ) ^ 2) *
        (‖cubicPhi a b c k (rayProbeMinus 1 (1 - ρ))‖ *
            (‖rayProbePlus 1 (1 - ρ) - a‖ * ‖rayProbePlus 1 (1 - ρ) - b‖ *
              ‖rayProbePlus 1 (1 - ρ) - c‖) +
          ‖cubicPhi a b c k (rayProbePlus 1 (1 - ρ))‖ *
            (‖rayProbeMinus 1 (1 - ρ) - a‖ * ‖rayProbeMinus 1 (1 - ρ) - b‖ *
              ‖rayProbeMinus 1 (1 - ρ) - c‖)) ≤
        ρ ^ (k - 2) * (288 * ((k : ℝ) * (1 - ρ)) + 288 * ((k : ℝ) * (1 - ρ)) ^ 2) := by
      calc (2 / (1 - ρ) ^ 2) *
            (‖cubicPhi a b c k (rayProbeMinus 1 (1 - ρ))‖ *
                (‖rayProbePlus 1 (1 - ρ) - a‖ * ‖rayProbePlus 1 (1 - ρ) - b‖ *
                  ‖rayProbePlus 1 (1 - ρ) - c‖) +
              ‖cubicPhi a b c k (rayProbePlus 1 (1 - ρ))‖ *
                (‖rayProbeMinus 1 (1 - ρ) - a‖ * ‖rayProbeMinus 1 (1 - ρ) - b‖ *
                  ‖rayProbeMinus 1 (1 - ρ) - c‖))
          ≤ (2 / (1 - ρ) ^ 2) *
              (2 * ((ρ ^ (k - 2) * ((k : ℝ) + (k : ℝ) ^ 2 * (1 - ρ))) * (72 * (1 - ρ) ^ 3))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ρ ^ (k - 2) * (288 * ((k : ℝ) * (1 - ρ)) + 288 * ((k : ℝ) * (1 - ρ)) ^ 2) := by
            field_simp [hs.ne']; ring
    have h1 : 1 + 8 * ((k : ℝ) * (1 - ρ)) + 2 * ((k : ℝ) * (1 - ρ)) ^ 2 +
        (288 * ((k : ℝ) * (1 - ρ)) + 288 * ((k : ℝ) * (1 - ρ)) ^ 2) ≤
        1 + 296 * ((k : ℝ) * (1 - ρ) / ρ) + 290 * ((k : ℝ) * (1 - ρ) / ρ) ^ 2 := by linarith
    calc ‖cubicPsi a b c k (rayProbePlus 1 (1 - ρ)) (rayProbeMinus 1 (1 - ρ))‖ +
          (2 / (1 - ρ) ^ 2) *
            (‖cubicPhi a b c k (rayProbeMinus 1 (1 - ρ))‖ *
                (‖rayProbePlus 1 (1 - ρ) - a‖ * ‖rayProbePlus 1 (1 - ρ) - b‖ *
                  ‖rayProbePlus 1 (1 - ρ) - c‖) +
              ‖cubicPhi a b c k (rayProbePlus 1 (1 - ρ))‖ *
                (‖rayProbeMinus 1 (1 - ρ) - a‖ * ‖rayProbeMinus 1 (1 - ρ) - b‖ *
                  ‖rayProbeMinus 1 (1 - ρ) - c‖))
        ≤ ρ ^ (k - 2) * (1 + 8 * ((k : ℝ) * (1 - ρ)) + 2 * ((k : ℝ) * (1 - ρ)) ^ 2) +
            ρ ^ (k - 2) * (288 * ((k : ℝ) * (1 - ρ)) + 288 * ((k : ℝ) * (1 - ρ)) ^ 2) :=
          add_le_add hpsi hres
      _ = ρ ^ (k - 2) * (1 + 8 * ((k : ℝ) * (1 - ρ)) + 2 * ((k : ℝ) * (1 - ρ)) ^ 2 +
            (288 * ((k : ℝ) * (1 - ρ)) + 288 * ((k : ℝ) * (1 - ρ)) ^ 2)) := by ring
      _ ≤ ρ ^ (k - 2) * (1 + 296 * ((k : ℝ) * (1 - ρ) / ρ) + 290 * ((k : ℝ) * (1 - ρ) / ρ) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hρ0.le _)
  have hρ_eq : ρ = (k : ℝ) / ((k : ℝ) + ((k : ℝ) * (1 - ρ) / ρ)) := by
    have hku : (k : ℝ) + (k : ℝ) * (1 - ρ) / ρ = (k : ℝ) / ρ := by
      field_simp [hρ0.ne']; ring
    rw [hku]; field_simp [hk_pos.ne', hρ0.ne']
  have hρ_decay : ρ ^ (k - 2) ≤ 900 / ((k : ℝ) * (1 - ρ) / ρ) ^ 6 := by
    conv_lhs => rw [hρ_eq]
    exact inv_one_add_div_pow_le (by linarith) hk200 le_rfl
  have hcoeff : ρ ^ (k - 2) *
      (1 + 296 * ((k : ℝ) * (1 - ρ) / ρ) + 290 * ((k : ℝ) * (1 - ρ) / ρ) ^ 2) ≤ 27 / 4 := by
    generalize (k : ℝ) * (1 - ρ) / ρ = u at hu28 hρ_decay ⊢
    have hu_poly : 1 + 296 * u + 290 * u ^ 2 ≤ 301 * u ^ 2 := by nlinarith
    have hu4 : (614656 : ℝ) * u ^ 2 ≤ u ^ 6 := by
      have h4 : (614656 : ℝ) ≤ u ^ 4 :=
        (by norm_num : (614656 : ℝ) ≤ (28 : ℝ) ^ 4).trans
          (pow_le_pow_left₀ (by norm_num) hu28 4)
      calc (614656 : ℝ) * u ^ 2 = u ^ 2 * 614656 := by ring
        _ ≤ u ^ 2 * u ^ 4 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = u ^ 6 := by ring
    calc ρ ^ (k - 2) * (1 + 296 * u + 290 * u ^ 2)
        ≤ (900 / u ^ 6) * (301 * u ^ 2) :=
          mul_le_mul hρ_decay hu_poly (by positivity) (by positivity)
      _ ≤ 27 / 4 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < u ^ 6)]
          linarith
  exact hray.trans (mul_le_mul_of_nonneg_right (hsum_le.trans hcoeff) hK0)

/-- Master two-point bound when `(x₁, x₂)` are `2s`-clustered near `e` (`‖e - x₁‖ ≤ 5s`) and `x₃`
is separated from both (`s ≤ ‖x₃ - x₁‖`, `(1/2) ‖x₃ - x₁‖ ≤ ‖x₃ - x₂‖`). -/
private theorem norm_pow_le_two_point_clustered_far
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {x₁ x₂ x₃ e : ℂ} {K ρ r₁₂ s : ℝ} {k : ℕ}
    (hfac : (A - x₁ • (1 : E →L[ℂ] E)) * (A - x₂ • (1 : E →L[ℂ] E)) *
      (A - x₃ • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K)
    (hr₁₂_0 : 0 ≤ r₁₂) (hr₁₂_ρ : r₁₂ ≤ ρ)
    (hx₁ : ‖x₁‖ ≤ r₁₂) (hx₂ : ‖x₂‖ ≤ r₁₂) (hx₃ : ‖x₃‖ ≤ ρ)
    (he : ‖e‖ = 1) (hs : 0 < s)
    (hex₁ : ‖e - x₁‖ ≤ 5 * s) (hx₁₂ : ‖x₁ - x₂‖ ≤ 2 * s)
    (hsD : s ≤ ‖x₃ - x₁‖) (hD₂₃ : (1 / 2 : ℝ) * ‖x₃ - x₁‖ ≤ ‖x₃ - x₂‖) :
    ‖A ^ k‖ ≤ (37829 * ρ ^ k + 8100 * ((k : ℝ) * s) * r₁₂ ^ (k - 1)) * K := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hρ0 : 0 ≤ ρ := hr₁₂_0.trans hr₁₂_ρ
  have hD_pos : 0 < ‖x₃ - x₁‖ := lt_of_lt_of_le hs hsD
  have hx₂_ρ : ‖x₂‖ ≤ ρ := hx₂.trans hr₁₂_ρ
  have hD_dd23 : ‖x₃ - x₁‖ * ‖dividedDiff x₂ x₃ k‖ ≤ 4 * ρ ^ k := by
    have hmul := congrArg norm (mul_dividedDiff x₂ x₃ k)
    rw [norm_mul, norm_sub_rev] at hmul
    have hrhs : ‖x₂ ^ k - x₃ ^ k‖ ≤ 2 * ρ ^ k := by
      calc ‖x₂ ^ k - x₃ ^ k‖ ≤ ‖x₂ ^ k‖ + ‖x₃ ^ k‖ := norm_sub_le _ _
        _ = ‖x₂‖ ^ k + ‖x₃‖ ^ k := by rw [norm_pow, norm_pow]
        _ ≤ ρ ^ k + ρ ^ k :=
            add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx₂_ρ k)
              (pow_le_pow_left₀ (norm_nonneg _) hx₃ k)
        _ = 2 * ρ ^ k := by ring
    have h1 : ((1 / 2 : ℝ) * ‖x₃ - x₁‖) * ‖dividedDiff x₂ x₃ k‖ ≤
        ‖x₃ - x₂‖ * ‖dividedDiff x₂ x₃ k‖ :=
      mul_le_mul_of_nonneg_right hD₂₃ (norm_nonneg _)
    linarith
  have hs_dd23 : s * ‖dividedDiff x₂ x₃ k‖ ≤ 4 * ρ ^ k :=
    (mul_le_mul_of_nonneg_right hsD (norm_nonneg _)).trans hD_dd23
  have hD_dd3 : ‖x₃ - x₁‖ * ‖dividedDiff3 x₁ x₂ x₃ k‖ ≤
      ‖dividedDiff x₂ x₃ k‖ + (k : ℝ) * r₁₂ ^ (k - 1) := by
    have h31 : (x₃ - x₁) * dividedDiff3 x₁ x₂ x₃ k =
        dividedDiff x₂ x₃ k - dividedDiff x₁ x₂ k := by
      have h := mul_dividedDiff3 x₃ x₂ x₁ k
      rw [dividedDiff_comm x₃ x₂ k, dividedDiff_comm x₂ x₁ k,
        dividedDiff3_swap13 x₃ x₂ x₁ k] at h
      exact h
    have hnorm := congrArg norm h31
    rw [norm_mul] at hnorm
    have hdd12 : ‖dividedDiff x₁ x₂ k‖ ≤ (k : ℝ) * r₁₂ ^ (k - 1) :=
      norm_dividedDiff_le_mul hx₁ hx₂ k
    have hsub := norm_sub_le (dividedDiff x₂ x₃ k) (dividedDiff x₁ x₂ k)
    linarith
  have hsD_dd3 : s * ‖x₃ - x₁‖ * ‖dividedDiff3 x₁ x₂ x₃ k‖ ≤
      4 * ρ ^ k + ((k : ℝ) * s) * r₁₂ ^ (k - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hD_dd3 hs.le
    calc s * ‖x₃ - x₁‖ * ‖dividedDiff3 x₁ x₂ x₃ k‖
        = s * (‖x₃ - x₁‖ * ‖dividedDiff3 x₁ x₂ x₃ k‖) := by ring
      _ ≤ s * (‖dividedDiff x₂ x₃ k‖ + (k : ℝ) * r₁₂ ^ (k - 1)) := hmul
      _ = s * ‖dividedDiff x₂ x₃ k‖ + ((k : ℝ) * s) * r₁₂ ^ (k - 1) := by ring
      _ ≤ 4 * ρ ^ k + ((k : ℝ) * s) * r₁₂ ^ (k - 1) := by linarith
  have hs2_dd3 : s ^ 2 * ‖dividedDiff3 x₁ x₂ x₃ k‖ ≤
      4 * ρ ^ k + ((k : ℝ) * s) * r₁₂ ^ (k - 1) := by
    have hle : s ^ 2 ≤ s * ‖x₃ - x₁‖ := by rw [sq]; exact mul_le_mul_of_nonneg_left hsD hs.le
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans hsD_dd3
  have hz1_x1 : ‖rayProbePlus e s - x₁‖ ≤ 6 * s := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (rayProbePlus e s) e x₁
    have h2 := norm_rayProbePlus_sub_self he hs
    linarith
  have hz2_x1 : ‖rayProbeMinus e s - x₁‖ ≤ 6 * s := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (rayProbeMinus e s) e x₁
    have h2 := norm_rayProbeMinus_sub_self he hs
    linarith
  have hz1_x2 : ‖rayProbePlus e s - x₂‖ ≤ 8 * s := by
    have := norm_sub_le_norm_sub_add_norm_sub (rayProbePlus e s) x₁ x₂; linarith
  have hz2_x2 : ‖rayProbeMinus e s - x₂‖ ≤ 8 * s := by
    have := norm_sub_le_norm_sub_add_norm_sub (rayProbeMinus e s) x₁ x₂; linarith
  have hz1_x3 : ‖rayProbePlus e s - x₃‖ ≤ 7 * ‖x₃ - x₁‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (rayProbePlus e s) x₁ x₃
    rw [norm_sub_rev x₁ x₃] at h; linarith
  have hz2_x3 : ‖rayProbeMinus e s - x₃‖ ≤ 7 * ‖x₃ - x₁‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (rayProbeMinus e s) x₁ x₃
    rw [norm_sub_rev x₁ x₃] at h; linarith
  have hpsi : ‖cubicPsi x₁ x₂ x₃ k (rayProbePlus e s) (rayProbeMinus e s)‖ ≤
      197 * ρ ^ k + 36 * ((k : ℝ) * s) * r₁₂ ^ (k - 1) := by
    unfold cubicPsi
    have hxk : ‖x₂ ^ k‖ ≤ ρ ^ k := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx₂_ρ k
    have ht1 : ‖x₂ ^ k + (x₃ - x₁) * dividedDiff x₂ x₃ k‖ ≤ 5 * ρ ^ k := by
      have h1 := norm_add_le (x₂ ^ k) ((x₃ - x₁) * dividedDiff x₂ x₃ k)
      rw [norm_mul] at h1; linarith
    have ht2 : ‖dividedDiff x₂ x₃ k *
        ((rayProbePlus e s - x₁) + (rayProbeMinus e s - x₁))‖ ≤ 48 * ρ ^ k := by
      rw [norm_mul]
      have hsum : ‖(rayProbePlus e s - x₁) + (rayProbeMinus e s - x₁)‖ ≤ 12 * s := by
        linarith [norm_add_le (rayProbePlus e s - x₁) (rayProbeMinus e s - x₁)]
      have hm := mul_le_mul_of_nonneg_left hsum (norm_nonneg (dividedDiff x₂ x₃ k))
      linarith
    have ht3 : ‖dividedDiff3 x₁ x₂ x₃ k *
        ((rayProbePlus e s - x₁) * (rayProbeMinus e s - x₁))‖ ≤
        144 * ρ ^ k + 36 * ((k : ℝ) * s) * r₁₂ ^ (k - 1) := by
      rw [norm_mul, norm_mul]
      have hprod : ‖rayProbePlus e s - x₁‖ * ‖rayProbeMinus e s - x₁‖ ≤ 36 * s ^ 2 := by
        calc ‖rayProbePlus e s - x₁‖ * ‖rayProbeMinus e s - x₁‖ ≤ (6 * s) * (6 * s) :=
              mul_le_mul hz1_x1 hz2_x1 (norm_nonneg _) (by positivity)
          _ = 36 * s ^ 2 := by ring
      have hm := mul_le_mul_of_nonneg_left hprod (norm_nonneg (dividedDiff3 x₁ x₂ x₃ k))
      linarith
    have htri1 := norm_add_le
      ((x₂ ^ k + (x₃ - x₁) * dividedDiff x₂ x₃ k) -
        dividedDiff x₂ x₃ k * ((rayProbePlus e s - x₁) + (rayProbeMinus e s - x₁)))
      (dividedDiff3 x₁ x₂ x₃ k * ((rayProbePlus e s - x₁) * (rayProbeMinus e s - x₁)))
    have htri2 := norm_sub_le
      (x₂ ^ k + (x₃ - x₁) * dividedDiff x₂ x₃ k)
      (dividedDiff x₂ x₃ k * ((rayProbePlus e s - x₁) + (rayProbeMinus e s - x₁)))
    linarith
  have hphi_prod : ∀ zp zw : ℂ,
      ‖zw - x₁‖ ≤ 6 * s → ‖zp - x₁‖ ≤ 6 * s → ‖zp - x₂‖ ≤ 8 * s → ‖zp - x₃‖ ≤ 7 * ‖x₃ - x₁‖ →
      (2 / s ^ 2) * (‖cubicPhi x₁ x₂ x₃ k zw‖ * (‖zp - x₁‖ * ‖zp - x₂‖ * ‖zp - x₃‖)) ≤
        18816 * ρ ^ k + 4032 * ((k : ℝ) * s) * r₁₂ ^ (k - 1) := by
    intro zp zw hzw hzp1 hzp2 hzp3
    have hp123 : ‖zp - x₁‖ * ‖zp - x₂‖ * ‖zp - x₃‖ ≤ 336 * s ^ 2 * ‖x₃ - x₁‖ := by
      have hp12 : ‖zp - x₁‖ * ‖zp - x₂‖ ≤ 48 * s ^ 2 := by
        calc ‖zp - x₁‖ * ‖zp - x₂‖ ≤ (6 * s) * (8 * s) :=
              mul_le_mul hzp1 hzp2 (norm_nonneg _) (by positivity)
          _ = 48 * s ^ 2 := by ring
      calc ‖zp - x₁‖ * ‖zp - x₂‖ * ‖zp - x₃‖ ≤ (48 * s ^ 2) * (7 * ‖x₃ - x₁‖) :=
            mul_le_mul hp12 hzp3 (norm_nonneg _) (by positivity)
        _ = 336 * s ^ 2 * ‖x₃ - x₁‖ := by ring
    have hphi_le : ‖cubicPhi x₁ x₂ x₃ k zw‖ ≤
        ‖dividedDiff x₂ x₃ k‖ + 6 * s * ‖dividedDiff3 x₁ x₂ x₃ k‖ := by
      unfold cubicPhi
      have hsub := norm_sub_le (dividedDiff x₂ x₃ k) (dividedDiff3 x₁ x₂ x₃ k * (zw - x₁))
      rw [norm_mul] at hsub
      have hm := mul_le_mul_of_nonneg_left hzw (norm_nonneg (dividedDiff3 x₁ x₂ x₃ k))
      linarith
    calc (2 / s ^ 2) * (‖cubicPhi x₁ x₂ x₃ k zw‖ * (‖zp - x₁‖ * ‖zp - x₂‖ * ‖zp - x₃‖))
        ≤ (2 / s ^ 2) * ((‖dividedDiff x₂ x₃ k‖ + 6 * s * ‖dividedDiff3 x₁ x₂ x₃ k‖) *
            (336 * s ^ 2 * ‖x₃ - x₁‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hphi_le hp123
              (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
              (by positivity))
            (by positivity)
      _ = 672 * (‖x₃ - x₁‖ * ‖dividedDiff x₂ x₃ k‖) +
            4032 * (s * ‖x₃ - x₁‖ * ‖dividedDiff3 x₁ x₂ x₃ k‖) := by
          field_simp [hs.ne']; ring
      _ ≤ 672 * (4 * ρ ^ k) + 4032 * (4 * ρ ^ k + ((k : ℝ) * s) * r₁₂ ^ (k - 1)) := by linarith
      _ = 18816 * ρ ^ k + 4032 * ((k : ℝ) * s) * r₁₂ ^ (k - 1) := by ring
  have hr1 := hphi_prod (rayProbePlus e s) (rayProbeMinus e s) hz2_x1 hz1_x1 hz1_x2 hz1_x3
  have hr2 := hphi_prod (rayProbeMinus e s) (rayProbePlus e s) hz1_x1 hz2_x1 hz2_x2 hz2_x3
  have hray := norm_pow_le_ray_two_point hfac hK1 hA he hs (k := k)
  have htot : ‖cubicPsi x₁ x₂ x₃ k (rayProbePlus e s) (rayProbeMinus e s)‖ +
      (2 / s ^ 2) *
        (‖cubicPhi x₁ x₂ x₃ k (rayProbeMinus e s)‖ *
            (‖rayProbePlus e s - x₁‖ * ‖rayProbePlus e s - x₂‖ * ‖rayProbePlus e s - x₃‖) +
          ‖cubicPhi x₁ x₂ x₃ k (rayProbePlus e s)‖ *
            (‖rayProbeMinus e s - x₁‖ * ‖rayProbeMinus e s - x₂‖ * ‖rayProbeMinus e s - x₃‖)) ≤
      37829 * ρ ^ k + 8100 * ((k : ℝ) * s) * r₁₂ ^ (k - 1) := by
    rw [mul_add]; linarith
  exact hray.trans (mul_le_mul_of_nonneg_right htot hK0)

private theorem clustered_rhs_le_same_scale {ρ : ℝ} {k : ℕ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hk200 : 200 ≤ k)
    (hu28 : 28 ≤ (k : ℝ) * (1 - ρ) / ρ) :
    37829 * ρ ^ k + 8100 * ((k : ℝ) * (1 - ρ)) * ρ ^ (k - 1) ≤ 27 / 4 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hρ_eq : ρ = (k : ℝ) / ((k : ℝ) + ((k : ℝ) * (1 - ρ) / ρ)) := by
    have hku : (k : ℝ) + (k : ℝ) * (1 - ρ) / ρ = (k : ℝ) / ρ := by
      field_simp [hρ0.ne']; ring
    rw [hku]; field_simp [hk_pos.ne', hρ0.ne']
  have hd_k : ρ ^ k ≤ 900 / ((k : ℝ) * (1 - ρ) / ρ) ^ 6 := by
    conv_lhs => rw [hρ_eq]
    exact inv_one_add_div_pow_le (by linarith) hk200 (by omega)
  have hd_k1 : ρ ^ (k - 1) ≤ 900 / ((k : ℝ) * (1 - ρ) / ρ) ^ 6 := by
    conv_lhs => rw [hρ_eq]
    exact inv_one_add_div_pow_le (by linarith) hk200 (by omega)
  have hks_le_u : (k : ℝ) * (1 - ρ) ≤ (k : ℝ) * (1 - ρ) / ρ := by
    rw [le_div_iff₀ hρ0]; nlinarith [mul_pos hk_pos (by linarith : 0 < 1 - ρ)]
  have ht2 : ((k : ℝ) * (1 - ρ)) * ρ ^ (k - 1) ≤
      ((k : ℝ) * (1 - ρ) / ρ) * (900 / ((k : ℝ) * (1 - ρ) / ρ) ^ 6) :=
    mul_le_mul hks_le_u hd_k1 (pow_nonneg hρ0.le _) (by linarith)
  generalize (k : ℝ) * (1 - ρ) / ρ = u at hu28 hd_k ht2 ⊢
  have hu5 : (17210368 : ℝ) * u ≤ u ^ 6 := by
    have h5 : (17210368 : ℝ) ≤ u ^ 5 :=
      (by norm_num : (17210368 : ℝ) ≤ (28 : ℝ) ^ 5).trans
        (pow_le_pow_left₀ (by norm_num) hu28 5)
    calc (17210368 : ℝ) * u = u * 17210368 := by ring
      _ ≤ u * u ^ 5 := mul_le_mul_of_nonneg_left h5 (by linarith)
      _ = u ^ 6 := by ring
  have hcomb : 37829 * (900 / u ^ 6) + 8100 * (u * (900 / u ^ 6)) ≤ 27 / 4 := by
    have heq : 37829 * (900 / u ^ 6) + 8100 * (u * (900 / u ^ 6)) =
        (34046100 + 7290000 * u) / u ^ 6 := by ring
    rw [heq, div_le_iff₀ (by positivity : 0 < u ^ 6)]
    linarith
  linarith

private theorem clustered_rhs_le_deep_c {ρ s : ℝ} {k : ℕ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hk200 : 200 ≤ k)
    (hu28 : 28 ≤ (k : ℝ) * (1 - ρ) / ρ)
    (hs_ρ : s ≤ ρ) (hs_4 : 4 * (1 - ρ) ≤ s) :
    37829 * ρ ^ k + 8100 * ((k : ℝ) * s) * (ρ - s / 2) ^ (k - 1) ≤ 27 / 4 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hs_pos : 0 < s := by linarith
  have h1 : 37829 * ρ ^ k ≤ 1 := by
    have hρ_eq : ρ = (k : ℝ) / ((k : ℝ) + ((k : ℝ) * (1 - ρ) / ρ)) := by
      have hku : (k : ℝ) + (k : ℝ) * (1 - ρ) / ρ = (k : ℝ) / ρ := by
        field_simp [hρ0.ne']; ring
      rw [hku]; field_simp [hk_pos.ne', hρ0.ne']
    have hd_k : ρ ^ k ≤ 900 / ((k : ℝ) * (1 - ρ) / ρ) ^ 6 := by
      conv_lhs => rw [hρ_eq]
      exact inv_one_add_div_pow_le (by linarith) hk200 (by omega)
    generalize (k : ℝ) * (1 - ρ) / ρ = u at hu28 hd_k
    have hu6 : (481890304 : ℝ) ≤ u ^ 6 :=
      (by norm_num : (481890304 : ℝ) ≤ (28 : ℝ) ^ 6).trans
        (pow_le_pow_left₀ (by norm_num) hu28 6)
    have hdiv : 37829 * (900 / u ^ 6) ≤ 1 := by
      rw [show 37829 * (900 / u ^ 6) = 34046100 / u ^ 6 by ring,
        div_le_iff₀ (by positivity : 0 < u ^ 6)]
      linarith
    linarith
  have h2 : 8100 * ((k : ℝ) * s) * (ρ - s / 2) ^ (k - 1) ≤ 1 := by
    have hv_ge : 56 ≤ (k : ℝ) * s / (2 * ρ) := by
      have hmul : 2 * ((k : ℝ) * (1 - ρ) / ρ) ≤ (k : ℝ) * s / (2 * ρ) := by
        have hnum : 4 * ((k : ℝ) * (1 - ρ)) ≤ (k : ℝ) * s := by
          calc 4 * ((k : ℝ) * (1 - ρ)) = (k : ℝ) * (4 * (1 - ρ)) := by ring
            _ ≤ (k : ℝ) * s := mul_le_mul_of_nonneg_left hs_4 hk_pos.le
        rw [show 2 * ((k : ℝ) * (1 - ρ) / ρ) = (4 * ((k : ℝ) * (1 - ρ))) / (2 * ρ) by ring]
        exact div_le_div_of_nonneg_right hnum (by positivity)
      linarith
    have hv_le_k : (k : ℝ) * s / (2 * ρ) ≤ (k : ℝ) := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * ρ)]
      nlinarith
    have hbase : ρ - s / 2 ≤ 1 - ((k : ℝ) * s / (2 * ρ)) / (k : ℝ) := by
      have heq : ρ - s / 2 = ρ * (1 - ((k : ℝ) * s / (2 * ρ)) / (k : ℝ)) := by
        field_simp [hk_pos.ne', hρ0.ne']
      have hnn : 0 ≤ 1 - ((k : ℝ) * s / (2 * ρ)) / (k : ℝ) := by
        rw [sub_nonneg, div_le_one hk_pos]; exact hv_le_k
      rw [heq]; nlinarith
    have hpow : (ρ - s / 2) ^ (k - 1) ≤ 900 / ((k : ℝ) * s / (2 * ρ)) ^ 6 :=
      (pow_le_pow_left₀ (by linarith) hbase (k - 1)).trans
        (one_sub_div_pow_le (by linarith) hv_le_k hk200 (by omega))
    have hks_le : (k : ℝ) * s ≤ 2 * ((k : ℝ) * s / (2 * ρ)) := by
      have heq : (k : ℝ) * s = 2 * ρ * ((k : ℝ) * s / (2 * ρ)) := by
        field_simp [hρ0.ne']
      conv_lhs => rw [heq]
      nlinarith
    have hprod : ((k : ℝ) * s) * (ρ - s / 2) ^ (k - 1) ≤
        (2 * ((k : ℝ) * s / (2 * ρ))) * (900 / ((k : ℝ) * s / (2 * ρ)) ^ 6) :=
      mul_le_mul hks_le hpow (pow_nonneg (by linarith) _) (by linarith)
    generalize (k : ℝ) * s / (2 * ρ) = v at hv_ge hprod
    have hv5 : (550731776 : ℝ) * v ≤ v ^ 6 := by
      have h5 : (550731776 : ℝ) ≤ v ^ 5 :=
        (by norm_num : (550731776 : ℝ) ≤ (56 : ℝ) ^ 5).trans
          (pow_le_pow_left₀ (by norm_num) hv_ge 5)
      calc (550731776 : ℝ) * v = v * 550731776 := by ring
        _ ≤ v * v ^ 5 := mul_le_mul_of_nonneg_left h5 (by linarith)
        _ = v ^ 6 := by ring
    have hdiv : 8100 * ((2 * v) * (900 / v ^ 6)) ≤ 1 := by
      rw [show 8100 * ((2 * v) * (900 / v ^ 6)) = (14580000 * v) / v ^ 6 by ring,
        div_le_iff₀ (by positivity : 0 < v ^ 6)]
      linarith
    linarith
  linarith

/-- Cases 2 & 3 (`200 ≤ k`, `28 ≤ u`, `4 * (1 - ρ) < ‖a - c‖`, and either `‖a - b‖ ≤ 2 * (1 - ρ)`
or `‖b - c‖ ≤ 2 * (1 - ρ)`): master clustered two-point bound gives `‖A ^ k‖ ≤ (27 / 4) * K`. -/
private theorem norm_pow_le_cases2_and_3
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {a b c : ℂ} {K ρ : ℝ} {k : ℕ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) *
      (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ha_eq : a = (ρ : ℂ)) (hb : ‖b‖ ≤ ρ) (hc : ‖c‖ ≤ ρ)
    (hk200 : 200 ≤ k) (hu28 : 28 ≤ (k : ℝ) * (1 - ρ) / ρ)
    (hdc : 4 * (1 - ρ) < ‖a - c‖)
    (hclus : ‖a - b‖ ≤ 2 * (1 - ρ) ∨ ‖b - c‖ ≤ 2 * (1 - ρ)) :
    ‖A ^ k‖ ≤ (27 / 4) * K := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hs0 : 0 < 1 - ρ := by linarith
  have ha_norm : ‖a‖ = ρ := by
    rw [ha_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
  rcases hclus with hdb | hdbc
  · -- Case 2: (x₁, x₂, x₃) = (a, b, c), e = 1, s = 1 - ρ, r₁₂ = ρ
    have h1a : ‖(1 : ℂ) - a‖ ≤ 5 * (1 - ρ) := by
      have : ‖(1 : ℂ) - a‖ = 1 - ρ := by
        rw [ha_eq]
        have : (1 : ℂ) - (ρ : ℂ) = ((1 - ρ : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
      linarith
    have hca : 1 - ρ ≤ ‖c - a‖ := by rw [norm_sub_rev]; linarith
    have hcb : (1 / 2 : ℝ) * ‖c - a‖ ≤ ‖c - b‖ := by
      have htri := norm_sub_le_norm_sub_add_norm_sub c b a
      rw [norm_sub_rev b a] at htri
      rw [norm_sub_rev a c] at hdc
      linarith
    have hmain := norm_pow_le_two_point_clustered_far hfac hK1 hA hρ0.le le_rfl
      ha_norm.le hb hc norm_one hs0 h1a hdb hca hcb (k := k)
    exact hmain.trans
      (mul_le_mul_of_nonneg_right (clustered_rhs_le_same_scale hρ0 hρ1 hk200 hu28) hK0)
  · -- Case 3: (x₁, x₂, x₃) = (c, b, a), e = unitDir c
    have hfac' := cubic_fac_swap13 hfac
    have hec : ‖unitDir c‖ = 1 := norm_unitDir c
    have hec_sub : ‖unitDir c - c‖ = 1 - ‖c‖ := norm_unitDir_sub (hc.trans hρ1.le)
    have hcb : ‖c - b‖ ≤ 2 * (1 - ρ) := by rw [norm_sub_rev]; exact hdbc
    by_cases hc_near : ρ - ‖c‖ < 4 * (1 - ρ)
    · have hex1 : ‖unitDir c - c‖ ≤ 5 * (1 - ρ) := by linarith
      have hac : 1 - ρ ≤ ‖a - c‖ := by linarith
      have hab : (1 / 2 : ℝ) * ‖a - c‖ ≤ ‖a - b‖ := by
        have htri := norm_sub_le_norm_sub_add_norm_sub a b c
        linarith
      have hmain := norm_pow_le_two_point_clustered_far hfac' hK1 hA hρ0.le le_rfl
        hc hb ha_norm.le hec hs0 hex1 hcb hac hab (k := k)
      exact hmain.trans
        (mul_le_mul_of_nonneg_right (clustered_rhs_le_same_scale hρ0 hρ1 hk200 hu28) hK0)
    · have hs_4 : 4 * (1 - ρ) ≤ ρ - ‖c‖ := le_of_not_gt hc_near
      have hs_pos : 0 < ρ - ‖c‖ := by linarith
      have hs_ρ : ρ - ‖c‖ ≤ ρ := by linarith [norm_nonneg c]
      have hr12_0 : 0 ≤ ρ - (ρ - ‖c‖) / 2 := by linarith
      have hr12_ρ : ρ - (ρ - ‖c‖) / 2 ≤ ρ := by linarith
      have hxc : ‖c‖ ≤ ρ - (ρ - ‖c‖) / 2 := by linarith
      have hxb : ‖b‖ ≤ ρ - (ρ - ‖c‖) / 2 := by
        have htri : ‖b‖ ≤ ‖c‖ + ‖b - c‖ := by
          simpa using norm_add_le c (b - c)
        linarith
      have hex1 : ‖unitDir c - c‖ ≤ 5 * (ρ - ‖c‖) := by linarith
      have hx12 : ‖c - b‖ ≤ 2 * (ρ - ‖c‖) := by linarith
      have hsD : ρ - ‖c‖ ≤ ‖a - c‖ := by
        have htri := norm_sub_norm_le a c
        rw [ha_norm] at htri
        exact htri
      have hD23 : (1 / 2 : ℝ) * ‖a - c‖ ≤ ‖a - b‖ := by
        have htri := norm_sub_le_norm_sub_add_norm_sub a b c
        linarith
      have hmain := norm_pow_le_two_point_clustered_far hfac' hK1 hA hr12_0 hr12_ρ
        hxc hxb ha_norm.le hec hs_pos hex1 hx12 hsD hD23 (k := k)
      exact hmain.trans
        (mul_le_mul_of_nonneg_right
          (clustered_rhs_le_deep_c hρ0 hρ1 hk200 hu28 hs_ρ hs_4) hK0)

/-- Constant-sum reflection radius `R_ρ(x) = 1 + (1 - ρ)/2 + (ρ - ‖x‖)`. -/
private noncomputable def reflRad (ρ : ℝ) (x : ℂ) : ℝ :=
  1 + (1 - ρ) / 2 + (ρ - ‖x‖)

/-- Constant-sum exterior reflection probe `z_ρ(x) = R_ρ(x) * unitDir(x)`. -/
private noncomputable def reflProbe (ρ : ℝ) (x : ℂ) : ℂ :=
  (reflRad ρ x : ℂ) * unitDir x

private theorem norm_reflProbe {ρ : ℝ} {x : ℂ} (hρ1 : ρ < 1) (hx : ‖x‖ ≤ ρ) :
    ‖reflProbe ρ x‖ = reflRad ρ x := by
  have hpos : 0 < reflRad ρ x := by unfold reflRad; linarith
  unfold reflProbe
  rw [norm_mul, norm_unitDir, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]

private theorem norm_reflProbe_sub_self {ρ : ℝ} {x : ℂ} (hρ1 : ρ < 1) (hx : ‖x‖ ≤ ρ) :
    ‖reflProbe ρ x - x‖ = (3 / 2 : ℝ) * (1 - ρ) + 2 * (ρ - ‖x‖) := by
  have hrew : reflProbe ρ x - x = (((reflRad ρ x - ‖x‖ : ℝ)) : ℂ) * unitDir x := by
    calc reflProbe ρ x - x
        = (reflRad ρ x : ℂ) * unitDir x - (‖x‖ : ℂ) * unitDir x := by
          unfold reflProbe; rw [norm_mul_unitDir]
      _ = (((reflRad ρ x - ‖x‖ : ℝ)) : ℂ) * unitDir x := by push_cast; ring
  have hdiff : reflRad ρ x - ‖x‖ = (3 / 2 : ℝ) * (1 - ρ) + 2 * (ρ - ‖x‖) := by
    unfold reflRad; ring
  have hpos : 0 < reflRad ρ x - ‖x‖ := by linarith
  rw [hrew, norm_mul, norm_unitDir, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hpos, hdiff]

private theorem norm_reflProbe_resolvent_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {K ρ : ℝ} {x : ℂ}
    (hA : IsKreissBounded A K) (hρ1 : ρ < 1) (hx : ‖x‖ ≤ ρ) :
    reflProbe ρ x ∈ resolventSet ℂ A ∧
      ‖reflProbe ρ x - x‖ * ‖resolvent A (reflProbe ρ x)‖ ≤ 3 * K := by
  have hn := norm_reflProbe hρ1 hx
  have hz1 : 1 < ‖reflProbe ρ x‖ := by rw [hn]; unfold reflRad; linarith
  obtain ⟨hmem, hkr⟩ := hA (reflProbe ρ x) hz1
  refine ⟨hmem, ?_⟩
  have hsub := norm_reflProbe_sub_self hρ1 hx
  have h3 : ‖reflProbe ρ x - x‖ ≤ 3 * (‖reflProbe ρ x‖ - 1) := by
    rw [hsub, hn]; unfold reflRad; linarith
  calc ‖reflProbe ρ x - x‖ * ‖resolvent A (reflProbe ρ x)‖
      ≤ (3 * (‖reflProbe ρ x‖ - 1)) * ‖resolvent A (reflProbe ρ x)‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ = 3 * ((‖reflProbe ρ x‖ - 1) * ‖resolvent A (reflProbe ρ x)‖) := by ring
    _ ≤ 3 * K := mul_le_mul_of_nonneg_left hkr (by norm_num)

/-- Distance-expanding property of the constant-sum reflection:
`‖x - y‖ ≤ ‖reflProbe ρ x - reflProbe ρ y‖` for all `‖x‖ ≤ ρ`, `‖y‖ ≤ ρ`. -/
private theorem norm_sub_le_norm_reflProbe_sub {ρ : ℝ} {x y : ℂ}
    (hρ1 : ρ < 1) (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) :
    ‖x - y‖ ≤ ‖reflProbe ρ x - reflProbe ρ y‖ := by
  have hsq : ‖x - y‖ ^ 2 ≤ ‖reflProbe ρ x - reflProbe ρ y‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have hux : Complex.normSq (unitDir x) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_unitDir, one_pow]
    have huy : Complex.normSq (unitDir y) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_unitDir, one_pow]
    rw [Complex.normSq_apply] at hux huy
    have hpolar : ∀ (α β : ℝ),
        Complex.normSq ((α : ℂ) * unitDir x - (β : ℂ) * unitDir y) =
          (α - β) ^ 2 + α * β *
            (((unitDir x).re - (unitDir y).re) ^ 2 + ((unitDir x).im - (unitDir y).im) ^ 2) := by
      intro α β
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      linear_combination (α ^ 2 - α * β) * hux + (β ^ 2 - α * β) * huy
    have hxy_eq : x - y = (‖x‖ : ℂ) * unitDir x - (‖y‖ : ℂ) * unitDir y := by
      rw [norm_mul_unitDir, norm_mul_unitDir]
    rw [hxy_eq, hpolar ‖x‖ ‖y‖]
    unfold reflProbe
    rw [hpolar (reflRad ρ x) (reflRad ρ y)]
    have hdiff_sq : (reflRad ρ x - reflRad ρ y) ^ 2 = (‖x‖ - ‖y‖) ^ 2 := by
      unfold reflRad; ring
    have hprod_le : ‖x‖ * ‖y‖ ≤ reflRad ρ x * reflRad ρ y := by
      have hRx : ‖x‖ ≤ reflRad ρ x := by unfold reflRad; linarith
      have hRy : ‖y‖ ≤ reflRad ρ y := by unfold reflRad; linarith
      exact mul_le_mul hRx hRy (norm_nonneg y) (by unfold reflRad; linarith)
    have hnn_ang : 0 ≤ ((unitDir x).re - (unitDir y).re) ^ 2 +
        ((unitDir x).im - (unitDir y).im) ^ 2 := by positivity
    rw [hdiff_sq]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hprod_le hnn_ang) _
  nlinarith [norm_nonneg (x - y), norm_nonneg (reflProbe ρ x - reflProbe ρ y)]

/-- Lagrange expansion of `cubicPsi` for pairwise distinct roots `a, b, c`. -/
private theorem cubicPsi_eq_lagrange {a b c : ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (k : ℕ) (zp zq : ℂ) :
    cubicPsi a b c k zp zq =
      a ^ k * ((zp - a) * (zq - a)) / ((a - b) * (a - c)) +
        b ^ k * ((zp - b) * (zq - b)) / ((b - a) * (b - c)) +
        c ^ k * ((zp - c) * (zq - c)) / ((c - a) * (c - b)) := by
  have hd_ab : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hd_ba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hd_ac : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hd_ca : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hd_bc : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hd_cb : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have hdd_bc : dividedDiff b c k = (b ^ k - c ^ k) / (b - c) := by
    rw [eq_div_iff hd_bc, mul_comm]; exact mul_dividedDiff b c k
  have hdd_ab : dividedDiff a b k = (a ^ k - b ^ k) / (a - b) := by
    rw [eq_div_iff hd_ab, mul_comm]; exact mul_dividedDiff a b k
  have hdd3 : dividedDiff3 a b c k = (dividedDiff b c k - dividedDiff a b k) / (c - a) := by
    rw [eq_div_iff hd_ca, mul_comm]
    have h := mul_dividedDiff3 c b a k
    rw [dividedDiff_comm c b k, dividedDiff_comm b a k, dividedDiff3_swap13 c b a k] at h
    exact h
  unfold cubicPsi
  rw [hdd3, hdd_bc, hdd_ab]
  field_simp [hd_ab, hd_ba, hd_ac, hd_ca, hd_bc, hd_cb]
  ring

private theorem refl_weight_decay {ρ : ℝ} {k : ℕ} {x : ℂ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hk200 : 200 ≤ k)
    (hu28 : 28 ≤ (k : ℝ) * (1 - ρ) / ρ) (hx : ‖x‖ ≤ ρ) :
    ‖x‖ ^ k * (5 + (ρ - ‖x‖) / (1 - ρ)) ^ 4 ≤ 1 / 20 := by
  by_cases hx0 : ‖x‖ = 0
  · rw [hx0, zero_pow (by omega : k ≠ 0), zero_mul]; norm_num
  · have hr_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hs_pos : 0 < 1 - ρ := by linarith
    set Δ : ℝ := (ρ - ‖x‖) / (1 - ρ)
    have hΔ0 : 0 ≤ Δ := div_nonneg (by linarith) hs_pos.le
    set u : ℝ := (k : ℝ) * (1 - ρ) / ρ
    have hu_pos : 0 < u := by linarith
    have h1_sub_r : 1 - ‖x‖ = (1 + Δ) * (1 - ρ) := by
      dsimp [Δ]; field_simp [hs_pos.ne']; ring
    have hv_pos : 0 < (1 + Δ) * u := mul_pos (by linarith) hu_pos
    have hr_le : ‖x‖ ≤ (k : ℝ) / ((k : ℝ) + (1 + Δ) * u) := by
      rw [le_div_iff₀ (by linarith : 0 < (k : ℝ) + (1 + Δ) * u)]
      have heq : ‖x‖ * ((k : ℝ) + (1 + Δ) * u) =
          (k : ℝ) * (‖x‖ + (‖x‖ / ρ) * (1 - ‖x‖)) := by
        dsimp [u]
        have h1 : (1 + Δ) * ((k : ℝ) * (1 - ρ) / ρ) = (k : ℝ) * ((1 + Δ) * (1 - ρ)) / ρ := by ring
        rw [h1, ← h1_sub_r]
        field_simp [hρ0.ne']
      rw [heq]
      have hdiv1 : ‖x‖ / ρ ≤ 1 := (div_le_one hρ0).mpr hx
      have hsub_le : ‖x‖ + (‖x‖ / ρ) * (1 - ‖x‖) ≤ 1 := by
        have hm : (‖x‖ / ρ) * (1 - ‖x‖) ≤ 1 * (1 - ‖x‖) :=
          mul_le_mul_of_nonneg_right hdiv1 (by linarith)
        linarith
      nlinarith
    have hpow : ‖x‖ ^ k ≤ 900 / ((1 + Δ) * u) ^ 6 :=
      (pow_le_pow_left₀ hr_pos.le hr_le k).trans (inv_one_add_div_pow_le hv_pos hk200 (by omega))
    have h5 : (5 + Δ) ^ 4 ≤ 625 * (1 + Δ) ^ 4 := by
      have hbase : 5 + Δ ≤ 5 * (1 + Δ) := by linarith
      calc (5 + Δ) ^ 4 ≤ (5 * (1 + Δ)) ^ 4 := pow_le_pow_left₀ (by linarith) hbase 4
        _ = 625 * (1 + Δ) ^ 4 := by ring
    have h1Δ2 : (1 : ℝ) ≤ (1 + Δ) ^ 2 := by nlinarith
    have hu6 : (481890304 : ℝ) ≤ u ^ 6 :=
      (by norm_num : (481890304 : ℝ) ≤ (28 : ℝ) ^ 6).trans
        (pow_le_pow_left₀ (by norm_num) hu28 6)
    calc ‖x‖ ^ k * (5 + Δ) ^ 4
        ≤ (900 / ((1 + Δ) * u) ^ 6) * (625 * (1 + Δ) ^ 4) :=
          mul_le_mul hpow h5 (by positivity) (by positivity)
      _ = 562500 / ((1 + Δ) ^ 2 * u ^ 6) := by
          rw [mul_pow]
          have h1Δ_ne : (1 + Δ) ≠ 0 := by linarith
          field_simp [h1Δ_ne, hu_pos.ne']; ring
      _ ≤ 1 / 20 := by
          rw [div_le_iff₀ (by positivity : 0 < (1 + Δ) ^ 2 * u ^ 6)]
          have : (481890304 : ℝ) ≤ (1 + Δ) ^ 2 * u ^ 6 := by nlinarith
          linarith

private theorem refl_single_node_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {x₁ x₂ x₃ : ℂ} {K ρ : ℝ} {k : ℕ}
    (hK0 : 0 ≤ K) (hA : IsKreissBounded A K)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hk200 : 200 ≤ k)
    (hu28 : 28 ≤ (k : ℝ) * (1 - ρ) / ρ)
    (hx₁ : ‖x₁‖ ≤ ρ) (hx₂ : ‖x₂‖ ≤ ρ) (hx₃ : ‖x₃‖ ≤ ρ)
    (hd₁₂ : 2 * (1 - ρ) < ‖x₁ - x₂‖) (hd₁₃ : 2 * (1 - ρ) < ‖x₁ - x₃‖)
    (hd₂₃ : 2 * (1 - ρ) < ‖x₂ - x₃‖) :
    ‖(cubicPsi x₁ x₂ x₃ k (reflProbe ρ x₂) (reflProbe ρ x₃) *
        ((reflProbe ρ x₁ - x₁) * (reflProbe ρ x₁ - x₂) * (reflProbe ρ x₁ - x₃)) /
          ((reflProbe ρ x₁ - reflProbe ρ x₂) * (reflProbe ρ x₁ - reflProbe ρ x₃))) •
        resolvent A (reflProbe ρ x₁)‖ ≤ (9 / 20) * K := by
  have hs_pos : 0 < 1 - ρ := by linarith
  have hne12 : x₁ ≠ x₂ := fun h => by rw [h, sub_self, norm_zero] at hd₁₂; linarith
  have hne13 : x₁ ≠ x₃ := fun h => by rw [h, sub_self, norm_zero] at hd₁₃; linarith
  have hne23 : x₂ ≠ x₃ := fun h => by rw [h, sub_self, norm_zero] at hd₂₃; linarith
  obtain ⟨_, hres1⟩ := norm_reflProbe_resolvent_le hA hρ1 hx₁
  have hexp12 := norm_sub_le_norm_reflProbe_sub hρ1 hx₁ hx₂
  have hexp13 := norm_sub_le_norm_reflProbe_sub hρ1 hx₁ hx₃
  have hden_ge : ‖x₁ - x₂‖ * ‖x₁ - x₃‖ ≤
      ‖reflProbe ρ x₁ - reflProbe ρ x₂‖ * ‖reflProbe ρ x₁ - reflProbe ρ x₃‖ :=
    mul_le_mul hexp12 hexp13 (norm_nonneg _) (norm_nonneg _)
  have hstep1 : ‖(cubicPsi x₁ x₂ x₃ k (reflProbe ρ x₂) (reflProbe ρ x₃) *
        ((reflProbe ρ x₁ - x₁) * (reflProbe ρ x₁ - x₂) * (reflProbe ρ x₁ - x₃)) /
          ((reflProbe ρ x₁ - reflProbe ρ x₂) * (reflProbe ρ x₁ - reflProbe ρ x₃))) •
        resolvent A (reflProbe ρ x₁)‖ ≤
      (‖cubicPsi x₁ x₂ x₃ k (reflProbe ρ x₂) (reflProbe ρ x₃)‖ *
        (‖reflProbe ρ x₁ - x₂‖ * ‖reflProbe ρ x₁ - x₃‖) /
          (‖x₁ - x₂‖ * ‖x₁ - x₃‖)) * (3 * K) := by
    rw [norm_smul, norm_div, norm_mul, norm_mul, norm_mul, norm_mul]
    have hrew : (‖cubicPsi x₁ x₂ x₃ k (reflProbe ρ x₂) (reflProbe ρ x₃)‖ *
        (‖reflProbe ρ x₁ - x₁‖ * ‖reflProbe ρ x₁ - x₂‖ * ‖reflProbe ρ x₁ - x₃‖) /
        (‖reflProbe ρ x₁ - reflProbe ρ x₂‖ * ‖reflProbe ρ x₁ - reflProbe ρ x₃‖)) *
        ‖resolvent A (reflProbe ρ x₁)‖ =
      (‖cubicPsi x₁ x₂ x₃ k (reflProbe ρ x₂) (reflProbe ρ x₃)‖ *
        (‖reflProbe ρ x₁ - x₂‖ * ‖reflProbe ρ x₁ - x₃‖) /
        (‖reflProbe ρ x₁ - reflProbe ρ x₂‖ * ‖reflProbe ρ x₁ - reflProbe ρ x₃‖)) *
        (‖reflProbe ρ x₁ - x₁‖ * ‖resolvent A (reflProbe ρ x₁)‖) := by ring
    rw [hrew]
    have hdiv : ‖cubicPsi x₁ x₂ x₃ k (reflProbe ρ x₂) (reflProbe ρ x₃)‖ *
        (‖reflProbe ρ x₁ - x₂‖ * ‖reflProbe ρ x₁ - x₃‖) /
        (‖reflProbe ρ x₁ - reflProbe ρ x₂‖ * ‖reflProbe ρ x₁ - reflProbe ρ x₃‖) ≤
      ‖cubicPsi x₁ x₂ x₃ k (reflProbe ρ x₂) (reflProbe ρ x₃)‖ *
        (‖reflProbe ρ x₁ - x₂‖ * ‖reflProbe ρ x₁ - x₃‖) /
        (‖x₁ - x₂‖ * ‖x₁ - x₃‖) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos (by linarith) (by linarith)) hden_ge
    exact mul_le_mul hdiv hres1 (by positivity) (by positivity)
  -- Local ratio helpers for p, q ∈ B(0, ρ) with 2(1-ρ) < ‖p - q‖:
  have hrat_self : ∀ {p : ℂ} {d : ℝ}, ‖p‖ ≤ ρ → 2 * (1 - ρ) < d →
      ‖reflProbe ρ p - p‖ / d ≤ 5 + (ρ - ‖p‖) / (1 - ρ) := by
    intro p d hp hd
    rw [norm_reflProbe_sub_self hρ1 hp, div_le_iff₀ (by linarith : 0 < d)]
    have h1 : (ρ - ‖p‖) / (1 - ρ) * (2 * (1 - ρ)) = 2 * (ρ - ‖p‖) := by
      field_simp [hs_pos.ne']
    have h2 : (5 + (ρ - ‖p‖) / (1 - ρ)) * (2 * (1 - ρ)) ≤
        (5 + (ρ - ‖p‖) / (1 - ρ)) * d :=
      mul_le_mul_of_nonneg_left hd.le (by positivity)
    linarith
  have hrat_near : ∀ {p q : ℂ}, ‖p‖ ≤ ρ → 2 * (1 - ρ) < ‖p - q‖ →
      ‖reflProbe ρ p - q‖ / ‖p - q‖ ≤ 5 + (ρ - ‖p‖) / (1 - ρ) := by
    intro p q hp hpq
    rw [div_le_iff₀ (by linarith : 0 < ‖p - q‖)]
    have htri := norm_sub_le_norm_sub_add_norm_sub (reflProbe ρ p) p q
    rw [norm_reflProbe_sub_self hρ1 hp] at htri
    have h1 : (ρ - ‖p‖) / (1 - ρ) * (2 * (1 - ρ)) = 2 * (ρ - ‖p‖) := by
      field_simp [hs_pos.ne']
    have h2 : (2 + (ρ - ‖p‖) / (1 - ρ)) * (2 * (1 - ρ)) ≤
        (2 + (ρ - ‖p‖) / (1 - ρ)) * ‖p - q‖ :=
      mul_le_mul_of_nonneg_left hpq.le (by positivity)
    linarith
  have hrat_far : ∀ {p q : ℂ}, ‖p‖ ≤ ρ → ‖q‖ ≤ ρ → 2 * (1 - ρ) < ‖p - q‖ →
      ‖reflProbe ρ p - q‖ / ‖p - q‖ ≤ 5 + (ρ - ‖q‖) / (1 - ρ) := by
    intro p q hp hq hpq
    rw [div_le_iff₀ (by linarith : 0 < ‖p - q‖)]
    have htri := norm_sub_le_norm_sub_add_norm_sub (reflProbe ρ p) p q
    rw [norm_reflProbe_sub_self hρ1 hp] at htri
    have hnq : ‖q‖ - ‖p‖ ≤ ‖p - q‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le q p
    have h1 : (ρ - ‖q‖) / (1 - ρ) * (2 * (1 - ρ)) = 2 * (ρ - ‖q‖) := by
      field_simp [hs_pos.ne']
    have h2 : (1 + (ρ - ‖q‖) / (1 - ρ)) * (2 * (1 - ρ)) ≤
        (1 + (ρ - ‖q‖) / (1 - ρ)) * ‖p - q‖ :=
      mul_le_mul_of_nonneg_left hpq.le (by positivity)
    linarith
  have hrat_swap : ∀ {p q r : ℂ}, ‖p‖ ≤ ρ → ‖q‖ ≤ ρ →
      2 * (1 - ρ) < ‖p - q‖ → 2 * (1 - ρ) < ‖p - r‖ →
      (‖reflProbe ρ q - q‖ * ‖reflProbe ρ p - r‖) / (‖p - q‖ * ‖p - r‖) ≤
        (5 + (ρ - ‖q‖) / (1 - ρ)) ^ 2 := by
    intro p q r hp hq hpq hpr
    have htri := norm_sub_le_norm_sub_add_norm_sub (reflProbe ρ p) p r
    rw [norm_reflProbe_sub_self hρ1 hp] at htri
    have hnq : ‖q‖ - ‖p‖ ≤ ‖p - q‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le q p
    have hpr_bound : ‖reflProbe ρ p - r‖ ≤
        ‖reflProbe ρ q - q‖ + 2 * ‖p - q‖ + ‖p - r‖ := by
      rw [norm_reflProbe_sub_self hρ1 hq]; linarith
    by_cases hcmp : ‖p - q‖ ≤ ‖p - r‖
    · have hrew : (‖reflProbe ρ q - q‖ * ‖reflProbe ρ p - r‖) / (‖p - q‖ * ‖p - r‖) =
          (‖reflProbe ρ q - q‖ / ‖p - q‖) * (‖reflProbe ρ p - r‖ / ‖p - r‖) := by ring
      rw [hrew, sq]
      have ha1 := hrat_self hq hpq
      have ha2 : ‖reflProbe ρ p - r‖ / ‖p - r‖ ≤ 5 + (ρ - ‖q‖) / (1 - ρ) := by
        rw [div_le_iff₀ (by linarith : 0 < ‖p - r‖)]
        rw [norm_reflProbe_sub_self hρ1 hq] at hpr_bound
        have h1 : (ρ - ‖q‖) / (1 - ρ) * (2 * (1 - ρ)) = 2 * (ρ - ‖q‖) := by
          field_simp [hs_pos.ne']
        have h2 : (1 + (ρ - ‖q‖) / (1 - ρ)) * (2 * (1 - ρ)) ≤
            (1 + (ρ - ‖q‖) / (1 - ρ)) * ‖p - r‖ :=
          mul_le_mul_of_nonneg_left hpr.le (by positivity)
        linarith
      exact mul_le_mul ha1 ha2 (by positivity) (by positivity)
    · have hlt : ‖p - r‖ ≤ ‖p - q‖ := le_of_not_ge hcmp
      have hrew : (‖reflProbe ρ q - q‖ * ‖reflProbe ρ p - r‖) / (‖p - q‖ * ‖p - r‖) =
          (‖reflProbe ρ q - q‖ / ‖p - r‖) * (‖reflProbe ρ p - r‖ / ‖p - q‖) := by ring
      rw [hrew, sq]
      have ha1 := hrat_self hq hpr
      have ha2 : ‖reflProbe ρ p - r‖ / ‖p - q‖ ≤ 5 + (ρ - ‖q‖) / (1 - ρ) := by
        rw [div_le_iff₀ (by linarith : 0 < ‖p - q‖)]
        rw [norm_reflProbe_sub_self hρ1 hq] at hpr_bound
        have h1 : (ρ - ‖q‖) / (1 - ρ) * (2 * (1 - ρ)) = 2 * (ρ - ‖q‖) := by
          field_simp [hs_pos.ne']
        have h2 : (1 + (ρ - ‖q‖) / (1 - ρ)) * (2 * (1 - ρ)) ≤
            (1 + (ρ - ‖q‖) / (1 - ρ)) * ‖p - q‖ :=
          mul_le_mul_of_nonneg_left hpq.le (by positivity)
        linarith
      exact mul_le_mul ha1 ha2 (by positivity) (by positivity)
  -- Expand cubicPsi in Lagrange basis and bound the 3 terms:
  have hlag_tri : ‖cubicPsi x₁ x₂ x₃ k (reflProbe ρ x₂) (reflProbe ρ x₃)‖ *
      (‖reflProbe ρ x₁ - x₂‖ * ‖reflProbe ρ x₁ - x₃‖) / (‖x₁ - x₂‖ * ‖x₁ - x₃‖) ≤
      3 / 20 := by
    rw [cubicPsi_eq_lagrange hne12 hne13 hne23 k (reflProbe ρ x₂) (reflProbe ρ x₃)]
    have htri1 := norm_add_le
      (x₁ ^ k * ((reflProbe ρ x₂ - x₁) * (reflProbe ρ x₃ - x₁)) / ((x₁ - x₂) * (x₁ - x₃)) +
        x₂ ^ k * ((reflProbe ρ x₂ - x₂) * (reflProbe ρ x₃ - x₂)) / ((x₂ - x₁) * (x₂ - x₃)))
      (x₃ ^ k * ((reflProbe ρ x₂ - x₃) * (reflProbe ρ x₃ - x₃)) / ((x₃ - x₁) * (x₃ - x₂)))
    have htri2 := norm_add_le
      (x₁ ^ k * ((reflProbe ρ x₂ - x₁) * (reflProbe ρ x₃ - x₁)) / ((x₁ - x₂) * (x₁ - x₃)))
      (x₂ ^ k * ((reflProbe ρ x₂ - x₂) * (reflProbe ρ x₃ - x₂)) / ((x₂ - x₁) * (x₂ - x₃)))
    have ht1 : ‖x₁ ^ k * ((reflProbe ρ x₂ - x₁) * (reflProbe ρ x₃ - x₁)) /
        ((x₁ - x₂) * (x₁ - x₃))‖ *
        (‖reflProbe ρ x₁ - x₂‖ * ‖reflProbe ρ x₁ - x₃‖) / (‖x₁ - x₂‖ * ‖x₁ - x₃‖) ≤ 1 / 20 := by
      simp only [norm_div, norm_mul, norm_pow]
      have hrew : ‖x₁‖ ^ k * (‖reflProbe ρ x₂ - x₁‖ * ‖reflProbe ρ x₃ - x₁‖) /
          (‖x₁ - x₂‖ * ‖x₁ - x₃‖) *
          (‖reflProbe ρ x₁ - x₂‖ * ‖reflProbe ρ x₁ - x₃‖) / (‖x₁ - x₂‖ * ‖x₁ - x₃‖) =
        ‖x₁‖ ^ k * ((‖reflProbe ρ x₂ - x₁‖ / ‖x₂ - x₁‖) * (‖reflProbe ρ x₃ - x₁‖ / ‖x₃ - x₁‖) *
          (‖reflProbe ρ x₁ - x₂‖ / ‖x₁ - x₂‖) * (‖reflProbe ρ x₁ - x₃‖ / ‖x₁ - x₃‖)) := by
        rw [norm_sub_rev x₂ x₁, norm_sub_rev x₃ x₁]; ring
      rw [hrew]
      have r1 := hrat_far hx₂ hx₁ (by rwa [norm_sub_rev])
      have r2 := hrat_far hx₃ hx₁ (by rwa [norm_sub_rev])
      have r3 := hrat_near hx₁ hd₁₂
      have r4 := hrat_near hx₁ hd₁₃
      have hp12 := mul_le_mul r1 r2 (by positivity) (by positivity)
      have hp34 := mul_le_mul r3 r4 (by positivity) (by positivity)
      have hp4 : (‖reflProbe ρ x₂ - x₁‖ / ‖x₂ - x₁‖) * (‖reflProbe ρ x₃ - x₁‖ / ‖x₃ - x₁‖) *
          (‖reflProbe ρ x₁ - x₂‖ / ‖x₁ - x₂‖) * (‖reflProbe ρ x₁ - x₃‖ / ‖x₁ - x₃‖) ≤
          (5 + (ρ - ‖x₁‖) / (1 - ρ)) ^ 4 := by
        calc (‖reflProbe ρ x₂ - x₁‖ / ‖x₂ - x₁‖) * (‖reflProbe ρ x₃ - x₁‖ / ‖x₃ - x₁‖) *
              (‖reflProbe ρ x₁ - x₂‖ / ‖x₁ - x₂‖) * (‖reflProbe ρ x₁ - x₃‖ / ‖x₁ - x₃‖)
            = ((‖reflProbe ρ x₂ - x₁‖ / ‖x₂ - x₁‖) * (‖reflProbe ρ x₃ - x₁‖ / ‖x₃ - x₁‖)) *
                ((‖reflProbe ρ x₁ - x₂‖ / ‖x₁ - x₂‖) * (‖reflProbe ρ x₁ - x₃‖ / ‖x₁ - x₃‖)) := by
              ring
          _ ≤ ((5 + (ρ - ‖x₁‖) / (1 - ρ)) * (5 + (ρ - ‖x₁‖) / (1 - ρ))) *
                ((5 + (ρ - ‖x₁‖) / (1 - ρ)) * (5 + (ρ - ‖x₁‖) / (1 - ρ))) :=
              mul_le_mul hp12 hp34 (by positivity) (by positivity)
          _ = (5 + (ρ - ‖x₁‖) / (1 - ρ)) ^ 4 := by ring
      exact (mul_le_mul_of_nonneg_left hp4 (by positivity)).trans
        (refl_weight_decay hρ0 hρ1 hk200 hu28 hx₁)
    have ht2 : ‖x₂ ^ k * ((reflProbe ρ x₂ - x₂) * (reflProbe ρ x₃ - x₂)) /
        ((x₂ - x₁) * (x₂ - x₃))‖ *
        (‖reflProbe ρ x₁ - x₂‖ * ‖reflProbe ρ x₁ - x₃‖) / (‖x₁ - x₂‖ * ‖x₁ - x₃‖) ≤ 1 / 20 := by
      simp only [norm_div, norm_mul, norm_pow]
      have hrew : ‖x₂‖ ^ k * (‖reflProbe ρ x₂ - x₂‖ * ‖reflProbe ρ x₃ - x₂‖) /
          (‖x₂ - x₁‖ * ‖x₂ - x₃‖) *
          (‖reflProbe ρ x₁ - x₂‖ * ‖reflProbe ρ x₁ - x₃‖) / (‖x₁ - x₂‖ * ‖x₁ - x₃‖) =
        ‖x₂‖ ^ k * (((‖reflProbe ρ x₂ - x₂‖ * ‖reflProbe ρ x₁ - x₃‖) / (‖x₁ - x₂‖ * ‖x₁ - x₃‖)) *
          ((‖reflProbe ρ x₃ - x₂‖ / ‖x₃ - x₂‖) * (‖reflProbe ρ x₁ - x₂‖ / ‖x₁ - x₂‖))) := by
        rw [norm_sub_rev x₂ x₁, norm_sub_rev x₃ x₂]; ring
      rw [hrew]
      have r_sw := hrat_swap hx₁ hx₂ hd₁₂ hd₁₃
      have r3 := hrat_far hx₃ hx₂ (by rwa [norm_sub_rev])
      have r4 := hrat_far hx₁ hx₂ hd₁₂
      have hp34 : (‖reflProbe ρ x₃ - x₂‖ / ‖x₃ - x₂‖) * (‖reflProbe ρ x₁ - x₂‖ / ‖x₁ - x₂‖) ≤
          (5 + (ρ - ‖x₂‖) / (1 - ρ)) ^ 2 := by
        rw [sq]; exact mul_le_mul r3 r4 (by positivity) (by positivity)
      have hp4 : ((‖reflProbe ρ x₂ - x₂‖ * ‖reflProbe ρ x₁ - x₃‖) / (‖x₁ - x₂‖ * ‖x₁ - x₃‖)) *
          ((‖reflProbe ρ x₃ - x₂‖ / ‖x₃ - x₂‖) * (‖reflProbe ρ x₁ - x₂‖ / ‖x₁ - x₂‖)) ≤
          (5 + (ρ - ‖x₂‖) / (1 - ρ)) ^ 4 := by
        calc ((‖reflProbe ρ x₂ - x₂‖ * ‖reflProbe ρ x₁ - x₃‖) / (‖x₁ - x₂‖ * ‖x₁ - x₃‖)) *
              ((‖reflProbe ρ x₃ - x₂‖ / ‖x₃ - x₂‖) * (‖reflProbe ρ x₁ - x₂‖ / ‖x₁ - x₂‖))
            ≤ (5 + (ρ - ‖x₂‖) / (1 - ρ)) ^ 2 * (5 + (ρ - ‖x₂‖) / (1 - ρ)) ^ 2 :=
              mul_le_mul r_sw hp34 (by positivity) (by positivity)
          _ = (5 + (ρ - ‖x₂‖) / (1 - ρ)) ^ 4 := by ring
      exact (mul_le_mul_of_nonneg_left hp4 (by positivity)).trans
        (refl_weight_decay hρ0 hρ1 hk200 hu28 hx₂)
    have ht3 : ‖x₃ ^ k * ((reflProbe ρ x₂ - x₃) * (reflProbe ρ x₃ - x₃)) /
        ((x₃ - x₁) * (x₃ - x₂))‖ *
        (‖reflProbe ρ x₁ - x₂‖ * ‖reflProbe ρ x₁ - x₃‖) / (‖x₁ - x₂‖ * ‖x₁ - x₃‖) ≤ 1 / 20 := by
      simp only [norm_div, norm_mul, norm_pow]
      have hrew : ‖x₃‖ ^ k * (‖reflProbe ρ x₂ - x₃‖ * ‖reflProbe ρ x₃ - x₃‖) /
          (‖x₃ - x₁‖ * ‖x₃ - x₂‖) *
          (‖reflProbe ρ x₁ - x₂‖ * ‖reflProbe ρ x₁ - x₃‖) / (‖x₁ - x₂‖ * ‖x₁ - x₃‖) =
        ‖x₃‖ ^ k * (((‖reflProbe ρ x₃ - x₃‖ * ‖reflProbe ρ x₁ - x₂‖) / (‖x₁ - x₃‖ * ‖x₁ - x₂‖)) *
          ((‖reflProbe ρ x₂ - x₃‖ / ‖x₂ - x₃‖) * (‖reflProbe ρ x₁ - x₃‖ / ‖x₁ - x₃‖))) := by
        rw [norm_sub_rev x₃ x₁, norm_sub_rev x₃ x₂]; ring
      rw [hrew]
      have r_sw := hrat_swap hx₁ hx₃ hd₁₃ hd₁₂
      have r3 := hrat_far hx₂ hx₃ hd₂₃
      have r4 := hrat_far hx₁ hx₃ hd₁₃
      have hp34 : (‖reflProbe ρ x₂ - x₃‖ / ‖x₂ - x₃‖) * (‖reflProbe ρ x₁ - x₃‖ / ‖x₁ - x₃‖) ≤
          (5 + (ρ - ‖x₃‖) / (1 - ρ)) ^ 2 := by
        rw [sq]; exact mul_le_mul r3 r4 (by positivity) (by positivity)
      have hp4 : ((‖reflProbe ρ x₃ - x₃‖ * ‖reflProbe ρ x₁ - x₂‖) / (‖x₁ - x₃‖ * ‖x₁ - x₂‖)) *
          ((‖reflProbe ρ x₂ - x₃‖ / ‖x₂ - x₃‖) * (‖reflProbe ρ x₁ - x₃‖ / ‖x₁ - x₃‖)) ≤
          (5 + (ρ - ‖x₃‖) / (1 - ρ)) ^ 4 := by
        calc ((‖reflProbe ρ x₃ - x₃‖ * ‖reflProbe ρ x₁ - x₂‖) / (‖x₁ - x₃‖ * ‖x₁ - x₂‖)) *
              ((‖reflProbe ρ x₂ - x₃‖ / ‖x₂ - x₃‖) * (‖reflProbe ρ x₁ - x₃‖ / ‖x₁ - x₃‖))
            ≤ (5 + (ρ - ‖x₃‖) / (1 - ρ)) ^ 2 * (5 + (ρ - ‖x₃‖) / (1 - ρ)) ^ 2 :=
              mul_le_mul r_sw hp34 (by positivity) (by positivity)
          _ = (5 + (ρ - ‖x₃‖) / (1 - ρ)) ^ 4 := by ring
      exact (mul_le_mul_of_nonneg_left hp4 (by positivity)).trans
        (refl_weight_decay hρ0 hρ1 hk200 hu28 hx₃)
    have hmul_c : ∀ {A₁ A₂ A₃ A₄ C : ℝ}, 0 ≤ C → A₁ ≤ A₂ + A₃ + A₄ →
        A₁ * C ≤ A₂ * C + A₃ * C + A₄ * C := by
      intro A₁ A₂ A₃ A₄ C hC h; nlinarith
    have hfac_c : 0 ≤ (‖reflProbe ρ x₁ - x₂‖ * ‖reflProbe ρ x₁ - x₃‖) / (‖x₁ - x₂‖ * ‖x₁ - x₃‖) :=
      by positivity
    have hs1 := hmul_c hfac_c (by linarith :
      ‖x₁ ^ k * ((reflProbe ρ x₂ - x₁) * (reflProbe ρ x₃ - x₁)) / ((x₁ - x₂) * (x₁ - x₃)) +
        x₂ ^ k * ((reflProbe ρ x₂ - x₂) * (reflProbe ρ x₃ - x₂)) / ((x₂ - x₁) * (x₂ - x₃)) +
        x₃ ^ k * ((reflProbe ρ x₂ - x₃) * (reflProbe ρ x₃ - x₃)) / ((x₃ - x₁) * (x₃ - x₂))‖ ≤
      ‖x₁ ^ k * ((reflProbe ρ x₂ - x₁) * (reflProbe ρ x₃ - x₁)) / ((x₁ - x₂) * (x₁ - x₃))‖ +
        ‖x₂ ^ k * ((reflProbe ρ x₂ - x₂) * (reflProbe ρ x₃ - x₂)) / ((x₂ - x₁) * (x₂ - x₃))‖ +
        ‖x₃ ^ k * ((reflProbe ρ x₂ - x₃) * (reflProbe ρ x₃ - x₃)) / ((x₃ - x₁) * (x₃ - x₂))‖)
    simp only [mul_div_assoc] at ht1 ht2 ht3 hs1 ⊢
    linarith
  calc ‖(cubicPsi x₁ x₂ x₃ k (reflProbe ρ x₂) (reflProbe ρ x₃) *
          ((reflProbe ρ x₁ - x₁) * (reflProbe ρ x₁ - x₂) * (reflProbe ρ x₁ - x₃)) /
            ((reflProbe ρ x₁ - reflProbe ρ x₂) * (reflProbe ρ x₁ - reflProbe ρ x₃))) •
          resolvent A (reflProbe ρ x₁)‖
      ≤ (3 / 20) * (3 * K) := hstep1.trans (mul_le_mul_of_nonneg_right hlag_tri (by positivity))
    _ = (9 / 20) * K := by ring

/-- Case 4 (`200 ≤ k`, `28 ≤ u`, and all three pairwise distances `> 2 * (1 - ρ)`):
constant-sum three-point reflection gives `‖A ^ k‖ ≤ (27 / 20) * K ≤ (27 / 4) * K`. -/
private theorem norm_pow_le_case4_separated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {a b c : ℂ} {K ρ : ℝ} {k : ℕ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) *
      (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) (hc : ‖c‖ ≤ ρ)
    (hk200 : 200 ≤ k) (hu28 : 28 ≤ (k : ℝ) * (1 - ρ) / ρ)
    (hd_ab : 2 * (1 - ρ) < ‖a - b‖) (hd_ac : 2 * (1 - ρ) < ‖a - c‖)
    (hd_bc : 2 * (1 - ρ) < ‖b - c‖) :
    ‖A ^ k‖ ≤ (27 / 4) * K := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hs_pos : 0 < 1 - ρ := by linarith
  have hab : a ≠ b := fun h => by rw [h, sub_self, norm_zero] at hd_ab; linarith
  have hac : a ≠ c := fun h => by rw [h, sub_self, norm_zero] at hd_ac; linarith
  have hbc : b ≠ c := fun h => by rw [h, sub_self, norm_zero] at hd_bc; linarith
  have hz12 : reflProbe ρ a ≠ reflProbe ρ b := by
    intro h
    have := norm_sub_le_norm_reflProbe_sub hρ1 ha hb
    rw [h, sub_self, norm_zero] at this; linarith
  have hz13 : reflProbe ρ a ≠ reflProbe ρ c := by
    intro h
    have := norm_sub_le_norm_reflProbe_sub hρ1 ha hc
    rw [h, sub_self, norm_zero] at this; linarith
  have hz23 : reflProbe ρ b ≠ reflProbe ρ c := by
    intro h
    have := norm_sub_le_norm_reflProbe_sub hρ1 hb hc
    rw [h, sub_self, norm_zero] at this; linarith
  obtain ⟨hm1, _⟩ := norm_reflProbe_resolvent_le hA hρ1 ha
  obtain ⟨hm2, _⟩ := norm_reflProbe_resolvent_le hA hρ1 hb
  obtain ⟨hm3, _⟩ := norm_reflProbe_resolvent_le hA hρ1 hc
  rw [cubic_resolvent_three_point hfac k hz12 hz13 hz23 hm1 hm2 hm3]
  have hn1 := refl_single_node_le hK0 hA hρ0 hρ1 hk200 hu28 ha hb hc hd_ab hd_ac hd_bc
  have hpsi_bca : cubicPsi a b c k (reflProbe ρ c) (reflProbe ρ a) =
      cubicPsi b c a k (reflProbe ρ c) (reflProbe ρ a) := by
    rw [cubicPsi_eq_lagrange hab hac hbc, cubicPsi_eq_lagrange hbc hab.symm hac.symm]; ring
  have hfac_bca : (reflProbe ρ b - a) * (reflProbe ρ b - b) * (reflProbe ρ b - c) =
      (reflProbe ρ b - b) * (reflProbe ρ b - c) * (reflProbe ρ b - a) := by ring
  have hn2 : ‖(cubicPsi a b c k (reflProbe ρ c) (reflProbe ρ a) *
        ((reflProbe ρ b - a) * (reflProbe ρ b - b) * (reflProbe ρ b - c)) /
          ((reflProbe ρ b - reflProbe ρ c) * (reflProbe ρ b - reflProbe ρ a))) •
        resolvent A (reflProbe ρ b)‖ ≤ (9 / 20) * K := by
    rw [hpsi_bca, hfac_bca]
    exact refl_single_node_le hK0 hA hρ0 hρ1 hk200 hu28 hb hc ha
      hd_bc (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])
  have hpsi_cab : cubicPsi a b c k (reflProbe ρ a) (reflProbe ρ b) =
      cubicPsi c a b k (reflProbe ρ a) (reflProbe ρ b) := by
    rw [cubicPsi_eq_lagrange hab hac hbc, cubicPsi_eq_lagrange hac.symm hbc.symm hab]; ring
  have hfac_cab : (reflProbe ρ c - a) * (reflProbe ρ c - b) * (reflProbe ρ c - c) =
      (reflProbe ρ c - c) * (reflProbe ρ c - a) * (reflProbe ρ c - b) := by ring
  have hn3 : ‖(cubicPsi a b c k (reflProbe ρ a) (reflProbe ρ b) *
        ((reflProbe ρ c - a) * (reflProbe ρ c - b) * (reflProbe ρ c - c)) /
          ((reflProbe ρ c - reflProbe ρ a) * (reflProbe ρ c - reflProbe ρ b))) •
        resolvent A (reflProbe ρ c)‖ ≤ (9 / 20) * K := by
    rw [hpsi_cab, hfac_cab]
    exact refl_single_node_le hK0 hA hρ0 hρ1 hk200 hu28 hc ha hb
      (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev]) hd_ab
  have htri1 := norm_add_le
    ((cubicPsi a b c k (reflProbe ρ b) (reflProbe ρ c) *
        ((reflProbe ρ a - a) * (reflProbe ρ a - b) * (reflProbe ρ a - c)) /
          ((reflProbe ρ a - reflProbe ρ b) * (reflProbe ρ a - reflProbe ρ c))) •
        resolvent A (reflProbe ρ a) +
      (cubicPsi a b c k (reflProbe ρ c) (reflProbe ρ a) *
        ((reflProbe ρ b - a) * (reflProbe ρ b - b) * (reflProbe ρ b - c)) /
          ((reflProbe ρ b - reflProbe ρ c) * (reflProbe ρ b - reflProbe ρ a))) •
        resolvent A (reflProbe ρ b))
    ((cubicPsi a b c k (reflProbe ρ a) (reflProbe ρ b) *
        ((reflProbe ρ c - a) * (reflProbe ρ c - b) * (reflProbe ρ c - c)) /
          ((reflProbe ρ c - reflProbe ρ a) * (reflProbe ρ c - reflProbe ρ b))) •
        resolvent A (reflProbe ρ c))
  have htri2 := norm_add_le
    ((cubicPsi a b c k (reflProbe ρ b) (reflProbe ρ c) *
        ((reflProbe ρ a - a) * (reflProbe ρ a - b) * (reflProbe ρ a - c)) /
          ((reflProbe ρ a - reflProbe ρ b) * (reflProbe ρ a - reflProbe ρ c))) •
        resolvent A (reflProbe ρ a))
    ((cubicPsi a b c k (reflProbe ρ c) (reflProbe ρ a) *
        ((reflProbe ρ b - a) * (reflProbe ρ b - b) * (reflProbe ρ b - c)) /
          ((reflProbe ρ b - reflProbe ρ c) * (reflProbe ρ b - reflProbe ρ a))) •
        resolvent A (reflProbe ρ b))
  linarith

/-- Main analytic large-`u` theorem: for any `K`-Kreiss-bounded (`1 ≤ K`) operator `A` on any
complex Banach space `E` annihilated by `(A - a • 1) * (A - b • 1) * (A - c • 1) = 0` with
`a = (ρ : ℂ)`, `0 < ρ < 1`, `‖b‖ ≤ ρ`, `‖c‖ ≤ ρ`, `‖a - b‖ ≤ ‖a - c‖`, `3 ≤ k`, and
`28 ≤ (k : ℝ) * (1 - ρ) / ρ`, we have `‖A ^ k‖ ≤ (27 / 4) * K`. -/
theorem norm_pow_le_of_large_u
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {a b c : ℂ} {K ρ : ℝ} {k : ℕ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - b • (1 : E →L[ℂ] E)) *
      (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ha_eq : a = (ρ : ℂ)) (hb : ‖b‖ ≤ ρ) (hc : ‖c‖ ≤ ρ)
    (hab_le : ‖a - b‖ ≤ ‖a - c‖)
    (hk3 : 3 ≤ k) (hu28 : 28 ≤ (k : ℝ) * (1 - ρ) / ρ) :
    ‖A ^ k‖ ≤ (27 / 4) * K := by
  have ha : ‖a‖ ≤ ρ := by
    rw [ha_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
  by_cases hk200 : k ≤ 200
  · exact norm_pow_le_of_newton_regimes hfac hK1 hA hρ0 hρ1 ha hb hc hk3 hu28 (Or.inl hk200)
  · have hk200' : 200 ≤ k := by omega
    by_cases hu15 : (15 / 100 : ℝ) * (k : ℝ) ≤ (k : ℝ) * (1 - ρ) / ρ
    · exact norm_pow_le_of_newton_regimes hfac hK1 hA hρ0 hρ1 ha hb hc hk3 hu28 (Or.inr hu15)
    · by_cases hdc : ‖a - c‖ ≤ 4 * (1 - ρ)
      · exact norm_pow_le_case1_all_close hfac hK1 hA hρ0 hρ1 ha_eq hb hc hab_le hk200' hu28 hdc
      · have hdc' : 4 * (1 - ρ) < ‖a - c‖ := lt_of_not_ge hdc
        by_cases hdb : ‖a - b‖ ≤ 2 * (1 - ρ)
        · exact norm_pow_le_cases2_and_3 hfac hK1 hA hρ0 hρ1 ha_eq hb hc hk200' hu28 hdc'
            (Or.inl hdb)
        · by_cases hdbc : ‖b - c‖ ≤ 2 * (1 - ρ)
          · exact norm_pow_le_cases2_and_3 hfac hK1 hA hρ0 hρ1 ha_eq hb hc hk200' hu28 hdc'
              (Or.inr hdbc)
          · exact norm_pow_le_case4_separated hfac hK1 hA hρ0 hρ1 ha hb hc hk200' hu28
              (lt_of_not_ge hdb) (by linarith) (lt_of_not_ge hdbc)

end AsymptoticLargeU
end TruthMines.Results.ArbitraryNormCubicKreiss
