-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/UBound.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.FirstTraces

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection

lemma one_add_log_le {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    1 + Real.log x ≤ (1 + 1 / ε) * x ^ ε := by
  have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x) hε
  have h2 : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
  have h3 : x ^ ε / ε = 1 / ε * x ^ ε := by ring
  nlinarith

lemma summable_tsum_tsum_le {f : Nat.Primes → ℕ → ℂ} {c : ℝ} {w : Nat.Primes → ℝ} {v : ℕ → ℝ}
    (hw : Summable w) (hv : Summable v)
    (h : ∀ p k, ‖f p k‖ ≤ c * w p * v k) :
    (∀ p, Summable (f p)) ∧ Summable (fun p => ∑' k, f p k) ∧
      ‖∑' p, ∑' k, f p k‖ ≤ c * (∑' p, w p) * (∑' k, v k) := by
  have hin : ∀ p, Summable (fun k => ‖f p k‖) := fun p =>
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (h p) (hv.mul_left (c * w p))
  have hinb : ∀ p, ‖∑' k, f p k‖ ≤ c * w p * ∑' k, v k := by
    intro p
    refine (norm_tsum_le_tsum_norm (hin p)).trans ?_
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (h p) (hin p) (hv.mul_left _)
  have hout : Summable (fun p => ‖∑' k, f p k‖) :=
    Summable.of_nonneg_of_le (fun p => norm_nonneg _) hinb
      ((hw.mul_left c).mul_right (∑' k, v k))
  refine ⟨fun p => (hin p).of_norm, hout.of_norm, ?_⟩
  refine (norm_tsum_le_tsum_norm hout).trans ?_
  calc ∑' p, ‖∑' k, f p k‖ ≤ ∑' p, c * w p * ∑' k, v k :=
        Summable.tsum_le_tsum hinb hout ((hw.mul_left c).mul_right _)
    _ = c * (∑' p, w p) * (∑' k, v k) := by
        rw [tsum_mul_right, tsum_mul_left]

namespace Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

def Admissible (T : Nat.Primes → ℝ) : Prop := ∀ p, |T p| ≤ A.τ p ∧ |T p| ≤ A.P.ts

lemma a_gt : 1 / 4 < A.a := by unfold a; linarith [A.P.θ_lt]

lemma a_le : A.a ≤ 3 / 8 := by unfold a; linarith [A.P.θ_pos]

lemma four_a_gt : 1 < 4 * A.a := by linarith [A.a_gt]

lemma θ_sub_le : A.P.θ - 1 / 2 ≤ -A.a := by unfold a; linarith [A.P.θ_lt]

lemma ρ_pos : 0 < A.ρ := Real.rpow_pos_of_pos two_pos _

lemma ρ_lt_one : A.ρ < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [A.a_gt])

lemma half_le_ρ : 1 / 2 ≤ A.ρ := by
  unfold ρ
  have : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-A.a) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [A.a_le])
  rw [Real.rpow_neg_one] at this
  linarith

lemma w_nonneg (p : Nat.Primes) : 0 ≤ A.w p := by
  have h2 := prime_two_le p
  unfold w
  have h : 0 ≤ 1 + Real.log p := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ p)]
  exact mul_nonneg (pow_nonneg h 3) (Real.rpow_nonneg (by linarith) _)

lemma v_nonneg (k : ℕ) : 0 ≤ A.v k := by
  unfold v
  have := A.ρ_pos
  positivity

lemma one_le_kpow (k : ℕ) : 1 ≤ ((k : ℝ) + 3) ^ A.P.CL :=
  Real.one_le_rpow (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by linarith [A.P.CL_ge])

lemma ρpow_le_v (k : ℕ) : A.ρ ^ k ≤ A.v k := by
  unfold v
  have := A.one_le_kpow k
  have := pow_nonneg A.ρ_pos.le k
  nlinarith

lemma w_summable : Summable A.w := by
  set ε := (4 * A.a - 1) / 6 with hε
  have hε0 : 0 < ε := by have := A.four_a_gt; rw [hε]; linarith
  have hs : Summable (fun p : Nat.Primes => (1 + 1 / ε) ^ 3 * (p : ℝ) ^ (3 * ε - 4 * A.a)) :=
    (Nat.Primes.summable_rpow.mpr (by rw [hε]; linarith [A.four_a_gt])).mul_left _
  refine Summable.of_nonneg_of_le A.w_nonneg (fun p => ?_) hs
  have hp1 : (1 : ℝ) ≤ p := by linarith [prime_two_le p]
  have hp0 : (0 : ℝ) < p := by linarith
  have h1 := one_add_log_le hp1 hε0
  have h0 : 0 ≤ 1 + Real.log p := by linarith [Real.log_nonneg hp1]
  unfold w
  calc (1 + Real.log p) ^ 3 * (p : ℝ) ^ (-(4 * A.a))
      ≤ ((1 + 1 / ε) * (p : ℝ) ^ ε) ^ 3 * (p : ℝ) ^ (-(4 * A.a)) := by
        gcongr
    _ = (1 + 1 / ε) ^ 3 * (p : ℝ) ^ (3 * ε - 4 * A.a) := by
        rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ ε), ← Real.rpow_mul hp0.le, mul_assoc,
          ← Real.rpow_add hp0]
        push_cast
        ring_nf

lemma v_summable : Summable A.v := by
  set N := ⌈A.P.CL⌉₊
  have hρ := A.ρ_pos
  have hs0 : Summable (fun n : ℕ => ((n : ℝ)) ^ N * A.ρ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one N (by rw [Real.norm_of_nonneg hρ.le]; exact A.ρ_lt_one)
  have hs1 : Summable (fun k : ℕ => ((k + 3 : ℕ) : ℝ) ^ N * A.ρ ^ (k + 3)) :=
    (summable_nat_add_iff 3).mpr hs0
  have hs2 : Summable (fun k : ℕ => (A.ρ ^ 3)⁻¹ * (((k + 3 : ℕ) : ℝ) ^ N * A.ρ ^ (k + 3))) :=
    hs1.mul_left _
  refine Summable.of_nonneg_of_le A.v_nonneg (fun k => ?_) hs2
  unfold v
  have hk : (1 : ℝ) ≤ (k : ℝ) + 3 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h1 : ((k : ℝ) + 3) ^ A.P.CL ≤ ((k : ℝ) + 3) ^ (N : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hk (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h1
  have h2 : (A.ρ ^ 3)⁻¹ * (((k + 3 : ℕ) : ℝ) ^ N * A.ρ ^ (k + 3)) = ((k : ℝ) + 3) ^ N * A.ρ ^ k := by
    push_cast
    rw [pow_add]
    field_simp
  rw [h2]
  gcongr


end Data
end TruthMines.Results.TwistPatterns.Reflection
