/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Adapted and generalized for Truth Mines (2026).
Released under Apache 2.0 license as described in TruthMines/Core/LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0

Provenance: Adapted from `Minimal/Lemma1.lean` in
https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces
(Lean 4.34.1 → Lean 4.35.0), retaining the Mathlib proof-tracking attributions on
`descPochhammer_smeval_eq_prod`, and generalized to root-of-unity orders `r ∈ {2, 3}` with
prescribed slot-count divisibility `M ∣ (d + 1)`.
-/
module

public import TruthMines.Core.OperatorTheory.CoupledBlocks.Blocks
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Root-of-Unity Polynomial Multipliers with Prescribed Slot Divisibility

Generalizes the binomial-truncation multiplier construction `(1 - z^m) g(z)^ν ≡ 1 (mod z^q)` to
both `m = 2` (boundary multipliers `(-1, 1)`) and `m = 3` (primitive cube-root-of-unity multipliers
`(ω₃, ω₃², 1)`), while padding interior zero multipliers so that `M ∣ (d + 1)` for any prescribed
positive integer `M`.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace TruthMines.Core.OperatorTheory.CoupledBlocks

/-! ###Primitive cube root of unity `ω₃ = -1/2 + i √3 / 2` -/

/-- The primitive cube root of unity `ω₃ = -1/2 + i √3 / 2`. -/
def ω3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem ω3_sq_add_ω3_add_one : ω3 ^ 2 + ω3 + 1 = 0 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [ω3, sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
    nlinarith
  · simp only [ω3, sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
    ring

theorem ω3_cubed : ω3 ^ 3 = 1 := by
  linear_combination (ω3 - 1) * ω3_sq_add_ω3_add_one

theorem norm_ω3 : ‖ω3‖ = 1 := by
  refine (pow_left_inj₀ (norm_nonneg ω3) zero_le_one (by norm_num : 3 ≠ 0)).mp ?_
  rw [← norm_pow, ω3_cubed, norm_one, one_pow]

theorem norm_ω3_sq : ‖ω3 ^ 2‖ = 1 := by
  rw [norm_pow, norm_ω3, one_pow]

theorem prod_three_roots_X :
    (1 - C ω3 * X) * (1 - C (ω3 ^ 2) * X) * (1 - C (1 : ℂ) * X) = (1 - X ^ 3 : ℂ[X]) := by
  have h1 : ω3 + ω3 ^ 2 + 1 = 0 := by linear_combination ω3_sq_add_ω3_add_one
  have h2 : ω3 * ω3 ^ 2 = 1 := by
    rw [show ω3 * ω3 ^ 2 = ω3 ^ 3 by ring, ω3_cubed]
  have h3 : ω3 + ω3 ^ 2 + ω3 * ω3 ^ 2 = 0 := by rw [h2]; exact h1
  calc (1 - C ω3 * X) * (1 - C (ω3 ^ 2) * X) * (1 - C (1 : ℂ) * X)
      = 1 - C (ω3 + ω3 ^ 2 + 1) * X + C (ω3 + ω3 ^ 2 + ω3 * ω3 ^ 2) * X ^ 2 -
          C (ω3 * ω3 ^ 2) * X ^ 3 := by
        simp only [map_one, map_add, map_mul]
        ring
    _ = 1 - X ^ 3 := by
        rw [h1, h3, h2, map_zero, map_one]
        ring

/-! ### Binomial-series coefficients of `(1 + w)^{-1/ν}` -/

-- The following proof tracks two proofs in Mathlib. Its statement and induction track
-- `descPochhammer_eval_eq_prod_range`, in Mathlib/RingTheory/Polynomial/Pochhammer.lean:
--   Copyright (c) 2020 Kim Morrison. All rights reserved.
--   Released under Apache 2.0 license as described in the file LICENSE.
--   Authors: Kim Morrison
-- Its `smeval` rewrites track `Polynomial.descPochhammer_smeval_eq_descFactorial`, in
-- Mathlib/RingTheory/Binomial.lean:
--   Copyright (c) 2023 Scott Carnahan. All rights reserved.
--   Released under Apache 2.0 license as described in the file LICENSE.
--   Authors: Scott Carnahan
private theorem descPochhammer_smeval_eq_prod (a : ℂ) (n : ℕ) :
    (descPochhammer ℤ n).smeval a = ∏ j ∈ Finset.range n, (a - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, Finset.prod_range_succ]
    simp

private theorem prod_add_le_factorial (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    ∏ j ∈ Finset.range n, (ε + j) ≤ n.factorial * ε := by
  induction n, hn using Nat.le_induction with
  | base => simp [Nat.factorial]
  | succ m hm ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ]
    push_cast
    have hp : 0 ≤ ∏ j ∈ Finset.range m, (ε + (j : ℝ)) :=
      Finset.prod_nonneg fun j _ => by positivity
    calc (∏ j ∈ Finset.range m, (ε + (j : ℝ))) * (ε + m)
        ≤ (m.factorial * ε) * (m + 1) := mul_le_mul ih (by linarith) (by positivity) (by positivity)
      _ = (m + 1) * m.factorial * ε := by ring

private theorem norm_choose_le (ν : ℕ) (hν : 1 ≤ ν) (n : ℕ) (hn : 1 ≤ n) :
    ‖Ring.choose (-(ν : ℂ)⁻¹) n‖ ≤ (ν : ℝ)⁻¹ := by
  have hν1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hε1 : (ν : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hν1
  rw [Ring.choose_eq_smul, descPochhammer_smeval_eq_prod, smul_eq_mul, norm_mul, norm_inv,
    Complex.norm_natCast, norm_prod]
  have hterm : ∀ j ∈ Finset.range n, ‖(-(ν : ℂ)⁻¹ - (j : ℂ))‖ = (ν : ℝ)⁻¹ + j := by
    intro j _
    rw [show (-(ν : ℂ)⁻¹ - (j : ℂ)) = -((((ν : ℝ)⁻¹ + j : ℝ)) : ℂ) by push_cast; ring, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [Finset.prod_congr rfl hterm, inv_mul_le_iff₀ (by positivity)]
  exact prod_add_le_factorial _ (by positivity) hε1 n hn

/-! ### Truncations of `(1 - z^m)^{-1/ν}` for general `m ≥ 1` -/

private theorem binomialSeries_pow (a : ℂ) :
    ∀ k : ℕ, (PowerSeries.binomialSeries ℂ a) ^ k = PowerSeries.binomialSeries ℂ ((k : ℂ) * a)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, binomialSeries_pow a k, ← PowerSeries.binomialSeries_add]
    congr 1; push_cast; ring

private theorem binomialSeries_inv_pow (ν : ℕ) (hν : ν ≠ 0) :
    (PowerSeries.binomialSeries ℂ (-(ν : ℂ)⁻¹)) ^ ν * (1 + PowerSeries.X) = 1 := by
  have hνC : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  rw [binomialSeries_pow, mul_neg, mul_inv_cancel₀ hνC,
    show (1 + PowerSeries.X : PowerSeries ℂ) = PowerSeries.binomialSeries ℂ ((1 : ℕ) : ℂ) by
      rw [PowerSeries.binomialSeries_nat, pow_one],
    ← PowerSeries.binomialSeries_add]
  simp

private theorem X_pow_dvd_sub_of_trunc_eq {n : ℕ} {P Q : ℂ[X]}
    (h : PowerSeries.trunc n (P : PowerSeries ℂ) = PowerSeries.trunc n (Q : PowerSeries ℂ)) :
    (X : ℂ[X]) ^ n ∣ P - Q := by
  rw [X_pow_dvd_iff]
  intro d hd
  have := congrArg (fun p : ℂ[X] => p.coeff d) h
  simp only [PowerSeries.coeff_trunc, hd, ite_true, Polynomial.coeff_coe] at this
  rw [coeff_sub, this, sub_self]

private theorem trunc_pow_mul (ν N : ℕ) (hν : ν ≠ 0) :
    (X : ℂ[X]) ^ N ∣
      (PowerSeries.trunc N (PowerSeries.binomialSeries ℂ (-(ν : ℂ)⁻¹))) ^ ν * (1 + X) - 1 := by
  apply X_pow_dvd_sub_of_trunc_eq
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one,
    Polynomial.coe_X]
  rw [← PowerSeries.trunc_trunc_mul, PowerSeries.trunc_trunc_pow, PowerSeries.trunc_trunc_mul,
    binomialSeries_inv_pow ν hν]

private theorem comp_neg_pow (m ν N : ℕ) (G : ℂ[X])
    (h : (X : ℂ[X]) ^ N ∣ G ^ ν * (1 + X) - 1) :
    (X : ℂ[X]) ^ (m * N) ∣ (G.comp (-X ^ m)) ^ ν * (1 - X ^ m) - 1 := by
  obtain ⟨Q, hQ⟩ := h
  have hc := congrArg (fun p : ℂ[X] => p.comp (-X ^ m)) hQ
  simp only [sub_comp, mul_comp, pow_comp, add_comp, one_comp, X_comp] at hc
  rw [← sub_eq_add_neg] at hc
  refine ⟨(-1) ^ N * Q.comp (-X ^ m), ?_⟩
  rw [hc, neg_pow (X ^ m : ℂ[X]) N, pow_mul]
  ring

private def gPolyGen (m ν N' : ℕ) : ℂ[X] :=
  (PowerSeries.trunc (N' + 1) (PowerSeries.binomialSeries ℂ (-(ν : ℂ)⁻¹))).comp (-X ^ m)

private theorem gPolyGen_dvd (m ν N' : ℕ) (hν : ν ≠ 0) :
    (X : ℂ[X]) ^ (m * (N' + 1)) ∣ gPolyGen m ν N' ^ ν * (1 - X ^ m) - 1 :=
  comp_neg_pow m ν (N' + 1) _ (trunc_pow_mul ν (N' + 1) hν)

private theorem gPolyGen_eval (m ν N' : ℕ) (z : ℂ) :
    (gPolyGen m ν N').eval z =
      ∑ i ∈ Finset.range (N' + 1), Ring.choose (-(ν : ℂ)⁻¹) i * (-z ^ m) ^ i := by
  rw [gPolyGen, eval_comp, eval_neg, eval_pow, eval_X, ← eval₂_id,
    PowerSeries.eval₂_trunc_eq_sum_range]
  simp only [RingHom.id_apply, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]

private theorem gPolyGen_coeff_zero {m : ℕ} (hm : 1 ≤ m) (ν N' : ℕ) :
    (gPolyGen m ν N').coeff 0 = 1 := by
  have hm0 : m ≠ 0 := by omega
  rw [coeff_zero_eq_eval_zero, gPolyGen_eval, zero_pow hm0, Finset.sum_range_succ']
  simp

private theorem one_le_of_root (N' : ℕ) (c : ℕ → ℂ) (ε B : ℝ) (hB : 1 ≤ B) (hc0 : c 0 = 1)
    (hc : ∀ i, 1 ≤ i → ‖c i‖ ≤ ε) (w : ℂ) (hw : ‖w‖ ≤ B)
    (hroot : ∑ i ∈ Finset.range (N' + 1), c i * w ^ i = 0) : 1 ≤ N' * B ^ N' * ε := by
  rw [Finset.sum_range_succ', hc0, pow_zero, one_mul] at hroot
  have hsum : ∑ i ∈ Finset.range N', c (i + 1) * w ^ (i + 1) = -1 := by
    linear_combination hroot
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hc 1 le_rfl)
  calc (1 : ℝ) = ‖∑ i ∈ Finset.range N', c (i + 1) * w ^ (i + 1)‖ := by rw [hsum]; simp
    _ ≤ ∑ i ∈ Finset.range N', ‖c (i + 1) * w ^ (i + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range N', ε * B ^ N' := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul, norm_pow]
      have hi' : i + 1 ≤ N' := Finset.mem_range.1 hi
      exact mul_le_mul (hc (i + 1) (Nat.le_add_left 1 i))
        ((pow_le_pow_left₀ (norm_nonneg w) hw (i + 1)).trans (pow_le_pow_right₀ hB hi'))
        (pow_nonneg (norm_nonneg w) _) hε
    _ = N' * B ^ N' * ε := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private theorem gPolyGen_inv_root_le {m : ℕ} (hm : 1 ≤ m) (ν N' : ℕ) (hν : 1 ≤ ν) (τ : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hlarge : (N' : ℝ) * (τ⁻¹ ^ m) ^ N' < ν) (ρ : ℂ)
    (hρ : ρ ∈ (gPolyGen m ν N').roots) : ‖ρ⁻¹‖ ≤ τ := by
  have hg0 : gPolyGen m ν N' ≠ 0 := fun h => by simpa [h] using gPolyGen_coeff_zero hm ν N'
  have hroot : ∑ i ∈ Finset.range (N' + 1), Ring.choose (-(ν : ℂ)⁻¹) i * (-ρ ^ m) ^ i = 0 := by
    rw [← gPolyGen_eval]
    exact (mem_roots hg0).1 hρ
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    have hm0 : m ≠ 0 := by omega
    rw [zero_pow hm0, Finset.sum_range_succ'] at hroot
    simp at hroot
  by_contra hlt
  rw [not_le, norm_inv] at hlt
  have hρn : 0 < ‖ρ‖ := norm_pos_iff.2 hρ0
  have hρlt : ‖ρ‖ < τ⁻¹ := (lt_inv_comm₀ hτ0 hρn).1 hlt
  have hw : ‖-ρ ^ m‖ ≤ τ⁻¹ ^ m := by
    rw [norm_neg, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hρlt.le m
  have hB : 1 ≤ τ⁻¹ ^ m := one_le_pow₀ ((one_le_inv₀ hτ0).2 hτ1)
  have h1 := one_le_of_root N' (Ring.choose (-(ν : ℂ)⁻¹)) (ν : ℝ)⁻¹ (τ⁻¹ ^ m) hB
    (Ring.choose_zero_right _) (fun i hi => norm_choose_le ν hν i hi) (-ρ ^ m) hw hroot
  have hν0 : (0 : ℝ) < ν := by exact_mod_cast hν
  have h2 : (N' : ℝ) * (τ⁻¹ ^ m) ^ N' * (ν : ℝ)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hν0]
    exact hlarge
  linarith

private theorem eq_prod_one_sub_inv_roots (p : ℂ[X]) (h0 : p.coeff 0 = 1) :
    p = (p.roots.map fun ρ => 1 - C ρ⁻¹ * X).prod := by
  have hp : p ≠ 0 := fun h => by simp [h] at h0
  have hne : ∀ ρ ∈ p.roots, ρ ≠ 0 := by
    intro ρ hρ hρ0
    rw [mem_roots hp, IsRoot.def, hρ0, ← coeff_zero_eq_eval_zero, h0] at hρ
    exact one_ne_zero hρ
  have h1 := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))
  have h2 : (p.roots.map fun a => X - C a).prod
      = C (p.roots.map fun a => -a).prod * (p.roots.map fun ρ => 1 - C ρ⁻¹ * X).prod := by
    rw [map_multiset_prod C, Multiset.map_map, ← Multiset.prod_map_mul]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a ha => ?_)
    simp only [Function.comp_apply]
    calc X - C a = -C a + C (a * a⁻¹) * X := by
          rw [mul_inv_cancel₀ (hne a ha), C_1, one_mul, neg_add_eq_sub]
      _ = C (-a) * (1 - C a⁻¹ * X) := by rw [C_mul, C_neg]; ring
  have h3 : ((p.roots.map fun ρ => 1 - C ρ⁻¹ * X).prod).coeff 0 = 1 := by
    rw [coeff_zero_multiset_prod]
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨ρ, _, rfl⟩ := Multiset.mem_map.1 hf
    simp
  have h4 : p = C (p.leadingCoeff * (p.roots.map fun a => -a).prod)
      * (p.roots.map fun ρ => 1 - C ρ⁻¹ * X).prod := by
    rw [C_mul, mul_assoc, ← h2]
    exact h1.symm
  have h5 : p.leadingCoeff * (p.roots.map fun a => -a).prod = 1 := by
    have := congrArg (fun f : ℂ[X] => f.coeff 0) h4
    simp only [coeff_C_mul, h3, h0, mul_one] at this
    exact this.symm
  rw [h5, C_1, one_mul] at h4
  exact h4

private def RootsGood (r : ℝ) (p : ℂ[X]) : Prop :=
  ∃ l : List ℂ, (∀ v ∈ l, ‖v‖ ≤ r) ∧ p = (l.map fun v => (1 - C v * X : ℂ[X])).prod

private theorem rootsGood_one (r : ℝ) : RootsGood r 1 := ⟨[], by simp, by simp⟩

private theorem rootsGood_mul {r : ℝ} {p q : ℂ[X]} (hp : RootsGood r p) (hq : RootsGood r q) :
    RootsGood r (p * q) := by
  obtain ⟨l, hl, rfl⟩ := hp
  obtain ⟨m, hm, rfl⟩ := hq
  refine ⟨l ++ m, ?_, by simp⟩
  intro v hv
  rcases List.mem_append.1 hv with h | h
  · exact hl v h
  · exact hm v h

private theorem rootsGood_pow {r : ℝ} {p : ℂ[X]} (hp : RootsGood r p) (k : ℕ) :
    RootsGood r (p ^ k) := by
  induction k with
  | zero => simpa using rootsGood_one r
  | succ k ih => rw [pow_succ]; exact rootsGood_mul ih hp

private theorem rootsGood_multiset {r : ℝ} (s : Multiset ℂ) (hs : ∀ v ∈ s, ‖v‖ ≤ r) :
    RootsGood r (s.map fun v => (1 - C v * X : ℂ[X])).prod :=
  ⟨s.toList, fun v hv => hs v (Multiset.mem_toList.1 hv), by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]⟩

private theorem dvd_add_pad (D₀ M : ℕ) (hM : 1 ≤ M) : M ∣ D₀ + (M - D₀ % M) % M := by
  by_cases h0 : D₀ % M = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, add_zero]
    exact Nat.dvd_of_mod_eq_zero h0
  · have hlt : D₀ % M < M := Nat.mod_lt D₀ (by omega)
    have hsub : M - D₀ % M < M := by omega
    rw [Nat.mod_eq_of_lt hsub]
    refine ⟨D₀ / M + 1, ?_⟩
    have hdm := Nat.div_add_mod D₀ M
    have hle : D₀ % M ≤ M := hlt.le
    calc D₀ + (M - D₀ % M)
        = (M * (D₀ / M) + D₀ % M) + (M - D₀ % M) := by nth_rw 1 [← hdm]
      _ = M * (D₀ / M) + (D₀ % M + (M - D₀ % M)) := by ring
      _ = M * (D₀ / M) + M := by rw [Nat.add_sub_of_le hle]
      _ = M * (D₀ / M + 1) := by ring

private theorem exists_padded_middle {m : ℕ} (hm : 1 ≤ m) (q M offset : ℕ) (hM : 1 ≤ M)
    (r : ℝ) (hr : 0 < r) :
    ∃ L : List ℂ, 2 * q + 2 ≤ L.length ∧ M ∣ (L.length + offset) ∧ (∀ v ∈ L, ‖v‖ ≤ r) ∧
      (X : ℂ[X]) ^ q ∣ (L.map fun v => (1 - C v * X : ℂ[X])).prod * (1 - X ^ m) - 1 := by
  obtain ⟨τ, hτ0, hτ1, hτr⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ ≤ r :=
    ⟨min r 1, lt_min hr one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨N', hqN⟩ : ∃ N' : ℕ, q ≤ m * (N' + 1) := ⟨q, by nlinarith⟩
  obtain ⟨ν, hν1, hlarge⟩ : ∃ ν : ℕ, 1 ≤ ν ∧ (N' : ℝ) * (τ⁻¹ ^ m) ^ N' < ν := by
    refine ⟨⌊(N' : ℝ) * (τ⁻¹ ^ m) ^ N'⌋₊ + 1, Nat.le_add_left 1 _, ?_⟩
    push_cast
    exact Nat.lt_floor_add_one _
  have hν0 : ν ≠ 0 := by omega
  have hfac := eq_prod_one_sub_inv_roots (gPolyGen m ν N') (gPolyGen_coeff_zero hm ν N')
  have hgood : RootsGood τ (gPolyGen m ν N') := by
    have hmap : ((gPolyGen m ν N').roots.map fun ρ => 1 - C ρ⁻¹ * X)
        = (((gPolyGen m ν N').roots.map (·⁻¹)).map fun v => (1 - C v * X : ℂ[X])) := by
      rw [Multiset.map_map]; rfl
    rw [hfac, hmap]
    refine rootsGood_multiset _ fun v hv => ?_
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hv
    exact gPolyGen_inv_root_le hm ν N' hν1 τ hτ0 hτ1 hlarge ρ hρ
  obtain ⟨l, hl, hlprod⟩ := rootsGood_pow hgood ν
  let L₀ : List ℂ := l ++ List.replicate (2 * q + 2) 0
  let pad : ℕ := (M - (L₀.length + offset) % M) % M
  refine ⟨L₀ ++ List.replicate pad 0, ?_, ?_, ?_, ?_⟩
  · simp only [L₀, List.length_append, List.length_replicate]; omega
  · have hlen : (L₀ ++ List.replicate pad 0).length + offset =
        (L₀.length + offset) + pad := by
      simp only [List.length_append, List.length_replicate]; omega
    rw [hlen]
    exact dvd_add_pad (L₀.length + offset) M hM
  · intro v hv
    rcases List.mem_append.1 hv with h | h
    · rcases List.mem_append.1 h with h1 | h1
      · exact (hl v h1).trans hτr
      · rw [List.eq_of_mem_replicate h1]; simpa using hr.le
    · rw [List.eq_of_mem_replicate h]; simpa using hr.le
  · have hprod : ((L₀ ++ List.replicate pad 0).map fun v => (1 - C v * X : ℂ[X])).prod =
        gPolyGen m ν N' ^ ν := by
      simp [L₀, hlprod]
    rw [hprod]
    exact (pow_dvd_pow X hqN).trans (gPolyGen_dvd m ν N' hν0)

/-- **2-root multiplier theorem** (`(1 + z)(1 - z) = 1 - z²`) with slot divisibility `M ∣ (d + 1)`
and slack `2 * q + 2 ≤ d`. -/
theorem exists_multipliers_two (q M : ℕ) (hM : 1 ≤ M) (r : ℝ) (hr : 0 < r) :
    ∃ d : ℕ, 2 * q + 2 ≤ d ∧ M ∣ (d + 1) ∧ ∃ u : Fin (d + 1) → ℂ,
      u 0 = -1 ∧ u (Fin.last d) = 1 ∧
      (∀ t, t ≠ 0 → t ≠ Fin.last d → ‖u t‖ ≤ r) ∧
      (X : ℂ[X]) ^ q ∣ (∏ t, (1 - C (u t) * X)) - 1 := by
  obtain ⟨L, hLlen, hdvd, hL, hLprod⟩ :=
    exists_padded_middle (m := 2) (by omega) q M 2 hM r hr
  refine ⟨L.length + 1, by omega, hdvd,
    Fin.cons (-1) (Fin.snoc (α := fun _ => ℂ) (fun i : Fin L.length => L[i.1]) 1),
    by simp, ?_, ?_, ?_⟩
  · rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
  · intro t
    refine Fin.cases ?_ (fun s => ?_) t
    · intro h; exact absurd rfl h
    · refine Fin.lastCases ?_ (fun i => ?_) s
      · intro _ h; exact absurd (Fin.succ_last _) h
      · intro _ _
        rw [Fin.cons_succ, Fin.snoc_castSucc]
        exact hL _ (List.getElem_mem _)
  · rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fin.prod_univ_fun_getElem L (fun v => (1 - C v * X : ℂ[X]))]
    convert hLprod using 1
    rw [C_neg, C_1]
    ring

/-- **3-root multiplier theorem** (`(1 - ω₃ z)(1 - ω₃² z)(1 - z) = 1 - z³`) with slot divisibility
`M ∣ (d + 1)` and slack `2 * q + 2 ≤ d`. -/
theorem exists_multipliers_three (q M : ℕ) (hM : 1 ≤ M) (r : ℝ) (hr : 0 < r) :
    ∃ d : ℕ, 2 * q + 2 ≤ d ∧ M ∣ (d + 1) ∧ ∃ (hd2 : 2 ≤ d) (u : Fin (d + 1) → ℂ),
      u 0 = ω3 ∧ u ⟨1, by omega⟩ = ω3 ^ 2 ∧ u (Fin.last d) = 1 ∧
      (∀ t, t ≠ 0 → t ≠ ⟨1, by omega⟩ → t ≠ Fin.last d → ‖u t‖ ≤ r) ∧
      (X : ℂ[X]) ^ q ∣ (∏ t, (1 - C (u t) * X)) - 1 := by
  obtain ⟨L, hLlen, hdvd, hL, hLprod⟩ :=
    exists_padded_middle (m := 3) (by omega) q M 3 hM r hr
  have hd2 : 2 ≤ L.length + 2 := by omega
  let u : Fin (L.length + 2 + 1) → ℂ :=
    Fin.cons ω3 (Fin.cons (ω3 ^ 2)
      (Fin.snoc (α := fun _ => ℂ) (fun i : Fin L.length => L[i.1]) 1))
  refine ⟨L.length + 2, by omega, hdvd, hd2, u, by simp [u], ?_, ?_, ?_, ?_⟩
  · change u (Fin.succ 0) = ω3 ^ 2
    simp [u]
  · change u (Fin.succ (Fin.succ (Fin.last L.length))) = 1
    simp [u]
  · intro t
    refine Fin.cases ?_ (fun s => ?_) t
    · intro h0; exact absurd rfl h0
    · refine Fin.cases ?_ (fun w => ?_) s
      · intro _ h1; exact absurd rfl h1
      · refine Fin.lastCases ?_ (fun i => ?_) w
        · intro _ _ hl
          exact absurd rfl hl
        · intro _ _ _
          simp only [u, Fin.cons_succ, Fin.snoc_castSucc]
          exact hL _ (List.getElem_mem _)
  · rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    simp only [u, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fin.prod_univ_fun_getElem L (fun v => (1 - C v * X : ℂ[X]))]
    have hrew : (1 - C ω3 * X) * ((1 - C (ω3 ^ 2) * X) *
        ((List.map (fun v => (1 - C v * X : ℂ[X])) L).prod * (1 - C (1 : ℂ) * X))) =
        (List.map (fun v => (1 - C v * X : ℂ[X])) L).prod *
          ((1 - C ω3 * X) * (1 - C (ω3 ^ 2) * X) * (1 - C (1 : ℂ) * X)) := by
      ring
    rw [hrew, prod_three_roots_X]
    exact hLprod

end TruthMines.Core.OperatorTheory.CoupledBlocks
