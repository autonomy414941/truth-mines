-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/Kernel.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.EulerSum
public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.CharacterSumsCommon

@[expose] public section
noncomputable section

open Complex Filter Set Topology Metric LSeries ArithmeticFunction
open scoped ComplexConjugate LSeries.notation

namespace TruthMines.Results.TwistPatterns.Reflection

def ppT (m : ℕ) (u : ℂ) (x : Nat.Primes × ℕ) : ℂ :=
  (Real.log x.1 : ℂ) / ((x.1 ^ (x.2 + m) : ℕ) : ℂ) ^ u

def ppB (m : ℕ) (y : ℝ) (x : Nat.Primes × ℕ) : ℝ :=
  Real.log x.1 * (x.1 : ℝ) ^ (-(m * y)) * ((2 : ℝ) ^ (-y)) ^ x.2

lemma ppB_nonneg (m : ℕ) (y : ℝ) (x : Nat.Primes × ℕ) : 0 ≤ ppB m y x := by
  have hp1 : (1 : ℝ) ≤ x.1 := by exact_mod_cast x.1.prop.one_lt.le
  unfold ppB
  have := Real.log_nonneg hp1
  positivity

lemma ppT_norm (m : ℕ) {u : ℂ} {y : ℝ} (hy : 0 < y) (hyu : y ≤ u.re) (x : Nat.Primes × ℕ) :
    ‖ppT m u x‖ ≤ ppB m y x := by
  obtain ⟨p, k⟩ := x
  have hp1 : (1 : ℝ) < p := by exact_mod_cast p.prop.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1.le
  have hn : 0 < (p : ℕ) ^ (k + m) := pow_pos p.prop.pos _
  simp only [ppT, ppB]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog,
    norm_natCast_cpow_of_pos hn, div_eq_mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hlog
  have e : (((p : ℕ) ^ (k + m) : ℕ) : ℝ) ^ u.re = (p : ℝ) ^ (((k + m : ℕ) : ℝ) * u.re) := by
    rw [Real.rpow_natCast_mul hp0.le, Nat.cast_pow]
  rw [e, ← Real.rpow_neg hp0.le]
  have h2p : (2 : ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  calc (p : ℝ) ^ (-(((k + m : ℕ) : ℝ) * u.re))
      ≤ (p : ℝ) ^ (-(m * y) + -(k * y)) := by
        refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
        push_cast
        nlinarith [k.cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
    _ = (p : ℝ) ^ (-(m * y)) * ((p : ℝ) ^ (-y)) ^ k := by
        rw [Real.rpow_add hp0, ← Real.rpow_mul_natCast hp0.le]
        ring_nf
    _ ≤ (p : ℝ) ^ (-(m * y)) * ((2 : ℝ) ^ (-y)) ^ k := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity)
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) h2p (by linarith)

lemma ppB_summable (m : ℕ) {y : ℝ} (hy : 0 < y) (hmy : 1 < m * y) : Summable (ppB m y) :=
  (summable_log_rpow hmy).mul_of_nonneg
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
    (fun p => mul_nonneg (Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (fun k => by positivity)

def ppA (a : ℕ → ℂ) (m : ℕ) (u : ℂ) (x : Nat.Primes × ℕ) : ℂ := a x.1 ^ (x.2 + m) * ppT m u x

lemma ppA_norm {a : ℕ → ℂ} (ha : ∀ p : Nat.Primes, ‖a p‖ ≤ 1) (m : ℕ) {u : ℂ} {y : ℝ}
    (hy : 0 < y) (hyu : y ≤ u.re) (x : Nat.Primes × ℕ) : ‖ppA a m u x‖ ≤ ppB m y x := by
  rw [ppA, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (ha x.1))).trans
    (ppT_norm m hy hyu x)

lemma ppA_summable {a : ℕ → ℂ} (ha : ∀ p : Nat.Primes, ‖a p‖ ≤ 1) (m : ℕ) {u : ℂ} {y : ℝ}
    (hy : 0 < y) (hmy : 1 < m * y) (hyu : y ≤ u.re) : Summable (ppA a m u) :=
  Summable.of_norm_bounded (ppB_summable m hy hmy) (ppA_norm ha m hy hyu)

def PpG (a : ℕ → ℂ) (u : ℂ) : ℂ := ∑' x, ppA a 2 u x

lemma PpG_norm {a : ℕ → ℂ} (ha : ∀ p : Nat.Primes, ‖a p‖ ≤ 1) {u : ℂ} {y : ℝ} (hy : 1 / 2 < y)
    (hyu : y ≤ u.re) : ‖PpG a u‖ ≤ ∑' x, ppB 2 y x :=
  tsum_of_norm_bounded (ppB_summable 2 (by linarith) (by push_cast; linarith)).hasSum
    (ppA_norm ha 2 (by linarith) hyu)

lemma PpG_diff {a : ℕ → ℂ} (ha : ∀ p : Nat.Primes, ‖a p‖ ≤ 1) :
    DifferentiableOn ℂ (PpG a) {u | 1 / 2 < u.re} := by
  intro w hw
  have hw' : 1 / 2 < w.re := hw
  set y := (w.re + 1 / 2) / 2 with hy
  have hU : IsOpen {u : ℂ | y < u.re} := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ (fun u => ∑' x, ppA a 2 u x) {u : ℂ | y < u.re} := by
    refine differentiableOn_tsum_of_summable_norm
      (ppB_summable 2 (y := y) (by linarith) (by push_cast; linarith)) (fun x => ?_) hU
      (fun x u hu => ppA_norm ha 2 (by linarith) (le_of_lt hu) x)
    intro u _
    have hn : (((x.1 : ℕ) ^ (x.2 + 2) : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos x.1.prop.pos _).ne'
    refine DifferentiableAt.differentiableWithinAt ?_
    exact (differentiableAt_const _).mul ((differentiableAt_const _).div
      (differentiableAt_id.const_cpow (Or.inl hn)) (fun h => hn ((cpow_eq_zero_iff _ _).1 h).1))
  exact (hd.differentiableAt (hU.mem_nhds (by show y < w.re; linarith))).differentiableWithinAt

lemma split_gen {a : ℕ → ℂ} (hpow : ∀ (p : Nat.Primes) (k : ℕ), a ((p : ℕ) ^ (k + 1)) = a p ^ (k + 1))
    (ha : ∀ p : Nat.Primes, ‖a p‖ ≤ 1) {u : ℂ} (hu : 1 < u.re) :
    LSeries (fun n => a n * Λ n) u =
      (∑' p : Nat.Primes, a p * (Real.log p : ℂ) * (p : ℂ) ^ (-u)) + PpG a u := by
  have hs1 : Summable (ppA a 1 u) :=
    ppA_summable ha 1 (y := u.re) (by linarith) (by simpa using hu) le_rfl
  have hs2 : Summable (ppA a 2 u) :=
    ppA_summable ha 2 (y := u.re) (by linarith) (by push_cast; linarith) le_rfl
  have hinj : Function.Injective (fun x : Nat.Primes × ℕ => (x.1 : ℕ) ^ (x.2 + 1)) := by
    rintro ⟨p, k⟩ ⟨q, l⟩ h
    obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj p.prop q.prop h
    simp only [Prod.mk.injEq]
    exact ⟨Subtype.ext h1, h2⟩
  have hsupp : Function.support (term (fun n => a n * Λ n) u) ⊆
      range (fun x : Nat.Primes × ℕ => (x.1 : ℕ) ^ (x.2 + 1)) := by
    intro n hn
    rw [Function.mem_support] at hn
    have hn0 : n ≠ 0 := by rintro rfl; exact hn (term_zero _ _)
    rw [term_of_ne_zero hn0] at hn
    have hΛ : Λ n ≠ 0 := by intro h; apply hn; simp [h]
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 (vonMangoldt_ne_zero_iff.1 hΛ)
    exact ⟨(⟨p, hp⟩, k - 1), by simp only; congr 1; omega⟩
  have e : ∀ x : Nat.Primes × ℕ, term (fun n => a n * Λ n) u ((x.1 : ℕ) ^ (x.2 + 1)) =
      ppA a 1 u x := by
    rintro ⟨p, k⟩
    rw [term_of_ne_zero (pow_ne_zero _ p.prop.ne_zero), ppA, ppT, hpow,
      vonMangoldt_apply_pow (Nat.succ_ne_zero k), vonMangoldt_apply_prime p.prop, mul_div_assoc]
  rw [LSeries, ← hinj.tsum_eq hsupp]
  simp only [e]
  rw [hs1.tsum_prod]
  have hk : ∀ p : Nat.Primes, ∑' k, ppA a 1 u (p, k) = ppA a 1 u (p, 0) + ∑' k, ppA a 2 u (p, k) :=
    fun p => by rw [(hs1.prod_factor p).tsum_eq_zero_add]; rfl
  have h0 : Summable (fun p : Nat.Primes => ppA a 1 u (p, 0)) :=
    hs1.comp_injective (i := fun p : Nat.Primes => (p, 0)) (fun a b h => (Prod.ext_iff.1 h).1)
  rw [tsum_congr hk, h0.tsum_add hs2.prod, PpG, hs2.tsum_prod]
  congr 1
  refine tsum_congr fun p => ?_
  simp [ppA, ppT, cpow_neg, div_eq_mul_inv, mul_assoc]


end TruthMines.Results.TwistPatterns.Reflection
