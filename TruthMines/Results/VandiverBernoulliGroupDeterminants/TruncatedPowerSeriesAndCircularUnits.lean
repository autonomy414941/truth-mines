module

public import TruthMines.Results.VandiverBernoulliGroupDeterminants.BernoulliIrregularityAndRaabeIdentity
public import TruthMines.Results.VandiverBernoulliGroupDeterminants.AugmentationMatchedTransfer
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Truncated Mod-`p` Power Series, Bernoulli Logarithm of `(exp T - 1)/T`, and Circular Unit Surjectivity

This module develops the pure-kernel formal power-series calculus modulo `(p, T^p)` over
`PowerSeries (ZMod p)` and the cyclic group ring `(ZMod p → ℤ)` needed for Chatchawan Panraksa's
Proposition 4.8 (*Bernoulli numbers and the integer group determinants of `C_p × C_p`*,
`arXiv:2610.15262v2`, November 2026):

1. Truncated formal derivative `pderivMod`, logarithm `logTrunc`, and exponential `expTrunc` on
   `PowerSeries (ZMod p)` below degree `p`, establishing `logTrunc (A * B) ≡ logTrunc A + logTrunc B`
   and `expTrunc (logTrunc A) ≡ A (mod T^p)`.
2. Exact mod-`p` Bernoulli Taylor coefficients of `logTrunc p (expDivSeries p)` (`(exp T - 1)/T`)
   below degree `p - 1` derived from `bernoulliPowerSeries_mul_exp_sub_one ℚ`.
3. Full surjectivity of circular-unit logarithmic coordinates onto all non-irregular even degrees
   `2 ≤ 2i ≤ p - 3` and degree `1`, together with exact cyclotomic Galois-orbit norm `+1`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.VandiverBernoulliGroupDeterminants

open scoped BigOperators
open Finset PowerSeries

/-! ## Congruence modulo `T^d` on `PowerSeries R` -/

/-- Agreement of two formal power series on all coefficients of degree `< d`. -/
def EqMod {R : Type*} [Semiring R] (d : ℕ) (F G : PowerSeries R) : Prop :=
  ∀ k < d, PowerSeries.coeff k F = PowerSeries.coeff k G

theorem eqMod_refl {R : Type*} [Semiring R] (d : ℕ) (F : PowerSeries R) : EqMod d F F :=
  fun _ _ => rfl

theorem eqMod_symm {R : Type*} [Semiring R] {d : ℕ} {F G : PowerSeries R} (h : EqMod d F G) :
    EqMod d G F :=
  fun k hk => (h k hk).symm

theorem eqMod_trans {R : Type*} [Semiring R] {d : ℕ} {F G H : PowerSeries R}
    (h1 : EqMod d F G) (h2 : EqMod d G H) : EqMod d F H :=
  fun k hk => (h1 k hk).trans (h2 k hk)

theorem eqMod_mono {R : Type*} [Semiring R] {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {F G : PowerSeries R} (h : EqMod d₂ F G) : EqMod d₁ F G :=
  fun k hk => h k (lt_of_lt_of_le hk hd)

theorem eqMod_add {R : Type*} [Semiring R] {d : ℕ} {F₁ F₂ G₁ G₂ : PowerSeries R}
    (hF : EqMod d F₁ F₂) (hG : EqMod d G₁ G₂) : EqMod d (F₁ + G₁) (F₂ + G₂) := by
  intro k hk
  simp [hF k hk, hG k hk]

theorem eqMod_sub {R : Type*} [Ring R] {d : ℕ} {F₁ F₂ G₁ G₂ : PowerSeries R}
    (hF : EqMod d F₁ F₂) (hG : EqMod d G₁ G₂) : EqMod d (F₁ - G₁) (F₂ - G₂) := by
  intro k hk
  simp [hF k hk, hG k hk]

theorem eqMod_neg {R : Type*} [Ring R] {d : ℕ} {F₁ F₂ : PowerSeries R}
    (hF : EqMod d F₁ F₂) : EqMod d (-F₁) (-F₂) := by
  intro k hk
  simp [hF k hk]

theorem eqMod_C_mul {R : Type*} [Semiring R] {d : ℕ} (c : R) {F₁ F₂ : PowerSeries R}
    (hF : EqMod d F₁ F₂) : EqMod d (PowerSeries.C c * F₁) (PowerSeries.C c * F₂) := by
  intro k hk
  simp [hF k hk]

theorem eqMod_mul {R : Type*} [Semiring R] {d : ℕ} {F₁ F₂ G₁ G₂ : PowerSeries R}
    (hF : EqMod d F₁ F₂) (hG : EqMod d G₁ G₂) : EqMod d (F₁ * G₁) (F₂ * G₂) := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hij_eq : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
  rw [hF ij.1 (by omega), hG ij.2 (by omega)]

theorem eqMod_pow {R : Type*} [Semiring R] {d : ℕ} {F₁ F₂ : PowerSeries R}
    (hF : EqMod d F₁ F₂) : ∀ m : ℕ, EqMod d (F₁ ^ m) (F₂ ^ m)
  | 0 => by simp [eqMod_refl]
  | m + 1 => by
    rw [pow_succ, pow_succ]
    exact eqMod_mul (eqMod_pow hF m) hF

theorem eqMod_rescale {R : Type*} [CommSemiring R] {d : ℕ} (a : R) {F₁ F₂ : PowerSeries R}
    (hF : EqMod d F₁ F₂) : EqMod d (PowerSeries.rescale a F₁) (PowerSeries.rescale a F₂) := by
  intro k hk
  simp [PowerSeries.coeff_rescale, hF k hk]

theorem eqMod_X_mul_of_pred {R : Type*} [Semiring R] {d : ℕ} {F G : PowerSeries R}
    (h : EqMod (d - 1) F G) : EqMod d (PowerSeries.X * F) (PowerSeries.X * G) := by
  intro k hk
  cases k with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    exact h k (by omega)

theorem eqMod_of_X_mul {R : Type*} [Semiring R] {d : ℕ} {F G : PowerSeries R}
    (h : EqMod (d + 1) (PowerSeries.X * F) (PowerSeries.X * G)) : EqMod d F G := by
  intro k hk
  have h1 := h (k + 1) (by omega)
  simpa [PowerSeries.coeff_succ_X_mul] using h1

theorem coeff_pow_eq_zero_of_coeff_zero {R : Type*} [Semiring R] {N : PowerSeries R}
    (hN : PowerSeries.coeff 0 N = 0) :
    ∀ {m k : ℕ}, k < m → PowerSeries.coeff k (N ^ m) = 0
  | 0, _, hk => by omega
  | 1, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0; simpa using hN
  | m + 2, k, hk => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hij_eq : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
    by_cases h2 : ij.2 = 0
    · rw [h2, hN, mul_zero]
    · have h1 : ij.1 < m + 1 := by omega
      rw [coeff_pow_eq_zero_of_coeff_zero hN h1, zero_mul]

/-- Over a field, multiplication by a power series with nonzero constant term is injective modulo
`T^d`. -/
theorem eqMod_cancel_unit {K : Type*} [Field K] {d : ℕ} {U F G : PowerSeries K}
    (hU : PowerSeries.coeff 0 U ≠ 0) (hmul : EqMod d (U * F) (U * G)) :
    EqMod d F G := by
  have hdiff : EqMod d (U * (F - G)) 0 := by
    intro k hk
    rw [mul_sub, map_sub, hmul k hk, sub_self, map_zero]
  suffices hzero : ∀ k < d, PowerSeries.coeff k (F - G) = 0 by
    intro k hk
    exact sub_eq_zero.mp (by simpa using hzero k hk)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hmk := hdiff k hk
    rw [map_zero, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hmk
    have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ k)
    rw [← Finset.add_sum_erase _ _ h0_mem] at hmk
    have hrest : ∑ i ∈ (Finset.range (k + 1)).erase 0,
        PowerSeries.coeff i U * PowerSeries.coeff (k - i) (F - G) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
      have hsub_lt : k - i < k := by omega
      rw [ih (k - i) hsub_lt (lt_trans hsub_lt hk), mul_zero]
    rw [hrest, add_zero, Nat.sub_zero] at hmk
    exact (mul_eq_zero.mp hmk).resolve_left hU

/-! ## Formal derivative `pderivMod`, `logTrunc`, and `expTrunc` on `PowerSeries (ZMod p)` -/

/-- Formal derivative `D(∑ c_k T^k) = ∑ (k + 1) c_{k+1} T^k` over any commutative ring. -/
noncomputable def pderivSeries {R : Type*} [CommRing R] (F : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun k => ((k + 1 : ℕ) : R) * PowerSeries.coeff (k + 1) F

@[simp]
theorem coeff_pderivSeries {R : Type*} [CommRing R] (k : ℕ) (F : PowerSeries R) :
    PowerSeries.coeff k (pderivSeries F) = ((k + 1 : ℕ) : R) * PowerSeries.coeff (k + 1) F := by
  simp [pderivSeries]

theorem pderivSeries_add {R : Type*} [CommRing R] (F G : PowerSeries R) :
    pderivSeries (F + G) = pderivSeries F + pderivSeries G := by
  ext k; simp [mul_add]

theorem pderivSeries_sub {R : Type*} [CommRing R] (F G : PowerSeries R) :
    pderivSeries (F - G) = pderivSeries F - pderivSeries G := by
  ext k; simp [mul_sub]

@[simp]
theorem pderivSeries_C {R : Type*} [CommRing R] (c : R) :
    pderivSeries (PowerSeries.C c) = 0 := by
  ext k; simp

@[simp]
theorem pderivSeries_one {R : Type*} [CommRing R] :
    pderivSeries (1 : PowerSeries R) = 0 := by
  simpa using pderivSeries_C (1 : R)

theorem pderivSeries_X {R : Type*} [CommRing R] :
    pderivSeries (PowerSeries.X : PowerSeries R) = 1 := by
  ext k
  cases k <;> simp [PowerSeries.coeff_X, PowerSeries.coeff_one]

theorem pderivSeries_C_mul {R : Type*} [CommRing R] (c : R) (F : PowerSeries R) :
    pderivSeries (PowerSeries.C c * F) = PowerSeries.C c * pderivSeries F := by
  ext k; simp; ring

theorem pderivSeries_finset_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → PowerSeries R) :
    pderivSeries (∑ i ∈ s, f i) = ∑ i ∈ s, pderivSeries (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext k; simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, pderivSeries_add, ih, Finset.sum_insert ha]

/-- Leibniz product rule for `pderivSeries`. -/
theorem pderivSeries_mul {R : Type*} [CommRing R] (F G : PowerSeries R) :
    pderivSeries (F * G) = pderivSeries F * G + F * pderivSeries G := by
  ext k
  simp only [map_add, coeff_pderivSeries, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hL : ∑ i ∈ Finset.range (k + 1),
      (((i + 1 : ℕ) : R) * PowerSeries.coeff (i + 1) F) * PowerSeries.coeff (k - i) G =
      ∑ j ∈ Finset.Ico 1 (k + 2),
        ((j : ℕ) : R) * (PowerSeries.coeff j F * PowerSeries.coeff (k + 1 - j) G) := by
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; have := Finset.mem_range.mp hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ h; omega
    · intro j hj
      have hj_in := Finset.mem_Ico.mp hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : k + 1 - (i + 1) = k - i := by omega
      rw [hsub]; ring
  have hR : ∑ i ∈ Finset.range (k + 1),
      PowerSeries.coeff i F * (((k - i + 1 : ℕ) : R) * PowerSeries.coeff (k - i + 1) G) =
      ∑ j ∈ Finset.range (k + 1),
        (((k + 1 - j : ℕ) : R)) * (PowerSeries.coeff j F * PowerSeries.coeff (k + 1 - j) G) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : k - j + 1 = k + 1 - j := by omega
    rw [hsub]; ring
  rw [hL, hR]
  have hsplit1 : Finset.range (k + 2) = insert 0 (Finset.Ico 1 (k + 2)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hsplit2 : Finset.range (k + 2) = insert (k + 1) (Finset.range (k + 1)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert]; omega
  have hL' : ∑ j ∈ Finset.Ico 1 (k + 2),
      ((j : ℕ) : R) * (PowerSeries.coeff j F * PowerSeries.coeff (k + 1 - j) G) =
      ∑ j ∈ Finset.range (k + 2),
        ((j : ℕ) : R) * (PowerSeries.coeff j F * PowerSeries.coeff (k + 1 - j) G) := by
    rw [hsplit1, Finset.sum_insert (by simp)]
    simp
  have hR' : ∑ j ∈ Finset.range (k + 1),
      (((k + 1 - j : ℕ) : R)) * (PowerSeries.coeff j F * PowerSeries.coeff (k + 1 - j) G) =
      ∑ j ∈ Finset.range (k + 2),
        (((k + 1 - j : ℕ) : R)) * (PowerSeries.coeff j F * PowerSeries.coeff (k + 1 - j) G) := by
    rw [hsplit2, Finset.sum_insert (by simp)]
    simp
  rw [hL', hR', ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hcast : ((j : ℕ) : R) + ((k + 1 - j : ℕ) : R) = ((k + 1 : ℕ) : R) := by
    rw [← Nat.cast_add, Nat.add_sub_of_le hj_le]
  calc
    ((k + 1 : ℕ) : R) * (PowerSeries.coeff j F * PowerSeries.coeff (k + 1 - j) G)
      = (((j : ℕ) : R) + ((k + 1 - j : ℕ) : R)) *
          (PowerSeries.coeff j F * PowerSeries.coeff (k + 1 - j) G) := by rw [hcast]
    _ = ((j : ℕ) : R) * (PowerSeries.coeff j F * PowerSeries.coeff (k + 1 - j) G) +
          ((k + 1 - j : ℕ) : R) * (PowerSeries.coeff j F * PowerSeries.coeff (k + 1 - j) G) := by
        ring

theorem pderivSeries_pow {R : Type*} [CommRing R] (F : PowerSeries R) :
    ∀ m : ℕ, pderivSeries (F ^ m) = PowerSeries.C ((m : ℕ) : R) * F ^ (m - 1) * pderivSeries F
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    rw [pow_succ F (m + 1), pderivSeries_mul, pderivSeries_pow F (m + 1)]
    have hsub1 : m + 1 - 1 = m := by omega
    have hsub2 : m + 2 - 1 = m + 1 := by omega
    rw [hsub1, hsub2, pow_succ F m]
    have hC : PowerSeries.C ((m + 2 : ℕ) : R) = PowerSeries.C ((m + 1 : ℕ) : R) + 1 := by
      rw [show (m + 2 : ℕ) = (m + 1) + 1 by omega, Nat.cast_add, Nat.cast_one, map_add, map_one]
    rw [hC]
    ring

theorem pderivSeries_rescale {R : Type*} [CommRing R] (a : R) (F : PowerSeries R) :
    pderivSeries (PowerSeries.rescale a F) =
      PowerSeries.C a * PowerSeries.rescale a (pderivSeries F) := by
  ext k
  simp only [coeff_pderivSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul]
  rw [pow_succ]
  ring

/-- Injectivity of `pderivSeries` on `PowerSeries (ZMod p)` below degree `d ≤ p`. -/
theorem eqMod_of_pderivSeries {p d : ℕ} [Fact p.Prime] (hd : d ≤ p)
    {F G : PowerSeries (ZMod p)}
    (h0 : PowerSeries.coeff 0 F = PowerSeries.coeff 0 G)
    (hD : EqMod (d - 1) (pderivSeries F) (pderivSeries G)) :
    EqMod d F G := by
  intro k hk
  cases k with
  | zero => exact h0
  | succ k =>
    have hlt_p : k + 1 < p := by omega
    have hne : (((k + 1 : ℕ) : ZMod p)) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hk_eq := hD k (by omega)
    simp only [coeff_pderivSeries] at hk_eq
    exact mul_left_cancel₀ hne hk_eq

/-- Logarithmic-derivative uniqueness below degree `d ≤ p` over `ZMod p`: if `coeff 0 A = 1`,
`coeff 0 G = 1`, and `A * D G ≡ G * D A (mod T^{d - 1})`, then `G ≡ A (mod T^d)`. -/
theorem eqMod_of_cross_pderivSeries {p d : ℕ} [Fact p.Prime] (hd : d ≤ p)
    {A G : PowerSeries (ZMod p)}
    (hA0 : PowerSeries.coeff 0 A = 1) (hG0 : PowerSeries.coeff 0 G = 1)
    (hcross : EqMod (d - 1) (A * pderivSeries G) (G * pderivSeries A)) :
    EqMod d G A := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => rw [hG0, hA0]
    | succ k =>
      have hk_d1 : k < d - 1 := by omega
      have hdiff0 : PowerSeries.coeff k
          (A * (pderivSeries G - pderivSeries A) - (G - A) * pderivSeries A) = 0 := by
        have hrew : A * (pderivSeries G - pderivSeries A) - (G - A) * pderivSeries A =
            A * pderivSeries G - G * pderivSeries A := by ring
        rw [hrew, map_sub, hcross k hk_d1, sub_self]
      rw [map_sub] at hdiff0
      have hsecond : PowerSeries.coeff k ((G - A) * pderivSeries A) = 0 := by
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun ij hij => ?_
        have hij_eq : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
        have hij1_le : ij.1 ≤ k := by omega
        have heq := ih ij.1 (by omega) (by omega)
        rw [map_sub, heq, sub_self, zero_mul]
      rw [hsecond, sub_zero, PowerSeries.coeff_mul,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hdiff0
      have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ k)
      rw [← Finset.add_sum_erase _ _ h0_mem] at hdiff0
      have hrest : ∑ i ∈ (Finset.range (k + 1)).erase 0,
          PowerSeries.coeff i A *
            PowerSeries.coeff (k - i) (pderivSeries G - pderivSeries A) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
        have hlt : k - i + 1 < k + 1 := by omega
        have heq := ih (k - i + 1) hlt (lt_trans hlt hk)
        simp [map_sub, coeff_pderivSeries, heq]
      rw [hrest, add_zero, Nat.sub_zero, hA0, one_mul, map_sub, coeff_pderivSeries,
        coeff_pderivSeries, ← mul_sub] at hdiff0
      have hne : (((k + 1 : ℕ) : ZMod p)) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_left hne)

/-! ## Truncated `expTrunc` and `logTrunc` on `PowerSeries (ZMod p)` -/

/-- Truncated exponential `exp_{< p}(L) = ∑_{m=0}^{p-1} L^m / m!` on `PowerSeries (ZMod p)`. -/
noncomputable def expTrunc (p : ℕ) (L : PowerSeries (ZMod p)) : PowerSeries (ZMod p) :=
  ∑ m ∈ Finset.range p, PowerSeries.C (((m.factorial : ZMod p))⁻¹) * L ^ m

/-- Truncated logarithm `log_{< p}(A) = ∑_{m=1}^{p-1} ((-1)^{m-1} / m) (A - 1)^m` on
`PowerSeries (ZMod p)`. -/
noncomputable def logTrunc (p : ℕ) (A : PowerSeries (ZMod p)) : PowerSeries (ZMod p) :=
  ∑ m ∈ Finset.Ico 1 p,
    PowerSeries.C ((-1 : ZMod p) ^ (m - 1) * ((m : ZMod p))⁻¹) * (A - 1) ^ m

theorem coeff_zero_expTrunc {p : ℕ} [Fact p.Prime] {L : PowerSeries (ZMod p)}
    (hL : PowerSeries.coeff 0 L = 0) :
    PowerSeries.coeff 0 (expTrunc p L) = 1 := by
  have hp : p.Prime := Fact.out
  unfold expTrunc
  rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos)]
  have hrest : ∑ m ∈ (Finset.range p).erase 0,
      PowerSeries.coeff 0 (PowerSeries.C (((m.factorial : ZMod p))⁻¹) * L ^ m) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (Finset.mem_erase.mp hm).1
    rw [PowerSeries.coeff_C_mul, coeff_pow_eq_zero_of_coeff_zero hL hm_pos, mul_zero]
  rw [hrest, add_zero]
  simp

theorem coeff_zero_logTrunc {p : ℕ} (A : PowerSeries (ZMod p))
    (hA : PowerSeries.coeff 0 A = 1) :
    PowerSeries.coeff 0 (logTrunc p A) = 0 := by
  have hN : PowerSeries.coeff 0 (A - 1) = 0 := by rw [map_sub, hA]; simp
  unfold logTrunc
  rw [map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm_pos : 0 < m := (Finset.mem_Ico.mp hm).1
  rw [PowerSeries.coeff_C_mul, coeff_pow_eq_zero_of_coeff_zero hN hm_pos, mul_zero]

theorem eqMod_expTrunc {p d : ℕ} {L₁ L₂ : PowerSeries (ZMod p)}
    (h : EqMod d L₁ L₂) : EqMod d (expTrunc p L₁) (expTrunc p L₂) := by
  intro k hk
  unfold expTrunc
  simp only [map_sum, PowerSeries.coeff_C_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eqMod_pow h m k hk]

theorem eqMod_logTrunc {p d : ℕ} {A₁ A₂ : PowerSeries (ZMod p)}
    (h : EqMod d A₁ A₂) : EqMod d (logTrunc p A₁) (logTrunc p A₂) := by
  intro k hk
  unfold logTrunc
  simp only [map_sum, PowerSeries.coeff_C_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hsub : EqMod d (A₁ - 1) (A₂ - 1) := eqMod_sub h (eqMod_refl d 1)
  rw [eqMod_pow hsub m k hk]

private theorem rescale_C_eq {R : Type*} [CommSemiring R] (a c : R) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext k
  cases k <;> simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C]

theorem rescale_expTrunc (p : ℕ) (a : ZMod p) (L : PowerSeries (ZMod p)) :
    PowerSeries.rescale a (expTrunc p L) = expTrunc p (PowerSeries.rescale a L) := by
  unfold expTrunc
  simp [map_sum, rescale_C_eq]

theorem rescale_logTrunc (p : ℕ) (a : ZMod p) (A : PowerSeries (ZMod p)) :
    PowerSeries.rescale a (logTrunc p A) = logTrunc p (PowerSeries.rescale a A) := by
  unfold logTrunc
  simp [map_sum, rescale_C_eq]

/-- Differential identity `A * D(logTrunc p A) ≡ D A (mod T^{p - 1})` for `coeff 0 A = 1`. -/
theorem mul_pderivSeries_logTrunc {p : ℕ} [Fact p.Prime] {A : PowerSeries (ZMod p)}
    (hA : PowerSeries.coeff 0 A = 1) :
    EqMod (p - 1) (A * pderivSeries (logTrunc p A)) (pderivSeries A) := by
  have hp : p.Prime := Fact.out
  have hD_log : pderivSeries (logTrunc p A) =
      pderivSeries A * ∑ j ∈ Finset.range (p - 1), (1 - A) ^ j := by
    unfold logTrunc
    rw [pderivSeries_finset_sum]
    have hbij : (∑ m ∈ Finset.Ico 1 p,
        pderivSeries (PowerSeries.C ((-1 : ZMod p) ^ (m - 1) * ((m : ZMod p))⁻¹) * (A - 1) ^ m)) =
        ∑ j ∈ Finset.range (p - 1), pderivSeries A * (1 - A) ^ j := by
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; have := Finset.mem_Ico.mp hm; exact Finset.mem_range.mpr (by omega)
      · intro m₁ hm₁ m₂ hm₂ h
        have := Finset.mem_Ico.mp hm₁; have := Finset.mem_Ico.mp hm₂; omega
      · intro j hj
        have := Finset.mem_range.mp hj
        exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        have hm_in := Finset.mem_Ico.mp hm
        have hm_ne : ((m : ZMod p)) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
        rw [pderivSeries_C_mul, pderivSeries_pow, pderivSeries_sub, pderivSeries_one, sub_zero]
        have h1A : PowerSeries.C ((-1 : ZMod p) ^ (m - 1)) * (A - 1) ^ (m - 1) =
            (1 - A) ^ (m - 1) := by
          rw [map_pow, map_neg, map_one, ← mul_pow]
          congr 1
          ring
        calc
          PowerSeries.C ((-1 : ZMod p) ^ (m - 1) * ((m : ZMod p))⁻¹) *
              (PowerSeries.C ((m : ZMod p)) * (A - 1) ^ (m - 1) * pderivSeries A)
            = pderivSeries A *
                (PowerSeries.C (((m : ZMod p))⁻¹ * (m : ZMod p)) *
                  (PowerSeries.C ((-1 : ZMod p) ^ (m - 1)) * (A - 1) ^ (m - 1))) := by
                simp only [← mul_assoc, map_mul]; ring
          _ = pderivSeries A * (1 - A) ^ (m - 1) := by
                rw [inv_mul_cancel₀ hm_ne, map_one, one_mul, h1A]
    rw [hbij, ← Finset.mul_sum]
  rw [hD_log]
  have hgeom : A * (pderivSeries A * ∑ j ∈ Finset.range (p - 1), (1 - A) ^ j) =
      pderivSeries A * (1 - (1 - A) ^ (p - 1)) := by
    have hg : (∑ j ∈ Finset.range (p - 1), (1 - A) ^ j) * (1 - (1 - A)) =
        1 - (1 - A) ^ (p - 1) := by
      have h1 := geom_sum_mul ((1 - A) : PowerSeries (ZMod p)) (p - 1)
      calc
        (∑ j ∈ Finset.range (p - 1), (1 - A) ^ j) * (1 - (1 - A))
          = -((∑ j ∈ Finset.range (p - 1), (1 - A) ^ j) * ((1 - A) - 1)) := by ring
        _ = -((1 - A) ^ (p - 1) - 1) := by rw [h1]
        _ = 1 - (1 - A) ^ (p - 1) := by ring
    calc
      A * (pderivSeries A * ∑ j ∈ Finset.range (p - 1), (1 - A) ^ j)
        = pderivSeries A * ((∑ j ∈ Finset.range (p - 1), (1 - A) ^ j) * (1 - (1 - A))) := by ring
      _ = pderivSeries A * (1 - (1 - A) ^ (p - 1)) := by rw [hg]
  rw [hgeom]
  have hN0 : PowerSeries.coeff 0 (1 - A) = 0 := by rw [map_sub, hA]; simp
  have hpow0 : EqMod (p - 1) ((1 - A) ^ (p - 1)) 0 := by
    intro k hk
    rw [coeff_pow_eq_zero_of_coeff_zero hN0 hk, map_zero]
  have hone : EqMod (p - 1) (1 - (1 - A) ^ (p - 1)) 1 := by
    simpa using eqMod_sub (eqMod_refl (p - 1) 1) hpow0
  simpa using eqMod_mul (eqMod_refl (p - 1) (pderivSeries A)) hone

/-- Differential identity `D(expTrunc p L) ≡ D L * expTrunc p L (mod T^{p - 1})` for
`coeff 0 L = 0`. -/
theorem pderivSeries_expTrunc {p : ℕ} [Fact p.Prime] {L : PowerSeries (ZMod p)}
    (hL : PowerSeries.coeff 0 L = 0) :
    EqMod (p - 1) (pderivSeries (expTrunc p L)) (pderivSeries L * expTrunc p L) := by
  have hp : p.Prime := Fact.out
  have hD_exp : pderivSeries (expTrunc p L) =
      pderivSeries L * ∑ j ∈ Finset.range (p - 1),
        PowerSeries.C (((j.factorial : ZMod p))⁻¹) * L ^ j := by
    unfold expTrunc
    rw [pderivSeries_finset_sum, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos)]
    have h0 : pderivSeries (PowerSeries.C (((Nat.factorial 0 : ℕ) : ZMod p)⁻¹) * L ^ 0) = 0 := by
      simp
    rw [h0, zero_add]
    have hbij : (∑ m ∈ (Finset.range p).erase 0,
        pderivSeries (PowerSeries.C (((m.factorial : ZMod p))⁻¹) * L ^ m)) =
        ∑ j ∈ Finset.range (p - 1),
          pderivSeries L * (PowerSeries.C (((j.factorial : ZMod p))⁻¹) * L ^ j) := by
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm
        have hm0 := (Finset.mem_erase.mp hm).1
        have hmlt := Finset.mem_range.mp (Finset.mem_erase.mp hm).2
        exact Finset.mem_range.mpr (by omega)
      · intro m₁ hm₁ m₂ hm₂ h
        have := (Finset.mem_erase.mp hm₁).1; have := (Finset.mem_erase.mp hm₂).1; omega
      · intro j hj
        have := Finset.mem_range.mp hj
        exact ⟨j + 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, by omega⟩
      · intro m hm
        have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
        have hmlt : m < p := Finset.mem_range.mp (Finset.mem_erase.mp hm).2
        have hm_ne : ((m : ZMod p)) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
        rw [pderivSeries_C_mul, pderivSeries_pow]
        have hm_eq : m = (m - 1) + 1 := by omega
        have hfac : (m.factorial : ZMod p) = (m : ZMod p) * ((m - 1).factorial : ZMod p) := by
          calc
            (m.factorial : ZMod p) = (((m - 1 + 1).factorial : ℕ) : ZMod p) := by rw [← hm_eq]
            _ = (((m - 1 + 1 : ℕ) : ZMod p)) * ((m - 1).factorial : ZMod p) := by
                rw [Nat.factorial_succ, Nat.cast_mul]
            _ = (m : ZMod p) * ((m - 1).factorial : ZMod p) := by rw [← hm_eq]
        have hinv : ((m.factorial : ZMod p))⁻¹ * (m : ZMod p) =
            (((m - 1).factorial : ZMod p))⁻¹ := by
          rw [hfac, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hm_ne, mul_one]
        have hC_mul : PowerSeries.C (((m.factorial : ZMod p))⁻¹) * PowerSeries.C ((m : ZMod p)) =
            PowerSeries.C (((m.factorial : ZMod p))⁻¹ * (m : ZMod p)) :=
          (map_mul PowerSeries.C _ _).symm
        calc
          PowerSeries.C (((m.factorial : ZMod p))⁻¹) *
              (PowerSeries.C ((m : ZMod p)) * L ^ (m - 1) * pderivSeries L)
            = (PowerSeries.C (((m.factorial : ZMod p))⁻¹) * PowerSeries.C ((m : ZMod p))) *
                L ^ (m - 1) * pderivSeries L := by ring
          _ = pderivSeries L *
                (PowerSeries.C (((m.factorial : ZMod p))⁻¹ * (m : ZMod p)) * L ^ (m - 1)) := by
                rw [hC_mul]; ring
          _ = pderivSeries L *
                (PowerSeries.C ((((m - 1).factorial : ZMod p))⁻¹) * L ^ (m - 1)) := by
                rw [hinv]
    rw [hbij, ← Finset.mul_sum]
  rw [hD_exp]
  have hrange_split : Finset.range p = insert (p - 1) (Finset.range (p - 1)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert]
    have := hp.pos
    omega
  have hexp_split : expTrunc p L =
      (∑ j ∈ Finset.range (p - 1), PowerSeries.C (((j.factorial : ZMod p))⁻¹) * L ^ j) +
        PowerSeries.C ((((p - 1).factorial : ZMod p))⁻¹) * L ^ (p - 1) := by
    unfold expTrunc
    rw [hrange_split, Finset.sum_insert (by simp), add_comm]
  have htail0 : EqMod (p - 1)
      (PowerSeries.C ((((p - 1).factorial : ZMod p))⁻¹) * L ^ (p - 1)) 0 := by
    intro k hk
    rw [PowerSeries.coeff_C_mul, coeff_pow_eq_zero_of_coeff_zero hL hk, mul_zero, map_zero]
  have htrunc_eq : EqMod (p - 1)
      (∑ j ∈ Finset.range (p - 1), PowerSeries.C (((j.factorial : ZMod p))⁻¹) * L ^ j)
      (expTrunc p L) := by
    rw [hexp_split]
    simpa using eqMod_symm (eqMod_add
      (eqMod_refl (p - 1) (∑ j ∈ Finset.range (p - 1),
        PowerSeries.C (((j.factorial : ZMod p))⁻¹) * L ^ j))
      htail0)
  exact eqMod_mul (eqMod_refl (p - 1) (pderivSeries L)) htrunc_eq

private theorem coeff_zero_mul_eq {R : Type*} [Semiring R] (F G : PowerSeries R) :
    PowerSeries.coeff 0 (F * G) = PowerSeries.coeff 0 F * PowerSeries.coeff 0 G := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

private theorem coeff_zero_pow_eq {R : Type*} [Semiring R] (F : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff 0 (F ^ m) = (PowerSeries.coeff 0 F) ^ m := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

/-- `logTrunc p (A * B) ≡ logTrunc p A + logTrunc p B (mod T^p)` for `coeff 0 A = coeff 0 B = 1`. -/
theorem logTrunc_mul {p : ℕ} [Fact p.Prime] {A B : PowerSeries (ZMod p)}
    (hA : PowerSeries.coeff 0 A = 1) (hB : PowerSeries.coeff 0 B = 1) :
    EqMod p (logTrunc p (A * B)) (logTrunc p A + logTrunc p B) := by
  have hAB : PowerSeries.coeff 0 (A * B) = 1 := by rw [coeff_zero_mul_eq, hA, hB, mul_one]
  apply eqMod_of_pderivSeries le_rfl
  · rw [coeff_zero_logTrunc _ hAB, map_add, coeff_zero_logTrunc _ hA,
      coeff_zero_logTrunc _ hB, add_zero]
  · apply eqMod_cancel_unit (U := A * B) (by rw [hAB]; exact one_ne_zero)
    have hL := mul_pderivSeries_logTrunc hAB
    have hR : EqMod (p - 1) ((A * B) * pderivSeries (logTrunc p A + logTrunc p B))
        (pderivSeries (A * B)) := by
      rw [pderivSeries_add, pderivSeries_mul, mul_add]
      have h1 : (A * B) * pderivSeries (logTrunc p A) = B * (A * pderivSeries (logTrunc p A)) := by
        ring
      have h2 : (A * B) * pderivSeries (logTrunc p B) = A * (B * pderivSeries (logTrunc p B)) := by
        ring
      rw [h1, h2]
      refine eqMod_add ?_ ?_
      · simpa [mul_comm] using eqMod_mul (eqMod_refl (p - 1) B) (mul_pderivSeries_logTrunc hA)
      · exact eqMod_mul (eqMod_refl (p - 1) A) (mul_pderivSeries_logTrunc hB)
    exact eqMod_trans hL (eqMod_symm hR)

theorem logTrunc_pow {p : ℕ} [Fact p.Prime] {A : PowerSeries (ZMod p)}
    (hA : PowerSeries.coeff 0 A = 1) :
    ∀ m : ℕ, EqMod p (logTrunc p (A ^ m)) (PowerSeries.C ((m : ℕ) : ZMod p) * logTrunc p A)
  | 0 => by
    intro k _
    unfold logTrunc
    simp only [pow_zero, sub_self, Nat.cast_zero, map_zero, zero_mul, map_sum]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx_pos : x ≠ 0 := by have := (Finset.mem_Ico.mp hx).1; omega
    rw [zero_pow hx_pos, mul_zero, map_zero]
  | m + 1 => by
    have hAm : PowerSeries.coeff 0 (A ^ m) = 1 := by rw [coeff_zero_pow_eq, hA, one_pow]
    rw [pow_succ]
    refine eqMod_trans (logTrunc_mul hAm hA) ?_
    refine eqMod_trans (eqMod_add (logTrunc_pow hA m) (eqMod_refl p (logTrunc p A))) ?_
    intro k _
    simp [add_mul]

/-- `expTrunc p (L₁ + L₂) ≡ expTrunc p L₁ * expTrunc p L₂ (mod T^p)`. -/
theorem expTrunc_add {p : ℕ} [Fact p.Prime] {L₁ L₂ : PowerSeries (ZMod p)}
    (h1 : PowerSeries.coeff 0 L₁ = 0) (h2 : PowerSeries.coeff 0 L₂ = 0) :
    EqMod p (expTrunc p (L₁ + L₂)) (expTrunc p L₁ * expTrunc p L₂) := by
  have h12 : PowerSeries.coeff 0 (L₁ + L₂) = 0 := by rw [map_add, h1, h2, add_zero]
  let A := expTrunc p L₁ * expTrunc p L₂
  let G := expTrunc p (L₁ + L₂)
  have hA0 : PowerSeries.coeff 0 A = 1 := by
    dsimp only [A]
    rw [coeff_zero_mul_eq, coeff_zero_expTrunc h1, coeff_zero_expTrunc h2, mul_one]
  have hG0 : PowerSeries.coeff 0 G = 1 := coeff_zero_expTrunc h12
  refine eqMod_of_cross_pderivSeries le_rfl hA0 hG0 ?_
  have hDG : EqMod (p - 1) (A * pderivSeries G) (A * ((pderivSeries L₁ + pderivSeries L₂) * G)) := by
    rw [← pderivSeries_add]
    exact eqMod_mul (eqMod_refl (p - 1) A) (pderivSeries_expTrunc h12)
  have hDA : EqMod (p - 1) (G * pderivSeries A) (A * ((pderivSeries L₁ + pderivSeries L₂) * G)) := by
    dsimp only [A]
    rw [pderivSeries_mul]
    have hE1 := pderivSeries_expTrunc h1
    have hE2 := pderivSeries_expTrunc h2
    have hsum : EqMod (p - 1)
        (pderivSeries (expTrunc p L₁) * expTrunc p L₂ +
          expTrunc p L₁ * pderivSeries (expTrunc p L₂))
        ((pderivSeries L₁ * expTrunc p L₁) * expTrunc p L₂ +
          expTrunc p L₁ * (pderivSeries L₂ * expTrunc p L₂)) :=
      eqMod_add (eqMod_mul hE1 (eqMod_refl _ _)) (eqMod_mul (eqMod_refl _ _) hE2)
    refine eqMod_trans (eqMod_mul (eqMod_refl (p - 1) G) hsum) ?_
    intro k _
    have hring : G * ((pderivSeries L₁ * expTrunc p L₁) * expTrunc p L₂ +
        expTrunc p L₁ * (pderivSeries L₂ * expTrunc p L₂)) =
        (expTrunc p L₁ * expTrunc p L₂) * ((pderivSeries L₁ + pderivSeries L₂) * G) := by ring
    rw [hring]
  exact eqMod_trans hDG (eqMod_symm hDA)

/-- `expTrunc p (logTrunc p A) ≡ A (mod T^p)` for `coeff 0 A = 1`. -/
theorem expTrunc_logTrunc {p : ℕ} [Fact p.Prime] {A : PowerSeries (ZMod p)}
    (hA : PowerSeries.coeff 0 A = 1) :
    EqMod p (expTrunc p (logTrunc p A)) A := by
  have hL0 : PowerSeries.coeff 0 (logTrunc p A) = 0 := coeff_zero_logTrunc A hA
  have hG0 : PowerSeries.coeff 0 (expTrunc p (logTrunc p A)) = 1 := coeff_zero_expTrunc hL0
  refine eqMod_of_cross_pderivSeries le_rfl hA hG0 ?_
  have h1 : EqMod (p - 1) (A * pderivSeries (expTrunc p (logTrunc p A)))
      (A * (pderivSeries (logTrunc p A) * expTrunc p (logTrunc p A))) :=
    eqMod_mul (eqMod_refl (p - 1) A) (pderivSeries_expTrunc hL0)
  have h2 : A * (pderivSeries (logTrunc p A) * expTrunc p (logTrunc p A)) =
      expTrunc p (logTrunc p A) * (A * pderivSeries (logTrunc p A)) := by ring
  rw [h2] at h1
  exact eqMod_trans h1 (eqMod_mul (eqMod_refl _ _) (mul_pderivSeries_logTrunc hA))

/-- `logTrunc p (expTrunc p L) ≡ L (mod T^p)` for `coeff 0 L = 0`. -/
theorem logTrunc_expTrunc {p : ℕ} [Fact p.Prime] {L : PowerSeries (ZMod p)}
    (hL : PowerSeries.coeff 0 L = 0) :
    EqMod p (logTrunc p (expTrunc p L)) L := by
  have hE0 : PowerSeries.coeff 0 (expTrunc p L) = 1 := coeff_zero_expTrunc hL
  refine eqMod_of_pderivSeries le_rfl (by rw [coeff_zero_logTrunc _ hE0, hL]) ?_
  apply eqMod_cancel_unit (U := expTrunc p L) (by rw [hE0]; exact one_ne_zero)
  refine eqMod_trans (mul_pderivSeries_logTrunc hE0) ?_
  simpa [mul_comm] using pderivSeries_expTrunc hL

/-! ## Mod-`p` Bernoulli Taylor Expansion of `logTrunc p (expDivSeries p)` -/

/-- Divided truncated exponential `E_div(T) = ∑_{j=0}^{p-2} T^j / (j + 1)!` satisfying
`expTrunc p X - 1 = X * expDivSeries p`. -/
noncomputable def expDivSeries (p : ℕ) : PowerSeries (ZMod p) :=
  ∑ j ∈ Finset.range (p - 1), PowerSeries.C ((((j + 1).factorial : ZMod p))⁻¹) * PowerSeries.X ^ j

theorem coeff_expDivSeries (p k : ℕ) :
    PowerSeries.coeff k (expDivSeries p) =
      if k < p - 1 then (((k + 1).factorial : ZMod p))⁻¹ else 0 := by
  unfold expDivSeries
  rw [map_sum]
  by_cases hk : k < p - 1
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp
    · intro j _ hjk
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp [Ne.symm hjk]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hk))
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_lt : j < p - 1 := Finset.mem_range.mp hj
    have hne : k ≠ j := by omega
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    simp [hne]

theorem coeff_zero_expDivSeries {p : ℕ} (hp_odd : 3 ≤ p) :
    PowerSeries.coeff 0 (expDivSeries p) = 1 := by
  have hpos : 0 < p - 1 := by omega
  rw [coeff_expDivSeries]
  simp [hpos]

theorem expTrunc_X_sub_one {p : ℕ} (hp : p.Prime) :
    expTrunc p PowerSeries.X - 1 = PowerSeries.X * expDivSeries p := by
  ext k
  cases k with
  | zero =>
    let _ : Fact p.Prime := ⟨hp⟩
    have h1 : PowerSeries.coeff 0 (1 : PowerSeries (ZMod p)) = 1 := by
      simp [PowerSeries.coeff_one]
    rw [map_sub, coeff_zero_expTrunc (by simp), h1, sub_self, PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [map_sub, PowerSeries.coeff_succ_X_mul, coeff_expDivSeries]
    have h1 : PowerSeries.coeff (k + 1) (1 : PowerSeries (ZMod p)) = 0 := by
      simp [PowerSeries.coeff_one]
    rw [h1, sub_zero]
    unfold expTrunc
    rw [map_sum]
    by_cases hk : k < p - 1
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single (k + 1)]
      · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        simp
      · intro m _ hmk
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        simp [Ne.symm hmk]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm_lt : m < p := Finset.mem_range.mp hm
      have hne : k + 1 ≠ m := by omega
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp [hne]

/-- All odd coefficients of degree `3 ≤ k ≤ p - 2` of `logTrunc p (expDivSeries p)` vanish,
established directly from the reflection identity `E_div(-X) ≡ exp(-X) * E_div(X) (mod X^{p-1})`. -/
theorem coeff_logTrunc_expDivSeries_odd {p k : ℕ} [Fact p.Prime]
    (hp_odd : 3 ≤ p) (hk_lo : 3 ≤ k) (hk_hi : k ≤ p - 2) (hodd : Odd k) :
    PowerSeries.coeff k (logTrunc p (expDivSeries p)) = 0 := by
  have hp : p.Prime := Fact.out
  let negX : PowerSeries (ZMod p) := PowerSeries.C (-1 : ZMod p) * PowerSeries.X
  have hnegX_0 : PowerSeries.coeff 0 negX = 0 := by simp [negX]
  have hX_0 : PowerSeries.coeff 0 (PowerSeries.X : PowerSeries (ZMod p)) = 0 := by simp
  have hres_X : PowerSeries.rescale (-1 : ZMod p) (PowerSeries.X : PowerSeries (ZMod p)) = negX := by
    ext j; cases j <;> simp [negX, PowerSeries.coeff_X]
  have hE_prod : EqMod p (expTrunc p negX * expTrunc p PowerSeries.X) 1 := by
    have hsum0 : negX + PowerSeries.X = 0 := by
      ext j; simp [negX]
    have hexp0 : expTrunc p 0 = 1 := by
      unfold expTrunc
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos)]
      have hr : ∑ m ∈ (Finset.range p).erase 0,
          PowerSeries.C (((m.factorial : ZMod p))⁻¹) * (0 : PowerSeries (ZMod p)) ^ m = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [zero_pow (Finset.mem_erase.mp hm).1, mul_zero]
      rw [hr, add_zero]; simp
    have hadd := expTrunc_add hnegX_0 hX_0
    rw [hsum0, hexp0] at hadd
    exact eqMod_symm hadd
  have hX_mul_refl : EqMod p
      (PowerSeries.X * PowerSeries.rescale (-1 : ZMod p) (expDivSeries p))
      (PowerSeries.X * (expTrunc p negX * expDivSeries p)) := by
    have hL : PowerSeries.X * PowerSeries.rescale (-1 : ZMod p) (expDivSeries p) =
        -(expTrunc p negX - 1) := by
      have hsub := congrArg (PowerSeries.rescale (-1 : ZMod p)) (expTrunc_X_sub_one hp)
      rw [map_sub, map_one, map_mul, rescale_expTrunc, hres_X] at hsub
      calc
        PowerSeries.X * PowerSeries.rescale (-1 : ZMod p) (expDivSeries p)
          = -(negX * PowerSeries.rescale (-1 : ZMod p) (expDivSeries p)) := by
              dsimp only [negX]; ext j; simp
        _ = -(expTrunc p negX - 1) := by rw [← hsub]
    have hR : PowerSeries.X * (expTrunc p negX * expDivSeries p) =
        expTrunc p negX * (expTrunc p PowerSeries.X - 1) := by
      rw [expTrunc_X_sub_one hp]; ring
    rw [hL, hR]
    intro j hj
    have hmul : expTrunc p negX * (expTrunc p PowerSeries.X - 1) =
        expTrunc p negX * expTrunc p PowerSeries.X - expTrunc p negX := by ring
    rw [hmul, map_sub, hE_prod j hj]
    have hneg_eq : -(expTrunc p negX - 1) = 1 - expTrunc p negX := by ring
    rw [hneg_eq, map_sub]
  have hrefl : EqMod (p - 1)
      (PowerSeries.rescale (-1 : ZMod p) (expDivSeries p))
      (expTrunc p negX * expDivSeries p) := by
    apply eqMod_of_X_mul
    rwa [Nat.sub_add_cancel hp.pos]
  have hEdiv0 : PowerSeries.coeff 0 (expDivSeries p) = 1 := coeff_zero_expDivSeries hp_odd
  have hEneg0 : PowerSeries.coeff 0 (expTrunc p negX) = 1 := coeff_zero_expTrunc hnegX_0
  have hlog_eq : EqMod (p - 1)
      (PowerSeries.rescale (-1 : ZMod p) (logTrunc p (expDivSeries p)))
      (negX + logTrunc p (expDivSeries p)) := by
    rw [rescale_logTrunc]
    refine eqMod_trans (eqMod_logTrunc hrefl) ?_
    refine eqMod_trans (eqMod_mono (by omega) (logTrunc_mul hEneg0 hEdiv0)) ?_
    exact eqMod_add (eqMod_mono (by omega) (logTrunc_expTrunc hnegX_0)) (eqMod_refl _ _)
  have hk_lt : k < p - 1 := by omega
  have hcoeff := hlog_eq k hk_lt
  rw [PowerSeries.coeff_rescale, hodd.neg_one_pow, neg_one_mul, map_add] at hcoeff
  have hnegX_k : PowerSeries.coeff k negX = 0 := by
    have hk_ne1 : k ≠ 1 := by omega
    simp [negX, PowerSeries.coeff_X, hk_ne1]
  rw [hnegX_k, zero_add] at hcoeff
  set c := PowerSeries.coeff k (logTrunc p (expDivSeries p))
  have hc_neg : -c = c := hcoeff
  have h2_zero : (2 : ZMod p) * c = 0 := by
    calc
      (2 : ZMod p) * c = c + c := two_mul c
      _ = -c + c := by conv_lhs => arg 1; rw [← hc_neg]
      _ = 0 := neg_add_cancel c
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    rw [Ne, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff]
    intro hdvd; have := Nat.le_of_dvd (by decide) hdvd; omega
  exact (mul_eq_zero.mp h2_zero).resolve_left h2_ne

private theorem fac_ne_zero_zmod {p m : ℕ} [Fact p.Prime] (hm : m < p) :
    ((m.factorial : ZMod p)) ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    refine mul_ne_zero ?_ (ih (by omega))
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega

/-- Even coefficients `2 * i` (`1 ≤ i ≤ (p - 3)/2`) of `logTrunc p (expDivSeries p)` equal
`(2i)⁻¹ * ((2i)!)⁻¹ * bernoulliMod p (2i)`. -/
theorem coeff_logTrunc_expDivSeries_even {p i : ℕ} [Fact p.Prime]
    (hp_odd : 3 ≤ p) (hi_lo : 1 ≤ i) (hi_hi : i ≤ (p - 3) / 2) :
    PowerSeries.coeff (2 * i) (logTrunc p (expDivSeries p)) =
      (((2 * i : ℕ) : ZMod p))⁻¹ * (((2 * i).factorial : ZMod p))⁻¹ *
        bernoulliMod p (2 * i) := by
  have hp : p.Prime := Fact.out
  let B_mod : PowerSeries (ZMod p) :=
    ∑ j ∈ Finset.range (p - 1),
      PowerSeries.C (bernoulliMod p j * ((j.factorial : ZMod p))⁻¹) * PowerSeries.X ^ j
  have hcoeff_B : ∀ j < p - 1,
      PowerSeries.coeff j B_mod = bernoulliMod p j * ((j.factorial : ZMod p))⁻¹ := by
    intro j hj
    dsimp only [B_mod]
    rw [map_sum, Finset.sum_eq_single j]
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp
    · intro m _ hmj
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp [Ne.symm hmj]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hj))
  have hBE_X : EqMod (p - 1) (B_mod * (expTrunc p PowerSeries.X - 1)) PowerSeries.X := by
    intro k hk
    have h1_zero : PowerSeries.coeff 0 (1 : PowerSeries (ZMod p)) = 1 := by
      simp [PowerSeries.coeff_one]
    cases k with
    | zero =>
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        map_sub, coeff_zero_expTrunc (by simp), h1_zero, sub_self, mul_zero]
      simp [PowerSeries.coeff_X]
    | succ k =>
      have hk1_lt_p : k + 1 < p := by omega
      have hfac_ne : (((k + 1).factorial : ZMod p)) ≠ 0 := fac_ne_zero_zmod hk1_lt_p
      apply mul_left_cancel₀ hfac_ne
      rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
        Finset.sum_range_succ]
      have htop : (((k + 1).factorial : ZMod p)) *
          (PowerSeries.coeff (k + 1) B_mod *
            PowerSeries.coeff (k + 1 - (k + 1)) (expTrunc p PowerSeries.X - 1)) = 0 := by
        rw [Nat.sub_self, map_sub, coeff_zero_expTrunc (by simp), h1_zero, sub_self,
          mul_zero, mul_zero]
      rw [htop, add_zero]
      have hterm_choose : ∀ j ∈ Finset.range (k + 1),
          (((k + 1).factorial : ZMod p)) *
            (PowerSeries.coeff j B_mod *
              PowerSeries.coeff (k + 1 - j) (expTrunc p PowerSeries.X - 1)) =
            (((k + 1).choose j : ℕ) : ZMod p) * bernoulliMod p j := by
        intro j hj
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hj_lt : j < p - 1 := by omega
        have hsub_ne : k + 1 - j ≠ 0 := by omega
        have hsub_lt : k + 1 - j < p := by omega
        have hexp_z : PowerSeries.coeff (k + 1 - j) (expTrunc p PowerSeries.X - 1) =
            (((k + 1 - j).factorial : ZMod p))⁻¹ := by
          rw [map_sub,
            show PowerSeries.coeff (k + 1 - j) (1 : PowerSeries (ZMod p)) = 0 by
              simp [PowerSeries.coeff_one, hsub_ne], sub_zero]
          unfold expTrunc
          rw [map_sum, Finset.sum_eq_single (k + 1 - j)]
          · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; simp
          · intro m _ hm
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; simp [Ne.symm hm]
          · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hsub_lt))
        rw [hcoeff_B j hj_lt, hexp_z]
        have hchoose_nat : (k + 1).choose j * j.factorial * (k + 1 - j).factorial =
            (k + 1).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
        have hfj : ((j.factorial : ZMod p)) ≠ 0 := fac_ne_zero_zmod (by omega)
        have hfkj : (((k + 1 - j).factorial : ZMod p)) ≠ 0 := fac_ne_zero_zmod hsub_lt
        have hchoose_mod : (((k + 1).factorial : ZMod p)) *
            ((j.factorial : ZMod p))⁻¹ * (((k + 1 - j).factorial : ZMod p))⁻¹ =
            (((k + 1).choose j : ℕ) : ZMod p) := by
          apply mul_right_cancel₀ hfkj
          rw [inv_mul_cancel_right₀ hfkj]
          apply mul_right_cancel₀ hfj
          rw [inv_mul_cancel_right₀ hfj, ← hchoose_nat]
          push_cast; ring
        calc
          (((k + 1).factorial : ZMod p)) *
              (bernoulliMod p j * ((j.factorial : ZMod p))⁻¹ *
                (((k + 1 - j).factorial : ZMod p))⁻¹)
            = ((((k + 1).factorial : ZMod p)) *
                ((j.factorial : ZMod p))⁻¹ * (((k + 1 - j).factorial : ZMod p))⁻¹) *
                bernoulliMod p j := by ring
          _ = (((k + 1).choose j : ℕ) : ZMod p) * bernoulliMod p j := by rw [hchoose_mod]
      rw [Finset.sum_congr rfl hterm_choose]
      let gQ : ℕ → ℚ := fun j => (((k + 1).choose j : ℕ) : ℚ) * _root_.bernoulli j
      have hgQ_den : ∀ j ∈ Finset.range (k + 2), ¬ p ∣ (gQ j).den := by
        intro j hj
        have hj_lt : j < p - 1 := by have := Finset.mem_range.mp hj; omega
        dsimp only [gQ]
        intro hdvd
        have hmul := dvd_trans hdvd (Rat.mul_den_dvd _ _)
        rw [Rat.den_natCast, one_mul] at hmul
        exact not_dvd_bernoulli_den_of_lt hp hp_odd hj_lt hmul
      have hgQ_mod : ∀ j ∈ Finset.range (k + 2),
          ratMod p (gQ j) = (((k + 1).choose j : ℕ) : ZMod p) * bernoulliMod p j := by
        intro j hj
        have hj_lt : j < p - 1 := by have := Finset.mem_range.mp hj; omega
        dsimp only [gQ]
        rw [ratMod_mul (by rw [Rat.den_natCast]; exact hp.not_dvd_one)
          (not_dvd_bernoulli_den_of_lt hp hp_odd hj_lt), ratMod_natCast, ratMod_bernoulli]
      have hsum_mod := (ratMod_sum_not_dvd (Finset.range (k + 2)) gQ hgQ_den).2
      let sgn : ℤ := (-1 : ℤ) ^ (k + 1)
      have hrefl_q : ∑ j ∈ Finset.range (k + 2), gQ j =
          (sgn : ℚ) * _root_.bernoulli (k + 1) := by
        dsimp only [sgn]
        rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
        simpa [gQ] using sum_choose_mul_bernoulli (k + 1)
      rw [Finset.sum_congr rfl hgQ_mod, hrefl_q,
        ratMod_mul (by rw [Rat.den_intCast]; exact hp.not_dvd_one)
          (not_dvd_bernoulli_den_of_lt hp hp_odd hk),
        ratMod_intCast, ratMod_bernoulli, show k + 2 = (k + 1) + 1 by omega,
        Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hsum_mod
      have hsum_sub : ∑ j ∈ Finset.range (k + 1),
          (((k + 1).choose j : ℕ) : ZMod p) * bernoulliMod p j =
          ((-1 : ZMod p) ^ (k + 1) - 1) * bernoulliMod p (k + 1) := by
        have hcast_sign : (sgn : ZMod p) = (-1 : ZMod p) ^ (k + 1) := by
          dsimp only [sgn]; push_cast; rfl
        rw [hcast_sign] at hsum_mod
        calc
          ∑ j ∈ Finset.range (k + 1), (((k + 1).choose j : ℕ) : ZMod p) * bernoulliMod p j
            = (∑ j ∈ Finset.range (k + 1), (((k + 1).choose j : ℕ) : ZMod p) * bernoulliMod p j +
                bernoulliMod p (k + 1)) - bernoulliMod p (k + 1) := by ring
          _ = (-1 : ZMod p) ^ (k + 1) * bernoulliMod p (k + 1) - bernoulliMod p (k + 1) := by
              rw [← hsum_mod]
          _ = ((-1 : ZMod p) ^ (k + 1) - 1) * bernoulliMod p (k + 1) := by ring
      rw [hsum_sub]
      cases k with
      | zero =>
        have hb1 : bernoulliMod p 1 = -(2 : ZMod p)⁻¹ := by
          unfold bernoulliMod
          rw [_root_.bernoulli_one]
          have hnum : ((-1 / 2 : ℚ)).num = -1 := by norm_num
          have hden : ((-1 / 2 : ℚ)).den = 2 := by norm_num
          rw [hnum, hden]; simp
        have h2_ne : (2 : ZMod p) ≠ 0 := by
          rw [Ne, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff]
          intro hdvd; have := Nat.le_of_dvd (by decide) hdvd; omega
        rw [hb1]
        simp only [Nat.zero_add, pow_one, Nat.factorial_one, Nat.cast_one,
          PowerSeries.coeff_one_X, mul_one]
        calc
          (-1 - 1 : ZMod p) * -(2 : ZMod p)⁻¹ = (2 : ZMod p) * (2 : ZMod p)⁻¹ := by ring
          _ = 1 := mul_inv_cancel₀ h2_ne
      | succ k =>
        have hX0 : PowerSeries.coeff (k + 2) (PowerSeries.X : PowerSeries (ZMod p)) = 0 := by
          have hne : k + 2 ≠ 1 := by omega
          simp [PowerSeries.coeff_X, hne]
        rw [hX0, mul_zero]
        rcases Nat.even_or_odd (k + 2) with heven | hodd
        · rw [heven.neg_one_pow, sub_self, zero_mul]
        · have hb0 : bernoulliMod p (k + 2) = 0 := by
            unfold bernoulliMod
            rw [bernoulli_eq_zero_of_odd hodd (by omega)]
            simp
          rw [hb0, mul_zero]
  have hBE_one : EqMod (p - 2) (B_mod * expDivSeries p) 1 := by
    apply eqMod_of_X_mul
    rw [show p - 2 + 1 = p - 1 by omega]
    have hmul_assoc_X : PowerSeries.X * (B_mod * expDivSeries p) =
        B_mod * (expTrunc p PowerSeries.X - 1) := by
      rw [expTrunc_X_sub_one hp]; ring
    rw [hmul_assoc_X, mul_one]
    exact hBE_X
  have hDE_div : EqMod (p - 2) (PowerSeries.X * pderivSeries (expDivSeries p))
      (1 + PowerSeries.X * expDivSeries p - expDivSeries p) := by
    have hdiff := congrArg pderivSeries (expTrunc_X_sub_one hp)
    rw [pderivSeries_sub, pderivSeries_one, sub_zero, pderivSeries_mul, pderivSeries_X,
      one_mul] at hdiff
    have hDexp := eqMod_mono (show p - 2 ≤ p - 1 by omega)
      (pderivSeries_expTrunc (L := PowerSeries.X) (p := p) (by simp))
    rw [pderivSeries_X, one_mul, hdiff] at hDexp
    intro k hk
    have hk1 := hDexp k hk
    have hexp_eq : expTrunc p PowerSeries.X = 1 + PowerSeries.X * expDivSeries p := by
      rw [← expTrunc_X_sub_one hp]; ring
    rw [hexp_eq] at hk1
    have hgoal : PowerSeries.coeff k (PowerSeries.X * pderivSeries (expDivSeries p)) =
        PowerSeries.coeff k (expDivSeries p + PowerSeries.X * pderivSeries (expDivSeries p) -
          expDivSeries p) := by
      have hr : expDivSeries p + PowerSeries.X * pderivSeries (expDivSeries p) - expDivSeries p =
          PowerSeries.X * pderivSeries (expDivSeries p) := by ring
      rw [hr]
    rw [hgoal, map_sub, hk1, ← map_sub]
  have hEdiv0 : PowerSeries.coeff 0 (expDivSeries p) = 1 := coeff_zero_expDivSeries hp_odd
  have hXDlog : EqMod (p - 2)
      (PowerSeries.X * pderivSeries (logTrunc p (expDivSeries p)))
      (B_mod + PowerSeries.X - 1) := by
    have h1 : EqMod (p - 2)
        ((B_mod * expDivSeries p) * (PowerSeries.X * pderivSeries (logTrunc p (expDivSeries p))))
        (PowerSeries.X * pderivSeries (logTrunc p (expDivSeries p))) := by
      simpa using eqMod_mul hBE_one (eqMod_refl (p - 2) _)
    have h2 : (B_mod * expDivSeries p) *
        (PowerSeries.X * pderivSeries (logTrunc p (expDivSeries p))) =
        B_mod * (PowerSeries.X * (expDivSeries p * pderivSeries (logTrunc p (expDivSeries p)))) := by
      ring
    have h3 : EqMod (p - 2)
        (B_mod * (PowerSeries.X * (expDivSeries p * pderivSeries (logTrunc p (expDivSeries p)))))
        (B_mod * (PowerSeries.X * pderivSeries (expDivSeries p))) :=
      eqMod_mul (eqMod_refl _ _) (eqMod_mul (eqMod_refl _ _)
        (eqMod_mono (by omega) (mul_pderivSeries_logTrunc hEdiv0)))
    have h4 : EqMod (p - 2)
        (B_mod * (PowerSeries.X * pderivSeries (expDivSeries p)))
        (B_mod * (1 + PowerSeries.X * expDivSeries p - expDivSeries p)) :=
      eqMod_mul (eqMod_refl _ _) hDE_div
    have h5 : EqMod (p - 2)
        (B_mod * (1 + PowerSeries.X * expDivSeries p - expDivSeries p))
        (B_mod + PowerSeries.X - 1) := by
      have hrew : B_mod * (1 + PowerSeries.X * expDivSeries p - expDivSeries p) =
          B_mod + PowerSeries.X * (B_mod * expDivSeries p) - B_mod * expDivSeries p := by ring
      rw [hrew]
      refine eqMod_sub (eqMod_add (eqMod_refl _ B_mod) ?_) hBE_one
      simpa using eqMod_mul (eqMod_refl _ PowerSeries.X) hBE_one
    rw [h2] at h1
    exact eqMod_trans (eqMod_symm h1) (eqMod_trans h3 (eqMod_trans h4 h5))
  have hp_mod2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2i_lt : 2 * i < p - 2 := by omega
  have h2i_eq : 2 * i = (2 * i - 1) + 1 := by omega
  have hev := hXDlog (2 * i) h2i_lt
  have hL_ev : PowerSeries.coeff (2 * i)
      (PowerSeries.X * pderivSeries (logTrunc p (expDivSeries p))) =
      (((2 * i : ℕ) : ZMod p)) * PowerSeries.coeff (2 * i) (logTrunc p (expDivSeries p)) := by
    conv_lhs => rw [h2i_eq, PowerSeries.coeff_succ_X_mul, coeff_pderivSeries, ← h2i_eq]
  have hR_ev : PowerSeries.coeff (2 * i) (B_mod + PowerSeries.X - 1) =
      bernoulliMod p (2 * i) * (((2 * i).factorial : ZMod p))⁻¹ := by
    rw [map_sub, map_add, hcoeff_B (2 * i) (by omega)]
    have hX0 : PowerSeries.coeff (2 * i) (PowerSeries.X : PowerSeries (ZMod p)) = 0 := by
      have hne1 : 2 * i ≠ 1 := by omega
      simp [PowerSeries.coeff_X, hne1]
    have h10 : PowerSeries.coeff (2 * i) (1 : PowerSeries (ZMod p)) = 0 := by
      have hne0 : 2 * i ≠ 0 := by omega
      simp [PowerSeries.coeff_one, hne0]
    rw [hX0, h10, add_zero, sub_zero]
  rw [hL_ev, hR_ev] at hev
  have h2i_ne : (((2 * i : ℕ) : ZMod p)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
  apply mul_left_cancel₀ h2i_ne
  rw [hev]
  symm
  calc
    (((2 * i : ℕ) : ZMod p)) *
        ((((2 * i : ℕ) : ZMod p))⁻¹ * (((2 * i).factorial : ZMod p))⁻¹ * bernoulliMod p (2 * i))
      = ((((2 * i : ℕ) : ZMod p)) * (((2 * i : ℕ) : ZMod p))⁻¹) *
          (bernoulliMod p (2 * i) * (((2 * i).factorial : ZMod p))⁻¹) := by ring
    _ = bernoulliMod p (2 * i) * (((2 * i).factorial : ZMod p))⁻¹ := by
          rw [mul_inv_cancel₀ h2i_ne, one_mul]

end TruthMines.VandiverBernoulliGroupDeterminants
