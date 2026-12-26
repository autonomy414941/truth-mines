/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BeyondEndoscopySymPower.CharacterSeries
public import TruthMines.Results.BeyondEndoscopySymPower.LaurentDichotomy
public import Mathlib.Analysis.Fourier.Inversion

/-!
# Global `klZero` Double-Series Collapse and Non-Elliptic Vertical Mellin Representation

Establishes:
1. The all-modulus finite convolution identity
   $\sum_{d \mid M} \sum_{f^2 \mid d} f \, \mathrm{Kl}_{d / f^2, f}(0, n) =
   4 M \cdot \mathrm{sqDivCount}(n, M)$ for all $n, M \ge 1$.
2. Absolute summability and closed-form evaluation of the $(f, l)$ double Dirichlet series
   $\sum_{f, l \ge 1} \mathrm{Kl}_{l, f}(0, n) l^{-(1 + 2w)} f^{-(1 + 4w)} =
   4 \frac{\zeta(4w)}{\zeta(1 + 2w)} \sum_{e \mid n} e^{-2w}$ on $\{\operatorname{Re}(w) > 3/4\}$.
3. Exact Fourier/Mellin representation on $\operatorname{Re}(w) = 0$ of
   `hyperbolicOrbitalTerm κ n + unipotentOrbitalTerm n` and Fubini collapse of
   `hyperbolicSeries k κ s_B + unipotentSeries k s_B` on $\{1 < \operatorname{Re}(s_B)\}$ to
   $\frac{1}{2\pi} \int_{\mathbb{R}} \bigl(-\frac{\alpha}{\alpha^2 + t^2}\bigr)
   \prod_{j = 0}^k \zeta(s_B - i (k - 2j) t) \, dt$ ($\alpha = \kappa - 1/2$).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BeyondEndoscopySymPower

open Filter MeasureTheory Set Complex
open scoped BigOperators Topology LSeries.notation FourierTransform Classical

noncomputable section

/-! ## 1. Global All-Modulus Finite Convolution Identity for `klZero` -/

/-- Square divisors `f ≥ 1` with `f ^ 2 ∣ k`. -/
def sqFactorSet (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 k).filter (fun f => f ^ 2 ∣ k)

private lemma sqFactorSet_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sqFactorSet (p ^ k) = (Finset.range (k / 2 + 1)).image (fun a => p ^ a) := by
  ext f
  simp only [sqFactorSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, _⟩, hsq⟩
    have hfdvd : f ∣ p ^ k := dvd_trans ⟨f, by ring⟩ hsq
    obtain ⟨a, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hfdvd
    have h2a : 2 * a ≤ k := by
      have : p ^ (2 * a) ∣ p ^ k := by rw [mul_comm, pow_mul]; exact hsq
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp this
    exact ⟨a, by omega, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    have h2a : 2 * a ≤ k := by omega
    refine ⟨⟨Nat.one_le_pow a p hp.pos, Nat.pow_le_pow_right hp.pos (by omega)⟩, ?_⟩
    rw [← pow_mul, mul_comm]
    exact Nat.pow_dvd_pow p h2a

private def klOddDiag (n k : ℕ) : ℤ :=
  if k = 0 then 0
  else ∑ f ∈ sqFactorSet k, (f : ℤ) * klOdd (k / (f ^ 2)) f n

/-- Diagonal square-factor aggregation `g_n(k) = ∑_{f^2 ∣ k} f · Kl_{k/f^2, f}(0, n)`. -/
def klFullDiag (n k : ℕ) : ℤ :=
  if k = 0 then 0
  else ∑ f ∈ sqFactorSet k, (f : ℤ) * klZero (k / (f ^ 2)) f n

private lemma klOddDiag_one (n : ℕ) : klOddDiag n 1 = 1 := by
  unfold klOddDiag sqFactorSet
  have hset : (Finset.Icc 1 1).filter (fun f => f ^ 2 ∣ 1) = {1} := by decide
  rw [ite_eq_right one_ne_zero, hset, Finset.sum_singleton]
  simp [klOdd_one_one]

private lemma sum_divisors_coprime_mul {R : Type*} [CommSemiring R] {M₁ M₂ : ℕ}
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hc : Nat.Coprime M₁ M₂) (F : ℕ → R) :
    (∑ d ∈ (M₁ * M₂).divisors, F d) =
      ∑ q ∈ M₁.divisors ×ˢ M₂.divisors, F (q.1 * q.2) := by
  have hM₁0 : M₁ ≠ 0 := by omega
  have hM₂0 : M₂ ≠ 0 := by omega
  have hM12 : M₁ * M₂ ≠ 0 := mul_ne_zero hM₁0 hM₂0
  symm
  refine Finset.sum_bij (fun q _ => q.1 * q.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q hq
    simp only [Finset.mem_product, Nat.mem_divisors] at hq ⊢
    exact ⟨mul_dvd_mul hq.1.1 hq.2.1, hM12⟩
  · intro q₁ hq₁ q₂ hq₂ hEq
    simp only [Finset.mem_product, Nat.mem_divisors] at hq₁ hq₂
    have hgcd1 : ∀ {a b : ℕ}, a ∣ M₁ → b ∣ M₂ → Nat.gcd (a * b) M₁ = a := by
      intro a b ha hb
      have hcb : Nat.Coprime b M₁ := (hc.of_dvd_right hb).symm
      rw [mul_comm, hcb.gcd_mul_left_cancel, Nat.gcd_eq_left ha]
    have h1 : q₁.1 = q₂.1 := by rw [← hgcd1 hq₁.1.1 hq₁.2.1, ← hgcd1 hq₂.1.1 hq₂.2.1, hEq]
    have h2 : q₁.2 = q₂.2 := by
      rw [h1] at hEq
      have hq2_pos : 0 < q₂.1 := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hq₂.1)
      exact Nat.eq_of_mul_eq_mul_left hq2_pos hEq
    exact Prod.ext h1 h2
  · intro d hd
    rw [Nat.mem_divisors] at hd
    let d₁ : ℕ := Nat.gcd d M₁
    let d₂ : ℕ := Nat.gcd d M₂
    have hprod : d₁ * d₂ = d := by
      dsimp [d₁, d₂]; rw [← hc.gcd_mul, Nat.gcd_eq_left hd.1]
    refine ⟨(d₁, d₂), ?_, hprod⟩
    simp only [Finset.mem_product, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_right d M₁, hM₁0⟩, ⟨Nat.gcd_dvd_right d M₂, hM₂0⟩⟩

private lemma klOddDiag_mul_coprime (n : ℕ) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc : Nat.Coprime k₁ k₂) :
    klOddDiag n (k₁ * k₂) = klOddDiag n k₁ * klOddDiag n k₂ := by
  have hk₁0 : k₁ ≠ 0 := by omega
  have hk₂0 : k₂ ≠ 0 := by omega
  have hk12 : k₁ * k₂ ≠ 0 := mul_ne_zero hk₁0 hk₂0
  unfold klOddDiag
  rw [ite_eq_right hk12, ite_eq_right hk₁0, ite_eq_right hk₂0, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun q _ => q.1 * q.2) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_product, sqFactorSet, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨Nat.mul_pos hq.1.1.1 hq.2.1.1, Nat.mul_le_mul hq.1.1.2 hq.2.1.2⟩,
      by rw [mul_pow]; exact mul_dvd_mul hq.1.2 hq.2.2⟩
  · intro q₁ hq₁ q₂ hq₂ hEq
    simp only [Finset.mem_product, sqFactorSet, Finset.mem_filter, Finset.mem_Icc] at hq₁ hq₂
    have hd1a : q₁.1 ∣ k₁ := dvd_trans ⟨q₁.1, by ring⟩ hq₁.1.2
    have hd1b : q₁.2 ∣ k₂ := dvd_trans ⟨q₁.2, by ring⟩ hq₁.2.2
    have hd2a : q₂.1 ∣ k₁ := dvd_trans ⟨q₂.1, by ring⟩ hq₂.1.2
    have hd2b : q₂.2 ∣ k₂ := dvd_trans ⟨q₂.2, by ring⟩ hq₂.2.2
    have hgcd1 : ∀ {a b : ℕ}, a ∣ k₁ → b ∣ k₂ → Nat.gcd (a * b) k₁ = a := by
      intro a b ha hb
      have hcb : Nat.Coprime b k₁ := (hc.of_dvd_right hb).symm
      rw [mul_comm, hcb.gcd_mul_left_cancel, Nat.gcd_eq_left ha]
    have h1 : q₁.1 = q₂.1 := by rw [← hgcd1 hd1a hd1b, ← hgcd1 hd2a hd2b, hEq]
    have h2 : q₁.2 = q₂.2 := by
      rw [h1] at hEq
      exact Nat.eq_of_mul_eq_mul_left hq₂.1.1.1 hEq
    exact Prod.ext h1 h2
  · intro f hf
    simp only [sqFactorSet, Finset.mem_filter, Finset.mem_Icc] at hf
    let f₁ : ℕ := Nat.gcd f k₁
    let f₂ : ℕ := Nat.gcd f k₂
    have hf₁_pos : 1 ≤ f₁ := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right hk₁0)
    have hf₂_pos : 1 ≤ f₂ := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right hk₂0)
    have hfdvd : f ∣ k₁ * k₂ := dvd_trans ⟨f, by ring⟩ hf.2
    have hprod_f : f₁ * f₂ = f := by
      dsimp [f₁, f₂]; rw [← hc.gcd_mul, Nat.gcd_eq_left hfdvd]
    have hd1 : f₁ ^ 2 ∣ k₁ := by
      have h2 : f₁ ^ 2 ∣ k₁ * k₂ :=
        dvd_trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left f k₁) 2) hf.2
      exact ((hc.of_dvd_left (Nat.gcd_dvd_right f k₁)).pow_left 2).dvd_of_dvd_mul_right h2
    have hd2 : f₂ ^ 2 ∣ k₂ := by
      have h2 : f₂ ^ 2 ∣ k₁ * k₂ :=
        dvd_trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left f k₂) 2) hf.2
      exact (((hc.of_dvd_right (Nat.gcd_dvd_right f k₂)).symm).pow_left 2).dvd_of_dvd_mul_left h2
    refine ⟨(f₁, f₂), ?_, hprod_f⟩
    simp only [Finset.mem_product, sqFactorSet, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨hf₁_pos, Nat.le_of_dvd hk₁ (Nat.gcd_dvd_right f k₁)⟩, hd1⟩,
      ⟨⟨hf₂_pos, Nat.le_of_dvd hk₂ (Nat.gcd_dvd_right f k₂)⟩, hd2⟩⟩
  · intro q hq
    simp only [Finset.mem_product, sqFactorSet, Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨l₁, hl₁⟩ := hq.1.2
    obtain ⟨l₂, hl₂⟩ := hq.2.2
    have hdiv1 : k₁ / (q.1 ^ 2) = l₁ := Nat.div_eq_of_eq_mul_right (pow_pos hq.1.1.1 2) hl₁
    have hdiv2 : k₂ / (q.2 ^ 2) = l₂ := Nat.div_eq_of_eq_mul_right (pow_pos hq.2.1.1 2) hl₂
    have hdiv12 : (k₁ * k₂) / ((q.1 * q.2) ^ 2) = l₁ * l₂ := by
      apply Nat.div_eq_of_eq_mul_right (pow_pos (Nat.mul_pos hq.1.1.1 hq.2.1.1) 2)
      rw [hl₁, hl₂]; ring
    have hl₁_ne : l₁ ≠ 0 := by intro h0; rw [h0, mul_zero] at hl₁; omega
    have hl₂_ne : l₂ ≠ 0 := by intro h0; rw [h0, mul_zero] at hl₂; omega
    have hcop_lf : Nat.Coprime (l₁ * q.1) (l₂ * q.2) := by
      refine (hc.of_dvd_left ?_).of_dvd_right ?_
      · exact ⟨q.1, by rw [hl₁]; ring⟩
      · exact ⟨q.2, by rw [hl₂]; ring⟩
    rw [hdiv1, hdiv2, hdiv12,
      klOdd_mul_coprime l₁ q.1 l₂ q.2 n hl₁_ne (by omega) hl₂_ne (by omega) hcop_lf]
    push_cast; ring

private lemma klFullDiag_two_pow_mul_odd (n μ k₂ : ℕ) (hk₂ : Odd k₂) :
    klFullDiag n (2 ^ μ * k₂) =
      (∑ u ∈ Finset.range (μ / 2 + 1),
        ((2 ^ u : ℕ) : ℤ) * klZero (2 ^ (μ - 2 * u)) (2 ^ u) n) *
      klOddDiag n k₂ := by
  have hk₂_pos : 1 ≤ k₂ := by rcases hk₂ with ⟨m, hm⟩; omega
  have hk₂0 : k₂ ≠ 0 := by omega
  have hprod0 : 2 ^ μ * k₂ ≠ 0 := by positivity
  have hc : Nat.Coprime (2 ^ μ) k₂ :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hk₂ with ⟨m, hm⟩; omega)).pow_left μ
  unfold klFullDiag klOddDiag
  rw [ite_eq_right hprod0, ite_eq_right hk₂0, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun q _ => 2 ^ q.1 * q.2) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_product, Finset.mem_range, sqFactorSet, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    have h2u : 2 * q.1 ≤ μ := by omega
    refine ⟨⟨Nat.mul_pos (Nat.one_le_pow q.1 2 (by norm_num)) hq.2.1.1,
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) hq.2.1.2⟩, ?_⟩
    rw [mul_pow, ← pow_mul, mul_comm q.1 2]
    exact mul_dvd_mul (Nat.pow_dvd_pow 2 h2u) hq.2.2
  · intro q₁ hq₁ q₂ hq₂ hEq
    simp only [Finset.mem_product, Finset.mem_range, sqFactorSet, Finset.mem_filter, Finset.mem_Icc] at hq₁ hq₂
    have hodd1 : Odd q₁.2 := hk₂.of_dvd_nat (dvd_trans ⟨q₁.2, by ring⟩ hq₁.2.2)
    have hodd2 : Odd q₂.2 := hk₂.of_dvd_nat (dvd_trans ⟨q₂.2, by ring⟩ hq₂.2.2)
    have hnd1 : ¬ (2 ∣ q₁.2) := by rcases hodd1 with ⟨m, hm⟩; omega
    have hnd2 : ¬ (2 ∣ q₂.2) := by rcases hodd2 with ⟨m, hm⟩; omega
    have hf1 : (2 ^ q₁.1 * q₁.2).factorization 2 = q₁.1 := by
      rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hnd1, add_zero]
    have hf2 : (2 ^ q₂.1 * q₂.2).factorization 2 = q₂.1 := by
      rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hnd2, add_zero]
    have hu : q₁.1 = q₂.1 := by rw [← hf1, ← hf2, hEq]
    have hv : q₁.2 = q₂.2 := by
      rw [hu] at hEq
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : 0 < 2) q₂.1) hEq
    exact Prod.ext hu hv
  · intro f hf
    simp only [sqFactorSet, Finset.mem_filter, Finset.mem_Icc] at hf
    let f₁ : ℕ := Nat.gcd f (2 ^ μ)
    let f₂ : ℕ := Nat.gcd f k₂
    have hf_dvd : f ∣ 2 ^ μ * k₂ := dvd_trans ⟨f, by ring⟩ hf.2
    have hprod_f : f₁ * f₂ = f := by
      dsimp [f₁, f₂]; rw [← hc.gcd_mul, Nat.gcd_eq_left hf_dvd]
    have hd1 : f₁ ^ 2 ∣ 2 ^ μ := by
      have h2 : f₁ ^ 2 ∣ 2 ^ μ * k₂ :=
        dvd_trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left f (2 ^ μ)) 2) hf.2
      exact ((hc.of_dvd_left (Nat.gcd_dvd_right f (2 ^ μ))).pow_left 2).dvd_of_dvd_mul_right h2
    have hd2 : f₂ ^ 2 ∣ k₂ := by
      have h2 : f₂ ^ 2 ∣ 2 ^ μ * k₂ :=
        dvd_trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left f k₂) 2) hf.2
      exact (((hc.of_dvd_right (Nat.gcd_dvd_right f k₂)).symm).pow_left 2).dvd_of_dvd_mul_left h2
    obtain ⟨u, _, hf₁_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right f (2 ^ μ))
    have h2u : 2 * u ≤ μ := by
      have : 2 ^ (2 * u) ∣ 2 ^ μ := by rw [mul_comm, pow_mul, ← hf₁_eq]; exact hd1
      exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp this
    have hf₂_pos : 1 ≤ f₂ := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right hk₂0)
    refine ⟨(u, f₂), ?_, by dsimp; rw [← hf₁_eq, hprod_f]⟩
    simp only [Finset.mem_product, Finset.mem_range, sqFactorSet, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨by omega, ⟨⟨hf₂_pos, Nat.le_of_dvd hk₂_pos (Nat.gcd_dvd_right f k₂)⟩, hd2⟩⟩
  · intro q hq
    simp only [Finset.mem_product, Finset.mem_range, sqFactorSet, Finset.mem_filter, Finset.mem_Icc] at hq
    have h2u : 2 * q.1 ≤ μ := by omega
    obtain ⟨l₂, hl₂⟩ := hq.2.2
    have hdiv2 : k₂ / (q.2 ^ 2) = l₂ := Nat.div_eq_of_eq_mul_right (pow_pos hq.2.1.1 2) hl₂
    have hdiv_all : (2 ^ μ * k₂) / ((2 ^ q.1 * q.2) ^ 2) = 2 ^ (μ - 2 * q.1) * l₂ := by
      apply Nat.div_eq_of_eq_mul_right
        (pow_pos (Nat.mul_pos (Nat.one_le_pow q.1 2 (by norm_num)) hq.2.1.1) 2)
      have h2pow : 2 ^ (μ - 2 * q.1) * (2 ^ q.1) ^ 2 = 2 ^ μ := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [← h2pow, hl₂]; ring
    have hodd_q2 : Odd q.2 := hk₂.of_dvd_nat (dvd_trans ⟨q.2, by ring⟩ hq.2.2)
    have hodd_l2 : Odd l₂ := hk₂.of_dvd_nat ⟨q.2 ^ 2, by rw [hl₂]; ring⟩
    rw [hdiv2, hdiv_all, klZero_two_pow_mul_odd (μ - 2 * q.1) q.1 l₂ q.2 n hodd_l2 hodd_q2]
    push_cast; ring

private lemma sum_divisors_klOddDiag_eq {n : ℕ} (hn : 1 ≤ n) :
    ∀ {M : ℕ}, Odd M →
      (∑ d ∈ M.divisors, klOddDiag n d) = (M : ℤ) * (sqDivCount n M : ℤ) := by
  have hn_ne : n ≠ 0 := by omega
  intro M
  induction M using Nat.recOnPosPrimePosCoprime with
  | zero =>
      intro h0
      rcases h0 with ⟨k, hk⟩; omega
  | one =>
      intro _
      have hsq1 : sqDivCount n 1 = 1 := by
        have := sqDivCount_prime_pow Nat.prime_two hn_ne 0
        have hloc0 : localSqDivCount 0 (n.factorization 2) = 1 := by
          unfold localSqDivCount; simp
        simpa [hloc0] using this
      simp [klOddDiag_one, hsq1]
  | prime_pow p μ hp hμ =>
      intro hodd
      have hp' : p.Prime := hp
      have hp2 : p ≠ 2 := by
        intro rfl
        have heven : Even (2 ^ μ) := ⟨2 ^ (μ - 1), by
          have : 2 ^ μ = 2 * 2 ^ (μ - 1) := by
            conv_lhs => rw [← Nat.succ_pred_eq_of_pos hμ]
            rw [pow_succ']; rfl
          linarith⟩
        exact (Nat.not_even_iff_odd.mpr hodd) heven
      rw [Nat.divisors_prime_pow hp', Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      have hstep : ∀ k ∈ Finset.range (μ + 1),
          klOddDiag n (p ^ k) =
            ∑ a ∈ Finset.range (k / 2 + 1),
              ((p ^ a : ℕ) : ℤ) * klOdd (p ^ (k - 2 * a)) (p ^ a) n := by
        intro k _
        unfold klOddDiag
        rw [ite_eq_right (pow_ne_zero k hp'.ne_zero), sqFactorSet_prime_pow hp' k,
          Finset.sum_image (fun a₁ _ a₂ _ hEq => Nat.pow_right_injective hp'.two_le hEq)]
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [Finset.mem_range] at ha
        have hquot : p ^ k / ((p ^ a) ^ 2) = p ^ (k - 2 * a) := by
          rw [← pow_mul, mul_comm a 2, Nat.pow_div (by omega) hp'.pos]
        rw [hquot]
      rw [Finset.sum_congr rfl hstep, sum_klOdd_prime_pow hp' hp2 n hn μ,
        sqDivCount_prime_pow hp' hn_ne μ]
  | coprime M₁ M₂ hM₁ hM₂ hc ih₁ ih₂ =>
      intro hodd
      have hodd₁ : Odd M₁ := hodd.of_dvd_nat ⟨M₂, rfl⟩
      have hodd₂ : Odd M₂ := hodd.of_dvd_nat ⟨M₁, mul_comm M₁ M₂⟩
      rw [sum_divisors_coprime_mul (by omega) (by omega) hc]
      have hcongr : ∀ q ∈ M₁.divisors ×ˢ M₂.divisors,
          klOddDiag n (q.1 * q.2) = klOddDiag n q.1 * klOddDiag n q.2 := by
        intro q hq
        rw [Finset.mem_product] at hq
        exact klOddDiag_mul_coprime n
          (Nat.pos_of_mem_divisors hq.1) (Nat.pos_of_mem_divisors hq.2)
          ((hc.of_dvd_left (Nat.dvd_of_mem_divisors hq.1)).of_dvd_right
            (Nat.dvd_of_mem_divisors hq.2))
      rw [Finset.sum_congr rfl hcongr, Finset.sum_product, ← Finset.sum_mul_sum, ih₁ hodd₁, ih₂ hodd₂,
        sqDivCount_mul_coprime n (by omega) (by omega) hc]
      push_cast; ring

/-- **All-Modulus Finite Divisor-Sum Identity for `klZero`**:
for every $n \ge 1$ and $M \ge 1$,
$\sum_{d \mid M} \sum_{f^2 \mid d} f \, \mathrm{Kl}_{d / f^2, f}(0, n) =
4 M \cdot \mathrm{sqDivCount}(n, M)$. -/
theorem sum_divisors_klFullDiag_eq (n M : ℕ) (hn : 1 ≤ n) (hM : 1 ≤ M) :
    (∑ d ∈ M.divisors, klFullDiag n d) = 4 * (M : ℤ) * (sqDivCount n M : ℤ) := by
  have hn_ne : n ≠ 0 := by omega
  have hM_ne : M ≠ 0 := by omega
  let μ : ℕ := M.factorization 2
  have hpow_dvd : 2 ^ μ ∣ M := Nat.ordProj_dvd M 2
  let M₂ : ℕ := M / 2 ^ μ
  have hM_eq : 2 ^ μ * M₂ = M := Nat.mul_div_cancel' hpow_dvd
  have hnd2 : ¬ (2 ∣ M₂) := Nat.not_dvd_ordCompl Nat.prime_two hM_ne
  have hodd₂ : Odd M₂ := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
  have hM₂_pos : 1 ≤ M₂ := by rcases hodd₂ with ⟨k, hk⟩; omega
  have hc : Nat.Coprime (2 ^ μ) M₂ :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnd2).pow_left μ
  rw [← hM_eq, sum_divisors_coprime_mul (Nat.one_le_pow μ 2 (by norm_num)) hM₂_pos hc,
    Finset.sum_product, Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hinner : ∀ j ∈ Finset.range (μ + 1),
      (∑ d₂ ∈ M₂.divisors, klFullDiag n (2 ^ j * d₂)) =
        (∑ u ∈ Finset.range (j / 2 + 1),
          ((2 ^ u : ℕ) : ℤ) * klZero (2 ^ (j - 2 * u)) (2 ^ u) n) *
        (∑ d₂ ∈ M₂.divisors, klOddDiag n d₂) := by
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d₂ hd₂ => ?_)
    exact klFullDiag_two_pow_mul_odd n j d₂
      (hodd₂.of_dvd_nat (Nat.dvd_of_mem_divisors hd₂))
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, sum_klZero_two_pow n hn μ,
    sum_divisors_klOddDiag_eq hn hodd₂,
    ← sqDivCount_prime_pow Nat.prime_two hn_ne μ,
    sqDivCount_mul_coprime n (Nat.one_le_pow μ 2 (by norm_num)) hM₂_pos hc]
  push_cast; ring

/-! ## 2. Double $(f, l)$ Dirichlet Series Collapse of `klZero` -/

/-- For every $n \ge 1$ and $\operatorname{Re}(w) > 3/4$, the double $(f, l)$ zero-mode
character Dirichlet series converges absolutely and equals
$4 \frac{\zeta(4w)}{\zeta(1 + 2w)} \sum_{e \mid n} e^{-2w}$. -/
theorem tsum_klZero_double (n : ℕ) (hn : 1 ≤ n) {w : ℂ} (hw : (3 : ℝ) / 4 < w.re) :
    Summable (fun p : ℕ × ℕ =>
      (klZero (p.2 + 1) (p.1 + 1) n : ℂ) /
        ((((p.2 + 1 : ℕ) : ℂ) ^ (1 + 2 * w)) * (((p.1 + 1 : ℕ) : ℂ) ^ (1 + 4 * w)))) ∧
    (∑' p : ℕ × ℕ,
      (klZero (p.2 + 1) (p.1 + 1) n : ℂ) /
        ((((p.2 + 1 : ℕ) : ℂ) ^ (1 + 2 * w)) * (((p.1 + 1 : ℕ) : ℂ) ^ (1 + 4 * w)))) =
      4 * (riemannZeta (4 * w) / riemannZeta (1 + 2 * w)) *
        ∑ e ∈ n.divisors, (e : ℂ) ^ (-2 * w) := by
  let F : ℕ × ℕ → ℂ := fun p =>
    (klZero (p.2 + 1) (p.1 + 1) n : ℂ) /
      ((((p.2 + 1 : ℕ) : ℂ) ^ (1 + 2 * w)) * (((p.1 + 1 : ℕ) : ℂ) ^ (1 + 4 * w)))
  have h2w_gt1 : 1 < 2 * w.re := by linarith
  have h4wm1_gt1 : 1 < 4 * w.re - 1 := by linarith
  have h4w_gt1 : 1 < (4 * w).re := by simp; linarith
  have h1p2w_gt1 : 1 < (1 + 2 * w).re := by simp; linarith
  have hF_norm_le : ∀ p : ℕ × ℕ,
      ‖F p‖ ≤ 4 * (((p.2 + 1 : ℝ) ^ (-(2 * w.re))) * ((p.1 + 1 : ℝ) ^ (-(4 * w.re - 1)))) := by
    intro p
    dsimp [F]
    have hl_pos : (0 : ℝ) < (p.2 + 1 : ℕ) := by positivity
    have hf_pos : (0 : ℝ) < (p.1 + 1 : ℕ) := by positivity
    rw [norm_div, norm_mul,
      show (((p.2 + 1 : ℕ) : ℂ)) = (((p.2 + 1 : ℕ) : ℝ) : ℂ) by norm_cast,
      show (((p.1 + 1 : ℕ) : ℂ)) = (((p.1 + 1 : ℕ) : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hl_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hf_pos]
    have hkl : ‖(klZero (p.2 + 1) (p.1 + 1) n : ℂ)‖ ≤
        4 * ((p.2 + 1 : ℕ) : ℝ) * (((p.1 + 1 : ℕ) : ℝ) ^ 2) := by
      have habs := abs_klZero_le (p.2 + 1) (p.1 + 1) n
      have hcast : ‖(klZero (p.2 + 1) (p.1 + 1) n : ℂ)‖ =
          (|klZero (p.2 + 1) (p.1 + 1) n| : ℝ) := by
        rw [Complex.norm_intCast]
      rw [hcast]
      exact_mod_cast habs
    have hre1 : (1 + 2 * w).re = 1 + 2 * w.re := by simp
    have hre2 : (1 + 4 * w).re = 1 + 4 * w.re := by simp
    rw [hre1, hre2]
    have hden_pos : 0 < (((p.2 + 1 : ℕ) : ℝ) ^ (1 + 2 * w.re)) *
        (((p.1 + 1 : ℕ) : ℝ) ^ (1 + 4 * w.re)) := by positivity
    calc ‖(klZero (p.2 + 1) (p.1 + 1) n : ℂ)‖ /
          ((((p.2 + 1 : ℕ) : ℝ) ^ (1 + 2 * w.re)) * (((p.1 + 1 : ℕ) : ℝ) ^ (1 + 4 * w.re)))
        ≤ (4 * ((p.2 + 1 : ℕ) : ℝ) * (((p.1 + 1 : ℕ) : ℝ) ^ 2)) /
          ((((p.2 + 1 : ℕ) : ℝ) ^ (1 + 2 * w.re)) * (((p.1 + 1 : ℕ) : ℝ) ^ (1 + 4 * w.re))) :=
          div_le_div_of_nonneg_right hkl hden_pos.le
      _ = 4 * ((((p.2 + 1 : ℕ) : ℝ) * (((p.2 + 1 : ℕ) : ℝ) ^ (-(1 + 2 * w.re)))) *
          ((((p.1 + 1 : ℕ) : ℝ) ^ (2 : ℝ)) * (((p.1 + 1 : ℕ) : ℝ) ^ (-(1 + 4 * w.re))))) := by
          rw [Real.rpow_neg hl_pos.le, Real.rpow_neg hf_pos.le, Real.rpow_two]
          field_simp [hl_pos.ne', hf_pos.ne']
      _ = 4 * (((p.2 + 1 : ℝ) ^ (-(2 * w.re))) * ((p.1 + 1 : ℝ) ^ (-(4 * w.re - 1)))) := by
          have hl1 : (((p.2 + 1 : ℕ) : ℝ) * (((p.2 + 1 : ℕ) : ℝ) ^ (-(1 + 2 * w.re)))) =
              ((p.2 + 1 : ℝ) ^ (-(2 * w.re))) := by
            conv_lhs => arg 1; rw [← Real.rpow_one ((p.2 + 1 : ℕ) : ℝ)]
            rw [← Real.rpow_add hl_pos]
            push_cast; ring_nf
          have hf1 : ((((p.1 + 1 : ℕ) : ℝ) ^ (2 : ℝ)) * (((p.1 + 1 : ℕ) : ℝ) ^ (-(1 + 4 * w.re)))) =
              ((p.1 + 1 : ℝ) ^ (-(4 * w.re - 1))) := by
            rw [← Real.rpow_add hf_pos]
            push_cast; ring_nf
          rw [hl1, hf1]
  have hsum_l : Summable (fun b : ℕ => (b + 1 : ℝ) ^ (-(2 * w.re))) := by
    have h0 : Summable (fun b : ℕ => (b : ℝ) ^ (-(2 * w.re))) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact ((summable_nat_add_iff 1).mpr h0).congr (fun b => by push_cast; rfl)
  have hsum_f : Summable (fun a : ℕ => (a + 1 : ℝ) ^ (-(4 * w.re - 1))) := by
    have h0 : Summable (fun a : ℕ => (a : ℝ) ^ (-(4 * w.re - 1))) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact ((summable_nat_add_iff 1).mpr h0).congr (fun a => by push_cast; rfl)
  have hmaj : Summable (fun p : ℕ × ℕ =>
      4 * (((p.2 + 1 : ℝ) ^ (-(2 * w.re))) * ((p.1 + 1 : ℝ) ^ (-(4 * w.re - 1))))) := by
    have hprod : Summable (fun p : ℕ × ℕ =>
        ((p.1 + 1 : ℝ) ^ (-(4 * w.re - 1))) * ((p.2 + 1 : ℝ) ^ (-(2 * w.re)))) :=
      hsum_f.mul_of_nonneg hsum_l (fun _ => by positivity) (fun _ => by positivity)
    exact (hprod.congr (fun p => mul_comm _ _)).mul_left 4
  have hF_norm_sum : Summable (fun p : ℕ × ℕ => ‖F p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF_norm_le hmaj
  have hF_sum : Summable F := hF_norm_sum.of_norm
  refine ⟨hF_sum, ?_⟩
  let gArith : ℕ → ℂ := fun k => (klFullDiag n k : ℂ)
  let φ : ℕ × ℕ → ℕ := fun p => (p.2 + 1) * (p.1 + 1) ^ 2
  have hfiber_term : ∀ k : ℕ,
      (∑' b : φ ⁻¹' {k}, F b.1) = LSeries.term gArith (1 + 2 * w) k := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · have hemp : φ ⁻¹' {0} = ∅ := by
        ext p; simp [φ]
      simp [hemp]
    · let emb : ℕ → ℕ × ℕ := fun f => (f - 1, k / (f ^ 2) - 1)
      have hfin : (φ ⁻¹' {k}) = ↑((sqFactorSet k).image emb) := by
        ext p
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_image, Set.mem_image,
          Finset.mem_coe, sqFactorSet, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · intro hp
          dsimp [φ] at hp
          refine ⟨p.1 + 1, ⟨⟨by omega, ?_⟩, ⟨p.2 + 1, by linarith⟩⟩, ?_⟩
          · have hle1 : p.1 + 1 ≤ (p.1 + 1) ^ 2 := by nlinarith
            have hle2 : (p.1 + 1) ^ 2 ≤ (p.2 + 1) * (p.1 + 1) ^ 2 :=
              Nat.le_mul_of_pos_left _ (by omega)
            omega
          · dsimp [emb]
            have hdiv : k / ((p.1 + 1) ^ 2) = p.2 + 1 :=
              Nat.div_eq_of_eq_mul_left (by positivity) hp.symm
            rw [hdiv]
            ext <;> simp
        · rintro ⟨f, ⟨⟨hf1, _⟩, hsq⟩, rfl⟩
          dsimp [φ, emb]
          obtain ⟨l, hl⟩ := hsq
          have hl_pos : 1 ≤ l := by
            by_contra h0; push Not at h0
            have hl0 : l = 0 := by omega
            rw [hl0, mul_zero] at hl; exact hk0 hl
          have hdiv : k / (f ^ 2) = l := Nat.div_eq_of_eq_mul_right (pow_pos hf1 2) hl
          rw [hdiv, Nat.sub_add_cancel hl_pos, Nat.sub_add_cancel hf1, hl, mul_comm]
      have hinj : Set.InjOn emb ↑(sqFactorSet k) := by
        intro f₁ hf₁ f₂ hf₂ hEq
        simp only [Finset.mem_coe, sqFactorSet, Finset.mem_filter, Finset.mem_Icc] at hf₁ hf₂
        have h1 := congrArg Prod.fst hEq
        dsimp [emb] at h1
        omega
      have hsub_eq : (φ ⁻¹' {k}) = ↑((sqFactorSet k).image emb) := hfin
      rw [hsub_eq, Finset.tsum_subtype' ((sqFactorSet k).image emb) F,
        Finset.sum_image hinj, LSeries.term_of_ne_zero hk0]
      dsimp [gArith]
      unfold klFullDiag
      rw [ite_eq_right hk0, Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl (fun f hf => ?_)
      simp only [sqFactorSet, Finset.mem_filter, Finset.mem_Icc] at hf
      obtain ⟨l, hl⟩ := hf.2
      have hl_pos : 1 ≤ l := by
        by_contra h0; push Not at h0
        have hl0 : l = 0 := by omega
        rw [hl0, mul_zero] at hl; exact hk0 hl
      have hdiv : k / (f ^ 2) = l := Nat.div_eq_of_eq_mul_right (pow_pos hf.1.1 2) hl
      dsimp [F, emb]
      rw [hdiv, Nat.sub_add_cancel hl_pos, Nat.sub_add_cancel hf.1.1]
      have hfc_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlc_ne : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk_eq : (k : ℂ) ^ (1 + 2 * w) =
          ((l : ℂ) ^ (1 + 2 * w)) * (((f : ℂ) ^ (1 + 4 * w)) * (f : ℂ)) := by
        have hk_nat : k = l * (f ^ 2) := by rw [hl]; ring
        rw [hk_nat, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
          show ((f ^ 2 : ℕ) : ℂ) ^ (1 + 2 * w) = ((f : ℂ) ^ (1 + 2 * w)) ^ 2 by
            rw [pow_two, pow_two, Nat.cast_mul, Complex.natCast_mul_natCast_cpow],
          pow_two, ← Complex.cpow_add _ _ hfc_ne,
          show (1 + 2 * w) + (1 + 2 * w) = (1 + 4 * w) + 1 by ring,
          Complex.cpow_add _ _ hfc_ne, Complex.cpow_one]
      rw [Int.cast_mul, Int.cast_natCast, hk_eq]
      have hfpow_ne : (f : ℂ) ^ (1 + 4 * w) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hfc_ne]; exact Complex.exp_ne_zero _
      have hlpow_ne : (l : ℂ) ^ (1 + 2 * w) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hlc_ne]; exact Complex.exp_ne_zero _
      field_simp [hfc_ne, hfpow_ne, hlpow_ne]
  have hg_hasSum : LSeriesHasSum gArith (1 + 2 * w) (∑' p : ℕ × ℕ, F p) := by
    have hfib := hF_sum.hasSum.tsum_fiberwise φ
    simpa only [LSeriesHasSum, hfiber_term] using hfib
  have hg_sum : LSeriesSummable gArith (1 + 2 * w) := hg_hasSum.LSeriesSummable
  have h1_sum : LSeriesSummable (1 : ℕ → ℂ) (1 + 2 * w) :=
    LSeriesSummable_one_iff.mpr h1p2w_gt1
  have hconv_eq := LSeries_convolution' h1_sum hg_sum
  rw [LSeries_one_eq_riemannZeta h1p2w_gt1, hg_hasSum.LSeries_eq] at hconv_eq
  -- Evaluate LSeries (1 ⍟ gArith) (1 + 2 * w) via sum_divisors_klFullDiag_eq
  have hconv_val : ∀ M : ℕ,
      LSeries.term ((1 : ℕ → ℂ) ⍟ gArith) (1 + 2 * w) M =
        if M = 0 then 0 else 4 * (sqDivCount n M : ℂ) * ((M : ℂ) ^ (-2 * w)) := by
    intro M
    rcases eq_or_ne M 0 with rfl | hM0
    · simp
    · rw [ite_eq_right hM0, LSeries.term_of_ne_zero hM0, LSeries.convolution_def]
      have hanti :
          (∑ p ∈ M.divisorsAntidiagonal, (1 : ℕ → ℂ) p.1 * gArith p.2) =
            ∑ d ∈ M.divisors, gArith d := by
        simp only [Pi.one_apply, one_mul]
        rw [← Nat.image_snd_divisorsAntidiagonal]
        refine (Finset.sum_image ?_).symm
        intro p₁ hp₁ p₂ hp₂ h2
        simp only [Finset.mem_coe, Nat.mem_divisorsAntidiagonal] at hp₁ hp₂
        have hd0 : p₂.2 ≠ 0 := by intro h0; rw [h0, mul_zero] at hp₂; exact hM0 hp₂.1.symm
        have h1 : p₁.1 = p₂.1 := by
          apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd0)
          rw [h2] at hp₁
          exact hp₁.1.trans hp₂.1.symm
        exact Prod.ext h1 h2
      dsimp only
      rw [hanti]
      have hsum_d : (∑ d ∈ M.divisors, gArith d) = 4 * (M : ℂ) * (sqDivCount n M : ℂ) := by
        dsimp [gArith]
        have := congrArg (Int.cast : ℤ → ℂ) (sum_divisors_klFullDiag_eq n M hn (by omega))
        simpa [Int.cast_sum] using this
      rw [hsum_d]
      have hMc_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM0
      have hsplit : (M : ℂ) ^ (1 + 2 * w) = (M : ℂ) * ((M : ℂ) ^ (2 * w)) := by
        rw [Complex.cpow_add _ _ hMc_ne, Complex.cpow_one]
      rw [hsplit, show (-2 : ℂ) * w = -(2 * w) by ring, Complex.cpow_neg]
      have hpow_ne : (M : ℂ) ^ (2 * w) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hMc_ne]; exact Complex.exp_ne_zero _
      field_simp [hMc_ne, hpow_ne]
  -- Evaluate ∑_{M ≥ 1} 4 * sqDivCount n M * M^(-2w) by grouping (g, e) ↦ g^2 * e
  have hzeta4_sum : LSeriesSummable (1 : ℕ → ℂ) (4 * w) :=
    LSeriesSummable_one_iff.mpr h4w_gt1
  have hzeta4_eq : (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ (-4 * w)) = riemannZeta (4 * w) := by
    rw [← LSeries_one_eq_riemannZeta h4w_gt1, lseries_eq_tsum_succ]
    simp
  let G : ℕ × ↥n.divisors → ℂ := fun q =>
    4 * (((q.1 + 1 : ℕ) : ℂ) ^ (-4 * w)) * ((q.2.1 : ℂ) ^ (-2 * w))
  have hG_sum : Summable G := by
    have hm_sum : Summable (fun m : ℕ => ‖((m + 1 : ℕ) : ℂ) ^ (-4 * w)‖) := by
      have h0 : Summable (fun m : ℕ => (m : ℝ) ^ (-(4 * w.re))) :=
        Real.summable_nat_rpow.mpr (by linarith)
      have h1 : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-(4 * w.re))) :=
        ((summable_nat_add_iff 1).mpr h0).congr (fun m => by push_cast; rfl)
      refine h1.congr (fun m => ?_)
      have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      rw [show (((m + 1 : ℕ) : ℂ)) = (((m + 1 : ℕ) : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]
      simp
    refine Summable.of_norm ?_
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun _ => Summable.of_finite, ?_⟩
    have hrow_norm : (fun m : ℕ => ∑' e : ↥n.divisors, ‖G (m, e)‖) =
        fun m : ℕ => (4 * ∑ e ∈ n.divisors.attach, ‖(e.1 : ℂ) ^ (-2 * w)‖) *
          ‖((m + 1 : ℕ) : ℂ) ^ (-4 * w)‖ := by
      funext m
      rw [tsum_fintype]
      dsimp [G]
      trans ∑ e ∈ n.divisors.attach,
          (4 * ‖(e.1 : ℂ) ^ (-2 * w)‖) * ‖((m + 1 : ℕ) : ℂ) ^ (-4 * w)‖
      · refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [norm_mul, norm_mul, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]; ring
      · rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hrow_norm]
    exact hm_sum.mul_left _
  let ψ : ℕ × ↥n.divisors → ℕ := fun q => (q.1 + 1) ^ 2 * q.2.1
  have hψ_fiber : ∀ M : ℕ,
      (∑' b : ψ ⁻¹' {M}, G b.1) =
        LSeries.term ((1 : ℕ → ℂ) ⍟ gArith) (1 + 2 * w) M := by
    intro M
    rw [hconv_val M]
    rcases eq_or_ne M 0 with rfl | hM0
    · have hemp : ψ ⁻¹' {0} = ∅ := by
        ext q
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        dsimp [ψ]
        exact mul_ne_zero (by positivity) (Nat.pos_of_mem_divisors q.2.2).ne'
      simp [hemp]
    · rw [ite_eq_right hM0]
      let S : Finset ℕ := (Finset.Icc 1 M).filter (fun g => g ^ 2 ∣ M ∧ (M / (g ^ 2)) ∣ n)
      have hcard_S : S.card = sqDivCount n M := rfl
      have hn_ne : n ≠ 0 := by omega
      let embG : ∀ g ∈ S, ℕ × ↥n.divisors := fun g hg =>
        (g - 1, ⟨M / (g ^ 2), Nat.mem_divisors.mpr
          ⟨(Finset.mem_filter.mp hg).2.2, hn_ne⟩⟩)
      let S_img : Finset (ℕ × ↥n.divisors) := S.attach.image (fun g => embG g.1 g.2)
      have hfib_eq : ψ ⁻¹' {M} = ↑S_img := by
        ext q
        simp only [Set.mem_preimage, Set.mem_singleton_iff, S_img, Finset.coe_image,
          Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · intro hq
          dsimp [ψ] at hq
          have hg_le : q.1 + 1 ≤ M := by
            have h1 : q.1 + 1 ≤ (q.1 + 1) ^ 2 := by nlinarith
            have h2 : (q.1 + 1) ^ 2 ≤ (q.1 + 1) ^ 2 * q.2.1 :=
              Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors q.2.2)
            omega
          have hdiv : M / ((q.1 + 1) ^ 2) = q.2.1 :=
            Nat.div_eq_of_eq_mul_right (by positivity) hq.symm
          have hg_mem : q.1 + 1 ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by omega, hg_le⟩, ⟨q.2.1, hq.symm⟩,
              by rw [hdiv]; exact Nat.dvd_of_mem_divisors q.2.2⟩
          refine ⟨q.1 + 1, hg_mem, ?_⟩
          dsimp [embG]
          ext
          · simp
          · simp [hdiv]
        · rintro ⟨g, hg, rfl⟩
          have hgf := Finset.mem_filter.mp hg
          have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hgf.1).1
          dsimp [ψ, embG]
          rw [Nat.sub_add_cancel hg1]
          exact Nat.mul_div_cancel' hgf.2.1
      have hinjG : Set.InjOn (fun g : ↥S => embG g.1 g.2) ↑S.attach := by
        intro g₁ _ g₂ _ hEq
        have h1 := congrArg Prod.fst hEq
        dsimp [embG] at h1
        have hg1 : 1 ≤ g₁.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp g₁.2).1).1
        have hg2 : 1 ≤ g₂.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp g₂.2).1).1
        exact Subtype.ext (by omega)
      rw [hfib_eq, Finset.tsum_subtype' S_img G, Finset.sum_image hinjG]
      have hterm_const : ∀ g ∈ S.attach,
          G (embG g.1 g.2) = 4 * ((M : ℂ) ^ (-2 * w)) := by
        intro g _
        have hgf := Finset.mem_filter.mp g.2
        have hg1 : 1 ≤ g.1 := (Finset.mem_Icc.mp hgf.1).1
        dsimp [G, embG]
        rw [Nat.sub_add_cancel hg1]
        have hM_prod : g.1 ^ 2 * (M / (g.1 ^ 2)) = M := Nat.mul_div_cancel' hgf.2.1
        have hgc_ne : (g.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hM_cpow : (M : ℂ) ^ (-2 * w) =
            ((g.1 : ℂ) ^ (-4 * w)) * (((M / (g.1 ^ 2) : ℕ) : ℂ) ^ (-2 * w)) := by
          conv_lhs => rw [← hM_prod]
          rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
            show ((g.1 ^ 2 : ℕ) : ℂ) ^ (-2 * w) = ((g.1 : ℂ) ^ (-2 * w)) ^ 2 by
              rw [pow_two, pow_two, Nat.cast_mul, Complex.natCast_mul_natCast_cpow],
            pow_two, ← Complex.cpow_add _ _ hgc_ne]
          congr 2; ring
        rw [hM_cpow]; ring
      rw [Finset.sum_congr rfl hterm_const, Finset.sum_const, Finset.card_attach, hcard_S,
        nsmul_eq_mul]
      ring
  have hL_conv : LSeries ((1 : ℕ → ℂ) ⍟ gArith) (1 + 2 * w) = ∑' q : ℕ × ↥n.divisors, G q := by
    have hfib := hG_sum.hasSum.tsum_fiberwise ψ
    simpa only [LSeries, hψ_fiber] using hfib.tsum_eq
  have hG_eval : (∑' q : ℕ × ↥n.divisors, G q) =
      4 * riemannZeta (4 * w) * ∑ e ∈ n.divisors, (e : ℂ) ^ (-2 * w) := by
    rw [hG_sum.tsum_prod' (fun _ => Summable.of_finite)]
    have hrow : (fun m : ℕ => ∑' e : ↥n.divisors, G (m, e)) =
        fun m : ℕ => (4 * ∑ e ∈ n.divisors, (e : ℂ) ^ (-2 * w)) * (((m + 1 : ℕ) : ℂ) ^ (-4 * w)) := by
      funext m
      rw [tsum_fintype]
      dsimp [G]
      trans ∑ e ∈ n.divisors.attach,
          (4 * ((e.1 : ℂ) ^ (-2 * w))) * (((m + 1 : ℕ) : ℂ) ^ (-4 * w))
      · refine Finset.sum_congr rfl (fun e _ => by ring)
      · rw [← Finset.sum_mul, ← Finset.mul_sum,
          Finset.sum_attach n.divisors (fun x => (x : ℂ) ^ (-2 * w))]
    rw [hrow, tsum_mul_left, hzeta4_eq]
    ring
  rw [hL_conv, hG_eval] at hconv_eq
  have hzeta_ne : riemannZeta (1 + 2 * w) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re h1p2w_gt1.le
  apply mul_left_cancel₀ hzeta_ne
  rw [← hconv_eq]
  have hmul : riemannZeta (1 + 2 * w) * (riemannZeta (4 * w) / riemannZeta (1 + 2 * w)) =
      riemannZeta (4 * w) := mul_div_cancel₀ _ hzeta_ne
  linear_combination -4 * (∑ e ∈ n.divisors, (e : ℂ) ^ (-2 * w)) * hmul

end

end TruthMines.Results.BeyondEndoscopySymPower
