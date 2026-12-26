module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import TruthMines.Core.NumberTheory.ExplicitPrimeBounds.ChebyshevEffective
public import TruthMines.Core.NumberTheory.Sieve.DivisorHarmonicBounds
public import TruthMines.Core.NumberTheory.Sieve.SelbergLinearForms

/-!
# Multiplicative $7$-Rough Sieve Weights, Euler Products, and Geometric-Block Prime Reciprocal Bounds

This module constructs the multiplicative prime-factor weights and dyadic/triadic prime-reciprocal
estimates backing the explicit positive-density lower bound for Erdős's prime-power cofactor sum
$w_1(n)$:

* `tailPrimeFactors`, `tailRadical`, `tailWeight1`, `tailWeightHalf`: $\{2, 3, 5\}$-free
  multiplicative weights $\prod_{p \mid n, \, p \ge 7} (1 + c / p^\beta)$ ($\beta \in \{1, 1/2\}$)
  with exact squarefree-divisor expansions via
  `prod_primeFactors_one_add_div_eq_sum_filter_squarefree`.
* `sq_two_mul_div_totient_le` & `cube_tailTotientSq_le_tailWeight1`: factors out $\{2, 3, 5\}$
  from $((2 D) / \varphi(2 D))^2$ with leading constant $(15 / 4)^2 = 225 / 16$ and bounds the
  cubed $7$-rough factor by `tailWeight1 11 D`.
* `sum_divisors_mul_sqrt_div_sq_totient_le`: bounds $\sum_{h \mid N} h \sqrt{h} / \varphi(h)^2$
  by $150 \cdot \mathrm{tailWeightHalf}\; 3\; N$.
* `sum_tailSquarefree_le_16`, `sum_tailSquarefree_le_4`, `sum_tailSquarefree_half_le_40`, and
  `sum_evenModFour_gcd_tailWeight1_le` / `sum_evenModFour_gcd_tailWeightHalf_le`: explicit
  telescoping Euler-product and harmonic GCD bounds over $e, f \equiv 2 \pmod 4$.
-/

public noncomputable section

open Finset
open TruthMines.Core.NumberTheory.ExplicitPrimeBounds
open TruthMines.Core.NumberTheory.Sieve

namespace TruthMines.Results.ErdosPrimePowerCofactorValues

/-! ### 1. $\{2, 3, 5\}$-free radical and multiplicative weights -/

/-- Prime divisors $p \ge 7$ of $n$. -/
@[expose] def tailPrimeFactors (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (7 ≤ ·)

/-- Squarefree $7$-rough radical $\prod_{p \mid n, \, p \ge 7} p$. -/
@[expose] def tailRadical (n : ℕ) : ℕ :=
  ∏ p ∈ tailPrimeFactors n, p

/-- Multiplicative $7$-rough weight $\mathcal{B}^{(7)}_{1, c}(n) = \prod_{p \mid n, p \ge 7} (1 + c / p)$. -/
@[expose] def tailWeight1 (c : ℝ) (n : ℕ) : ℝ :=
  ∏ p ∈ tailPrimeFactors n, (1 + c / (p : ℝ))

/-- Multiplicative $7$-rough half-weight $\mathcal{B}^{(7)}_{1/2, c}(n) = \prod_{p \mid n, p \ge 7} (1 + c / \sqrt{p})$. -/
@[expose] def tailWeightHalf (c : ℝ) (n : ℕ) : ℝ :=
  ∏ p ∈ tailPrimeFactors n, (1 + c / Real.sqrt (p : ℝ))

/-- Squared $7$-rough totient factor $\prod_{p \mid n, p \ge 7} (p / (p - 1))^2$. -/
@[expose] def tailTotientSq (n : ℕ) : ℝ :=
  ∏ p ∈ tailPrimeFactors n, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2

theorem mem_tailPrimeFactors {n p : ℕ} :
    p ∈ tailPrimeFactors n ↔ p.Prime ∧ p ∣ n ∧ n ≠ 0 ∧ 7 ≤ p := by
  simp only [tailPrimeFactors, mem_filter, Nat.mem_primeFactors]
  tauto

theorem tailRadical_pos (n : ℕ) : 0 < tailRadical n :=
  Finset.prod_pos fun _ hp ↦ (mem_tailPrimeFactors.mp hp).1.pos

theorem tailRadical_ne_zero (n : ℕ) : tailRadical n ≠ 0 :=
  (tailRadical_pos n).ne'

theorem tailRadical_squarefree (n : ℕ) : Squarefree (tailRadical n) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun _p hp _q hq hne ↦ Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (mem_tailPrimeFactors.mp hp).1
        (mem_tailPrimeFactors.mp hq).1).mpr hne))
    fun _ hp ↦ (mem_tailPrimeFactors.mp hp).1.squarefree

theorem tailRadical_dvd (n : ℕ) : tailRadical n ∣ n := by
  by_cases hn : n = 0
  · subst hn; exact dvd_zero _
  · exact (Finset.prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd n)

theorem tailRadical_le {n : ℕ} (hn : 1 ≤ n) : tailRadical n ≤ n :=
  Nat.le_of_dvd hn (tailRadical_dvd n)

theorem primeFactors_tailRadical (n : ℕ) :
    (tailRadical n).primeFactors = tailPrimeFactors n := by
  ext p
  simp only [Nat.mem_primeFactors, tailRadical_ne_zero n, ne_eq, not_false_eq_true, and_true]
  refine ⟨fun ⟨hp, hdvd⟩ ↦ ?_, fun hp ↦ ⟨(mem_tailPrimeFactors.mp hp).1,
    Finset.dvd_prod_of_mem id hp⟩⟩
  rcases (hp.prime.dvd_finsetProd_iff id).mp hdvd with ⟨q, hq, hpq⟩
  have hqp : p = q := ((mem_tailPrimeFactors.mp hq).1.dvd_iff_eq hp.ne_one).mp hpq |>.symm
  rwa [hqp]

theorem divisor_of_tailRadical_props {n m : ℕ} (hm : m ∈ (tailRadical n).divisors) :
    1 ≤ m ∧ m ∣ n ∧ Squarefree m ∧ ∀ p ∈ m.primeFactors, 7 ≤ p := by
  have hdvd : m ∣ tailRadical n := Nat.dvd_of_mem_divisors hm
  have hm_pos : 1 ≤ m := Nat.pos_of_mem_divisors hm
  refine ⟨hm_pos, hdvd.trans (tailRadical_dvd n), (tailRadical_squarefree n).squarefree_of_dvd hdvd,
    fun p hp ↦ ?_⟩
  have hpr : p ∈ (tailRadical n).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans hdvd, tailRadical_ne_zero n⟩
  rw [primeFactors_tailRadical] at hpr
  exact (mem_tailPrimeFactors.mp hpr).2.2.2

private lemma one_le_prod_real {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  have h1 : (1 : ℝ) = ∏ _i ∈ s, (1 : ℝ) := by simp
  rw [h1]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) hf

private lemma prod_le_prod_of_subset_real {α : Type*} [DecidableEq α] {s t : Finset α}
    (hst : s ⊆ t) (f : α → ℝ) (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  have ht : t = s ∪ (t \ s) := by
    ext x; simp only [mem_union, mem_sdiff]
    exact ⟨fun hxt ↦ by by_cases hxs : x ∈ s <;> [exact Or.inl hxs; exact Or.inr ⟨hxt, hxs⟩],
      fun h ↦ h.elim (fun hxs ↦ hst hxs) And.left⟩
  rw [ht, Finset.prod_union disjoint_sdiff_self_right]
  calc ∏ i ∈ s, f i = (∏ i ∈ s, f i) * 1 := (mul_one _).symm
    _ ≤ (∏ i ∈ s, f i) * ∏ i ∈ t \ s, f i :=
        mul_le_mul_of_nonneg_left
          (one_le_prod_real _ _ fun i hi ↦ hf i (mem_sdiff.mp hi).1)
          (Finset.prod_nonneg fun i hi ↦ zero_le_one.trans (hf i (hst hi)))

theorem one_le_tailWeight1 {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : 1 ≤ tailWeight1 c n :=
  one_le_prod_real _ _ fun p _ ↦ le_add_of_nonneg_right (div_nonneg hc (Nat.cast_nonneg p))

theorem one_le_tailWeightHalf {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : 1 ≤ tailWeightHalf c n :=
  one_le_prod_real _ _ fun p _ ↦ le_add_of_nonneg_right (div_nonneg hc (Real.sqrt_nonneg p))

private lemma tailPrimeFactors_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    tailPrimeFactors (a * b) = tailPrimeFactors a ∪ tailPrimeFactors b := by
  ext p
  simp only [tailPrimeFactors, mem_filter, mem_union, Nat.primeFactors_mul ha hb]
  tauto

theorem tailWeight1_mul_le {c : ℝ} (hc : 0 ≤ c) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    tailWeight1 c (a * b) ≤ tailWeight1 c a * tailWeight1 c b := by
  classical
  unfold tailWeight1
  rw [tailPrimeFactors_mul ha hb]
  have hs : tailPrimeFactors a ∪ tailPrimeFactors b =
      tailPrimeFactors a ∪ (tailPrimeFactors b \ tailPrimeFactors a) := by
    ext p; simp
  rw [hs, Finset.prod_union disjoint_sdiff_self_right]
  refine mul_le_mul_of_nonneg_left
    (prod_le_prod_of_subset_real sdiff_subset _ fun p _ ↦
      le_add_of_nonneg_right (div_nonneg hc (Nat.cast_nonneg p)))
    (Finset.prod_nonneg fun _ _ ↦ by positivity)

theorem tailWeightHalf_mul_le {c : ℝ} (hc : 0 ≤ c) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    tailWeightHalf c (a * b) ≤ tailWeightHalf c a * tailWeightHalf c b := by
  classical
  unfold tailWeightHalf
  rw [tailPrimeFactors_mul ha hb]
  have hs : tailPrimeFactors a ∪ tailPrimeFactors b =
      tailPrimeFactors a ∪ (tailPrimeFactors b \ tailPrimeFactors a) := by
    ext p; simp
  rw [hs, Finset.prod_union disjoint_sdiff_self_right]
  refine mul_le_mul_of_nonneg_left
    (prod_le_prod_of_subset_real sdiff_subset _ fun p _ ↦
      le_add_of_nonneg_right (div_nonneg hc (Real.sqrt_nonneg p)))
    (Finset.prod_nonneg fun _ _ ↦ by positivity)

theorem tailWeightHalf_sq (c : ℝ) {d : ℕ} (hd : d ≠ 0) :
    tailWeightHalf c (d ^ 2) = tailWeightHalf c d := by
  unfold tailWeightHalf tailPrimeFactors
  congr 2
  ext p
  simp only [Nat.mem_primeFactors, pow_ne_zero 2 hd, hd, ne_eq, not_false_eq_true, and_true]
  exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, hp.dvd_of_dvd_pow h⟩, fun ⟨hp, h⟩ ↦ ⟨hp, dvd_pow h (by decide)⟩⟩

/-- Squarefree divisor expansion of `tailWeight1 c n` via
`prod_primeFactors_one_add_div_eq_sum_filter_squarefree`. -/
theorem tailWeight1_eq_sum_divisors (c : ℝ) (n : ℕ) :
    tailWeight1 c n =
      ∑ m ∈ (tailRadical n).divisors, c ^ m.primeFactors.card / (m : ℝ) := by
  have h := prod_primeFactors_one_add_div_eq_sum_filter_squarefree c (tailRadical_ne_zero n)
  rw [primeFactors_tailRadical] at h
  have hfilt : (tailRadical n).divisors.filter Squarefree = (tailRadical n).divisors :=
    Finset.filter_true_of_mem fun m hm ↦ (divisor_of_tailRadical_props hm).2.2.1
  rw [hfilt] at h
  exact h

/-- Squarefree divisor expansion of `tailWeightHalf c n`. -/
theorem tailWeightHalf_eq_sum_divisors (c : ℝ) (n : ℕ) :
    tailWeightHalf c n =
      ∑ m ∈ (tailRadical n).divisors, c ^ m.primeFactors.card / Real.sqrt (m : ℝ) := by
  classical
  unfold tailWeightHalf
  rw [Finset.prod_one_add]
  refine Finset.sum_bij (fun S _ ↦ ∏ p ∈ S, p) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Nat.mem_divisors]
    exact ⟨Finset.prod_dvd_prod_of_subset _ _ id (Finset.mem_powerset.mp hS),
      tailRadical_ne_zero n⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have hsub₁ := Finset.mem_powerset.mp hS₁
    have hsub₂ := Finset.mem_powerset.mp hS₂
    have hpf : ∀ T ⊆ tailPrimeFactors n, (∏ p ∈ T, p).primeFactors = T := fun T hT ↦ by
      ext p
      have hne0 : (∏ q ∈ T, q) ≠ 0 :=
        (Finset.prod_pos fun q hq ↦ (mem_tailPrimeFactors.mp (hT hq)).1.pos).ne'
      simp only [Nat.mem_primeFactors, hne0, ne_eq, not_false_eq_true, and_true]
      refine ⟨fun ⟨hp, hd⟩ ↦ ?_, fun hpT ↦ ⟨(mem_tailPrimeFactors.mp (hT hpT)).1,
        Finset.dvd_prod_of_mem id hpT⟩⟩
      rcases (hp.prime.dvd_finsetProd_iff id).mp hd with ⟨q, hqT, hpq⟩
      have hqp : p = q :=
        ((mem_tailPrimeFactors.mp (hT hqT)).1.dvd_iff_eq hp.ne_one).mp hpq |>.symm
      rwa [hqp]
    rw [← hpf S₁ hsub₁, ← hpf S₂ hsub₂, heq]
  · intro m hm
    have hprops := divisor_of_tailRadical_props hm
    have hsub : m.primeFactors ⊆ tailPrimeFactors n := by
      intro p hp
      rw [← primeFactors_tailRadical]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors hm),
        tailRadical_ne_zero n⟩
    exact ⟨m.primeFactors, Finset.mem_powerset.mpr hsub,
      Nat.prod_primeFactors_of_squarefree hprops.2.2.1⟩
  · intro S hS
    have hsub := Finset.mem_powerset.mp hS
    have hpf : (∏ p ∈ S, p).primeFactors = S := by
      ext p
      have hne0 : (∏ q ∈ S, q) ≠ 0 :=
        (Finset.prod_pos fun q hq ↦ (mem_tailPrimeFactors.mp (hsub hq)).1.pos).ne'
      simp only [Nat.mem_primeFactors, hne0, ne_eq, not_false_eq_true, and_true]
      refine ⟨fun ⟨hp, hd⟩ ↦ ?_, fun hpS ↦ ⟨(mem_tailPrimeFactors.mp (hsub hpS)).1,
        Finset.dvd_prod_of_mem id hpS⟩⟩
      rcases (hp.prime.dvd_finsetProd_iff id).mp hd with ⟨q, hqS, hpq⟩
      have hqp : p = q :=
        ((mem_tailPrimeFactors.mp (hsub hqS)).1.dvd_iff_eq hp.ne_one).mp hpq |>.symm
      rwa [hqp]
    have hsqrt : Real.sqrt ((∏ p ∈ S, p : ℕ) : ℝ) = ∏ p ∈ S, Real.sqrt (p : ℝ) := by
      clear hS hsub hpf
      induction S using Finset.cons_induction with
      | empty => simp
      | cons p T _hpT ih =>
        rw [Finset.prod_cons, Finset.prod_cons, Nat.cast_mul,
          Real.sqrt_mul (Nat.cast_nonneg p), ih]
    rw [hpf, hsqrt, Finset.prod_div_distrib, Finset.prod_const]

/-! ### 2. Totient and divisor-moment bridges to `tailWeight1` and `tailWeightHalf` -/

/-- Factoring $\{2, 3, 5\}$ out of $((2 D) / \varphi(2 D))^2$ yields leading factor
$(2 \cdot \frac{3}{2} \cdot \frac{5}{4})^2 = \frac{225}{16}$ times `tailTotientSq D`. -/
theorem sq_two_mul_div_totient_le {D : ℕ} (hD : 1 ≤ D) :
    (((2 * D : ℕ) : ℝ) / ((2 * D).totient : ℝ)) ^ 2 ≤ (225 / 16 : ℝ) * tailTotientSq D := by
  classical
  let E := 2 * D
  have hE1 : 1 ≤ E := by omega
  have htot : (E.totient : ℝ) = (E : ℝ) * ∏ p ∈ E.primeFactors, ((1 : ℝ) - 1 / (p : ℝ)) := by
    simpa [one_div] using congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors E)
  have htot_pos : (0 : ℝ) < E.totient := by exact_mod_cast Nat.totient_pos.mpr hE1
  have hdiv : (E : ℝ) / E.totient = ∏ p ∈ E.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    have hpr : ∏ p ∈ E.primeFactors, ((1 : ℝ) - 1 / (p : ℝ)) =
        ∏ p ∈ E.primeFactors, (((p : ℝ) - 1) / (p : ℝ)) :=
      Finset.prod_congr rfl fun p hp ↦ by
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
        field_simp [hp0]
    rw [div_eq_iff htot_pos.ne', htot, hpr]
    have hcomm : (∏ p ∈ E.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) *
        ((E : ℝ) * ∏ p ∈ E.primeFactors, (((p : ℝ) - 1) / (p : ℝ))) =
        (E : ℝ) * ∏ p ∈ E.primeFactors,
          (((p : ℝ) / ((p : ℝ) - 1)) * (((p : ℝ) - 1) / (p : ℝ))) := by
      calc (∏ p ∈ E.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) *
            ((E : ℝ) * ∏ p ∈ E.primeFactors, (((p : ℝ) - 1) / (p : ℝ)))
          = (E : ℝ) * ((∏ p ∈ E.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) *
              ∏ p ∈ E.primeFactors, (((p : ℝ) - 1) / (p : ℝ))) := by ring
        _ = (E : ℝ) * ∏ p ∈ E.primeFactors,
              (((p : ℝ) / ((p : ℝ) - 1)) * (((p : ℝ) - 1) / (p : ℝ))) := by
            rw [← Finset.prod_mul_distrib]
    rw [hcomm]
    suffices h1 : ∏ p ∈ E.primeFactors,
        (((p : ℝ) / ((p : ℝ) - 1)) * (((p : ℝ) - 1) / (p : ℝ))) = 1 by
      rw [h1, mul_one]
    refine Finset.prod_eq_one fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  change ((E : ℝ) / E.totient) ^ 2 ≤ _
  rw [hdiv, ← Finset.prod_pow]
  have hpart : E.primeFactors =
      E.primeFactors.filter (· < 7) ∪ E.primeFactors.filter (7 ≤ ·) := by
    ext p; simp only [mem_union, mem_filter]
    refine ⟨fun h ↦ by by_cases h7 : p < 7 <;> [exact Or.inl ⟨h, h7⟩; exact Or.inr ⟨h, by omega⟩],
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (E.primeFactors.filter (· < 7)) (E.primeFactors.filter (7 ≤ ·)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  rw [hpart, Finset.prod_union hdisj]
  have htail_eq : E.primeFactors.filter (7 ≤ ·) = tailPrimeFactors D := by
    ext p
    simp only [tailPrimeFactors, mem_filter, Nat.mem_primeFactors, E]
    refine ⟨fun ⟨⟨hp, hdvd, _⟩, hp7⟩ ↦ ⟨⟨hp, ?_, by omega⟩, hp7⟩,
      fun ⟨⟨hp, hdvd, _⟩, hp7⟩ ↦ ⟨⟨hp, dvd_mul_of_dvd_right hdvd 2, by omega⟩, hp7⟩⟩
    rcases hp.dvd_mul.mp hdvd with h2 | hD'
    · have := Nat.le_of_dvd zero_lt_two h2; omega
    · exact hD'
  rw [htail_eq]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  have hsub : E.primeFactors.filter (· < 7) ⊆ ({2, 3, 5} : Finset ℕ) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpf, hlt⟩
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hge2 := hpr.two_le
    interval_cases p
    · decide
    · decide
    · exfalso; revert hpr; decide
    · decide
    · exfalso; revert hpr; decide
  calc ∏ p ∈ E.primeFactors.filter (· < 7), ((p : ℝ) / ((p : ℝ) - 1)) ^ 2
      ≤ ∏ p ∈ ({2, 3, 5} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
        refine prod_le_prod_of_subset_real hsub _ fun p hp ↦ ?_
        fin_cases hp <;> norm_num
    _ = 225 / 16 := by norm_num

/-- Cubing `tailTotientSq D` is bounded by `tailWeight1 11 D` since $(p / (p - 1))^6 \le 1 + 11 / p$
for all $p \ge 7$. -/
theorem cube_tailTotientSq_le_tailWeight1 (D : ℕ) :
    (tailTotientSq D) ^ 3 ≤ tailWeight1 11 D := by
  unfold tailTotientSq tailWeight1
  rw [← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
  have hp7 : (7 : ℝ) ≤ p := by exact_mod_cast (mem_tailPrimeFactors.mp hp).2.2.2
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [← pow_mul, show 2 * 3 = 6 by rfl, div_pow,
    show 1 + (11 : ℝ) / p = ((p : ℝ) + 11) / p by field_simp [hp_pos.ne'],
    div_le_div_iff₀ (pow_pos hp1_pos 6) hp_pos]
  set u : ℝ := (p : ℝ) - 7
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hid : ((p : ℝ) + 11) * ((p : ℝ) - 1) ^ 6 - (p : ℝ) ^ 6 * (p : ℝ) =
      5 * u ^ 6 + 159 * u ^ 5 + 2035 * u ^ 4 + 13165 * u ^ 3 + 43629 * u ^ 2 +
        62921 * u + 16265 := by
    have : (p : ℝ) = u + 7 := by dsimp [u]; ring
    rw [this]; ring
  have hpos : 0 ≤ 5 * u ^ 6 + 159 * u ^ 5 + 2035 * u ^ 4 + 13165 * u ^ 3 +
      43629 * u ^ 2 + 62921 * u + 16265 := by positivity
  linarith

private lemma sum_divisors_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : a.Coprime b) (f : ℕ → ℝ)
    (hmult : ∀ x y : ℕ, x.Coprime y → f (x * y) = f x * f y) :
    ∑ d ∈ (a * b).divisors, f d = (∑ d₁ ∈ a.divisors, f d₁) * (∑ d₂ ∈ b.divisors, f d₂) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨d₁, d₂⟩ hp
    rcases mem_product.mp hp with ⟨h1, h2⟩
    exact Nat.mem_divisors.mpr
      ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors h1) (Nat.dvd_of_mem_divisors h2), mul_ne_zero ha hb⟩
  · rintro ⟨d₁, d₂⟩ hp ⟨e₁, e₂⟩ hq heq
    rcases mem_product.mp hp with ⟨hd1, hd2⟩
    rcases mem_product.mp hq with ⟨he1, he2⟩
    have hc_d2a : d₂.Coprime a := hcop.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors hd2)
    have hc_e2a : e₂.Coprime a := hcop.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors he2)
    have h1 : d₁ ∣ e₁ := by
      have hd1_mul : d₁ ∣ e₁ * e₂ := heq ▸ dvd_mul_right d₁ d₂
      exact (hc_e2a.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors hd1)).dvd_of_dvd_mul_right hd1_mul
    have h2 : e₁ ∣ d₁ := by
      have he1_mul : e₁ ∣ d₁ * d₂ := heq.symm ▸ dvd_mul_right e₁ e₂
      exact (hc_d2a.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors he1)).dvd_of_dvd_mul_right he1_mul
    have h12 : d₁ = e₁ := Nat.dvd_antisymm h1 h2
    subst h12
    have hd1_pos : 0 < d₁ := Nat.pos_of_mem_divisors hd1
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hd1_pos heq)
  · intro d hd
    have hd_dvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    let d₁ := Nat.gcd d a
    let d₂ := Nat.gcd d b
    have hprod_eq : d₁ * d₂ = d := by
      have h1 : d₁ * d₂ ∣ d :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a) |>.coprime_dvd_right
          (Nat.gcd_dvd_right d b)).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a)
          (Nat.gcd_dvd_left d b)
      have h2 : d ∣ d₁ * d₂ := by
        have : d ∣ Nat.gcd (d * b) (a * b) := Nat.dvd_gcd (dvd_mul_right d b) hd_dvd
        have hgb : Nat.gcd (d * b) (a * b) = d₁ * b := by
          rw [mul_comm d b, mul_comm a b, Nat.gcd_mul_left, mul_comm]
        rw [hgb] at this
        have : d ∣ Nat.gcd (d₁ * d) (d₁ * b) := Nat.dvd_gcd (dvd_mul_left d d₁) this
        rwa [Nat.gcd_mul_left d₁ d b] at this
      exact Nat.dvd_antisymm h1 h2
    exact ⟨(d₁, d₂), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb⟩⟩, hprod_eq⟩
  · rintro ⟨d₁, d₂⟩ hp
    rcases mem_product.mp hp with ⟨hd1, hd2⟩
    exact (hmult d₁ d₂ ((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hd1)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors hd2))).symm

private lemma prime_pow_divisor_moment_le {p k : ℕ} (hp : p.Prime) :
    (∑ d ∈ (p ^ k).divisors, ((d : ℝ) * Real.sqrt d) / ((d.totient : ℝ) ^ 2)) ≤
      if p = 2 then 11 else if p = 3 then 5 else if p = 5 then 3 else
        1 + 3 / Real.sqrt (p : ℝ) := by
  rw [Nat.divisors_prime_pow hp k, Finset.sum_map]
  dsimp only [Function.Embedding.coeFn_mk]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have hsqrt_gt1 : 1 < Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hterm : ∀ j : ℕ, 1 ≤ j →
      (((p ^ j : ℕ) : ℝ) * Real.sqrt ((p ^ j : ℕ) : ℝ)) / (((p ^ j).totient : ℝ) ^ 2) =
        ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * ((1 / Real.sqrt (p : ℝ)) ^ j) := fun j hj ↦ by
    rw [Nat.totient_prime_pow hp (by omega)]
    have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    have hsqrt_pow : Real.sqrt ((p ^ j : ℕ) : ℝ) = (Real.sqrt (p : ℝ)) ^ j := by
      clear hj
      induction j with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), ihm, pow_succ]
    rw [hsqrt_pow]
    push_cast
    rw [hsub]
    have hjm1 : (p : ℝ) ^ j = (p : ℝ) ^ (j - 1) * (p : ℝ) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    have hsq_p : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
    have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hnep : (Real.sqrt (p : ℝ)) ^ j ≠ 0 := pow_ne_zero j (by positivity)
    have hne_pow : (p : ℝ) ^ (j - 1) ≠ 0 := pow_ne_zero _ hp_pos.ne'
    rw [one_div, inv_pow, hjm1]
    field_simp [hne1, hnep, hne_pow]
    rw [← pow_mul, mul_comm j 2, pow_mul, hsq_p, hjm1]
  have hsum_le : (∑ j ∈ range (k + 1),
      (((p ^ j : ℕ) : ℝ) * Real.sqrt ((p ^ j : ℕ) : ℝ)) / (((p ^ j).totient : ℝ) ^ 2)) ≤
      1 + ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 / (Real.sqrt (p : ℝ) - 1) := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.totient_one, Nat.cast_one, Real.sqrt_one, mul_one, one_pow, div_one]
    rw [add_comm]
    refine add_le_add_right ?_ 1
    calc ∑ j ∈ range k,
          (((p ^ (j + 1) : ℕ) : ℝ) * Real.sqrt ((p ^ (j + 1) : ℕ) : ℝ)) /
            (((p ^ (j + 1)).totient : ℝ) ^ 2)
        = ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 *
            ∑ j ∈ range k, (1 / Real.sqrt (p : ℝ)) ^ (j + 1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ hterm (j + 1) (by omega)
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 / (Real.sqrt (p : ℝ) - 1) := by
          set r : ℝ := 1 / Real.sqrt (p : ℝ)
          have hr0 : 0 < r := by dsimp [r]; positivity
          have hr1 : r < 1 := by
            dsimp [r]; exact (div_lt_one (by positivity)).mpr hsqrt_gt1
          have hgeom : ∑ j ∈ range k, r ^ (j + 1) ≤ r / (1 - r) := by
            have : ∑ j ∈ range k, r ^ (j + 1) = r * ∑ j ∈ range k, r ^ j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
            rw [this, geom_sum_eq hr1.ne]
            have h1 : (r ^ k - 1) / (r - 1) = (1 - r ^ k) / (1 - r) := by
              rw [div_eq_div_iff (sub_ne_zero.mpr hr1.ne) (sub_ne_zero.mpr hr1.ne')]; ring
            rw [h1]
            calc r * ((1 - r ^ k) / (1 - r)) ≤ r * (1 / (1 - r)) :=
                  mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_right (by linarith [pow_pos hr0 k]) (by linarith)) hr0.le
              _ = r / (1 - r) := mul_one_div r (1 - r)
          have hr_div : r / (1 - r) = 1 / (Real.sqrt (p : ℝ) - 1) := by
            dsimp [r]
            have hs0 : Real.sqrt (p : ℝ) ≠ 0 := by positivity
            have hs1 : Real.sqrt (p : ℝ) - 1 ≠ 0 := by linarith
            have h1r : 1 - 1 / Real.sqrt (p : ℝ) ≠ 0 := by
              intro h; apply hs1; field_simp [hs0] at h; linarith
            field_simp [hs0, hs1, h1r]
          rw [hr_div] at hgeom
          calc ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * ∑ j ∈ range k, r ^ (j + 1)
              ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * (1 / (Real.sqrt (p : ℝ) - 1)) :=
                mul_le_mul_of_nonneg_left hgeom (sq_nonneg _)
            _ = ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 / (Real.sqrt (p : ℝ) - 1) := mul_one_div _ _
  refine hsum_le.trans ?_
  by_cases hp_eq2 : p = 2
  · subst hp_eq2; simp only [↓reduceIte]
    have hs2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have : ((2 : ℝ) / ((2 : ℝ) - 1)) ^ 2 / (Real.sqrt 2 - 1) ≤ 4 / ((7 / 5 : ℝ) - 1) := by
      have : ((2 : ℝ) / ((2 : ℝ) - 1)) ^ 2 = 4 := by norm_num
      rw [this]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  · by_cases hp_eq3 : p = 3
    · subst hp_eq3; simp only [hp_eq2, ↓reduceIte]
      have hs3 : (8 / 5 : ℝ) ≤ Real.sqrt 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 5)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have : ((3 : ℝ) / ((3 : ℝ) - 1)) ^ 2 / (Real.sqrt 3 - 1) ≤ (9 / 4 : ℝ) / ((8 / 5 : ℝ) - 1) := by
        have : ((3 : ℝ) / ((3 : ℝ) - 1)) ^ 2 = 9 / 4 := by norm_num
        rw [this]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith
    · by_cases hp_eq5 : p = 5
      · subst hp_eq5; simp only [hp_eq2, hp_eq3, ↓reduceIte]
        have hs5 : (2 : ℝ) ≤ Real.sqrt 5 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by norm_num)
        have : ((5 : ℝ) / ((5 : ℝ) - 1)) ^ 2 / (Real.sqrt 5 - 1) ≤ (25 / 16 : ℝ) / (2 - 1) := by
          have : ((5 : ℝ) / ((5 : ℝ) - 1)) ^ 2 = 25 / 16 := by norm_num
          rw [this]
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        linarith
      · simp only [hp_eq2, hp_eq3, hp_eq5, ↓reduceIte]
        have hp7_nat : 7 ≤ p := by
          by_contra hlt; push Not at hlt
          have h2 := hp.two_le
          interval_cases p
          · exact hp_eq2 rfl
          · exact hp_eq3 rfl
          · revert hp; decide
          · exact hp_eq5 rfl
          · revert hp; decide
        have hp7 : (7 : ℝ) ≤ p := by exact_mod_cast hp7_nat
        have hsp : (5 / 2 : ℝ) ≤ Real.sqrt (p : ℝ) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
          exact Real.sqrt_le_sqrt (by linarith)
        refine add_le_add_right ?_ 1
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        have hrat : ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 ≤ (7 / 6 : ℝ) ^ 2 := by
          have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have : (p : ℝ) / ((p : ℝ) - 1) ≤ 7 / 6 := by
            rw [div_le_div_iff₀ hpm1 (by norm_num)]; linarith
          exact pow_le_pow_left₀ (div_nonneg hp_pos.le hpm1.le) this 2
        have h1 : ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * Real.sqrt (p : ℝ) ≤
            (49 / 36 : ℝ) * Real.sqrt (p : ℝ) := by
          nlinarith [Real.sqrt_nonneg (p : ℝ)]
        linarith

/-- Divisor-totient moment bound $\sum_{h \mid N} \frac{h \sqrt{h}}{\varphi(h)^2} \le 165 \, \mathcal{B}^{(7)}_{1/2, 3}(N)$
for all $N \ge 1$ ($11 \cdot 5 \cdot 3 = 165$). -/
theorem sum_divisors_mul_sqrt_div_sq_totient_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ h ∈ N.divisors, ((h : ℝ) * Real.sqrt h) / ((h.totient : ℝ) ^ 2)) ≤
      165 * tailWeightHalf 3 N := by
  let g : ℕ → ℝ := fun p ↦
    if p = 2 then 11 else if p = 3 then 5 else if p = 5 then 3 else 1 + 3 / Real.sqrt (p : ℝ)
  let f : ℕ → ℝ := fun h ↦ ((h : ℝ) * Real.sqrt h) / ((h.totient : ℝ) ^ 2)
  have hf_mult : ∀ x y : ℕ, x.Coprime y → f (x * y) = f x * f y := fun x y hxy ↦ by
    dsimp [f]
    rw [Nat.totient_mul hxy, Nat.cast_mul, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg x), mul_pow]
    ring
  have hind : ∀ M : ℕ, M ≠ 0 → (∑ h ∈ M.divisors, f h) ≤ ∏ p ∈ M.primeFactors, g p := by
    intro M
    refine Nat.recOnPrimeCoprime (by intro h; exact absurd rfl h) ?_ ?_ M
    · intro p k hp _
      by_cases hk : k = 0
      · subst hk; simp [f]
      · have hpf : (p ^ k).primeFactors = {p} := by
          ext q; simp only [Nat.mem_primeFactors, mem_singleton]
          refine ⟨fun ⟨hq, hqd, _⟩ ↦ (hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqd) |>.symm,
            ?_⟩
          rintro rfl; exact ⟨hp, dvd_pow_self q hk, pow_ne_zero k hp.ne_zero⟩
        rw [hpf, Finset.prod_singleton]
        exact prime_pow_divisor_moment_le hp
    · intro a b ha1 hb1 hcop iha ihb _
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      rw [sum_divisors_mul_of_coprime ha0 hb0 hcop f hf_mult,
        hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]
      exact mul_le_mul (iha ha0) (ihb hb0)
        (Finset.sum_nonneg fun _ _ ↦ by dsimp [f]; positivity)
        (Finset.prod_nonneg fun p _ ↦ by
          dsimp [g]; split_ifs <;> positivity)
  refine (hind N (by omega)).trans ?_
  have hpart : N.primeFactors =
      N.primeFactors.filter (· < 7) ∪ tailPrimeFactors N := by
    ext p; simp only [tailPrimeFactors, mem_union, mem_filter]
    refine ⟨fun h ↦ by by_cases h7 : p < 7 <;> [exact Or.inl ⟨h, h7⟩; exact Or.inr ⟨h, by omega⟩],
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (N.primeFactors.filter (· < 7)) (tailPrimeFactors N) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (mem_filter.mp h1).2; have := (mem_tailPrimeFactors.mp h2).2.2.2; omega
  rw [hpart, Finset.prod_union hdisj]
  have htail : ∏ p ∈ tailPrimeFactors N, g p = tailWeightHalf 3 N := by
    unfold tailWeightHalf
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp7 := (mem_tailPrimeFactors.mp hp).2.2.2
    dsimp [g]
    have h2 : p ≠ 2 := by omega
    have h3 : p ≠ 3 := by omega
    have h5 : p ≠ 5 := by omega
    simp [h2, h3, h5]
  rw [htail]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hsub : N.primeFactors.filter (· < 7) ⊆ ({2, 3, 5} : Finset ℕ) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpf, hlt⟩
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hge2 := hpr.two_le
    interval_cases p
    · decide
    · decide
    · exfalso; revert hpr; decide
    · decide
    · exfalso; revert hpr; decide
  calc ∏ p ∈ N.primeFactors.filter (· < 7), g p
      ≤ ∏ p ∈ ({2, 3, 5} : Finset ℕ), g p := by
        refine prod_le_prod_of_subset_real hsub _ fun p hp ↦ ?_
        fin_cases hp <;> norm_num [g]
    _ = 165 := by norm_num [g]

/-! ### 3. Euler-product and harmonic GCD bounds over $7$-rough squarefree integers -/

private lemma sum_primes_ge7_inv_mul_pred_le (M : ℕ) :
    ∑ p ∈ (Finset.Icc 7 M).filter Nat.Prime, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ (1 / 8 : ℝ) := by
  let emb : ℕ ↪ ℕ := ⟨fun k ↦ 2 * k + 1, fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega⟩
  have hsub : (Finset.Icc 7 M).filter Nat.Prime ⊆ (Finset.Icc 3 M).map emb := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpI, hpr⟩
    rcases mem_Icc.mp hpI with ⟨hp7, hpM⟩
    rcases hpr.eq_two_or_odd with rfl | hodd
    · omega
    · rw [mem_map]
      refine ⟨(p - 1) / 2, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      change 2 * ((p - 1) / 2) + 1 = p; omega
  calc ∑ p ∈ (Finset.Icc 7 M).filter Nat.Prime, 1 / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ (Finset.Icc 3 M).map emb, 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ ?_
        rcases mem_map.mp hp with ⟨k, hk, rfl⟩
        have hk3 : 3 ≤ k := (mem_Icc.mp hk).1
        have hp7 : (7 : ℝ) ≤ (emb k : ℝ) := by
          change (7 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ)
          exact_mod_cast (by omega : 7 ≤ 2 * k + 1)
        exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
    _ = ∑ k ∈ Finset.Icc 3 M, 1 / (((2 * k + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) - 1)) := by
        rw [Finset.sum_map]; rfl
    _ ≤ (1 / 8 : ℝ) := by
        by_cases hM : M < 3
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
        · push Not at hM
          let L := M - 2
          have hI : Finset.Icc 3 M = (Finset.range L).map ⟨(· + 3), add_left_injective 3⟩ := by
            ext k; simp only [L, mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
            refine ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 3, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩
          rw [hI, Finset.sum_map]
          dsimp only [Function.Embedding.coeFn_mk]
          have htele : ∑ j ∈ range L,
              ((1 / 4 : ℝ) * (1 / (((j + 2 : ℕ) : ℝ)) - 1 / (((j + 3 : ℕ) : ℝ)))) =
              (1 / 4 : ℝ) * (1 / 2 - 1 / (((L + 2 : ℕ) : ℝ))) := by
            have h1 := Finset.sum_range_sub'
              (fun j : ℕ ↦ (1 / 4 : ℝ) * (1 / (((j + 2 : ℕ) : ℝ)))) L
            convert h1 using 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              have : ((j + 1 + 2 : ℕ) : ℝ) = ((j + 3 : ℕ) : ℝ) := by push_cast; ring
              rw [this]; ring
            · simp only [zero_add]; push_cast; ring
          calc ∑ j ∈ range L,
                1 / (((2 * (j + 3) + 1 : ℕ) : ℝ) * (((2 * (j + 3) + 1 : ℕ) : ℝ) - 1))
              ≤ ∑ j ∈ range L,
                  ((1 / 4 : ℝ) * (1 / (((j + 2 : ℕ) : ℝ)) - 1 / (((j + 3 : ℕ) : ℝ)))) :=
                Finset.sum_le_sum fun j _ ↦ by
                  set u : ℝ := ((j + 3 : ℕ) : ℝ)
                  have hu3 : 3 ≤ u := by
                    dsimp [u]; exact_mod_cast Nat.le_add_left 3 j
                  have hu_m1 : ((j + 2 : ℕ) : ℝ) = u - 1 := by dsimp [u]; push_cast; ring
                  have h2u : ((2 * (j + 3) + 1 : ℕ) : ℝ) = 2 * u + 1 := by dsimp [u]; push_cast; ring
                  rw [hu_m1, h2u]
                  have hr : (1 / 4 : ℝ) * (1 / (u - 1) - 1 / u) = 1 / (4 * (u - 1) * u) := by
                    field_simp [show u - 1 ≠ 0 by linarith, show u ≠ 0 by linarith]; ring
                  rw [hr, one_div_le_one_div (by nlinarith) (by nlinarith)]
                  nlinarith
            _ = (1 / 4 : ℝ) * (1 / 2 - 1 / (((L + 2 : ℕ) : ℝ))) := htele
            _ ≤ 1 / 8 := by
                have hpos : (0 : ℝ) ≤ 1 / (((L + 2 : ℕ) : ℝ)) := by positivity
                linarith

private lemma sum_primes_ge7_inv_sqrt_mul_pred_le (M : ℕ) :
    ∑ p ∈ (Finset.Icc 7 M).filter Nat.Prime,
      1 / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) ≤ (25 / 42 : ℝ) := by
  let emb : ℕ ↪ ℕ := ⟨fun m ↦ 2 * m + 1, fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega⟩
  have hsub : (Finset.Icc 7 M).filter Nat.Prime ⊆ (Finset.Icc 3 M).map emb := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpI, hpr⟩
    rcases mem_Icc.mp hpI with ⟨hp7, hpM⟩
    rcases hpr.eq_two_or_odd with rfl | hodd
    · omega
    · rw [mem_map]
      refine ⟨(p - 1) / 2, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      change 2 * ((p - 1) / 2) + 1 = p; omega
  have hsqrt2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_le_sqrt (by norm_num)
  calc ∑ p ∈ (Finset.Icc 7 M).filter Nat.Prime, 1 / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ (Finset.Icc 3 M).map emb, 1 / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ ?_
        rcases mem_map.mp hp with ⟨m, hm, rfl⟩
        have hp7 : (7 : ℝ) ≤ (emb m : ℝ) := by
          change (7 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ)
          exact_mod_cast (by have := (mem_Icc.mp hm).1; omega : 7 ≤ 2 * m + 1)
        exact div_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
    _ = ∑ m ∈ Finset.Icc 3 M,
          1 / (Real.sqrt ((2 * m + 1 : ℕ) : ℝ) * (((2 * m + 1 : ℕ) : ℝ) - 1)) := by
        rw [Finset.sum_map]; rfl
    _ ≤ (1 / (2 * Real.sqrt 2)) * ∑ m ∈ Finset.Icc 3 M, 1 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
        have h1 : Real.sqrt 2 * Real.sqrt (m : ℝ) ≤ Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by
          rw [← Real.sqrt_mul zero_le_two]
          exact Real.sqrt_le_sqrt (by push_cast; linarith)
        have h2 : (((2 * m + 1 : ℕ) : ℝ) - 1) = 2 * (m : ℝ) := by push_cast; ring
        rw [h2, show (1 / (2 * Real.sqrt 2)) * (1 / ((m : ℝ) * Real.sqrt (m : ℝ))) =
            1 / ((Real.sqrt 2 * Real.sqrt (m : ℝ)) * (2 * (m : ℝ))) by ring]
        have hm_pos : (0 : ℝ) < m := by linarith
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_right h1 (by positivity))
    _ ≤ (25 / 42 : ℝ) := by
        have hsum3 : ∑ m ∈ Finset.Icc 3 M, 1 / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ (5 / 3 : ℝ) := by
          by_cases hM : M < 2
          · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
          · push Not at hM
            have h2 := sum_Icc_two_inv_mul_sqrt_le M
            have hsplit : Finset.Icc 2 M = insert 2 (Finset.Icc 3 M) := by
              ext x; simp only [mem_Icc, mem_insert]; omega
            have hnot : (2 : ℕ) ∉ Finset.Icc 3 M := by simp
            rw [hsplit, Finset.sum_insert hnot] at h2
            have h2_eq : 1 / (((2 : ℕ) : ℝ) * Real.sqrt ((2 : ℕ) : ℝ)) = 1 / (2 * Real.sqrt 2) := by
              norm_num
            rw [h2_eq] at h2
            have hterm2 : (1 / 3 : ℝ) ≤ 1 / (2 * Real.sqrt 2) := by
              have hs2_le : Real.sqrt 2 ≤ 3 / 2 := by
                rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
                exact Real.sqrt_le_sqrt (by norm_num)
              have hs2_pos : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
              exact div_le_div_of_nonneg_left zero_le_one hs2_pos (by linarith)
            linarith
        have hinv : 1 / (2 * Real.sqrt 2) ≤ (5 / 14 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        calc (1 / (2 * Real.sqrt 2)) * ∑ m ∈ Finset.Icc 3 M, 1 / ((m : ℝ) * Real.sqrt (m : ℝ))
            ≤ (5 / 14 : ℝ) * (5 / 3 : ℝ) :=
              mul_le_mul hinv hsum3 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
          _ = 25 / 42 := by norm_num

/-- Finite $7$-rough squarefree sum $\sum_{m \le M} K^{\omega(m)} / (m \, \varphi(m))$ bounded via
its Euler product over primes $7 \le p \le M$. -/
theorem sum_tailSquarefree_div_totient_le {K : ℝ} (hK : 0 ≤ K) (M : ℕ) :
    (∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ ↦ Squarefree m ∧ ∀ p ∈ m.primeFactors, 7 ≤ p),
      K ^ m.primeFactors.card / ((m : ℝ) * (m.totient : ℝ))) ≤
      Real.exp (K / 8) := by
  classical
  let Pset := (Finset.Icc 7 M).filter Nat.Prime
  have hbij : (Finset.Icc 1 M).filter (fun m : ℕ ↦ Squarefree m ∧ ∀ p ∈ m.primeFactors, 7 ≤ p) ⊆
      Pset.powerset.image (fun S ↦ ∏ p ∈ S, p) := by
    intro m hm
    rcases mem_filter.mp hm with ⟨hmI, hsq, hp7⟩
    rcases mem_Icc.mp hmI with ⟨hm1, hmM⟩
    refine mem_image.mpr ⟨m.primeFactors, mem_powerset.mpr fun p hp ↦ ?_,
      Nat.prod_primeFactors_of_squarefree hsq⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp7 p hp,
      (Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hp)).trans hmM⟩,
      Nat.prime_of_mem_primeFactors hp⟩
  have hinj : Set.InjOn (fun S : Finset ℕ ↦ ∏ p ∈ S, p) ↑Pset.powerset := by
    intro S₁ hS₁ S₂ hS₂ heq
    have h1 : S₁ ⊆ Pset := mem_powerset.mp hS₁
    have h2 : S₂ ⊆ Pset := mem_powerset.mp hS₂
    have hpf : ∀ T ⊆ Pset, (∏ p ∈ T, p).primeFactors = T := fun T hT ↦ by
      ext p
      have hne0 : (∏ q ∈ T, q) ≠ 0 :=
        (Finset.prod_pos fun q hq ↦ (mem_filter.mp (hT hq)).2.pos).ne'
      simp only [Nat.mem_primeFactors, hne0, ne_eq, not_false_eq_true, and_true]
      refine ⟨fun ⟨hp, hd⟩ ↦ ?_, fun hpT ↦ ⟨(mem_filter.mp (hT hpT)).2,
        Finset.dvd_prod_of_mem id hpT⟩⟩
      rcases (hp.prime.dvd_finsetProd_iff id).mp hd with ⟨q, hqT, hpq⟩
      have hqp : p = q := ((mem_filter.mp (hT hqT)).2.dvd_iff_eq hp.ne_one).mp hpq |>.symm
      rwa [hqp]
    dsimp only at heq
    rw [← hpf S₁ h1, ← hpf S₂ h2, heq]
  calc ∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ ↦ Squarefree m ∧ ∀ p ∈ m.primeFactors, 7 ≤ p),
        K ^ m.primeFactors.card / ((m : ℝ) * (m.totient : ℝ))
      ≤ ∑ m ∈ Pset.powerset.image (fun S ↦ ∏ p ∈ S, p),
          K ^ m.primeFactors.card / ((m : ℝ) * (m.totient : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hbij fun _ _ _ ↦ by positivity
    _ = ∑ S ∈ Pset.powerset,
          ∏ p ∈ S, (K / ((p : ℝ) * ((p : ℝ) - 1))) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hSP : S ⊆ Pset := mem_powerset.mp hS
        have hpf : (∏ p ∈ S, p).primeFactors = S := by
          ext p
          have hne0 : (∏ q ∈ S, q) ≠ 0 :=
            (Finset.prod_pos fun q hq ↦ (mem_filter.mp (hSP hq)).2.pos).ne'
          simp only [Nat.mem_primeFactors, hne0, ne_eq, not_false_eq_true, and_true]
          refine ⟨fun ⟨hp, hd⟩ ↦ ?_, fun hpS ↦ ⟨(mem_filter.mp (hSP hpS)).2,
            Finset.dvd_prod_of_mem id hpS⟩⟩
          rcases (hp.prime.dvd_finsetProd_iff id).mp hd with ⟨q, hqS, hpq⟩
          have hqp : p = q := ((mem_filter.mp (hSP hqS)).2.dvd_iff_eq hp.ne_one).mp hpq |>.symm
          rwa [hqp]
        have htot : ((∏ p ∈ S, p).totient : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
          clear hS hpf
          induction S using Finset.cons_induction with
          | empty => simp
          | cons p T hpT ih =>
            have hp_pr : p.Prime := (mem_filter.mp (hSP (mem_cons_self p T))).2
            have hcop : p.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq ↦
              (Nat.coprime_primes hp_pr (mem_filter.mp (hSP (mem_cons_of_mem hq))).2).mpr
                fun heq ↦ hpT (heq ▸ hq)
            rw [Finset.prod_cons, Finset.prod_cons, Nat.totient_mul hcop, Nat.cast_mul,
              Nat.totient_prime hp_pr, Nat.cast_sub hp_pr.one_le, Nat.cast_one,
              ih fun q hq ↦ hSP (mem_cons_of_mem hq)]
        rw [hpf, htot, Nat.cast_prod, ← Finset.prod_mul_distrib,
          Finset.prod_div_distrib, Finset.prod_const]
    _ = ∏ p ∈ Pset, (1 + K / ((p : ℝ) * ((p : ℝ) - 1))) := (Finset.prod_one_add _).symm
    _ ≤ ∏ p ∈ Pset, Real.exp (K / ((p : ℝ) * ((p : ℝ) - 1))) :=
        Finset.prod_le_prod₀ (fun p hp ↦ by
          have hp_pr : p.Prime := (mem_filter.mp hp).2
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity)
          fun p _ ↦ by linarith [Real.add_one_le_exp (K / ((p : ℝ) * ((p : ℝ) - 1)))]
    _ = Real.exp (K * ∑ p ∈ Pset, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ Real.exp (K / 8) := Real.exp_le_exp.mpr <| by
        have h := mul_le_mul_of_nonneg_left (sum_primes_ge7_inv_mul_pred_le M) hK
        linarith

/-- Half-exponent $7$-rough squarefree sum $\sum_{m \le M} K^{\omega(m)} / (\sqrt{m} \, \varphi(m))$
bounded via `sum_Icc_two_inv_mul_sqrt_le`. -/
theorem sum_tailSquarefree_sqrt_div_totient_le {K : ℝ} (hK : 0 ≤ K) (M : ℕ) :
    (∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ ↦ Squarefree m ∧ ∀ p ∈ m.primeFactors, 7 ≤ p),
      K ^ m.primeFactors.card / (Real.sqrt (m : ℝ) * (m.totient : ℝ))) ≤
      Real.exp (25 * K / 42) := by
  classical
  let Pset := (Finset.Icc 7 M).filter Nat.Prime
  have hbij : (Finset.Icc 1 M).filter (fun m : ℕ ↦ Squarefree m ∧ ∀ p ∈ m.primeFactors, 7 ≤ p) ⊆
      Pset.powerset.image (fun S ↦ ∏ p ∈ S, p) := by
    intro m hm
    rcases mem_filter.mp hm with ⟨hmI, hsq, hp7⟩
    rcases mem_Icc.mp hmI with ⟨hm1, hmM⟩
    refine mem_image.mpr ⟨m.primeFactors, mem_powerset.mpr fun p hp ↦ ?_,
      Nat.prod_primeFactors_of_squarefree hsq⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp7 p hp,
      (Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hp)).trans hmM⟩,
      Nat.prime_of_mem_primeFactors hp⟩
  have hinj : Set.InjOn (fun S : Finset ℕ ↦ ∏ p ∈ S, p) ↑Pset.powerset := by
    intro S₁ hS₁ S₂ hS₂ heq
    have h1 : S₁ ⊆ Pset := mem_powerset.mp hS₁
    have h2 : S₂ ⊆ Pset := mem_powerset.mp hS₂
    have hpf : ∀ T ⊆ Pset, (∏ p ∈ T, p).primeFactors = T := fun T hT ↦ by
      ext p
      have hne0 : (∏ q ∈ T, q) ≠ 0 :=
        (Finset.prod_pos fun q hq ↦ (mem_filter.mp (hT hq)).2.pos).ne'
      simp only [Nat.mem_primeFactors, hne0, ne_eq, not_false_eq_true, and_true]
      refine ⟨fun ⟨hp, hd⟩ ↦ ?_, fun hpT ↦ ⟨(mem_filter.mp (hT hpT)).2,
        Finset.dvd_prod_of_mem id hpT⟩⟩
      rcases (hp.prime.dvd_finsetProd_iff id).mp hd with ⟨q, hqT, hpq⟩
      have hqp : p = q := ((mem_filter.mp (hT hqT)).2.dvd_iff_eq hp.ne_one).mp hpq |>.symm
      rwa [hqp]
    dsimp only at heq
    rw [← hpf S₁ h1, ← hpf S₂ h2, heq]
  calc ∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ ↦ Squarefree m ∧ ∀ p ∈ m.primeFactors, 7 ≤ p),
        K ^ m.primeFactors.card / (Real.sqrt (m : ℝ) * (m.totient : ℝ))
      ≤ ∑ m ∈ Pset.powerset.image (fun S ↦ ∏ p ∈ S, p),
          K ^ m.primeFactors.card / (Real.sqrt (m : ℝ) * (m.totient : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hbij fun _ _ _ ↦ by positivity
    _ = ∑ S ∈ Pset.powerset,
          ∏ p ∈ S, (K / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hSP : S ⊆ Pset := mem_powerset.mp hS
        have hpf : (∏ p ∈ S, p).primeFactors = S := by
          ext p
          have hne0 : (∏ q ∈ S, q) ≠ 0 :=
            (Finset.prod_pos fun q hq ↦ (mem_filter.mp (hSP hq)).2.pos).ne'
          simp only [Nat.mem_primeFactors, hne0, ne_eq, not_false_eq_true, and_true]
          refine ⟨fun ⟨hp, hd⟩ ↦ ?_, fun hpS ↦ ⟨(mem_filter.mp (hSP hpS)).2,
            Finset.dvd_prod_of_mem id hpS⟩⟩
          rcases (hp.prime.dvd_finsetProd_iff id).mp hd with ⟨q, hqS, hpq⟩
          have hqp : p = q := ((mem_filter.mp (hSP hqS)).2.dvd_iff_eq hp.ne_one).mp hpq |>.symm
          rwa [hqp]
        have htot : ((∏ p ∈ S, p).totient : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
          clear hS hpf
          induction S using Finset.cons_induction with
          | empty => simp
          | cons p T hpT ih =>
            have hp_pr : p.Prime := (mem_filter.mp (hSP (mem_cons_self p T))).2
            have hcop : p.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq ↦
              (Nat.coprime_primes hp_pr (mem_filter.mp (hSP (mem_cons_of_mem hq))).2).mpr
                fun heq ↦ hpT (heq ▸ hq)
            rw [Finset.prod_cons, Finset.prod_cons, Nat.totient_mul hcop, Nat.cast_mul,
              Nat.totient_prime hp_pr, Nat.cast_sub hp_pr.one_le, Nat.cast_one,
              ih fun q hq ↦ hSP (mem_cons_of_mem hq)]
        have hsqrt : Real.sqrt ((∏ p ∈ S, p : ℕ) : ℝ) = ∏ p ∈ S, Real.sqrt (p : ℝ) := by
          clear hS hSP hpf htot
          induction S using Finset.cons_induction with
          | empty => simp
          | cons p T _ ih =>
            rw [Finset.prod_cons, Finset.prod_cons, Nat.cast_mul,
              Real.sqrt_mul (Nat.cast_nonneg p), ih]
        rw [hpf, htot, hsqrt, ← Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const]
    _ = ∏ p ∈ Pset, (1 + K / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) := (Finset.prod_one_add _).symm
    _ ≤ ∏ p ∈ Pset, Real.exp (K / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) :=
        Finset.prod_le_prod₀ (fun p hp ↦ by
          have hp_pr : p.Prime := (mem_filter.mp hp).2
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity)
          fun p _ ↦ by linarith [Real.add_one_le_exp (K / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)))]
    _ = Real.exp (K * ∑ p ∈ Pset, 1 / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ Real.exp (25 * K / 42) := Real.exp_le_exp.mpr <| by
        have h := mul_le_mul_of_nonneg_left (sum_primes_ge7_inv_sqrt_mul_pred_le M) hK
        linarith

private lemma exp_22_div_8_le_16 : Real.exp (22 / 8 : ℝ) ≤ 16 := by
  have he : Real.exp 1 ≤ 272 / 100 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have h1 : Real.exp (22 / 8 : ℝ) ≤ Real.exp (11 / 4 : ℝ) :=
    Real.exp_le_exp.mpr (by norm_num)
  have hpow : (Real.exp (11 / 4 : ℝ)) ^ 4 = (Real.exp 1) ^ 11 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hle4 : (Real.exp (11 / 4 : ℝ)) ^ 4 ≤ (16 : ℝ) ^ 4 := by
    rw [hpow]
    exact (pow_le_pow_left₀ (Real.exp_nonneg 1) he 11).trans (by norm_num)
  by_contra hgt; push Not at hgt
  have : (16 : ℝ) ^ 4 < (Real.exp (11 / 4 : ℝ)) ^ 4 :=
    pow_lt_pow_left₀ (lt_of_lt_of_le hgt h1) (by norm_num) (by decide)
  linarith

private lemma exp_11_div_8_le_4 : Real.exp (11 / 8 : ℝ) ≤ 4 := by
  have he : Real.exp 1 ≤ 272 / 100 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hpow : (Real.exp (11 / 8 : ℝ)) ^ 8 = (Real.exp 1) ^ 11 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hle8 : (Real.exp (11 / 8 : ℝ)) ^ 8 ≤ (4 : ℝ) ^ 8 := by
    rw [hpow]
    exact (pow_le_pow_left₀ (Real.exp_nonneg 1) he 11).trans (by norm_num)
  by_contra hgt; push Not at hgt
  have : (4 : ℝ) ^ 8 < (Real.exp (11 / 8 : ℝ)) ^ 8 :=
    pow_lt_pow_left₀ hgt (by norm_num) (by decide)
  linarith

private lemma exp_150_div_42_le_40 : Real.exp (25 * 6 / 42 : ℝ) ≤ 40 := by
  have he : Real.exp 1 ≤ 272 / 100 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have h1 : Real.exp (25 * 6 / 42 : ℝ) ≤ Real.exp (25 / 7 : ℝ) :=
    Real.exp_le_exp.mpr (by norm_num)
  have hpow : (Real.exp (25 / 7 : ℝ)) ^ 7 = (Real.exp 1) ^ 25 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hle7 : (Real.exp (25 / 7 : ℝ)) ^ 7 ≤ (40 : ℝ) ^ 7 := by
    rw [hpow]
    exact (pow_le_pow_left₀ (Real.exp_nonneg 1) he 25).trans (by norm_num)
  by_contra hgt; push Not at hgt
  have : (40 : ℝ) ^ 7 < (Real.exp (25 / 7 : ℝ)) ^ 7 :=
    pow_lt_pow_left₀ (lt_of_lt_of_le hgt h1) (by norm_num) (by decide)
  linarith

theorem sum_tailSquarefree_22_le_16 (M : ℕ) :
    (∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ ↦ Squarefree m ∧ ∀ p ∈ m.primeFactors, 7 ≤ p),
      (22 : ℝ) ^ m.primeFactors.card / ((m : ℝ) * (m.totient : ℝ))) ≤ 16 :=
  (sum_tailSquarefree_div_totient_le (by norm_num) M).trans exp_22_div_8_le_16

theorem sum_tailSquarefree_11_le_4 (M : ℕ) :
    (∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ ↦ Squarefree m ∧ ∀ p ∈ m.primeFactors, 7 ≤ p),
      (11 : ℝ) ^ m.primeFactors.card / ((m : ℝ) * (m.totient : ℝ))) ≤ 4 :=
  (sum_tailSquarefree_div_totient_le (by norm_num) M).trans exp_11_div_8_le_4

theorem sum_tailSquarefree_half_6_le_40 (M : ℕ) :
    (∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ ↦ Squarefree m ∧ ∀ p ∈ m.primeFactors, 7 ≤ p),
      (6 : ℝ) ^ m.primeFactors.card / (Real.sqrt (m : ℝ) * (m.totient : ℝ))) ≤ 40 :=
  (sum_tailSquarefree_sqrt_div_totient_le (by norm_num) M).trans exp_150_div_42_le_40

/-! ### 4. Harmonic GCD averaging over $e, f \equiv 2 \pmod 4$ -/

private lemma sum_evenModFour_div_le {Z m : ℕ} (hZ : 1 ≤ Z) (hm1 : 1 ≤ m) (hm_odd : ¬ 2 ∣ m) :
    (∑ e ∈ (Finset.Icc 1 Z).filter (fun e ↦ e % 4 = 2 ∧ m ∣ e), 1 / (e : ℝ)) ≤
      (1 / (4 * (m : ℝ))) * (3 + Real.log (Z : ℝ)) := by
  let emb : ℕ ↪ ℕ := ⟨fun j ↦ 2 * m * (2 * j + 1), fun a b h ↦ by
    dsimp at h
    have : 2 * a + 1 = 2 * b + 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * m) h
    omega⟩
  have hsub : (Finset.Icc 1 Z).filter (fun e ↦ e % 4 = 2 ∧ m ∣ e) ⊆
      (Finset.Icc 0 Z).map emb := by
    intro e he
    rcases mem_filter.mp he with ⟨heI, hmod, hme⟩
    rcases mem_Icc.mp heI with ⟨_, heZ⟩
    have h2e : 2 ∣ e := ⟨2 * (e / 4) + 1, by omega⟩
    let u := e / 2
    have he_eq : e = 2 * u := by omega
    have hu_odd : u % 2 = 1 := by omega
    have hcop2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd
    have hmu : m ∣ u := hcop2m.symm.dvd_of_dvd_mul_left (he_eq ▸ hme)
    rcases hmu with ⟨v, huv⟩
    have he_mv : e = 2 * (m * v) := by rw [he_eq, huv]
    have hv_odd : v % 2 = 1 := by
      by_contra hve; have : 2 ∣ v := ⟨v / 2, by omega⟩
      rcases this with ⟨w, hw⟩
      have h2u : 2 ∣ u := ⟨m * w, by rw [huv, hw]; ring⟩
      rcases h2u with ⟨z, hz⟩; omega
    refine mem_map.mpr ⟨v / 2, mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, ?_⟩
    · have hm_pos : 1 ≤ m := hm1
      have : v ≤ m * v := Nat.le_mul_of_pos_left v hm_pos
      have : v / 2 ≤ e := by omega
      exact this.trans heZ
    · change 2 * m * (2 * (v / 2) + 1) = e
      have : 2 * (v / 2) + 1 = v := by omega
      rw [this, he_mv]; ring
  calc ∑ e ∈ (Finset.Icc 1 Z).filter (fun e ↦ e % 4 = 2 ∧ m ∣ e), (1 : ℝ) / (e : ℝ)
      ≤ ∑ e ∈ (Finset.Icc 0 Z).map emb, (1 : ℝ) / (e : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          div_nonneg zero_le_one (Nat.cast_nonneg _)
    _ = ∑ j ∈ Finset.Icc 0 Z, (1 : ℝ) / (((2 * m * (2 * j + 1) : ℕ) : ℝ)) := by
        rw [Finset.sum_map]; rfl
    _ ≤ (1 / (4 * (m : ℝ))) * (3 + Real.log (Z : ℝ)) := by
        have hsplit : Finset.Icc 0 Z = insert 0 (Finset.Icc 1 Z) := by
          ext j; simp only [mem_Icc, mem_insert]; omega
        have hnot : (0 : ℕ) ∉ Finset.Icc 1 Z := by simp
        rw [hsplit, Finset.sum_insert hnot]
        have hj0 : (1 : ℝ) / (((2 * m * (2 * 0 + 1) : ℕ) : ℝ)) = 2 / (4 * (m : ℝ)) := by
          have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
          push_cast; field_simp [hm0]; ring
        have hrest : ∑ j ∈ Finset.Icc 1 Z, 1 / (((2 * m * (2 * j + 1) : ℕ) : ℝ)) ≤
            (1 / (4 * (m : ℝ))) * ∑ j ∈ Finset.Icc 1 Z, (j : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
          have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
          rw [show (1 / (4 * (m : ℝ))) * (j : ℝ)⁻¹ = 1 / (4 * (m : ℝ) * (j : ℝ)) by
            rw [inv_eq_one_div]; ring]
          refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
          push_cast; nlinarith
        have hlog := mul_le_mul_of_nonneg_left (sum_inv_le_log Z hZ)
          (by positivity : (0 : ℝ) ≤ 1 / (4 * (m : ℝ)))
        rw [hj0]
        have hlin : 2 / (4 * (m : ℝ)) + (1 / (4 * (m : ℝ))) * (1 + Real.log (Z : ℝ)) =
            (1 / (4 * (m : ℝ))) * (3 + Real.log (Z : ℝ)) := by ring
        linarith

theorem sum_evenModFour_gcd_tailWeight1_le {Z : ℕ} (hZ : 1 ≤ Z)
    {E : Finset ℕ} (hE : E ⊆ (Finset.Icc 1 Z).filter (fun e ↦ e % 4 = 2)) :
    (∑ e ∈ E, ∑ f ∈ E, tailWeight1 11 (Nat.gcd e f) / ((e : ℝ) * (f : ℝ))) ≤
      (1 / 8 : ℝ) * (3 + Real.log (Z : ℝ)) ^ 2 := by
  classical
  let Mset := (Finset.Icc 1 Z).filter (fun m : ℕ ↦ Squarefree m ∧ ∀ p ∈ m.primeFactors, 7 ≤ p)
  have hexp : ∀ e ∈ E, ∀ f ∈ E,
      tailWeight1 11 (Nat.gcd e f) / ((e : ℝ) * (f : ℝ)) ≤
        ∑ m ∈ Mset,
          if m ∣ e ∧ m ∣ f then ((11 : ℝ) ^ m.primeFactors.card / (m : ℝ)) *
            ((1 / (e : ℝ)) * (1 / (f : ℝ))) else 0 := by
    intro e he f hf
    have he1 : 1 ≤ e := (mem_Icc.mp (mem_filter.mp (hE he)).1).1
    have heZ : e ≤ Z := (mem_Icc.mp (mem_filter.mp (hE he)).1).2
    have hg1 : 1 ≤ Nat.gcd e f := Nat.gcd_pos_of_pos_left f (by omega)
    rw [tailWeight1_eq_sum_divisors, Finset.sum_div]
    have hsub : (tailRadical (Nat.gcd e f)).divisors ⊆ Mset.filter (fun m ↦ m ∣ e ∧ m ∣ f) := by
      intro m hm
      rcases divisor_of_tailRadical_props hm with ⟨hm1, hmg, hsq, hp7⟩
      have hme : m ∣ e := hmg.trans (Nat.gcd_dvd_left e f)
      have hmf : m ∣ f := hmg.trans (Nat.gcd_dvd_right e f)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, (Nat.le_of_dvd he1 hme).trans heZ⟩,
        hsq, hp7⟩, hme, hmf⟩
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
    refine le_of_eq (Finset.sum_congr rfl fun m _ ↦ by ring)
  calc ∑ e ∈ E, ∑ f ∈ E, tailWeight1 11 (Nat.gcd e f) / ((e : ℝ) * (f : ℝ))
      ≤ ∑ e ∈ E, ∑ f ∈ E, ∑ m ∈ Mset,
          if m ∣ e ∧ m ∣ f then ((11 : ℝ) ^ m.primeFactors.card / (m : ℝ)) *
            ((1 / (e : ℝ)) * (1 / (f : ℝ))) else 0 :=
        Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun f hf ↦ hexp e he f hf
    _ = ∑ m ∈ Mset, ((11 : ℝ) ^ m.primeFactors.card / (m : ℝ)) *
          (∑ e ∈ E.filter (m ∣ ·), 1 / (e : ℝ)) ^ 2 := by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext f; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [sq, Finset.sum_filter, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases h1 : m ∣ e
        · by_cases h2 : m ∣ f
          · simp only [h1, h2, and_self, ↓reduceIte]; ring
          · simp [h1, h2]
        · simp [h1]
    _ ≤ ∑ m ∈ Mset, ((11 : ℝ) ^ m.primeFactors.card / (m : ℝ)) *
          ((1 / (4 * (m : ℝ))) * (3 + Real.log (Z : ℝ))) ^ 2 := by
        refine Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases mem_filter.mp hm with ⟨hmI, _, hp7⟩
        have hm1 : 1 ≤ m := (mem_Icc.mp hmI).1
        have hm_odd : ¬ 2 ∣ m := fun h2 ↦ by
          have : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, by omega⟩
          have := hp7 2 this; omega
        have hle : (∑ e ∈ E.filter (m ∣ ·), 1 / (e : ℝ)) ≤
            ∑ e ∈ (Finset.Icc 1 Z).filter (fun e ↦ e % 4 = 2 ∧ m ∣ e), 1 / (e : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun e he ↦ by
              rcases mem_filter.mp he with ⟨heE, hme⟩
              rcases mem_filter.mp (hE heE) with ⟨heI, hmod⟩
              exact mem_filter.mpr ⟨heI, hmod, hme⟩)
            (fun _ _ _ ↦ by positivity)
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (hle.trans (sum_evenModFour_div_le hZ hm1 hm_odd)) 2
    _ ≤ (1 / 8 : ℝ) * (3 + Real.log (Z : ℝ)) ^ 2 := by
        have hfac : ∑ m ∈ Mset, ((11 : ℝ) ^ m.primeFactors.card / (m : ℝ)) *
            ((1 / (4 * (m : ℝ))) * (3 + Real.log (Z : ℝ))) ^ 2 =
            ((1 / 16 : ℝ) * (3 + Real.log (Z : ℝ)) ^ 2) *
              ∑ m ∈ Mset, (11 : ℝ) ^ m.primeFactors.card / ((m : ℝ) ^ 3) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
        rw [hfac]
        suffices hsum : (∑ m ∈ Mset, (11 : ℝ) ^ m.primeFactors.card / ((m : ℝ) ^ 3)) ≤ 2 by
          nlinarith [sq_nonneg (3 + Real.log (Z : ℝ))]
        have h1_mem : (1 : ℕ) ∈ Mset :=
          mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hZ⟩, squarefree_one, by simp⟩
        rw [← Finset.add_sum_erase Mset _ h1_mem]
        have hterm1 : (11 : ℝ) ^ (1 : ℕ).primeFactors.card / ((1 : ℕ) : ℝ) ^ 3 = 1 := by simp
        rw [hterm1]
        have herase : (∑ m ∈ Mset.erase 1, (11 : ℝ) ^ m.primeFactors.card / ((m : ℝ) ^ 3)) ≤
            (1 / 7 : ℝ) * ∑ m ∈ Mset, (11 : ℝ) ^ m.primeFactors.card / ((m : ℝ) * (m.totient : ℝ)) := by
          calc ∑ m ∈ Mset.erase 1, (11 : ℝ) ^ m.primeFactors.card / ((m : ℝ) ^ 3)
              ≤ ∑ m ∈ Mset.erase 1,
                  (1 / 7 : ℝ) * ((11 : ℝ) ^ m.primeFactors.card / ((m : ℝ) * (m.totient : ℝ))) :=
                Finset.sum_le_sum fun m hm ↦ by
                  rcases mem_erase.mp hm with ⟨hm_ne1, hmM⟩
                  rcases mem_filter.mp hmM with ⟨hmI, _, hp7⟩
                  have hm1 : 1 ≤ m := (mem_Icc.mp hmI).1
                  obtain ⟨p, hpr, hpm⟩ := Nat.exists_prime_and_dvd hm_ne1
                  have hp_ge7 : 7 ≤ p := hp7 p (Nat.mem_primeFactors.mpr ⟨hpr, hpm, by omega⟩)
                  have hm_ge7 : (7 : ℝ) ≤ m := by
                    exact_mod_cast hp_ge7.trans (Nat.le_of_dvd hm1 hpm)
                  have htot_le : (m.totient : ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
                  have htot_pos : (0 : ℝ) < m.totient :=
                    by exact_mod_cast Nat.totient_pos.mpr hm1
                  rw [show (1 / 7 : ℝ) * ((11 : ℝ) ^ m.primeFactors.card / ((m : ℝ) * (m.totient : ℝ))) =
                      (11 : ℝ) ^ m.primeFactors.card / (7 * (m : ℝ) * (m.totient : ℝ)) by ring]
                  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
                  calc 7 * (m : ℝ) * (m.totient : ℝ) ≤ (m : ℝ) * (m : ℝ) * (m : ℝ) := by
                        nlinarith
                    _ = (m : ℝ) ^ 3 := by ring
            _ ≤ ∑ m ∈ Mset,
                  (1 / 7 : ℝ) * ((11 : ℝ) ^ m.primeFactors.card / ((m : ℝ) * (m.totient : ℝ))) :=
                Finset.sum_le_sum_of_subset_of_nonneg (erase_subset 1 Mset) fun _ _ _ ↦ by positivity
            _ = (1 / 7 : ℝ) * ∑ m ∈ Mset, (11 : ℝ) ^ m.primeFactors.card / ((m : ℝ) * (m.totient : ℝ)) := by
                rw [← Finset.mul_sum]
        linarith [sum_tailSquarefree_11_le_4 Z]

theorem sum_evenModFour_gcd_tailWeightHalf_le {Z : ℕ} (hZ : 1 ≤ Z)
    {E : Finset ℕ} (hE : E ⊆ (Finset.Icc 1 Z).filter (fun e ↦ e % 4 = 2)) :
    (∑ e ∈ E, ∑ f ∈ E, tailWeightHalf 3 (Nat.gcd e f) / ((e : ℝ) * (f : ℝ))) ≤
      (1 / 4 : ℝ) * (3 + Real.log (Z : ℝ)) ^ 2 := by
  classical
  let Mset := (Finset.Icc 1 Z).filter (fun m : ℕ ↦ Squarefree m ∧ ∀ p ∈ m.primeFactors, 7 ≤ p)
  have hexp : ∀ e ∈ E, ∀ f ∈ E,
      tailWeightHalf 3 (Nat.gcd e f) / ((e : ℝ) * (f : ℝ)) ≤
        ∑ m ∈ Mset,
          if m ∣ e ∧ m ∣ f then ((3 : ℝ) ^ m.primeFactors.card / Real.sqrt (m : ℝ)) *
            ((1 / (e : ℝ)) * (1 / (f : ℝ))) else 0 := by
    intro e he f hf
    have he1 : 1 ≤ e := (mem_Icc.mp (mem_filter.mp (hE he)).1).1
    have heZ : e ≤ Z := (mem_Icc.mp (mem_filter.mp (hE he)).1).2
    rw [tailWeightHalf_eq_sum_divisors, Finset.sum_div]
    have hsub : (tailRadical (Nat.gcd e f)).divisors ⊆ Mset.filter (fun m ↦ m ∣ e ∧ m ∣ f) := by
      intro m hm
      rcases divisor_of_tailRadical_props hm with ⟨hm1, hmg, hsq, hp7⟩
      have hme : m ∣ e := hmg.trans (Nat.gcd_dvd_left e f)
      have hmf : m ∣ f := hmg.trans (Nat.gcd_dvd_right e f)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, (Nat.le_of_dvd he1 hme).trans heZ⟩,
        hsq, hp7⟩, hme, hmf⟩
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
    exact le_of_eq (Finset.sum_congr rfl fun m _ ↦ by ring)
  calc ∑ e ∈ E, ∑ f ∈ E, tailWeightHalf 3 (Nat.gcd e f) / ((e : ℝ) * (f : ℝ))
      ≤ ∑ e ∈ E, ∑ f ∈ E, ∑ m ∈ Mset,
          if m ∣ e ∧ m ∣ f then ((3 : ℝ) ^ m.primeFactors.card / Real.sqrt (m : ℝ)) *
            ((1 / (e : ℝ)) * (1 / (f : ℝ))) else 0 :=
        Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun f hf ↦ hexp e he f hf
    _ = ∑ m ∈ Mset, ((3 : ℝ) ^ m.primeFactors.card / Real.sqrt (m : ℝ)) *
          (∑ e ∈ E.filter (m ∣ ·), 1 / (e : ℝ)) ^ 2 := by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext f; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [sq, Finset.sum_filter, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases h1 : m ∣ e
        · by_cases h2 : m ∣ f
          · simp only [h1, h2, and_self, ↓reduceIte]; ring
          · simp [h1, h2]
        · simp [h1]
    _ ≤ ∑ m ∈ Mset, ((3 : ℝ) ^ m.primeFactors.card / Real.sqrt (m : ℝ)) *
          ((1 / (4 * (m : ℝ))) * (3 + Real.log (Z : ℝ))) ^ 2 := by
        refine Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases mem_filter.mp hm with ⟨hmI, _, hp7⟩
        have hm1 : 1 ≤ m := (mem_Icc.mp hmI).1
        have hm_odd : ¬ 2 ∣ m := fun h2 ↦ by
          have : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, by omega⟩
          have := hp7 2 this; omega
        have hle : (∑ e ∈ E.filter (m ∣ ·), 1 / (e : ℝ)) ≤
            ∑ e ∈ (Finset.Icc 1 Z).filter (fun e ↦ e % 4 = 2 ∧ m ∣ e), 1 / (e : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun e he ↦ by
              rcases mem_filter.mp he with ⟨heE, hme⟩
              rcases mem_filter.mp (hE heE) with ⟨heI, hmod⟩
              exact mem_filter.mpr ⟨heI, hmod, hme⟩)
            (fun _ _ _ ↦ by positivity)
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (hle.trans (sum_evenModFour_div_le hZ hm1 hm_odd)) 2
    _ ≤ (1 / 4 : ℝ) * (3 + Real.log (Z : ℝ)) ^ 2 := by
        have hfac : ∑ m ∈ Mset, ((3 : ℝ) ^ m.primeFactors.card / Real.sqrt (m : ℝ)) *
            ((1 / (4 * (m : ℝ))) * (3 + Real.log (Z : ℝ))) ^ 2 =
            ((1 / 16 : ℝ) * (3 + Real.log (Z : ℝ)) ^ 2) *
              ∑ m ∈ Mset, (3 : ℝ) ^ m.primeFactors.card / ((m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
        rw [hfac]
        suffices hsum : (∑ m ∈ Mset,
            (3 : ℝ) ^ m.primeFactors.card / ((m : ℝ) ^ 2 * Real.sqrt (m : ℝ))) ≤ 4 by
          nlinarith [sq_nonneg (3 + Real.log (Z : ℝ))]
        have h1_mem : (1 : ℕ) ∈ Mset :=
          mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hZ⟩, squarefree_one, by simp⟩
        rw [← Finset.add_sum_erase Mset _ h1_mem]
        have hterm1 : (3 : ℝ) ^ (1 : ℕ).primeFactors.card /
            (((1 : ℕ) : ℝ) ^ 2 * Real.sqrt ((1 : ℕ) : ℝ)) = 1 := by simp
        rw [hterm1]
        have herase : (∑ m ∈ Mset.erase 1,
            (3 : ℝ) ^ m.primeFactors.card / ((m : ℝ) ^ 2 * Real.sqrt (m : ℝ))) ≤
            (1 / 14 : ℝ) * ∑ m ∈ Mset,
              (6 : ℝ) ^ m.primeFactors.card / (Real.sqrt (m : ℝ) * (m.totient : ℝ)) := by
          calc ∑ m ∈ Mset.erase 1,
                (3 : ℝ) ^ m.primeFactors.card / ((m : ℝ) ^ 2 * Real.sqrt (m : ℝ))
              ≤ ∑ m ∈ Mset.erase 1,
                  (1 / 14 : ℝ) * ((6 : ℝ) ^ m.primeFactors.card /
                    (Real.sqrt (m : ℝ) * (m.totient : ℝ))) :=
                Finset.sum_le_sum fun m hm ↦ by
                  rcases mem_erase.mp hm with ⟨hm_ne1, hmM⟩
                  rcases mem_filter.mp hmM with ⟨hmI, _, hp7⟩
                  have hm1 : 1 ≤ m := (mem_Icc.mp hmI).1
                  obtain ⟨p, hpr, hpm⟩ := Nat.exists_prime_and_dvd hm_ne1
                  have hp_mem : p ∈ m.primeFactors :=
                    Nat.mem_primeFactors.mpr ⟨hpr, hpm, by omega⟩
                  have homega1 : 1 ≤ m.primeFactors.card :=
                    Finset.card_pos.mpr ⟨p, hp_mem⟩
                  have hm_ge7 : (7 : ℝ) ≤ m := by
                    exact_mod_cast (hp7 p hp_mem).trans (Nat.le_of_dvd hm1 hpm)
                  have htot_le : (m.totient : ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
                  have htot_pos : (0 : ℝ) < m.totient :=
                    by exact_mod_cast Nat.totient_pos.mpr hm1
                  have hpow2 : 2 * (3 : ℝ) ^ m.primeFactors.card ≤ (6 : ℝ) ^ m.primeFactors.card := by
                    rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    simpa using pow_le_pow_right₀ one_le_two homega1
                  have h1 : (3 : ℝ) ^ m.primeFactors.card / ((m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) ≤
                      ((1 / 2 : ℝ) * (6 : ℝ) ^ m.primeFactors.card) /
                        (7 * Real.sqrt (m : ℝ) * (m.totient : ℝ)) := by
                    refine div_le_div₀ (by positivity) (by linarith) (by positivity) ?_
                    have hsq : 7 * (m.totient : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
                    nlinarith [Real.sqrt_nonneg (m : ℝ)]
                  have hrew : (1 / 14 : ℝ) * ((6 : ℝ) ^ m.primeFactors.card /
                      (Real.sqrt (m : ℝ) * (m.totient : ℝ))) =
                      ((1 / 2 : ℝ) * (6 : ℝ) ^ m.primeFactors.card) /
                        (7 * Real.sqrt (m : ℝ) * (m.totient : ℝ)) := by ring
                  rw [hrew]; exact h1
            _ ≤ ∑ m ∈ Mset,
                  (1 / 14 : ℝ) * ((6 : ℝ) ^ m.primeFactors.card /
                    (Real.sqrt (m : ℝ) * (m.totient : ℝ))) :=
                Finset.sum_le_sum_of_subset_of_nonneg (erase_subset 1 Mset) fun _ _ _ ↦ by positivity
            _ = (1 / 14 : ℝ) * ∑ m ∈ Mset,
                  (6 : ℝ) ^ m.primeFactors.card / (Real.sqrt (m : ℝ) * (m.totient : ℝ)) := by
                rw [← Finset.mul_sum]
        linarith [sum_tailSquarefree_half_6_le_40 Z]

end TruthMines.Results.ErdosPrimePowerCofactorValues
