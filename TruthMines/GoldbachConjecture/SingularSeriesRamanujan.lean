/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import TruthMines.GoldbachConjecture.Foundations

/-!
# Ramanujan Sums and the Truncated Hardy–Littlewood Binary Goldbach Singular Series

Develops the finite-scale major-arc singular-series factor governing binary Goldbach representations
across arbitrary squarefree moduli $Q_0$:

1. **Real Ramanujan Sums (`ramanujanSum`)**:
   * Prime evaluation (`ramanujanSum_prime`): $c_p(n) = p - 1$ if $p \mid n$, and $-1$ otherwise.
   * Reduced-sine cancellation (`sum_coprime_sin_eq_zero`) and exact CRT multiplicativity
     (`ramanujanSum_mul_of_coprime`): $c_{q_1 q_2}(n) = c_{q_1}(n) \, c_{q_2}(n)$ for coprime
     $q_1, q_2$.
2. **Truncated Hardy–Littlewood Binary Goldbach Singular Series (`truncatedSingularSeries`)**:
   * Finite Euler-product identity (`truncatedSingularSeries_eq_euler_prod`): for $Q_0 \neq 0$,
     $$\mathfrak{S}_{Q_0}(N) = \sum_{\substack{q \mid Q_0 \\ \operatorname{Squarefree} q}}
       \frac{c_q(N)}{\varphi(q)^2}
       = \prod_{p \in Q_0.\text{primeFactors}} \left(1 + \frac{c_p(N)}{(p - 1)^2}\right).$$
   * Uniform unconditional positivity bound (`five_fourths_le_truncatedSingularSeries_two_mul`):
     for every nonzero even modulus $Q_0$ ($2 \mid Q_0$) and every $m \in \mathbb{N}$,
     $$\frac{5}{4} \le \mathfrak{S}_{Q_0}(2m).$$
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset
open scoped BigOperators

/-! ## 1. Real Ramanujan Sums: Prime Values, Sine Cancellation, and Multiplicativity -/

/-- Real Ramanujan sum `c_q(n) = ∑_{0 ≤ a < q, gcd(q, a) = 1} cos(2π a n / q)`. -/
def ramanujanSum (q n : ℕ) : ℝ :=
  ∑ a ∈ (range q).filter q.Coprime,
    Real.cos (2 * Real.pi * (a : ℝ) * (n : ℝ) / (q : ℝ))

theorem ramanujanSum_one (n : ℕ) : ramanujanSum 1 n = 1 := by
  unfold ramanujanSum
  have hf : (range 1).filter (Nat.Coprime 1) = {0} := by decide
  rw [hf, sum_singleton]
  simp

/-- At any prime modulus `p`, Ramanujan's sum evaluates to `p - 1` when `p ∣ n` and `-1` when
`¬ (p ∣ n)`. -/
theorem ramanujanSum_prime {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    ramanujanSum p n = if p ∣ n then ((p - 1 : ℕ) : ℝ) else -1 := by
  unfold ramanujanSum
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hfilter : (range p).filter p.Coprime = (range p).erase 0 := by
    ext a
    simp only [mem_filter, mem_range, mem_erase]
    constructor
    · rintro ⟨hlt, hcop⟩
      refine ⟨?_, hlt⟩
      intro ha0
      subst ha0
      rw [Nat.coprime_zero_right] at hcop
      exact hp.ne_one hcop
    · rintro ⟨hne0, hlt⟩
      exact ⟨hlt, hp.coprime_iff_not_dvd.mpr fun hdvd =>
        not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hdvd) hlt⟩
  rw [hfilter]
  have h0_mem : (0 : ℕ) ∈ range p := mem_range.mpr hp.pos
  have hadd0 : (∑ a ∈ (range p).erase 0, Real.cos (2 * Real.pi * (a : ℝ) * (n : ℝ) / (p : ℝ))) + 1 =
      ∑ a ∈ range p, Real.cos (2 * Real.pi * (a : ℝ) * ((n % p : ℕ) : ℝ) / (p : ℝ)) := by
    have hins := sum_erase_add (range p)
      (fun a : ℕ => Real.cos (2 * Real.pi * (a : ℝ) * (n : ℝ) / (p : ℝ))) h0_mem
    have hf0 : Real.cos (2 * Real.pi * ((0 : ℕ) : ℝ) * (n : ℝ) / (p : ℝ)) = 1 := by simp
    rw [hf0] at hins
    rw [hins]
    refine sum_congr rfl fun a _ => ?_
    set q_div : ℕ := n / p
    set r_mod : ℕ := n % p
    have hdiv : (n : ℝ) = (p : ℝ) * (q_div : ℝ) + (r_mod : ℝ) := by
      dsimp [q_div, r_mod]
      exact_mod_cast (Nat.div_add_mod n p).symm
    let m_int : ℤ := ((a * q_div : ℕ) : ℤ)
    have hmod : 2 * Real.pi * (a : ℝ) * (n : ℝ) / (p : ℝ) =
        2 * Real.pi * (a : ℝ) * (r_mod : ℝ) / (p : ℝ) + (m_int : ℝ) * (2 * Real.pi) := by
      dsimp [m_int]
      rw [hdiv]
      push_cast
      field_simp [hpR]
      ring
    rw [hmod, Real.cos_add_int_mul_two_pi]
  set k : ℤ := ((n % p : ℕ) : ℤ)
  have hk_abs : |k| < (p : ℤ) := by
    dsimp [k]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.mod_lt n hp.pos
  have horth := sum_range_cos_two_pi_mul_div hp.pos hk_abs
  have hk_cast : (k : ℝ) = ((n % p : ℕ) : ℝ) := by dsimp [k]; norm_cast
  rw [hk_cast] at horth
  by_cases hdvd : p ∣ n
  · simp only [hdvd, ↓reduceIte]
    have hmod0 : n % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hk0 : k = 0 := by dsimp [k]; omega
    simp only [hk0, ↓reduceIte] at horth
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    linarith [hadd0, horth, hp1]
  · simp only [hdvd, ↓reduceIte]
    have hmod_ne : n % p ≠ 0 := fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
    have hk0 : k ≠ 0 := by
      dsimp [k]
      exact_mod_cast hmod_ne
    simp only [hk0, ↓reduceIte] at horth
    linarith [hadd0, horth]

/-- The reduced-residue sine sum `∑_{gcd(q, a) = 1} sin(2π a n / q)` vanishes identically by the
involution `a ↦ q - a`. -/
theorem sum_coprime_sin_eq_zero (q n : ℕ) :
    ∑ a ∈ (range q).filter q.Coprime,
      Real.sin (2 * Real.pi * (a : ℝ) * (n : ℝ) / (q : ℝ)) = 0 := by
  by_cases hq1 : q ≤ 1
  · interval_cases q
    · simp
    · have hf : (range 1).filter (Nat.Coprime 1) = {0} := by decide
      rw [hf, sum_singleton]; simp
  · have hq2 : 2 ≤ q := by omega
    have hqR : (q : ℝ) ≠ 0 := by positivity
    let S := (range q).filter q.Coprime
    let f : ℕ → ℝ := fun a => Real.sin (2 * Real.pi * (a : ℝ) * (n : ℝ) / (q : ℝ))
    have hrev : ∑ a ∈ S, f a = ∑ a ∈ S, (-f a) := by
      refine sum_bij (fun a _ => q - a) ?_ ?_ ?_ ?_
      · intro a ha
        rcases mem_filter.mp ha with ⟨ha_lt, hcop⟩
        rw [mem_range] at ha_lt
        have ha_pos : 0 < a := by
          by_contra h0
          have ha0 : a = 0 := by omega
          subst ha0
          rw [Nat.coprime_zero_right] at hcop
          omega
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
        exact (Nat.coprime_self_sub_right (by omega : a ≤ q)).mpr hcop
      · intro a1 ha1 a2 ha2 heq
        have h1 : a1 < q := mem_range.mp (mem_filter.mp ha1).1
        have h2 : a2 < q := mem_range.mp (mem_filter.mp ha2).1
        omega
      · intro b hb
        rcases mem_filter.mp hb with ⟨hb_lt, hcop⟩
        rw [mem_range] at hb_lt
        have hb_pos : 0 < b := by
          by_contra h0
          have hb0 : b = 0 := by omega
          subst hb0
          rw [Nat.coprime_zero_right] at hcop
          omega
        refine ⟨q - b, mem_filter.mpr ⟨mem_range.mpr (by omega),
          (Nat.coprime_self_sub_right (by omega : b ≤ q)).mpr hcop⟩, by omega⟩
      · intro a ha
        have ha_lt : a < q := mem_range.mp (mem_filter.mp ha).1
        dsimp [f]
        have hang : 2 * Real.pi * ((q - a : ℕ) : ℝ) * (n : ℝ) / (q : ℝ) =
            -(2 * Real.pi * (a : ℝ) * (n : ℝ) / (q : ℝ)) + ((n : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [Nat.cast_sub (by omega : a ≤ q)]
          push_cast
          field_simp [hqR]
          ring
        have hfa : Real.sin (2 * Real.pi * ((q - a : ℕ) : ℝ) * (n : ℝ) / (q : ℝ)) =
            -Real.sin (2 * Real.pi * (a : ℝ) * (n : ℝ) / (q : ℝ)) := by
          rw [hang, Real.sin_add_int_mul_two_pi, Real.sin_neg]
        linarith [hfa]
    rw [sum_neg_distrib] at hrev
    linarith

/-- **Multiplicativity of Ramanujan's Sum**: for coprime `q₁, q₂`,
`ramanujanSum (q₁ * q₂) n = ramanujanSum q₁ n * ramanujanSum q₂ n`. -/
theorem ramanujanSum_mul_of_coprime {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (n : ℕ) :
    ramanujanSum (q₁ * q₂) n = ramanujanSum q₁ n * ramanujanSum q₂ n := by
  by_cases hq10 : q₁ = 0
  · subst hq10; unfold ramanujanSum; simp
  by_cases hq20 : q₂ = 0
  · subst hq20; unfold ramanujanSum; simp
  by_cases hq11 : q₁ = 1
  · subst hq11; rw [one_mul, ramanujanSum_one, one_mul]
  by_cases hq21 : q₂ = 1
  · subst hq21; rw [mul_one, ramanujanSum_one, mul_one]
  have hq1_pos : 0 < q₁ := Nat.pos_of_ne_zero hq10
  have hq2_pos : 0 < q₂ := Nat.pos_of_ne_zero hq20
  have hprod_pos : 0 < q₁ * q₂ := Nat.mul_pos hq1_pos hq2_pos
  have hq1R : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq10
  have hq2R : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq20
  let S1 := (range q₁).filter q₁.Coprime
  let S2 := (range q₂).filter q₂.Coprime
  let S12 := (range (q₁ * q₂)).filter (q₁ * q₂).Coprime
  let crt : ℕ × ℕ → ℕ := fun p => (p.1 * q₂ + p.2 * q₁) % (q₁ * q₂)
  have hcop_mod : ∀ m x : ℕ, Nat.Coprime m (x % m) ↔ Nat.Coprime m x := by
    intro m x
    simp only [Nat.Coprime]
    rw [Nat.gcd_comm m (x % m), ← Nat.gcd_rec m x]
  have hcrt_maps : ∀ p ∈ S1 ×ˢ S2, crt p ∈ S12 := by
    intro p hp
    rcases mem_product.mp hp with ⟨hp1, hp2⟩
    rcases mem_filter.mp hp1 with ⟨_, hc1⟩
    rcases mem_filter.mp hp2 with ⟨_, hc2⟩
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hprod_pos), ?_⟩
    rw [hcop_mod]
    refine Nat.Coprime.mul_left ?_ ?_
    · have hmod1 : (p.1 * q₂ + p.2 * q₁) % q₁ = (p.1 * q₂) % q₁ := by
        rw [Nat.add_mul_mod_self_right]
      rw [← hcop_mod q₁, hmod1, hcop_mod q₁]
      exact Nat.Coprime.mul_right hc1 hcop
    · have hmod2 : (p.1 * q₂ + p.2 * q₁) % q₂ = (p.2 * q₁) % q₂ := by
        rw [add_comm, Nat.add_mul_mod_self_right]
      rw [← hcop_mod q₂, hmod2, hcop_mod q₂]
      exact Nat.Coprime.mul_right hc2 hcop.symm
  have hcrt_inj : Set.InjOn crt ↑(S1 ×ˢ S2) := by
    intro a ha b hb heq
    rcases mem_product.mp ha with ⟨ha1, ha2⟩
    rcases mem_product.mp hb with ⟨hb1, hb2⟩
    have ha1_lt : a.1 < q₁ := mem_range.mp (mem_filter.mp ha1).1
    have ha2_lt : a.2 < q₂ := mem_range.mp (mem_filter.mp ha2).1
    have hb1_lt : b.1 < q₁ := mem_range.mp (mem_filter.mp hb1).1
    have hb2_lt : b.2 < q₂ := mem_range.mp (mem_filter.mp hb2).1
    have hm_eq : (a.1 * q₂ + a.2 * q₁) ≡ (b.1 * q₂ + b.2 * q₁) [MOD q₁ * q₂] := heq
    have hm1 : (a.1 * q₂ + a.2 * q₁) ≡ (b.1 * q₂ + b.2 * q₁) [MOD q₁] :=
      hm_eq.of_dvd (dvd_mul_right q₁ q₂)
    have hm1' : a.1 * q₂ ≡ b.1 * q₂ [MOD q₁] := by
      simpa [Nat.ModEq, Nat.add_mul_mod_self_right] using hm1
    have heq1 : a.1 = b.1 :=
      Nat.ModEq.eq_of_lt_of_lt (hm1'.cancel_right_of_coprime hcop) ha1_lt hb1_lt
    have hm2 : (a.1 * q₂ + a.2 * q₁) ≡ (b.1 * q₂ + b.2 * q₁) [MOD q₂] :=
      hm_eq.of_dvd (dvd_mul_left q₂ q₁)
    have hm2' : a.2 * q₁ ≡ b.2 * q₁ [MOD q₂] := by
      change (a.2 * q₁) % q₂ = (b.2 * q₁) % q₂
      have h1 : (a.1 * q₂ + a.2 * q₁) % q₂ = (a.2 * q₁) % q₂ := by
        rw [add_comm, Nat.add_mul_mod_self_right]
      have h2 : (b.1 * q₂ + b.2 * q₁) % q₂ = (b.2 * q₁) % q₂ := by
        rw [add_comm, Nat.add_mul_mod_self_right]
      exact h1.symm.trans (hm2.trans h2)
    have heq2 : a.2 = b.2 :=
      Nat.ModEq.eq_of_lt_of_lt (hm2'.cancel_right_of_coprime hcop.symm) ha2_lt hb2_lt
    exact Prod.ext heq1 heq2
  have himg_eq : (S1 ×ˢ S2).image crt = S12 := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr hcrt_maps) ?_
    rw [card_image_of_injOn hcrt_inj, card_product]
    dsimp [S1, S2, S12]
    rw [← Nat.totient_eq_card_coprime q₁, ← Nat.totient_eq_card_coprime q₂,
      ← Nat.totient_eq_card_coprime (q₁ * q₂), Nat.totient_mul hcop]
  have hsum_img : ramanujanSum (q₁ * q₂) n =
      ∑ p ∈ S1 ×ˢ S2,
        Real.cos (2 * Real.pi * (crt p : ℝ) * (n : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) := by
    unfold ramanujanSum
    change (∑ a ∈ S12, Real.cos (2 * Real.pi * (a : ℝ) * (n : ℝ) / ((q₁ * q₂ : ℕ) : ℝ))) = _
    rw [← himg_eq, sum_image hcrt_inj]
  rw [hsum_img]
  have hphase : ∀ p ∈ S1 ×ˢ S2,
      Real.cos (2 * Real.pi * (crt p : ℝ) * (n : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) =
        Real.cos (2 * Real.pi * (p.1 : ℝ) * (n : ℝ) / (q₁ : ℝ)) *
          Real.cos (2 * Real.pi * (p.2 : ℝ) * (n : ℝ) / (q₂ : ℝ)) -
        Real.sin (2 * Real.pi * (p.1 : ℝ) * (n : ℝ) / (q₁ : ℝ)) *
          Real.sin (2 * Real.pi * (p.2 : ℝ) * (n : ℝ) / (q₂ : ℝ)) := by
    intro p _
    set M := q₁ * q₂
    set X := p.1 * q₂ + p.2 * q₁
    set q_div := X / M
    have hdiv : (crt p : ℝ) = (X : ℝ) - (M : ℝ) * (q_div : ℝ) := by
      have hdm : M * q_div + crt p = X := Nat.div_add_mod X M
      have hcast : (M : ℝ) * (q_div : ℝ) + (crt p : ℝ) = (X : ℝ) := by exact_mod_cast hdm
      linarith
    let m_int : ℤ := -(((q_div * n : ℕ) : ℤ))
    have hang : 2 * Real.pi * (crt p : ℝ) * (n : ℝ) / ((q₁ * q₂ : ℕ) : ℝ) =
        (2 * Real.pi * (p.1 : ℝ) * (n : ℝ) / (q₁ : ℝ) +
          2 * Real.pi * (p.2 : ℝ) * (n : ℝ) / (q₂ : ℝ)) +
        (m_int : ℝ) * (2 * Real.pi) := by
      change 2 * Real.pi * (crt p : ℝ) * (n : ℝ) / (M : ℝ) = _
      rw [hdiv]
      dsimp [X, M, m_int]
      push_cast
      field_simp [hq1R, hq2R]
      ring
    rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_add]
  rw [sum_congr rfl hphase, sum_sub_distrib]
  have hcos_prod :
      ∑ p ∈ S1 ×ˢ S2,
        Real.cos (2 * Real.pi * (p.1 : ℝ) * (n : ℝ) / (q₁ : ℝ)) *
          Real.cos (2 * Real.pi * (p.2 : ℝ) * (n : ℝ) / (q₂ : ℝ)) =
      ramanujanSum q₁ n * ramanujanSum q₂ n := by
    unfold ramanujanSum
    change _ = (∑ a ∈ S1, _) * (∑ b ∈ S2, _)
    rw [sum_mul_sum, sum_product]
  have hsin_prod :
      ∑ p ∈ S1 ×ˢ S2,
        Real.sin (2 * Real.pi * (p.1 : ℝ) * (n : ℝ) / (q₁ : ℝ)) *
          Real.sin (2 * Real.pi * (p.2 : ℝ) * (n : ℝ) / (q₂ : ℝ)) = 0 := by
    rw [sum_product]
    dsimp only
    rw [← sum_mul_sum]
    dsimp [S1, S2]
    rw [sum_coprime_sin_eq_zero q₁ n, zero_mul]
  rw [hcos_prod, hsin_prod, sub_zero]

/-! ## 2. Truncated Hardy–Littlewood Singular Series & Uniform Lower Bound $\ge 5 / 4$ -/

/-- Truncated Hardy–Littlewood binary Goldbach singular series over squarefree divisors of `Q₀`:
`𝔖_{Q₀}(N) = ∑_{q ∣ Q₀, Squarefree q} c_q(N) / φ(q)^2`. -/
def truncatedSingularSeries (Q₀ N : ℕ) : ℝ :=
  ∑ q ∈ Q₀.divisors.filter Squarefree, ramanujanSum q N / (q.totient : ℝ) ^ 2

private lemma prod_ramanujan_div_totient_sq {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (N : ℕ) :
    ramanujanSum (∏ p ∈ S, p) N / ((∏ p ∈ S, p).totient : ℝ) ^ 2 =
      ∏ p ∈ S, (ramanujanSum p N / ((p - 1 : ℕ) : ℝ) ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [ramanujanSum_one]
  | @insert p T hpT ih =>
    have hp : Nat.Prime p := hS p (mem_insert_self p T)
    have hT : ∀ r ∈ T, Nat.Prime r := fun r hr => hS r (mem_insert_of_mem hr)
    have hcop : Nat.Coprime p (∏ r ∈ T, r) :=
      Nat.Coprime.prod_right fun r hr =>
        (Nat.coprime_primes hp (hT r hr)).mpr fun heq => hpT (heq ▸ hr)
    rw [prod_insert hpT, prod_insert hpT, ramanujanSum_mul_of_coprime hcop,
      Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul, mul_pow,
      mul_div_mul_comm, ih hT]

/-- **Finite Euler-Product Identity for the Truncated Singular Series**: for every `Q₀ ≠ 0`,
`𝔖_{Q₀}(N) = ∏_{p ∈ Q₀.primeFactors} (1 + c_p(N) / (p - 1)^2)`. -/
theorem truncatedSingularSeries_eq_euler_prod {Q₀ : ℕ} (hQ : Q₀ ≠ 0) (N : ℕ) :
    truncatedSingularSeries Q₀ N =
      ∏ p ∈ Q₀.primeFactors, (1 + ramanujanSum p N / ((p - 1 : ℕ) : ℝ) ^ 2) := by
  unfold truncatedSingularSeries
  have hnorm : (UniqueFactorizationMonoid.normalizedFactors Q₀).toFinset = Q₀.primeFactors := by
    rw [Nat.factors_eq, List.toFinset_coe, Nat.toFinset_factors]
  rw [Finset.prod_one_add, Nat.sum_divisors_filter_squarefree hQ, hnorm]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_powerset] at hs
  have hs_pr : ∀ p ∈ s, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
  rw [s.prod_val, Function.id_def]
  exact prod_ramanujan_div_totient_sq hs_pr N

private lemma prod_one_sub_ge_one_sub_sum {T : Finset ℕ} (f : ℕ → ℝ)
    (hf0 : ∀ x ∈ T, 0 ≤ f x) (hf1 : ∀ x ∈ T, f x ≤ 1) :
    1 - (∑ x ∈ T, f x) ≤ ∏ x ∈ T, (1 - f x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a S haS ih =>
    rw [sum_insert haS, prod_insert haS]
    have ha0 := hf0 a (mem_insert_self a S)
    have ha1 := hf1 a (mem_insert_self a S)
    have hS0 : ∀ x ∈ S, 0 ≤ f x := fun x hx => hf0 x (mem_insert_of_mem hx)
    have hS1 : ∀ x ∈ S, f x ≤ 1 := fun x hx => hf1 x (mem_insert_of_mem hx)
    have hih := ih hS0 hS1
    have hsum_nn : 0 ≤ ∑ x ∈ S, f x := sum_nonneg hS0
    have h1a : 0 ≤ 1 - f a := by linarith
    have hmul : (1 - f a) * (1 - ∑ x ∈ S, f x) ≤ (1 - f a) * (∏ x ∈ S, (1 - f x)) :=
      mul_le_mul_of_nonneg_left hih h1a
    have hquad : 1 - (f a + ∑ x ∈ S, f x) ≤ (1 - f a) * (1 - ∑ x ∈ S, f x) := by
      nlinarith
    exact hquad.trans hmul

/-- **Uniform Positivity Bound for the Truncated Binary Goldbach Singular Series**:
for every nonzero even modulus `Q₀` (`2 ∣ Q₀`) and every `m : ℕ`,
`5 / 4 ≤ truncatedSingularSeries Q₀ (2 * m)`. -/
theorem five_fourths_le_truncatedSingularSeries_two_mul {Q₀ : ℕ} (hQ : Q₀ ≠ 0) (heven : 2 ∣ Q₀)
    (m : ℕ) :
    (5 / 4 : ℝ) ≤ truncatedSingularSeries Q₀ (2 * m) := by
  rw [truncatedSingularSeries_eq_euler_prod hQ (2 * m)]
  let g : ℕ → ℝ := fun p => 1 + ramanujanSum p (2 * m) / ((p - 1 : ℕ) : ℝ) ^ 2
  change (5 / 4 : ℝ) ≤ ∏ p ∈ Q₀.primeFactors, g p
  have h2_mem : 2 ∈ Q₀.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hQ⟩
  classical
  rw [← insert_erase h2_mem, prod_insert (notMem_erase 2 _)]
  have hg2 : g 2 = 2 := by
    dsimp [g]
    have hd2 : 2 ∣ 2 * m := dvd_mul_right 2 m
    rw [ramanujanSum_prime Nat.prime_two (2 * m)]
    simp only [hd2, ↓reduceIte]
    norm_num
  rw [hg2]
  -- Every odd prime `p` has `g p ≥ 1 - 1 / (p - 1)^2 > 0`.
  let h_low : ℕ → ℝ := fun p => 1 - 1 / ((p - 1 : ℕ) : ℝ) ^ 2
  have hodd_ge : ∀ p ∈ Q₀.primeFactors.erase 2, h_low p ≤ g p ∧ 0 ≤ h_low p := by
    intro p hp
    rcases mem_erase.mp hp with ⟨hne2, hpQ⟩
    have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hpQ
    have hp3 : 3 ≤ p := by have := hpr.two_le; omega
    have hpm1_ge2 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p - 1)
    have hsq_ge4 : (4 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hlow_nn : 0 ≤ h_low p := by
      dsimp [h_low]
      rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    refine ⟨?_, hlow_nn⟩
    dsimp [g, h_low]
    rw [ramanujanSum_prime hpr (2 * m)]
    split_ifs with hdvd
    · have hnn1 : 0 ≤ ((p - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hnn2 : 0 ≤ 1 / ((p - 1 : ℕ) : ℝ) ^ 2 := by positivity
      linarith
    · ring_nf; exact le_rfl
  have hprod_low : ∏ p ∈ Q₀.primeFactors.erase 2, h_low p ≤
      ∏ p ∈ Q₀.primeFactors.erase 2, g p := by
    have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, h_low p ≤ g p ∧ 0 ≤ h_low p) →
        ∏ p ∈ S, h_low p ≤ ∏ p ∈ S, g p := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a T haT ih =>
        intro hST
        rw [prod_insert haT, prod_insert haT]
        have ha := hST a (mem_insert_self a T)
        have hT := fun p hp => hST p (mem_insert_of_mem hp)
        exact mul_le_mul ha.1 (ih hT) (prod_nonneg fun p hp => (hT p hp).2) (ha.2.trans ha.1)
    exact hgen _ hodd_ge
  -- Separate `p = 3` (if present) from `T5 = {p ∈ Q₀.primeFactors | 5 ≤ p}`.
  let T5 := (Q₀.primeFactors.erase 2).erase 3
  have h3_factor : (3 / 4 : ℝ) * (∏ p ∈ T5, h_low p) ≤
      ∏ p ∈ Q₀.primeFactors.erase 2, h_low p := by
    have hT5_nn : 0 ≤ ∏ p ∈ T5, h_low p :=
      prod_nonneg fun p hp => (hodd_ge p (mem_of_mem_erase hp)).2
    by_cases h3 : 3 ∈ Q₀.primeFactors.erase 2
    · rw [← insert_erase h3, prod_insert (notMem_erase 3 _)]
      have hl3 : h_low 3 = 3 / 4 := by dsimp [h_low]; norm_num
      rw [hl3]
    · have hT5_eq : T5 = Q₀.primeFactors.erase 2 := erase_eq_of_notMem h3
      rw [hT5_eq] at hT5_nn ⊢
      linarith
  -- Bound `∏_{p ∈ T5} (1 - 1 / (p - 1)^2) ≥ 5 / 6` by telescoping over `j ∈ Icc 2 Q₀`.
  have hT5_ge : (5 / 6 : ℝ) ≤ ∏ p ∈ T5, h_low p := by
    have hweier : 1 - (∑ p ∈ T5, 1 / ((p - 1 : ℕ) : ℝ) ^ 2) ≤ ∏ p ∈ T5, h_low p := by
      refine prod_one_sub_ge_one_sub_sum (fun p => 1 / ((p - 1 : ℕ) : ℝ) ^ 2)
        (fun p _ => by positivity) (fun p hp => ?_)
      have hpQ : p ∈ Q₀.primeFactors := mem_of_mem_erase (mem_of_mem_erase hp)
      have hpr := Nat.prime_of_mem_primeFactors hpQ
      have hp2 : 2 ≤ p := hpr.two_le
      have h1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p - 1)
        nlinarith
      exact div_le_one_of_le₀ h1 (by positivity)
    -- Map each odd prime `p ∈ T5` (`p ≥ 5`) injectively to `j = (p - 1) / 2 ∈ Icc 2 Q₀`.
    have hsum_le : ∑ p ∈ T5, 1 / ((p - 1 : ℕ) : ℝ) ^ 2 ≤ 1 / 6 := by
      let idx : ℕ → ℕ := fun p => (p - 1) / 2
      have hidx_info : ∀ p ∈ T5, idx p ∈ Icc 2 Q₀ ∧ p - 1 = 2 * idx p := by
        intro p hp
        have hne3 : p ≠ 3 := (mem_erase.mp hp).1
        have hp2_e := mem_erase.mp (mem_erase.mp hp).2
        have hne2 : p ≠ 2 := hp2_e.1
        have hpQ : p ∈ Q₀.primeFactors := hp2_e.2
        have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hpQ
        have hp_le_Q : p ≤ Q₀ := Nat.le_of_dvd (Nat.pos_of_ne_zero hQ)
          (Nat.dvd_of_mem_primeFactors hpQ)
        have hp5 : 5 ≤ p := by
          have := hpr.two_le
          by_contra hlt
          interval_cases p
          · exact hne2 rfl
          · exact hne3 rfl
          · exact absurd hpr (by decide)
        have hodd : Odd p := hpr.odd_of_ne_two hne2
        rcases hodd with ⟨j, rfl⟩
        have hj_eq : idx (2 * j + 1) = j := by dsimp [idx]; omega
        rw [hj_eq]
        exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      have hinj : Set.InjOn idx ↑T5 := by
        intro p1 hp1 p2 hp2 heq
        have h1 := (hidx_info p1 hp1).2
        have h2 := (hidx_info p2 hp2).2
        have hp1_pos : 1 ≤ p1 := (Nat.prime_of_mem_primeFactors
          (mem_of_mem_erase (mem_of_mem_erase hp1))).one_le
        have hp2_pos : 1 ≤ p2 := (Nat.prime_of_mem_primeFactors
          (mem_of_mem_erase (mem_of_mem_erase hp2))).one_le
        omega
      have hmap : ∑ p ∈ T5, 1 / ((p - 1 : ℕ) : ℝ) ^ 2 ≤
          ∑ j ∈ Icc 2 Q₀, 1 / (2 * (j : ℝ)) ^ 2 := by
        have hrew : ∑ p ∈ T5, 1 / ((p - 1 : ℕ) : ℝ) ^ 2 =
            ∑ p ∈ T5, 1 / (2 * (idx p : ℝ)) ^ 2 := by
          refine sum_congr rfl fun p hp => ?_
          rw [(hidx_info p hp).2]
          push_cast; rfl
        rw [hrew, ← sum_image (f := fun j : ℕ => 1 / (2 * (j : ℝ)) ^ 2) hinj]
        exact sum_le_sum_of_subset_of_nonneg
          (image_subset_iff.mpr fun p hp => (hidx_info p hp).1) (fun _ _ _ => by positivity)
      have htele : ∑ j ∈ Icc 2 Q₀, 1 / (2 * (j : ℝ)) ^ 2 ≤ 1 / 6 := by
        by_cases hQ2 : Q₀ < 2
        · have hemp : Icc 2 Q₀ = ∅ := Icc_eq_empty (by omega)
          rw [hemp, sum_empty]; norm_num
        · have hsub_range : Icc 2 Q₀ ⊆ (range (Q₀ - 1)).map ⟨(· + 2), add_left_injective 2⟩ := by
            intro j hj
            rcases mem_Icc.mp hj with ⟨hj2, hjQ⟩
            exact mem_map.mpr ⟨j - 2, mem_range.mpr (by omega), by dsimp; omega⟩
          have h1 := (sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ => by positivity).trans_eq
            (sum_map _ _ (fun j : ℕ => 1 / (2 * (j : ℝ)) ^ 2))
          have hpt : ∀ k : ℕ,
              1 / (2 * ((k + 2 : ℕ) : ℝ)) ^ 2 ≤
                (1 / 2 : ℝ) * (1 / (2 * (k : ℝ) + 3) - 1 / (2 * ((k + 1 : ℕ) : ℝ) + 3)) := by
            intro k
            have hd1 : 0 < 2 * (k : ℝ) + 3 := by positivity
            have hd2 : 0 < 2 * ((k + 1 : ℕ) : ℝ) + 3 := by positivity
            have hd3 : 0 < (2 * ((k + 2 : ℕ) : ℝ)) ^ 2 := by positivity
            have hdiff : (1 / 2 : ℝ) * (1 / (2 * (k : ℝ) + 3) - 1 / (2 * ((k + 1 : ℕ) : ℝ) + 3)) =
                1 / ((2 * (k : ℝ) + 3) * (2 * ((k + 1 : ℕ) : ℝ) + 3)) := by
              field_simp [hd1.ne', hd2.ne']
              push_cast; ring
            rw [hdiff, one_div_le_one_div hd3 (mul_pos hd1 hd2)]
            push_cast
            nlinarith
          have h2 : ∑ k ∈ range (Q₀ - 1), 1 / (2 * ((k + 2 : ℕ) : ℝ)) ^ 2 ≤
              (1 / 2 : ℝ) * (1 / (2 * ((0 : ℕ) : ℝ) + 3) -
                1 / (2 * ((Q₀ - 1 : ℕ) : ℝ) + 3)) := by
            calc
              ∑ k ∈ range (Q₀ - 1), 1 / (2 * ((k + 2 : ℕ) : ℝ)) ^ 2
                  ≤ ∑ k ∈ range (Q₀ - 1),
                      (1 / 2 : ℝ) * (1 / (2 * (k : ℝ) + 3) -
                        1 / (2 * ((k + 1 : ℕ) : ℝ) + 3)) :=
                    sum_le_sum fun k _ => hpt k
              _ = (1 / 2 : ℝ) * ∑ k ∈ range (Q₀ - 1),
                    (1 / (2 * (k : ℝ) + 3) - 1 / (2 * ((k + 1 : ℕ) : ℝ) + 3)) := by
                    rw [← mul_sum]
              _ = (1 / 2 : ℝ) * (1 / (2 * ((0 : ℕ) : ℝ) + 3) -
                    1 / (2 * ((Q₀ - 1 : ℕ) : ℝ) + 3)) := by
                    rw [sum_range_sub' (fun k : ℕ => 1 / (2 * (k : ℝ) + 3)) (Q₀ - 1)]
          have htail_nn : 0 ≤ 1 / (2 * ((Q₀ - 1 : ℕ) : ℝ) + 3) := by positivity
          have h0_val : (1 / 2 : ℝ) * (1 / (2 * ((0 : ℕ) : ℝ) + 3) -
              1 / (2 * ((Q₀ - 1 : ℕ) : ℝ) + 3)) ≤ 1 / 6 := by
            push_cast
            linarith
          exact h1.trans (h2.trans h0_val)
      exact hmap.trans htele
    linarith
  nlinarith

end TruthMines.GoldbachConjecture
