module

public import TruthMines.PrimePolynomialPowerFree.TailBounds

/-!
# Power-free and squarefree values of separable polynomials at prime arguments

Unconditional asymptotic density and sharp local-to-global positivity dichotomy for $k$-th-power-free
(in particular, squarefree) values of arbitrary separable integer polynomials—and finite families
of separable integer polynomials—at prime arguments $p \le N$ and along coprime arithmetic
progressions $p \equiv a \pmod q$, for every degree and every $k \ge 2$.

## Main theorems

* `family_progression_power_free`: For any finite family $\mathcal{F} \subset \mathbb{Z}[X]$ of
  $\mathbb{Q}$-separable polynomials, any $k \ge 2$, and any coprime progression $a \bmod q$
  ($q \ge 1$, $\gcd(a, q) = 1$), the normalized prime counts converge to the Euler-product density
  $c_{\mathcal{F}, k, q, a}$:
  $$\frac{\#\{p \le N \text{ prime} : p \equiv a \pmod q,\ \forall F \in \mathcal{F},\ |F(p)|\text{ is }k\text{-free}\}}{\pi(N)}
    \longrightarrow c_{\mathcal{F}, k, q, a}$$
  (and likewise with denominator $N / \log N$), i.e. the count equals
  $c_{\mathcal{F}, k, q, a} \, \pi(N) + o(\pi(N))$ (hence is asymptotic to
  $c_{\mathcal{F}, k, q, a} \, \pi(N) \sim c_{\mathcal{F}, k, q, a} \, N / \log N$ whenever
  $c_{\mathcal{F}, k, q, a} > 0$).
* `family_progression_positivity_dichotomy`: Local-to-global positivity criterion: either
  $c_{\mathcal{F}, k, q, a} = 0$ and at most one prime $p \equiv a \pmod q$ makes all $|F(p)|$
  $k$-free, or $c_{\mathcal{F}, k, q, a} > 0$—equivalently, at least two such primes exist;
  equivalently, for every prime $\ell$ there exists $n \equiv a \pmod q$ with $\gcd(n, \ell) = 1$
  such that $\ell^k \nmid |F(n)|$ for every $F \in \mathcal{F}$—in which case infinitely many such
  primes exist with positive relative density $c_{\mathcal{F}, k, q, a}$.
* `prime_power_free`, `prime_squarefree_values`, and `prime_squarefree_dichotomy`: Canonical
  modulus-$1$ single-polynomial specializations in terms of `singlePrimeDensity F k` and Mathlib's
  `Squarefree (F.eval (p : ℤ))` predicate.
-/

@[expose] public noncomputable section

open Filter Polynomial Real Finset
  TruthMines.Core.NumberTheory.PowerFree
  TruthMines.Core.NumberTheory.Arith.Prime
open scoped Topology Classical

namespace PrimePolynomialPowerFree

/-- Number of primes $p \le N$ satisfying $p \equiv a \pmod q$ such that $|F(p)|$ is $k$-free for
every $F \in \mathcal{F}$. -/
def familyPrimeCount (ℱ : Finset ℤ[X]) (k q a N : ℕ) : ℕ :=
  #(N.primesLE.filter fun p : ℕ => p ≡ a [MOD q] ∧ ∀ F ∈ ℱ, Free k (value F p))

/-- Number of primes $p \le N$ such that $|F(p)|$ is $k$-free. -/
def singlePrimeCount (F : ℤ[X]) (k N : ℕ) : ℕ :=
  #(N.primesLE.filter fun p : ℕ => Free k (value F p))

lemma singlePrimeCount_eq_familyPrimeCount (F : ℤ[X]) (k a N : ℕ) :
    singlePrimeCount F k N = familyPrimeCount {F} k 1 a N := by
  simp [singlePrimeCount, familyPrimeCount, Nat.modEq_one]

private lemma abs_familyPrimeCount_sub_primeCountingResidueSet_le (ℱ : Finset ℤ[X])
    {k q : ℕ} (hq : 1 ≤ q) (a : ℕ) (s : Finset Nat.Primes) (N : ℕ) :
    |(familyPrimeCount ℱ k q a N : ℝ) -
        (primeCountingResidueSet (admissibleResidues ℱ k q a s) N : ℝ)| ≤
      (crtModulus k q s : ℝ) +
        (#(N.primesLE.filter fun p : ℕ =>
          ∃ ℓ : Nat.Primes, ℓ ∉ s ∧ ∃ F ∈ ℱ, ℓ.val ^ k ∣ value F p) : ℝ) := by
  set Q := crtModulus k q s
  set S := admissibleResidues ℱ k q a s
  let Tail := N.primesLE.filter fun p : ℕ =>
    ∃ ℓ : Nat.Primes, ℓ ∉ s ∧ ∃ F ∈ ℱ, ℓ.val ^ k ∣ value F p
  have hsmall_le : #(N.primesLE.filter fun p : ℕ => p ≤ Q) ≤ Q := by
    refine (card_le_card (t := Icc 1 Q) fun p hp => mem_Icc.mpr
      ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.one_le, (mem_filter.mp hp).2⟩).trans ?_
    simp
  have hupper : familyPrimeCount ℱ k q a N ≤ Q + primeCountingResidueSet S N := by
    have hsub : N.primesLE.filter (fun p : ℕ => p ≡ a [MOD q] ∧ ∀ F ∈ ℱ, Free k (value F p)) ⊆
        (N.primesLE.filter fun p : ℕ => p ≤ Q) ∪
          (N.primesLE.filter fun p : ℕ => (p : ZMod Q) ∈ S) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hp_pr, hp_mod, hp_free⟩
      by_cases hpQ : p ≤ Q
      · exact mem_union_left _ (mem_filter.mpr ⟨hp_pr, hpQ⟩)
      · refine mem_union_right _ (mem_filter.mpr ⟨hp_pr, ?_⟩)
        rw [prime_mem_admissibleResidues_iff hq s (Nat.mem_primesLE.mp hp_pr).2 (not_le.mp hpQ)]
        exact ⟨hp_mod, fun r _ F hF => hp_free F hF r⟩
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right hsmall_le _))
  have hlower : primeCountingResidueSet S N ≤ Q + familyPrimeCount ℱ k q a N + #Tail := by
    have hsub : N.primesLE.filter (fun p : ℕ => (p : ZMod Q) ∈ S) ⊆
        ((N.primesLE.filter fun p : ℕ => p ≤ Q) ∪
          (N.primesLE.filter fun p : ℕ => p ≡ a [MOD q] ∧ ∀ F ∈ ℱ, Free k (value F p))) ∪
          Tail := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hp_pr, hp_mem⟩
      by_cases hpQ : p ≤ Q
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp_pr, hpQ⟩))
      · obtain ⟨hp_mod, hp_adm⟩ := (prime_mem_admissibleResidues_iff hq s
          (Nat.mem_primesLE.mp hp_pr).2 (not_le.mp hpQ)).mp hp_mem
        by_cases hfree : ∀ F ∈ ℱ, Free k (value F p)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp_pr, hp_mod, hfree⟩))
        · push Not at hfree
          rcases hfree with ⟨F, hF, hnot_free⟩
          unfold Free at hnot_free
          push Not at hnot_free
          rcases hnot_free with ⟨ℓ, hdvd⟩
          have hℓ_not : ℓ ∉ s := fun hℓs => hp_adm ℓ hℓs F hF hdvd
          exact mem_union_right _ (mem_filter.mpr ⟨hp_pr, ℓ, hℓ_not, F, hF, hdvd⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right hsmall_le _)) _))
  have hu' : (familyPrimeCount ℱ k q a N : ℝ) ≤
      (Q : ℝ) + (primeCountingResidueSet S N : ℝ) := by exact_mod_cast hupper
  have hl' : (primeCountingResidueSet S N : ℝ) ≤
      (Q : ℝ) + (familyPrimeCount ℱ k q a N : ℝ) + (#Tail : ℝ) := by exact_mod_cast hlower
  have htail_nn : (0 : ℝ) ≤ (#Tail : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

private lemma tendsto_primeCounting_real_atTop :
    Tendsto (fun N : ℕ => (N.primeCounting : ℝ)) atTop atTop := by
  have hpi_ratio : Tendsto (fun N : ℕ => (N.primeCounting : ℝ) / ((N : ℝ) / log (N : ℝ)))
      atTop (𝓝 1) :=
    (primes_ratio.comp tendsto_natCast_atTop_atTop).congr fun N => by
      simp [Function.comp_apply, Nat.floor_natCast]
  have hscale : Tendsto (fun N : ℕ => (1 / 2 : ℝ) * ((N : ℝ) / log (N : ℝ))) atTop atTop :=
    Tendsto.const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
      (tendsto_div_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono' atTop ?_ hscale
  filter_upwards [eventually_gt_atTop 1,
    hpi_ratio.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with N hN hlow
  have hpos : 0 < (N : ℝ) / log (N : ℝ) :=
    div_pos (by exact_mod_cast (zero_lt_one.trans hN)) (log_pos (by exact_mod_cast hN))
  exact ((lt_div_iff₀ hpos).mp hlow).le

/-- Unconditional asymptotic prime density of simultaneous $k$-free values for any finite family
$\mathcal{F}$ of separable integer polynomials along primes in any coprime arithmetic progression
$p \equiv a \pmod q$. -/
theorem family_progression_power_free {ℱ : Finset ℤ[X]} {k q a : ℕ}
    (hℱ : ∀ F ∈ ℱ, Simple F) (hk : 2 ≤ k) (hq : 1 ≤ q) (ha : a.Coprime q) :
    Tendsto (fun N : ℕ => (familyPrimeCount ℱ k q a N : ℝ) / (N.primeCounting : ℝ))
      atTop (𝓝 (primeDensity ℱ k q a)) ∧
    Tendsto (fun N : ℕ => (familyPrimeCount ℱ k q a N : ℝ) / ((N : ℝ) / log (N : ℝ)))
      atTop (𝓝 (primeDensity ℱ k q a)) := by
  have hmain : Tendsto (fun N : ℕ => (familyPrimeCount ℱ k q a N : ℝ) / (N.primeCounting : ℝ))
      atTop (𝓝 (primeDensity ℱ k q a)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε4 : 0 < ε / 4 := by positivity
    obtain ⟨s₁, hs₁⟩ := Filter.eventually_atTop.mp <|
      (localPrimeProduct_tendsto (summable_localBadFreq a hq hk hℱ)).eventually
        (Metric.ball_mem_nhds _ hε4)
    obtain ⟨s₀, hs₀⟩ := family_prime_tail_bound hℱ hk hε4
    let s := s₀ ∪ s₁
    have hs₁_dist : |localPrimeProduct ℱ k q a s - primeDensity ℱ k q a| < ε / 4 := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hs₁ s subset_union_right
    have htail_ev := hs₀ s subset_union_left
    set Q := crtModulus k q s
    have : NeZero Q := ⟨(crtModulus_pos k q s).ne'⟩
    set S := admissibleResidues ℱ k q a s
    have hpnt : Tendsto (fun N : ℕ => (primeCountingResidueSet S N : ℝ) / (N.primeCounting : ℝ))
        atTop (𝓝 (localPrimeProduct ℱ k q a s)) := by
      rw [← card_admissibleResidues_div_totient hq (by omega) ha s]
      exact primeCountingResidueSet_ratio (admissibleResidues_isUnit ℱ k q a s)
    have hQ_zero : Tendsto (fun N : ℕ => (Q : ℝ) / (N.primeCounting : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_primeCounting_real_atTop
    filter_upwards [htail_ev,
      tendsto_primeCounting_real_atTop.eventually_gt_atTop 0,
      hpnt.eventually (Metric.ball_mem_nhds _ hε4),
      hQ_zero.eventually (Metric.ball_mem_nhds _ hε4)] with N htail hpi_pos hpnt_N hQ_N
    simp only [Real.dist_eq, sub_zero] at hpnt_N hQ_N ⊢
    have hQ_lt : (Q : ℝ) / (N.primeCounting : ℝ) < ε / 4 :=
      (le_abs_self _).trans_lt hQ_N
    have htail_div : (#(N.primesLE.filter fun p : ℕ =>
        ∃ ℓ : Nat.Primes, ℓ ∉ s ∧ ∃ F ∈ ℱ, ℓ.val ^ k ∣ value F p) : ℝ) /
          (N.primeCounting : ℝ) ≤ ε / 4 :=
      (div_le_iff₀ hpi_pos).mpr htail
    have hsand := abs_familyPrimeCount_sub_primeCountingResidueSet_le ℱ (k := k) hq a s N
    have hdiff1 : |(familyPrimeCount ℱ k q a N : ℝ) / (N.primeCounting : ℝ) -
        (primeCountingResidueSet S N : ℝ) / (N.primeCounting : ℝ)| ≤
        (Q : ℝ) / (N.primeCounting : ℝ) + ε / 4 := by
      rw [← sub_div, abs_div, abs_of_pos hpi_pos]
      calc |(familyPrimeCount ℱ k q a N : ℝ) - (primeCountingResidueSet S N : ℝ)| /
              (N.primeCounting : ℝ)
          ≤ ((Q : ℝ) + (#(N.primesLE.filter fun p : ℕ =>
              ∃ ℓ : Nat.Primes, ℓ ∉ s ∧ ∃ F ∈ ℱ, ℓ.val ^ k ∣ value F p) : ℝ)) /
              (N.primeCounting : ℝ) := div_le_div_of_nonneg_right hsand hpi_pos.le
        _ = (Q : ℝ) / (N.primeCounting : ℝ) +
              (#(N.primesLE.filter fun p : ℕ =>
                ∃ ℓ : Nat.Primes, ℓ ∉ s ∧ ∃ F ∈ ℱ, ℓ.val ^ k ∣ value F p) : ℝ) /
                (N.primeCounting : ℝ) := add_div ..
        _ ≤ (Q : ℝ) / (N.primeCounting : ℝ) + ε / 4 := by linarith [htail_div]
    have htri1 := abs_sub_le ((familyPrimeCount ℱ k q a N : ℝ) / (N.primeCounting : ℝ))
      ((primeCountingResidueSet S N : ℝ) / (N.primeCounting : ℝ)) (primeDensity ℱ k q a)
    have htri2 := abs_sub_le ((primeCountingResidueSet S N : ℝ) / (N.primeCounting : ℝ))
      (localPrimeProduct ℱ k q a s) (primeDensity ℱ k q a)
    linarith
  refine ⟨hmain, ?_⟩
  have hpi_ratio : Tendsto (fun N : ℕ => (N.primeCounting : ℝ) / ((N : ℝ) / log (N : ℝ)))
      atTop (𝓝 1) :=
    (primes_ratio.comp tendsto_natCast_atTop_atTop).congr fun N => by
      simp [Function.comp_apply, Nat.floor_natCast]
  have hmul := hmain.mul hpi_ratio
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [tendsto_primeCounting_real_atTop.eventually_gt_atTop 0] with N hpi_pos
  have hne : (N.primeCounting : ℝ) ≠ 0 := hpi_pos.ne'
  change ((familyPrimeCount ℱ k q a N : ℝ) / (N.primeCounting : ℝ)) *
      ((N.primeCounting : ℝ) / ((N : ℝ) / log (N : ℝ))) =
    (familyPrimeCount ℱ k q a N : ℝ) / ((N : ℝ) / log (N : ℝ))
  field_simp

theorem primeDensity_nonneg {ℱ : Finset ℤ[X]} {k q a : ℕ}
    (hℱ : ∀ F ∈ ℱ, Simple F) (hk : 2 ≤ k) (hq : 1 ≤ q) (ha : a.Coprime q) :
    0 ≤ primeDensity ℱ k q a :=
  ge_of_tendsto' (family_progression_power_free hℱ hk hq ha).1 fun _ => by positivity

private lemma infinite_of_primeDensity_pos {ℱ : Finset ℤ[X]} {k q a : ℕ}
    (hℱ : ∀ F ∈ ℱ, Simple F) (hk : 2 ≤ k) (hq : 1 ≤ q) (ha : a.Coprime q)
    (hpos : 0 < primeDensity ℱ k q a) :
    {p : ℕ | p.Prime ∧ p ≡ a [MOD q] ∧ ∀ F ∈ ℱ, Free k (value F p)}.Infinite := by
  set Pset := {p : ℕ | p.Prime ∧ p ≡ a [MOD q] ∧ ∀ F ∈ ℱ, Free k (value F p)}
  by_contra hnot_inf
  have hfin : Pset.Finite := Set.not_infinite.mp hnot_inf
  set B : ℝ := (#(hfin.toFinset) : ℝ)
  have hcard_le : ∀ N : ℕ, (familyPrimeCount ℱ k q a N : ℝ) ≤ B := by
    intro N
    have hsub : N.primesLE.filter (fun p : ℕ => p ≡ a [MOD q] ∧ ∀ F ∈ ℱ, Free k (value F p)) ⊆
        hfin.toFinset := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hp_pr, hp_mod, hp_free⟩
      exact hfin.mem_toFinset.mpr ⟨(Nat.mem_primesLE.mp hp_pr).2, hp_mod, hp_free⟩
    exact Nat.cast_le.mpr (card_le_card hsub)
  have hlim := (family_progression_power_free hℱ hk hq ha).1
  obtain ⟨N, hpi_pos, hratio, hpi_big⟩ := ((tendsto_primeCounting_real_atTop.eventually_gt_atTop 0).and
    ((hlim.eventually (lt_mem_nhds (half_lt_self hpos))).and
      (tendsto_primeCounting_real_atTop.eventually_gt_atTop
        (2 * (B + 1) / primeDensity ℱ k q a)))).exists
  have hlow : (primeDensity ℱ k q a / 2) * (N.primeCounting : ℝ) <
      (familyPrimeCount ℱ k q a N : ℝ) := (lt_div_iff₀ hpi_pos).mp hratio
  have hbig : B + 1 < (primeDensity ℱ k q a / 2) * (N.primeCounting : ℝ) := by
    have h1 := (div_lt_iff₀ hpos).mp hpi_big
    linarith
  linarith [hcard_le N]

private lemma subsingleton_of_not_primeDensity_pos {ℱ : Finset ℤ[X]} {k q a : ℕ}
    (hℱ : ∀ F ∈ ℱ, Simple F) (hk : 2 ≤ k) (hq : 1 ≤ q) (ha : a.Coprime q)
    (hnot : ¬ 0 < primeDensity ℱ k q a) :
    {p : ℕ | p.Prime ∧ p ≡ a [MOD q] ∧ ∀ F ∈ ℱ, Free k (value F p)}.Subsingleton := by
  have hiff := primeDensity_pos_iff hq (by omega) ha (summable_localBadFreq a hq hk hℱ)
  rw [hiff] at hnot
  push Not at hnot
  rcases hnot with ⟨ℓ, hℓ_obs⟩
  have heq_ℓ : ∀ p ∈ {p : ℕ | p.Prime ∧ p ≡ a [MOD q] ∧ ∀ F ∈ ℱ, Free k (value F p)},
      p = ℓ.val := by
    rintro p ⟨hp_pr, hp_mod, hp_free⟩
    by_contra hne
    have hcop : p.Coprime ℓ.val := (Nat.coprime_primes hp_pr ℓ.property).mpr hne
    rcases hℓ_obs p hcop hp_mod with ⟨F, hF, hdvd⟩
    exact hp_free F hF ℓ hdvd
  intro p₁ hp₁ p₂ hp₂
  rw [heq_ℓ p₁ hp₁, heq_ℓ p₂ hp₂]

/-- Local-to-global positivity criterion for simultaneous $k$-free values of a finite family of
separable integer polynomials along primes in a coprime arithmetic progression:
either the Euler-product density vanishes and at most one prime in the progression makes all
$|F(p)|$ $k$-free, or the density is strictly positive—equivalently, at least two such primes
exist, or for every prime $\ell$ there exists $n \equiv a \pmod q$ coprime to $\ell$ with
$\ell^k \nmid |F(n)|$ for every $F \in \mathcal{F}$—in which case infinitely many such primes
exist. -/
theorem family_progression_positivity_dichotomy {ℱ : Finset ℤ[X]} {k q a : ℕ}
    (hℱ : ∀ F ∈ ℱ, Simple F) (hk : 2 ≤ k) (hq : 1 ≤ q) (ha : a.Coprime q) :
    0 ≤ primeDensity ℱ k q a ∧
    (primeDensity ℱ k q a = 0 →
      {p : ℕ | p.Prime ∧ p ≡ a [MOD q] ∧ ∀ F ∈ ℱ, Free k (value F p)}.Subsingleton) ∧
    (0 < primeDensity ℱ k q a ↔
      {p : ℕ | p.Prime ∧ p ≡ a [MOD q] ∧ ∀ F ∈ ℱ, Free k (value F p)}.Infinite) ∧
    (0 < primeDensity ℱ k q a ↔
      ∃ p₁ p₂ : ℕ, p₁ ≠ p₂ ∧ p₁.Prime ∧ p₂.Prime ∧ p₁ ≡ a [MOD q] ∧ p₂ ≡ a [MOD q] ∧
        (∀ F ∈ ℱ, Free k (value F p₁)) ∧ (∀ F ∈ ℱ, Free k (value F p₂))) ∧
    (0 < primeDensity ℱ k q a ↔
      ∀ ℓ : Nat.Primes,
        ∃ n : ℕ, n.Coprime ℓ.val ∧ n ≡ a [MOD q] ∧ ∀ F ∈ ℱ, ¬ ℓ.val ^ k ∣ value F n) := by
  set Pset := {p : ℕ | p.Prime ∧ p ≡ a [MOD q] ∧ ∀ F ∈ ℱ, Free k (value F p)}
  have hnn : 0 ≤ primeDensity ℱ k q a := primeDensity_nonneg hℱ hk hq ha
  have hsub : primeDensity ℱ k q a = 0 → Pset.Subsingleton := fun hz =>
    subsingleton_of_not_primeDensity_pos hℱ hk hq ha (by linarith)
  have hloc := primeDensity_pos_iff hq (by omega) ha (summable_localBadFreq a hq hk hℱ)
  have htwo_to_pos : (∃ p₁ p₂ : ℕ, p₁ ≠ p₂ ∧ p₁.Prime ∧ p₂.Prime ∧ p₁ ≡ a [MOD q] ∧
      p₂ ≡ a [MOD q] ∧ (∀ F ∈ ℱ, Free k (value F p₁)) ∧ (∀ F ∈ ℱ, Free k (value F p₂))) →
      0 < primeDensity ℱ k q a := by
    rintro ⟨p₁, p₂, hne, hp₁, hp₂, hm₁, hm₂, hf₁, hf₂⟩
    by_contra hnot
    have hss := subsingleton_of_not_primeDensity_pos hℱ hk hq ha hnot
    exact hne (hss ⟨hp₁, hm₁, hf₁⟩ ⟨hp₂, hm₂, hf₂⟩)
  have hinf_to_two : Pset.Infinite →
      ∃ p₁ p₂ : ℕ, p₁ ≠ p₂ ∧ p₁.Prime ∧ p₂.Prime ∧ p₁ ≡ a [MOD q] ∧ p₂ ≡ a [MOD q] ∧
        (∀ F ∈ ℱ, Free k (value F p₁)) ∧ (∀ F ∈ ℱ, Free k (value F p₂)) := by
    intro hinf
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := hinf.nontrivial
    exact ⟨p₁, p₂, hne, hp₁.1, hp₂.1, hp₁.2.1, hp₂.2.1, hp₁.2.2, hp₂.2.2⟩
  refine ⟨hnn, hsub, ?_, ?_, hloc⟩
  · exact ⟨infinite_of_primeDensity_pos hℱ hk hq ha, fun hinf => htwo_to_pos (hinf_to_two hinf)⟩
  · exact ⟨fun hpos => hinf_to_two (infinite_of_primeDensity_pos hℱ hk hq ha hpos), htwo_to_pos⟩

/-- Unconditional $k$-th-power-free prime-argument density limit for an arbitrary separable
integer polynomial $F \in \mathbb{Z}[X]$ and every $k \ge 2$. -/
theorem prime_power_free {F : ℤ[X]} {k : ℕ} (hF : Simple F) (hk : 2 ≤ k) :
    HasProd (fun p : Nat.Primes =>
      1 - (coprimeRootCount F (p.val ^ k) : ℝ) / ((p.val ^ k).totient : ℝ))
      (singlePrimeDensity F k) ∧
    Tendsto (fun N : ℕ => (singlePrimeCount F k N : ℝ) / (N.primeCounting : ℝ))
      atTop (𝓝 (singlePrimeDensity F k)) ∧
    Tendsto (fun N : ℕ => (singlePrimeCount F k N : ℝ) / ((N : ℝ) / log (N : ℝ)))
      atTop (𝓝 (singlePrimeDensity F k)) := by
  have hfam : ∀ G ∈ ({F} : Finset ℤ[X]), Simple G := fun G hG => by
    simpa only [mem_singleton.mp hG] using hF
  have hasymp := family_progression_power_free hfam hk le_rfl (Nat.coprime_one_right 1)
  rw [primeDensity_singleton_one F (by omega) 1] at hasymp
  refine ⟨singlePrimeDensity_hasProd hF hk, ?_, ?_⟩
  · simpa only [singlePrimeCount_eq_familyPrimeCount F k 1] using hasymp.1
  · simpa only [singlePrimeCount_eq_familyPrimeCount F k 1] using hasymp.2

/-- Unconditional squarefree prime-argument density limit for an arbitrary $\mathbb{Q}$-separable
polynomial $F \in \mathbb{Z}[X]$, stated directly in terms of Mathlib's `Squarefree` predicate. -/
theorem prime_squarefree_values {F : ℤ[X]} (hF : (F.map (algebraMap ℤ ℚ)).Separable) :
    HasProd (fun p : Nat.Primes =>
      1 - (coprimeRootCount F (p.val ^ 2) : ℝ) / ((p.val ^ 2).totient : ℝ))
      (singlePrimeDensity F 2) ∧
    Tendsto (fun N : ℕ =>
      (#(N.primesLE.filter fun p : ℕ => Squarefree (F.eval (p : ℤ))) : ℝ) /
        (N.primeCounting : ℝ))
      atTop (𝓝 (singlePrimeDensity F 2)) ∧
    Tendsto (fun N : ℕ =>
      (#(N.primesLE.filter fun p : ℕ => Squarefree (F.eval (p : ℤ))) : ℝ) /
        ((N : ℝ) / log (N : ℝ)))
      atTop (𝓝 (singlePrimeDensity F 2)) := by
  simpa only [singlePrimeCount, free_two, value, Int.squarefree_natAbs] using
    prime_power_free (F := F) (hF : Simple F) (le_refl 2)

/-- Sharp local-to-global dichotomy for squarefree values of an arbitrary $\mathbb{Q}$-separable
polynomial $F \in \mathbb{Z}[X]$ at prime arguments. The `Subsingleton` bound when
`singlePrimeDensity F 2 = 0` is sharp (attained for example by $F(X) = X^2 - 1$ at $p = 2$). -/
theorem prime_squarefree_dichotomy {F : ℤ[X]} (hF : (F.map (algebraMap ℤ ℚ)).Separable) :
    0 ≤ singlePrimeDensity F 2 ∧
    (singlePrimeDensity F 2 = 0 →
      {p : ℕ | p.Prime ∧ Squarefree (F.eval (p : ℤ))}.Subsingleton) ∧
    (0 < singlePrimeDensity F 2 ↔
      {p : ℕ | p.Prime ∧ Squarefree (F.eval (p : ℤ))}.Infinite) ∧
    (0 < singlePrimeDensity F 2 ↔
      ∃ p₁ p₂ : ℕ, p₁ ≠ p₂ ∧ p₁.Prime ∧ p₂.Prime ∧
        Squarefree (F.eval (p₁ : ℤ)) ∧ Squarefree (F.eval (p₂ : ℤ))) ∧
    (0 < singlePrimeDensity F 2 ↔
      ∀ ℓ : Nat.Primes, ∃ n : ℕ, n.Coprime ℓ.val ∧ ¬ ((ℓ.val : ℤ) ^ 2) ∣ F.eval (n : ℤ)) := by
  have hfam : ∀ G ∈ ({F} : Finset ℤ[X]), Simple G :=
    fun _ hG => (mem_singleton.mp hG) ▸ hF
  have hdich := family_progression_positivity_dichotomy hfam (le_refl 2) le_rfl
    (Nat.coprime_one_right 1)
  rw [primeDensity_singleton_one F (by omega) 1] at hdich
  have hset : {p : ℕ | p.Prime ∧ p ≡ 1 [MOD 1] ∧ ∀ G ∈ ({F} : Finset ℤ[X]), Free 2 (value G p)} =
      {p : ℕ | p.Prime ∧ Squarefree (F.eval (p : ℤ))} := by
    ext p
    simp [Nat.modEq_one, free_two, value, Int.squarefree_natAbs]
  have htwo : (∃ p₁ p₂ : ℕ, p₁ ≠ p₂ ∧ p₁.Prime ∧ p₂.Prime ∧ p₁ ≡ 1 [MOD 1] ∧ p₂ ≡ 1 [MOD 1] ∧
      (∀ G ∈ ({F} : Finset ℤ[X]), Free 2 (value G p₁)) ∧
      (∀ G ∈ ({F} : Finset ℤ[X]), Free 2 (value G p₂))) ↔
      (∃ p₁ p₂ : ℕ, p₁ ≠ p₂ ∧ p₁.Prime ∧ p₂.Prime ∧
        Squarefree (F.eval (p₁ : ℤ)) ∧ Squarefree (F.eval (p₂ : ℤ))) := by
    simp [Nat.modEq_one, free_two, value, Int.squarefree_natAbs]
  have hloc : (∀ ℓ : Nat.Primes,
      ∃ n : ℕ, n.Coprime ℓ.val ∧ n ≡ 1 [MOD 1] ∧ ∀ G ∈ ({F} : Finset ℤ[X]), ¬ ℓ.val ^ 2 ∣ value G n) ↔
      (∀ ℓ : Nat.Primes, ∃ n : ℕ, n.Coprime ℓ.val ∧ ¬ ((ℓ.val : ℤ) ^ 2) ∣ F.eval (n : ℤ)) := by
    refine forall_congr' fun ℓ => exists_congr fun n => ?_
    have hdvd : ℓ.val ^ 2 ∣ value F n ↔ ((ℓ.val : ℤ) ^ 2) ∣ F.eval (n : ℤ) := by
      rw [value, ← Int.natCast_dvd, Nat.cast_pow]
    simp [Nat.modEq_one, hdvd]
  simpa only [hset, htwo, hloc] using hdich

end PrimePolynomialPowerFree
