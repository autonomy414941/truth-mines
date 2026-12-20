import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import TruthMines.DegreeTwoIndexTwoManin.LocalDensities

/-!
# GCD Stratification, Double Möbius Truncation, and Power-Saving Tail Estimates

This module stratifies `chartPoints d B` (`Torsor.lean`) by the anticanonical greatest common
divisor `G = chartGcd d X = gcd(X₀ |X₁|, (X₀² - d X₂²)²) ≥ 1`, applies double Möbius inversion to
resolve both `gcd(X₀ |X₁| / G, (X₀² - d X₂²)² / G) = 1` (variable `h`) and `IsPrimTriple X`
(variable `k`), and truncates the triple sum to the main sieve box

`1 ≤ G ≤ cutoffTG B = ⌊B^{1/32}⌋₊`,
`1 ≤ h ≤ cutoffTh B = ⌊B^{1/224}⌋₊`,
`1 ≤ k ≤ cutoffTk B = ⌊B^{1/28}⌋₊`,

proving an unconditional `O_d(B^{3/2 - 1/800})` bound on all three truncation tails for every
non-square integer `d : ℤ`.
-/

open Finset Real ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

noncomputable section

namespace DegreeTwoIndexTwoManin

/-! ### Sieve Cutoffs and Truncated Triple Möbius Sum -/

/-- Anticanonical gcd cutoff `T_G = ⌊B^{1/32}⌋₊`. -/
def cutoffTG (B : ℝ) : ℕ :=
  Nat.floor (B ^ ((1 : ℝ) / 32))

/-- Secondary gcd-Möbius cutoff `T_h = ⌊B^{1/224}⌋₊`. -/
def cutoffTh (B : ℝ) : ℕ :=
  Nat.floor (B ^ ((1 : ℝ) / 224))

/-- Primitivity Möbius cutoff `T_k = ⌊B^{1/28}⌋₊`. -/
def cutoffTk (B : ℝ) : ℕ :=
  Nat.floor (B ^ ((1 : ℝ) / 28))

/-- Raw integer lattice points `(X₀, X₁, X₂) ∈ ℤ_{>0} × ℤ_{≠0} × ℤ` satisfying
`chartNum d X ≤ G B²`, `M ∣ X₀ |X₁|`, `M ∣ (X₀² - d X₂²)²`, and `k ∣ gcd(X₀, |X₁|, |X₂|)`. -/
def rawLatticeSet (d : ℤ) (B : ℝ) (G M k : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (chartBox B).filter fun X =>
    0 < X.1 ∧ X.2.1 ≠ 0 ∧
    (chartNum d X : ℝ) ≤ (G : ℝ) * B ^ 2 ∧
    M ∣ X.1.natAbs * X.2.1.natAbs ∧
    M ∣ (X.1 ^ 2 - d * X.2.2 ^ 2).natAbs ^ 2 ∧
    k ∣ X.1.natAbs ∧ k ∣ X.2.1.natAbs ∧ k ∣ X.2.2.natAbs

/-- Primitive integer triples in `rawLatticeSet d B G M 1`. -/
def primDivSet (d : ℤ) (B : ℝ) (G M : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (rawLatticeSet d B G M 1).filter IsPrimTriple

/-- Truncated triple Möbius sieve sum approximating `#(chartPoints d B)`. -/
def truncSieveSum (d : ℤ) (B : ℝ) : ℝ :=
  ∑ G ∈ Finset.Icc 1 (cutoffTG B),
    ∑ h ∈ Finset.Icc 1 (cutoffTh B),
      ∑ k ∈ Finset.Icc 1 (cutoffTk B),
        (μ h : ℝ) * (μ k : ℝ) * (#(rawLatticeSet d B G (G * h) k) : ℝ)

/-! ### Section 1: Möbius Identity, Explicit `O_ε(n^ε)` Divisor Bound, and Cone Weight Series -/

lemma moebius_sum_divisors_eq {n : ℕ} (_hn : 1 ≤ n) :
    ∑ a ∈ n.divisors, (μ a : ℝ) = if n = 1 then 1 else 0 := by
  have h1 : (μ * (zeta : ArithmeticFunction ℤ)) n = (1 : ArithmeticFunction ℤ) n := by
    rw [moebius_mul_coe_zeta]
  rw [coe_mul_zeta_apply, one_apply] at h1
  have hcast : (((∑ i ∈ n.divisors, μ i : ℤ)) : ℝ) = ((if n = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) :=
    congrArg Int.cast h1
  push_cast at hcast
  simpa using hcast

private lemma card_divisors_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    #((a * b).divisors) ≤ #(a.divisors) * #(b.divisors) := by
  rw [← Finset.card_product]
  let f : ℕ → ℕ × ℕ := fun k => (Nat.gcd k a, k / Nat.gcd k a)
  refine Finset.card_le_card_of_injOn f (fun k hk => ?_) (fun k₁ _ k₂ _ hfeq => ?_)
  · simp only [Finset.mem_coe] at hk ⊢
    rw [Nat.mem_divisors] at hk
    rcases hk with ⟨hkab, _⟩
    have hg_pos : 0 < Nat.gcd k a := Nat.gcd_pos_of_pos_right k ha
    have hg_dvd_k : Nat.gcd k a ∣ k := Nat.gcd_dvd_left k a
    have hg_dvd_a : Nat.gcd k a ∣ a := Nat.gcd_dvd_right k a
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
    refine ⟨⟨hg_dvd_a, by omega⟩, ⟨?_, by omega⟩⟩
    have hcop : Nat.Coprime (k / Nat.gcd k a) (a / Nat.gcd k a) :=
      Nat.coprime_div_gcd_div_gcd hg_pos
    have hmul_dvd : (k / Nat.gcd k a) ∣ (a / Nat.gcd k a) * b := by
      rcases hkab with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc Nat.gcd k a * ((a / Nat.gcd k a) * b)
          = (Nat.gcd k a * (a / Nat.gcd k a)) * b := by ring
        _ = a * b := by rw [Nat.mul_div_cancel' hg_dvd_a]
        _ = k * q := hq
        _ = (Nat.gcd k a * (k / Nat.gcd k a)) * q := by rw [Nat.mul_div_cancel' hg_dvd_k]
        _ = Nat.gcd k a * ((k / Nat.gcd k a) * q) := by ring
    exact hcop.dvd_of_dvd_mul_left hmul_dvd
  · have h1 : (f k₁).1 = (f k₂).1 := congrArg Prod.fst hfeq
    have h2 : (f k₁).2 = (f k₂).2 := congrArg Prod.snd hfeq
    dsimp [f] at h1 h2
    calc k₁ = Nat.gcd k₁ a * (k₁ / Nat.gcd k₁ a) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      _ = Nat.gcd k₂ a * (k₂ / Nat.gcd k₂ a) := by rw [h2, h1]
      _ = k₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

private lemma card_divisors_prime_pow_le {p : ℕ} (hp : p.Prime) (e : ℕ) :
    #((p ^ e).divisors) ≤ e + 1 := by
  have hsub : (p ^ e).divisors ⊆ (Finset.range (e + 1)).image (fun j => p ^ j) := by
    intro k hk
    rw [Nat.mem_divisors] at hk
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hk.1
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
  calc #((p ^ e).divisors)
      ≤ #((Finset.range (e + 1)).image (fun j => p ^ j)) := Finset.card_le_card hsub
    _ ≤ #(Finset.range (e + 1)) := Finset.card_image_le
    _ = e + 1 := Finset.card_range (e + 1)

private lemma exists_max_prime_pow_dvd {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    ∃ e m : ℕ, n = p ^ e * m ∧ 1 ≤ m ∧ ¬ (p ∣ m) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨k, rfl⟩
      have hk_pos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at hn
        · exact hk
      have hk_lt : k < p * k := lt_mul_of_one_lt_left hk_pos hp.one_lt
      obtain ⟨e, m, hkm, hm_pos, hp_ndvd⟩ := ih k hk_lt hk_pos
      refine ⟨e + 1, m, ?_, hm_pos, hp_ndvd⟩
      rw [hkm, pow_succ']; ring
    · exact ⟨0, n, by simp, hn, hdvd⟩

private lemma finset_one_le_prod_real {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ x ∈ s, f x := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    nlinarith

private lemma finset_prod_le_prod_of_subset_real {α : Type*} [DecidableEq α]
    {s t : Finset α} (hst : s ⊆ t) (f : α → ℝ) (hf : ∀ x ∈ t, 1 ≤ f x) :
    (∏ x ∈ s, f x) ≤ ∏ x ∈ t, f x := by
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  rw [← hunion, Finset.prod_union Finset.disjoint_sdiff]
  have h1 : 0 ≤ ∏ x ∈ s, f x :=
    le_trans zero_le_one (finset_one_le_prod_real s f (fun x hx => hf x (hst hx)))
  have h2 : 1 ≤ ∏ x ∈ t \ s, f x :=
    finset_one_le_prod_real (t \ s) f (fun x hx => hf x (Finset.sdiff_subset hx))
  nlinarith

/-- Explicit `O_ε(n^ε)` divisor bound: for every `ε > 0`, there exists `C ≥ 1` such that
`#(n.divisors) ≤ C * n^ε` for all `n ≥ 1`. -/
lemma card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (#(n.divisors) : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set P₀ : ℕ := max 2 (Nat.ceil ((2 : ℝ) ^ (1 / ε)))
  let S₀ : Finset ℕ := (Finset.range (P₀ + 1)).filter Nat.Prime
  let f : ℕ → ℝ := fun p => 1 + 1 / (ε * Real.log (p : ℝ))
  have hf_ge1 : ∀ p ∈ S₀, 1 ≤ f p := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hlog_pos : 0 < Real.log (p : ℝ) :=
      Real.log_pos (by exact_mod_cast hp_prime.one_lt)
    dsimp [f]
    have : 0 ≤ 1 / (ε * Real.log (p : ℝ)) := by positivity
    linarith
  refine ⟨∏ p ∈ S₀, f p, finset_one_le_prod_real S₀ f hf_ge1, ?_⟩
  suffices hmain : ∀ n : ℕ, 1 ≤ n →
      (#(n.divisors) : ℝ) ≤ (∏ p ∈ S₀.filter (· ∣ n), f p) * (n : ℝ) ^ ε by
    intro n hn
    calc (#(n.divisors) : ℝ)
        ≤ (∏ p ∈ S₀.filter (· ∣ n), f p) * (n : ℝ) ^ ε := hmain n hn
      _ ≤ (∏ p ∈ S₀, f p) * (n : ℝ) ^ ε := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          exact finset_prod_le_prod_of_subset_real (Finset.filter_subset _ _) f hf_ge1
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn_gt1
    · simp
      exact finset_one_le_prod_real _ f (fun p hp => hf_ge1 p (Finset.mem_filter.mp hp).1)
    · set p : ℕ := n.minFac
      have hp_prime : p.Prime := Nat.minFac_prime hn_gt1.ne'
      have hp_dvd_n : p ∣ n := Nat.minFac_dvd n
      obtain ⟨e, m, hnm, hm_pos, hp_ndvd_m⟩ := exists_max_prime_pow_dvd hp_prime hn
      have he_pos : 1 ≤ e := by
        rcases Nat.eq_zero_or_pos e with rfl | he
        · simp at hnm; subst hnm; exact (hp_ndvd_m hp_dvd_n).elim
        · exact he
      have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp_prime.one_lt (by omega)
      have hm_lt : m < n := by
        rw [hnm]
        exact lt_mul_of_one_lt_left hm_pos hpe_gt1
      have hih_m := ih m hm_lt hm_pos
      have hdiv_le : (#(n.divisors) : ℝ) ≤ ((e : ℝ) + 1) * (#(m.divisors) : ℝ) := by
        rw [hnm]
        have h1 := card_divisors_mul_le (Nat.one_le_pow e p hp_prime.pos) hm_pos
        have h2 := card_divisors_prime_pow_le hp_prime e
        have hle_nat : #((p ^ e * m).divisors) ≤ (e + 1) * #(m.divisors) :=
          le_trans h1 (Nat.mul_le_mul_right _ h2)
        exact_mod_cast hle_nat
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have hpe_rpow : (((p ^ e : ℕ) : ℝ)) ^ ε = ((p : ℝ) ^ ε) ^ e := by
        push_cast
        rw [← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul hp_pos.le, mul_comm,
          Real.rpow_mul hp_pos.le, Real.rpow_natCast]
      have hn_rpow : (n : ℝ) ^ ε = (((p ^ e : ℕ) : ℝ) ^ ε) * (m : ℝ) ^ ε := by
        rw [hnm, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      by_cases hpP : p ≤ P₀
      · have hp_mem_S₀ : p ∈ S₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpP), hp_prime⟩
        have hp_mem_fn : p ∈ S₀.filter (· ∣ n) :=
          Finset.mem_filter.mpr ⟨hp_mem_S₀, hp_dvd_n⟩
        have hsub_filt : S₀.filter (· ∣ m) ⊆ (S₀.filter (· ∣ n)).erase p := by
          intro q hq
          rw [Finset.mem_erase, Finset.mem_filter]
          rw [Finset.mem_filter] at hq
          refine ⟨fun hqp => hp_ndvd_m (hqp ▸ hq.2), hq.1, ?_⟩
          rw [hnm]; exact dvd_mul_of_dvd_right hq.2 _
        have hprod_le : f p * (∏ q ∈ S₀.filter (· ∣ m), f q) ≤
            ∏ q ∈ S₀.filter (· ∣ n), f q := by
          rw [← Finset.mul_prod_erase (S₀.filter (· ∣ n)) f hp_mem_fn]
          refine mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one (hf_ge1 p hp_mem_S₀))
          exact finset_prod_le_prod_of_subset_real hsub_filt f
            (fun q hq => hf_ge1 q (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1)
        have he_bound : ((e : ℝ) + 1) ≤ f p * (((p ^ e : ℕ) : ℝ) ^ ε) := by
          have hlog_pos : 0 < Real.log (p : ℝ) :=
            Real.log_pos (by exact_mod_cast hp_prime.one_lt)
          set η : ℝ := ε * Real.log (p : ℝ)
          have hη_pos : 0 < η := mul_pos hε hlog_pos
          have hexp_eq : Real.exp (η * (e : ℝ)) = (((p ^ e : ℕ) : ℝ) ^ ε) := by
            rw [hpe_rpow, Real.rpow_def_of_pos hp_pos, ← Real.exp_nat_mul]
            congr 1; dsimp [η]; ring
          have hexp_ge : η * (e : ℝ) + 1 ≤ (((p ^ e : ℕ) : ℝ) ^ ε) := by
            rw [← hexp_eq]; exact Real.add_one_le_exp (η * (e : ℝ))
          have hpe_ge1 : (1 : ℝ) ≤ (((p ^ e : ℕ) : ℝ) ^ ε) := by
            linarith [mul_nonneg hη_pos.le (Nat.cast_nonneg (α := ℝ) e)]
          have he_div : (e : ℝ) ≤ (1 / η) * (((p ^ e : ℕ) : ℝ) ^ ε) := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀ hη_pos, mul_comm]
            linarith
          calc (e : ℝ) + 1
              ≤ (1 / η) * (((p ^ e : ℕ) : ℝ) ^ ε) + (((p ^ e : ℕ) : ℝ) ^ ε) :=
                add_le_add he_div hpe_ge1
            _ = f p * (((p ^ e : ℕ) : ℝ) ^ ε) := by dsimp [f, η]; ring
        calc (#(n.divisors) : ℝ)
            ≤ ((e : ℝ) + 1) * (#(m.divisors) : ℝ) := hdiv_le
          _ ≤ (f p * (((p ^ e : ℕ) : ℝ) ^ ε)) *
                ((∏ q ∈ S₀.filter (· ∣ m), f q) * (m : ℝ) ^ ε) :=
              mul_le_mul he_bound hih_m (Nat.cast_nonneg _)
                (mul_nonneg (le_trans zero_le_one (hf_ge1 p hp_mem_S₀))
                  (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          _ = (f p * ∏ q ∈ S₀.filter (· ∣ m), f q) * (n : ℝ) ^ ε := by
              rw [hn_rpow]; ring
          _ ≤ (∏ q ∈ S₀.filter (· ∣ n), f q) * (n : ℝ) ^ ε :=
              mul_le_mul_of_nonneg_right hprod_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · have hp_gt : P₀ < p := lt_of_not_ge hpP
        have hsub_filt : S₀.filter (· ∣ m) ⊆ S₀.filter (· ∣ n) := by
          intro q hq
          rw [Finset.mem_filter] at hq ⊢
          exact ⟨hq.1, by rw [hnm]; exact dvd_mul_of_dvd_right hq.2 _⟩
        have hprod_le : (∏ q ∈ S₀.filter (· ∣ m), f q) ≤ ∏ q ∈ S₀.filter (· ∣ n), f q :=
          finset_prod_le_prod_of_subset_real hsub_filt f
            (fun q hq => hf_ge1 q (Finset.mem_filter.mp hq).1)
        have hp_eps_ge2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
          have hp_ge_ceil : Nat.ceil ((2 : ℝ) ^ (1 / ε)) ≤ p :=
            le_trans (le_max_right _ _) hp_gt.le
          have hp_ge_pow : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) :=
            le_trans (Nat.le_ceil _) (by exact_mod_cast hp_ge_ceil)
          calc (2 : ℝ)
              = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
                rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε.ne',
                  Real.rpow_one]
            _ ≤ (p : ℝ) ^ ε :=
                Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hp_ge_pow hε.le
        have he_two : (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
          have hnat : ∀ t : ℕ, t + 1 ≤ 2 ^ t := by
            intro t
            induction t with
            | zero => norm_num
            | succ k ihk =>
              have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
              rw [pow_succ]
              omega
          exact_mod_cast hnat e
        have he_bound : (e : ℝ) + 1 ≤ (((p ^ e : ℕ) : ℝ) ^ ε) := by
          rw [hpe_rpow]
          exact le_trans he_two (pow_le_pow_left₀ (by norm_num) hp_eps_ge2 e)
        calc (#(n.divisors) : ℝ)
            ≤ ((e : ℝ) + 1) * (#(m.divisors) : ℝ) := hdiv_le
          _ ≤ (((p ^ e : ℕ) : ℝ) ^ ε) *
                ((∏ q ∈ S₀.filter (· ∣ m), f q) * (m : ℝ) ^ ε) :=
              mul_le_mul he_bound hih_m (Nat.cast_nonneg _)
                (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = (∏ q ∈ S₀.filter (· ∣ m), f q) * (n : ℝ) ^ ε := by
              rw [hn_rpow]; ring
          _ ≤ (∏ q ∈ S₀.filter (· ∣ n), f q) * (n : ℝ) ^ ε :=
              mul_le_mul_of_nonneg_right hprod_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Exponents `θ = 5/8 + 1/9600`, `α = (1 + 2θ)/3 = 3/4 + 1/14400`, `β = 2θ = 5/4 + 1/4800`
used in the unified geometric-mean height bound. -/
def coneExpAlpha : ℝ := 10801 / 14400
def coneExpBeta : ℝ := 6001 / 4800

lemma min_geometric_mean_cone {Λ X₀ H Y₁ : ℝ}
    (hΛ : 0 ≤ Λ) (hX₀ : 0 < X₀) (hH : 0 < H) (hY₁ : 0 ≤ Y₁)
    (h1 : X₀ * Y₁ * H ^ 2 ≤ Λ) (h2 : X₀ * Y₁ ^ 3 ≤ Λ) :
    Y₁ ≤ Λ ^ coneExpAlpha / (X₀ ^ coneExpAlpha * H ^ coneExpBeta) := by
  rcases eq_or_lt_of_le hY₁ with rfl | hY₁_pos
  · positivity
  · have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by positivity) h1
    set θ : ℝ := 6001 / 9600
    have hθ_pos : 0 < θ := by norm_num
    have h1θ_pos : 0 < (1 - θ) / 3 := by norm_num
    have hb1 : Y₁ ≤ Λ / (X₀ * H ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hb2 : Y₁ ^ 3 ≤ Λ / X₀ := by
      rw [le_div_iff₀ hX₀]
      linarith
    have hp1 : Y₁ ^ θ ≤ (Λ / (X₀ * H ^ 2)) ^ θ :=
      Real.rpow_le_rpow hY₁_pos.le hb1 hθ_pos.le
    have hp2 : (Y₁ ^ 3) ^ ((1 - θ) / 3) ≤ (Λ / X₀) ^ ((1 - θ) / 3) :=
      Real.rpow_le_rpow (by positivity) hb2 h1θ_pos.le
    have hlhs : Y₁ ^ θ * (Y₁ ^ 3) ^ ((1 - θ) / 3) = Y₁ := by
      rw [← Real.rpow_natCast Y₁ 3, ← Real.rpow_mul hY₁_pos.le, ← Real.rpow_add hY₁_pos]
      have hexp : θ + (3 : ℕ) * ((1 - θ) / 3) = 1 := by push_cast; ring
      rw [hexp, Real.rpow_one]
    have hrhs : (Λ / (X₀ * H ^ 2)) ^ θ * (Λ / X₀) ^ ((1 - θ) / 3) =
        Λ ^ coneExpAlpha / (X₀ ^ coneExpAlpha * H ^ coneExpBeta) := by
      rw [Real.div_rpow hΛ_pos.le (by positivity),
        Real.mul_rpow hX₀.le (by positivity),
        ← Real.rpow_natCast H 2, ← Real.rpow_mul hH.le,
        Real.div_rpow hΛ_pos.le hX₀.le]
      have hH_pow : H ^ ((2 : ℕ) * θ) = H ^ coneExpBeta := by
        congr 1; dsimp [θ, coneExpBeta]; norm_num
      rw [hH_pow]
      have hΛ_pow : Λ ^ θ * Λ ^ ((1 - θ) / 3) = Λ ^ coneExpAlpha := by
        rw [← Real.rpow_add hΛ_pos]; congr 1; dsimp [θ, coneExpAlpha]; norm_num
      have hX_pow : X₀ ^ θ * X₀ ^ ((1 - θ) / 3) = X₀ ^ coneExpAlpha := by
        rw [← Real.rpow_add hX₀]; congr 1; dsimp [θ, coneExpAlpha]; norm_num
      have hX_ne1 : X₀ ^ θ ≠ 0 := (Real.rpow_pos_of_pos hX₀ _).ne'
      have hX_ne2 : X₀ ^ ((1 - θ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hX₀ _).ne'
      have hH_ne : H ^ coneExpBeta ≠ 0 := (Real.rpow_pos_of_pos hH _).ne'
      calc Λ ^ θ / (X₀ ^ θ * H ^ coneExpBeta) * (Λ ^ ((1 - θ) / 3) / X₀ ^ ((1 - θ) / 3))
          = (Λ ^ θ * Λ ^ ((1 - θ) / 3)) / ((X₀ ^ θ * X₀ ^ ((1 - θ) / 3)) * H ^ coneExpBeta) := by
            field_simp [hX_ne1, hX_ne2, hH_ne]
        _ = Λ ^ coneExpAlpha / (X₀ ^ coneExpAlpha * H ^ coneExpBeta) := by
            rw [hΛ_pow, hX_pow]
    calc Y₁ = Y₁ ^ θ * (Y₁ ^ 3) ^ ((1 - θ) / 3) := hlhs.symm
      _ ≤ (Λ / (X₀ * H ^ 2)) ^ θ * (Λ / X₀) ^ ((1 - θ) / 3) :=
          mul_le_mul hp1 hp2 (by positivity) (by positivity)
      _ = Λ ^ coneExpAlpha / (X₀ ^ coneExpAlpha * H ^ coneExpBeta) := hrhs

private lemma rpow_step_lower_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {n : ℕ} (hn : 1 ≤ n) :
    γ * (n : ℝ) ^ (γ - 1) ≤ (n : ℝ) ^ γ - ((n - 1 : ℕ) : ℝ) ^ γ := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [Real.zero_rpow hγ0.ne']
    linarith
  · have ha_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast this
    have hab : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by
      have : n - 1 < n := by omega
      exact_mod_cast this
    have hsub_one : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have : (n - 1 : ℕ) + 1 = n := by omega
      have hcast : (((n - 1 : ℕ) + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast this
      push_cast at hcast
      linarith
    have hcont : ContinuousOn (fun x : ℝ => x ^ γ) (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
      intro x hx
      have hx_ne : x ≠ 0 := (lt_of_lt_of_le ha_pos hx.1).ne'
      exact (Real.continuousAt_rpow_const x γ (Or.inl hx_ne)).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo ((n - 1 : ℕ) : ℝ) (n : ℝ),
        HasDerivAt (fun t : ℝ => t ^ γ) (γ * x ^ (γ - 1)) x := by
      intro x hx
      have hx_ne : x ≠ 0 := (lt_trans ha_pos hx.1).ne'
      exact Real.hasDerivAt_rpow_const (Or.inl hx_ne)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ γ)
      (fun x => γ * x ^ (γ - 1)) hab hcont hderiv
    rw [hsub_one, div_one] at hslope
    rw [← hslope]
    refine mul_le_mul_of_nonneg_left ?_ hγ0.le
    have hc_pos : 0 < c := lt_trans ha_pos hc.1
    have h1γ_pos : 0 < 1 - γ := by linarith
    have hinv_le : (n : ℝ) ^ (-(1 - γ)) ≤ c ^ (-(1 - γ)) := by
      rw [Real.rpow_neg (le_trans hc_pos.le hc.2.le), Real.rpow_neg hc_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos _)
        (Real.rpow_le_rpow hc_pos.le hc.2.le h1γ_pos.le)
    simpa [neg_sub] using hinv_le

lemma sum_Icc_rpow_neg_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    ∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ (-α) ≤ (1 / (1 - α)) * (k : ℝ) ^ (1 - α) := by
  set γ : ℝ := 1 - α
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hγ1 : γ < 1 := by dsimp [γ]; linarith
  have hterm : ∀ n ∈ Finset.Icc 1 k,
      γ * (n : ℝ) ^ (-α) ≤ (n : ℝ) ^ γ - ((n - 1 : ℕ) : ℝ) ^ γ := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have h := rpow_step_lower_bound hγ0 hγ1 hn1
    have hexp : γ - 1 = -α := by dsimp [γ]; ring
    rwa [hexp] at h
  have hsum_le : γ * ∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ (-α) ≤
      ∑ n ∈ Finset.Icc 1 k, ((n : ℝ) ^ γ - ((n - 1 : ℕ) : ℝ) ^ γ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have htele : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) ^ γ - ((n - 1 : ℕ) : ℝ) ^ γ) = (M : ℝ) ^ γ := by
    intro M
    induction M with
    | zero =>
      simp [Real.zero_rpow hγ0.ne']
    | succ m ihm =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ihm]
      simp
  rw [htele k] at hsum_le
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hγ0, mul_comm]
  exact hsum_le

/-- Uniform finite bound on `∑_{1 ≤ n ≤ N} ∑_{-N ≤ m ≤ N} 1 / (n^α max(n, |m|)^β)`. -/
lemma exists_sum_2d_cone_weight_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ,
      (∑ n ∈ Finset.Icc 1 N,
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          1 / ((n : ℝ) ^ coneExpAlpha * ((max n m.natAbs : ℕ) : ℝ) ^ coneExpBeta)) ≤ C := by
  have hα0 : 0 < coneExpAlpha := by unfold coneExpAlpha; norm_num
  have hα1 : coneExpAlpha < 1 := by unfold coneExpAlpha; norm_num
  set p : ℝ := 3601 / 3600
  have hp_gt1 : 1 < p := by dsimp [p]; norm_num
  have hsum_p : Summable fun k : ℕ => ((k : ℝ) ^ p)⁻¹ :=
    Real.summable_nat_rpow_inv.mpr hp_gt1
  set S_p : ℝ := ∑' k : ℕ, ((k : ℝ) ^ p)⁻¹
  have hSp_nn : 0 ≤ S_p := tsum_nonneg fun k => by positivity
  set K : ℝ := 1 / (1 - coneExpAlpha)
  have hK_pos : 0 < K := by dsimp [K]; unfold coneExpAlpha; norm_num
  refine ⟨max 1 ((3 + 2 * K) * S_p), le_max_left _ _, fun N => ?_⟩
  refine le_trans ?_ (le_max_right 1 ((3 + 2 * K) * S_p))
  have hterm_eq : ∀ (n : ℕ) (m : ℤ), 1 ≤ n →
      1 / ((n : ℝ) ^ coneExpAlpha * ((max n m.natAbs : ℕ) : ℝ) ^ coneExpBeta) ≤
        (if m.natAbs ≤ n then 1 / ((n : ℝ) ^ (coneExpAlpha + coneExpBeta)) else 0) +
        (if n ≤ m.natAbs ∧ 1 ≤ m.natAbs then
          (n : ℝ) ^ (-coneExpAlpha) * (m.natAbs : ℝ) ^ (-coneExpBeta) else 0) := by
    intro n m hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rcases le_or_gt m.natAbs n with hle | hgt
    · have hmax : max n m.natAbs = n := Nat.max_eq_left hle
      rw [hmax]
      simp only [hle, ↓reduceIte]
      have h1 : 1 / ((n : ℝ) ^ coneExpAlpha * (n : ℝ) ^ coneExpBeta) =
          1 / ((n : ℝ) ^ (coneExpAlpha + coneExpBeta)) := by
        rw [Real.rpow_add hn_pos]
      rw [h1]
      have hnn : 0 ≤ (if n ≤ m.natAbs ∧ 1 ≤ m.natAbs then
          (n : ℝ) ^ (-coneExpAlpha) * (m.natAbs : ℝ) ^ (-coneExpBeta) else 0) := by
        split_ifs <;> positivity
      linarith
    · have hmax : max n m.natAbs = m.natAbs := Nat.max_eq_right hgt.le
      have hm_pos : 1 ≤ m.natAbs := le_trans hn hgt.le
      have hm_rpos : (0 : ℝ) < (m.natAbs : ℝ) := Nat.cast_pos.mpr hm_pos
      have hnle : ¬ (m.natAbs ≤ n) := not_le.mpr hgt
      rw [hmax]
      simp only [hnle, hgt.le, hm_pos, and_self, ↓reduceIte, zero_add]
      rw [Real.rpow_neg hn_pos.le, Real.rpow_neg hm_rpos.le, one_div, mul_inv]
  calc ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          1 / ((n : ℝ) ^ coneExpAlpha * ((max n m.natAbs : ℕ) : ℝ) ^ coneExpBeta)
      ≤ ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((if m.natAbs ≤ n then 1 / ((n : ℝ) ^ (coneExpAlpha + coneExpBeta)) else 0) +
           (if n ≤ m.natAbs ∧ 1 ≤ m.natAbs then
             (n : ℝ) ^ (-coneExpAlpha) * (m.natAbs : ℝ) ^ (-coneExpBeta) else 0)) := by
        refine Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m _ => ?_
        exact hterm_eq n m (Finset.mem_Icc.mp hn).1
    _ = (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          if m.natAbs ≤ n then 1 / ((n : ℝ) ^ (coneExpAlpha + coneExpBeta)) else 0) +
        (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          if n ≤ m.natAbs ∧ 1 ≤ m.natAbs then
            (n : ℝ) ^ (-coneExpAlpha) * (m.natAbs : ℝ) ^ (-coneExpBeta) else 0) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ 3 * S_p + (2 * K) * S_p := by
        refine add_le_add ?_ ?_
        · have hpart1 : ∀ n ∈ Finset.Icc 1 N,
              (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                if m.natAbs ≤ n then 1 / ((n : ℝ) ^ (coneExpAlpha + coneExpBeta)) else 0) ≤
                3 * ((n : ℝ) ^ p)⁻¹ := by
            intro n hn
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hsub : (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun m : ℤ => m.natAbs ≤ n) ⊆
                Finset.Icc (-(n : ℤ)) (n : ℤ) := by
              intro m hm
              rw [Finset.mem_filter] at hm
              rw [Finset.mem_Icc]
              omega
            have hcard : (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
                (fun m : ℤ => m.natAbs ≤ n)).card : ℝ) ≤ 3 * (n : ℝ) := by
              have hc1 : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
                  (fun m : ℤ => m.natAbs ≤ n)).card ≤ 2 * n + 1 := by
                calc _ ≤ (Finset.Icc (-(n : ℤ)) (n : ℤ)).card := Finset.card_le_card hsub
                  _ = 2 * n + 1 := by rw [Int.card_Icc]; omega
              have hc2 : 2 * n + 1 ≤ 3 * n := by omega
              exact_mod_cast le_trans hc1 hc2
            have hexp : coneExpAlpha + coneExpBeta = 1 + p := by
              dsimp [coneExpAlpha, coneExpBeta, p]; norm_num
            calc (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
                    (fun m : ℤ => m.natAbs ≤ n)).card : ℝ) *
                    (1 / (n : ℝ) ^ (coneExpAlpha + coneExpBeta))
                ≤ (3 * (n : ℝ)) * (1 / (n : ℝ) ^ (1 + p)) := by
                  rw [hexp]
                  exact mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = 3 * ((n : ℝ) ^ p)⁻¹ := by
                  rw [Real.rpow_add hn_pos, Real.rpow_one, one_div, mul_inv]
                  field_simp [hn_pos.ne']
          calc ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                  (if m.natAbs ≤ n then 1 / ((n : ℝ) ^ (coneExpAlpha + coneExpBeta)) else 0)
              ≤ ∑ n ∈ Finset.Icc 1 N, 3 * ((n : ℝ) ^ p)⁻¹ := Finset.sum_le_sum hpart1
            _ = 3 * ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ p)⁻¹ := (Finset.mul_sum _ _ _).symm
            _ ≤ 3 * S_p :=
                mul_le_mul_of_nonneg_left
                  (hsum_p.sum_le_tsum (Finset.Icc 1 N) (fun _ _ => by positivity)) (by norm_num)
        · rw [Finset.sum_comm]
          have hm_bound :
              (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                ∑ n ∈ Finset.Icc 1 N,
                  if n ≤ m.natAbs ∧ 1 ≤ m.natAbs then
                    (n : ℝ) ^ (-coneExpAlpha) * (m.natAbs : ℝ) ^ (-coneExpBeta) else 0) ≤
              2 * ∑ k ∈ Finset.Icc 1 N,
                (∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ (-coneExpAlpha)) *
                  (k : ℝ) ^ (-coneExpBeta) := by
            have hinner : ∀ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                (∑ n ∈ Finset.Icc 1 N,
                  if n ≤ m.natAbs ∧ 1 ≤ m.natAbs then
                    (n : ℝ) ^ (-coneExpAlpha) * (m.natAbs : ℝ) ^ (-coneExpBeta) else 0) =
                if 1 ≤ m.natAbs then
                  (∑ n ∈ Finset.Icc 1 m.natAbs, (n : ℝ) ^ (-coneExpAlpha)) *
                    (m.natAbs : ℝ) ^ (-coneExpBeta)
                else 0 := by
              intro m hm
              rw [Finset.mem_Icc] at hm
              have hmN : m.natAbs ≤ N := by omega
              by_cases hm1 : 1 ≤ m.natAbs
              · simp only [hm1, ↓reduceIte]
                rw [Finset.sum_mul, ← Finset.sum_filter]
                congr 1
                ext n
                simp only [Finset.mem_filter, Finset.mem_Icc, and_true]
                omega
              · simp only [hm1, ↓reduceIte]
                refine Finset.sum_eq_zero fun n _ => ?_
                split_ifs with hh
                · exact hh.2.elim
                · rfl
            rw [Finset.sum_congr rfl hinner]
            -- Split m ∈ [-N, N] into m > 0 (k ∈ [1, N]) and m < 0 (-k for k ∈ [1, N])
            let g : ℕ → ℝ := fun k =>
              (∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ (-coneExpAlpha)) * (k : ℝ) ^ (-coneExpBeta)
            have hg_nn : ∀ k : ℕ, 0 ≤ g k := fun k =>
              mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
            have hsplit_int :
                (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), if 1 ≤ m.natAbs then g m.natAbs else 0) ≤
                  (∑ k ∈ Finset.Icc 1 N, g k) + (∑ k ∈ Finset.Icc 1 N, g k) := by
              have hsub : (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun m : ℤ => 1 ≤ m.natAbs) ⊆
                  (Finset.Icc 1 N).image (fun k : ℕ => (k : ℤ)) ∪
                    (Finset.Icc 1 N).image (fun k : ℕ => -(k : ℤ)) := by
                intro m hm
                rw [Finset.mem_filter, Finset.mem_Icc] at hm
                rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
                rcases lt_trichotomy m 0 with hneg | rfl | hpos
                · right; refine ⟨m.natAbs, Finset.mem_Icc.mpr ⟨hm.2, by omega⟩, by omega⟩
                · simp at hm
                · left; refine ⟨m.natAbs, Finset.mem_Icc.mpr ⟨hm.2, by omega⟩, by omega⟩
              have hdisj : Disjoint ((Finset.Icc 1 N).image (fun k : ℕ => (k : ℤ)))
                  ((Finset.Icc 1 N).image (fun k : ℕ => -(k : ℤ))) := by
                refine Finset.disjoint_left.mpr fun m hm1 hm2 => ?_
                rcases Finset.mem_image.mp hm1 with ⟨k1, hk1, rfl⟩
                rcases Finset.mem_image.mp hm2 with ⟨k2, hk2, heq⟩
                have hk1_pos : 1 ≤ k1 := (Finset.mem_Icc.mp hk1).1
                have hk2_pos : 1 ≤ k2 := (Finset.mem_Icc.mp hk2).1
                omega
              rw [← Finset.sum_filter]
              calc ∑ m ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun m : ℤ => 1 ≤ m.natAbs),
                      g m.natAbs
                  ≤ ∑ m ∈ (Finset.Icc 1 N).image (fun k : ℕ => (k : ℤ)) ∪
                        (Finset.Icc 1 N).image (fun k : ℕ => -(k : ℤ)), g m.natAbs :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hg_nn m.natAbs)
                _ = (∑ m ∈ (Finset.Icc 1 N).image (fun k : ℕ => (k : ℤ)), g m.natAbs) +
                      (∑ m ∈ (Finset.Icc 1 N).image (fun k : ℕ => -(k : ℤ)), g m.natAbs) :=
                    Finset.sum_union hdisj
                _ = (∑ k ∈ Finset.Icc 1 N, g k) + (∑ k ∈ Finset.Icc 1 N, g k) := by
                    have hinj1 : Set.InjOn (fun k : ℕ => (k : ℤ)) ↑(Finset.Icc 1 N) :=
                      fun _ _ _ _ h => Nat.cast_injective h
                    have hinj2 : Set.InjOn (fun k : ℕ => -(k : ℤ)) ↑(Finset.Icc 1 N) :=
                      fun _ _ _ _ h => Nat.cast_injective (neg_inj.mp h)
                    congr 1
                    · rw [Finset.sum_image hinj1]; simp
                    · rw [Finset.sum_image hinj2]; simp
            linarith
          have hk_bound : ∀ k ∈ Finset.Icc 1 N,
              (∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ (-coneExpAlpha)) * (k : ℝ) ^ (-coneExpBeta) ≤
                K * ((k : ℝ) ^ p)⁻¹ := by
            intro k hk
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
            have h1 := sum_Icc_rpow_neg_lt_one hα0 hα1 k
            calc (∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ (-coneExpAlpha)) * (k : ℝ) ^ (-coneExpBeta)
                ≤ (K * (k : ℝ) ^ (1 - coneExpAlpha)) * (k : ℝ) ^ (-coneExpBeta) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = K * (k : ℝ) ^ ((1 - coneExpAlpha) + (-coneExpBeta)) := by
                  rw [mul_assoc, ← Real.rpow_add hk_pos]
              _ = K * ((k : ℝ) ^ p)⁻¹ := by
                  have hexp : (1 - coneExpAlpha) + (-coneExpBeta) = -p := by
                    dsimp [coneExpAlpha, coneExpBeta, p]; norm_num
                  rw [hexp, Real.rpow_neg hk_pos.le]
          calc _ ≤ 2 * ∑ k ∈ Finset.Icc 1 N,
                    (∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ (-coneExpAlpha)) * (k : ℝ) ^ (-coneExpBeta) :=
                hm_bound
            _ ≤ 2 * ∑ k ∈ Finset.Icc 1 N, K * ((k : ℝ) ^ p)⁻¹ :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hk_bound) (by norm_num)
            _ = (2 * K) * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ p)⁻¹ := by
                rw [← Finset.mul_sum]; ring
            _ ≤ (2 * K) * S_p :=
                mul_le_mul_of_nonneg_left
                  (hsum_p.sum_le_tsum (Finset.Icc 1 N) (fun _ _ => by positivity)) (by positivity)
    _ = (3 + 2 * K) * S_p := by ring

/-! ### Section 2: Exact `G`/`h`/`k` Möbius Decomposition of `#(chartPoints d B)` -/

lemma chartMax3_le_of_dvd_and_chartNum_le {d : ℤ} {B : ℝ} (hB : 0 ≤ B)
    {G M : ℕ} (_hG : 1 ≤ G) (hGM : G ≤ M) {X : ℤ × ℤ × ℤ}
    (hX0 : 0 < X.1) (hX1 : X.2.1 ≠ 0)
    (hnum : (chartNum d X : ℝ) ≤ (G : ℝ) * B ^ 2)
    (hdvd1 : M ∣ X.1.natAbs * X.2.1.natAbs) :
    chartMax3 X ≤ Nat.floor (max 0 B) := by
  have ha_pos : 0 < X.1.natAbs * X.2.1.natAbs :=
    Nat.mul_pos (Int.natAbs_pos.mpr hX0.ne') (Int.natAbs_pos.mpr hX1)
  have hG_le : G ≤ X.1.natAbs * X.2.1.natAbs :=
    le_trans hGM (Nat.le_of_dvd ha_pos hdvd1)
  have ha_rpos : (0 : ℝ) < ((X.1.natAbs * X.2.1.natAbs : ℕ) : ℝ) := Nat.cast_pos.mpr ha_pos
  have hmul_le : ((X.1.natAbs * X.2.1.natAbs : ℕ) : ℝ) * ((chartMax3 X : ℝ) ^ 2) ≤
      ((X.1.natAbs * X.2.1.natAbs : ℕ) : ℝ) * B ^ 2 := by
    have h1 : X.1.natAbs * X.2.1.natAbs * (chartMax3 X) ^ 2 ≤ chartNum d X :=
      le_max_left _ _
    have h1r : ((X.1.natAbs * X.2.1.natAbs : ℕ) : ℝ) * ((chartMax3 X : ℝ) ^ 2) ≤
        (chartNum d X : ℝ) := by
      exact_mod_cast h1
    calc ((X.1.natAbs * X.2.1.natAbs : ℕ) : ℝ) * ((chartMax3 X : ℝ) ^ 2)
        ≤ (chartNum d X : ℝ) := h1r
      _ ≤ (G : ℝ) * B ^ 2 := hnum
      _ ≤ ((X.1.natAbs * X.2.1.natAbs : ℕ) : ℝ) * B ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hG_le) (sq_nonneg B)
  have hsq_le : (chartMax3 X : ℝ) ^ 2 ≤ B ^ 2 :=
    le_of_mul_le_mul_left hmul_le ha_rpos
  have hle_B : (chartMax3 X : ℝ) ≤ B := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (chartMax3 X)]
  rw [max_eq_right hB]
  exact Nat.le_floor hle_B

lemma mem_rawLatticeSet_iff {d : ℤ} {B : ℝ} (hB : 0 ≤ B)
    {G M k : ℕ} (hG : 1 ≤ G) (hGM : G ≤ M) {X : ℤ × ℤ × ℤ} :
    X ∈ rawLatticeSet d B G M k ↔
      0 < X.1 ∧ X.2.1 ≠ 0 ∧
      (chartNum d X : ℝ) ≤ (G : ℝ) * B ^ 2 ∧
      M ∣ X.1.natAbs * X.2.1.natAbs ∧
      M ∣ (X.1 ^ 2 - d * X.2.2 ^ 2).natAbs ^ 2 ∧
      k ∣ X.1.natAbs ∧ k ∣ X.2.1.natAbs ∧ k ∣ X.2.2.natAbs := by
  unfold rawLatticeSet
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have hmax_floor := chartMax3_le_of_dvd_and_chartNum_le hB hG hGM h.1 h.2.1 h.2.2.1 h.2.2.2.1
    have h0_le : X.1.natAbs ≤ Nat.floor (max 0 B) := le_trans (le_max_left _ _) hmax_floor
    have h12_le : max X.2.1.natAbs X.2.2.natAbs ≤ Nat.floor (max 0 B) :=
      le_trans (le_max_right _ _) hmax_floor
    have h1_le : X.2.1.natAbs ≤ Nat.floor (max 0 B) := le_trans (le_max_left _ _) h12_le
    have h2_le : X.2.2.natAbs ≤ Nat.floor (max 0 B) := le_trans (le_max_right _ _) h12_le
    have hX0_pos := h.1
    unfold chartBox
    simp only [Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> omega

lemma mem_primDivSet_iff {d : ℤ} {B : ℝ} (hB : 0 ≤ B)
    {G M : ℕ} (hG : 1 ≤ G) (hGM : G ≤ M) {X : ℤ × ℤ × ℤ} :
    X ∈ primDivSet d B G M ↔
      IsChartTriple X ∧ (chartNum d X : ℝ) ≤ (G : ℝ) * B ^ 2 ∧ M ∣ chartGcd d X := by
  unfold primDivSet
  rw [Finset.mem_filter, mem_rawLatticeSet_iff hB hG hGM]
  constructor
  · rintro ⟨⟨hX0, hX1, hnum, hd1, hd2, _⟩, hprim⟩
    exact ⟨⟨hX0, hX1, hprim⟩, hnum, Nat.dvd_gcd hd1 hd2⟩
  · rintro ⟨⟨hX0, hX1, hprim⟩, hnum, hdvd⟩
    refine ⟨⟨hX0, hX1, hnum, hdvd.trans (Nat.gcd_dvd_left _ _),
      hdvd.trans (Nat.gcd_dvd_right _ _), one_dvd _, one_dvd _, one_dvd _⟩, hprim⟩

lemma chartGcd_dvd_chartNum (d : ℤ) (X : ℤ × ℤ × ℤ) :
    chartGcd d X ∣ chartNum d X := by
  unfold chartNum
  rcases max_choice (X.1.natAbs * X.2.1.natAbs * (chartMax3 X) ^ 2)
      ((X.1 ^ 2 - d * X.2.2 ^ 2).natAbs ^ 2) with h1 | h2
  · rw [h1]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  · rw [h2]; exact Nat.gcd_dvd_right _ _

lemma primDivSet_subset_chartPoints {d : ℤ} {B : ℝ} (hB : 0 ≤ B)
    {G M : ℕ} (hG : 1 ≤ G) (hGM : G ≤ M) :
    primDivSet d B G M ⊆ chartPoints d B := by
  intro X hX
  rw [mem_primDivSet_iff hB hG hGM] at hX
  rcases hX with ⟨hchart, hnum, hdvd⟩
  rw [mem_chartPoints]
  refine ⟨hB, hchart, ?_⟩
  have ha_pos : 0 < X.1.natAbs * X.2.1.natAbs :=
    Nat.mul_pos (Int.natAbs_pos.mpr hchart.1.ne') (Int.natAbs_pos.mpr hchart.2.1)
  have hgcd_pos : 0 < chartGcd d X := Nat.gcd_pos_of_pos_left _ ha_pos
  have hG_le : G ≤ chartGcd d X := le_trans hGM (Nat.le_of_dvd hgcd_pos hdvd)
  have hgcd_rpos : (0 : ℝ) < (chartGcd d X : ℝ) := Nat.cast_pos.mpr hgcd_pos
  have hmul : (chartGcd d X : ℝ) * (chartHeightTwoK d X : ℝ) ≤ (chartGcd d X : ℝ) * B ^ 2 := by
    have heq : chartGcd d X * chartHeightTwoK d X = chartNum d X :=
      Nat.mul_div_cancel' (chartGcd_dvd_chartNum d X)
    have heqr : (chartGcd d X : ℝ) * (chartHeightTwoK d X : ℝ) = (chartNum d X : ℝ) := by
      exact_mod_cast heq
    calc (chartGcd d X : ℝ) * (chartHeightTwoK d X : ℝ)
        = (chartNum d X : ℝ) := heqr
      _ ≤ (G : ℝ) * B ^ 2 := hnum
      _ ≤ (chartGcd d X : ℝ) * B ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hG_le) (sq_nonneg B)
  exact le_of_mul_le_mul_left hmul hgcd_rpos

lemma norm_sq_pos_of_not_isSquare {d : ℤ} (hd : ¬ IsSquare d) {x₀ x₂ : ℤ} (hx₀ : x₀ ≠ 0) :
    1 ≤ (x₀ ^ 2 - d * x₂ ^ 2).natAbs ^ 2 := by
  have hne : x₀ ^ 2 - d * x₂ ^ 2 ≠ 0 := by
    intro h0
    have hq : ((x₀ : ℚ) ^ 2 - (d : ℚ) * (x₂ : ℚ) ^ 2) = 0 := by exact_mod_cast h0
    have hx0_q := (rat_sq_sub_mul_sq_eq_zero hd hq).1
    exact hx₀ (Int.cast_eq_zero.mp hx0_q)
  have habs_pos : 1 ≤ (x₀ ^ 2 - d * x₂ ^ 2).natAbs := Int.natAbs_pos.mpr hne
  exact Nat.one_le_pow 2 _ habs_pos

/-- Decomposition of `|#(chartPoints d B) - truncSieveSum d B|` into the three non-negative
truncation tails `E_G`, `E_h`, and `E_k` for `B ≥ 1`. -/
theorem abs_card_chartPoints_sub_truncSieveSum_le_tails {d : ℤ} (hd : ¬ IsSquare d)
    {B : ℝ} (hB : 1 ≤ B) :
    |(#(chartPoints d B) : ℝ) - truncSieveSum d B| ≤
      (∑ G ∈ Finset.Icc (cutoffTG B + 1) ((Nat.floor B) ^ 2), (#(primDivSet d B G G) : ℝ)) +
      (∑ G ∈ Finset.Icc 1 (cutoffTG B),
        ∑ h ∈ Finset.Icc (cutoffTh B + 1) (Nat.floor (B ^ 2)),
          (#(primDivSet d B G (G * h)) : ℝ)) +
      (∑ G ∈ Finset.Icc 1 (cutoffTG B),
        ∑ h ∈ Finset.Icc 1 (cutoffTh B),
          ∑ k ∈ Finset.Icc (cutoffTk B + 1) (Nat.floor B),
            (#(rawLatticeSet d B G (G * h) k) : ℝ)) := by
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hfloorB_pos : 1 ≤ Nat.floor B := Nat.le_floor (by exact_mod_cast hB)
  have hTG_le_B : cutoffTG B ≤ Nat.floor B := by
    unfold cutoffTG
    refine Nat.floor_mono ?_
    calc B ^ ((1 : ℝ) / 32) ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
      _ = B := Real.rpow_one B
  have hTG_le_B2 : cutoffTG B ≤ (Nat.floor B) ^ 2 :=
    le_trans hTG_le_B (Nat.le_self_pow (by norm_num) _)
  have hTh_le_B2 : cutoffTh B ≤ Nat.floor (B ^ 2) := by
    unfold cutoffTh
    refine Nat.floor_mono ?_
    calc B ^ ((1 : ℝ) / 224) ≤ B ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
      _ = B ^ 2 := Real.rpow_two B
  have hTk_le_B : cutoffTk B ≤ Nat.floor B := by
    unfold cutoffTk
    refine Nat.floor_mono ?_
    calc B ^ ((1 : ℝ) / 28) ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
      _ = B := Real.rpow_one B
  -- Step 2a: Exact G-partition of chartPoints d B
  let exactGcdSet : ℕ → Finset (ℤ × ℤ × ℤ) := fun G =>
    (chartPoints d B).filter (fun X => chartGcd d X = G)
  have hG_range : ∀ X ∈ chartPoints d B, chartGcd d X ∈ Finset.Icc 1 ((Nat.floor B) ^ 2) := by
    intro X hX
    rw [mem_chartPoints] at hX
    rcases hX with ⟨_, hchart, hH⟩
    have ha_pos : 0 < X.1.natAbs * X.2.1.natAbs :=
      Nat.mul_pos (Int.natAbs_pos.mpr hchart.1.ne') (Int.natAbs_pos.mpr hchart.2.1)
    have hgcd_pos : 1 ≤ chartGcd d X := Nat.gcd_pos_of_pos_left _ ha_pos
    have hmax_sq : ((chartMax3 X : ℝ)) ^ 2 ≤ B ^ 2 := by
      calc ((chartMax3 X : ℝ)) ^ 2 = (((chartMax3 X) ^ 2 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (chartHeightTwoK d X : ℝ) := by exact_mod_cast chartMax3_sq_le_chartHeightTwoK d hchart
        _ ≤ B ^ 2 := hH
    have hmax_le : chartMax3 X ≤ Nat.floor B :=
      Nat.le_floor (by nlinarith [Nat.cast_nonneg (α := ℝ) (chartMax3 X)])
    have h0_le : X.1.natAbs ≤ Nat.floor B := le_trans (le_max_left _ _) hmax_le
    have h1_le : X.2.1.natAbs ≤ Nat.floor B :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hmax_le)
    have hgcd_le : chartGcd d X ≤ (Nat.floor B) ^ 2 := by
      calc chartGcd d X ≤ X.1.natAbs * X.2.1.natAbs := Nat.le_of_dvd ha_pos (Nat.gcd_dvd_left _ _)
        _ ≤ Nat.floor B * Nat.floor B := Nat.mul_le_mul h0_le h1_le
        _ = (Nat.floor B) ^ 2 := (sq _).symm
    exact Finset.mem_Icc.mpr ⟨hgcd_pos, hgcd_le⟩
  have hcard_chart : (#(chartPoints d B) : ℝ) =
      ∑ G ∈ Finset.Icc 1 ((Nat.floor B) ^ 2), (#(exactGcdSet G) : ℝ) := by
    have hnat : #(chartPoints d B) =
        ∑ G ∈ Finset.Icc 1 ((Nat.floor B) ^ 2), #(exactGcdSet G) := by
      dsimp [exactGcdSet]
      rw [← Finset.card_biUnion]
      · congr 1; ext X
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hX => ⟨chartGcd d X, hG_range X hX, hX, rfl⟩, fun ⟨_, _, hX, _⟩ => hX⟩
      · intro G₁ _ G₂ _ hne
        exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hne (h1.symm.trans h2))
    exact_mod_cast hnat
  have hexact_sub_prim : ∀ G : ℕ, 1 ≤ G → exactGcdSet G ⊆ primDivSet d B G G := by
    intro G hG X hX
    dsimp [exactGcdSet] at hX
    rw [Finset.mem_filter, mem_chartPoints] at hX
    rcases hX with ⟨⟨_, hchart, hH⟩, hgcd_eq⟩
    rw [mem_primDivSet_iff hB0 hG le_rfl]
    refine ⟨hchart, ?_, by rw [hgcd_eq]⟩
    have heq : chartGcd d X * chartHeightTwoK d X = chartNum d X :=
      Nat.mul_div_cancel' (chartGcd_dvd_chartNum d X)
    rw [hgcd_eq] at heq
    calc (chartNum d X : ℝ) = (G : ℝ) * (chartHeightTwoK d X : ℝ) := by exact_mod_cast heq.symm
      _ ≤ (G : ℝ) * B ^ 2 := mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
  -- Step 2b: Exact h-Möbius identity for 1 ≤ G ≤ cutoffTG B
  have hexact_eq_hsum : ∀ G : ℕ, 1 ≤ G →
      (#(exactGcdSet G) : ℝ) =
        ∑ h ∈ Finset.Icc 1 (Nat.floor (B ^ 2)),
          (μ h : ℝ) * (#(primDivSet d B G (G * h)) : ℝ) := by
    intro G hG
    have hexact_iff : exactGcdSet G =
        (primDivSet d B G G).filter (fun X => chartGcd d X / G = 1) := by
      ext X
      constructor
      · intro hX
        have hmem := hexact_sub_prim G hG hX
        dsimp [exactGcdSet] at hX
        have hgcd_eq := (Finset.mem_filter.mp hX).2
        exact Finset.mem_filter.mpr ⟨hmem, by rw [hgcd_eq, Nat.div_self hG]⟩
      · intro hX
        rcases Finset.mem_filter.mp hX with ⟨hmem, hdiv1⟩
        have hchart_mem := primDivSet_subset_chartPoints hB0 hG le_rfl hmem
        rw [mem_primDivSet_iff hB0 hG le_rfl] at hmem
        have hgcd_eq : chartGcd d X = G := by
          calc chartGcd d X = G * (chartGcd d X / G) := (Nat.mul_div_cancel' hmem.2.2).symm
            _ = G * 1 := by rw [hdiv1]
            _ = G := mul_one G
        exact Finset.mem_filter.mpr ⟨hchart_mem, hgcd_eq⟩
    rw [hexact_iff]
    have hpt : ∀ X ∈ primDivSet d B G G,
        (if chartGcd d X / G = 1 then (1 : ℝ) else 0) =
          ∑ h ∈ Finset.Icc 1 (Nat.floor (B ^ 2)),
            if X ∈ primDivSet d B G (G * h) then (μ h : ℝ) else 0 := by
      intro X hX
      have hX' := (mem_primDivSet_iff hB0 hG le_rfl).mp hX
      rcases hX' with ⟨hchart, hnum, hGdvd⟩
      set N : ℕ := chartGcd d X / G
      have hGN : G * N = chartGcd d X := Nat.mul_div_cancel' hGdvd
      have hN_pos : 1 ≤ N := by
        have ha_pos : 0 < X.1.natAbs * X.2.1.natAbs :=
          Nat.mul_pos (Int.natAbs_pos.mpr hchart.1.ne') (Int.natAbs_pos.mpr hchart.2.1)
        have hgcd_pos : 0 < chartGcd d X := Nat.gcd_pos_of_pos_left _ ha_pos
        rw [← hGN] at hgcd_pos
        exact Nat.pos_of_mul_pos_left hgcd_pos
      have hN_le : N ≤ Nat.floor (B ^ 2) := by
        have hQ_pos : 1 ≤ (X.1 ^ 2 - d * X.2.2 ^ 2).natAbs ^ 2 :=
          norm_sq_pos_of_not_isSquare hd hchart.1.ne'
        have hgcd_le_Q : chartGcd d X ≤ (X.1 ^ 2 - d * X.2.2 ^ 2).natAbs ^ 2 :=
          Nat.le_of_dvd hQ_pos (Nat.gcd_dvd_right _ _)
        have hQ_le_num : (X.1 ^ 2 - d * X.2.2 ^ 2).natAbs ^ 2 ≤ chartNum d X := le_max_right _ _
        have hGN_le : (G : ℝ) * (N : ℝ) ≤ (G : ℝ) * B ^ 2 := by
          calc (G : ℝ) * (N : ℝ) = ((G * N : ℕ) : ℝ) := by push_cast; ring
            _ = (chartGcd d X : ℝ) := by rw [hGN]
            _ ≤ (chartNum d X : ℝ) := by exact_mod_cast le_trans hgcd_le_Q hQ_le_num
            _ ≤ (G : ℝ) * B ^ 2 := hnum
        have hNr_le : (N : ℝ) ≤ B ^ 2 :=
          le_of_mul_le_mul_left hGN_le (Nat.cast_pos.mpr hG)
        exact Nat.le_floor hNr_le
      rw [← moebius_sum_divisors_eq hN_pos, ← Finset.sum_filter]
      congr 1
      ext h
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hhN, _⟩
        have hh1 : 1 ≤ h := Nat.pos_of_dvd_of_pos hhN hN_pos
        refine ⟨⟨hh1, le_trans (Nat.le_of_dvd hN_pos hhN) hN_le⟩, ?_⟩
        rw [mem_primDivSet_iff hB0 hG (Nat.le_mul_of_pos_right G hh1)]
        refine ⟨hchart, hnum, ?_⟩
        rw [← hGN]
        exact Nat.mul_dvd_mul_left G hhN
      · rintro ⟨⟨hh1, _⟩, hmem_Gh⟩
        rw [mem_primDivSet_iff hB0 hG (Nat.le_mul_of_pos_right G hh1)] at hmem_Gh
        have hmul_dvd : G * h ∣ G * N := by rw [hGN]; exact hmem_Gh.2.2
        exact ⟨(Nat.mul_dvd_mul_iff_left hG).mp hmul_dvd, by omega⟩
    calc (#((primDivSet d B G G).filter (fun X => chartGcd d X / G = 1)) : ℝ)
        = ∑ X ∈ primDivSet d B G G, (if chartGcd d X / G = 1 then (1 : ℝ) else 0) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ X ∈ primDivSet d B G G,
            ∑ h ∈ Finset.Icc 1 (Nat.floor (B ^ 2)),
              (if X ∈ primDivSet d B G (G * h) then (μ h : ℝ) else 0) :=
            Finset.sum_congr rfl hpt
      _ = ∑ h ∈ Finset.Icc 1 (Nat.floor (B ^ 2)),
            ∑ X ∈ primDivSet d B G G,
              (if X ∈ primDivSet d B G (G * h) then (μ h : ℝ) else 0) := Finset.sum_comm
      _ = ∑ h ∈ Finset.Icc 1 (Nat.floor (B ^ 2)),
            (μ h : ℝ) * (#(primDivSet d B G (G * h)) : ℝ) := by
            refine Finset.sum_congr rfl fun h hh => ?_
            have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            have hset : (primDivSet d B G G).filter (fun X => X ∈ primDivSet d B G (G * h)) =
                primDivSet d B G (G * h) := by
              ext X
              simp only [Finset.mem_filter,
                mem_primDivSet_iff hB0 hG le_rfl,
                mem_primDivSet_iff hB0 hG (Nat.le_mul_of_pos_right G hh1)]
              exact ⟨fun h12 => h12.2,
                fun h2 => ⟨⟨h2.1, h2.2.1, (dvd_mul_right G h).trans h2.2.2⟩, h2⟩⟩
            rw [hset]
  -- Step 2c: Exact k-Möbius identity for 1 ≤ G and 1 ≤ h
  have hprim_eq_ksum : ∀ (G h : ℕ), 1 ≤ G → 1 ≤ h →
      (#(primDivSet d B G (G * h)) : ℝ) =
        ∑ k ∈ Finset.Icc 1 (Nat.floor B),
          (μ k : ℝ) * (#(rawLatticeSet d B G (G * h) k) : ℝ) := by
    intro G h hG hh
    have hGM : G ≤ G * h := Nat.le_mul_of_pos_right G hh
    unfold primDivSet
    have hpt : ∀ X ∈ rawLatticeSet d B G (G * h) 1,
        (if IsPrimTriple X then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.Icc 1 (Nat.floor B),
            if X ∈ rawLatticeSet d B G (G * h) k then (μ k : ℝ) else 0 := by
      intro X hX
      have hmax_le : chartMax3 X ≤ Nat.floor B := by
        have hm := (mem_rawLatticeSet_iff hB0 hG hGM).mp hX
        have hfl := chartMax3_le_of_dvd_and_chartNum_le hB0 hG hGM hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1
        rwa [max_eq_right hB0] at hfl
      have hX' := (mem_rawLatticeSet_iff hB0 hG hGM).mp hX
      set g : ℕ := Nat.gcd X.1.natAbs (Nat.gcd X.2.1.natAbs X.2.2.natAbs)
      have hg_pos : 1 ≤ g :=
        Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hX'.1.ne')
      have hg_le : g ≤ Nat.floor B := by
        calc g ≤ X.1.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hX'.1.ne') (Nat.gcd_dvd_left _ _)
          _ ≤ chartMax3 X := le_max_left _ _
          _ ≤ Nat.floor B := hmax_le
      have hiff : IsPrimTriple X ↔ g = 1 := Iff.rfl
      simp only [hiff]
      rw [← moebius_sum_divisors_eq hg_pos, ← Finset.sum_filter]
      congr 1
      ext k
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc,
        mem_rawLatticeSet_iff hB0 hG hGM]
      constructor
      · rintro ⟨hkg, _⟩
        have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hkg hg_pos
        have hk0 : k ∣ X.1.natAbs := hkg.trans (Nat.gcd_dvd_left _ _)
        have hk12 : k ∣ Nat.gcd X.2.1.natAbs X.2.2.natAbs := hkg.trans (Nat.gcd_dvd_right _ _)
        exact ⟨⟨hk1, le_trans (Nat.le_of_dvd hg_pos hkg) hg_le⟩,
          hX'.1, hX'.2.1, hX'.2.2.1, hX'.2.2.2.1, hX'.2.2.2.2.1,
          hk0, hk12.trans (Nat.gcd_dvd_left _ _), hk12.trans (Nat.gcd_dvd_right _ _)⟩
      · rintro ⟨⟨hk1, _⟩, _, _, _, _, _, hk0, hk1', hk2⟩
        exact ⟨Nat.dvd_gcd hk0 (Nat.dvd_gcd hk1' hk2), by omega⟩
    calc (#((rawLatticeSet d B G (G * h) 1).filter IsPrimTriple) : ℝ)
        = ∑ X ∈ rawLatticeSet d B G (G * h) 1, (if IsPrimTriple X then (1 : ℝ) else 0) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ X ∈ rawLatticeSet d B G (G * h) 1,
            ∑ k ∈ Finset.Icc 1 (Nat.floor B),
              (if X ∈ rawLatticeSet d B G (G * h) k then (μ k : ℝ) else 0) :=
            Finset.sum_congr rfl hpt
      _ = ∑ k ∈ Finset.Icc 1 (Nat.floor B),
            ∑ X ∈ rawLatticeSet d B G (G * h) 1,
              (if X ∈ rawLatticeSet d B G (G * h) k then (μ k : ℝ) else 0) := Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc 1 (Nat.floor B),
            (μ k : ℝ) * (#(rawLatticeSet d B G (G * h) k) : ℝ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            have hset : (rawLatticeSet d B G (G * h) 1).filter
                  (fun X => X ∈ rawLatticeSet d B G (G * h) k) =
                rawLatticeSet d B G (G * h) k := by
              ext X
              simp only [Finset.mem_filter, mem_rawLatticeSet_iff hB0 hG hGM]
              exact ⟨fun h12 => h12.2,
                fun h2 => ⟨⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1,
                  one_dvd _, one_dvd _, one_dvd _⟩, h2⟩⟩
            rw [hset]
  -- Combine Steps 2a, 2b, 2c via interval splitting Icc 1 U = Icc 1 T ∪ Icc (T + 1) U
  have hIcc_split : ∀ (T U : ℕ) (f : ℕ → ℝ), T ≤ U →
      ∑ n ∈ Finset.Icc 1 U, f n =
        (∑ n ∈ Finset.Icc 1 T, f n) + (∑ n ∈ Finset.Icc (T + 1) U, f n) := by
    intro T U f hTU
    have hdisj : Disjoint (Finset.Icc 1 T) (Finset.Icc (T + 1) U) :=
      Finset.disjoint_left.mpr (fun x hx1 hx2 => by
        rw [Finset.mem_Icc] at hx1 hx2; omega)
    have hunion : Finset.Icc 1 T ∪ Finset.Icc (T + 1) U = Finset.Icc 1 U := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj]
  have habs_moeb : ∀ m : ℕ, |(μ m : ℝ)| ≤ 1 := by
    intro m
    have hm := abs_moebius_le_one (n := m)
    exact_mod_cast hm
  rw [hcard_chart, hIcc_split (cutoffTG B) ((Nat.floor B) ^ 2) _ hTG_le_B2]
  have hhead_eq :
      ∑ G ∈ Finset.Icc 1 (cutoffTG B), (#(exactGcdSet G) : ℝ) =
        truncSieveSum d B +
          (∑ G ∈ Finset.Icc 1 (cutoffTG B),
            ∑ h ∈ Finset.Icc (cutoffTh B + 1) (Nat.floor (B ^ 2)),
              (μ h : ℝ) * (#(primDivSet d B G (G * h)) : ℝ)) +
          (∑ G ∈ Finset.Icc 1 (cutoffTG B),
            ∑ h ∈ Finset.Icc 1 (cutoffTh B),
              ∑ k ∈ Finset.Icc (cutoffTk B + 1) (Nat.floor B),
                (μ h : ℝ) * (μ k : ℝ) * (#(rawLatticeSet d B G (G * h) k) : ℝ)) := by
    unfold truncSieveSum
    have h1 : ∀ G ∈ Finset.Icc 1 (cutoffTG B),
        (#(exactGcdSet G) : ℝ) =
          (∑ h ∈ Finset.Icc 1 (cutoffTh B),
            ∑ k ∈ Finset.Icc 1 (cutoffTk B),
              (μ h : ℝ) * (μ k : ℝ) * (#(rawLatticeSet d B G (G * h) k) : ℝ)) +
          (∑ h ∈ Finset.Icc (cutoffTh B + 1) (Nat.floor (B ^ 2)),
            (μ h : ℝ) * (#(primDivSet d B G (G * h)) : ℝ)) +
          (∑ h ∈ Finset.Icc 1 (cutoffTh B),
            ∑ k ∈ Finset.Icc (cutoffTk B + 1) (Nat.floor B),
              (μ h : ℝ) * (μ k : ℝ) * (#(rawLatticeSet d B G (G * h) k) : ℝ)) := by
      intro G hG_mem
      have hG1 : 1 ≤ G := (Finset.mem_Icc.mp hG_mem).1
      rw [hexact_eq_hsum G hG1, hIcc_split (cutoffTh B) (Nat.floor (B ^ 2)) _ hTh_le_B2]
      have h2 : ∀ h ∈ Finset.Icc 1 (cutoffTh B),
          (μ h : ℝ) * (#(primDivSet d B G (G * h)) : ℝ) =
            (∑ k ∈ Finset.Icc 1 (cutoffTk B),
              (μ h : ℝ) * (μ k : ℝ) * (#(rawLatticeSet d B G (G * h) k) : ℝ)) +
            (∑ k ∈ Finset.Icc (cutoffTk B + 1) (Nat.floor B),
              (μ h : ℝ) * (μ k : ℝ) * (#(rawLatticeSet d B G (G * h) k) : ℝ)) := by
        intro h hh_mem
        have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh_mem).1
        rw [hprim_eq_ksum G h hG1 hh1, hIcc_split (cutoffTk B) (Nat.floor B) _ hTk_le_B,
          mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> (refine Finset.sum_congr rfl fun k _ => by ring)
      rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hhead_eq]
  set R_G : ℝ := ∑ G ∈ Finset.Icc (cutoffTG B + 1) ((Nat.floor B) ^ 2), (#(exactGcdSet G) : ℝ)
  set R_h : ℝ := ∑ G ∈ Finset.Icc 1 (cutoffTG B),
    ∑ h ∈ Finset.Icc (cutoffTh B + 1) (Nat.floor (B ^ 2)),
      (μ h : ℝ) * (#(primDivSet d B G (G * h)) : ℝ)
  set R_k : ℝ := ∑ G ∈ Finset.Icc 1 (cutoffTG B),
    ∑ h ∈ Finset.Icc 1 (cutoffTh B),
      ∑ k ∈ Finset.Icc (cutoffTk B + 1) (Nat.floor B),
        (μ h : ℝ) * (μ k : ℝ) * (#(rawLatticeSet d B G (G * h) k) : ℝ)
  have hcancel : (truncSieveSum d B + R_h + R_k + R_G) - truncSieveSum d B = R_G + R_h + R_k := by
    ring
  rw [hcancel]
  have hRG : |R_G| ≤
      ∑ G ∈ Finset.Icc (cutoffTG B + 1) ((Nat.floor B) ^ 2), (#(primDivSet d B G G) : ℝ) := by
    have hnn : 0 ≤ R_G := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [abs_of_nonneg hnn]
    refine Finset.sum_le_sum fun G hG => ?_
    have hG1 : 1 ≤ G := by have := (Finset.mem_Icc.mp hG).1; omega
    exact_mod_cast Finset.card_le_card (hexact_sub_prim G hG1)
  have hRh : |R_h| ≤
      ∑ G ∈ Finset.Icc 1 (cutoffTG B),
        ∑ h ∈ Finset.Icc (cutoffTh B + 1) (Nat.floor (B ^ 2)),
          (#(primDivSet d B G (G * h)) : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun G _ => ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun h _ => ?_)
    rw [abs_mul, abs_of_nonneg (a := (#(primDivSet d B G (G * h)) : ℝ)) (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (habs_moeb h)
  have hRk : |R_k| ≤
      ∑ G ∈ Finset.Icc 1 (cutoffTG B),
        ∑ h ∈ Finset.Icc 1 (cutoffTh B),
          ∑ k ∈ Finset.Icc (cutoffTk B + 1) (Nat.floor B),
            (#(rawLatticeSet d B G (G * h) k) : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun G _ => ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun h _ => ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_mul,
      abs_of_nonneg (a := (#(rawLatticeSet d B G (G * h) k) : ℝ)) (Nat.cast_nonneg _)]
    have hmk : |(μ h : ℝ)| * |(μ k : ℝ)| ≤ 1 := by
      nlinarith [habs_moeb h, habs_moeb k, abs_nonneg (μ h : ℝ), abs_nonneg (μ k : ℝ)]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hmk
  have htri1 := abs_add_le (R_G + R_h) R_k
  have htri2 := abs_add_le R_G R_h
  linarith

/-! ### Section 3: Congruence-Free Power-Saving Bound on the Primitivity Tail `E_k` -/

private lemma card_nonzero_int_natAbs_le (U : ℕ) :
    #((Finset.Icc (-(U : ℤ)) (U : ℤ)).filter (fun y : ℤ => y ≠ 0)) = 2 * U := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(U : ℤ)) (U : ℤ) := by
    rw [Finset.mem_Icc]; omega
  have hfilt : (Finset.Icc (-(U : ℤ)) (U : ℤ)).filter (fun y : ℤ => y ≠ 0) =
      (Finset.Icc (-(U : ℤ)) (U : ℤ)).erase 0 := by
    ext y; simp only [Finset.mem_filter, Finset.mem_erase, and_comm]
  rw [hfilt, Finset.card_erase_of_mem h0, Int.card_Icc]
  omega

private lemma sum_inv_cube_tail_le {T N : ℕ} (hT : 1 ≤ T) :
    (∑ k ∈ Finset.Icc (T + 1) N, 1 / ((k : ℝ) ^ 3)) ≤ 1 / ((T : ℝ) ^ 2) := by
  rcases lt_or_ge N (T + 1) with hlt | hge
  · have hemp : Finset.Icc (T + 1) N = ∅ := Finset.Icc_eq_empty_of_lt hlt
    rw [hemp, Finset.sum_empty]
    positivity
  · have hterm : ∀ k ∈ Finset.Icc (T + 1) N,
        1 / ((k : ℝ) ^ 3) ≤
          1 / (((k - 1 : ℕ) : ℝ) ^ 2) - 1 / ((k : ℝ) ^ 2) := by
      intro k hk
      have hk_ge2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
        have : 1 ≤ k - 1 := by omega
        exact_mod_cast this
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have : (k - 1 : ℕ) + 1 = k := by omega
        have hc : (((k - 1 : ℕ) + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast this
        push_cast at hc; linarith
      rw [hkm1_eq]
      have hsub_pos : 0 < ((k : ℝ) - 1) ^ 2 := by rw [← hkm1_eq]; positivity
      have hk3_pos : 0 < (k : ℝ) ^ 3 := by positivity
      have hk2_pos : 0 < (k : ℝ) ^ 2 := by positivity
      rw [div_sub_div _ _ hsub_pos.ne' hk2_pos.ne', div_le_div_iff₀ hk3_pos (mul_pos hsub_pos hk2_pos)]
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by
        have : 1 ≤ k := by omega
        exact_mod_cast this
      nlinarith
    have htele : ∀ M : ℕ, T ≤ M →
        (∑ k ∈ Finset.Icc (T + 1) M,
          (1 / (((k - 1 : ℕ) : ℝ) ^ 2) - 1 / ((k : ℝ) ^ 2))) =
        1 / ((T : ℝ) ^ 2) - 1 / ((M : ℝ) ^ 2) := by
      intro M hTM
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hTM
      induction m with
      | zero =>
        simp
      | succ j ihj =>
        have hIcc : Finset.Icc (T + 1) (T + (j + 1)) =
            insert (T + j + 1) (Finset.Icc (T + 1) (T + j)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ihj (Nat.le_add_right T j)]
        have hsub : T + j + 1 - 1 = T + j := by omega
        rw [hsub]
        have h1 : T + (j + 1) = T + j + 1 := by omega
        rw [h1]
        ring
    calc ∑ k ∈ Finset.Icc (T + 1) N, 1 / ((k : ℝ) ^ 3)
        ≤ ∑ k ∈ Finset.Icc (T + 1) N,
            (1 / (((k - 1 : ℕ) : ℝ) ^ 2) - 1 / ((k : ℝ) ^ 2)) := Finset.sum_le_sum hterm
      _ = 1 / ((T : ℝ) ^ 2) - 1 / ((N : ℝ) ^ 2) := htele N (by omega)
      _ ≤ 1 / ((T : ℝ) ^ 2) := sub_le_self _ (by positivity)

/-- Uniform power-saving bound on the `k > cutoffTk B` primitivity tail `E_k`. -/
lemma tail_k_bound (d : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, (2 : ℝ) ^ (224 : ℕ) ≤ B →
      (∑ G ∈ Finset.Icc 1 (cutoffTG B),
        ∑ h ∈ Finset.Icc 1 (cutoffTh B),
          ∑ k ∈ Finset.Icc (cutoffTk B + 1) (Nat.floor B),
            (#(rawLatticeSet d B G (G * h) k) : ℝ)) ≤
        C * B ^ ((3 : ℝ) / 2 - 1 / 800) := by
  obtain ⟨C₂, hC₂_ge1, hC₂⟩ := exists_sum_2d_cone_weight_bound
  refine ⟨8 * C₂, by positivity, fun B hB => ?_⟩
  have hB1 : 1 ≤ B := le_trans (by norm_num) hB
  have hB0 : 0 ≤ B := le_trans zero_le_one hB1
  set N : ℕ := Nat.floor B
  have hcard_raw : ∀ (G M k : ℕ), 1 ≤ G → G ≤ M → 1 ≤ k →
      (#(rawLatticeSet d B G M k) : ℝ) ≤
        2 * C₂ * (G : ℝ) ^ coneExpAlpha * B ^ (2 * coneExpAlpha) * (1 / ((k : ℝ) ^ 3)) := by
    intro G M k hG hGM hk
    set Λ : ℝ := ((G : ℝ) * B ^ 2) / ((k : ℝ) ^ 4)
    have hΛ_nn : 0 ≤ Λ := by dsimp [Λ]; positivity
    let scaleDiv : ℤ × ℤ × ℤ → ℕ × ℤ × ℤ := fun X =>
      (X.1.natAbs / k, X.2.1 / (k : ℤ), X.2.2 / (k : ℤ))
    let fiberY1 : ℕ → ℤ → Finset ℤ := fun y₀ y₂ =>
      let U : ℕ := Nat.floor (Λ ^ coneExpAlpha /
        ((y₀ : ℝ) ^ coneExpAlpha * ((max y₀ y₂.natAbs : ℕ) : ℝ) ^ coneExpBeta))
      (Finset.Icc (-(U : ℤ)) (U : ℤ)).filter (fun y₁ : ℤ => y₁ ≠ 0)
    let targetSet : Finset (ℕ × ℤ × ℤ) :=
      ((Finset.Icc 1 N) ×ˢ (Finset.Icc (-(N : ℤ)) (N : ℤ))).biUnion
        (fun p => (fiberY1 p.1 p.2).image (fun y₁ => (p.1, y₁, p.2)))
    have hmaps : ∀ X ∈ rawLatticeSet d B G M k, scaleDiv X ∈ targetSet := by
      intro X hX
      have hmax_le : chartMax3 X ≤ N := by
        have hm := (mem_rawLatticeSet_iff hB0 hG hGM).mp hX
        have hfl := chartMax3_le_of_dvd_and_chartNum_le hB0 hG hGM hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1
        rwa [max_eq_right hB0] at hfl
      rw [mem_rawLatticeSet_iff hB0 hG hGM] at hX
      rcases hX with ⟨hX0, hX1, hnum, _, _, hk0, hk1, hk2⟩
      set y₀ : ℕ := X.1.natAbs / k
      set y₁ : ℤ := X.2.1 / (k : ℤ)
      set y₂ : ℤ := X.2.2 / (k : ℤ)
      have hX0_nat : k * y₀ = X.1.natAbs := Nat.mul_div_cancel' hk0
      have hk1_int : (k : ℤ) ∣ X.2.1 := Int.ofNat_dvd_left.mpr hk1
      have hk2_int : (k : ℤ) ∣ X.2.2 := Int.ofNat_dvd_left.mpr hk2
      have hX1_int : (k : ℤ) * y₁ = X.2.1 := Int.mul_ediv_cancel' hk1_int
      have hX2_int : (k : ℤ) * y₂ = X.2.2 := Int.mul_ediv_cancel' hk2_int
      have hy0_pos : 1 ≤ y₀ := by
        have : 1 ≤ k * y₀ := by rw [hX0_nat]; exact Int.natAbs_pos.mpr hX0.ne'
        exact Nat.pos_of_mul_pos_left this
      have hy0_le : y₀ ≤ N := by
        calc y₀ ≤ k * y₀ := Nat.le_mul_of_pos_left y₀ hk
          _ = X.1.natAbs := hX0_nat
          _ ≤ chartMax3 X := le_max_left _ _
          _ ≤ N := hmax_le
      have hy2_abs_le : y₂.natAbs ≤ N := by
        have hX2_abs : k * y₂.natAbs = X.2.2.natAbs := by
          have := congrArg Int.natAbs hX2_int
          simpa [Int.natAbs_mul] using this
        calc y₂.natAbs ≤ k * y₂.natAbs := Nat.le_mul_of_pos_left _ hk
          _ = X.2.2.natAbs := hX2_abs
          _ ≤ max X.2.1.natAbs X.2.2.natAbs := le_max_right _ _
          _ ≤ chartMax3 X := le_max_right _ _
          _ ≤ N := hmax_le
      have hy1_ne : y₁ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hX1_int; exact hX1 hX1_int.symm
      have hX1_abs : k * y₁.natAbs = X.2.1.natAbs := by
        have := congrArg Int.natAbs hX1_int
        simpa [Int.natAbs_mul] using this
      have hX2_abs : k * y₂.natAbs = X.2.2.natAbs := by
        have := congrArg Int.natAbs hX2_int
        simpa [Int.natAbs_mul] using this
      set H : ℕ := max y₀ y₂.natAbs
      have hH_pos : 1 ≤ H := le_trans hy0_pos (le_max_left _ _)
      have hkH_le : k * H ≤ chartMax3 X := by
        unfold chartMax3
        rw [← hX0_nat, ← hX1_abs, ← hX2_abs]
        dsimp [H]
        rcases max_choice y₀ y₂.natAbs with h1 | h2
        · rw [h1]; exact le_max_left _ _
        · rw [h2]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      have hkY1_le : k * y₁.natAbs ≤ chartMax3 X := by
        unfold chartMax3
        rw [← hX1_abs]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      have hnum1 : k ^ 4 * (y₀ * y₁.natAbs * H ^ 2) ≤ chartNum d X := by
        calc k ^ 4 * (y₀ * y₁.natAbs * H ^ 2)
            = (k * y₀) * (k * y₁.natAbs) * (k * H) ^ 2 := by ring
          _ ≤ X.1.natAbs * X.2.1.natAbs * (chartMax3 X) ^ 2 := by
              rw [hX0_nat, hX1_abs]
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkH_le 2)
          _ ≤ chartNum d X := le_max_left _ _
      have hnum2 : k ^ 4 * (y₀ * y₁.natAbs ^ 3) ≤ chartNum d X := by
        have hY1_le : X.2.1.natAbs ≤ chartMax3 X := by rw [← hX1_abs]; exact hkY1_le
        calc k ^ 4 * (y₀ * y₁.natAbs ^ 3)
            = (k * y₀) * (k * y₁.natAbs) * (k * y₁.natAbs) ^ 2 := by ring
          _ = X.1.natAbs * X.2.1.natAbs * X.2.1.natAbs ^ 2 := by rw [hX0_nat, hX1_abs]
          _ ≤ X.1.natAbs * X.2.1.natAbs * (chartMax3 X) ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hY1_le 2)
          _ ≤ chartNum d X := le_max_left _ _
      have hk4_pos : (0 : ℝ) < (k : ℝ) ^ 4 := by
        have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        positivity
      have hb1 : (y₀ : ℝ) * (y₁.natAbs : ℝ) * (H : ℝ) ^ 2 ≤ Λ := by
        dsimp [Λ]
        rw [le_div_iff₀ hk4_pos]
        have hr : ((k ^ 4 * (y₀ * y₁.natAbs * H ^ 2) : ℕ) : ℝ) ≤ (chartNum d X : ℝ) := by
          exact_mod_cast hnum1
        push_cast at hr
        linarith
      have hb2 : (y₀ : ℝ) * (y₁.natAbs : ℝ) ^ 3 ≤ Λ := by
        dsimp [Λ]
        rw [le_div_iff₀ hk4_pos]
        have hr : ((k ^ 4 * (y₀ * y₁.natAbs ^ 3) : ℕ) : ℝ) ≤ (chartNum d X : ℝ) := by
          exact_mod_cast hnum2
        push_cast at hr
        linarith
      have hy1_gm := min_geometric_mean_cone hΛ_nn
        (Nat.cast_pos.mpr hy0_pos) (Nat.cast_pos.mpr hH_pos) (Nat.cast_nonneg _) hb1 hb2
      have hy1_floor : y₁.natAbs ≤ Nat.floor (Λ ^ coneExpAlpha /
          ((y₀ : ℝ) ^ coneExpAlpha * (H : ℝ) ^ coneExpBeta)) := Nat.le_floor hy1_gm
      dsimp [targetSet, scaleDiv]
      rw [Finset.mem_biUnion]
      refine ⟨(y₀, y₂), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hy0_pos, hy0_le⟩,
         Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
      rw [Finset.mem_image]
      refine ⟨y₁, ?_, rfl⟩
      dsimp [fiberY1, H] at hy1_floor ⊢
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, hy1_ne⟩
    have hinj : Set.InjOn scaleDiv ↑(rawLatticeSet d B G M k) := by
      intro X₁ hX₁ X₂ hX₂ heq
      simp only [Finset.mem_coe, mem_rawLatticeSet_iff hB0 hG hGM] at hX₁ hX₂
      have he0 : X₁.1.natAbs / k = X₂.1.natAbs / k := congrArg Prod.fst heq
      have he1 : X₁.2.1 / (k : ℤ) = X₂.2.1 / (k : ℤ) := congrArg (fun p => p.2.1) heq
      have he2 : X₁.2.2 / (k : ℤ) = X₂.2.2 / (k : ℤ) := congrArg (fun p => p.2.2) heq
      have h0_nat : X₁.1.natAbs = X₂.1.natAbs := by
        calc X₁.1.natAbs = k * (X₁.1.natAbs / k) := (Nat.mul_div_cancel' hX₁.2.2.2.2.2.1).symm
          _ = k * (X₂.1.natAbs / k) := by rw [he0]
          _ = X₂.1.natAbs := Nat.mul_div_cancel' hX₂.2.2.2.2.2.1
      have h0 : X₁.1 = X₂.1 := by
        have hpos1 := hX₁.1; have hpos2 := hX₂.1; omega
      have h1 : X₁.2.1 = X₂.2.1 := by
        calc X₁.2.1 = (k : ℤ) * (X₁.2.1 / (k : ℤ)) :=
              (Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr hX₁.2.2.2.2.2.2.1)).symm
          _ = (k : ℤ) * (X₂.2.1 / (k : ℤ)) := by rw [he1]
          _ = X₂.2.1 := Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr hX₂.2.2.2.2.2.2.1)
      have h2 : X₁.2.2 = X₂.2.2 := by
        calc X₁.2.2 = (k : ℤ) * (X₁.2.2 / (k : ℤ)) :=
              (Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr hX₁.2.2.2.2.2.2.2)).symm
          _ = (k : ℤ) * (X₂.2.2 / (k : ℤ)) := by rw [he2]
          _ = X₂.2.2 := Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr hX₂.2.2.2.2.2.2.2)
      exact Prod.ext h0 (Prod.ext h1 h2)
    have hcard_le_target : (#(rawLatticeSet d B G M k) : ℝ) ≤ (#targetSet : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn scaleDiv
        (fun X hX => Finset.mem_coe.mpr (hmaps X (Finset.mem_coe.mp hX))) hinj
    have htarget_le : (#targetSet : ℝ) ≤
        (2 * Λ ^ coneExpAlpha) *
          (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            1 / ((n : ℝ) ^ coneExpAlpha * ((max n m.natAbs : ℕ) : ℝ) ^ coneExpBeta)) := by
      have hbi : #targetSet ≤
          ∑ p ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc (-(N : ℤ)) (N : ℤ)),
            #(fiberY1 p.1 p.2) := by
        dsimp [targetSet]
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun p _ => Finset.card_image_le)
      calc (#targetSet : ℝ)
          ≤ ∑ p ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc (-(N : ℤ)) (N : ℤ)),
              (#(fiberY1 p.1 p.2) : ℝ) := by exact_mod_cast hbi
        _ = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              (#(fiberY1 n m) : ℝ) := Finset.sum_product _ _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              (2 * Λ ^ coneExpAlpha) *
                (1 / ((n : ℝ) ^ coneExpAlpha * ((max n m.natAbs : ℕ) : ℝ) ^ coneExpBeta)) := by
            refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => ?_
            dsimp [fiberY1]
            rw [card_nonzero_int_natAbs_le, Nat.cast_mul, Nat.cast_ofNat]
            have hfl_le : (Nat.floor (Λ ^ coneExpAlpha /
                ((n : ℝ) ^ coneExpAlpha * ((max n m.natAbs : ℕ) : ℝ) ^ coneExpBeta)) : ℝ) ≤
                Λ ^ coneExpAlpha /
                  ((n : ℝ) ^ coneExpAlpha * ((max n m.natAbs : ℕ) : ℝ) ^ coneExpBeta) :=
              Nat.floor_le (by positivity)
            calc 2 * (Nat.floor (Λ ^ coneExpAlpha /
                    ((n : ℝ) ^ coneExpAlpha * ((max n m.natAbs : ℕ) : ℝ) ^ coneExpBeta)) : ℝ)
                ≤ 2 * (Λ ^ coneExpAlpha /
                    ((n : ℝ) ^ coneExpAlpha * ((max n m.natAbs : ℕ) : ℝ) ^ coneExpBeta)) :=
                  mul_le_mul_of_nonneg_left hfl_le (by norm_num)
              _ = (2 * Λ ^ coneExpAlpha) *
                    (1 / ((n : ℝ) ^ coneExpAlpha * ((max n m.natAbs : ℕ) : ℝ) ^ coneExpBeta)) := by
                  ring
        _ = (2 * Λ ^ coneExpAlpha) *
              (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                1 / ((n : ℝ) ^ coneExpAlpha * ((max n m.natAbs : ℕ) : ℝ) ^ coneExpBeta)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.mul_sum]
    have hΛ_pow_le : Λ ^ coneExpAlpha ≤
        (G : ℝ) ^ coneExpAlpha * B ^ (2 * coneExpAlpha) * (1 / ((k : ℝ) ^ 3)) := by
      have hα_nn : 0 ≤ coneExpAlpha := by unfold coneExpAlpha; norm_num
      have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      dsimp [Λ]
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (Nat.cast_nonneg _) (sq_nonneg B),
        ← Real.rpow_natCast B 2, ← Real.rpow_mul hB0,
        ← Real.rpow_natCast (k : ℝ) 4, ← Real.rpow_mul hk_rpos.le]
      have hB2 : B ^ ((2 : ℕ) * coneExpAlpha) = B ^ (2 * coneExpAlpha) := by push_cast; rfl
      rw [hB2, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [one_div, ← Real.rpow_natCast (k : ℝ) 3]
      exact inv_anti₀ (Real.rpow_pos_of_pos hk_rpos _)
        (Real.rpow_le_rpow_of_exponent_le hk_ge1 (by unfold coneExpAlpha; push_cast; norm_num))
    calc (#(rawLatticeSet d B G M k) : ℝ)
        ≤ (#targetSet : ℝ) := hcard_le_target
      _ ≤ (2 * Λ ^ coneExpAlpha) * C₂ :=
          le_trans htarget_le (mul_le_mul_of_nonneg_left (hC₂ N) (by positivity))
      _ ≤ (2 * ((G : ℝ) ^ coneExpAlpha * B ^ (2 * coneExpAlpha) * (1 / ((k : ℝ) ^ 3)))) * C₂ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ_pow_le (by norm_num)) (by linarith)
      _ = 2 * C₂ * (G : ℝ) ^ coneExpAlpha * B ^ (2 * coneExpAlpha) * (1 / ((k : ℝ) ^ 3)) := by
          ring
  -- Now sum over G ≤ cutoffTG B, h ≤ cutoffTh B, k ∈ [cutoffTk B + 1, N]
  have hTk_ge2 : 2 ≤ cutoffTk B := by
    unfold cutoffTk
    refine Nat.le_floor ?_
    have h256 : (2 : ℝ) ≤ ((2 : ℝ) ^ (224 : ℕ)) ^ ((1 : ℝ) / 28) := by
      rw [← Real.rpow_natCast (2 : ℝ) 224, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact le_trans h256 (Real.rpow_le_rpow (by positivity) hB (by norm_num))
  have hTk_rge : B ^ ((1 : ℝ) / 28) / 2 ≤ (cutoffTk B : ℝ) := by
    have hlt := Nat.lt_floor_add_one (B ^ ((1 : ℝ) / 28))
    have h1_le : (1 : ℝ) ≤ (cutoffTk B : ℝ) := by
      have : 1 ≤ cutoffTk B := by omega
      exact_mod_cast this
    unfold cutoffTk at h1_le ⊢
    linarith
  have hinv_Tk2 : 1 / ((cutoffTk B : ℝ) ^ 2) ≤ 4 * B ^ (-(1 : ℝ) / 14) := by
    have hpos1 : 0 < B ^ ((1 : ℝ) / 28) / 2 := by
      have : 0 < B := lt_of_lt_of_le zero_lt_one hB1
      positivity
    have hsq_ge : (B ^ ((1 : ℝ) / 28) / 2) ^ 2 ≤ (cutoffTk B : ℝ) ^ 2 :=
      pow_le_pow_left₀ hpos1.le hTk_rge 2
    calc 1 / ((cutoffTk B : ℝ) ^ 2)
        ≤ 1 / ((B ^ ((1 : ℝ) / 28) / 2) ^ 2) :=
          one_div_le_one_div_of_le (by positivity) hsq_ge
      _ = 4 * ((B ^ ((1 : ℝ) / 28)) ^ (2 : ℕ))⁻¹ := by field_simp; ring
      _ = 4 * B ^ (-(1 : ℝ) / 14) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hB0, ← Real.rpow_neg hB0]
          congr 2; push_cast; norm_num
  have hG_sum_le : (∑ G ∈ Finset.Icc 1 (cutoffTG B), (G : ℝ) ^ coneExpAlpha) ≤
      B ^ ((1 + coneExpAlpha) / 32) := by
    have hα_nn : 0 ≤ coneExpAlpha := by unfold coneExpAlpha; norm_num
    have hTG_le : (cutoffTG B : ℝ) ≤ B ^ ((1 : ℝ) / 32) :=
      Nat.floor_le (Real.rpow_nonneg hB0 _)
    calc ∑ G ∈ Finset.Icc 1 (cutoffTG B), (G : ℝ) ^ coneExpAlpha
        ≤ ∑ _G ∈ Finset.Icc 1 (cutoffTG B), (B ^ ((1 : ℝ) / 32)) ^ coneExpAlpha := by
          refine Finset.sum_le_sum fun G hG => ?_
          have hG_le : (G : ℝ) ≤ B ^ ((1 : ℝ) / 32) :=
            le_trans (by exact_mod_cast (Finset.mem_Icc.mp hG).2) hTG_le
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) hG_le hα_nn
      _ = (cutoffTG B : ℝ) * (B ^ ((1 : ℝ) / 32)) ^ coneExpAlpha := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul]
      _ ≤ B ^ ((1 : ℝ) / 32) * (B ^ ((1 : ℝ) / 32)) ^ coneExpAlpha :=
          mul_le_mul_of_nonneg_right hTG_le (by positivity)
      _ = B ^ ((1 + coneExpAlpha) / 32) := by
          have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
          rw [← Real.rpow_mul hB0, ← Real.rpow_add hB_pos]
          congr 1; ring
  have hh_sum_le : ((Finset.Icc 1 (cutoffTh B)).card : ℝ) ≤ B ^ ((1 : ℝ) / 224) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel_right]
    exact Nat.floor_le (Real.rpow_nonneg hB0 _)
  calc ∑ G ∈ Finset.Icc 1 (cutoffTG B),
          ∑ h ∈ Finset.Icc 1 (cutoffTh B),
            ∑ k ∈ Finset.Icc (cutoffTk B + 1) N, (#(rawLatticeSet d B G (G * h) k) : ℝ)
      ≤ ∑ G ∈ Finset.Icc 1 (cutoffTG B),
          ∑ _h ∈ Finset.Icc 1 (cutoffTh B),
            ∑ k ∈ Finset.Icc (cutoffTk B + 1) N,
              (2 * C₂ * (G : ℝ) ^ coneExpAlpha * B ^ (2 * coneExpAlpha) * (1 / ((k : ℝ) ^ 3))) := by
        refine Finset.sum_le_sum fun G hG => Finset.sum_le_sum fun h hh =>
          Finset.sum_le_sum fun k hk => ?_
        have hG1 : 1 ≤ G := (Finset.mem_Icc.mp hG).1
        have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
        have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
        exact hcard_raw G (G * h) k hG1 (Nat.le_mul_of_pos_right G hh1) hk1
    _ = (2 * C₂ * B ^ (2 * coneExpAlpha)) *
          (∑ G ∈ Finset.Icc 1 (cutoffTG B), (G : ℝ) ^ coneExpAlpha) *
          ((Finset.Icc 1 (cutoffTh B)).card : ℝ) *
          (∑ k ∈ Finset.Icc (cutoffTk B + 1) N, 1 / ((k : ℝ) ^ 3)) := by
        have hfac :
            ∑ G ∈ Finset.Icc 1 (cutoffTG B),
              ∑ _h ∈ Finset.Icc 1 (cutoffTh B),
                ∑ k ∈ Finset.Icc (cutoffTk B + 1) N,
                  (2 * C₂ * (G : ℝ) ^ coneExpAlpha * B ^ (2 * coneExpAlpha) * (1 / ((k : ℝ) ^ 3))) =
            (2 * C₂ * B ^ (2 * coneExpAlpha)) *
              (∑ G ∈ Finset.Icc 1 (cutoffTG B), (G : ℝ) ^ coneExpAlpha) *
              (∑ _h ∈ Finset.Icc 1 (cutoffTh B), (1 : ℝ)) *
              (∑ k ∈ Finset.Icc (cutoffTk B + 1) N, 1 / ((k : ℝ) ^ 3)) := by
          calc ∑ G ∈ Finset.Icc 1 (cutoffTG B),
                  ∑ _h ∈ Finset.Icc 1 (cutoffTh B),
                    ∑ k ∈ Finset.Icc (cutoffTk B + 1) N,
                      (2 * C₂ * (G : ℝ) ^ coneExpAlpha * B ^ (2 * coneExpAlpha) * (1 / ((k : ℝ) ^ 3)))
              = ∑ G ∈ Finset.Icc 1 (cutoffTG B),
                  (((2 * C₂ * B ^ (2 * coneExpAlpha)) * (G : ℝ) ^ coneExpAlpha) *
                    (∑ _h ∈ Finset.Icc 1 (cutoffTh B), (1 : ℝ)) *
                    (∑ k ∈ Finset.Icc (cutoffTk B + 1) N, 1 / ((k : ℝ) ^ 3))) := by
                refine Finset.sum_congr rfl fun G _ => ?_
                calc ∑ _h ∈ Finset.Icc 1 (cutoffTh B),
                        ∑ k ∈ Finset.Icc (cutoffTk B + 1) N,
                          (2 * C₂ * (G : ℝ) ^ coneExpAlpha * B ^ (2 * coneExpAlpha) * (1 / ((k : ℝ) ^ 3)))
                    = ∑ _h ∈ Finset.Icc 1 (cutoffTh B),
                        (((2 * C₂ * B ^ (2 * coneExpAlpha)) * (G : ℝ) ^ coneExpAlpha) *
                          (∑ k ∈ Finset.Icc (cutoffTk B + 1) N, 1 / ((k : ℝ) ^ 3))) := by
                      refine Finset.sum_congr rfl fun _ _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun k _ => by ring
                  _ = (((2 * C₂ * B ^ (2 * coneExpAlpha)) * (G : ℝ) ^ coneExpAlpha) *
                        (∑ _h ∈ Finset.Icc 1 (cutoffTh B), (1 : ℝ)) *
                        (∑ k ∈ Finset.Icc (cutoffTk B + 1) N, 1 / ((k : ℝ) ^ 3))) := by
                      rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
                      ring
            _ = (2 * C₂ * B ^ (2 * coneExpAlpha)) *
                  (∑ G ∈ Finset.Icc 1 (cutoffTG B), (G : ℝ) ^ coneExpAlpha) *
                  (∑ _h ∈ Finset.Icc 1 (cutoffTh B), (1 : ℝ)) *
                  (∑ k ∈ Finset.Icc (cutoffTk B + 1) N, 1 / ((k : ℝ) ^ 3)) := by
                rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [hfac, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (2 * C₂ * B ^ (2 * coneExpAlpha)) *
          B ^ ((1 + coneExpAlpha) / 32) *
          B ^ ((1 : ℝ) / 224) *
          (4 * B ^ (-(1 : ℝ) / 14)) := by
        have hk_tail := le_trans (sum_inv_cube_tail_le (N := N) (by omega : 1 ≤ cutoffTk B)) hinv_Tk2
        have hnn1 : 0 ≤ ∑ G ∈ Finset.Icc 1 (cutoffTG B), (G : ℝ) ^ coneExpAlpha :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hnn2 : 0 ≤ ((Finset.Icc 1 (cutoffTh B)).card : ℝ) := Nat.cast_nonneg _
        have hnn3 : 0 ≤ ∑ k ∈ Finset.Icc (cutoffTk B + 1) N, 1 / ((k : ℝ) ^ 3) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hm1 : (2 * C₂ * B ^ (2 * coneExpAlpha)) *
            (∑ G ∈ Finset.Icc 1 (cutoffTG B), (G : ℝ) ^ coneExpAlpha) ≤
            (2 * C₂ * B ^ (2 * coneExpAlpha)) * B ^ ((1 + coneExpAlpha) / 32) :=
          mul_le_mul_of_nonneg_left hG_sum_le (by positivity)
        have hm2 := mul_le_mul hm1 hh_sum_le hnn2 (by positivity)
        exact mul_le_mul hm2 hk_tail hnn3 (by positivity)
    _ = (8 * C₂) * B ^ (2 * coneExpAlpha + (1 + coneExpAlpha) / 32 + 1 / 224 + (-(1 : ℝ) / 14)) := by
        have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
        calc (2 * C₂ * B ^ (2 * coneExpAlpha)) * B ^ ((1 + coneExpAlpha) / 32) *
              B ^ ((1 : ℝ) / 224) * (4 * B ^ (-(1 : ℝ) / 14))
            = (8 * C₂) * (B ^ (2 * coneExpAlpha) * B ^ ((1 + coneExpAlpha) / 32) *
                B ^ ((1 : ℝ) / 224) * B ^ (-(1 : ℝ) / 14)) := by ring
          _ = (8 * C₂) *
                B ^ (2 * coneExpAlpha + (1 + coneExpAlpha) / 32 + 1 / 224 + (-(1 : ℝ) / 14)) := by
              rw [← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos]
    _ ≤ (8 * C₂) * B ^ ((3 : ℝ) / 2 - 1 / 800) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hB1 (by unfold coneExpAlpha; norm_num)

/-! ### Section 4: Arithmetic Factorization of `primDivSet` and Power-Saving `E_G`/`E_h` Bounds -/

private lemma gcd_l4_div_gcd_l_props (M l : ℕ) (hM : 1 ≤ M) (hl : 1 ≤ l) :
    let a_l := Nat.gcd M l
    let g_l := Nat.gcd M (l ^ 4)
    let u_l := g_l / a_l
    1 ≤ a_l ∧ 1 ≤ g_l ∧ a_l ∣ g_l ∧ a_l * u_l = g_l ∧
    1 ≤ u_l ∧ u_l ∣ l ^ 3 ∧ g_l ≤ l * u_l ∧
    Nat.Coprime u_l (l / a_l) ∧ Nat.Coprime (M / g_l) (l / a_l) := by
  intro a_l g_l u_l
  have ha_pos : 1 ≤ a_l := Nat.gcd_pos_of_pos_left l hM
  have hg_pos : 1 ≤ g_l := Nat.gcd_pos_of_pos_left (l ^ 4) hM
  have hl_dvd_l4 : l ∣ l ^ 4 := ⟨l ^ 3, by ring⟩
  have ha_dvd_g : a_l ∣ g_l :=
    Nat.dvd_gcd (Nat.gcd_dvd_left M l) ((Nat.gcd_dvd_right M l).trans hl_dvd_l4)
  have hau : a_l * u_l = g_l := Nat.mul_div_cancel' ha_dvd_g
  have hu_pos : 1 ≤ u_l := by
    rw [← hau] at hg_pos
    exact Nat.pos_of_mul_pos_left hg_pos
  have hu_dvd_l3 : u_l ∣ l ^ 3 := by
    have hg_dvd : g_l ∣ a_l * l ^ 3 := by
      have heq : a_l * l ^ 3 = Nat.gcd (M * l ^ 3) (l ^ 4) := by
        calc a_l * l ^ 3 = Nat.gcd M l * l ^ 3 := rfl
          _ = Nat.gcd (M * l ^ 3) (l * l ^ 3) := (Nat.gcd_mul_right M (l ^ 3) l).symm
          _ = Nat.gcd (M * l ^ 3) (l ^ 4) := by ring_nf
      rw [heq]
      exact Nat.dvd_gcd ((Nat.gcd_dvd_left M (l ^ 4)).trans (dvd_mul_right M (l ^ 3)))
        (Nat.gcd_dvd_right M (l ^ 4))
    rw [← hau] at hg_dvd
    exact (Nat.mul_dvd_mul_iff_left ha_pos).mp hg_dvd
  have hgl_le_lu : g_l ≤ l * u_l := by
    rw [← hau]
    exact Nat.mul_le_mul_right u_l (Nat.le_of_dvd hl (Nat.gcd_dvd_right M l))
  have hcop_u : Nat.Coprime u_l (l / a_l) := by
    change Nat.gcd u_l (l / a_l) = 1
    apply Nat.eq_of_mul_eq_mul_left ha_pos
    calc a_l * Nat.gcd u_l (l / a_l)
        = Nat.gcd (a_l * u_l) (a_l * (l / a_l)) := (Nat.gcd_mul_left a_l u_l (l / a_l)).symm
      _ = Nat.gcd g_l l := by
          rw [hau, Nat.mul_div_cancel' (Nat.gcd_dvd_right M l)]
      _ = Nat.gcd M (Nat.gcd (l ^ 4) l) := Nat.gcd_assoc M (l ^ 4) l
      _ = Nat.gcd M l := by rw [Nat.gcd_eq_right hl_dvd_l4]
      _ = a_l * 1 := (mul_one a_l).symm
  have hcop_M' : Nat.Coprime (M / g_l) (l / a_l) := by
    set c : ℕ := Nat.gcd (M / g_l) (l / a_l)
    change c = 1
    have hgc_dvd_M : g_l * c ∣ M := by
      have hc1 : c ∣ M / g_l := Nat.gcd_dvd_left _ _
      calc g_l * c ∣ g_l * (M / g_l) := Nat.mul_dvd_mul_left g_l hc1
        _ = M := Nat.mul_div_cancel' (Nat.gcd_dvd_left M (l ^ 4))
    have hgc_dvd_l4 : g_l * c ∣ l ^ 4 := by
      have hc2 : c ∣ l / a_l := Nat.gcd_dvd_right _ _
      have hac_dvd_l : a_l * c ∣ l := by
        calc a_l * c ∣ a_l * (l / a_l) := Nat.mul_dvd_mul_left a_l hc2
          _ = l := Nat.mul_div_cancel' (Nat.gcd_dvd_right M l)
      calc g_l * c = u_l * (a_l * c) := by rw [← hau]; ring
        _ ∣ l ^ 3 * l := Nat.mul_dvd_mul hu_dvd_l3 hac_dvd_l
        _ = l ^ 4 := by ring
    have hgc_dvd_g : g_l * c ∣ g_l * 1 := by
      rw [mul_one]
      exact Nat.dvd_gcd hgc_dvd_M hgc_dvd_l4
    exact Nat.dvd_one.mp ((Nat.mul_dvd_mul_iff_left hg_pos).mp hgc_dvd_g)
  exact ⟨ha_pos, hg_pos, ha_dvd_g, hau, hu_pos, hu_dvd_l3, hgl_le_lu, hcop_u, hcop_M'⟩

/-- Fiber of `primDivSet d B G M` at fixed `(l, u, xt, x₂)`. -/
def primFiber (d : ℤ) (B : ℝ) (G M l u xt : ℕ) (x₂ : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (primDivSet d B G M).filter fun X =>
    Nat.gcd X.1.natAbs X.2.2.natAbs = l ∧
    Nat.gcd M (l ^ 4) / Nat.gcd M l = u ∧
    X.1.natAbs = l * u * xt ∧
    X.2.2 = (l : ℤ) * x₂

private lemma primDivSet_arith_member {d : ℤ} (hd : ¬ IsSquare d)
    {B : ℝ} (hB0 : 0 ≤ B) {G M : ℕ} (hG : 1 ≤ G) (hGM : G ≤ M)
    {X : ℤ × ℤ × ℤ} (hX : X ∈ primDivSet d B G M) :
    let l := Nat.gcd X.1.natAbs X.2.2.natAbs
    let g_l := Nat.gcd M (l ^ 4)
    let u := g_l / Nat.gcd M l
    let xt := X.1.natAbs / (l * u)
    let x₂ := X.2.2 / (l : ℤ)
    let M' := M / g_l
    let m₀ := Nat.gcd M' xt
    let m₁ := M' / m₀
    1 ≤ l ∧ l ≤ Nat.floor B ∧
    1 ≤ u ∧ u ∣ l ^ 3 ∧
    1 ≤ xt ∧ l * u * xt = X.1.natAbs ∧ X.1.natAbs ≤ Nat.floor B ∧
    (l : ℤ) * x₂ = X.2.2 ∧ l * x₂.natAbs ≤ Nat.floor B ∧
    1 ≤ m₀ ∧ m₀ ≤ d.natAbs ^ 2 ∧
    1 ≤ m₁ ∧ g_l * m₀ * m₁ = M ∧ m₁ ∣ X.2.1.natAbs := by
  have hd_ne : d ≠ 0 := ne_zero_of_not_isSquare hd
  have hM_pos : 1 ≤ M := le_trans hG hGM
  have _hchart_mem := primDivSet_subset_chartPoints hB0 hG hGM hX
  rw [mem_primDivSet_iff hB0 hG hGM] at hX
  rcases hX with ⟨hchart, hnum, hMdvd_gcd⟩
  have hMdvd1 : M ∣ X.1.natAbs * X.2.1.natAbs := hMdvd_gcd.trans (Nat.gcd_dvd_left _ _)
  have hMdvd2 : M ∣ (X.1 ^ 2 - d * X.2.2 ^ 2).natAbs ^ 2 := hMdvd_gcd.trans (Nat.gcd_dvd_right _ _)
  have hmax_le : chartMax3 X ≤ Nat.floor B := by
    have hfl := chartMax3_le_of_dvd_and_chartNum_le hB0 hG hGM hchart.1 hchart.2.1 hnum hMdvd1
    rwa [max_eq_right hB0] at hfl
  have hX0_le : X.1.natAbs ≤ Nat.floor B := le_trans (le_max_left _ _) hmax_le
  have hX2_le : X.2.2.natAbs ≤ Nat.floor B :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hmax_le)
  intro l g_l u xt x₂ M' m₀ m₁
  have hl_pos : 1 ≤ l := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hchart.1.ne')
  have hl_le : l ≤ Nat.floor B :=
    le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hchart.1.ne') (Nat.gcd_dvd_left _ _)) hX0_le
  obtain ⟨ha_pos, hg_pos, _, hau, hu_pos, hu_dvd_l3, _, hcop_u, hcop_M'⟩ :=
    gcd_l4_div_gcd_l_props M l hM_pos hl_pos
  set a_l : ℕ := Nat.gcd M l
  set x₀ : ℕ := X.1.natAbs / l
  have hlx0 : l * x₀ = X.1.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hx0_pos : 1 ≤ x₀ := by
    have : 1 ≤ l * x₀ := by rw [hlx0]; exact Int.natAbs_pos.mpr hchart.1.ne'
    exact Nat.pos_of_mul_pos_left this
  have hl_int_dvd : (l : ℤ) ∣ X.2.2 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  have hlx2 : (l : ℤ) * x₂ = X.2.2 := Int.mul_ediv_cancel' hl_int_dvd
  have hlx2_abs : l * x₂.natAbs = X.2.2.natAbs := by
    have := congrArg Int.natAbs hlx2
    simpa [Int.natAbs_mul] using this
  have hcop_x02 : Nat.Coprime x₀ x₂.natAbs := by
    have hc : Nat.Coprime (X.1.natAbs / l) (X.2.2.natAbs / l) :=
      Nat.coprime_div_gcd_div_gcd hl_pos
    have hx2_div : X.2.2.natAbs / l = x₂.natAbs := by
      rw [← hlx2_abs, Nat.mul_div_cancel_left _ hl_pos]
    rwa [hx2_div] at hc
  have hcop_l1 : Nat.Coprime l X.2.1.natAbs := by
    change Nat.gcd (Nat.gcd X.1.natAbs X.2.2.natAbs) X.2.1.natAbs = 1
    rw [Nat.gcd_assoc, Nat.gcd_comm X.2.2.natAbs X.2.1.natAbs]
    exact hchart.2.2
  have hcop_g1 : Nat.Coprime g_l X.2.1.natAbs :=
    (hcop_l1.pow_left 4).coprime_dvd_left (Nat.gcd_dvd_right M (l ^ 4))
  have hg_dvd_X0 : g_l ∣ l * x₀ := by
    rw [hlx0]
    exact hcop_g1.dvd_of_dvd_mul_right ((Nat.gcd_dvd_left M (l ^ 4)).trans hMdvd1)
  have hu_dvd_x0 : u ∣ x₀ := by
    have h1 : a_l * u ∣ a_l * ((l / a_l) * x₀) := by
      rw [hau, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right M l)]
      exact hg_dvd_X0
    exact hcop_u.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left ha_pos).mp h1)
  have hlu_dvd_X0 : l * u ∣ X.1.natAbs := by
    rw [← hlx0]
    exact Nat.mul_dvd_mul_left l hu_dvd_x0
  have hlux0 : l * u * xt = X.1.natAbs := Nat.mul_div_cancel' hlu_dvd_X0
  have hux0 : u * xt = x₀ := by
    apply Nat.eq_of_mul_eq_mul_left hl_pos
    calc l * (u * xt) = l * u * xt := (mul_assoc l u xt).symm
      _ = X.1.natAbs := hlux0
      _ = l * x₀ := hlx0.symm
  have hxtilde_pos : 1 ≤ xt := by
    have : 1 ≤ u * xt := by rw [hux0]; exact hx0_pos
    exact Nat.pos_of_mul_pos_left this
  have hgM' : g_l * M' = M := Nat.mul_div_cancel' (Nat.gcd_dvd_left M (l ^ 4))
  have hM'_pos : 1 ≤ M' := by
    rw [← hgM'] at hM_pos
    exact Nat.pos_of_mul_pos_left hM_pos
  have hM'_dvd_prod : M' ∣ xt * X.2.1.natAbs := by
    have h1 : g_l * M' ∣ g_l * ((l / a_l) * (xt * X.2.1.natAbs)) := by
      rw [hgM']
      have hrw : g_l * ((l / a_l) * (xt * X.2.1.natAbs)) = X.1.natAbs * X.2.1.natAbs := by
        have hau' : a_l * u = g_l := hau
        calc g_l * ((l / a_l) * (xt * X.2.1.natAbs))
            = (a_l * (l / a_l)) * u * xt * X.2.1.natAbs := by rw [← hau']; ring
          _ = l * u * xt * X.2.1.natAbs := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right M l)]
          _ = X.1.natAbs * X.2.1.natAbs := by rw [hlux0]
      rw [hrw]
      exact hMdvd1
    exact hcop_M'.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg_pos).mp h1)
  have hm0_pos : 1 ≤ m₀ := Nat.gcd_pos_of_pos_left xt hM'_pos
  have hm0m1 : m₀ * m₁ = M' := Nat.mul_div_cancel' (Nat.gcd_dvd_left M' xt)
  have hm1_pos : 1 ≤ m₁ := by
    rw [← hm0m1] at hM'_pos
    exact Nat.pos_of_mul_pos_left hM'_pos
  have hgm0m1 : g_l * m₀ * m₁ = M := by
    rw [mul_assoc, hm0m1, hgM']
  have hm1_dvd_X1 : m₁ ∣ X.2.1.natAbs := by
    have hcop_m1 : Nat.Coprime m₁ (xt / m₀) := Nat.coprime_div_gcd_div_gcd hm0_pos
    have h1 : m₀ * m₁ ∣ m₀ * ((xt / m₀) * X.2.1.natAbs) := by
      rw [hm0m1, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right M' xt)]
      exact hM'_dvd_prod
    exact hcop_m1.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hm0_pos).mp h1)
  have hM'_dvd_Q0 : M' ∣ ((x₀ : ℤ) ^ 2 - d * x₂ ^ 2).natAbs ^ 2 := by
    have hX1_int : X.1 = ((l * x₀ : ℕ) : ℤ) := by
      rw [hlx0]
      exact (Int.natAbs_of_nonneg hchart.1.le).symm
    have hQ_fac : (X.1 ^ 2 - d * X.2.2 ^ 2).natAbs ^ 2 =
        l ^ 4 * ((x₀ : ℤ) ^ 2 - d * x₂ ^ 2).natAbs ^ 2 := by
      have hint : X.1 ^ 2 - d * X.2.2 ^ 2 =
          ((l ^ 2 : ℕ) : ℤ) * ((x₀ : ℤ) ^ 2 - d * x₂ ^ 2) := by
        rw [hX1_int, ← hlx2]; push_cast; ring
      have habs := congrArg (fun z : ℤ => z.natAbs ^ 2) hint
      dsimp at habs
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, mul_pow, ← pow_mul] at habs
      exact habs
    rw [hQ_fac] at hMdvd2
    have hcop_M'_l4 : Nat.Coprime M' (l ^ 4 / g_l) := Nat.coprime_div_gcd_div_gcd hg_pos
    have h1 : g_l * M' ∣ g_l * ((l ^ 4 / g_l) * ((x₀ : ℤ) ^ 2 - d * x₂ ^ 2).natAbs ^ 2) := by
      rw [hgM', ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right M (l ^ 4))]
      exact hMdvd2
    exact hcop_M'_l4.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg_pos).mp h1)
  have hm0_le_d2 : m₀ ≤ d.natAbs ^ 2 := by
    have hm0_dvd_x0 : m₀ ∣ x₀ := by
      rw [← hux0]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right M' xt) u
    have hm0_dvd_Q0 : m₀ ∣ ((x₀ : ℤ) ^ 2 - d * x₂ ^ 2).natAbs ^ 2 :=
      (Nat.gcd_dvd_left M' xt).trans hM'_dvd_Q0
    have hm0_int_x0 : (m₀ : ℤ) ∣ (x₀ : ℤ) := Int.ofNat_dvd.mpr hm0_dvd_x0
    have hm0_int_Q0 : (m₀ : ℤ) ∣ ((x₀ : ℤ) ^ 2 - d * x₂ ^ 2) ^ 2 := by
      have hsq : (((((x₀ : ℤ) ^ 2 - d * x₂ ^ 2).natAbs ^ 2 : ℕ) : ℤ)) =
          ((x₀ : ℤ) ^ 2 - d * x₂ ^ 2) ^ 2 := by
        rw [Nat.cast_pow]; exact Int.natAbs_sq _
      rw [← hsq]
      exact Int.ofNat_dvd.mpr hm0_dvd_Q0
    have hm0_int_d2x2 : (m₀ : ℤ) ∣ d ^ 2 * x₂ ^ 4 := by
      have hid : d ^ 2 * x₂ ^ 4 =
          ((x₀ : ℤ) ^ 2 - d * x₂ ^ 2) ^ 2 - (x₀ : ℤ) * ((x₀ : ℤ) ^ 3 - 2 * d * (x₀ : ℤ) * x₂ ^ 2) := by
        ring
      rw [hid]
      exact dvd_sub hm0_int_Q0 (dvd_mul_of_dvd_left hm0_int_x0 _)
    have hm0_nat_d2x2 : m₀ ∣ d.natAbs ^ 2 * x₂.natAbs ^ 4 := by
      have habs : (d ^ 2 * x₂ ^ 4).natAbs = d.natAbs ^ 2 * x₂.natAbs ^ 4 := by
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
      rw [← habs]
      exact Int.ofNat_dvd_left.mp hm0_int_d2x2
    have hcop_m0_x2 : Nat.Coprime m₀ (x₂.natAbs ^ 4) :=
      (hcop_x02.coprime_dvd_left hm0_dvd_x0).pow_right 4
    have hm0_dvd_d2 : m₀ ∣ d.natAbs ^ 2 := hcop_m0_x2.dvd_of_dvd_mul_right hm0_nat_d2x2
    exact Nat.le_of_dvd (Nat.pow_pos (Int.natAbs_pos.mpr hd_ne)) hm0_dvd_d2
  exact ⟨hl_pos, hl_le, hu_pos, hu_dvd_l3, hxtilde_pos, hlux0, hX0_le,
    hlx2, by rw [hlx2_abs]; exact hX2_le,
    hm0_pos, hm0_le_d2, hm1_pos, hgm0m1, hm1_dvd_X1⟩

/-- Squared norm `((X₀ : ℤ)² - d X₂²)² ∈ ℕ` evaluated at `X₀ = l * u * xt` and `X₂ = l * x₂`. -/
def fiberNormSq (d : ℤ) (l u xt : ℕ) (x₂ : ℤ) : ℕ :=
  ((((l * u * xt : ℕ) : ℤ) ^ 2 - d * ((l : ℤ) * x₂) ^ 2).natAbs) ^ 2

/-- Index set of outer tuples `(l, u, xt, x₂)` partitioning `primDivSet d B G M`. -/
def outerFiberIndex (N : ℕ) : Finset (ℕ × ℕ × ℕ × ℤ) :=
  (Finset.Icc 1 N).biUnion fun l =>
    ((l ^ 3).divisors).biUnion fun u =>
      (((Finset.Icc 1 N).filter (fun xt => l * u * xt ≤ N)) ×ˢ
       ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun x₂ => l * x₂.natAbs ≤ N))).image
        fun p => (l, u, p.1, p.2)

private lemma card_primDivSet_eq_sum_outerFiber {d : ℤ} (hd : ¬ IsSquare d)
    {B : ℝ} (hB0 : 0 ≤ B) {G M : ℕ} (hG : 1 ≤ G) (hGM : G ≤ M) :
    (#(primDivSet d B G M) : ℝ) =
      ∑ idx ∈ outerFiberIndex (Nat.floor B),
        (#(primFiber d B G M idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) : ℝ) := by
  set N : ℕ := Nat.floor B
  have hnat : #(primDivSet d B G M) =
      ∑ idx ∈ outerFiberIndex N,
        #(primFiber d B G M idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext X
      simp only [Finset.mem_biUnion, primFiber, Finset.mem_filter]
      constructor
      · intro hX
        obtain ⟨hl_pos, hl_le, hu_pos, hu_dvd_l3, hxt_pos, hlux0, hX0_le,
          hlx2, hlx2_le, _⟩ := primDivSet_arith_member hd hB0 hG hGM hX
        set l : ℕ := Nat.gcd X.1.natAbs X.2.2.natAbs
        set u : ℕ := Nat.gcd M (l ^ 4) / Nat.gcd M l
        set xt : ℕ := X.1.natAbs / (l * u)
        set x₂ : ℤ := X.2.2 / (l : ℤ)
        refine ⟨(l, u, xt, x₂), ?_, hX, rfl, rfl, hlux0.symm, hlx2.symm⟩
        unfold outerFiberIndex
        rw [Finset.mem_biUnion]
        refine ⟨l, Finset.mem_Icc.mpr ⟨hl_pos, hl_le⟩, ?_⟩
        rw [Finset.mem_biUnion]
        have hl3_ne : l ^ 3 ≠ 0 := pow_ne_zero 3 (by omega)
        refine ⟨u, Nat.mem_divisors.mpr ⟨hu_dvd_l3, hl3_ne⟩, ?_⟩
        rw [Finset.mem_image]
        have hxt_le : xt ≤ N := by
          calc xt ≤ (l * u) * xt := Nat.le_mul_of_pos_left xt (Nat.mul_pos hl_pos hu_pos)
            _ = X.1.natAbs := hlux0
            _ ≤ N := hX0_le
        have hx2_abs_le : x₂.natAbs ≤ N := by
          calc x₂.natAbs ≤ l * x₂.natAbs := Nat.le_mul_of_pos_left _ hl_pos
            _ ≤ N := hlx2_le
        refine ⟨(xt, x₂), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxt_pos, hxt_le⟩, by rw [hlux0]; exact hX0_le⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlx2_le⟩⟩, rfl⟩
      · rintro ⟨_, _, hX, _⟩
        exact hX
    · intro i₁ hi₁ i₂ hi₂ hne
      refine Finset.disjoint_filter.mpr fun X hX h1 h2 => hne ?_
      have hl1_eq : i₁.1 = i₂.1 := h1.1.symm.trans h2.1
      have hu_eq : i₁.2.1 = i₂.2.1 := by
        calc i₁.2.1 = Nat.gcd M (i₁.1 ^ 4) / Nat.gcd M i₁.1 := h1.2.1.symm
          _ = Nat.gcd M (i₂.1 ^ 4) / Nat.gcd M i₂.1 := by rw [hl1_eq]
          _ = i₂.2.1 := h2.2.1
      have hl_pos : 1 ≤ i₁.1 := by
        rw [← h1.1]
        have hm := (mem_primDivSet_iff hB0 hG hGM).mp hX
        exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hm.1.1.ne')
      have hu_pos : 1 ≤ i₁.2.1 := by
        rw [← h1.2.1]
        exact (gcd_l4_div_gcd_l_props M i₁.1 (le_trans hG hGM) hl_pos).2.2.2.2.1
      have hxt_eq : i₁.2.2.1 = i₂.2.2.1 := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hl_pos hu_pos)
        calc (i₁.1 * i₁.2.1) * i₁.2.2.1 = X.1.natAbs := h1.2.2.1.symm
          _ = (i₂.1 * i₂.2.1) * i₂.2.2.1 := h2.2.2.1
          _ = (i₁.1 * i₁.2.1) * i₂.2.2.1 := by rw [hl1_eq, hu_eq]
      have hx2_eq : i₁.2.2.2 = i₂.2.2.2 := by
        have hl_int_ne : (i₁.1 : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        apply mul_left_cancel₀ hl_int_ne
        calc (i₁.1 : ℤ) * i₁.2.2.2 = X.2.2 := h1.2.2.2.symm
          _ = (i₂.1 : ℤ) * i₂.2.2.2 := h2.2.2.2
          _ = (i₁.1 : ℤ) * i₂.2.2.2 := by rw [hl1_eq]
      exact Prod.ext hl1_eq (Prod.ext hu_eq (Prod.ext hxt_eq hx2_eq))
  exact_mod_cast hnat

private lemma card_primFiber_le {d : ℤ} (hd : ¬ IsSquare d)
    {B : ℝ} (hB0 : 0 ≤ B) {G M l u xt : ℕ} {x₂ : ℤ}
    (hG : 1 ≤ G) (hGM : G ≤ M) (hl : 1 ≤ l) (hu : 1 ≤ u) (hxt : 1 ≤ xt) :
    (#(primFiber d B G M l u xt x₂) : ℝ) ≤
      if M ∣ fiberNormSq d l u xt x₂ then
        2 * ((d.natAbs ^ 2 : ℕ) : ℝ) *
          (((Nat.gcd M (l ^ 4) : ℝ) ^ (1 - coneExpAlpha) * (G : ℝ) ^ coneExpAlpha) / (M : ℝ)) *
          B ^ (2 * coneExpAlpha) *
          (l : ℝ) ^ (-coneExpBeta) *
          (1 / ((xt : ℝ) ^ coneExpAlpha * ((max xt x₂.natAbs : ℕ) : ℝ) ^ coneExpBeta))
      else 0 := by
  by_cases hMdvdQ : M ∣ fiberNormSq d l u xt x₂
  · simp only [hMdvdQ, ↓reduceIte]
    by_cases hne : (primFiber d B G M l u xt x₂).Nonempty
    · obtain ⟨X_w, hXw_mem⟩ := hne
      have hXw_filt := Finset.mem_filter.mp hXw_mem
      have hXw_prim := hXw_filt.1
      rcases hXw_filt.2 with ⟨hl_eq_w, hu_eq_w, hlux_eq_w, hlx2_eq_w⟩
      have harith_w := primDivSet_arith_member hd hB0 hG hGM hXw_prim
      set g_l : ℕ := Nat.gcd M (l ^ 4)
      set M' : ℕ := M / g_l
      set m₀ : ℕ := Nat.gcd M' xt
      set m₁ : ℕ := M' / m₀
      have hxt_div_w : X_w.1.natAbs / (l * u) = xt := by
        rw [hlux_eq_w, Nat.mul_div_cancel_left xt (Nat.mul_pos hl hu)]
      have hm0_le_d2 : m₀ ≤ d.natAbs ^ 2 := by
        have h := harith_w.2.2.2.2.2.2.2.2.2.2.1
        dsimp [m₀, M', g_l]
        rwa [hl_eq_w, hu_eq_w, hxt_div_w] at h
      have hm1_pos : 1 ≤ m₁ := by
        have h := harith_w.2.2.2.2.2.2.2.2.2.2.2.1
        dsimp [m₁, m₀, M', g_l]
        rwa [hl_eq_w, hu_eq_w, hxt_div_w] at h
      have hgm0m1 : g_l * m₀ * m₁ = M := by
        have h := harith_w.2.2.2.2.2.2.2.2.2.2.2.2.1
        dsimp [m₁, m₀, M', g_l]
        rwa [hl_eq_w, hu_eq_w, hxt_div_w] at h
      have hM_pos : 1 ≤ M := le_trans hG hGM
      have hg_pos : 1 ≤ g_l := Nat.gcd_pos_of_pos_left (l ^ 4) hM_pos
      have hg_le_lu : g_l ≤ l * u := by
        have hprop := gcd_l4_div_gcd_l_props M l hM_pos hl
        have h := hprop.2.2.2.2.2.2.1
        rwa [hu_eq_w] at h
      set Λ : ℝ := (G : ℝ) * B ^ 2
      set X₀_low : ℝ := ((g_l * xt : ℕ) : ℝ)
      set H_low : ℝ := ((l * max xt x₂.natAbs : ℕ) : ℝ)
      have hΛ_nn : 0 ≤ Λ := by dsimp [Λ]; positivity
      have hX0_low_pos : 0 < X₀_low := Nat.cast_pos.mpr (Nat.mul_pos hg_pos hxt)
      have hH_low_pos : 0 < H_low :=
        Nat.cast_pos.mpr (Nat.mul_pos hl (le_trans hxt (le_max_left _ _)))
      have hm1_rpos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm1_pos
      set U_y : ℕ := Nat.floor ((Λ ^ coneExpAlpha /
        (X₀_low ^ coneExpAlpha * H_low ^ coneExpBeta)) / (m₁ : ℝ))
      let mapY1 : ℤ × ℤ × ℤ → ℤ := fun X => X.2.1 / (m₁ : ℤ)
      have hmaps : ∀ X ∈ primFiber d B G M l u xt x₂,
          mapY1 X ∈ (Finset.Icc (-(U_y : ℤ)) (U_y : ℤ)).filter (fun y : ℤ => y ≠ 0) := by
        intro X hX
        rcases Finset.mem_filter.mp hX with ⟨hX_prim, hl_eq, hu_eq, hlux_eq, hlx2_eq⟩
        have harith := primDivSet_arith_member hd hB0 hG hGM hX_prim
        have hxt_div : X.1.natAbs / (l * u) = xt := by
          rw [hlux_eq, Nat.mul_div_cancel_left xt (Nat.mul_pos hl hu)]
        have hm1_dvd : m₁ ∣ X.2.1.natAbs := by
          have h := harith.2.2.2.2.2.2.2.2.2.2.2.2.2
          dsimp [m₁, m₀, M', g_l]
          rwa [hl_eq, hu_eq, hxt_div] at h
        have hXp := (mem_primDivSet_iff hB0 hG hGM).mp hX_prim
        have hm1_int : (m₁ : ℤ) ∣ X.2.1 := Int.ofNat_dvd_left.mpr hm1_dvd
        have hX1_mul : (m₁ : ℤ) * (mapY1 X) = X.2.1 := Int.mul_ediv_cancel' hm1_int
        have hy_ne : mapY1 X ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hX1_mul; exact hXp.1.2.1 hX1_mul.symm
        have hX1_abs : m₁ * (mapY1 X).natAbs = X.2.1.natAbs := by
          have := congrArg Int.natAbs hX1_mul
          simpa [Int.natAbs_mul] using this
        have hX0_ge : g_l * xt ≤ X.1.natAbs := by
          rw [hlux_eq]
          exact Nat.mul_le_mul_right xt hg_le_lu
        have hH_ge : l * max xt x₂.natAbs ≤ chartMax3 X := by
          unfold chartMax3
          have hX2_abs : X.2.2.natAbs = l * x₂.natAbs := by
            rw [hlx2_eq, Int.natAbs_mul, Int.natAbs_natCast]
          rcases max_choice xt x₂.natAbs with h1 | h2
          · rw [h1]
            calc l * xt ≤ l * u * xt := by
                  have : l * xt ≤ l * (u * xt) :=
                    Nat.mul_le_mul_left l (Nat.le_mul_of_pos_left xt hu)
                  linarith
              _ = X.1.natAbs := hlux_eq.symm
              _ ≤ max X.1.natAbs (max X.2.1.natAbs X.2.2.natAbs) := le_max_left _ _
          · rw [h2, ← hX2_abs]
            exact le_trans (le_max_right _ _) (le_max_right _ _)
        have hX1_le_max : X.2.1.natAbs ≤ chartMax3 X :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        have hb1_nat : (g_l * xt) * X.2.1.natAbs * (l * max xt x₂.natAbs) ^ 2 ≤ chartNum d X := by
          calc (g_l * xt) * X.2.1.natAbs * (l * max xt x₂.natAbs) ^ 2
              ≤ X.1.natAbs * X.2.1.natAbs * (chartMax3 X) ^ 2 :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ hX0_ge) (Nat.pow_le_pow_left hH_ge 2)
            _ ≤ chartNum d X := le_max_left _ _
        have hb2_nat : (g_l * xt) * X.2.1.natAbs ^ 3 ≤ chartNum d X := by
          calc (g_l * xt) * X.2.1.natAbs ^ 3
              = (g_l * xt) * X.2.1.natAbs * X.2.1.natAbs ^ 2 := by ring
            _ ≤ X.1.natAbs * X.2.1.natAbs * (chartMax3 X) ^ 2 :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ hX0_ge) (Nat.pow_le_pow_left hX1_le_max 2)
            _ ≤ chartNum d X := le_max_left _ _
        have hb1 : X₀_low * (X.2.1.natAbs : ℝ) * H_low ^ 2 ≤ Λ := by
          have hr : ((((g_l * xt) * X.2.1.natAbs * (l * max xt x₂.natAbs) ^ 2 : ℕ) : ℝ)) ≤
              (chartNum d X : ℝ) := by exact_mod_cast hb1_nat
          dsimp [X₀_low, H_low, Λ]
          have hcast : ((((g_l * xt) * X.2.1.natAbs * (l * max xt x₂.natAbs) ^ 2 : ℕ) : ℝ)) =
              ((g_l * xt : ℕ) : ℝ) * (X.2.1.natAbs : ℝ) * ((l * max xt x₂.natAbs : ℕ) : ℝ) ^ 2 := by
            push_cast; ring
          linarith [hXp.2.1]
        have hb2 : X₀_low * (X.2.1.natAbs : ℝ) ^ 3 ≤ Λ := by
          have hr : ((((g_l * xt) * X.2.1.natAbs ^ 3 : ℕ) : ℝ)) ≤
              (chartNum d X : ℝ) := by exact_mod_cast hb2_nat
          dsimp [X₀_low, Λ]
          have hcast : ((((g_l * xt) * X.2.1.natAbs ^ 3 : ℕ) : ℝ)) =
              ((g_l * xt : ℕ) : ℝ) * (X.2.1.natAbs : ℝ) ^ 3 := by
            push_cast; ring
          linarith [hXp.2.1]
        have hgm := min_geometric_mean_cone hΛ_nn hX0_low_pos hH_low_pos
          (Nat.cast_nonneg _) hb1 hb2
        have hy_le : ((mapY1 X).natAbs : ℝ) ≤
            (Λ ^ coneExpAlpha / (X₀_low ^ coneExpAlpha * H_low ^ coneExpBeta)) / (m₁ : ℝ) := by
          rw [le_div_iff₀ hm1_rpos, mul_comm]
          have hmul_eq : (m₁ : ℝ) * ((mapY1 X).natAbs : ℝ) = (X.2.1.natAbs : ℝ) := by
            exact_mod_cast hX1_abs
          linarith
        have hy_fl : (mapY1 X).natAbs ≤ U_y := Nat.le_floor hy_le
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, hy_ne⟩
      have hinj : Set.InjOn mapY1 ↑(primFiber d B G M l u xt x₂) := by
        intro X₁ hX₁ X₂ hX₂ heq
        simp only [Finset.mem_coe] at hX₁ hX₂
        rcases Finset.mem_filter.mp hX₁ with ⟨hX₁_p, hl₁, hu₁, hlux₁, hlx2₁⟩
        rcases Finset.mem_filter.mp hX₂ with ⟨hX₂_p, hl₂, hu₂, hlux₂, hlx2₂⟩
        have hp₁ := (mem_primDivSet_iff hB0 hG hGM).mp hX₁_p
        have hp₂ := (mem_primDivSet_iff hB0 hG hGM).mp hX₂_p
        have h0_eq : X₁.1 = X₂.1 := by
          have hn : X₁.1.natAbs = X₂.1.natAbs := hlux₁.trans hlux₂.symm
          have hp10 := hp₁.1.1; have hp20 := hp₂.1.1; omega
        have h2_eq : X₁.2.2 = X₂.2.2 := hlx2₁.trans hlx2₂.symm
        have har₁ := primDivSet_arith_member hd hB0 hG hGM hX₁_p
        have har₂ := primDivSet_arith_member hd hB0 hG hGM hX₂_p
        have hxt_d₁ : X₁.1.natAbs / (l * u) = xt := by
          rw [hlux₁, Nat.mul_div_cancel_left xt (Nat.mul_pos hl hu)]
        have hxt_d₂ : X₂.1.natAbs / (l * u) = xt := by
          rw [hlux₂, Nat.mul_div_cancel_left xt (Nat.mul_pos hl hu)]
        have hm1_d₁ : m₁ ∣ X₁.2.1.natAbs := by
          have h := har₁.2.2.2.2.2.2.2.2.2.2.2.2.2
          dsimp [m₁, m₀, M', g_l]
          rwa [hl₁, hu₁, hxt_d₁] at h
        have hm1_d₂ : m₁ ∣ X₂.2.1.natAbs := by
          have h := har₂.2.2.2.2.2.2.2.2.2.2.2.2.2
          dsimp [m₁, m₀, M', g_l]
          rwa [hl₂, hu₂, hxt_d₂] at h
        have h1_eq : X₁.2.1 = X₂.2.1 := by
          calc X₁.2.1 = (m₁ : ℤ) * (mapY1 X₁) :=
                (Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr hm1_d₁)).symm
            _ = (m₁ : ℤ) * (mapY1 X₂) := by rw [heq]
            _ = X₂.2.1 := Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr hm1_d₂)
        exact Prod.ext h0_eq (Prod.ext h1_eq h2_eq)
      have hcard_le_Uy : (#(primFiber d B G M l u xt x₂) : ℝ) ≤ 2 * (U_y : ℝ) := by
        have hnat := Finset.card_le_card_of_injOn mapY1
          (fun X hX => Finset.mem_coe.mpr (hmaps X (Finset.mem_coe.mp hX))) hinj
        rw [card_nonzero_int_natAbs_le] at hnat
        exact_mod_cast hnat
      have hUy_le : (U_y : ℝ) ≤
          (Λ ^ coneExpAlpha / (X₀_low ^ coneExpAlpha * H_low ^ coneExpBeta)) *
            (((d.natAbs ^ 2 : ℕ) : ℝ) * (g_l : ℝ) / (M : ℝ)) := by
        have hfl : (U_y : ℝ) ≤
            (Λ ^ coneExpAlpha / (X₀_low ^ coneExpAlpha * H_low ^ coneExpBeta)) * (1 / (m₁ : ℝ)) := by
          dsimp [U_y]
          rw [← div_eq_mul_one_div]
          exact Nat.floor_le (by positivity)
        have hm1_inv : 1 / (m₁ : ℝ) ≤ ((d.natAbs ^ 2 : ℕ) : ℝ) * (g_l : ℝ) / (M : ℝ) := by
          have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
          rw [div_le_div_iff₀ hm1_rpos hM_rpos, one_mul]
          have hnat_le : M ≤ d.natAbs ^ 2 * g_l * m₁ := by
            rw [← hgm0m1]
            calc g_l * m₀ * m₁ = m₀ * g_l * m₁ := by ring
              _ ≤ d.natAbs ^ 2 * g_l * m₁ :=
                  Nat.mul_le_mul_right m₁ (Nat.mul_le_mul_right g_l hm0_le_d2)
          exact_mod_cast hnat_le
        exact le_trans hfl (mul_le_mul_of_nonneg_left hm1_inv (by positivity))
      -- Simplify powers of g_l, l, G, B
      have hα_nn : 0 ≤ coneExpAlpha := by unfold coneExpAlpha; norm_num
      have hΛ_eq : Λ ^ coneExpAlpha = (G : ℝ) ^ coneExpAlpha * B ^ (2 * coneExpAlpha) := by
        dsimp [Λ]
        rw [Real.mul_rpow (Nat.cast_nonneg _) (sq_nonneg B),
          ← Real.rpow_natCast B 2, ← Real.rpow_mul hB0]
        congr 2
      have hX0_eq : X₀_low ^ coneExpAlpha = (g_l : ℝ) ^ coneExpAlpha * (xt : ℝ) ^ coneExpAlpha := by
        dsimp [X₀_low]
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have hH_eq : H_low ^ coneExpBeta =
          (l : ℝ) ^ coneExpBeta * ((max xt x₂.natAbs : ℕ) : ℝ) ^ coneExpBeta := by
        dsimp [H_low]
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have hg_rpos : (0 : ℝ) < (g_l : ℝ) := Nat.cast_pos.mpr hg_pos
      have hl_rpos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
      have hg_cancel : (g_l : ℝ) / ((g_l : ℝ) ^ coneExpAlpha) =
          (g_l : ℝ) ^ (1 - coneExpAlpha) := by
        calc (g_l : ℝ) / ((g_l : ℝ) ^ coneExpAlpha)
            = (g_l : ℝ) ^ (1 : ℝ) / ((g_l : ℝ) ^ coneExpAlpha) := by rw [Real.rpow_one]
          _ = (g_l : ℝ) ^ (1 - coneExpAlpha) := (Real.rpow_sub hg_rpos 1 coneExpAlpha).symm
      have hl_inv : 1 / ((l : ℝ) ^ coneExpBeta) = (l : ℝ) ^ (-coneExpBeta) := by
        rw [one_div, ← Real.rpow_neg hl_rpos.le]
      calc (#(primFiber d B G M l u xt x₂) : ℝ)
          ≤ 2 * (U_y : ℝ) := hcard_le_Uy
        _ ≤ 2 * ((Λ ^ coneExpAlpha / (X₀_low ^ coneExpAlpha * H_low ^ coneExpBeta)) *
              (((d.natAbs ^ 2 : ℕ) : ℝ) * (g_l : ℝ) / (M : ℝ))) :=
            mul_le_mul_of_nonneg_left hUy_le (by norm_num)
        _ = 2 * ((d.natAbs ^ 2 : ℕ) : ℝ) *
              ((((g_l : ℝ) / ((g_l : ℝ) ^ coneExpAlpha)) * (G : ℝ) ^ coneExpAlpha) / (M : ℝ)) *
              B ^ (2 * coneExpAlpha) *
              (1 / ((l : ℝ) ^ coneExpBeta)) *
              (1 / ((xt : ℝ) ^ coneExpAlpha * ((max xt x₂.natAbs : ℕ) : ℝ) ^ coneExpBeta)) := by
            rw [hΛ_eq, hX0_eq, hH_eq]
            ring
        _ = 2 * ((d.natAbs ^ 2 : ℕ) : ℝ) *
              (((g_l : ℝ) ^ (1 - coneExpAlpha) * (G : ℝ) ^ coneExpAlpha) / (M : ℝ)) *
              B ^ (2 * coneExpAlpha) *
              (l : ℝ) ^ (-coneExpBeta) *
              (1 / ((xt : ℝ) ^ coneExpAlpha * ((max xt x₂.natAbs : ℕ) : ℝ) ^ coneExpBeta)) := by
            rw [hg_cancel, hl_inv]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty, Nat.cast_zero]
      positivity
  · simp only [hMdvdQ, ↓reduceIte]
    have hemp : primFiber d B G M l u xt x₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro X hX
      rcases Finset.mem_filter.mp hX with ⟨hXp, _, _, hlux, hlx2⟩
      have hm := (mem_primDivSet_iff hB0 hG hGM).mp hXp
      have hX1_int : X.1 = ((l * u * xt : ℕ) : ℤ) := by
        rw [← hlux]
        exact (Int.natAbs_of_nonneg hm.1.1.le).symm
      have hQ_eq : (X.1 ^ 2 - d * X.2.2 ^ 2).natAbs ^ 2 = fiberNormSq d l u xt x₂ := by
        unfold fiberNormSq
        rw [hX1_int, hlx2]
      have hdvd : M ∣ fiberNormSq d l u xt x₂ := by
        rw [← hQ_eq]
        exact hm.2.2.trans (Nat.gcd_dvd_right _ _)
      exact hMdvdQ hdvd
    simp [hemp]

private lemma mem_outerFiberIndex_props {N : ℕ} {idx : ℕ × ℕ × ℕ × ℤ}
    (h : idx ∈ outerFiberIndex N) :
    1 ≤ idx.1 ∧ idx.1 ≤ N ∧
    1 ≤ idx.2.1 ∧ idx.2.1 ∣ idx.1 ^ 3 ∧
    1 ≤ idx.2.2.1 ∧ idx.1 * idx.2.1 * idx.2.2.1 ≤ N ∧
    idx.1 * idx.2.2.2.natAbs ≤ N := by
  unfold outerFiberIndex at h
  rcases Finset.mem_biUnion.mp h with ⟨l, hl_mem, h1⟩
  rcases Finset.mem_biUnion.mp h1 with ⟨u, hu_mem, h2⟩
  rcases Finset.mem_image.mp h2 with ⟨⟨xt, x₂⟩, hp_mem, rfl⟩
  rcases Finset.mem_product.mp hp_mem with ⟨hxt_mem, hx2_mem⟩
  rcases Finset.mem_Icc.mp hl_mem with ⟨hl1, hlN⟩
  rcases Nat.mem_divisors.mp hu_mem with ⟨hu_dvd, hl3_ne⟩
  have hu1 : 1 ≤ u := Nat.pos_of_dvd_of_pos hu_dvd (Nat.pos_of_ne_zero hl3_ne)
  rcases Finset.mem_filter.mp hxt_mem with ⟨hxt_Icc, hluxt_le⟩
  rcases Finset.mem_filter.mp hx2_mem with ⟨_, hlx2_le⟩
  exact ⟨hl1, hlN, hu1, hu_dvd, (Finset.mem_Icc.mp hxt_Icc).1, hluxt_le, hlx2_le⟩

private lemma fiberNormSq_bounds {d : ℤ} (hd : ¬ IsSquare d)
    {N l u xt : ℕ} {x₂ : ℤ} (hl1 : 1 ≤ l) (hu1 : 1 ≤ u) (hxt1 : 1 ≤ xt)
    (hluxt : l * u * xt ≤ N) (hlx2 : l * x₂.natAbs ≤ N) :
    1 ≤ fiberNormSq d l u xt x₂ ∧
    fiberNormSq d l u xt x₂ ≤ (1 + d.natAbs) ^ 2 * N ^ 4 := by
  unfold fiberNormSq
  have hX0_ne : ((l * u * xt : ℕ) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.mul_pos hl1 hu1) hxt1).ne'
  refine ⟨norm_sq_pos_of_not_isSquare hd hX0_ne, ?_⟩
  have habs_le : ((((l * u * xt : ℕ) : ℤ) ^ 2 - d * ((l : ℤ) * x₂) ^ 2).natAbs) ≤
      (1 + d.natAbs) * N ^ 2 := by
    have htri := Int.natAbs_sub_le (((l * u * xt : ℕ) : ℤ) ^ 2) (d * ((l : ℤ) * x₂) ^ 2)
    have h1 : ((((l * u * xt : ℕ) : ℤ) ^ 2).natAbs) ≤ N ^ 2 := by
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.pow_le_pow_left hluxt 2
    have h2 : ((d * ((l : ℤ) * x₂) ^ 2).natAbs) ≤ d.natAbs * N ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left d.natAbs (Nat.pow_le_pow_left hlx2 2)
    calc ((((l * u * xt : ℕ) : ℤ) ^ 2 - d * ((l : ℤ) * x₂) ^ 2).natAbs)
        ≤ ((((l * u * xt : ℕ) : ℤ) ^ 2).natAbs) + ((d * ((l : ℤ) * x₂) ^ 2).natAbs) := htri
      _ ≤ N ^ 2 + d.natAbs * N ^ 2 := add_le_add h1 h2
      _ = (1 + d.natAbs) * N ^ 2 := by ring
  calc ((((l * u * xt : ℕ) : ℤ) ^ 2 - d * ((l : ℤ) * x₂) ^ 2).natAbs) ^ 2
      ≤ ((1 + d.natAbs) * N ^ 2) ^ 2 := Nat.pow_le_pow_left habs_le 2
    _ = (1 + d.natAbs) ^ 2 * N ^ 4 := by ring

private lemma finset_sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : (∑ b ∈ t a ∪ s.biUnion t, f b) ≤
        (∑ b ∈ t a, f b) + (∑ b ∈ s.biUnion t, f b) := by
      have hdisj : Disjoint (t a) ((s.biUnion t) \ (t a)) := Finset.disjoint_sdiff
      have heq : t a ∪ s.biUnion t = t a ∪ ((s.biUnion t) \ (t a)) := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      rw [heq, Finset.sum_union hdisj]
      have hsub : (∑ b ∈ (s.biUnion t) \ (t a), f b) ≤ ∑ b ∈ s.biUnion t, f b :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hf x)
      linarith
    linarith

private lemma finset_sum_image_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (g : α → β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.image g, f b) ≤ ∑ a ∈ s, f (g a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hf (g a)]
    · rw [Finset.sum_insert hmem]
      linarith

private lemma exists_outerFiberIndex_weight_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ,
      (∑ idx ∈ outerFiberIndex N,
        (idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
          (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
            ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta))) ≤ C := by
  obtain ⟨C₂, hC₂_ge1, hC₂⟩ := exists_sum_2d_cone_weight_bound
  obtain ⟨C_u, hCu_ge1, hCu⟩ := card_divisors_le_rpow (ε := (1 : ℝ) / 360) (by norm_num)
  set q : ℝ := 14683 / 14400
  have hq_gt1 : 1 < q := by dsimp [q]; norm_num
  have hsum_l : Summable fun l : ℕ => ((l : ℝ) ^ q)⁻¹ :=
    Real.summable_nat_rpow_inv.mpr hq_gt1
  set S_l : ℝ := ∑' l : ℕ, ((l : ℝ) ^ q)⁻¹
  have hSl_nn : 0 ≤ S_l := tsum_nonneg fun _ => by positivity
  refine ⟨max 1 (C_u * C₂ * S_l), le_max_left _ _, fun N => ?_⟩
  refine le_trans ?_ (le_max_right 1 (C_u * C₂ * S_l))
  let w : ℕ × ℕ × ℕ × ℤ → ℝ := fun idx =>
    (idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
      (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
        ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta))
  have hw_nn : ∀ idx, 0 ≤ w idx := fun _ => by dsimp [w]; positivity
  unfold outerFiberIndex
  have hstep1 := finset_sum_biUnion_le_of_nonneg (Finset.Icc 1 N)
    (fun l => ((l ^ 3).divisors).biUnion fun u =>
      (((Finset.Icc 1 N).filter (fun xt => l * u * xt ≤ N)) ×ˢ
       ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun x₂ => l * x₂.natAbs ≤ N))).image
        (fun p => (l, u, p.1, p.2))) w hw_nn
  refine le_trans hstep1 ?_
  have hl_each : ∀ l ∈ Finset.Icc 1 N,
      (∑ idx ∈ ((l ^ 3).divisors).biUnion (fun u =>
          (((Finset.Icc 1 N).filter (fun xt => l * u * xt ≤ N)) ×ˢ
           ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun x₂ => l * x₂.natAbs ≤ N))).image
            (fun p => (l, u, p.1, p.2))), w idx) ≤
      (C_u * C₂) * ((l : ℝ) ^ q)⁻¹ := by
    intro l hl_mem
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl_mem).1
    have hl_rpos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl1
    have hstep2 := finset_sum_biUnion_le_of_nonneg ((l ^ 3).divisors)
      (fun u =>
        (((Finset.Icc 1 N).filter (fun xt => l * u * xt ≤ N)) ×ˢ
         ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun x₂ => l * x₂.natAbs ≤ N))).image
          (fun p => (l, u, p.1, p.2))) w hw_nn
    refine le_trans hstep2 ?_
    have hu_each : ∀ u ∈ (l ^ 3).divisors,
        (∑ idx ∈ (((Finset.Icc 1 N).filter (fun xt => l * u * xt ≤ N)) ×ˢ
           ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun x₂ => l * x₂.natAbs ≤ N))).image
            (fun p => (l, u, p.1, p.2)), w idx) ≤
        (l : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) * C₂ := by
      intro u _
      have hstep3 := finset_sum_image_le_of_nonneg
        (((Finset.Icc 1 N).filter (fun xt => l * u * xt ≤ N)) ×ˢ
         ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun x₂ => l * x₂.natAbs ≤ N)))
        (fun p : ℕ × ℤ => (l, u, p.1, p.2)) w hw_nn
      refine le_trans hstep3 ?_
      have hsub_prod :
          ((Finset.Icc 1 N).filter (fun xt => l * u * xt ≤ N)) ×ˢ
            ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun x₂ => l * x₂.natAbs ≤ N)) ⊆
          (Finset.Icc 1 N) ×ˢ (Finset.Icc (-(N : ℤ)) (N : ℤ)) :=
        Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      calc ∑ p ∈ ((Finset.Icc 1 N).filter (fun xt => l * u * xt ≤ N)) ×ˢ
              ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun x₂ => l * x₂.natAbs ≤ N)),
              w (l, u, p.1, p.2)
          ≤ ∑ p ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc (-(N : ℤ)) (N : ℤ)), w (l, u, p.1, p.2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_prod (fun p _ _ => hw_nn _)
        _ = ∑ xt ∈ Finset.Icc 1 N, ∑ x₂ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w (l, u, xt, x₂) :=
            Finset.sum_product _ _ _
        _ = (l : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
              (∑ xt ∈ Finset.Icc 1 N, ∑ x₂ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                1 / ((xt : ℝ) ^ coneExpAlpha *
                  ((max xt x₂.natAbs : ℕ) : ℝ) ^ coneExpBeta)) := by
            dsimp [w]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun xt _ => ?_
            rw [Finset.mul_sum]
        _ ≤ (l : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) * C₂ :=
            mul_le_mul_of_nonneg_left (hC₂ N) (by positivity)
    have hdiv_l3 : (#((l ^ 3).divisors) : ℝ) ≤ C_u * (l : ℝ) ^ ((1 : ℝ) / 120) := by
      have h1 := hCu (l ^ 3) (Nat.one_le_pow 3 l hl1)
      have hpow : (((l ^ 3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 360) = (l : ℝ) ^ ((1 : ℝ) / 120) := by
        push_cast
        rw [← Real.rpow_natCast (l : ℝ) 3, ← Real.rpow_mul hl_rpos.le]
        congr 1; norm_num
      rwa [hpow] at h1
    calc ∑ u ∈ (l ^ 3).divisors, _
        ≤ ∑ _u ∈ (l ^ 3).divisors, ((l : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) * C₂) :=
          Finset.sum_le_sum hu_each
      _ = (#((l ^ 3).divisors) : ℝ) * ((l : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) * C₂) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_u * (l : ℝ) ^ ((1 : ℝ) / 120)) * ((l : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) * C₂) :=
          mul_le_mul_of_nonneg_right hdiv_l3 (by positivity)
      _ = (C_u * C₂) * ((l : ℝ) ^ ((1 : ℝ) / 120) * (l : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta)) := by
          ring
      _ = (C_u * C₂) * ((l : ℝ) ^ q)⁻¹ := by
          rw [← Real.rpow_add hl_rpos, ← Real.rpow_neg hl_rpos.le]
          congr 2; dsimp [q, coneExpBeta]; norm_num
  calc ∑ l ∈ Finset.Icc 1 N, _
      ≤ ∑ l ∈ Finset.Icc 1 N, (C_u * C₂) * ((l : ℝ) ^ q)⁻¹ := Finset.sum_le_sum hl_each
    _ = (C_u * C₂) * ∑ l ∈ Finset.Icc 1 N, ((l : ℝ) ^ q)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (C_u * C₂) * S_l :=
        mul_le_mul_of_nonneg_left
          (hsum_l.sum_le_tsum (Finset.Icc 1 N) (fun _ _ => by positivity)) (by positivity)
    _ = C_u * C₂ * S_l := by ring

/-- Power-saving `O_d(B^{3/2 - 1/800})` bound on the large-gcd tail `E_G` (`G > cutoffTG B`). -/
lemma tail_G_bound {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, (2 : ℝ) ^ (224 : ℕ) ≤ B →
      (∑ G ∈ Finset.Icc (cutoffTG B + 1) ((Nat.floor B) ^ 2),
        (#(primDivSet d B G G) : ℝ)) ≤
        C * B ^ ((3 : ℝ) / 2 - 1 / 800) := by
  have hd_ne : d ≠ 0 := ne_zero_of_not_isSquare hd
  obtain ⟨C_out, hCout_ge1, hCout⟩ := exists_outerFiberIndex_weight_bound
  obtain ⟨C_q, hCq_ge1, hCq⟩ := card_divisors_le_rpow (ε := (1 : ℝ) / 38400) (by norm_num)
  set K_d : ℝ := ((1 + d.natAbs : ℕ) : ℝ) ^ 2
  have hKd_pos : 0 < K_d := by dsimp [K_d]; positivity
  set C_G : ℝ := 4 * ((d.natAbs ^ 2 : ℕ) : ℝ) * C_q * (K_d ^ ((1 : ℝ) / 38400)) * C_out
  have hCG_pos : 0 < C_G := by
    dsimp [C_G]
    have hd2_pos : (0 : ℝ) < ((d.natAbs ^ 2 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pow_pos (Int.natAbs_pos.mpr hd_ne))
    positivity
  refine ⟨C_G, hCG_pos, fun B hB => ?_⟩
  have hB1 : 1 ≤ B := le_trans (by norm_num) hB
  have hB0 : 0 ≤ B := le_trans zero_le_one hB1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  set N : ℕ := Nat.floor B
  have hTG_ge2 : 2 ≤ cutoffTG B := by
    unfold cutoffTG
    refine Nat.le_floor ?_
    have h128 : (2 : ℝ) ≤ ((2 : ℝ) ^ (224 : ℕ)) ^ ((1 : ℝ) / 32) := by
      rw [← Real.rpow_natCast (2 : ℝ) 224, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact le_trans h128 (Real.rpow_le_rpow (by positivity) hB (by norm_num))
  have hTG_rge : B ^ ((1 : ℝ) / 32) / 2 ≤ (cutoffTG B : ℝ) := by
    have hlt := Nat.lt_floor_add_one (B ^ ((1 : ℝ) / 32))
    have h1_le : (1 : ℝ) ≤ (cutoffTG B : ℝ) := by
      have : 1 ≤ cutoffTG B := by omega
      exact_mod_cast this
    unfold cutoffTG at h1_le ⊢
    linarith
  have hTG_inv : (cutoffTG B : ℝ) ^ (-(1 : ℝ) / 18) ≤ 2 * B ^ (-(1 : ℝ) / 576) := by
    have hpos1 : 0 < B ^ ((1 : ℝ) / 32) / 2 := by positivity
    have hpos2 : 0 < (cutoffTG B : ℝ) := lt_of_lt_of_le hpos1 hTG_rge
    rw [show -(1 : ℝ) / 18 = -((1 : ℝ) / 18) by ring, Real.rpow_neg hpos2.le]
    have h1 : (B ^ ((1 : ℝ) / 32) / 2) ^ ((1 : ℝ) / 18) ≤ (cutoffTG B : ℝ) ^ ((1 : ℝ) / 18) :=
      Real.rpow_le_rpow hpos1.le hTG_rge (by norm_num)
    calc ((cutoffTG B : ℝ) ^ ((1 : ℝ) / 18))⁻¹
        ≤ ((B ^ ((1 : ℝ) / 32) / 2) ^ ((1 : ℝ) / 18))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hpos1 _) h1
      _ = ((2 : ℝ) ^ ((1 : ℝ) / 18)) * ((B ^ ((1 : ℝ) / 32)) ^ ((1 : ℝ) / 18))⁻¹ := by
          rw [Real.div_rpow (by positivity) (by norm_num), inv_div, div_eq_mul_inv]
      _ ≤ 2 * B ^ (-(1 : ℝ) / 576) := by
          have h2_le : (2 : ℝ) ^ ((1 : ℝ) / 18) ≤ 2 := by
            calc (2 : ℝ) ^ ((1 : ℝ) / 18) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          have hB_pow : ((B ^ ((1 : ℝ) / 32)) ^ ((1 : ℝ) / 18))⁻¹ = B ^ (-(1 : ℝ) / 576) := by
            rw [← Real.rpow_mul hB0, ← Real.rpow_neg hB0]
            congr 1; norm_num
          rw [hB_pow]
          exact mul_le_mul_of_nonneg_right h2_le (by positivity)
  have hratio_G : ∀ (G l : ℕ), cutoffTG B + 1 ≤ G → 1 ≤ l →
      (((Nat.gcd G (l ^ 4) : ℝ) ^ (1 - coneExpAlpha) * (G : ℝ) ^ coneExpAlpha) / (G : ℝ)) ≤
        (cutoffTG B : ℝ) ^ (-(1 : ℝ) / 18) * (l : ℝ) ^ ((2 : ℝ) / 9) := by
    intro G l hG_gt hl1
    have hG1 : 1 ≤ G := by omega
    have hG_rpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG1
    set g_l : ℕ := Nat.gcd G (l ^ 4)
    have hg_pos : 1 ≤ g_l := Nat.gcd_pos_of_pos_left _ hG1
    have hg_rpos : (0 : ℝ) < (g_l : ℝ) := Nat.cast_pos.mpr hg_pos
    have hg_le_G : (g_l : ℝ) ≤ (G : ℝ) :=
      by exact_mod_cast Nat.le_of_dvd hG1 (Nat.gcd_dvd_left _ _)
    have hg_le_l4 : (g_l : ℝ) ≤ ((l ^ 4 : ℕ) : ℝ) :=
      by exact_mod_cast Nat.le_of_dvd (Nat.one_le_pow 4 l hl1) (Nat.gcd_dvd_right _ _)
    have hG_pow : (G : ℝ) ^ coneExpAlpha / (G : ℝ) =
        (G : ℝ) ^ (-(1 - coneExpAlpha - 1 / 18)) * (G : ℝ) ^ (-(1 : ℝ) / 18) := by
      calc (G : ℝ) ^ coneExpAlpha / (G : ℝ)
          = (G : ℝ) ^ coneExpAlpha / (G : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (G : ℝ) ^ (coneExpAlpha - 1) := (Real.rpow_sub hG_rpos _ _).symm
        _ = (G : ℝ) ^ (-(1 - coneExpAlpha - 1 / 18) + (-(1 : ℝ) / 18)) := by congr 1; ring
        _ = (G : ℝ) ^ (-(1 - coneExpAlpha - 1 / 18)) * (G : ℝ) ^ (-(1 : ℝ) / 18) :=
            Real.rpow_add hG_rpos _ _
    have hg_split : (g_l : ℝ) ^ (1 - coneExpAlpha) =
        (g_l : ℝ) ^ (1 - coneExpAlpha - 1 / 18) * (g_l : ℝ) ^ ((1 : ℝ) / 18) := by
      rw [← Real.rpow_add hg_rpos]; congr 1; ring
    have h1 : (g_l : ℝ) ^ (1 - coneExpAlpha - 1 / 18) * (G : ℝ) ^ (-(1 - coneExpAlpha - 1 / 18)) ≤ 1 := by
      rw [Real.rpow_neg hG_rpos.le]
      refine mul_inv_le_one_of_le₀ ?_ (by positivity)
      exact Real.rpow_le_rpow hg_rpos.le hg_le_G (by unfold coneExpAlpha; norm_num)
    have h2 : (g_l : ℝ) ^ ((1 : ℝ) / 18) ≤ (l : ℝ) ^ ((2 : ℝ) / 9) := by
      calc (g_l : ℝ) ^ ((1 : ℝ) / 18)
          ≤ (((l ^ 4 : ℕ) : ℝ)) ^ ((1 : ℝ) / 18) :=
            Real.rpow_le_rpow hg_rpos.le hg_le_l4 (by norm_num)
        _ = (l : ℝ) ^ ((2 : ℝ) / 9) := by
            push_cast
            rw [← Real.rpow_natCast (l : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg _)]
            congr 1; norm_num
    have h3 : (G : ℝ) ^ (-(1 : ℝ) / 18) ≤ (cutoffTG B : ℝ) ^ (-(1 : ℝ) / 18) := by
      have hTG_pos : (0 : ℝ) < (cutoffTG B : ℝ) := by
        have : 1 ≤ cutoffTG B := by omega
        exact_mod_cast this
      have hTG_le_G : (cutoffTG B : ℝ) ≤ (G : ℝ) := by
        have : cutoffTG B ≤ G := by omega
        exact_mod_cast this
      rw [show -(1 : ℝ) / 18 = -((1 : ℝ) / 18) by ring,
        Real.rpow_neg hG_rpos.le, Real.rpow_neg hTG_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hTG_pos _)
        (Real.rpow_le_rpow hTG_pos.le hTG_le_G (by norm_num))
    calc ((g_l : ℝ) ^ (1 - coneExpAlpha) * (G : ℝ) ^ coneExpAlpha) / (G : ℝ)
        = (g_l : ℝ) ^ (1 - coneExpAlpha) * ((G : ℝ) ^ coneExpAlpha / (G : ℝ)) := by ring
      _ = ((g_l : ℝ) ^ (1 - coneExpAlpha - 1 / 18) * (G : ℝ) ^ (-(1 - coneExpAlpha - 1 / 18))) *
            ((G : ℝ) ^ (-(1 : ℝ) / 18) * (g_l : ℝ) ^ ((1 : ℝ) / 18)) := by
          rw [hg_split, hG_pow]; ring
      _ ≤ 1 * ((cutoffTG B : ℝ) ^ (-(1 : ℝ) / 18) * (l : ℝ) ^ ((2 : ℝ) / 9)) :=
          mul_le_mul h1 (mul_le_mul h3 h2 (by positivity) (by positivity))
            (by positivity) zero_le_one
      _ = (cutoffTG B : ℝ) ^ (-(1 : ℝ) / 18) * (l : ℝ) ^ ((2 : ℝ) / 9) := one_mul _
  -- Rewrite each #(primDivSet d B G G) over outerFiberIndex N and swap the finite sums
  have hrewrite :
      ∑ G ∈ Finset.Icc (cutoffTG B + 1) (N ^ 2), (#(primDivSet d B G G) : ℝ) =
        ∑ idx ∈ outerFiberIndex N,
          ∑ G ∈ Finset.Icc (cutoffTG B + 1) (N ^ 2),
            (#(primFiber d B G G idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) : ℝ) := by
    have h1 : ∀ G ∈ Finset.Icc (cutoffTG B + 1) (N ^ 2),
        (#(primDivSet d B G G) : ℝ) =
          ∑ idx ∈ outerFiberIndex N,
            (#(primFiber d B G G idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) : ℝ) := by
      intro G hG
      have hG1 : 1 ≤ G := by have := (Finset.mem_Icc.mp hG).1; omega
      exact card_primDivSet_eq_sum_outerFiber hd hB0 hG1 le_rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [hrewrite]
  have hidx_bound : ∀ idx ∈ outerFiberIndex N,
      (∑ G ∈ Finset.Icc (cutoffTG B + 1) (N ^ 2),
        (#(primFiber d B G G idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) : ℝ)) ≤
      (2 * ((d.natAbs ^ 2 : ℕ) : ℝ) * C_q * (K_d ^ ((1 : ℝ) / 38400)) *
        (cutoffTG B : ℝ) ^ (-(1 : ℝ) / 18) * B ^ (2 * coneExpAlpha + 1 / 9600)) *
        ((idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
          (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
            ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta))) := by
    intro idx hidx
    obtain ⟨hl1, _, hu1, _, hxt1, hluxt, hlx2⟩ := mem_outerFiberIndex_props hidx
    obtain ⟨hQ1, hQ_le⟩ := fiberNormSq_bounds hd hl1 hu1 hxt1 hluxt hlx2
    set Q : ℕ := fiberNormSq d idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
    have hl_rpos : (0 : ℝ) < (idx.1 : ℝ) := Nat.cast_pos.mpr hl1
    have hl_comb : (idx.1 : ℝ) ^ ((2 : ℝ) / 9) * (idx.1 : ℝ) ^ (-coneExpBeta) =
        (idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) := by
      rw [← Real.rpow_add hl_rpos, ← sub_eq_add_neg]
    have hG_each : ∀ G ∈ Finset.Icc (cutoffTG B + 1) (N ^ 2),
        (#(primFiber d B G G idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) : ℝ) ≤
          if G ∣ Q then
            (2 * ((d.natAbs ^ 2 : ℕ) : ℝ) *
              (cutoffTG B : ℝ) ^ (-(1 : ℝ) / 18) * B ^ (2 * coneExpAlpha)) *
              ((idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
                (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                  ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta)))
          else 0 := by
      intro G hG
      have hG_gt : cutoffTG B + 1 ≤ G := (Finset.mem_Icc.mp hG).1
      have hG1 : 1 ≤ G := by omega
      have hcf := card_primFiber_le hd hB0 (x₂ := idx.2.2.2) hG1 le_rfl hl1 hu1 hxt1
      rw [show fiberNormSq d idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 = Q from rfl] at hcf
      refine le_trans hcf ?_
      by_cases hdiv : G ∣ Q
      · simp only [hdiv, ↓reduceIte]
        have hrat := hratio_G G idx.1 hG_gt hl1
        calc 2 * ((d.natAbs ^ 2 : ℕ) : ℝ) *
                (((Nat.gcd G (idx.1 ^ 4) : ℝ) ^ (1 - coneExpAlpha) * (G : ℝ) ^ coneExpAlpha) / (G : ℝ)) *
                B ^ (2 * coneExpAlpha) *
                (idx.1 : ℝ) ^ (-coneExpBeta) *
                (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                  ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta))
            ≤ 2 * ((d.natAbs ^ 2 : ℕ) : ℝ) *
                ((cutoffTG B : ℝ) ^ (-(1 : ℝ) / 18) * (idx.1 : ℝ) ^ ((2 : ℝ) / 9)) *
                B ^ (2 * coneExpAlpha) *
                (idx.1 : ℝ) ^ (-coneExpBeta) *
                (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                  ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta)) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hrat (by positivity))
                    (by positivity))
                  (by positivity))
                (by positivity)
          _ = (2 * ((d.natAbs ^ 2 : ℕ) : ℝ) *
                (cutoffTG B : ℝ) ^ (-(1 : ℝ) / 18) * B ^ (2 * coneExpAlpha)) *
                (((idx.1 : ℝ) ^ ((2 : ℝ) / 9) * (idx.1 : ℝ) ^ (-coneExpBeta)) *
                  (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                    ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta))) := by ring
          _ = _ := by rw [hl_comb]
      · simp only [hdiv, ↓reduceIte, le_rfl]
    have hdiv_count :
        (((Finset.Icc (cutoffTG B + 1) (N ^ 2)).filter (· ∣ Q)).card : ℝ) ≤
          C_q * (K_d ^ ((1 : ℝ) / 38400)) * B ^ ((1 : ℝ) / 9600) := by
      have hsub : (Finset.Icc (cutoffTG B + 1) (N ^ 2)).filter (· ∣ Q) ⊆ Q.divisors := by
        intro G hG
        rw [Finset.mem_filter] at hG
        exact Nat.mem_divisors.mpr ⟨hG.2, by omega⟩
      have hQr_le : (Q : ℝ) ≤ K_d * B ^ 4 := by
        have hN_le : (N : ℝ) ≤ B := Nat.floor_le hB0
        calc (Q : ℝ) ≤ (((1 + d.natAbs) ^ 2 * N ^ 4 : ℕ) : ℝ) := by exact_mod_cast hQ_le
          _ = K_d * (N : ℝ) ^ 4 := by dsimp [K_d]; push_cast; ring
          _ ≤ K_d * B ^ 4 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le 4) hKd_pos.le
      calc (((Finset.Icc (cutoffTG B + 1) (N ^ 2)).filter (· ∣ Q)).card : ℝ)
          ≤ (#(Q.divisors) : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ C_q * (Q : ℝ) ^ ((1 : ℝ) / 38400) := hCq Q hQ1
        _ ≤ C_q * (K_d * B ^ 4) ^ ((1 : ℝ) / 38400) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hQr_le (by norm_num)) (by linarith)
        _ = C_q * (K_d ^ ((1 : ℝ) / 38400)) * B ^ ((1 : ℝ) / 9600) := by
            rw [Real.mul_rpow hKd_pos.le (by positivity),
              ← Real.rpow_natCast B 4, ← Real.rpow_mul hB0]
            have hb4 : B ^ ((4 : ℕ) * ((1 : ℝ) / 38400)) = B ^ ((1 : ℝ) / 9600) := by
              congr 1; norm_num
            rw [hb4]; ring
    calc ∑ G ∈ Finset.Icc (cutoffTG B + 1) (N ^ 2),
            (#(primFiber d B G G idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) : ℝ)
        ≤ ∑ G ∈ Finset.Icc (cutoffTG B + 1) (N ^ 2),
            (if G ∣ Q then
              (2 * ((d.natAbs ^ 2 : ℕ) : ℝ) *
                (cutoffTG B : ℝ) ^ (-(1 : ℝ) / 18) * B ^ (2 * coneExpAlpha)) *
                ((idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
                  (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                    ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta)))
             else 0) := Finset.sum_le_sum hG_each
      _ = (((Finset.Icc (cutoffTG B + 1) (N ^ 2)).filter (· ∣ Q)).card : ℝ) *
            ((2 * ((d.natAbs ^ 2 : ℕ) : ℝ) *
              (cutoffTG B : ℝ) ^ (-(1 : ℝ) / 18) * B ^ (2 * coneExpAlpha)) *
              ((idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
                (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                  ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta)))) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_q * (K_d ^ ((1 : ℝ) / 38400)) * B ^ ((1 : ℝ) / 9600)) *
            ((2 * ((d.natAbs ^ 2 : ℕ) : ℝ) *
              (cutoffTG B : ℝ) ^ (-(1 : ℝ) / 18) * B ^ (2 * coneExpAlpha)) *
              ((idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
                (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                  ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta)))) :=
          mul_le_mul_of_nonneg_right hdiv_count (by positivity)
      _ = (2 * ((d.natAbs ^ 2 : ℕ) : ℝ) * C_q * (K_d ^ ((1 : ℝ) / 38400)) *
            (cutoffTG B : ℝ) ^ (-(1 : ℝ) / 18) *
            (B ^ (2 * coneExpAlpha) * B ^ ((1 : ℝ) / 9600))) *
            ((idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
              (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta))) := by ring
      _ = _ := by rw [← Real.rpow_add hB_pos]
  calc ∑ idx ∈ outerFiberIndex N,
          ∑ G ∈ Finset.Icc (cutoffTG B + 1) (N ^ 2),
            (#(primFiber d B G G idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) : ℝ)
      ≤ ∑ idx ∈ outerFiberIndex N,
          (2 * ((d.natAbs ^ 2 : ℕ) : ℝ) * C_q * (K_d ^ ((1 : ℝ) / 38400)) *
            (cutoffTG B : ℝ) ^ (-(1 : ℝ) / 18) * B ^ (2 * coneExpAlpha + 1 / 9600)) *
            ((idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
              (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta))) :=
        Finset.sum_le_sum hidx_bound
    _ = (2 * ((d.natAbs ^ 2 : ℕ) : ℝ) * C_q * (K_d ^ ((1 : ℝ) / 38400)) *
          (cutoffTG B : ℝ) ^ (-(1 : ℝ) / 18) * B ^ (2 * coneExpAlpha + 1 / 9600)) *
          (∑ idx ∈ outerFiberIndex N,
            (idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
              (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta))) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * ((d.natAbs ^ 2 : ℕ) : ℝ) * C_q * (K_d ^ ((1 : ℝ) / 38400)) *
          (2 * B ^ (-(1 : ℝ) / 576)) * B ^ (2 * coneExpAlpha + 1 / 9600)) * C_out := by
        have hm1 : 2 * ((d.natAbs ^ 2 : ℕ) : ℝ) * C_q * (K_d ^ ((1 : ℝ) / 38400)) *
            (cutoffTG B : ℝ) ^ (-(1 : ℝ) / 18) * B ^ (2 * coneExpAlpha + 1 / 9600) ≤
            2 * ((d.natAbs ^ 2 : ℕ) : ℝ) * C_q * (K_d ^ ((1 : ℝ) / 38400)) *
            (2 * B ^ (-(1 : ℝ) / 576)) * B ^ (2 * coneExpAlpha + 1 / 9600) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hTG_inv (by positivity)) (by positivity)
        have hnn_sum : 0 ≤ ∑ idx ∈ outerFiberIndex N,
            (idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
              (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        exact mul_le_mul hm1 (hCout N) hnn_sum (by positivity)
    _ = C_G * (B ^ (-(1 : ℝ) / 576) * B ^ (2 * coneExpAlpha + 1 / 9600)) := by
        dsimp [C_G]; ring
    _ = C_G * B ^ (-(1 : ℝ) / 576 + (2 * coneExpAlpha + 1 / 9600)) := by
        rw [← Real.rpow_add hB_pos]
    _ ≤ C_G * B ^ ((3 : ℝ) / 2 - 1 / 800) := by
        refine mul_le_mul_of_nonneg_left ?_ hCG_pos.le
        exact Real.rpow_le_rpow_of_exponent_le hB1 (by unfold coneExpAlpha; norm_num)

/-- Power-saving `O_d(B^{3/2 - 1/800})` bound on the Möbius divisor tail `E_h`
(`1 ≤ G ≤ cutoffTG B`, `h > cutoffTh B`). -/
lemma tail_h_bound {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, (2 : ℝ) ^ (224 : ℕ) ≤ B →
      (∑ G ∈ Finset.Icc 1 (cutoffTG B),
        ∑ h ∈ Finset.Icc (cutoffTh B + 1) (Nat.floor (B ^ 2)),
          (#(primDivSet d B G (G * h)) : ℝ)) ≤
        C * B ^ ((3 : ℝ) / 2 - 1 / 800) := by
  have hd_ne : d ≠ 0 := ne_zero_of_not_isSquare hd
  obtain ⟨C_out, hCout_ge1, hCout⟩ := exists_outerFiberIndex_weight_bound
  obtain ⟨C_q, hCq_ge1, hCq⟩ := card_divisors_le_rpow (ε := (1 : ℝ) / 76800) (by norm_num)
  set K_d : ℝ := ((1 + d.natAbs : ℕ) : ℝ) ^ 2
  have hKd_pos : 0 < K_d := by dsimp [K_d]; positivity
  set C_h : ℝ := 4 * ((d.natAbs ^ 2 : ℕ) : ℝ) * (C_q ^ 2) * (K_d ^ ((1 : ℝ) / 38400)) * C_out
  have hCh_pos : 0 < C_h := by
    dsimp [C_h]
    have hd2_pos : (0 : ℝ) < ((d.natAbs ^ 2 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pow_pos (Int.natAbs_pos.mpr hd_ne))
    positivity
  refine ⟨C_h, hCh_pos, fun B hB => ?_⟩
  have hB1 : 1 ≤ B := le_trans (by norm_num) hB
  have hB0 : 0 ≤ B := le_trans zero_le_one hB1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  set N : ℕ := Nat.floor B
  have hTh_ge2 : 2 ≤ cutoffTh B := by
    unfold cutoffTh
    refine Nat.le_floor ?_
    have h224 : (2 : ℝ) ≤ ((2 : ℝ) ^ (224 : ℕ)) ^ ((1 : ℝ) / 224) := by
      rw [← Real.rpow_natCast (2 : ℝ) 224, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact le_trans h224 (Real.rpow_le_rpow (by positivity) hB (by norm_num))
  have hTh_rge : B ^ ((1 : ℝ) / 224) / 2 ≤ (cutoffTh B : ℝ) := by
    have hlt := Nat.lt_floor_add_one (B ^ ((1 : ℝ) / 224))
    have h1_le : (1 : ℝ) ≤ (cutoffTh B : ℝ) := by
      have : 1 ≤ cutoffTh B := by omega
      exact_mod_cast this
    unfold cutoffTh at h1_le ⊢
    linarith
  have hTh_inv : (cutoffTh B : ℝ) ^ (-(3 : ℝ) / 4) ≤ 2 * B ^ (-(3 : ℝ) / 896) := by
    have hpos1 : 0 < B ^ ((1 : ℝ) / 224) / 2 := by positivity
    have hpos2 : 0 < (cutoffTh B : ℝ) := lt_of_lt_of_le hpos1 hTh_rge
    rw [show -(3 : ℝ) / 4 = -((3 : ℝ) / 4) by ring, Real.rpow_neg hpos2.le]
    have h1 : (B ^ ((1 : ℝ) / 224) / 2) ^ ((3 : ℝ) / 4) ≤ (cutoffTh B : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow hpos1.le hTh_rge (by norm_num)
    calc ((cutoffTh B : ℝ) ^ ((3 : ℝ) / 4))⁻¹
        ≤ ((B ^ ((1 : ℝ) / 224) / 2) ^ ((3 : ℝ) / 4))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hpos1 _) h1
      _ = ((2 : ℝ) ^ ((3 : ℝ) / 4)) * ((B ^ ((1 : ℝ) / 224)) ^ ((3 : ℝ) / 4))⁻¹ := by
          rw [Real.div_rpow (by positivity) (by norm_num), inv_div, div_eq_mul_inv]
      _ ≤ 2 * B ^ (-(3 : ℝ) / 896) := by
          have h2_le : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
            calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          have hB_pow : ((B ^ ((1 : ℝ) / 224)) ^ ((3 : ℝ) / 4))⁻¹ = B ^ (-(3 : ℝ) / 896) := by
            rw [← Real.rpow_mul hB0, ← Real.rpow_neg hB0]
            congr 1; norm_num
          rw [hB_pow]
          exact mul_le_mul_of_nonneg_right h2_le (by positivity)
  have hratio_h : ∀ (G h l : ℕ), 1 ≤ G → cutoffTh B + 1 ≤ h → 1 ≤ l →
      (((Nat.gcd (G * h) (l ^ 4) : ℝ) ^ (1 - coneExpAlpha) * (G : ℝ) ^ coneExpAlpha) /
        ((G * h : ℕ) : ℝ)) ≤
        (cutoffTh B : ℝ) ^ (-(3 : ℝ) / 4) * (l : ℝ) ^ ((2 : ℝ) / 9) := by
    intro G h l hG1 hh_gt hl1
    have hh1 : 1 ≤ h := by omega
    have hGh1 : 1 ≤ G * h := Nat.mul_pos hG1 hh1
    have hG_rpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG1
    have hh_rpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
    have hG_ge1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG1
    have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    set g_l : ℕ := Nat.gcd (G * h) (l ^ 4)
    have hg_pos : 1 ≤ g_l := Nat.gcd_pos_of_pos_left _ hGh1
    have hg_rpos : (0 : ℝ) < (g_l : ℝ) := Nat.cast_pos.mpr hg_pos
    have hg_le_Gh : (g_l : ℝ) ≤ (G : ℝ) * (h : ℝ) := by
      have : g_l ≤ G * h := Nat.le_of_dvd hGh1 (Nat.gcd_dvd_left _ _)
      exact_mod_cast this
    have hg_le_l4 : (g_l : ℝ) ≤ ((l ^ 4 : ℕ) : ℝ) :=
      by exact_mod_cast Nat.le_of_dvd (Nat.one_le_pow 4 l hl1) (Nat.gcd_dvd_right _ _)
    have hg_split : (g_l : ℝ) ^ (1 - coneExpAlpha) =
        (g_l : ℝ) ^ (1 - coneExpAlpha - 1 / 18) * (g_l : ℝ) ^ ((1 : ℝ) / 18) := by
      rw [← Real.rpow_add hg_rpos]; congr 1; ring
    have hg1_le : (g_l : ℝ) ^ (1 - coneExpAlpha - 1 / 18) ≤
        (G : ℝ) ^ (1 - coneExpAlpha - 1 / 18) * (h : ℝ) ^ (1 - coneExpAlpha - 1 / 18) := by
      calc (g_l : ℝ) ^ (1 - coneExpAlpha - 1 / 18)
          ≤ ((G : ℝ) * (h : ℝ)) ^ (1 - coneExpAlpha - 1 / 18) :=
            Real.rpow_le_rpow hg_rpos.le hg_le_Gh (by unfold coneExpAlpha; norm_num)
        _ = (G : ℝ) ^ (1 - coneExpAlpha - 1 / 18) * (h : ℝ) ^ (1 - coneExpAlpha - 1 / 18) :=
            Real.mul_rpow hG_rpos.le hh_rpos.le
    have hG_part :
        ((G : ℝ) ^ (1 - coneExpAlpha - 1 / 18) * (G : ℝ) ^ coneExpAlpha) / (G : ℝ) ≤ 1 := by
      calc ((G : ℝ) ^ (1 - coneExpAlpha - 1 / 18) * (G : ℝ) ^ coneExpAlpha) / (G : ℝ)
          = (G : ℝ) ^ (1 - (1 : ℝ) / 18) / (G : ℝ) ^ (1 : ℝ) := by
              rw [← Real.rpow_add hG_rpos, Real.rpow_one]; congr 2; ring
        _ = (G : ℝ) ^ (-((1 : ℝ) / 18)) := by
              rw [← Real.rpow_sub hG_rpos]; congr 1; ring
        _ ≤ 1 := by
              rw [Real.rpow_neg hG_rpos.le]
              exact inv_le_one_of_one_le₀ (Real.one_le_rpow hG_ge1 (by norm_num))
    have hh_part :
        (h : ℝ) ^ (1 - coneExpAlpha - 1 / 18) / (h : ℝ) ≤
          (cutoffTh B : ℝ) ^ (-(3 : ℝ) / 4) := by
      have hh_eq : (h : ℝ) ^ (1 - coneExpAlpha - 1 / 18) / (h : ℝ) =
          (h : ℝ) ^ (-(coneExpAlpha + 1 / 18)) := by
        calc (h : ℝ) ^ (1 - coneExpAlpha - 1 / 18) / (h : ℝ)
            = (h : ℝ) ^ (1 - coneExpAlpha - 1 / 18) / (h : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (h : ℝ) ^ (-(coneExpAlpha + 1 / 18)) := by
              rw [← Real.rpow_sub hh_rpos]; congr 1; ring
      have hh_le1 : (h : ℝ) ^ (-(coneExpAlpha + 1 / 18)) ≤ (h : ℝ) ^ (-(3 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le hh_ge1 (by unfold coneExpAlpha; norm_num)
      have hTh_pos : (0 : ℝ) < (cutoffTh B : ℝ) := by
        have : 1 ≤ cutoffTh B := by omega
        exact_mod_cast this
      have hTh_le_h : (cutoffTh B : ℝ) ≤ (h : ℝ) := by
        have : cutoffTh B ≤ h := by omega
        exact_mod_cast this
      have hh_le2 : (h : ℝ) ^ (-(3 : ℝ) / 4) ≤ (cutoffTh B : ℝ) ^ (-(3 : ℝ) / 4) := by
        rw [show -(3 : ℝ) / 4 = -((3 : ℝ) / 4) by ring,
          Real.rpow_neg hh_rpos.le, Real.rpow_neg hTh_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hTh_pos _)
          (Real.rpow_le_rpow hTh_pos.le hTh_le_h (by norm_num))
      linarith
    have hl_part : (g_l : ℝ) ^ ((1 : ℝ) / 18) ≤ (l : ℝ) ^ ((2 : ℝ) / 9) := by
      calc (g_l : ℝ) ^ ((1 : ℝ) / 18)
          ≤ (((l ^ 4 : ℕ) : ℝ)) ^ ((1 : ℝ) / 18) :=
            Real.rpow_le_rpow hg_rpos.le hg_le_l4 (by norm_num)
        _ = (l : ℝ) ^ ((2 : ℝ) / 9) := by
            push_cast
            rw [← Real.rpow_natCast (l : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg _)]
            congr 1; norm_num
    rw [Nat.cast_mul, hg_split]
    calc (((g_l : ℝ) ^ (1 - coneExpAlpha - 1 / 18) * (g_l : ℝ) ^ ((1 : ℝ) / 18)) *
            (G : ℝ) ^ coneExpAlpha) / ((G : ℝ) * (h : ℝ))
        ≤ (((G : ℝ) ^ (1 - coneExpAlpha - 1 / 18) * (h : ℝ) ^ (1 - coneExpAlpha - 1 / 18)) *
            (g_l : ℝ) ^ ((1 : ℝ) / 18) * (G : ℝ) ^ coneExpAlpha) / ((G : ℝ) * (h : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hg1_le (by positivity)) (by positivity)
      _ = (((G : ℝ) ^ (1 - coneExpAlpha - 1 / 18) * (G : ℝ) ^ coneExpAlpha) / (G : ℝ)) *
            (((h : ℝ) ^ (1 - coneExpAlpha - 1 / 18) / (h : ℝ)) *
              (g_l : ℝ) ^ ((1 : ℝ) / 18)) := by ring
      _ ≤ 1 * ((cutoffTh B : ℝ) ^ (-(3 : ℝ) / 4) * (l : ℝ) ^ ((2 : ℝ) / 9)) :=
          mul_le_mul hG_part (mul_le_mul hh_part hl_part (by positivity) (by positivity))
            (by positivity) zero_le_one
      _ = (cutoffTh B : ℝ) ^ (-(3 : ℝ) / 4) * (l : ℝ) ^ ((2 : ℝ) / 9) := one_mul _
  set S_Gh : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 (cutoffTG B)) ×ˢ (Finset.Icc (cutoffTh B + 1) (Nat.floor (B ^ 2)))
  have hrewrite :
      (∑ G ∈ Finset.Icc 1 (cutoffTG B),
        ∑ h ∈ Finset.Icc (cutoffTh B + 1) (Nat.floor (B ^ 2)),
          (#(primDivSet d B G (G * h)) : ℝ)) =
      ∑ idx ∈ outerFiberIndex N,
        ∑ p ∈ S_Gh,
          (#(primFiber d B p.1 (p.1 * p.2) idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) : ℝ) := by
    rw [← Finset.sum_product']
    have h1 : ∀ p ∈ S_Gh,
        (#(primDivSet d B p.1 (p.1 * p.2)) : ℝ) =
          ∑ idx ∈ outerFiberIndex N,
            (#(primFiber d B p.1 (p.1 * p.2) idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) : ℝ) := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hG, hh⟩
      have hG1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hG).1
      have hh1 : 1 ≤ p.2 := by have := (Finset.mem_Icc.mp hh).1; omega
      exact card_primDivSet_eq_sum_outerFiber hd hB0 hG1 (Nat.le_mul_of_pos_right p.1 hh1)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [hrewrite]
  have hidx_bound : ∀ idx ∈ outerFiberIndex N,
      (∑ p ∈ S_Gh,
        (#(primFiber d B p.1 (p.1 * p.2) idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) : ℝ)) ≤
      (2 * ((d.natAbs ^ 2 : ℕ) : ℝ) * (C_q ^ 2) * (K_d ^ ((1 : ℝ) / 38400)) *
        (cutoffTh B : ℝ) ^ (-(3 : ℝ) / 4) * B ^ (2 * coneExpAlpha + 1 / 9600)) *
        ((idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
          (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
            ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta))) := by
    intro idx hidx
    obtain ⟨hl1, _, hu1, _, hxt1, hluxt, hlx2⟩ := mem_outerFiberIndex_props hidx
    obtain ⟨hQ1, hQ_le⟩ := fiberNormSq_bounds hd hl1 hu1 hxt1 hluxt hlx2
    set Q : ℕ := fiberNormSq d idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
    have hl_rpos : (0 : ℝ) < (idx.1 : ℝ) := Nat.cast_pos.mpr hl1
    have hl_comb : (idx.1 : ℝ) ^ ((2 : ℝ) / 9) * (idx.1 : ℝ) ^ (-coneExpBeta) =
        (idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) := by
      rw [← Real.rpow_add hl_rpos, ← sub_eq_add_neg]
    have hp_each : ∀ p ∈ S_Gh,
        (#(primFiber d B p.1 (p.1 * p.2) idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) : ℝ) ≤
          if p.1 * p.2 ∣ Q then
            (2 * ((d.natAbs ^ 2 : ℕ) : ℝ) *
              (cutoffTh B : ℝ) ^ (-(3 : ℝ) / 4) * B ^ (2 * coneExpAlpha)) *
              ((idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
                (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                  ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta)))
          else 0 := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hG_mem, hh_mem⟩
      have hG1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hG_mem).1
      have hh_gt : cutoffTh B + 1 ≤ p.2 := (Finset.mem_Icc.mp hh_mem).1
      have hh1 : 1 ≤ p.2 := by omega
      have hcf := card_primFiber_le hd hB0 (x₂ := idx.2.2.2) hG1
        (Nat.le_mul_of_pos_right p.1 hh1) hl1 hu1 hxt1
      rw [show fiberNormSq d idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 = Q from rfl] at hcf
      refine le_trans hcf ?_
      by_cases hdiv : p.1 * p.2 ∣ Q
      · simp only [hdiv, ↓reduceIte]
        have hrat := hratio_h p.1 p.2 idx.1 hG1 hh_gt hl1
        calc 2 * ((d.natAbs ^ 2 : ℕ) : ℝ) *
                (((Nat.gcd (p.1 * p.2) (idx.1 ^ 4) : ℝ) ^ (1 - coneExpAlpha) *
                  (p.1 : ℝ) ^ coneExpAlpha) / ((p.1 * p.2 : ℕ) : ℝ)) *
                B ^ (2 * coneExpAlpha) *
                (idx.1 : ℝ) ^ (-coneExpBeta) *
                (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                  ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta))
            ≤ 2 * ((d.natAbs ^ 2 : ℕ) : ℝ) *
                ((cutoffTh B : ℝ) ^ (-(3 : ℝ) / 4) * (idx.1 : ℝ) ^ ((2 : ℝ) / 9)) *
                B ^ (2 * coneExpAlpha) *
                (idx.1 : ℝ) ^ (-coneExpBeta) *
                (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                  ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta)) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hrat (by positivity))
                    (by positivity))
                  (by positivity))
                (by positivity)
          _ = (2 * ((d.natAbs ^ 2 : ℕ) : ℝ) *
                (cutoffTh B : ℝ) ^ (-(3 : ℝ) / 4) * B ^ (2 * coneExpAlpha)) *
                (((idx.1 : ℝ) ^ ((2 : ℝ) / 9) * (idx.1 : ℝ) ^ (-coneExpBeta)) *
                  (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                    ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta))) := by ring
          _ = _ := by rw [hl_comb]
      · simp only [hdiv, ↓reduceIte, le_rfl]
    have hdiv_count :
        ((S_Gh.filter (fun p => p.1 * p.2 ∣ Q)).card : ℝ) ≤
          (C_q ^ 2) * (K_d ^ ((1 : ℝ) / 38400)) * B ^ ((1 : ℝ) / 9600) := by
      have hsub : S_Gh.filter (fun p => p.1 * p.2 ∣ Q) ⊆ Q.divisors ×ˢ Q.divisors := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
        exact ⟨⟨(dvd_mul_right p.1 p.2).trans hp.2, by omega⟩,
          ⟨(dvd_mul_left p.2 p.1).trans hp.2, by omega⟩⟩
      have hQr_le : (Q : ℝ) ≤ K_d * B ^ 4 := by
        have hN_le : (N : ℝ) ≤ B := Nat.floor_le hB0
        calc (Q : ℝ) ≤ (((1 + d.natAbs) ^ 2 * N ^ 4 : ℕ) : ℝ) := by exact_mod_cast hQ_le
          _ = K_d * (N : ℝ) ^ 4 := by dsimp [K_d]; push_cast; ring
          _ ≤ K_d * B ^ 4 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le 4) hKd_pos.le
      calc ((S_Gh.filter (fun p => p.1 * p.2 ∣ Q)).card : ℝ)
          ≤ (#(Q.divisors ×ˢ Q.divisors) : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ = (#(Q.divisors) : ℝ) ^ 2 := by rw [Finset.card_product]; push_cast; ring
        _ ≤ (C_q * (Q : ℝ) ^ ((1 : ℝ) / 76800)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hCq Q hQ1) 2
        _ = (C_q ^ 2) * (Q : ℝ) ^ ((1 : ℝ) / 38400) := by
            rw [mul_pow, ← Real.rpow_natCast ((Q : ℝ) ^ _) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
            congr 2; norm_num
        _ ≤ (C_q ^ 2) * (K_d * B ^ 4) ^ ((1 : ℝ) / 38400) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hQr_le (by norm_num)) (by positivity)
        _ = (C_q ^ 2) * (K_d ^ ((1 : ℝ) / 38400)) * B ^ ((1 : ℝ) / 9600) := by
            rw [Real.mul_rpow hKd_pos.le (by positivity),
              ← Real.rpow_natCast B 4, ← Real.rpow_mul hB0]
            have hb4 : B ^ ((4 : ℕ) * ((1 : ℝ) / 38400)) = B ^ ((1 : ℝ) / 9600) := by
              congr 1; norm_num
            rw [hb4]; ring
    calc ∑ p ∈ S_Gh,
            (#(primFiber d B p.1 (p.1 * p.2) idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) : ℝ)
        ≤ ∑ p ∈ S_Gh,
            (if p.1 * p.2 ∣ Q then
              (2 * ((d.natAbs ^ 2 : ℕ) : ℝ) *
                (cutoffTh B : ℝ) ^ (-(3 : ℝ) / 4) * B ^ (2 * coneExpAlpha)) *
                ((idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
                  (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                    ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta)))
             else 0) := Finset.sum_le_sum hp_each
      _ = ((S_Gh.filter (fun p => p.1 * p.2 ∣ Q)).card : ℝ) *
            ((2 * ((d.natAbs ^ 2 : ℕ) : ℝ) *
              (cutoffTh B : ℝ) ^ (-(3 : ℝ) / 4) * B ^ (2 * coneExpAlpha)) *
              ((idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
                (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                  ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta)))) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((C_q ^ 2) * (K_d ^ ((1 : ℝ) / 38400)) * B ^ ((1 : ℝ) / 9600)) *
            ((2 * ((d.natAbs ^ 2 : ℕ) : ℝ) *
              (cutoffTh B : ℝ) ^ (-(3 : ℝ) / 4) * B ^ (2 * coneExpAlpha)) *
              ((idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
                (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                  ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta)))) :=
          mul_le_mul_of_nonneg_right hdiv_count (by positivity)
      _ = (2 * ((d.natAbs ^ 2 : ℕ) : ℝ) * (C_q ^ 2) * (K_d ^ ((1 : ℝ) / 38400)) *
            (cutoffTh B : ℝ) ^ (-(3 : ℝ) / 4) *
            (B ^ (2 * coneExpAlpha) * B ^ ((1 : ℝ) / 9600))) *
            ((idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
              (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta))) := by ring
      _ = _ := by rw [← Real.rpow_add hB_pos]
  calc ∑ idx ∈ outerFiberIndex N,
          ∑ p ∈ S_Gh,
            (#(primFiber d B p.1 (p.1 * p.2) idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) : ℝ)
      ≤ ∑ idx ∈ outerFiberIndex N,
          (2 * ((d.natAbs ^ 2 : ℕ) : ℝ) * (C_q ^ 2) * (K_d ^ ((1 : ℝ) / 38400)) *
            (cutoffTh B : ℝ) ^ (-(3 : ℝ) / 4) * B ^ (2 * coneExpAlpha + 1 / 9600)) *
            ((idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
              (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta))) :=
        Finset.sum_le_sum hidx_bound
    _ = (2 * ((d.natAbs ^ 2 : ℕ) : ℝ) * (C_q ^ 2) * (K_d ^ ((1 : ℝ) / 38400)) *
          (cutoffTh B : ℝ) ^ (-(3 : ℝ) / 4) * B ^ (2 * coneExpAlpha + 1 / 9600)) *
          (∑ idx ∈ outerFiberIndex N,
            (idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
              (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta))) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * ((d.natAbs ^ 2 : ℕ) : ℝ) * (C_q ^ 2) * (K_d ^ ((1 : ℝ) / 38400)) *
          (2 * B ^ (-(3 : ℝ) / 896)) * B ^ (2 * coneExpAlpha + 1 / 9600)) * C_out := by
        have hm1 : 2 * ((d.natAbs ^ 2 : ℕ) : ℝ) * (C_q ^ 2) * (K_d ^ ((1 : ℝ) / 38400)) *
            (cutoffTh B : ℝ) ^ (-(3 : ℝ) / 4) * B ^ (2 * coneExpAlpha + 1 / 9600) ≤
            2 * ((d.natAbs ^ 2 : ℕ) : ℝ) * (C_q ^ 2) * (K_d ^ ((1 : ℝ) / 38400)) *
            (2 * B ^ (-(3 : ℝ) / 896)) * B ^ (2 * coneExpAlpha + 1 / 9600) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hTh_inv (by positivity)) (by positivity)
        have hnn_sum : 0 ≤ ∑ idx ∈ outerFiberIndex N,
            (idx.1 : ℝ) ^ ((2 : ℝ) / 9 - coneExpBeta) *
              (1 / ((idx.2.2.1 : ℝ) ^ coneExpAlpha *
                ((max idx.2.2.1 idx.2.2.2.natAbs : ℕ) : ℝ) ^ coneExpBeta)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        exact mul_le_mul hm1 (hCout N) hnn_sum (by positivity)
    _ = C_h * (B ^ (-(3 : ℝ) / 896) * B ^ (2 * coneExpAlpha + 1 / 9600)) := by
        dsimp [C_h]; ring
    _ = C_h * B ^ (-(3 : ℝ) / 896 + (2 * coneExpAlpha + 1 / 9600)) := by
        rw [← Real.rpow_add hB_pos]
    _ ≤ C_h * B ^ ((3 : ℝ) / 2 - 1 / 800) := by
        refine mul_le_mul_of_nonneg_left ?_ hCh_pos.le
        exact Real.rpow_le_rpow_of_exponent_le hB1 (by unfold coneExpAlpha; norm_num)

/-- Combined explicit power-saving bound reducing `#(chartPoints d B)` to the truncated
triple-Möbius lattice sieve `truncSieveSum d B` up to `O_d(B^{3/2 - 1/800})` for `B ≥ 2^224`. -/
theorem abs_card_chartPoints_sub_truncSieveSum_le {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, (2 : ℝ) ^ (224 : ℕ) ≤ B →
      |(#(chartPoints d B) : ℝ) - truncSieveSum d B| ≤
        C * B ^ ((3 : ℝ) / 2 - 1 / 800) := by
  obtain ⟨C_G, hCG_pos, hG_bd⟩ := tail_G_bound hd
  obtain ⟨C_h, hCh_pos, hh_bd⟩ := tail_h_bound hd
  obtain ⟨C_k, hCk_pos, hk_bd⟩ := tail_k_bound d
  refine ⟨C_G + C_h + C_k, by positivity, fun B hB => ?_⟩
  have hB1 : 1 ≤ B := le_trans (by norm_num) hB
  have hdecomp := abs_card_chartPoints_sub_truncSieveSum_le_tails hd hB1
  have h1 := hG_bd B hB
  have h2 := hh_bd B hB
  have h3 := hk_bd B hB
  linarith

end DegreeTwoIndexTwoManin
