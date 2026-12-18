module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TruthMines.Core.NumberTheory.Arith.Prime.PrimeCounting

/-!
# Odd-prime counts, logarithmic savings, and prime-deficit cutoffs

Shared odd-prime supply layer built on `TruthMines.Core.NumberTheory.Arith.Prime.PrimeCounting` for
constructing exceptional `abc` triples and height-window counts:
* `oddPrimes`, `oddPrimeCount`, `oddPrimeLogSum`, `mem_oddPrimes` — odd primes up to a real cutoff
  `X`, their cardinality, and their total logarithm;
* `oddPrimeCount_ratio`, `oddPrimeCount_atTop`, `oddPrimeLogSum_ratio` — prime-number-theorem
  asymptotics after removing `2`;
* `oddPrime_saving` — partial-summation lower bound `d * (X / log X)` for `0 < d < 1` on the
  logarithmic deficit `oddPrimeCount X * log X - oddPrimeLogSum X = ∑ p ∈ oddPrimes X, (log X - log p)`;
* `exists_oddPrimes`, `oddPrime_card_bounds` — arbitrarily large cutoffs `X` and finite odd-prime
  sets `S` with deficit exceeding `c * X / log X` (`0 < c < 1`) together with the induced
  cardinality bounds `#S ∈ [1, X]` and `(1 - ε) * X ≤ #S * (log X)^2`.
-/

@[expose] public noncomputable section

open Filter Finset MeasureTheory Real Asymptotics Chebyshev
  TruthMines.Core.NumberTheory.Arith.Prime
open scoped Topology

namespace TruthMines.Core.NumberTheory.AbcCounting

/-- The finite set of odd primes `p ≤ X`. -/
def oddPrimes (X : ℝ) : Finset ℕ := ⌊X⌋₊.primesLE.erase 2

/-- Number of odd primes `p ≤ X`, cast to `ℝ`. -/
def oddPrimeCount (X : ℝ) : ℝ := (oddPrimes X).card

/-- Sum of `log p` over all odd primes `p ≤ X`. -/
def oddPrimeLogSum (X : ℝ) : ℝ := ∑ p ∈ oddPrimes X, log p

lemma mem_oddPrimes {X : ℝ} {p : ℕ} (hp : p ∈ oddPrimes X) :
    p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ X := by
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hp
  obtain ⟨hi, hpr⟩ := Nat.mem_primesLE.mp hm
  exact ⟨hpr, hpr.two_le.lt_of_ne hne.symm, (Nat.le_floor_iff' hpr.ne_zero).mp hi⟩

private lemma mem_two {X : ℝ} (hX : 2 ≤ X) : 2 ∈ ⌊X⌋₊.primesLE :=
  Nat.mem_primesLE.mpr ⟨Nat.le_floor (by norm_num; assumption), Nat.prime_two⟩

private lemma oddPrimeCount_eq {X : ℝ} (hX : 2 ≤ X) :
    oddPrimeCount X = Nat.primeCounting ⌊X⌋₊ - (1 : ℝ) := by
  unfold oddPrimeCount oddPrimes
  rw [Finset.card_erase_of_mem (mem_two hX), Nat.cast_sub
    (Finset.card_pos.mpr ⟨2, mem_two hX⟩), Nat.cast_one, Nat.primesLE_card_eq_primeCounting]

private lemma oddPrimeLogSum_eq {X : ℝ} (hX : 2 ≤ X) :
    oddPrimeLogSum X = θ X - log 2 := by
  rw [oddPrimeLogSum, oddPrimes, theta_eq_sum_primesLE,
    Finset.sum_erase_eq_sub (mem_two hX), Nat.cast_ofNat]

theorem oddPrimeCount_ratio :
    Tendsto (fun x => oddPrimeCount x / (x / log x)) atTop (𝓝 1) := by
  have h := primes_ratio.sub tendsto_div_log_atTop.inv_tendsto_atTop
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  simp only [oddPrimeCount_eq hx, sub_div, one_div, Pi.inv_apply]

theorem oddPrimeCount_atTop : Tendsto oddPrimeCount atTop atTop := by
  apply (oddPrimeCount_ratio.pos_mul_atTop zero_lt_one tendsto_div_log_atTop).congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  exact div_mul_cancel₀ _ (div_pos (zero_lt_one.trans hx) (log_pos hx)).ne'

theorem oddPrimeLogSum_ratio : Tendsto (fun x => oddPrimeLogSum x / x) atTop (𝓝 1) := by
  have h := theta_ratio.sub (tendsto_const_nhds (x := log 2) |>.div_atTop tendsto_id)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  simp only [oddPrimeLogSum_eq hx, sub_div, id_eq]

private def density (t : ℝ) : ℝ := Nat.primeCounting ⌊t⌋₊ / t

private lemma int_density {a b : ℝ} (ha : 2 ≤ a) (hb : a ≤ b) :
    IntervalIntegrable density volume a b := by
  have hm : Monotone (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ)) :=
    fun _ _ h => Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono h))
  unfold density
  simp_rw [div_eq_mul_inv]
  refine hm.intervalIntegrable.mul_continuousOn (continuousOn_id.inv₀ ?_)
  rw [Set.uIcc_of_le hb]
  intro x hx
  exact (show 0 < x by linarith [hx.1]).ne'

private lemma integral_lower {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    ∃ a : ℝ, 2 ≤ a ∧ ∀ x, a ≤ x → (x - a) * (d / log x) ≤ ∫ t in 2..x, density t := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and
    (primes_ratio.eventually (eventually_gt_nhds hd')))
  have ha₂ := (ha a le_rfl).1
  refine ⟨a, ha₂, fun x hx => ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (int_density (le_refl 2) ha₂) (int_density ha₂ hx)]
  have hp : 0 ≤ ∫ t in 2..a, density t := by
    apply intervalIntegral.integral_nonneg ha₂
    exact fun t ht => div_nonneg (by positivity) (by linarith [ht.1])
  apply le_add_of_nonneg_of_le hp
  suffices (∫ _t in a..x, d / log x) ≤ ∫ t in a..x, density t by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using this
  apply intervalIntegral.integral_mono_on hx intervalIntegrable_const (int_density ha₂ hx)
  intro t ht
  have ht₂ : 2 ≤ t := ha₂.trans ht.1
  have ht₀ : 0 < t := by linarith
  have hℓ : 0 < log t := log_pos (by linarith)
  refine (div_le_div_of_nonneg_left hd.le hℓ (log_le_log ht₀ ht.2)).trans ?_
  have h := (lt_div_iff₀ (div_pos ht₀ hℓ)).mp (ha t ht.1).2
  rw [density, le_div_iff₀ ht₀, div_mul_eq_mul_div, mul_div_assoc]
  exact h.le

/-- Total logarithmic saving measured against charging `log X` for every odd prime `p ≤ X`. -/
theorem oddPrime_saving {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    ∀ᶠ X in atTop, d * (X / log X) ≤ oddPrimeCount X * log X - oddPrimeLogSum X := by
  obtain ⟨c, hdc, hc⟩ := exists_between hd'
  obtain ⟨a, ha, h⟩ := integral_lower (hd.trans hdc) hc
  have hL : Tendsto (fun X : ℝ => (a * c + log X ^ 2) / X) atTop (𝓝 0) := by
    simp_rw [add_div]
    simpa using ((tendsto_const_nhds (x := a * c)).div_atTop
      (tendsto_id (α := ℝ))).add (isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop a, hL.eventually (eventually_lt_nhds
      (sub_pos.mpr hdc))] with X hX he
  have hX₂ := ha.trans hX
  have hx : 0 < X := by linarith
  have hl : 0 < log X := log_pos (by linarith)
  rw [oddPrimeCount_eq hX₂, oddPrimeLogSum_eq hX₂, theta_eq_primeCounting_mul_log_sub_integral hX₂]
  change d * (X / log X) ≤ _ - (_ - (∫ t in 2..X, density t) - log 2)
  have hB : d * (X / log X) + log X ≤ (X - a) * (c / log X) := by
    have := (div_lt_iff₀ hx).mp he
    field_simp
    linarith
  linarith [(h X hX), log_pos (show (1 : ℝ) < 2 by norm_num)]

/-- For arbitrarily large real cutoffs `X`, the odd primes `p ≤ X` have total logarithmic deficit
strictly exceeding `c * X / log X`. -/
theorem exists_oddPrimes {c : ℝ} (hc : 0 < c) (hlt : c < 1) (A : ℝ) :
    ∃ (X : ℝ) (S : Finset ℕ), A ≤ X ∧ 2 < X ∧
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ X) ∧
      c * X < (∑ p ∈ S, (log X - log p)) * log X := by
  obtain ⟨d, hcd, hd⟩ := exists_between hlt
  obtain ⟨X, hA, h3, hs⟩ := ((eventually_ge_atTop A).and
    ((eventually_ge_atTop (3 : ℝ)).and (oddPrime_saving (hc.trans hcd) hd))).exists
  have hX₂ : 2 < X := by linarith
  have hX₀ : 0 < X := by linarith
  have hl : 0 < log X := log_pos (by linarith)
  refine ⟨X, oddPrimes X, hA, hX₂, fun _ hp => mem_oddPrimes hp, ?_⟩
  have hsum : ∑ p ∈ oddPrimes X, (log X - log p) =
      oddPrimeCount X * log X - oddPrimeLogSum X := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, oddPrimeCount, oddPrimeLogSum]
  have hdX : d * X ≤ (∑ p ∈ oddPrimes X, (log X - log p)) * log X := by
    rw [hsum]
    have hmul := mul_le_mul_of_nonneg_right hs hl.le
    rwa [mul_assoc, div_mul_cancel₀ _ hl.ne'] at hmul
  exact (mul_lt_mul_of_pos_right hcd hX₀).trans_le hdX

/-- Cardinality bounds induced by a logarithmic-deficit lower bound `(1 - ε) * X`. -/
lemma oddPrime_card_bounds {ε X : ℝ} {S : Finset ℕ} (he : ε < 1 / 4) (hx : 2 < X)
    (hp : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ X)
    (hm : (1 - ε) * X < (∑ p ∈ S, (log X - log p)) * log X) :
    1 ≤ (#S : ℝ) ∧ (1 - ε) * X ≤ #S * (log X) ^ 2 ∧ (#S : ℝ) ≤ X := by
  have h₁ : 0 < 1 - ε := by linarith
  have hl : 0 < log X := log_pos (by linarith)
  have hn : (1 - ε) * X < #S * (log X) ^ 2 := by
    refine hm.trans_le ?_
    rw [sq, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hl.le
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p _ => sub_le_self _ (log_natCast_nonneg p)
  have hpos : (0 : ℝ) < #S := pos_of_mul_pos_left
    ((mul_pos h₁ (by linarith : 0 < X)).trans hn) (sq_nonneg _)
  have hc : #S ≤ ⌊X⌋₊ := by
    have sub : S ⊆ Ioc 0 ⌊X⌋₊ := by
      intro p h
      exact mem_Ioc.mpr ⟨(hp p h).1.pos, Nat.le_floor (hp p h).2.2⟩
    simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card sub
  exact ⟨by exact_mod_cast (show 1 ≤ #S by exact_mod_cast hpos), hn.le,
    (Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith))⟩

end TruthMines.Core.NumberTheory.AbcCounting
