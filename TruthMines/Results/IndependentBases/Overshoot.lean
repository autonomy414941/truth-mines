module

public import TruthMines.Results.IndependentBases.Return

/-!
# The base primes in a preperiod

If a prime dividing the base had too small a valuation in the
denominator, the two reversed limit words at a first return would
give identical sums at that prime. Transfer would identify the two
preceding digits, contradicting minimality.
-/

@[expose] public section
noncomputable section

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith Cobham PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

open Core.Combinatorics.Words

variable [Sampling] {a p B : ℕ} [Fact p.Prime] {x : ℝ} {y : ℕ → ℚ} {i j t : ℕ → ℕ}

private def Excess (p : ℕ) [Fact p.Prime] (a : ℕ) (y : ℕ → ℚ) (i : ℕ → ℕ) :=
  ∀ m : ℕ, ∀ᶠ n in along,
    (primePlace p).abv a ^ i n < (primePlace p).abv a ^ m * (primePlace p).abv (y n).den

private theorem Excess.large (h : Excess p a y i) : Tendsto i along atTop := by
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [h m] with n hn
  by_contra! hi
  exact hn.not_ge ((mul_le_of_le_one_right (by positivity) (prime_nat p _)).trans
    (pow_le_pow_of_le_one (by positivity) (prime_nat p _) hi.le))

private theorem Excess.mono (h : Excess p a y i) (hj : ∀ n, i n ≤ j n) : Excess p a y j := by
  intro m
  filter_upwards [h m] with n hn
  exact (pow_le_pow_of_le_one (by positivity) (prime_nat p _) (hj n)).trans_lt hn

private theorem Excess.unit (ha : 1 < a) (h : Excess p a y i) (m : ℕ) :
    ∀ᶠ n in along, (primePlace p).abv (shadow a x (y n) (i n - m)) ≤ 1 := by
  filter_upwards [h.large.eventually (eventually_ge_atTop m),h m] with n hi hn
  refine prime_sub ?_ (prime_int p _)
  have hp : 0 < (primePlace p).abv a := AbsoluteValue.pos _ (by positivity)
  have he : (primePlace p).abv a ^ (i n - m) ≤ (primePlace p).abv (y n).den := by
    apply le_of_mul_le_mul_left _ (pow_pos hp m)
    rw [← pow_add,Nat.add_sub_of_le hi]
    exact hn.le
  rw [map_mul,map_pow]
  refine (mul_le_mul_of_nonneg_right he (AbsoluteValue.nonneg _ _)).trans ?_
  rw [← map_mul,Rat.den_mul_eq_num]
  exact prime_int p _

private theorem compare_reversals (ha : 1 < a) (hi : Excess p a y i) (hj : Excess p a y j)
    (hs : ∀ᶠ n in along, shadow a x (y n) (i n) = shadow a x (y n) (j n))
    {d e : ℕ → ℤ} (hd : reversed (digit a x) i d) (he : reversed (digit a x) j e) :
    agreesAt p a d e := by
  intro m
  obtain ⟨n,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ :=
    ((hd.series_eq m).and ((he.series_eq m).and
      ((hi.unit (x := x) ha m).and ((hj.unit (x := x) ha m).and
        ((hd.1.eventually (eventually_ge_atTop m)).and
          ((he.1.eventually (eventually_ge_atTop m)).and hs)))))).exists
  have h₈ := shadow_step a x (y n) (i n - m) m
  have h₉ := shadow_step a x (y n) (j n - m) m
  rw [Nat.sub_add_cancel h₅] at h₈
  rw [Nat.sub_add_cancel h₆] at h₉
  have hh : series a d m - series a e m = (a : ℚ)^m *
      (shadow a x (y n) (i n - m) - shadow a x (y n) (j n - m)) := by
    rw [h₁,h₂]
    linear_combination h₈ - h₉ - h₇
  rw [hh,map_mul,map_pow]
  exact mul_le_of_le_one_right (by positivity) (prime_sub h₃ h₄)

theorem no_excess (ha : 1 < a) (hp : p ∣ a)
    (hw : ∀ᶠ n in along, complexity a x (4*n) ≤ B*n)
    (hr : ∀ᶠ n in along, Returns a x (y n) (i n) (t n)) :
    ¬ ∀ m : ℕ, ∀ᶠ n in along,
      (primePlace p).abv a ^ i n < (primePlace p).abv a ^ m * (primePlace p).abv (y n).den := by
  intro hx
  have hi : Excess p a y i := hx
  have hj : Excess p a y (i+t) := hi.mono fun n => Nat.le_add_right _ _
  have hf := finite_digits ha x
  obtain ⟨d,hd⟩ := reverse_exists hf hi.large
  obtain ⟨e,he⟩ := reverse_exists hf hj.large
  have hg := compare_reversals ha hi hj (hr.mono fun _ h => h.2.1) hd he
  have hdvd := hg.initial ha hp (hd.finite hf) (he.finite hf)
    (hw.mono fun n hn => (hd.count hf _).trans hn)
    (hw.mono fun n hn => (he.count hf _).trans hn)
  obtain ⟨n,hn,h₁,h₂,h₃⟩ :=
    (hr.and ((hd.2 0).and ((he.2 0).and (hi.large.eventually (eventually_ge_atTop 1))))).exists
  change d 0 = digit a x (i n - 1) at h₁
  change e 0 = digit a x (i n + t n - 1) at h₂
  rw [h₁,h₂] at hdvd
  apply hn.2.2 h₃
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
  have hbd (k : ℕ) : 0 ≤ digit a x k ∧ digit a x k < a := by
    simpa [digit] using code_bounds ha x 1 k
  have := hbd (i n - 1)
  have := hbd (i n + t n - 1)
  omega

end TruthMines.IndependentBases
