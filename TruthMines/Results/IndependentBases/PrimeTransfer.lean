module

public import TruthMines.Results.IndependentBases.LocalSums

/-!
# Transfer of a low-complexity power-series identity between primes

If two integer power series with simple coefficient words coincide
at one prime dividing their integer argument, they coincide at every
such prime. In particular their initial terms agree modulo the full
base, including multiplicities. Both primes divide the same base,
so the two local logarithms of the base are negative and their
ratio is positive.
-/

@[expose] public section
noncomputable section

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

open Core.Combinatorics.Words TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion

variable {a p q B : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {d e : ℕ → ℤ}

private theorem truncation_table [Sampling] (ha : 1 < a) (hd : (Set.range d).Finite)
    (hw : ∀ᶠ n in along, words d (4*n) ≤ B*n)
    {c : ℝ} (hc : log ((primePlace q).abv a) = c * log ((primePlace p).abv a)) :
    ∃ (I : Type) (_ : Fintype I) (x : I → ℕ → ℚ) (u : ℕ → ℕ → ℚ) (k : ℕ → ℕ → ℕ),
      (∀ i, Moderate (x i)) ∧ uses (primePlace p) (primePlace q) (-c,1) x u ∧
        ∀ j, ∀ᶠ n in along, j*n ≤ k j n ∧ u j n = series a d (k j n) := by
  have ha' : (1:ℚ) < a := by exact_mod_cast ha
  have ht (i : ℕ) (hi : 0 < i) : (a : ℚ)^i ≠ 1 := (one_lt_pow₀ ha' hi.ne').ne'
  obtain ⟨I,hI,x,hx,_,h⟩ := prefixes (by positivity) ht Int.cast hd hw
  choose u hu k hk using h
  refine ⟨I,hI,x,u,k,hx,uses_of_shifted powers_le ?_ hu,fun j =>
    (hk j).mono (fun n hn => ⟨hn.1,hn.2.2⟩)⟩
  intro t ht
  simp only [region,power_rate hc ht]
  linarith

private theorem truncate_large [Sampling] {k : ℕ → ℕ} {j : ℕ} (hj : 0 < j)
    (h : ∀ᶠ n in along, j*n ≤ k n) : Tendsto k along atTop := by
  refine tendsto_atTop_mono' along ?_ (tendsto_id.mono_left along_le)
  exact h.mono fun n hn => (Nat.le_mul_of_pos_left n hj).trans hn

theorem slow_limit [Sampling] {v : Place ℚ} {u : ℕ → ℚ} (h : u ∈ slower v (-1)) :
    Tendsto (fun n => v.abv (u n)) along (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => exp (-(n : ℝ))) along (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp scale_tendsto)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => v.abv.nonneg _) ?_
  simpa only [Tiny,neg_neg,one_mul] using tiny_of_below h

theorem agreesAt.transfer [Sampling] (ha : 1 < a) (hp' : p ∣ a) (hq' : q ∣ a)
    (hd : (Set.range d).Finite) (he : (Set.range e).Finite)
    (hw : ∀ᶠ n in along, words d (4*n) ≤ B*n) (hw' : ∀ᶠ n in along, words e (4*n) ≤ B*n)
    (h : agreesAt p a d e) : agreesAt q a d e := by
  have ha' := (zero_lt_one.trans ha).ne'
  have hv := prime_contracts ha' hp'
  have hv' := prime_contracts ha' hq'
  let c := log ((primePlace q).abv a) / log ((primePlace p).abv a)
  have hc : log ((primePlace q).abv a) = c * log ((primePlace p).abv a) :=
    (div_mul_cancel₀ _ hv.ne).symm
  obtain ⟨I,hI,x,u,k,hx,hu,hk⟩ := truncation_table ha hd hw hc
  obtain ⟨J,hJ,y,t,l,hy,ht,hl⟩ := truncation_table ha he hw' hc
  have hu' := (hu.left y).sub (ht.right x)
  have hm : ∀ i, Moderate (Sum.elim x y i) := by rintro (i|i); exact hx i; exact hy i
  have hsmall : negligible (primePlace p) (fun j => u j - t j) := by
    intro r
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (-r / -log ((primePlace p).abv a)))] with j hj
    have hh : Tiny (primePlace p) (-(j * log ((primePlace p).abv a))) (u j - t j) := by
      filter_upwards [hk j,hl j] with n hn hn'
      rw [Pi.sub_apply,hn.2,hn'.2,neg_mul,neg_neg,mul_right_comm,← Nat.cast_mul,
        exp_nat_mul,exp_log ((primePlace p).abv.pos (Nat.cast_ne_zero.mpr ha'))]
      exact h.truncate hn.1 hn'.1
    have ht' := hu'.moderate hm j
    refine ⟨ht',fun hn => ?_⟩
    have h₁ := rate_le_of_tiny ht' hh hn
    have h₂ := (div_lt_iff₀ (neg_pos.mpr hv)).mp hj
    linarith
  have hqsmall := move_limit (div_pos_of_neg_of_neg hv' hv) hm hu' hsmall
  obtain ⟨j,hj,hj'⟩ := ((eventually_gt_atTop 0).and (hqsmall (-1))).exists
  refine agreesAt.of_truncations (truncate_large hj ((hk j).mono fun _ h => h.1))
    (truncate_large hj ((hl j).mono fun _ h => h.1)) ?_ (slow_limit hj') ha'
  filter_upwards [hk j,hl j] with n hn hn'
  rw [Pi.sub_apply,hn.2,hn'.2]

theorem agreesAt.initial [Sampling] (ha : 1 < a) (hp' : p ∣ a)
    (hd : (Set.range d).Finite) (he : (Set.range e).Finite)
    (hw : ∀ᶠ n in along, words d (4*n) ≤ B*n) (hw' : ∀ᶠ n in along, words e (4*n) ≤ B*n)
    (h : agreesAt p a d e) : (a : ℤ) ∣ d 0 - e 0 := by
  rw [Int.natCast_dvd,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro q k hq' hk
  by_cases hk' : k = 0
  · rw [hk',pow_zero]; exact one_dvd _
  let : Fact q.Prime := ⟨hq'⟩
  have hqa := (dvd_pow_self q hk').trans hk
  have h₁ := h.transfer ha hp' hqa hd he hw hw' 1
  have h₂ : ‖((d 0 - e 0 : ℤ) : ℚ_[q])‖ ≤ ‖(a : ℚ_[q])‖ := by
    simpa [series,chunk,at_prime] using h₁
  rw [← Int.natCast_dvd,Nat.cast_pow,← Padic.norm_int_le_pow_iff_dvd]
  refine h₂.trans ?_
  have h₃ : (q : ℤ)^k ∣ (a : ℤ) := by exact_mod_cast hk
  simpa only [Int.cast_natCast] using (Padic.norm_int_le_pow_iff_dvd (p := q) a k).mpr h₃

end TruthMines.IndependentBases
