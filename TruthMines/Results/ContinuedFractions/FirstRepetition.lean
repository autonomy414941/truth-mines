module

public import TruthMines.Results.ContinuedFractions.Prefix
public import TruthMines.Core.Combinatorics.Words.SubwordComplexity

/-!
# The first repeated block in a continued fraction

For a nonquadratic real curve period with bounded partial quotients,
repetitions of length m eventually start beyond every fixed multiple
of m. Overlap between the occurrences is allowed.
-/

public section
noncomputable section

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

open Filter MahlerPeriods Core.Combinatorics.Words Core.NumberTheory.Transcendence.CurvePeriods

variable {b n H : ℕ} {d : ℕ → ℤ} {x : ℕ → ℝ}

private theorem first_match (h : ∃ i j : ℕ, i + window n ≤ j ∧ j ≤ H * window n ∧
    block d (window n) i = block d (window n) j) :
    ∃ i j : ℕ, (i + window n ≤ j ∧ j ≤ H * window n ∧
      block d (window n) i = block d (window n) j) ∧ (0 < i → d (i-1) ≠ d (j-1)) := by
  classical
  let i := Nat.find h
  obtain ⟨j,hij,hj,he⟩ := Nat.find_spec h
  refine ⟨i,j,⟨hij,hj,he⟩,?_⟩
  intro hi hh
  change i + window n ≤ j at hij
  change block d (window n) i = block d (window n) j at he
  apply Nat.find_min h (show i-1 < i by omega)
  refine ⟨j-1, by omega, by omega, ?_⟩
  funext r
  by_cases hr : r.val = 0
  · simpa only [block, hr, add_zero] using hh
  have he' := congrFun he ⟨r.val-1, by omega⟩
  simp only [block] at he' ⊢
  convert he' using 2 <;> omega

private theorem fixed [Sampling] {i : ℕ → ℕ} (h : ¬ Tendsto i along atTop) :
    ∃ k, ∀ᶠ n in along, i n = k := by
  rw [tendsto_atTop, not_forall] at h
  obtain ⟨m,hm⟩ := h
  have hf := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hm)
  have he : ∀ᶠ n in along, ∃ k ∈ Set.Iio m, i n = k :=
    hf.mono fun n hn => ⟨i n, lt_of_not_ge hn, rfl⟩
  obtain ⟨k,_,hk⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iio m)).mp he
  exact ⟨k,hk⟩

namespace Expansion

variable (hx : Expansion d x) (hd : Alphabet d b) (hp : x 0 ∈ PeriodReal)
  (hq : Nonquadratic (x 0))
include hx hd hp hq

private theorem no_returns (H : ℕ) :
    ∀ᶠ n in atTop, ∀ i j : ℕ, i + window n ≤ j → j ≤ H * window n →
      block d (window n) i ≠ block d (window n) j := by
  by_contra ht
  obtain ⟨σ,hs⟩ := sampling_of_frequently (not_eventually.mp ht)
  have he : ∀ᶠ n in along, ∃ i j : ℕ, (i + window n ≤ j ∧ j ≤ H * window n ∧
      block d (window n) i = block d (window n) j) ∧ (0 < i → d (i-1) ≠ d (j-1)) := by
    filter_upwards [hs] with n hn
    push Not at hn
    exact first_match hn
  obtain ⟨S,hS,h⟩ := eventually_iff_exists_mem.mp he
  choose! i j hij using h
  have hr : ∀ᶠ n in along, (i n + window n ≤ j n ∧ j n ≤ H * window n ∧
      block d (window n) (i n) = block d (window n) (j n)) ∧
      (0 < i n → d (i n-1) ≠ d (j n-1)) :=
    eventually_iff_exists_mem.mpr ⟨S,hS,hij⟩
  by_cases hi : Tendsto i along atTop
  · apply TruthMines.ContinuedFractions.Expansion.no_moving (j := j) (H := H) hx hd hp hq hi
    · filter_upwards [hr] with n hn
      exact ⟨(Nat.le_add_right ..).trans hn.1.1, hn.1.2⟩
    · filter_upwards [hr, hi.eventually (eventually_gt_atTop 0)] with n hn hm
      exact hn.2 hm
  obtain ⟨k,hk⟩ := fixed hi
  apply TruthMines.ContinuedFractions.Expansion.no_prefix (j := fun n => j n - k) (H := H) (hx.tail k) (hd.tail k)
    (by simpa [TruthMines.Core.NumberTheory.ContinuedFractions.tail] using TruthMines.ContinuedFractions.Expansion.period hx hp k)
    (by simpa [TruthMines.Core.NumberTheory.ContinuedFractions.tail] using hx.nonquadratic hq k)
  filter_upwards [hr,hk] with n hn hm
  obtain ⟨⟨h₁,h₂,h₃⟩,_⟩ := hn
  refine ⟨by omega, by omega, ?_⟩
  rwa [tail_block, add_zero, tail_block, Nat.add_sub_of_le (by omega : k ≤ j n), ← hm]

theorem first_repetition (C : ℕ) :
    ∀ᶠ n in atTop, ∀ i j : ℕ, i < j → j ≤ C * n →
      block d n i ≠ block d n j := by
  have ht : Tendsto (fun n : ℕ => n/16-1) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (16*(k+1))] with n hn
    omega
  filter_upwards [ht.eventually ((no_returns hx) hd hp hq (C*4+1)), eventually_ge_atTop 16]
    with n hn hn' i j hij hj he
  obtain ⟨k,hk,hk',hh⟩ := spread (n := window (n/16-1)) he hij (by unfold window; omega)
  apply hn i k hk _ hh
  rw [add_mul, one_mul, Nat.mul_assoc]
  exact hk'.trans (Nat.add_le_add_right
    (hj.trans (Nat.mul_le_mul_left C (by unfold window; omega))) _)

theorem complexity_growth :
    Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop :=
  complexity_of_first_repetition hd.finite ((TruthMines.ContinuedFractions.Expansion.first_repetition hx) hd hp hq)

end Expansion
end TruthMines.ContinuedFractions
