module

public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Rational
public import TruthMines.Results.IndependentBases.Overshoot

/-!
# Local rates of divisors

At each fixed place, subtracting one from a sequence of S-units
cannot produce an exponentially small nonzero difference. For
integer S-units, each fixed prime thus contributes only a sublinear
amount to the logarithm of the difference.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith Cobham PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

variable [Sampling] {K : Type} [Field K] [NumberField K] {v w : Place K}
  {x y : ℕ → K}

omit [NumberField K] in
theorem germ_ne (h : ∀ᶠ n in along, x n ≠ 0) : atScale x ≠ 0 := by
  intro he
  obtain ⟨n,h₁,h₂⟩ := (h.and (atScale_eq.mp (he.trans (map_zero _).symm))).exists
  exact h₁ h₂

theorem single_band {P : ℝ → ℝ → Prop} (hx : x ∈ shifts K)
    (h : P (rate v x) (rate w x)) : x ∈ band v w P :=
  Submodule.subset_span (s := {u | u ∈ shifts K ∧ P (rate v u) (rate w u)}) ⟨hx,h⟩

theorem difference_moderate (hx : Moderate x) : Moderate (x-1) := by
  rw [sub_eq_add_neg]
  exact hx.add (Moderate.const (-1))

theorem sub_one_rate (v : Place K) (hx : x ∈ shifts K) (hne : atScale (x-1) ≠ 0) :
    0 ≤ rate v (x-1) := by
  by_contra! h
  have he : x-1 ∈ slower v 0 := ⟨difference_moderate hx.1,fun _ => h⟩
  have h₁ : (1 : ℕ → K) ∈ band v v (fun r _ => r = 0) :=
    single_band (shifts K).one_mem (rate_const v 1)
  have hn : x ∉ slower v 0 := by
    intro ht
    have hu : (1 : ℕ → K) ∈ slower v 0 := by
      simpa only [sub_sub_cancel] using (slower v 0).sub_mem ht he
    exact (hu.2 (shift_ne (shifts K).one_mem)).ne (rate_const v 1)
  have h₂ : x ∈ band v v (fun r _ => r = rate v x) := single_band hx rfl
  obtain ⟨_,_,_,hr,hs⟩ := common_pair h₂ h₁ he hn
  have h₃ : x ∈ band v v (fun r _ => r = 0) := single_band hx (hr.symm.trans hs)
  exact hne (eq_zero_of_slow ((band v v (fun r _ => r = 0)).sub_mem h₃ h₁) he fun _ _ ht => ht.ge)

theorem rate_strict (hx : Moderate x) (hy : Moderate y)
    (h : rate v x < rate v y) (hn : atScale y ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in along, v.abv (x n) < c * v.abv (y n) := by
  have hh : Tendsto (fun n => log c / n + log (v.abv (y n)) / n) along
      (𝓝 (rate v y)) := by
    simpa only [zero_add] using (scale_tendsto.const_div_atTop (log c)).add (rate_limit v hy)
  filter_upwards [(rate_limit v hx).eventually_lt hh h,ne_along hn,
    scale_tendsto.eventually (eventually_gt_atTop 0)] with n he hn' hp
  have hy' := v.abv.pos hn'
  by_cases hz : x n = 0
  · rw [hz,map_zero]
    exact mul_pos hc hy'
  rw [← add_div,div_lt_div_iff_of_pos_right hp,← log_mul hc.ne' hy'.ne'] at he
  exact (log_lt_log_iff (v.abv.pos hz) (mul_pos hc hy')).mp he

variable {p : ℕ} [Fact p.Prime] {u z : ℕ → ℚ}

theorem prime_rate_le (hu : Moderate u)
    (hn : ∀ᶠ n in along, (primePlace p).abv (u n) ≤ 1) : rate (primePlace p) u ≤ 0 := by
  refine le_of_tendsto (rate_limit _ hu) ?_
  filter_upwards [hn] with n hn'
  exact div_nonpos_of_nonpos_of_nonneg (log_nonpos (by positivity) hn') (by positivity)

theorem prime_rate_dvd (p : ℕ) [Fact p.Prime] (hu : Moderate u) (hz : Moderate z)
    (hne : atScale z ≠ 0)
    (hd : ∀ᶠ n in along, ∃ d : ℤ, z n = u n * d) :
    rate (primePlace p) z ≤ rate (primePlace p) u := by
  by_contra! h
  obtain ⟨n,h₁,d,h₂⟩ := ((rate_strict hu hz h hne one_pos).and hd).exists
  rw [h₂,map_mul,one_mul] at h₁
  exact h₁.not_ge (mul_le_of_le_one_right (by positivity) (prime_int p d))

theorem prime_difference (p : ℕ) [Fact p.Prime] (hu : u ∈ shifts ℚ)
    (hz : atScale (u-1) ≠ 0) (hn : ∀ᶠ n in along, ∃ m : ℕ, u n = m) :
    rate (primePlace p) (u-1) = 0 := by
  refine le_antisymm (prime_rate_le (difference_moderate hu.1) ?_) (sub_one_rate _ hu hz)
  filter_upwards [hn] with n h
  obtain ⟨m,hm⟩ := h
  rw [Pi.sub_apply,hm,Pi.one_apply]
  exact prime_sub (prime_nat p m) (map_one _).le

def den (y : ℕ → ℚ) (n : ℕ) := ((y n).den : ℚ)

theorem den_ne (u : ℕ → ℚ) : atScale (den u) ≠ 0 :=
  germ_ne (.of_forall fun n => Nat.cast_ne_zero.mpr (u n).den_ne_zero)

theorem den_moderate {B : ℝ} (hB : 0 < B) (h : ∀ᶠ n in along, log (u n).den ≤ B * n) :
    Moderate (den u) := by
  refine moderate_iff.mpr ⟨B,hB,?_⟩
  filter_upwards [h] with n hn
  rw [den,height_rat_eq_log_max,
    Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast,max_eq_left (u n).den_pos]
  exact hn

end TruthMines.IndependentBases
