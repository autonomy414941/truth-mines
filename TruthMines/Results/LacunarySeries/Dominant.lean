module

public import TruthMines.Results.LacunarySeries.Magnitude

/-!
# Dominant powers at a common label

At one real label the actual integer exponents can differ by unbounded
amounts. Among finitely many of them, select a smallest exponent along
the ultrafilter. After division by its power, a fixed offset survives
and every unbounded offset has limit zero.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter
open scoped Classical Topology

variable {ι : Type} {s : Scale} {z : ℂ} {r : ℝ} {e : ι → ℕ → ℕ}
  {a : ι → ℂ} {I : Finset ι}

theorem Scale.red_congr {f g : ℕ → ℂ} (hf : Slow s f) (hg : Slow s g)
    (he : f =ᶠ[s.along] g) : s.red f = s.red g := by
  have ha := Scale.red_fast (fast_of_eventually_zero (s := s) (f := f - g) (by
    filter_upwards [he] with n hn
    simp [hn]))
  rwa [Scale.red_sub hf hg, sub_eq_zero] at ha

theorem Scale.limit_of_red_zero {f : ℕ → ℂ} {c : ℂ}
    (hf : Slow s f) (hl : Tendsto f s.along (𝓝 c)) (he : s.red f = 0) : c = 0 := by
  by_contra hn
  let k := 2 / ‖c‖
  have hk : 0 < k := by unfold k; positivity
  have h := Scale.red_ne_zero ((slow_const s (k : ℂ)).mul hf)
  apply h _ (by rw [Scale.red_mul (slow_const _ _) hf, he, mul_zero])
  have hp := norm_pos_iff.mpr hn
  filter_upwards [hl.norm.eventually_const_lt (half_lt_self hp)] with n h'
  rw [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  unfold k
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  linarith

theorem Scale.constant_or_grows (s : Scale) (d : ℕ → ℕ) :
    (∃ k : ℕ, ∀ᶠ n in s.along, d n = k) ∨ Tendsto d s.along atTop := by
  by_cases h : Tendsto d s.along atTop
  · exact Or.inr h
  left
  rw [tendsto_atTop] at h
  push Not at h
  obtain ⟨b,hb⟩ := h
  have hf : ∃ᶠ n in s.along, ∃ k ∈ Set.Iio b, d n = k := by
    exact (hb.mono fun n hn => ⟨d n, hn, rfl⟩).frequently
  obtain ⟨k,_,hk⟩ := (frequently_exists_finite (Set.finite_Iio b)).mp hf
  exact ⟨k,Ultrafilter.frequently_iff_eventually.mp hk⟩

theorem Scale.least_exponent (s : Scale) (e : ι → ℕ → ℕ) (hI : I.Nonempty) :
    ∃ i ∈ I, ∀ᶠ n in s.along, ∀ j ∈ I, e i n ≤ e j n := by
  have h : ∃ᶠ n in s.along, ∃ i ∈ (I : Set ι), ∀ j ∈ I, e i n ≤ e j n :=
    (Eventually.of_forall fun n => Finset.exists_min_image I (fun i => e i n) hI).frequently
  obtain ⟨i,hi,h'⟩ := (frequently_exists_finite I.finite_toSet).mp h
  exact ⟨i,hi,Ultrafilter.frequently_iff_eventually.mp h'⟩

/-- A residue relation gives a relation between the limits of the
powers divided by a dominant power. -/
theorem leading_relation (hz : z ≠ 0) (hz' : ‖z‖ < 1)
    (he : ∀ i ∈ I, Tendsto (fun n => (e i n : ℝ) / s.t n) s.along (𝓝 r))
    (ha : ∑ i ∈ I, s.red (residualPower s z r (e i)) * algebraMap ℂ s.Residue (a i) = 0)
    {i : ι} (hi : i ∈ I) (hmin : ∀ᶠ n in s.along, ∀ j ∈ I, e i n ≤ e j n)
    {w : ι → ℂ} (hw : ∀ j ∈ I, Tendsto (fun n => z ^ (e j n - e i n)) s.along (𝓝 (w j))) :
    ∑ j ∈ I, w j * a j = 0 := by
  let f (j : ι) (n : ℕ) := z ^ (e j n - e i n) * a j
  have hs (j : ι) : Slow s (f j) := by
    refine slow_of_bounded (C := ‖a j‖) (.of_forall fun n => ?_)
    simp only [f, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz'.le)
  have heq (j : ι) (hj : j ∈ I) :
      s.red (residualPower s z r (e i)) * s.red (f j) =
        s.red (residualPower s z r (e j)) * algebraMap ℂ s.Residue (a j) := by
    rw [← Scale.red_mul (residualPower_slow hz (he _ hi)) (hs j), ← Scale.red_const,
      ← Scale.red_mul (residualPower_slow hz (he _ hj)) (slow_const _ _)]
    refine Scale.red_congr ((residualPower_slow hz (he _ hi)).mul (hs j))
      ((residualPower_slow hz (he _ hj)).mul (slow_const _ _)) ?_
    filter_upwards [hmin] with n hn
    simp only [Pi.mul_apply, f, residualPower]
    rw [← mul_assoc, div_mul_eq_mul_div, ← pow_add, Nat.add_sub_of_le (hn j hj)]
  have ht : Tendsto (∑ j ∈ I, f j) s.along (𝓝 (∑ j ∈ I, w j * a j)) := by
    simp_rw [show (∑ j ∈ I, f j) = fun n => ∑ j ∈ I, f j n by ext; simp]
    exact tendsto_finsetSum I fun j hj => (hw j hj).mul_const (a j)
  refine Scale.limit_of_red_zero (show (∑ j ∈ I, f j) ∈ s.slowAlgebra from
    s.slowAlgebra.sum_mem fun j _ => hs j) ht ?_
  apply (mul_eq_zero.mp (show s.red (residualPower s z r (e i)) * s.red (∑ j ∈ I, f j) = 0 by
    rw [Scale.red_sum I hs, Finset.mul_sum]
    exact (Finset.sum_congr rfl heq).trans ha)).resolve_left (residualPower_red_ne hz (he _ hi))

end TruthMines.LacunarySeries
