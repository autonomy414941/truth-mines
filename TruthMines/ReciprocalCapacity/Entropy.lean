module

public import TruthMines.ReciprocalCapacity.Covers
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Entropy and the sizes of compact pieces

For probability measures the entropy term below is the usual Shannon
summand in nats. Taking the positive part also handles measures of
arbitrary finite mass.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.ReciprocalCapacity

universe u

variable {X : Type u} [MetricSpace X] [MeasurableSpace X]

def entropyTerm (m : ℝ≥0∞) := m * ENNReal.ofReal (-log m.toReal)

/-- A single partition up to source null sets. The pieces are compact and
volume-null, have summable d-th powers of their diameters, and their masses
have finite Shannon entropy. -/
def Clustered (d : ℕ) (μ σ : Measure X) : Prop :=
  ∃ (ι : Type u) (_ : Countable ι) (K : ι → Set X),
    Pairwise (Function.onFun Disjoint K) ∧ (∀ i, IsCompact (K i) ∧ σ (K i) = 0) ∧
    μ (⋃ i, K i)ᶜ = 0 ∧ (∑' i, ediam (K i) ^ d) < ∞ ∧
    (∑' i, entropyTerm (μ (K i))) < ∞

lemma tendsto_radius : Tendsto radius atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp <| tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)

private lemma log_radius (n : ℕ) : log (radius n) = -(n * log 2) := by
  rw [radius, log_inv, log_pow]

/-- An elementary coding inequality, valid with an arbitrary choice of depth. -/
lemma entropy_le {m : ℝ≥0∞} (hm : m < ∞) (d n : ℕ) :
    entropyTerm m ≤ ENNReal.ofReal (radius n) ^ d +
      ENNReal.ofReal (d * log 2) * (n * m) := by
  by_cases hz : m = 0
  · simp [entropyTerm, hz]
  have hp := ENNReal.toReal_pos hz hm.ne
  have hr := pow_pos (radius_pos n) d
  have hl := log_le_sub_one_of_pos (div_pos hr hp)
  rw [log_div hr.ne' hp.ne', log_pow, log_radius] at hl
  have hi : m.toReal * (-log m.toReal) ≤
      radius n ^ d + d * log 2 * (n * m.toReal) := by
    have hu := mul_le_mul_of_nonneg_right hl hp.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at hu
    linarith
  have hc : 0 ≤ d * log 2 := mul_nonneg (by positivity) (log_nonneg (by norm_num))
  have he := ENNReal.ofReal_le_ofReal hi
  rw [ENNReal.ofReal_mul hp.le, ENNReal.ofReal_add hr.le (mul_nonneg hc (by positivity)),
    ENNReal.ofReal_pow (radius_pos n).le, ENNReal.ofReal_mul hc,
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_toReal hm.ne,
    ENNReal.ofReal_natCast] at he
  exact he

/-- Each positive mass admits a dyadic scale no larger than the mass
and with depth controlled by its information content. The slack permits
an arbitrarily small radius for a zero mass. -/
lemma depth_of_mass {m δ : ℝ≥0∞} (hm : m < ∞) (hδ : 0 < δ) :
    ∃ n : ℕ, ENNReal.ofReal (radius n) ≤ m + δ ∧
      (n : ℝ≥0∞) * m ≤ m + ENNReal.ofReal (log 2)⁻¹ * entropyTerm m := by
  by_cases hz : m = 0
  · have ht := ENNReal.tendsto_ofReal (tendsto_radius)
    rw [ENNReal.ofReal_zero] at ht
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
    exact ⟨n, by simpa [hz] using hn.le, by simp [hz]⟩
  have hp := ENNReal.toReal_pos hz hm.ne
  have he : ∃ n, radius n ≤ m.toReal := (tendsto_radius.eventually (ge_mem_nhds hp)).exists
  let n := Nat.find he
  have hs : ENNReal.ofReal (radius n) ≤ m := by
    simpa [ENNReal.ofReal_toReal hm.ne] using ENNReal.ofReal_le_ofReal (Nat.find_spec he)
  refine ⟨n, hs.trans le_self_add, ?_⟩
  by_cases hn : n = 0
  · simp [hn]
  have hl := log_lt_log hp (lt_of_not_ge (Nat.find_min he (Nat.sub_lt
    (Nat.pos_of_ne_zero hn) one_pos)))
  rw [log_radius, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn), Nat.cast_one] at hl
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  have hc : (n : ℝ) ≤ 1 + (log 2)⁻¹ * max (-log m.toReal) 0 := by
    rw [← sub_le_iff_le_add', inv_mul_eq_div, le_div_iff₀ ht]
    exact le_trans (by linarith : ((n : ℝ) - 1) * log 2 ≤ -log m.toReal) (le_max_left _ _)
  have hu := ENNReal.ofReal_le_ofReal hc
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_max, ENNReal.ofReal_zero,
    max_eq_left zero_le] at hu
  exact (mul_le_mul_left hu m).trans_eq (by rw [add_mul, one_mul, entropyTerm, mul_assoc,
    mul_comm _ m])

end TruthMines.ReciprocalCapacity
