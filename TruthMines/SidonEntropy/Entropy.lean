module

public import TruthMines.SidonEntropy.Sums
public import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The entropy conjecture on finite Sidon sets

All entropies are in nats. The inequality for signed powers gives
Shannon entropy by a right-hand limit at order one.
-/

@[expose] public section

noncomputable section

namespace TruthMines.SidonEntropy

open Finset Function Real
open scoped Classical

open Filter Topology

private theorem close_to_one {b : ℝ} (hb : 0 < b) (hu : b < 1) : Allowed (1+b) := by
  refine ⟨by linarith,Or.inr ?_⟩
  have hh := (convexOn_rpow_left (by norm_num : (0 : ℝ) < 2)).secant_mono_aux1
    (Set.mem_univ (1:ℝ)) (Set.mem_univ (2:ℝ)) (show 1 < 1+b by linarith)
    (show 1+b < 2 by linarith)
  rw [rpow_one,rpow_two] at hh
  linarith

private theorem limit_one {x : ℝ} (h : 0 ≤ x) :
    Tendsto (fun b : ℝ ↦ (x - x^(1+b))/b) (𝓝[>] 0) (𝓝 (negMulLog x)) := by
  rcases h.eq_or_lt with he|hp
  · subst x
    simp only [negMulLog_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hh : 0 < b := hb
    simp [Real.zero_rpow (by linarith : 1 + b ≠ 0)]
  · rw [negMulLog_def]
    apply ((tendsto_rpow_sub_one_log hp).const_mul (-x)).congr'
    filter_upwards with b
    rw [rpow_add hp,rpow_one]
    ring

variable {I G : Type} [Fintype I] [AddCommGroup G]

def entropy (v : I → G) (p q : I → ℝ) :=
  ∑ s ∈ outputs v, negMulLog (mass v p q s)

def renyi (a : ℝ) (v : I → G) (p q : I → ℝ) :=
  if a = 1 then entropy v p q else log (moment a v p q) / (1-a)

private theorem entropy_limit (v : I → G) {p q : I → ℝ} (hp : p ∈ simplex I) (hq : q ∈ simplex I) :
    Tendsto (fun b : ℝ ↦ (1 - moment (1+b) v p q)/b) (𝓝[>] 0) (𝓝 (entropy v p q)) := by
  have hh := tendsto_finsetSum (outputs v) (fun s _ ↦ limit_one (mass_nonneg v hp hq s))
  simpa only [div_eq_mul_inv,← sum_mul,sum_sub_distrib,mass_sum v hp hq,moment,entropy] using hh

theorem moment_pos (a : ℝ) (v : I → G) {p q : I → ℝ} (hp : p ∈ simplex I) (hq : q ∈ simplex I) :
    0 < moment a v p q := by
  have h : ∃ s ∈ outputs v, 0 < mass v p q s := by
    by_contra! h
    have hh := sum_nonpos h
    rw [mass_sum v hp hq] at hh
    norm_num at hh
  obtain ⟨s,hs,hh⟩ := h
  exact sum_pos' (fun s _ ↦ rpow_nonneg (mass_nonneg v hp hq s) a)
    ⟨s,hs,rpow_pos_of_pos hh _⟩

variable [Nonempty I] {v : I → G}

/-- Ajjanagadde's conjecture, stated as Conjecture 5.8 in Gu (2018).
The two independent input laws need not be the same. -/
theorem ajjanagadde (hv : Sidon v) {p q : I → ℝ} (hp : p ∈ simplex I) (hq : q ∈ simplex I) :
    entropy v p q ≤ entropy v (uniform I) (uniform I) := by
  refine le_of_tendsto_of_tendsto (entropy_limit v hp hq)
    (entropy_limit v uniform_mem uniform_mem) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with b hb
  have hf := signed_moment (close_to_one hb.1 hb.2) hv hp hq
  exact div_le_div_of_nonneg_right (sub_le_sub_left
    ((mul_le_mul_iff_right₀ hb.1).mp (by linarith only [hf])) 1) hb.1.le

/-- The extension to positive Rényi orders through the larger root
of 2^a=4a−2, including Shannon entropy at a=1. -/
theorem renyi_le {a : ℝ} (ha : Allowed a) (hv : Sidon v)
    {p q : I → ℝ} (hp : p ∈ simplex I) (hq : q ∈ simplex I) :
    renyi a v p q ≤ renyi a v (uniform I) (uniform I) := by
  have h := signed_moment ha hv hp hq
  unfold renyi
  split
  · exact ajjanagadde hv hp hq
  · rename_i hn
    rcases lt_or_gt_of_ne hn with hl|hl
    · have h₁ := sub_pos.mpr hl
      exact div_le_div_of_nonneg_right
        (log_le_log (moment_pos a v hp hq) ((mul_le_mul_iff_right₀ h₁).mp h)) h₁.le
    · have h₁ := sub_neg.mpr hl
      exact div_le_div_of_nonpos_of_le h₁.le (log_le_log (moment_pos a v uniform_mem uniform_mem)
        ((mul_le_mul_iff_right₀ (neg_pos.mpr h₁)).mp (by linarith only [h])))

end TruthMines.SidonEntropy
