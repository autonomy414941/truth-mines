module

public import TruthMines.Results.PairedPartitions.Fibres
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.PairedPartitions

open Finset
open scoped BigOperators Classical

variable {K : Type} [Field K] [Algebra P K] [Fintype K]

def balanced (U : Finset (Slot K)) (a : ℝ) := flag U - a • flag (slots K)

lemma balanced_center (l : K) {U : Finset (Slot K)} (hU : U ⊆ slots K)
    {a : ℝ} (ha : a * (#(slots K) : ℝ) = #U) : centered (push l (balanced U a)) := by
  constructor
  · apply sum_eq_zero
    intro s hs
    have hz := (block_zero l s).mp (mem_filter.mp hs).2
    have hn : s ∉ slots K := fun ht => (mem_filter.mp ht).2 hz
    have hu : s ∉ U := fun h => hn (hU h)
    simp [balanced, flag, hu, hn]
  · rw [push_sum]
    simp only [balanced, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib,
      ← mul_sum, flag_sum, ha, sub_self]

omit [Algebra P K] in
lemma balanced_mass {U : Finset (Slot K)} (hU : U ⊆ slots K)
    {a : ℝ} (ha : a * (#(slots K) : ℝ) = #U) (hb : a ≤ 1/2) :
    (#U : ℝ) ≤ 2 * ip (balanced U a) (balanced U a) := by
  unfold balanced
  rw [ip_subL, ip_subR, ip_subR, ip_smulL, ip_smulL, ip_smulR, ip_smulR,
    ip_comm (flag (slots K)) (flag U), flag_ip hU, flag_ip (Subset.refl _),
    flag_ip (Subset.refl _), ha]
  linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (#U) : (0:ℝ) ≤ _)]

lemma balanced_energy (l : K) (U : Finset (Slot K)) (a : ℝ) :
    15 * ip (balanced U a) (balanced U a)
      - ip (push l (balanced U a)) (push l (balanced U a)) = (cut l U : ℝ) := by
  let g : Triple K → ℝ := fun v => if v = 0 then 0 else a
  have hg : pull l g = a • flag (slots K) := by
    funext s
    by_cases hz : s.2.2 = 0 <;> simp [pull, g, flag, slots, block_zero, hz]
  unfold balanced
  rw [← hg, shift_energy, norm_flag]

lemma edge_gap {l r : K} (h : gap l r) {U : Finset (Slot K)} (hU : U ⊆ slots K)
    (h₀ : 2 * #U ≤ #(slots K)) : #U ≤ 4 * (cut l U + cut r U) := by
  by_cases he : #U = 0
  · rw [he]; exact Nat.zero_le _
  have hn : 0 < (#(slots K) : ℝ) := by exact_mod_cast (show 0 < #(slots K) by omega)
  let a : ℝ := #U / (#(slots K) : ℝ)
  have ha : a * (#(slots K) : ℝ) = #U := div_mul_cancel₀ _ hn.ne'
  have hb : a ≤ 1/2 := by
    apply (div_le_iff₀ hn).mpr
    linarith only [show (2:ℝ) * #U ≤ #(slots K) by exact_mod_cast h₀]
  have hi := angular_bound h (balanced U a) (balanced_center l hU ha) (balanced_center r hU ha)
  have hout : (#U : ℝ) ≤ 4 * ((cut l U : ℝ) + cut r U) := by
    linarith only [hi, balanced_mass hU ha hb, balanced_energy l U a, balanced_energy r U a]
  exact_mod_cast hout

lemma expansion_bound : Claim.expansion := by
  intro F _ _ _ l r
  exact ⟨fun _ hv => fibre_slots l hv, fun h _ hs hu => edge_gap h hs hu⟩

end TruthMines.Results.PairedPartitions
