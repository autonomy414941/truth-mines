module

public import TruthMines.Results.AnalyticSpread.Optimum
import Mathlib.Tactic.Linarith

/-!
# Changing slack bounds preserves the optimum

If a feasible optimum could be improved after changing only slack
bounds, a short initial part of the improving segment would already
give an improvement for the original problem.
-/

@[expose] public section

namespace TruthMines.Results.AnalyticSpread

open Set Filter Topology

variable {W : Type} [Fintype W] {G : Finset (W → ℕ)} {p q : Pair W} {y z : W → ℝ}

private theorem small_segment (hp : p ∈ feasible G y) (hq : q ∈ feasible G z)
    (ht : ∀ i, p.2 i = y i + p.1 → z i = y i) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) • p + t • q ∈ feasible G y := by
  let L := fun (i : W) (t : ℝ) => (1 - t) * p.2 i + t * q.2 i
  let R := fun (i : W) (t : ℝ) => y i + ((1 - t) * p.1 + t * q.1)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, L i t ≤ R i t := by
    refine eventually_all.mpr fun i => ?_
    rcases (hp.2.2 i).eq_or_lt with h | h
    · have hq' := hq.2.2 i
      rw [ht i h] at hq'
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t h₁
      unfold L R
      rw [h]
      nlinarith [mul_le_mul_of_nonneg_left hq' h₁.1.le]
    have hl : Continuous (L i) :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hr : Continuous (R i) := continuous_const.add
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))
    have h₀ : (0 : ℝ) ∈ {t | L i t < R i t} := by simpa [L, R]
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt hl hr).mem_nhds h₀)] with t h'
    exact le_of_lt h'
  obtain ⟨t, h, ha, hb⟩ :=
    (he.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 1 from Ioo_mem_nhdsGT (by norm_num))).exists
  have heq : 1 - t + t = 1 := sub_add_cancel _ _
  exact ⟨t, ha, hb, convex_Icc _ _ hp.1 hq.1 (sub_nonneg.mpr hb.le) ha.le heq,
    hull_convex G hp.2.1 hq.2.1 (sub_nonneg.mpr hb.le) ha.le heq, h⟩

theorem Best.stable (hp : Best G y p) (hq : Best G z q)
    (hf : p ∈ feasible G z) (ht : ∀ i, p.2 i = y i + p.1 → z i = y i) :
    p = q := by
  obtain ⟨t, ha, hb, h⟩ := small_segment hp.mem hq.mem ht
  have h₁ := hp.first _ h
  change p.1 ≤ (1 - t) * p.1 + t * q.1 at h₁
  have he : p.1 = q.1 := by
    apply le_antisymm _ (hq.first _ hf)
    exact le_of_mul_le_mul_left (by linarith : t * p.1 ≤ t * q.1) ha
  have he' : ((1 - t) • p + t • q).1 = p.1 := by
    change (1 - t) * p.1 + t * q.1 = p.1
    rw [he]
    ring
  apply Prod.ext he
  by_contra hn
  have hv := hp.second _ h he'
  change energy p.2 ≤ energy ((1 - t) • p.2 + t • q.2) at hv
  have hs := energy_strict (sub_pos.mpr hb) ha (sub_add_cancel _ _) hn
  have hq' := mul_le_mul_of_nonneg_left (hq.second _ hf he) ha.le
  linarith

end TruthMines.Results.AnalyticSpread
