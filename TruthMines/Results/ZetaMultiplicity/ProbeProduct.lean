module

public import TruthMines.Results.ZetaMultiplicity.ProbeBound
public import TruthMines.Results.ZetaMultiplicity.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # A finite zero formula for the local counting kernel -/

@[expose] public noncomputable section

open Complex Filter Metric Set
open scoped Topology

namespace TruthMines.ZetaMultiplicity

variable {s : ℂ}

theorem sites_outside (hs : 1 < s.re) {z : ℂ} (hz : z ∈ sites s) :
    z.re < 0 ∨ 1 < z.re := by
  simp only [sites, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> norm_num <;> right <;> linarith

theorem Regular.probe_estimate {f : ℂ → ℂ} (hf : Regular f) (hg : SmallGrowth f)
    {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : |c| ≤ 100) (hn : ∀ z ∈ sites s, f z ≠ 0) :
    ∀ᶠ R : ℝ in atTop, ∀ S : Finset ℂ,
      (∀ w ∈ S, w ∈ closedBall (-1 : ℂ) (2 * R)) →
      (∀ w ∈ closedBall (-1 : ℂ) (2 * R), vanish f w ≠ 0 → w ∈ S) →
      (∀ w ∈ S, w ∉ sites s) →
      |probe N s f c - ∑ w ∈ S, (vanish f w : ℝ) * kernel N s w c| ≤ 1 := by
  let C := 600 * (N : ℝ) + 2 * (N : ℝ)^3
  let d := ‖s‖ + 5
  have hC : 0 < C := by unfold C; positivity
  have hd : 0 < d := by unfold d; positivity
  let ε := (4 * C * d^2)⁻¹
  have hp : 0 < ε := by unfold ε; positivity
  filter_upwards [eventually_gt_atTop d, hg ε hp] with R hR hb S hs hz hdj
  have hr := hd.trans hR
  obtain ⟨g, ha, hu, hv, he⟩ := hf.remove_bound hr hb hs hz
  have hm := probe_bound (s := s) N hc hR (by positivity) ha hu hv
  obtain ⟨hk, ht⟩ := probe_product N (c := c) (vanish f) hdj
  have hn' (z) (h : z ∈ sites s) : Clear g z :=
    ⟨ha z, left_ne_zero_of_mul (by rw [← he z (.inr (hn z h))]; exact hn z h)⟩
  have hh : ∀ z ∈ sites s, f =ᶠ[𝓝 z] g * (∏ ρ ∈ S, (fun x => x - ρ) ^ vanish f ρ) := by
    intro z h
    filter_upwards [(hf.analytic z).continuousAt.eventually_ne (hn z h)] with t hne
    rw [Pi.mul_apply, Finset.prod_apply]
    exact he t (.inr hne)
  rw [probe_congr N hh, probe_mul N hn' hk, ht, add_sub_cancel_right]
  refine hm.trans_eq ?_
  change C * (4 * (ε * R^2 / R^2) * d^2) = 1
  unfold ε
  field_simp

theorem StripFunction.probe_estimate {f : ℂ → ℂ} {d : ℝ} (hf : StripFunction f d)
    {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : |c| ≤ 100) (hs : 1 < s.re) :
    ∀ᶠ R : ℝ in atTop, ∀ S : Finset ℂ,
      hf.zeros R ⊆ S →
      (∀ w ∈ S, w ∈ closedBall (-1 : ℂ) (2 * R) ∧ (0 ≤ w.re ∧ w.re ≤ 1)) →
      |probe N s f c - ∑ w ∈ S, (vanish f w : ℝ) * kernel N s w c| ≤ 1 := by
  have hn : ∀ z ∈ sites s, f z ≠ 0 := by
    intro z h he
    rcases sites_outside hs h with ha | ha <;> linarith [hf.strip z he]
  filter_upwards [hf.toRegular.probe_estimate hf.growth hN hc hn] with R hR S hb hu
  refine hR S (fun z hz => (hu z hz).1) ?_ ?_
  · intro w hw hn
    rw [mem_closedBall, dist_comm, dist_eq_norm_sub] at hw
    exact hb <| (hf.mem_zeros R w).mpr ⟨hw, by by_contra ht; exact hn ((hf.vanish_iff w).mpr ht)⟩
  · intro w hw h
    rcases sites_outside hs h with ha | ha <;> linarith [(hu w hw).2]

end TruthMines.ZetaMultiplicity
