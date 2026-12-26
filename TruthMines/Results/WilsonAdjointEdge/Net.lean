module
public import TruthMines.Results.WilsonAdjointEdge.Shell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A finite family of unit directions from the cap lower bound. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section


def Spread (r : ℝ) (s : Finset Spin) : Prop :=
  (∀ u ∈ s, ‖u‖ = 1) ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → r ≤ dist u v

theorem spread_bound {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    {s : Finset Spin} (h : Spread r s) :
    (s.card : ℝ) ≤ 128 / r^2 := by
  let F := fun u => cap u north (r/2)
  have hd : PairwiseDisjoint (↑s : Set Spin) F := by
    intro u hu v hv huv
    apply Set.disjoint_left.mpr
    intro U ha hb
    change dist u (rot U north) < r/2 at ha
    change dist v (rot U north) < r/2 at hb
    linarith [h.2 u hu v hv huv, dist_triangle_right u v (rot U north)]
  have hh : (∑ u ∈ s, (sunHaar 2).real (F u)) ≤ 1 := by
    rw [← measureReal_biUnion_finset hd (fun u _ => cap_meas _ _ _)]
    simp
  have hl : (∑ _ ∈ s, (r/2)^2/32) ≤ 1 := by
    apply le_trans _ hh
    exact Finset.sum_le_sum fun u hu => (cap_bounds (by positivity) (by linarith :
      r/2 ≤ 1) (h.1 u hu) north_unit).1
  rw [Finset.sum_const, nsmul_eq_mul] at hl
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem direction_net {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ s : Finset Spin, (s.card : ℝ) ≤ 128 / r^2 ∧ Spread r s ∧
      ∀ v : Spin, ‖v‖ = 1 → ∃ u ∈ s, dist v u < r := by
  classical
  by_contra! hn
  have step (s : Finset Spin) (hs : Spread r s) :
      ∃ t : Finset Spin, Spread r t ∧ t.card = s.card + 1 := by
    obtain ⟨x,hx,hx'⟩ := hn s (spread_bound hr hr' hs) hs
    have hx0 : x ∉ s := by
      intro h
      have := hx' x h
      simp [hr.not_ge] at this
    refine ⟨insert x s, ⟨?_,?_⟩, Finset.card_insert_of_notMem hx0⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hx
      · exact hs.1 u hu
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with huu | hu'
      · subst u
        exact hx' _ ((Finset.mem_insert.mp hv).resolve_left (Ne.symm huv))
      rcases Finset.mem_insert.mp hv with hvv | hv'
      · subst v
        rw [dist_comm]
        exact hx' _ hu'
      exact hs.2 u hu' v hv' huv
  have h (n : ℕ) : ∃ t : Finset Spin, Spread r t ∧ t.card = n := by
    induction n with
    | zero => exact ⟨∅, by simp [Spread]⟩
    | succ n ih =>
      obtain ⟨s,hs,rfl⟩ := ih
      exact step s hs
  obtain ⟨n, hn⟩ := exists_nat_gt (128 / r^2)
  obtain ⟨s,hs,he⟩ := h n
  exact hn.not_ge (he ▸ spread_bound hr hr' hs)

theorem net_card_lower {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) {s : Finset Spin}
    (hs : Spread r s) (hc : ∀ v : Spin, ‖v‖ = 1 → ∃ u ∈ s, dist v u < r) :
    1 ≤ s.card * (3*r^2) := by
  let F := fun u => cap u north r
  have h : (⋃ u ∈ s, F u) = univ := by
    apply eq_univ_of_forall
    intro A
    obtain ⟨u, hu, he⟩ := hc (rot A north) (by simp)
    exact mem_iUnion₂.mpr ⟨u, hu, by rw [dist_comm] at he; exact he⟩
  have hm := measureReal_biUnion_finset_le (μ := sunHaar 2) s F
  rw [h, probReal_univ] at hm
  apply hm.trans
  have hh := Finset.sum_le_sum (s := s) (f := fun u => (sunHaar 2).real (F u))
    (g := fun _ => 3*r^2) (fun u hu => (cap_bounds hr hr' (hs.1 u hu) north_unit).2)
  simpa using hh

end
end
end TruthMines.Results.WilsonAdjointEdge
