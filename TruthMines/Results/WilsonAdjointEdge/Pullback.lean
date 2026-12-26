module
public import TruthMines.Results.WilsonAdjointEdge.Quadratic
public import TruthMines.Results.WilsonAdjointEdge.Select
public import TruthMines.Results.WilsonAdjointEdge.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pullback of a localized spin field to a scalar grid function and squared link errors. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


variable {L : ℕ+} {s : Finset Grid} {o : Vertex L} {U : Config L} {v : Field L}

def amplitude (o : Vertex L) (s : Finset Grid) (v : Field L) (z : Grid) : ℝ :=
  if z ∈ s then ‖spin v (chart o z)‖ else 0

def costs (o : Vertex L) (s : Finset Grid) (U : Config L) (v : Field L) : Errors :=
  fun z i => if z ∈ edges s i then bondCost U v (chart o z,i) else 0

theorem spin_off {t : Finset (Vertex L)} (hv : Supported t v) {x : Vertex L} (hx : x ∉ t) :
    spin v x = 0 := by unfold spin; rw [hv _ hx]; rfl

theorem amplitude_outside (o : Vertex L) (s : Finset Grid) (v : Field L) :
    Outside s (amplitude o s v) := fun _ hz => ite_eq_right hz

theorem Fits.amplitude_eq (h : Fits L s) (hv : Supported (window o s) v) :
    extend o s (amplitude o s v) = fun x => ‖spin v x‖ := by
  funext x
  by_cases hx : x ∈ window o s
  · obtain ⟨z,hz,rfl⟩ := window_mem.mp hx
    rw [h.extend_eq _ _ hz, amplitude, ite_eq_left hz]
  rw [extend_zero hx, spin_off hv hx, norm_zero]

theorem Fits.total_costs (h : Fits L s) (hv : Supported (window o s) v) (U : Config L) :
    total s (costs o s U v) = energy U v := by
  rw [energy_by_site]
  apply Finset.sum_congr rfl
  intro i _
  rw [window_sum (h.edge_inj o i) (by
    intro x hx
    rw [window_edges,not_or] at hx
    simp [bondCost,tip,spin_off hv hx.1,spin_off hv hx.2])]
  exact Finset.sum_congr rfl fun _ hz => ite_eq_left hz

theorem Fits.pullback (h : Fits L s) (hv : Supported (window o s) v) (hm : mass v = 1)
    {Q : ℝ} (he : energy U v ≤ Q) : Control s (amplitude o s v) (costs o s U v) Q := by
  have ho := amplitude_outside o s v
  have ht := h.amplitude_eq hv
  refine ⟨ho,fun z => by unfold amplitude; split <;> simp,?_,fun _ _ hz => ite_eq_right hz,?_,
    (h.total_costs hv U).trans_le he⟩
  · rw [← h.extend_mass o, ht, ← spin_mass, hm]
  · intro z i
    by_cases hz : z ∈ edges s i
    · obtain ⟨ha,hb⟩ := h.extend_edge o ho hz
      rw [ht] at ha hb
      rw [← hb,← ha,costs,ite_eq_left hz,bondCost,tip]
      have hd := abs_norm_sub_norm_le (rot (U (chart o z,i)) (spin v (shiftSite (chart o z) i)))
        (spin v (chart o z))
      rw [rot_norm, ← dist_eq_norm, dist_comm] at hd
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hd _)
    rw [costs,ite_eq_right hz]
    rw [edges_mem,not_or] at hz
    simp [ho _ hz.1,ho _ hz.2]

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
