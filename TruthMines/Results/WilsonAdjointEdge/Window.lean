module
public import TruthMines.Results.WilsonAdjointEdge.Chart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Zero extension, boundary edges, and counting measure in embedded lattice windows. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


variable {L : ℕ+} {s : Finset Grid}

def window (o : Vertex L) (s : Finset Grid) := s.image (chart o)

theorem window_translate (o : Vertex L) (s : Finset Grid) :
    window o s = (window 0 s).image (fun x => o+x) := by
  unfold window
  rw [Finset.image_image]
  exact Finset.image_congr fun z _ => chart_translate o z

theorem window_mem {o : Vertex L} {x : Vertex L} :
    x ∈ window o s ↔ ∃ z ∈ s, chart o z = x := Finset.mem_image

theorem chart_mem (o : Vertex L) {z : Grid} (hz : z ∈ s) :
    chart o z ∈ window o s := window_mem.mpr ⟨z,hz,rfl⟩

theorem window_edges (o : Vertex L) (s : Finset Grid) (i : Fin 4) (x : Vertex L) :
    x ∈ window o (edges s i) ↔ x ∈ window o s ∨ shiftSite x i ∈ window o s := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := window_mem.mp h
    rcases edges_mem.mp hz with hz|hz
    · exact Or.inl (chart_mem _ hz)
    · rw [← chart_step]; exact Or.inr (chart_mem _ hz)
  · intro h
    rcases h with h|h
    · obtain ⟨z,hz,rfl⟩ := window_mem.mp h
      exact chart_mem _ (edges_mem.mpr (Or.inl hz))
    · obtain ⟨z,hz,he⟩ := window_mem.mp h
      refine window_mem.mpr ⟨z-step i, edges_mem.mpr (Or.inr (by simpa using hz)), ?_⟩
      apply shift_inj i
      change shiftSite _ i = _
      rw [← chart_step, sub_add_cancel, he]

theorem window_sum {o : Vertex L} {F : Vertex L → ℝ} (h : InjOn (chart o) (s : Set Grid))
    (ho : ∀ x, x ∉ window o s → F x = 0) :
    (∑ x, F x) = ∑ z ∈ s, F (chart o z) := by
  rw [← Finset.sum_subset (Finset.subset_univ (window o s)) (fun x _ hx => ho x hx),
    window, Finset.sum_image h]

def extend (o : Vertex L) (s : Finset Grid) (b : Grid → ℝ) (x : Vertex L) :=
  if x ∈ window o s then b (Function.invFunOn (chart o) (s : Set Grid) x) else 0

theorem extend_zero {o : Vertex L} {x : Vertex L} (hx : x ∉ window o s) (b : Grid → ℝ) :
    extend o s b x = 0 := by simp [extend, hx]

theorem extend_nn (o : Vertex L) (s : Finset Grid) {b : Grid → ℝ} (hb : ∀ z, 0 ≤ b z)
    (x : Vertex L) : 0 ≤ extend o s b x := by unfold extend; split <;> simp [hb]

namespace Fits

theorem extend_eq (h : Fits L s) (o : Vertex L) (b : Grid → ℝ) {z : Grid} (hz : z ∈ s) :
    extend o s b (chart o z) = b z := by
  rw [extend, ite_eq_left (chart_mem o hz)]
  exact congrArg b (h.inj o (Function.invFunOn_apply_mem hz) hz
    (Function.invFunOn_apply_eq hz))

theorem extend_edge (h : Fits L s) (o : Vertex L) {b : Grid → ℝ} (hb : Outside s b)
    {i : Fin 4} {z : Grid} (hz : z ∈ edges s i) :
    extend o s b (chart o z) = b z ∧
      extend o s b (shiftSite (chart o z) i) = b (z+step i) := by
  rw [← chart_step]
  constructor
  · by_cases h1 : z ∈ s
    · exact h.extend_eq o b h1
    have hh : chart o z ∉ window o s := by
      intro hx
      obtain ⟨w,hw,he⟩ := window_mem.mp hx
      exact h1 ((h.edge_inj o i (edges_mem.mpr (Or.inl hw)) hz he) ▸ hw)
    rw [extend_zero hh, hb z h1]
  · by_cases h1 : z + step i ∈ s
    · exact h.extend_eq o b h1
    have hh : chart o (z+step i) ∉ window o s := by
      intro hx
      obtain ⟨w,hw,he⟩ := window_mem.mp hx
      exact h1 ((h.forward o ((edges_mem.mp hz).resolve_right h1) hw i he.symm).symm ▸ hw)
    rw [extend_zero hh, hb _ h1]

theorem extend_mass (h : Fits L s) (o : Vertex L) (b : Grid → ℝ) :
    ∑ x, extend o s b x ^ 2 = sizeSq s b := by
  rw [window_sum (h.inj o) (fun x hx => by simp [extend_zero hx b])]
  exact Finset.sum_congr rfl fun z hz => by rw [h.extend_eq _ _ hz]

theorem extend_energy (h : Fits L s) (o : Vertex L) {b : Grid → ℝ} (hb : Outside s b) :
    (∑ i, ∑ x, (extend o s b (shiftSite x i) - extend o s b x)^2) = free s b := by
  apply Finset.sum_congr rfl
  intro i _
  rw [window_sum (h.edge_inj o i) (by
    intro x hx
    rw [window_edges,not_or] at hx
    simp [extend_zero hx.1 b,extend_zero hx.2 b])]
  exact Finset.sum_congr rfl fun z hz => by
    obtain ⟨h1,h2⟩ := h.extend_edge o hb hz
    rw [h1,h2]
end Fits

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
