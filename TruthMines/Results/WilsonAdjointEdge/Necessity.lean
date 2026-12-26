module
public import TruthMines.Results.WilsonAdjointEdge.Pullback
public import TruthMines.Results.WilsonAdjointEdge.Normalize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Local low modes require alignment on a nearly optimal number of stars. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


variable {L : ℕ+} {s : Finset Grid} {o : Vertex L} {U : Config L} {v : Field L}

def startsBound (Q t δ r : ℝ) :=
  ballConstant * (1-3*δ-512*Q/δ)^2 / Q^2 - 16*Q/(t*r)^2

def extraBound (Q t r M : ℝ) (n : ℕ) := 16*Q/(t*r)^2 + 16*M/n

theorem Fits.necessary (h : Fits L s) {Q t δ r : ℝ} {n : ℕ}
    (hq : 0 < Q) (hd : 0 < δ) (ht : 0 < t)
    (hm : s.card * (2*t)^2 ≤ δ^2) (hp : 0 ≤ 1-3*δ-512*Q/δ)
    (hn : 0 < n) (hr : 0 < r) (hr' : 5*n*r < 1)
    {a : Finset Spin} (ha : ∀ w : Spin, ‖w‖ = 1 → ∃ u ∈ a, dist w u < r)
    (hv : Supported (window o s) v) (hv' : v ≠ 0) (he : energy U v ≤ Q * mass v) :
    U ∈ Gibbs.rare (window o s) a r (startsBound Q t δ r) (extraBound Q t r s.card n) := by
  obtain ⟨w,hw,hw',he'⟩ := unit_scale hv' hv he
  obtain ⟨A,Y,hA,hY,hy,hb,hx,hy'⟩ := select_stars (h.pullback hw hw' he')
    hq hd ht hm hp hn hr hr'
  have hAs := hA.trans hY
  apply Gibbs.forces (v := spin w) (Finset.image_mono (f := chart o) hA)
    (Finset.image_mono (chart o) hY) ht hr ha
  · intro x hmem
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hmem
    simpa [amplitude,hY hz] using hy _ hz
  · rintro ⟨x,i⟩ hmem
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (stars_mem.mp hmem)
    obtain ⟨htip,hcost⟩ := hb _ hz i
    refine ⟨?_,?_⟩
    · exact Finset.mem_image.mpr ⟨_,htip,chart_step _ _ _⟩
    · rw [costs,ite_eq_left (edges_mem.mpr (Or.inl (hAs hz))),bondCost] at hcost
      exact le_of_sq_le_sq hcost (mul_pos ht hr).le
  · rw [h.image_card _ hAs,startsBound,sub_le_iff_le_add]
    exact (div_le_iff₀ (by positivity : 0 < Q^2)).mpr hx
  · rw [h.image_card _ hY,h.image_card _ hAs,extraBound,← add_assoc]
    exact hy'

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
