module
public import TruthMines.Results.WilsonAdjointEdge.WeightsSpin
public import TruthMines.Results.WilsonAdjointEdge.Window
public import TruthMines.Results.WilsonAdjointEdge.Packing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Constructing low-energy test fields from simultaneous cap events. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


variable {L : ℕ+} {s : Finset Grid} {o : Vertex L} {U : Config L}

theorem cost_test {u : Wave L} {k : Finset (Vertex L)} {b : Vertex L → ℝ}
    (h : ∀ x, ‖u x‖ = 1) (hb : ∀ x, 0 ≤ b x) (hs : ∀ x, x ∉ k → b x = 0)
    {r : ℝ} (hc : ∀ e ∈ inside k, dist (u e.1) (rot (U e) (u (tip e))) < r) (e : Bond L) :
    bondCost U (weightField b u) e ≤
      (b (tip e)-b e.1)^2 + (b e.1 ^ 2 + b (tip e) ^ 2)/2 * r^2 := by
  rw [bondCost, spin_weight,spin_weight,rot_smul,weighted_sq (h _) ((rot_norm _ _).trans (h _))]
  apply add_le_add_right
  apply le_trans _ (mul_le_mul_of_nonneg_right (show b e.1 * b (tip e) ≤
      (b e.1 ^ 2 + b (tip e) ^ 2)/2 by nlinarith [sq_nonneg (b e.1-b (tip e))]) (sq_nonneg r))
  by_cases he : e ∈ inside k
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hc e he).le 2)
      (mul_nonneg (hb _) (hb _))
  rw [inside_mem,not_and_or] at he
  rcases he with he|he <;> simp [hs _ he]

theorem Fits.sufficient (h : Fits L s) {b : Grid → ℝ}
    (ho : Outside s b) (hb : ∀ z, 0 ≤ b z) (hm : sizeSq s b = 1)
    {r : ℝ} {a : Finset Spin} (ha : Spread (2*r) a)
    (hc : U ∈ Gibbs.aligned (window o s) a r) :
    ∃ v : Field L, Supported (window o s) v ∧ mass v = 1 ∧
      energy U v ≤ free s b + 4*r^2 := by
  obtain ⟨u,hu,he⟩ := Gibbs.aligned_witness ha hc
  have hs : ∀ x, x ∉ window o s → extend o s b x = 0 := fun _ hx => extend_zero hx b
  refine ⟨weightField (extend o s b) u,weight_support hs u,?_,?_⟩
  · simp only [weighted_mass,hu,one_pow,mul_one,h.extend_mass,hm]
  · rw [energy_by_site]
    apply (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ =>
      cost_test hu (extend_nn o s hb) hs he (x,i)).trans
    simp only [tip,Finset.sum_add_distrib,h.extend_energy o ho,sum_correction,
      h.extend_mass,hm,mul_one,le_refl]

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
