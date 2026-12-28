module

public import TruthMines.Results.FiveBody.SlowPayment

/-!
# Common quantitative hypotheses for all visit charges
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Real

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {a b c t T Q v U E : ℝ}

variable {C K H L : ℝ} {g : ℝ → ENNReal}

/-- A spin tolerance L for the inner slab, a high speed threshold H
and a fixed impact threshold K. U and C multiply the stopping speed. -/
structure VisitConstants (hm : ∀ i, 0 < M i) (E v U Q C K H L : ℝ) : Prop where
  speed : 0 < v
  base : 0 < U
  upper : 0 < C
  high : 4 ≤ H
  impact : 4 ≤ K
  outer : 2*(1/v^2) ≤ Q
  isolated : ∀ p, 4*(labelMasses M hm p).extent ≤ Q
  relative : ∀ p, 2*(labelMasses M hm p).triple.μ*U ≤ C
  energy : ∀ p, 128*momentumLimit hm p E ≤ K
  impulse : ∀ p, let m := labelMasses M hm p
    128*π*(8*m.triple.μ*m.total) ≤ m.triple.μ⁻¹*K
  path : ∀ p, let m := labelMasses M hm p
    2*(U*v)*(4*m.extent/(m.triple.μ⁻¹*(H/2))) ≤ 3*Q
  error : ∀ p, let m := labelMasses M hm p
    let e := E*(88*m.outer.total/Q^3)
    e*(C*v) ≤ 1 ∧ e ≤ K/H ∧ e ≤ L/2

def Slabs (X : System) (m : Masses) (Q K H L t : ℝ) (cost : ENNReal) :=
  X.Isolated m Q t → X.Closest m t →
  ((‖X.rotation m t‖ ≤ L → 1 ≤ X.size m t → X.rate m t < 0 →
    H/4 ≤ ‖X.momentum m t‖ ∨ ‖X.rotation m t‖ ≤ 2*K/H → inward X m t ≤ cost) ∧
   (‖X.rotation m t‖ ≤ 2*K/H → X.clearance₃ m t ≤ 2*Q →
    ∀ i, 0 < X.edgeRate m i t → ENNReal.ofReal (X.edgeRate m i t / Q) ≤ cost))

def Important (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι) (Q K H L t : ℝ) :=
  let X := labeled q u p
  let m := labelMasses M hm p
  HitsInterior X m Q t ∧ ‖X.rotation m t‖ ≤ L/2 ∧ Narrow hm p q u t K H

omit [Fintype ι] in
lemma re_edge_rate (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (r : Fin 3 ≃ Fin 3)
    (q u : ℝ → Config ι) (i : Fin 3) (t : ℝ) :
    (labeled q u (reorder p r)).edgeRate (labelMasses M hm (reorder p r)) i t =
      (labeled q u p).edgeRate (labelMasses M hm p) i t := by
  simp only [System.edgeRate,System.edgeSize,System.edge,System.out,re_left,re_right,re_center]

namespace Passage

lemma spin_ceiling (h : Passage hm p q u a b Q v U E)
    (hc : c ∈ Icc a b) (hi : Important hm p q u Q K H L c)
    (hw : VisitConstants hm E v U Q C K H L) (hb : b-a ≤ E)
    (ht : t ∈ Icc a b) :
    ‖(labeled q u p).rotation (labelMasses M hm p) t‖ ≤ L := by
  let m := labelMasses M hm p
  have hp := m.outer.total_pos
  have hq := (h.isolated c hc).positive
  have he := (h.torque ht hc).trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have hl := he.trans (hw.error p).2.2
  exact (norm_le_norm_sub_add _ ((labeled q u p).rotation m c)).trans
    ((add_le_add hl hi.2.1).trans_eq (add_halves L))

lemma elapsed (h : Passage hm p q u a b Q v U E) (hc : c ∈ Icc a b) (hb : b-a ≤ E) :
    (b-a)*(88*(labelMasses M hm p).outer.total/Q^3) ≤
      E*(88*(labelMasses M hm p).outer.total/Q^3) := by
  have hq := (h.isolated c hc).positive
  have hp := (labelMasses M hm p).outer.total_pos
  exact mul_le_mul_of_nonneg_right hb (by positivity)

end Passage
end TruthMines.FiveBody
