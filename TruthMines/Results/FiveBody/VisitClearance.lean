module

public import TruthMines.Results.FiveBody.VisitSpeeds

/-!
# An exterior distance attaining the minimum at entry

Choose a single edge at entry and follow it even if the minimum changes
hands. Its rate can be integrated without differentiating a minimum.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace System
variable (X : System) (m : Masses)

def edge : Fin 3 → Motion := ![X.out,X.left-X.cluster m,X.right-X.cluster m]
def edgeSize (i : Fin 3) (t : ℝ) := ‖(X.edge m i).q t‖
def edgeRate (i : Fin 3) (t : ℝ) :=
  ⟪(X.edge m i).q t,(X.edge m i).u t⟫ / X.edgeSize m i t

lemma edge_lower (i : Fin 3) (t : ℝ) : X.clearance₃ m t ≤ X.edgeSize m i t := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

lemma edge_at (t : ℝ) : ∃ i, X.edgeSize m i t = X.clearance₃ m t := by
  rw [clearance₃]
  rcases min_choice ‖X.out.q t‖
      (min ‖X.left.q t-(X.cluster m).q t‖ ‖X.right.q t-(X.cluster m).q t‖) with h|h
  · exact ⟨0,h.symm⟩
  rw [h]
  rcases min_choice ‖X.left.q t-(X.cluster m).q t‖ ‖X.right.q t-(X.cluster m).q t‖ with h'|h'
  · exact ⟨1,h'.symm⟩
  · exact ⟨2,h'.symm⟩

variable {X m} {t a b U : ℝ}

lemma Newton.edge_moves (h : X.Newton m t) (i : Fin 3) : (X.edge m i).Moves t := by
  fin_cases i
  · exact h.exterior
  · exact h.q₄.sub h.cluster
  · exact h.q₅.sub h.cluster

lemma Newton.edge_cont (h : X.Newton m t) (i : Fin 3) : ContinuousAt (X.edge m i).u t := by
  fin_cases i
  · exact (h.u₅.sub h.u₄).continuous
  · exact (h.u₄.sub h.cluster_accel).continuous
  · exact (h.u₅.sub h.cluster_accel).continuous

lemma Newton.edge_deriv (h : X.Newton m t) (hp : 0 < X.clearance₃ m t) (i : Fin 3) :
    HasDerivAt (X.edgeSize m i) (X.edgeRate m i t) t ∧ ContinuousAt (X.edgeRate m i) t := by
  have he := hp.trans_le (X.edge_lower m i t)
  have hc := (h.edge_moves i).continuous
  exact ⟨norm_deriv (h.edge_moves i) (norm_pos_iff.mp he),
    (hc.inner (𝕜 := ℝ) (h.edge_cont i)).div hc.norm he.ne'⟩

lemma Newton.clearance_cont (h : X.Newton m t) : ContinuousAt (X.clearance₃ m) t :=
  (h.edge_moves 0).continuous.norm.inf
    ((h.edge_moves 1).continuous.norm.inf (h.edge_moves 2).continuous.norm)

lemma OuterSpeeds.edge_speed (h : X.OuterSpeeds m U t) (i : Fin 3) :
    ‖(X.edge m i).u t‖ ≤ 2*U := by
  rw [two_mul]
  fin_cases i
  · exact norm_sub_le_of_le h.right h.left
  · exact norm_sub_le_of_le h.left h.triple
  · exact norm_sub_le_of_le h.right h.triple

lemma OuterSpeeds.rate_bound (h : X.OuterSpeeds m U t) (hp : 0 < X.clearance₃ m t) (i : Fin 3) :
    X.edgeRate m i t ≤ 2*U := by
  rw [edgeRate,div_le_iff₀' (hp.trans_le (X.edge_lower m i t))]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h.edge_speed i) (norm_nonneg _))

lemma gap_change (hab : a ≤ b) (hn : ∀ t ∈ Icc a b, X.Newton m t)
    (hu : ∀ t ∈ Icc a b, X.OuterSpeeds m U t) :
    X.clearance₃ m b - X.clearance₃ m a ≤ (2*U)*(b-a) := by
  obtain ⟨i,hi⟩ := X.edge_at m a
  have he : ‖(X.edge m i).q b-(X.edge m i).q a‖ ≤ (b-a)*(2*U) :=
    change_le_const hab (fun t ht => ⟨_,(hn t ht).edge_moves i,(hu t ht).edge_speed i⟩)
  have hb := X.edge_lower m i b
  unfold edgeSize at hi hb
  linarith only [he,hb,hi,norm_sub_norm_le ((X.edge m i).q b) ((X.edge m i).q a)]

end System
end TruthMines.FiveBody
