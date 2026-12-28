module

public import TruthMines.Results.FiveBody.ForceBounds
public import TruthMines.Results.FiveBody.Flight

/-!
# Bounds while tracing the incoming slab backwards

D controls exterior-to-interior distances and δ the exterior pair.
The smaller fixed d controls the internal messenger separation. A
tight inner binary is allowed to have arbitrarily large acceleration
of its individual members.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace System

def Apart (X : System) (m : Masses) (D δ t : ℝ) :=
  δ ≤ ‖X.out.q t‖ ∧
  ∀ Z ∈ ({X.left,X.right} : Set Motion), D ≤ ‖Z.q t - (X.binary m).q t‖ ∧
    D ≤ ‖Z.q t - X.third.q t‖

variable {X : System} {m : Masses} {t d D δ : ℝ}

lemma Apart.offsets (h : X.Apart m D δ t) (hd : d ≤ D) (hy : d ≤ ‖(X.y m).q t‖) :
    ∀ i, d ≤ ‖X.offsets m t i‖ := by
  intro i
  fin_cases i
  · exact hy
  · exact hd.trans (h.2 X.left (by simp)).1
  · exact hd.trans (h.2 X.right (by simp)).1

lemma Apart.centers (h : X.Apart m D δ t) (hn : X.Newton m t)
    (hd : 0 < d) (hD : d ≤ D) (hr : ‖X.x.q t‖ ≤ d/2) (hy : d ≤ ‖(X.y m).q t‖) :
    (X.binary m).Controlled t (4*m.total/d^2) ∧ X.third.Controlled t (4*m.total/d^2) := by
  exact ⟨⟨hn.binary,hn.bound_binary hd hr (h.offsets hD hy)⟩,
    hn.q₃,_,hn.u₃,third_bound hd hr hy
      (hD.trans (h.2 X.left (by simp)).2) (hD.trans (h.2 X.right (by simp)).2)⟩

lemma Apart.relative (h : X.Apart m D δ t) (hn : X.Newton m t)
    (hd : 0 < d) (hD : d ≤ D) (hr : ‖X.x.q t‖ ≤ d/2) (hy : d ≤ ‖(X.y m).q t‖) :
    (X.y m).Controlled t (8*m.total/d^2) := by
  obtain ⟨ha,hb⟩ := h.centers hn hd hD hr hy
  exact (hb.sub ha).mono (le_of_eq (by ring))

lemma Apart.far_field (h : X.Apart m D δ t) (hD : 0 < D)
    (hr : ‖X.x.q t‖ ≤ D/2) {Z : Motion} (hz : Z ∈ ({X.left,X.right} : Set Motion)) :
    ‖field m.internal (X.internal t) (Z.q t)‖ ≤ 4*m.total/D^2 := by
  have he := h.2 Z hz
  obtain ⟨h₁,h₂⟩ := m.pair.source_gap (q₁ := X.first.q t) (q₂ := X.second.q t)
    (P := Z.q t) hr he.1
  rw [show 4*m.total/D^2 = m.total/(D/2)^2 by ring]
  apply field_bound m.internal_pos m.internal_sum (half_pos hD)
  intro i
  rw [norm_sub_rev]
  fin_cases i
  · exact h₁
  · exact h₂
  · exact (half_le_self hD.le).trans he.2

lemma Apart.outer_torque (h : X.Apart m D δ t) (hn : X.Newton m t) (hD : 0 < D)
    (hr : ‖X.x.q t‖ ≤ D/2) :
    ∃ (k : ℝ) (a : Space), X.out.Accel t (k • grav (X.out.q t) + a) ∧
      ‖a‖ ≤ 8*m.total/D^2 := by
  exact ⟨_,_,hn.outer_accel,(norm_sub_le_of_le
    (h.far_field hD hr (by simp)) (h.far_field hD hr (by simp))).trans_eq (by ring)⟩

def outerAccel (m : Masses) (D δ : ℝ) := m.total/δ^2 + 4*m.total/D^2

lemma Apart.singles (h : X.Apart m D δ t) (hn : X.Newton m t)
    (hδ : 0 < δ) (hD : 0 < D) (hr : ‖X.x.q t‖ ≤ D/2)
    {Z : Motion} (hz : Z ∈ ({X.left,X.right} : Set Motion)) :
    Z.Controlled t (outerAccel m D δ) := by
  have he := h.far_field hD hr hz
  have h₁ : m.outer.b ≤ m.total := by
    unfold Masses.total
    linarith [m.pair.total_pos,m.positive,show 0 < m.outer.total-m.outer.b by
      unfold PairMass.total; linarith [m.outer.ha]]
  have h₂ : m.outer.a ≤ m.total := by
    unfold Masses.total
    linarith [m.pair.total_pos,m.positive,show 0 < m.outer.total-m.outer.a by
      unfold PairMass.total; linarith [m.outer.hb]]
  rcases hz with rfl|hz
  · refine ⟨hn.q₄,_,hn.u₄,norm_add_le_of_le ?_ he⟩
    exact (source_bound m.outer.hb.le hδ h.1).trans (by gcongr)
  · obtain rfl := mem_singleton_iff.mp hz
    refine ⟨hn.q₅,_,hn.u₅,norm_add_le_of_le ?_ he⟩
    have hu : δ ≤ ‖X.right.q t-X.left.q t‖ := h.1
    rw [norm_sub_rev] at hu
    exact (source_bound m.outer.ha.le hδ hu).trans (by gcongr)

end System
end TruthMines.FiveBody
