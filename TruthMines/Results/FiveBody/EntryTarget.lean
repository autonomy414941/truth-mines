module

public import TruthMines.Results.FiveBody.EntryExterior

/-!
# Translating the targeting alternative to a phase window
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange Real TruthMines.FiveBody.System

variable {m : Masses} {X : System} {d r R : ℝ}
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

lemma entry_singles (hv : X.Speeds m (r^20) t) (Z : Motion)
    (hz : Z ∈ ({(X.reverse t).left,(X.reverse t).right} : Set Motion)) :
    X.clearance₃ m t ≤ ‖(Z-(X.reverse t).cluster m).q 0‖ ∧
    ‖(Z-(X.reverse t).binary m).u 0‖ ≤ 2*r^20 ∧
    ‖(Z-(X.reverse t).third).u 0‖ ≤ 2*r^20 := by
  obtain ⟨Y,hy,rfl⟩ := reversed_single hz
  obtain ⟨h₁,h₂,_,h₃,h₄⟩ := X.reversed_data m Y t
  have hh : ‖Y.u t‖ ≤ r^20 := by
    rcases hy with he|he
    · change Y = X.left at he
      exact he.symm ▸ hv.left
    · change Y = X.right at he
      exact he.symm ▸ hv.right
  have ht : (X.reverse t).third.u 0 = -X.third.u t := by simp [reverse,Motion.reverse]
  rw [Motion.sub_q,h₁,h₄,Motion.sub_u,h₂,h₃,Motion.sub_u,h₂,ht,neg_sub_neg,neg_sub_neg,two_mul]
  exact ⟨single_gap hy,norm_sub_le_of_le hv.first hh,norm_sub_le_of_le hv.third hh⟩

lemma make_target {Z : Motion} {b : Bool} (hz : Z ∈ ({X.left,X.right} : Set Motion))
    (hq : 0 < X.clearance₃ m t)
    (ha : aimed ((Z-X.cluster m).q t) ((Z-X.cluster m).u t) (X.momentum m t) (slope m b)
      (F*r^22/X.clearance₃ m t)) :
    Target X m t F r := by
  have hh : (Z-X.cluster m).q t ≠ 0 := norm_pos_iff.mp (hq.trans_le (single_gap hz))
  rcases hz with hz|hz
  · change Z = X.left at hz
    subst Z
    exact ⟨1,b,hh,ha⟩
  · change Z = X.right at hz
    subst Z
    exact ⟨2,b,hh,ha⟩

lemma EntryConstants.target (h : EntryConstants m E R d C F) (hs : UnitSlab X m t F k r)
    (ht : t ∈ Icc 0 E) (hq : 0 < X.clearance₃ m t)
    {Z : Motion} (hz : Z ∈ ({(X.reverse t).left,(X.reverse t).right} : Set Motion))
    (ha : (X.reverse t).targeted m Z
      (2*traceError m t m.extent d r (1/r)*(2*r^20)/X.clearance₃ m t)) :
    Target X m t F r := by
  obtain ⟨Y,hy,rfl⟩ := reversed_single hz
  obtain ⟨lam,hb,hl⟩ := (X.reverse_targeted m _ _ _).mp ha
  have hh : ∃ b, lam = slope m b := by
    rcases hb with he|he
    · exact ⟨true,he⟩
    · exact ⟨false,he⟩
  obtain ⟨b,rfl⟩ := hh
  exact make_target (r := r) (b := b) hy hq (le_trans hl (h.tube_radius hs ht hq b))

end TruthMines.FiveBody
