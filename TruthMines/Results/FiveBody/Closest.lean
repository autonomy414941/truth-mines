module

public import TruthMines.Results.FiveBody.VisitTorque
public import TruthMines.Results.FiveBody.ExteriorForces

/-!
# Geometry in a closest-pair chart, including ties
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

lemma PairMass.shorter_arm (m : PairMass) (x : Space) :
    ‖m.l • x‖ ≤ ‖x‖/2 ∨ ‖m.r • x‖ ≤ ‖x‖/2 := by
  have he : ‖m.l • x‖+‖m.r • x‖ = ‖x‖ := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,← add_mul,
      abs_of_pos (show 0 < m.l from div_pos m.hb m.total_pos),
      abs_of_neg (show m.r < 0 from neg_neg_of_pos (div_pos m.ha m.total_pos)),
      ← sub_eq_add_neg,m.diff,one_mul]
  by_cases h : ‖m.l • x‖ ≤ ‖x‖/2
  · exact Or.inl h
  · exact Or.inr (by linarith)

lemma closest_span {m : PairMass} {x y : Space} (h : margin m x y ≤ 0) : ‖x‖ ≤ 2*‖y‖ := by
  obtain ⟨hl,hr⟩ := le_min_iff.mp (sub_nonpos.mp h)
  rcases m.shorter_arm x with ha|ha
  · linarith only [ha,hl,norm_add_le y (m.l • x)]
  · linarith only [ha,hr,norm_add_le y (m.r • x)]

lemma closest_sides {m : PairMass} {x y : Space} (h : margin m x y ≤ 0) :
    ‖y‖/2 ≤ ‖y+m.l • x‖ ∧ ‖y‖/2 ≤ ‖y+m.r • x‖ := by
  have he (z : Space) (hz : ‖z‖ ≤ ‖x‖) (hu : ‖x‖ ≤ ‖y+z‖) : ‖y‖/2 ≤ ‖y+z‖ := by
    have ht := norm_sub_le (y+z) z
    rw [add_sub_cancel_right] at ht
    linarith only [hz,hu,ht]
  obtain ⟨hl,hr⟩ := le_min_iff.mp (sub_nonpos.mp h)
  exact ⟨he _ (m.left_norm _) hl,he _ (m.right_norm _) hr⟩

namespace System

variable {X : System} {m : Masses} {t : ℝ}

def Closest (X : System) (m : Masses) (t : ℝ) :=
  margin m.pair (X.x.q t) ((X.y m).q t) ≤ 0

lemma closest_iff : X.Closest m t ↔ ‖X.second.q t-X.first.q t‖ ≤ ‖X.third.q t-X.first.q t‖ ∧
    ‖X.second.q t-X.first.q t‖ ≤ ‖X.third.q t-X.second.q t‖ := by
  unfold Closest margin
  simp only [x,y,binary,Motion.bary,Motion.sub_q,PairMass.particle_one,
    PairMass.particle_two,sub_nonpos,le_min_iff]

lemma Closest.sides (h : X.Closest m t) :
    ‖(X.y m).q t‖/2 ≤ ‖X.third.q t-X.first.q t‖ ∧
    ‖(X.y m).q t‖/2 ≤ ‖X.third.q t-X.second.q t‖ := by
  have he := closest_sides h
  simp only [x,y,binary,Motion.bary,Motion.sub_q,PairMass.particle_one,
    PairMass.particle_two] at he
  exact he

lemma Closest.positive (h : X.Closest m t) (hx : X.x.q t ≠ 0) :
    0 < ‖(X.y m).q t‖ := by
  linarith only [norm_pos_iff.mpr hx,closest_span h]

lemma Closest.span (h : X.Closest m t) :
    max (max ‖X.second.q t-X.first.q t‖ ‖X.third.q t-X.first.q t‖)
      ‖X.third.q t-X.second.q t‖ ≤ 3*‖(X.y m).q t‖ := by
  have he : ‖X.second.q t-X.first.q t‖ ≤ 2*‖(X.y m).q t‖ := closest_span h
  have hb : ‖X.third.q t-X.first.q t‖ ≤ ‖(X.y m).q t‖+‖X.second.q t-X.first.q t‖ ∧
      ‖X.third.q t-X.second.q t‖ ≤ ‖(X.y m).q t‖+‖X.second.q t-X.first.q t‖ :=
    m.pair.center_dist _ _ _
  rw [max_le_iff,max_le_iff]
  exact ⟨⟨by linarith [norm_nonneg ((X.y m).q t)],by linarith [hb.1]⟩,by linarith [hb.2]⟩

end System

lemma Safe.closest_gap {ι : Type*} {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {q u : ℝ → Config ι} {t v A : ℝ} (p : Fin 5 ≃ ι) (h : Safe hm A v (q t) (u t))
    (hc : (labeled q u p).Closest (labelMasses M hm p) t) :
    2*A/v^2 ≤ 3*‖((labeled q u p).y (labelMasses M hm p)).q t‖ :=
  (h.spread (p.injective.ne (by decide : (0:Fin 5) ≠ 1))
    (p.injective.ne (by decide : (0:Fin 5) ≠ 2)) (p.injective.ne (by decide))).trans hc.span

end TruthMines.FiveBody
