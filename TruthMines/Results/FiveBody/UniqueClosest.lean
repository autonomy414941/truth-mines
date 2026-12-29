module

public import TruthMines.Results.FiveBody.VisitClearance
public import TruthMines.Results.FiveBody.WorkSelection

/-!
# Transport of work to the chart of a fast reference point

A canonical chart is one of the three with the original ordering of
the inner pair or a swap with the third particle.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace System

def Strict (X : System) (m : Masses) (t : ℝ) :=
  margin m.pair (X.x.q t) ((X.y m).q t) < 0

lemma strict_iff {X : System} {m : Masses} {t : ℝ} :
    X.Strict m t ↔ ‖X.second.q t-X.first.q t‖ < ‖X.third.q t-X.first.q t‖ ∧
    ‖X.second.q t-X.first.q t‖ < ‖X.third.q t-X.second.q t‖ := by
  unfold Strict margin
  simp only [x,y,binary,Motion.bary,Motion.sub_q,PairMass.particle_one,
    PairMass.particle_two,sub_neg,lt_min_iff]

lemma Strict.closest {X : System} {m : Masses} {t : ℝ} (h : X.Strict m t) :
    X.Closest m t := le_of_lt h

end System

variable {ι : Type*} {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (r : Fin 3 ≃ Fin 3) (q u : ℝ → Config ι) (t : ℝ)

lemma strict_chart (hr : canonical r) (hc : (labeled q u p).Closest (labelMasses M hm p) t)
    (hs : (labeled q u (reorder p r)).Strict (labelMasses M hm (reorder p r)) t) :
    reorder p r = p := by
  let x := (labeled q u p).internal t
  have he : ‖x 1-x 0‖ ≤ ‖x 2-x 0‖ ∧ ‖x 1-x 0‖ ≤ ‖x 2-x 1‖ := System.closest_iff.mp hc
  have h₁ : ‖x (r 1)-x (r 0)‖ < ‖x (r 2)-x (r 0)‖ ∧
      ‖x (r 1)-x (r 0)‖ < ‖x (r 2)-x (r 1)‖ := by
    unfold x
    simp only [← re_positions]
    exact System.strict_iff.mp hs
  rcases hr with rfl|rfl|rfl
  · ext i
    fin_cases i <;> rfl
  · exact (he.1.not_gt h₁.1).elim
  · have hh : ‖x 1-x 2‖ < ‖x 0-x 1‖ := h₁.2
    rw [norm_sub_rev (x 1),norm_sub_rev (x 0)] at hh
    exact (he.2.not_gt hh).elim

lemma work_eq (v : ℝ) :
    let m := labelMasses M hm p
    let X := labeled q u p
    workTerm hm (p 0) (p 1) (p 2) v (q t) (u t) =
      ‖m.triple.μ⁻¹ • X.momentum m t‖/‖(X.y m).q t‖^4/v^6 := by
  dsimp only
  rw [System.momentum,inv_smul_smul₀ (labelMasses M hm p).triple.μ_pos.ne']
  rfl

lemma hard_closest {A v : ℝ} (hv : 0 < v) (hs : Safe hm A v (q t) (u t))
    (ha : (massesAt hm (p 0) (p 1)).hardRadius ≤ A/2)
    (he : binding hm (q t) (u t) (p 0) (p 1) ≤ -(v^2/2)) :
    (labeled q u p).Closest (labelMasses M hm p) t := by
  let m := labelMasses M hm p
  let X := labeled q u p
  have hx : ‖X.x.q t‖ ≤ (A/v^2)/2 := by
    rw [div_right_comm]
    exact (m.pair.hard_bound hv he).trans (div_le_div_of_nonneg_right ha (sq_nonneg _))
  have hy : A/v^2 ≤ ‖(X.y m).q t‖ :=
    hs.exterior hv (p.injective.ne (by decide)) ha he
      ⟨p 2,p.injective.ne (by decide),p.injective.ne (by decide)⟩
  have hh := m.pair.source_gap (q₁ := X.first.q t) (q₂ := X.second.q t)
    (P := X.third.q t) hx hy
  exact System.closest_iff.mpr ⟨hx.trans hh.1,hx.trans hh.2⟩

end TruthMines.FiveBody
