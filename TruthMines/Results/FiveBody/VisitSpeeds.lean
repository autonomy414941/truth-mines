module

public import TruthMines.Results.FiveBody.InvariantVisit
public import TruthMines.Results.FiveBody.Pairing
public import TruthMines.Results.FiveBody.Tracking

/-!
# Speeds of the effective centers during an isolated visit
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace System

structure Speeds (X : System) (m : Masses) (U t : ℝ) : Prop where
  first : ‖(X.binary m).u t‖ ≤ U
  third : ‖X.third.u t‖ ≤ U
  left : ‖X.left.u t‖ ≤ U
  right : ‖X.right.u t‖ ≤ U

structure OuterSpeeds (X : System) (m : Masses) (U t : ℝ) : Prop where
  triple : ‖(X.cluster m).u t‖ ≤ U
  left : ‖X.left.u t‖ ≤ U
  right : ‖X.right.u t‖ ≤ U

variable {X : System} {m : Masses} {U t : ℝ}

lemma Speeds.outer (h : X.Speeds m U t) : X.OuterSpeeds m U t :=
  ⟨m.triple.center_norm h.first h.third,h.left,h.right⟩

lemma Speeds.messenger (h : X.Speeds m U t) :
    ‖X.momentum m t‖ ≤ m.triple.μ * (2*U) := by
  rw [momentum,norm_smul,Real.norm_of_nonneg m.triple.μ_pos.le,two_mul]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_of_le h.third h.first) m.triple.μ_pos.le

end System

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    (p : Fin 5 ≃ ι) {q u : ℝ → Config ι} {t d B U Q : ℝ}

theorem Guard.visit_speeds (h : Guard hm d B (q t) (u t)) (hu : SpeedCap M B U)
    (hi : (labeled q u p).Isolated (labelMasses M hm p) Q t) (hd : 2*d ≤ Q)
    (hc : (labeled q u p).Closest (labelMasses M hm p) t) :
    (labeled q u p).Speeds (labelMasses M hm p) U t := by
  have he : d ≤ Q/2 := by linarith
  have ha : d ≤ ‖q t (p 4)-q t (p 3)‖ :=
    (he.trans (half_le_self hi.positive.le)).trans (le_min_iff.mp hi.gap).1
  have h₃ : ‖u t (p 3)‖ ≤ U := by
    apply hu.single h
    intro i hn
    obtain ⟨a,rfl⟩ := p.surjective i
    fin_cases a
    · rw [norm_sub_rev]; exact he.trans (hi.between 0 0)
    · rw [norm_sub_rev]; exact he.trans (hi.between 1 0)
    · rw [norm_sub_rev]; exact he.trans (hi.between 2 0)
    · exact (hn rfl).elim
    · exact ha
  have h₄ : ‖u t (p 4)‖ ≤ U := by
    apply hu.single h
    intro i hn
    obtain ⟨a,rfl⟩ := p.surjective i
    rw [norm_sub_rev]
    fin_cases a
    · exact he.trans (hi.between 0 1)
    · exact he.trans (hi.between 1 1)
    · exact he.trans (hi.between 2 1)
    · exact ha
    · exact (hn rfl).elim
  rcases le_total d ‖q t (p 1)-q t (p 0)‖ with hr|hr
  · have hs (i : ι) := hu.single h i fun j hij => hr.trans
      (labeled_separation hm p hi hc i j hij)
    exact ⟨(labelMasses M hm p).pair.center_norm (hs _) (hs _),hs _,h₃,h₄⟩
  have hij := p.injective.ne (by decide : (0:Fin 5) ≠ 1)
  have hh := h.others_far hij hr (p.injective.ne (by decide : (0:Fin 5) ≠ 2))
    (p.injective.ne (by decide))
  refine ⟨hu.group h _ _ hij (by linarith [h.positive]),?_,h₃,h₄⟩
  change ‖u t (p 2)‖ ≤ U
  apply hu.single h
  intro i hn
  obtain ⟨a,rfl⟩ := p.surjective i
  fin_cases a
  · rw [norm_sub_rev]; exact hh.1
  · rw [norm_sub_rev]; exact hh.2
  · exact (hn rfl).elim
  · exact he.trans (hi.between 2 0)
  · exact he.trans (hi.between 2 1)

theorem Guard.outer_speeds (h : Guard hm d B (q t) (u t)) (hu : SpeedCap M B U)
    (hs : (labeled q u p).size (labelMasses M hm p) t ≤ 2)
    (hq : Q ≤ (labeled q u p).clearance₃ (labelMasses M hm p) t)
    (hQ : ∀ r, 4*(labelMasses M hm (reorder p r)).extent ≤ Q) (hd : 2*d ≤ Q) :
    (labeled q u p).OuterSpeeds (labelMasses M hm p) U t := by
  obtain ⟨r,hc,_⟩ := choose_closest hm p q u t
  have hi : (labeled q u (reorder p r)).Isolated (labelMasses M hm (reorder p r)) Q t :=
    ⟨by rwa [re_size],by rwa [re_gap],hQ r⟩
  have he := (h.visit_speeds (reorder p r) hu hi hd hc).outer
  exact ⟨by rw [← re_center hm p r]; exact he.triple,
    by rw [← re_left p r]; exact he.left,by rw [← re_right p r]; exact he.right⟩

end TruthMines.FiveBody
