module

public import TruthMines.Results.FiveBody.VisitForces
public import TruthMines.Results.FiveBody.JacobiRules

/-!
# Kinetic estimates for an isolated triple

Ordering the particles by an arbitrary closest pair in the isolated
triple makes this a closest pair in the entire system.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    {r E : ℝ}

include hm in
lemma potential_separated {q : Config ι} (hs : Separated r q) (hr : 0 < r) :
    -(∑ i, M i)^2 / 2 ≤ potential M q * r := by
  rw [potential,div_mul_eq_mul_div,neg_div,← neg_le_neg_iff,neg_neg,← neg_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [sq,Finset.sum_mul,Finset.sum_mul,← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp [newton,mul_self_nonneg]
  · have hh := hs i j hij
    rw [newton,mul_neg,neg_mul,neg_neg,← mul_div_assoc,mul_one,div_mul_eq_mul_div,
      div_le_iff₀ (hr.trans_le hh)]
    exact mul_le_mul_of_nonneg_left hh (mul_pos (hm i) (hm j)).le

include hm in
lemma kinetic_separated {q u : Config ι} {Y : ℝ} (hs : Separated r q) (hr : 0 < r)
    (hy : r ≤ Y) (he : |totalEnergy M q u| ≤ E) :
    kinetic M u * r ≤ E*Y + (∑ i, M i)^2/2 := by
  have hh := mul_le_mul_of_nonneg_right (abs_le.mp he).2 hr.le
  unfold totalEnergy at hh
  linarith only [hh,potential_separated hm hs hr,
    mul_le_mul_of_nonneg_left hy ((abs_nonneg _).trans he)]

variable (p : Fin 5 ≃ ι) {q u : ℝ → Config ι} {t d : ℝ}

omit [Fintype ι] in
lemma labeled_separation
    (hi : (labeled q u p).Isolated (labelMasses M hm p) d t)
    (hc : (labeled q u p).Closest (labelMasses M hm p) t) :
    Separated ‖(labeled q u p).x.q t‖ (q t) := by
  let X := labeled q u p
  let m := labelMasses M hm p
  let r := ‖X.x.q t‖
  have hr : r ≤ d/2 := by
    linarith only [(System.extent_bound hi.size).1,hi.large,m.extent_pos]
  have h₀₁ : r ≤ ‖q t (p 1)-q t (p 0)‖ := le_rfl
  have h₀₂ : r ≤ ‖q t (p 2)-q t (p 0)‖ := (System.closest_iff.mp hc).1
  have h₁₂ : r ≤ ‖q t (p 2)-q t (p 1)‖ := (System.closest_iff.mp hc).2
  have h₀₃ : r ≤ ‖q t (p 3)-q t (p 0)‖ := hr.trans (hi.between 0 0)
  have h₀₄ : r ≤ ‖q t (p 4)-q t (p 0)‖ := hr.trans (hi.between 0 1)
  have h₁₃ : r ≤ ‖q t (p 3)-q t (p 1)‖ := hr.trans (hi.between 1 0)
  have h₁₄ : r ≤ ‖q t (p 4)-q t (p 1)‖ := hr.trans (hi.between 1 1)
  have h₂₃ : r ≤ ‖q t (p 3)-q t (p 2)‖ := hr.trans (hi.between 2 0)
  have h₂₄ : r ≤ ‖q t (p 4)-q t (p 2)‖ := hr.trans (hi.between 2 1)
  have h₃₄ : r ≤ ‖q t (p 4)-q t (p 3)‖ :=
    (hr.trans (half_le_self hi.positive.le)).trans (le_min_iff.mp hi.gap).1
  intro i j hij
  obtain ⟨a,rfl⟩ := p.surjective i
  obtain ⟨b,rfl⟩ := p.surjective j
  have hab := mt (congrArg p) hij
  change r ≤ _
  fin_cases a <;> fin_cases b <;>
    first | exact (hab rfl).elim | assumption | rwa [norm_sub_rev (q t _)]

end TruthMines.FiveBody
