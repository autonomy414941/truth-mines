module

public import TruthMines.Results.FiveBody.ForceBounds
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Newtonian force on configuration space

The zero term at equal labels is part of the ordered-pair sum. The
force is measurable everywhere, with uniform local bounds on separated
configurations.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

abbrev Config (ι : Type*) := ι → Space

variable {ι : Type*} [Fintype ι]

def force (m : ι → ℝ) (q : Config ι) : Config ι := fun i => field m q (q i)

def Separated (d : ℝ) (q : Config ι) := ∀ i j, i ≠ j → d ≤ ‖q j-q i‖

lemma measurable_grav : Measurable grav := by
  unfold grav
  fun_prop

lemma measurable_force (m : ι → ℝ) : Measurable (force m) := by
  apply Measurable.of_eval
  intro i
  apply Finset.measurable_fun_sum
  intro j _
  have he : Measurable (fun c : Config ι => c j - c i) := by fun_prop
  exact (measurable_const (a := m j)).smul (measurable_grav.comp he)

variable {m : ι → ℝ} {d : ℝ} {q w : Config ι}

lemma force_bound (hm : ∀ i, 0 < m i) (hd : 0 < d) (hs : Separated d q) :
    ‖force m q‖ ≤ (∑ i, m i)/d^2 := by
  have hh : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => (hm i).le
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  unfold force field
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases he : i = j
  · subst j
    simp only [sub_self,grav,smul_zero,norm_zero]
    exact div_nonneg (hm i).le (sq_nonneg _)
  · exact source_bound (hm j).le hd (hs i j he)

lemma separation_change (q w : Config ι) (i j : ι) :
    ‖(w j-w i)-(q j-q i)‖ ≤ 2*‖w-q‖ := by
  rw [show (w j-w i)-(q j-q i) = (w-q) j - (w-q) i by simp only [Pi.sub_apply]; abel,
    two_mul]
  exact norm_sub_le_of_le (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)

lemma force_variation (hm : ∀ i, 0 < m i) (hd : 0 < d) (hs : Separated d q)
    (hw : ‖w-q‖ ≤ d/4) : ‖force m w - force m q‖ ≤
      ((∑ i, m i)*(44/d^3))*‖w-q‖ := by
  have hh : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => (hm i).le
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Pi.sub_apply,force,field,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (hm j)]
  apply mul_le_mul_of_nonneg_left _ (hm j).le
  by_cases he : i = j
  · subst j
    simp only [sub_self,norm_zero]
    positivity
  have h₁ := hs i j he
  have h₂ := separation_change q w i j
  have h₃ := grav_variation (norm_pos_iff.mp (hd.trans_le h₁))
    (show ‖(w j-w i)-(q j-q i)‖ ≤ ‖q j-q i‖/2 by linarith)
  rw [add_sub_cancel] at h₃
  refine h₃.trans ?_
  rw [show 44/d^3*‖w-q‖ = 22*(2*‖w-q‖)/d^3 by ring]
  gcongr

end TruthMines.FiveBody
