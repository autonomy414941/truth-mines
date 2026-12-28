module

public import TruthMines.Results.FiveBody.ExteriorLimits

/-!
# Uniform free-center and invariant windows for every hierarchy
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

def centerRadius (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E : ℝ) :=
  (E*((∑ i, M i)*E) + (∑ i, M i)*E)/(labelMasses M hm p).total

def CenterCap (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E F : ℝ) :=
  E ≤ F ∧ centerRadius hm p E ≤ F ∧
  E + (labelMasses M hm p).total * centerRadius hm p E ^ 2 ≤ F

lemma center_cap_eventually (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (E : ℝ) :
    ∀ᶠ F in atTop, CenterCap hm p E F :=
  (eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _))

structure Common (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (a : FullPhase ι) (F : ℝ) : Prop where
  energy : |totalEnergy M a.1 a.2| ≤ F
  center : ∀ h e, ‖(jacobi hm p h e a).1‖ ≤ F
  spin : ∀ h e, ‖totalSpin M a.1 a.2 -
    spinTerm (labelMasses M hm p).total (jacobi hm p h e a).1‖ ≤ F

lemma moment_norm (hm : ∀ i, 0 < M i) {z : Config ι} (hz : ‖z‖ ≤ E) :
    ‖moment M z‖ ≤ (∑ i, M i)*E := by
  rw [moment,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul,Real.norm_of_nonneg (hm i).le]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm z i).trans hz) (hm i).le

lemma center_bound (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (h : Grouping) (e : Arrangement)
    (hz : Box M E (q 0,u 0)) (hr : Regular M q u (Icc 0 T)) (ht : t ∈ Icc 0 T) (he : T ≤ E) :
    ‖(jacobi hm p h e (q t,u t)).1‖ ≤ centerRadius hm p E := by
  have ht' := ht.2.trans he
  have he' := ht.1.trans ht'
  have hu := moment_norm hm (norm_prod_le_iff.mp hz.size).2
  have hq := moment_norm hm (norm_prod_le_iff.mp hz.size).1
  obtain ⟨hp,hv⟩ := center_coordinates hm p h e (q t,u t)
  let m := labelMasses M hm p
  let z := (jacobi hm p h e (q t,u t)).1
  have hm₀ : ‖m.total • z.2‖ ≤ (∑ i, M i)*E :=
    by rw [show m.total • z.2 = moment M (u t) from hv.symm,hr.conserve_momentum ht]; exact hu
  have hm₁ : ‖m.total • z.1‖ ≤ E*((∑ i, M i)*E) + (∑ i, M i)*E := by
    rw [show m.total • z.1 = moment M (q t) from hp.symm,hr.center_position ht]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact add_le_add (mul_le_mul ht' hu (norm_nonneg _) he') hq
  rw [norm_smul,Real.norm_of_nonneg m.total_pos.le] at hm₀ hm₁
  apply norm_prod_le_iff.mpr
  rw [centerRadius,le_div_iff₀' m.total_pos,le_div_iff₀' m.total_pos]
  exact ⟨hm₁,hm₀.trans (le_add_of_nonneg_left
    (mul_nonneg he' ((norm_nonneg _).trans hu)))⟩

lemma common (hc : CenterCap hm p E F)
    (hz : Box M E (q 0,u 0)) (hr : Regular M q u (Icc 0 T)) (ht : t ∈ Icc 0 T) (he : T ≤ E) :
    Common hm p (q t,u t) F := by
  have hh (h e) := center_bound hm p h e hz hr ht he
  refine ⟨?_,fun h e => (hh h e).trans hc.2.1,fun h e => ?_⟩
  · rw [hr.conserve_energy ht]
    exact hz.energy.trans hc.1
  · let m := labelMasses M hm p
    have hu := norm_prod_le_iff.mp (hh h e)
    refine (norm_sub_le _ _).trans (le_trans ?_ hc.2.2)
    rw [hr.conserve_spin ht,spinTerm,norm_smul,Real.norm_of_nonneg m.total_pos.le,sq]
    exact add_le_add hz.angular (mul_le_mul_of_nonneg_left ((norm_spin_le _ _).trans
      (mul_le_mul hu.1 hu.2 (norm_nonneg _) ((norm_nonneg _).trans hu.1))) m.total_pos.le)

end PhaseChange
end TruthMines.FiveBody
