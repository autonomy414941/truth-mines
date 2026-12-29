module

public import TruthMines.Results.FiveBody.Reorder

/-!
# Invariance of a visit, its size derivative and spin under reordering
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (r : Fin 3 ≃ Fin 3) (q u : ℝ → Config ι) (t : ℝ)

lemma re_size :
    (labeled q u (reorder p r)).size (labelMasses M hm (reorder p r)) =
      (labeled q u p).size (labelMasses M hm p) := by
  funext s
  rw [System.size,System.size,System.size_identity,System.size_identity,re_center]
  simp only [inertia,re_mass,re_positions]
  exact congrArg Real.sqrt (r.sum_comp (fun j => (labelMasses M hm p).internal j *
    ‖(labeled q u p).internal s j - ((labeled q u p).cluster (labelMasses M hm p)).q s‖^2))

lemma re_gap :
    (labeled q u (reorder p r)).clearance₃ (labelMasses M hm (reorder p r)) =
      (labeled q u p).clearance₃ (labelMasses M hm p) := by
  funext s
  rw [System.clearance₃,System.clearance₃,System.out,System.out,re_left,re_right,re_center]

lemma re_rotation :
    (labeled q u (reorder p r)).rotation (labelMasses M hm (reorder p r)) =
      (labeled q u p).rotation (labelMasses M hm p) := by
  funext s
  rw [System.rotation_identity,System.rotation_identity,re_center,
    cluster_rotation,cluster_rotation]
  simp only [re_mass,re_positions,re_velocities]
  exact r.sum_comp (fun j => (labelMasses M hm p).internal j • spin
    ((labeled q u p).internal s j - ((labeled q u p).cluster (labelMasses M hm p)).q s)
    ((labeled q u p).internalVelocity s j))

lemma re_rate [Fintype ι] {I : Set ℝ} (h : Regular M q u I) (ht : t ∈ I) :
    (labeled q u (reorder p r)).rate (labelMasses M hm (reorder p r)) t =
      (labeled q u p).rate (labelMasses M hm p) t := by
  have he := (h.newton hm (reorder p r) ht).size_deriv (h.binary_ne (reorder p r) ht)
  rw [re_size] at he
  exact he.unique ((h.newton hm p ht).size_deriv (h.binary_ne p ht))

lemma re_closest_iff :
    (labeled q u (reorder p r)).Closest (labelMasses M hm (reorder p r)) t ↔
      let x := (labeled q u p).internal t
      ‖x (r 1)-x (r 0)‖ ≤ ‖x (r 2)-x (r 0)‖ ∧
        ‖x (r 1)-x (r 0)‖ ≤ ‖x (r 2)-x (r 1)‖ := by
  rw [System.closest_iff]
  dsimp only
  simp only [← re_positions]
  rfl

def canonical (r : Fin 3 ≃ Fin 3) : Prop :=
  r = Equiv.refl _ ∨ r = Equiv.swap 1 2 ∨ r = Equiv.swap 0 2

theorem choose_closest :
    ∃ r : Fin 3 ≃ Fin 3, (labeled q u (reorder p r)).Closest (labelMasses M hm (reorder p r)) t ∧
      ((labeled q u p).Closest (labelMasses M hm p) t → reorder p r = p) ∧ canonical r := by
  let x := (labeled q u p).internal t
  have hid : reorder p (Equiv.refl _) = p := by
    ext i
    fin_cases i <;> rfl
  by_cases h : (labeled q u p).Closest (labelMasses M hm p) t
  · exact ⟨Equiv.refl _,by rw [hid]; exact h,fun _ => hid,Or.inl rfl⟩
  have he : ¬ (‖x 1-x 0‖ ≤ ‖x 2-x 0‖ ∧ ‖x 1-x 0‖ ≤ ‖x 2-x 1‖) :=
    mt System.closest_iff.mpr h
  rcases le_total ‖x 2-x 0‖ ‖x 2-x 1‖ with hl|hr
  · refine ⟨Equiv.swap 1 2,(re_closest_iff hm p _ q u t).mpr ?_,fun hh => (h hh).elim,
      Or.inr (Or.inl rfl)⟩
    change ‖x 2-x 0‖ ≤ ‖x 1-x 0‖ ∧ ‖x 2-x 0‖ ≤ ‖x 1-x 2‖
    rw [norm_sub_rev (x 1) (x 2)]
    exact ⟨le_of_not_gt fun hu => he ⟨hu.le,hu.le.trans hl⟩,hl⟩
  · refine ⟨Equiv.swap 0 2,(re_closest_iff hm p _ q u t).mpr ?_,fun hh => (h hh).elim,
      Or.inr (Or.inr rfl)⟩
    change ‖x 1-x 2‖ ≤ ‖x 0-x 2‖ ∧ ‖x 1-x 2‖ ≤ ‖x 0-x 1‖
    rw [norm_sub_rev (x 1),norm_sub_rev (x 0) (x 2),norm_sub_rev (x 0) (x 1)]
    exact ⟨hr,le_of_not_gt fun hu => he ⟨hu.le.trans hr,hu.le⟩⟩

end TruthMines.FiveBody
