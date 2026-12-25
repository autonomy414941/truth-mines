module

public import TruthMines.Results.PlanarSlicing.Dual

/-!
# A bounded obstacle from a Kantorovich pair

Normalize at a maximizer of the second potential. On the disk keep
the negative of that potential, capped by the squared diameter. Use
a buffer of height four outside, then set the obstacle to zero.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.PlanarSlicing

structure Obstacle where
  value : ℂ → ℝ
  nonneg : ∀ x, 0 ≤ value x
  bound : ∀ x, value x ≤ 4
  vanish : ∀ x, 4 ≤ ‖x‖ → value x = 0

def extend (p : Potentials Disk) (c : ℝ) (y : ℂ) : ℝ := by
  classical
  exact if hy : y ∈ closedBall (0:ℂ) 1 then min 4 (c - p.right ⟨y,hy⟩)
    else if 4 ≤ ‖y‖ then 0 else 4

lemma extend_disk (p : Potentials Disk) (c : ℝ) (y : Disk) :
    extend p c y = min 4 (c - p.right y) := by
  rw [extend, dite_eq_left y.property]

theorem obstacle_of_pair (p : Potentials Disk) :
    ∃ (c : ℝ) (b : Obstacle),
      (∀ x : Disk, ∀ y : ℂ, p.left x + c ≤ ‖(x:ℂ)-y‖^2 + b.value y) ∧
        ∀ x : Disk, b.value x ≤ c - p.right x := by
  have hn : (univ : Set Disk).Nonempty :=
    ⟨⟨0, by simp [mem_closedBall]⟩, mem_univ _⟩
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMaxOn hn p.right.continuous.continuousOn
  let c := p.right a
  have hb (x : Disk) : p.left x + c ≤ 4 :=
    (p.feasible x a).trans ((pow_le_pow_left₀ dist_nonneg (disk_diam x a) 2).trans (by norm_num))
  let b : Obstacle := {
    value := extend p c
    nonneg := fun y => by
      unfold extend
      split
      · exact le_min (by norm_num) (sub_nonneg.mpr (ha (mem_univ _)))
      · split <;> norm_num
    bound := fun y => by
      unfold extend
      split
      · exact min_le_left _ _
      · split <;> norm_num
    vanish := fun y hy => by
      have h : y ∉ closedBall (0:ℂ) 1 := by
        rw [mem_closedBall, dist_zero_right]
        linarith
      rw [extend, dite_eq_right h, ite_eq_left hy] }
  refine ⟨c,b,?_,fun x => (extend_disk p c x).le.trans (min_le_right _ _)⟩
  intro x y
  change _ ≤ _ + extend p c y
  unfold extend
  split
  next hy =>
    have H := p.feasible x ⟨y,hy⟩
    simp only [Subtype.dist_eq, dist_eq_norm, quadratic] at H
    rw [← sub_le_iff_le_add', le_min_iff]
    exact ⟨by linarith [hb x, sq_nonneg ‖(x:ℂ)-y‖], by linarith only [H]⟩
  next =>
    split
    next hy =>
      have hd : 3 ≤ ‖(x:ℂ)-y‖ := by
        linarith [norm_sub_norm_le y (x:ℂ), norm_sub_rev (x:ℂ) y, disk_bound x]
      nlinarith [hb x]
    next => linarith [hb x, sq_nonneg ‖(x:ℂ)-y‖]

end TruthMines.Results.PlanarSlicing
