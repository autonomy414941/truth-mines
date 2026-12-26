module

public import TruthMines.Results.FiniteSums.Cover

/-!
# Composition of the coupling bound and point probabilities
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FiniteSums

open Finset Function Real
open scoped Classical

namespace Law

variable {A B C G : Type} [AddCommGroup G]

theorem cover_unit : Cover (unit : Law G) unit := by
  intro h u v hu
  simpa [D] using hu 0 (by simp [unit]) 0 (by simp [unit])

theorem Cover.plus {p q r s : Law G} (hp : Cover p r) (hq : Cover q s) :
    Cover (p.plus q) (r.plus s) := by
  intro h u v hu
  rw [E_plus, E_plus]
  let g := fun t ↦ q.D (fun b c ↦ h (t + (b-c)))
  have he : (p.plus q).D (fun x y ↦ h (x-y)) = p.D (fun x y ↦ g (x-y)) := by
    simp only [D,E_plus,g]
    apply p.congr
    intro x _
    rw [commute q p]
    exact p.congr fun y _ ↦ q.congr fun b _ ↦ q.congr fun c _ ↦ by
      rw [show x+b-(y+c) = x-y+(b-c) by abel]
  rw [he]
  apply hp g (fun x ↦ s.E fun b ↦ u (x+b)) (fun y ↦ s.E fun c ↦ v (y+c))
  intro x hx y hy
  exact hq (fun t ↦ h (x-y+t)) (fun b ↦ u (x+b)) (fun c ↦ v (y+c)) (by
    intro b hb c hc
    rw [show x-y+(b-c) = x+b-(y+c) by abel]
    exact hu _ (r.mem_plus s hx hb) _ (r.mem_plus s hy hc))

def diff (p : Law G) := combine p p (· - ·)

theorem diff_p (p : Law G) (t : G) : p.diff.p t = p.E fun y ↦ p.p (t+y) := by
  rw [← mul_one (p.diff.p t), ← test, diff, E_combine, commute]
  simp only [sub_eq_iff_eq_add, test, mul_one]

/-- Every difference atom is bounded by the overlap at that shift
of the two identical marginals. -/
theorem Cover.point {p q : Law G} (hc : p.Cover q) (t : G) :
    p.diff.p t ≤ ∑ x ∈ q.s, min (q.p x) (q.p (x-t)) := by
  let u := fun x ↦ if q.p x ≤ q.p (x-t) then (1:ℝ) else 0
  let v := fun y ↦ if q.p (t+y) ≤ q.p y then (0:ℝ) else 1
  have hh : p.diff.p t ≤ q.E u + q.E v := by
    rw [← mul_one (p.diff.p t), ← test, diff, E_combine]
    refine hc (fun z ↦ if z = t then 1 else 0) u v ?_
    intro x _ y _
    unfold u v
    by_cases h : x-y = t
    · subst t
      simp only [sub_add_cancel, sub_sub_cancel,ite_true]
      split <;> norm_num
    · rw [ite_eq_right h]
      split <;> split <;> norm_num
  have hv : q.E v ≤ ∑ x ∈ q.s, q.p (x-t) * v (x-t) := by
    rw [E, ← sum_image (f := fun z ↦ q.p z * v z)
      (show Injective (fun x ↦ x-t) from sub_left_injective).injOn]
    let B := q.s.image (fun x ↦ x-t)
    have hz : (∑ y ∈ q.s, q.p y * v y) = ∑ y ∈ q.s ∩ B, q.p y * v y := by
      refine (sum_subset inter_subset_left ?_).symm
      intro y hy hn
      have ht : t+y ∉ q.s := fun h ↦ hn (mem_inter.mpr ⟨hy,mem_image.mpr
        ⟨t+y,h,by abel⟩⟩)
      simp [v,q.outside ht,q.nn y]
    rw [hz]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦
      mul_nonneg (q.nn _) (ite_nonneg le_rfl zero_le_one)
  refine hh.trans ((add_le_add le_rfl hv).trans_eq ?_)
  rw [E, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  unfold u v
  rw [show t + (x-t) = x by abel]
  by_cases h : q.p x ≤ q.p (x-t) <;> simp [h,min_def]

end Law

end TruthMines.Results.FiniteSums
