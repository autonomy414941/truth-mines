module

public import TruthMines.Results.OddCycleCapacity.Fill
public import TruthMines.Results.OddCycleCapacity.Block

/-! The two root families, together with the exceptional all-zero word,
give a linear inequality between independence numbers. -/

@[expose] public noncomputable section

open scoped Classical
open Finset SimpleGraph
namespace TruthMines.Results.OddCycleCapacity

variable {k d : ℕ}

private theorem sub_one {x y : Fin (2*k+1)} (h : x.val + 1 = y.val) :
    (y - x).val = 1 := by
  rw [Fin.val_sub, show 2*k+1-x.val+y.val = 2*k+1+1 by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega)]

private def zeroMask (k d : ℕ) : Mask k d := fun _ => some 0

private theorem used_zero (k d : ℕ) : Mask.used (zeroMask k d) = d := by
  simp [Mask.used, zeroMask]

namespace Pattern

def mask (p : Pattern k d) : Mask k d :=
  fun i => if (p.val i).val = 0 then none else some (p.val i)

theorem used_mask (p : Pattern k d) : Mask.used p.mask = p.fixed := by
  unfold Mask.used fixed
  apply sum_congr rfl
  intro i _
  unfold mask
  split <;> simp_all

theorem Sep.apart {p q : Pattern k d} (h : p.Sep q) : Mask.apart p.mask q.mask := by
  obtain ⟨i, hp, hq, he⟩ := h
  refine ⟨i, p.val i, q.val i, ite_eq_right hp.ne', ite_eq_right hq.ne', cycleGraph_adj'.mpr ?_⟩
  exact he.symm.imp sub_one sub_one

private theorem Hit.apart {p : Pattern k d} (hk : 0 < k) (h : p.Hit) :
    Mask.apart p.mask (zeroMask k d) := by
  obtain ⟨i, h⟩ := h
  refine ⟨i, p.val i, 0, ite_eq_right (by omega), rfl, cycleGraph_adj'.mpr ?_⟩
  rcases h with h | h
  · exact Or.inl (sub_one (by simp [h]))
  · right
    rw [Fin.val_sub, Fin.val_zero, Nat.mod_eq_of_lt (by omega)]
    omega

end Pattern

namespace Block

abbrev base (A : Block k 1 d) : Family k d := Family.two fun b => A.table (b.val+1)

theorem mass_base (A : Block k 1 d) : A.base.mass = 1 := by
  rw [base, Family.mass_two, A.half _ (by unfold Valid; simp), A.half _ (by unfold Valid; simp)]
  norm_num

theorem cost_base {A : Block k 1 d} {C : ℝ} (h : A.Bound C) : A.base.cost ≤ 2*C := by
  rw [base, Family.cost_two, two_mul]
  exact add_le_add (h _ (by unfold Valid; simp)) (h _ (by unfold Valid; simp))

private theorem base_sep (A : Block k 1 d) :
    ∀ i j, i ≠ j → (A.base.pat i).Sep (A.base.pat j) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ hn
  by_cases hab : a = b
  · subst b
    exact A.within _ (by unfold Valid; omega) u v (by intro h; subst v; contradiction)
  · exact A.across _ _ (by unfold Valid; omega) (by unfold Valid; omega)
      (by unfold Next; omega) u v

private theorem base_hit (A : Block k 1 d) (i : A.base.I) : (A.base.pat i).Hit :=
  A.expose (i.1.val+1) (by unfold Valid; omega) (by unfold End; omega) i.2

private def masks (A : Block k 1 d) (i : Option A.base.I) : Mask k d :=
  i.elim (zeroMask k d) fun j => (A.base.pat j).mask

private theorem masks_apart (hk : 0 < k) (A : Block k 1 d) :
    ∀ i j, i ≠ j → Mask.apart (A.masks i) (A.masks j) := by
  rintro (_|i) (_|j) hn
  · contradiction
  · exact ((A.base_hit j).apart hk).symm
  · exact (A.base_hit i).apart hk
  · exact (A.base_sep i j (by intro h; subst j; contradiction)).apart

/-- Adding the exceptional word costs all d positions. Every ordinary pattern
leaves room for an optimal code on its own free slots, including the suffix. -/
theorem recurrence (hk : 0 < k) (A : Block k 1 d) (t : ℕ) :
    alpha k t + ∑ i, alpha k (d+t - (A.base.pat i).fixed) ≤ alpha k (d+t) := by
  have h := Mask.pack (fun i => Mask.extend (A.masks i) t)
    (fun i j hn => Mask.apart_extend (A.masks_apart hk i j hn) t)
  simpa only [Fintype.sum_option, Mask.used_extend, masks, Option.elim_none, Option.elim_some,
    used_zero, Pattern.used_mask, Nat.add_sub_cancel_left] using h

end Block
end TruthMines.Results.OddCycleCapacity
