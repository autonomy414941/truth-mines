module

public import TruthMines.Results.AffineTriples.Residues
public import TruthMines.Results.AffineTriples.Chain

/-! # The exact cost of missing endpoint pairs -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

noncomputable section

def defect (X : ISet) : ℝ := wt X ^ 2 - 3 * hits X X X 0

def budget (W Z : ℝ) : ℝ := W^2 - (max (W-Z) 0)^2

/-- Error after assigning half the endpoint set's deficit to this shift. -/
def extra (X Y : ISet) (d : ℤ) : ℝ :=
  3 * hits X Y X d - budget (wt X) (wt Y) - defect X / 2

def missing (X : ISet) : ℝ :=
  pair (bins X 1) (bins X 1) - hits X X X 0

theorem budget_big {W Z : ℝ} (h : W ≤ Z) : budget W Z = W^2 := by
  simp [budget, max_eq_right (sub_nonpos.mpr h)]

theorem budget_small {W Z : ℝ} (h : Z ≤ W) : budget W Z = 2*W*Z-Z^2 := by
  rw [budget, max_eq_left (sub_nonneg.mpr h)]
  ring

theorem budget_mono {W Z Z' : ℝ} (h : Z ≤ Z') : budget W Z ≤ budget W Z' := by
  unfold budget
  exact sub_le_sub_left (pow_le_pow_left₀ (le_max_right _ _) (max_le_max
    (sub_le_sub_left h W) le_rfl) _) (W^2)

theorem budget_add (W Z : ℝ) : budget W Z + budget Z W = 2*W*Z := by
  rcases le_total W Z with h | h
  · rw [budget_big h, budget_small h]; ring
  · rw [budget_big h, budget_small h]; ring

theorem unshifted_cap (X Y Z : ISet) {s : ℤ} (hs : Turn s) :
    hits X Y Z 0 ≤ pair (bins X s) (bins Z s) := by
  rw [equal_thirds X Y Z hs]
  exact add_le_add (add_le_add (cap_ends _ _ _ _) (cap_ends _ _ _ _)) (cap_ends _ _ _ _)

theorem shifted_cap (X Y Z : ISet) {s d : ℤ} (hs : Turn s) (hd : d%3 = s) :
    hits X Y Z d ≤ cyc (bins X s) (bins Z s) := by
  rw [shifted_thirds X Y Z hs hd]
  exact add_le_add (add_le_add (cap_ends _ _ _ _) (cap_ends _ _ _ _)) (cap_ends _ _ _ _)

@[simp] theorem bins0 (X : ISet) (s : ℤ) : bins X s 0 = wt (slice X 3 0) := rfl
@[simp] theorem bins1 (X : ISet) (s : ℤ) : bins X s 1 = wt (slice X 3 s) := rfl
@[simp] theorem bins2 (X : ISet) (s : ℤ) : bins X s 2 = wt (slice X 3 (3-s)) := rfl

theorem shifted_area (X Y Z : ISet) {s d : ℤ} (hs : Turn s) (hd : d%3 = s) :
    3 * hits X Y Z d ≤ wrap (bins X s) (bins Z s) (wt Y) + 9/4 := by
  rw [shifted_thirds X Y Z hs hd]
  have H := add_le_add (add_le_add
    (discrete (slice X 3 0) Y (slice Z 3 s) d)
    (discrete (slice X 3 s) Y (slice Z 3 (3-s)) d))
    (discrete (slice X 3 (3-s)) Y (slice Z 3 0) d)
  simp only [wrap, bins0, bins1, bins2]
  linarith only [H]

theorem missing_nonneg (X : ISet) : 0 ≤ missing X :=
  sub_nonneg.mpr (unshifted_cap X X X (Or.inl rfl))

theorem missing_eq (X : ISet) {s : ℤ} (hs : Turn s) :
    missing X = pair (bins X s) (bins X s) - hits X X X 0 := by
  rcases hs with rfl | rfl
  · rfl
  change pair (bins X 1) (bins X 1) - _ = _
  unfold pair
  congr 1
  let a := bins X 1
  change a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = a 0 * a 0 + a 2 * a 2 + a 1 * a 1
  ring

theorem trit_balance (u : Tri) :
    pair u u + 2 * cyc u u = tot u ^ 2 := by unfold pair cyc tot; ring

theorem trit_sq (u : Tri) : tot u ^ 2 ≤ 3 * pair u u := by
  unfold pair tot
  nlinarith only [sq_nonneg (u 0-u 1), sq_nonneg (u 1-u 2), sq_nonneg (u 2-u 0)]

/-- The diagonal and the two directions of rotation exhaust all endpoint pairs.
In particular the full cost is automatically paid if the middle is at least as large. -/
theorem extra_direct (X Y : ISet) {d : ℤ} (hd : d%3 ≠ 0) :
    extra X Y d ≤ (max (wt X - wt Y) 0)^2 - 3*missing X/2 := by
  have hs := turn_mod hd
  have h := trit_balance (bins X (d%3))
  rw [bins_tot X hs] at h
  rw [extra, budget, defect, missing_eq X hs]
  linarith only [h, shifted_cap X Y X hs rfl (d := d)]

theorem extra_up {X Y : ISet} {d : ℤ} (hd : d%3 ≠ 0) (h : wt X ≤ wt Y) :
    extra X Y d ≤ -3*missing X/2 := by
  have H := extra_direct X Y hd
  rw [max_eq_right (sub_nonpos.mpr h)] at H
  linarith only [H]

end

end TruthMines.Results.AffineTriples
