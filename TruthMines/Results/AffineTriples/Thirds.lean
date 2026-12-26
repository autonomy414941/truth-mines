module

public import TruthMines.Results.AffineTriples.PaidTriple

/-! # Exact decomposition into six shifted counts -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

abbrev third (X : ISet) (r : ℤ) := lowerSet X 3 r

theorem third_weight (X : ISet) (r : ℤ) : wt (third X r) = wt (slice X 3 r) :=
  wt_lower X (by decide : (3:ℤ) ≠ 0) r

theorem third_total (X : ISet) : wt X = wt (third X 0) + wt (third X 1) + wt (third X 2) := by
  rw [third_weight, third_weight, third_weight]
  exact (bins_tot X (s := 1) (Or.inl rfl)).symm

theorem third_count (X : ISet) (i j : ℤ) :
    hits (slice X 3 i) (slice X 3 j) (slice X 3 i) 0 =
      hits (third X i) (third X j) (third X i) (j-i) := by
  have h := hits_lift (third X i) (third X j) (third X i)
    (by decide : (3:ℤ) ≠ 0) (i := i) (j := j) (l := i) (d := 0) (e := j-i) (by ring)
  unfold third at *
  rwa [lift_lower,lift_lower] at h

private theorem row_eq (X : ISet) (i : ℤ) :
    hits (slice X 3 i) X (slice X 3 i) 0 =
      hits (third X i) (third X 0) (third X i) (0-i) +
      hits (third X i) (third X 1) (third X i) (1-i) +
      hits (third X i) (third X 2) (third X i) (2-i) := by
  rw [third_middle _ _ _ _ (s := 1) (Or.inl rfl)]
  change hits _ _ _ _ + hits _ _ _ _ + hits _ (slice X 3 2) _ _ = _
  rw [third_count, third_count, third_count]

private theorem pair_eq (X Y : ISet) (d e : ℤ) :
    extra X Y d + extra Y X e =
      3 * hits X Y X d + 3 * hits Y X Y e - 2*wt X*wt Y - (defect X+defect Y)/2 := by
  unfold extra
  linarith only [budget_add (wt X) (wt Y)]

set_option maxHeartbeats 600000 in
private theorem resolve_three (X A B C : ISet)
    (hw : wt X = wt A + wt B + wt C)
    (hh : hits X X X 0 =
      hits A A A 0 + hits A B A 1 + hits A C A 2 +
      (hits B A B (-1) + hits B B B 0 + hits B C B 1) +
      (hits C A C (-2) + hits C B C (-1) + hits C C C 0)) :
    -defect X =
      (extra A B 1 + extra B A (-1)) + (extra A C 2 + extra C A (-2)) +
      (extra B C 1 + extra C B (-1)) := by
  rw [pair_eq,pair_eq,pair_eq]
  unfold defect
  rw [hw,hh]
  ring

theorem defect_thirds (X : ISet) :
    let A := third X 0
    let B := third X 1
    let C := third X 2;
    -defect X =
      (extra A B 1 + extra B A (-1)) + (extra A C 2 + extra C A (-2)) +
      (extra B C 1 + extra C B (-1)) := by
  apply resolve_three X _ _ _ (third_total X)
  rw [equal_thirds X X X (s := 1) (Or.inl rfl),row_eq,row_eq,row_eq]
  rfl

theorem third_descent (X : ISet) (i : ℤ) (hx : 1 < X.card) (h : wt X ≤ wt (third X i)) :
    (third X i).card = X.card ∧ diam (third X i) < diam X ∧ defect X = defect (third X i) ∧ (GoodD (third X i) → GoodD X) := by
  have e : liftSet (third X i) 3 i = X := by
    rw [third,lift_lower]
    apply eq_of_subset_of_card_le (filter_subset _ _)
    rw [third_weight] at h
    exact Nat.cast_le (α := ℝ) |>.mp h
  have hc := card_lift (third X i) (by decide : (3:ℤ) ≠ 0) i
  rw [e] at hc
  have hh := diam_lift (third X i) (by decide : (2:ℤ) ≤ 3) i (hc ▸ hx)
  rw [e] at hh
  have hd := defect_lift (third X i) (by decide : (3:ℤ) ≠ 0) i
  rw [e] at hd
  refine ⟨hc.symm,hh,hd,fun H => ?_⟩
  have G := goodD_lift _ (by decide : (3:ℤ) ≠ 0) i H
  rwa [e] at G

end TruthMines.Results.AffineTriples
