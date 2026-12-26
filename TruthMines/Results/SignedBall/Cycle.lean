module

public import TruthMines.Results.SignedBall.Lift
public import TruthMines.Results.SignedBall.Marginals
public import TruthMines.Results.AmpleObstruction.Forcing
import Mathlib.Tactic.Linarith

/-!
# A fractional contradiction

Follow the same fourteen checked clauses as for the integral
obstruction. An implication on candidates gives an inequality of
probabilities. The return with the opposite bit forces probability at
least one half. Three arms cannot all pay this cost at the root.
-/

@[expose] public section

namespace TruthMines.Results.SignedBall

open Finset AmpleObstruction

variable {c : Pair Site → ℝ}

private noncomputable def marginal (c : Pair Site → ℝ) (a : Arm)
    (s : Word) (i : Point) (b : Bool) : ℝ := bit c (lift a (word s)) (a,i) b

private theorem clause_bound (h : Cover (family large) (family small) c) (a : Arm)
    (s : Word) (i : Point) (b : Bool) (j : Point) (d : Bool)
    (ok : clause s i b j d = true) :
    marginal c a s i b ≤ marginal c a s j d := by
  apply h.implies large_ample small_ample
  intro y hc hm hi
  let x := rowAt y a
  have hv : possible s (pack x) = true :=
    (possible_iff _ _).mpr (by simpa only [word_pack] using projected hc hm)
  change x i = b at hi
  change x j = d
  simpa [hv, hi] using allWords_spec ok (pack x)

private theorem edge_eq (h : Cover (family large) (family small) c) (a : Arm)
    (s t : Word) (i : Point) (b : Bool)
    (hs : Gap secondClassᶜ firstClass (word s)) (ht : Gap secondClassᶜ firstClass (word t))
    (ok : adjacent s t i = true) :
    marginal c a s i b = marginal c a t i (!b) := by
  obtain ⟨hn, hw⟩ := (Bool.and_eq_true _ _).mp ok
  have eq (j : Point) (hj : j ≠ i) : word s j = word t j := by
    have hj' : index j ≠ index i := fun e => hj (index_inj e)
    simpa [word, hj'] using List.all_eq_true.mp hw (index j) (List.mem_range.mpr (index_lt j))
  apply h.cross large_ample small_ample (lift_gap a hs) (lift_gap a ht)
  · change rowAt (lift a _) a i ≠ rowAt (lift a _) a i
    simpa using hn
  rintro ⟨k,j⟩ hj
  by_cases hk : k = a
  · subst k
    change rowAt (lift a _) a j = rowAt (lift a _) a j
    rw [lift_at, lift_at]
    exact eq j fun e => hj (by rw [e])
  rw [lift_other _ hk, lift_other _ hk]

set_option maxHeartbeats 2400000 in
theorem half (h : Cover (family large) (family small) c) (a : Arm) :
    1 ≤ 2 * bit c root (a,none) false := by
  have g7 := gap_of_witness 7 0 (by decide +kernel)
  have g71 := gap_of_witness 71 0 (by decide +kernel)
  have g67 := gap_of_witness 67 0 (by decide +kernel)
  have g83 := gap_of_witness 83 40 (by decide +kernel)
  have g81 := gap_of_witness 81 0 (by decide +kernel)
  have g113 := gap_of_witness 113 8 (by decide +kernel)
  have g112 := gap_of_witness 112 96 (by decide +kernel)
  have g120 := gap_of_witness 120 8 (by decide +kernel)
  have g56 := gap_of_witness 56 40 (by decide +kernel)
  have g60 := gap_of_witness 60 72 (by decide +kernel)
  have g44 := gap_of_witness 44 8 (by decide +kernel)
  have g46 := gap_of_witness 46 66 (by decide +kernel)
  have g14 := gap_of_witness 14 8 (by decide +kernel)
  have g15 := gap_of_witness 15 0 (by decide +kernel)
  have chain : marginal c a 7 none true ≤ marginal c a 7 none false := by
    calc
      _ ≤ _ := clause_bound h a 7 none true (some (true, 2)) false (by decide +kernel)
      _ = _ := edge_eq h a 7 71 (some (true, 2)) false g7 g71 (by decide +kernel)
      _ ≤ _ := clause_bound h a 71 (some (true, 2)) true (some (false, 2)) false (by decide +kernel)
      _ = _ := edge_eq h a 71 67 (some (false, 2)) false g71 g67 (by decide +kernel)
      _ ≤ _ := clause_bound h a 67 (some (false, 2)) true (some (true, 0)) false (by decide +kernel)
      _ = _ := edge_eq h a 67 83 (some (true, 0)) false g67 g83 (by decide +kernel)
      _ ≤ _ := clause_bound h a 83 (some (true, 0)) true (some (false, 1)) false (by decide +kernel)
      _ = _ := edge_eq h a 83 81 (some (false, 1)) false g83 g81 (by decide +kernel)
      _ ≤ _ := clause_bound h a 81 (some (false, 1)) true (some (true, 1)) true (by decide +kernel)
      _ = _ := edge_eq h a 81 113 (some (true, 1)) true g81 g113 (by decide +kernel)
      _ ≤ _ := clause_bound h a 113 (some (true, 1)) false (some (false, 0)) false (by decide +kernel)
      _ = _ := edge_eq h a 113 112 (some (false, 0)) false g113 g112 (by decide +kernel)
      _ ≤ _ := clause_bound h a 112 (some (false, 0)) true none true (by decide +kernel)
      _ = _ := edge_eq h a 112 120 none true g112 g120 (by decide +kernel)
      _ ≤ _ := clause_bound h a 120 none false (some (true, 2)) true (by decide +kernel)
      _ = _ := edge_eq h a 120 56 (some (true, 2)) true g120 g56 (by decide +kernel)
      _ ≤ _ := clause_bound h a 56 (some (true, 2)) false (some (false, 2)) false (by decide +kernel)
      _ = _ := edge_eq h a 56 60 (some (false, 2)) false g56 g60 (by decide +kernel)
      _ ≤ _ := clause_bound h a 60 (some (false, 2)) true (some (true, 0)) false (by decide +kernel)
      _ = _ := edge_eq h a 60 44 (some (true, 0)) false g60 g44 (by decide +kernel)
      _ ≤ _ := clause_bound h a 44 (some (true, 0)) true (some (false, 1)) false (by decide +kernel)
      _ = _ := edge_eq h a 44 46 (some (false, 1)) false g44 g46 (by decide +kernel)
      _ ≤ _ := clause_bound h a 46 (some (false, 1)) true (some (true, 1)) false (by decide +kernel)
      _ = _ := edge_eq h a 46 14 (some (true, 1)) false g46 g14 (by decide +kernel)
      _ ≤ _ := clause_bound h a 14 (some (true, 1)) true (some (false, 0)) false (by decide +kernel)
      _ = _ := edge_eq h a 14 15 (some (false, 0)) false g14 g15 (by decide +kernel)
      _ ≤ _ := clause_bound h a 15 (some (false, 0)) true none true (by decide +kernel)
      _ = _ := edge_eq h a 15 7 none true g15 g7 (by decide +kernel)
  have gap : Gap large small root := by simpa only [lift_seven] using lift_gap a central_gap
  have eq := h.bits large_ample small_ample gap (a,none) true
  simp only [marginal, lift_seven] at chain
  simp only [Bool.not_true] at eq
  linarith

theorem impossible (c : Pair Site → ℝ) : ¬Cover (family large) (family small) c := by
  intro h
  have gap : Gap large small root := by simpa only [lift_seven] using lift_gap 0 central_gap
  have bound := h.capacity large_ample small_ample gap (fun i => (i,none))
    (fun _ hc => sparse hc)
  linarith [half h 0, half h 1, half h 2]

end TruthMines.Results.SignedBall
