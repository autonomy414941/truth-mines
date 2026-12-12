module

public import TruthMines.MixedHammingCodes.BinarySections
public import Mathlib.Data.Fin.VecNotation

/-!
# Five optima for binary/ternary codes

The lower bounds are direct kernel computations. For the upper bounds the
only hypotheses are the seven instances of `NoExtension` checked separately
in `experiments/mixed-code-sections`. In three cases we also determine the
balance of every binary column in an optimal code.
-/

@[expose] public section

namespace TruthMines.MixedHammingCodes.BinarySections

/-- A code with minimum distance 7. -/
def threeBitsEightTrits : Fin 16 → Word 3 8 := ![
  (![0, 0, 0], ![2, 1, 0, 0, 1, 1, 0, 0]),
  (![1, 0, 1], ![1, 0, 0, 2, 1, 0, 0, 1]),
  (![0, 0, 0], ![0, 0, 2, 1, 0, 0, 1, 1]),
  (![1, 0, 1], ![0, 2, 1, 0, 0, 1, 1, 0]),
  (![0, 0, 1], ![1, 1, 2, 2, 2, 2, 1, 0]),
  (![1, 0, 0], ![1, 2, 2, 1, 2, 1, 0, 2]),
  (![0, 0, 1], ![2, 2, 1, 1, 1, 0, 2, 2]),
  (![1, 0, 0], ![2, 1, 1, 2, 0, 2, 2, 1]),
  (![0, 1, 0], ![1, 2, 0, 1, 0, 2, 2, 0]),
  (![1, 1, 1], ![2, 0, 1, 1, 2, 2, 0, 0]),
  (![0, 1, 0], ![0, 1, 1, 2, 2, 0, 0, 2]),
  (![1, 1, 1], ![1, 1, 2, 0, 0, 0, 2, 2]),
  (![0, 1, 1], ![0, 2, 2, 0, 1, 2, 0, 1]),
  (![1, 1, 0], ![2, 2, 0, 0, 2, 0, 1, 1]),
  (![0, 1, 1], ![2, 0, 0, 2, 0, 1, 1, 2]),
  (![1, 1, 0], ![0, 0, 2, 2, 1, 1, 2, 0])]

theorem threeBitsEightTrits_exists : HasCode 3 8 7 16 := by
  refine ⟨threeBitsEightTrits, ?_⟩
  unfold Separated
  decide +kernel

/-- A code with minimum distance 8. -/
def fiveBitsEightTrits : Fin 18 → Word 5 8 := ![
  (![1, 1, 1, 1, 1], ![0, 1, 2, 0, 1, 2, 2, 0]),
  (![1, 1, 1, 1, 1], ![1, 2, 0, 1, 2, 0, 0, 1]),
  (![1, 1, 1, 1, 1], ![2, 0, 1, 2, 0, 1, 1, 2]),
  (![0, 0, 0, 1, 1], ![2, 1, 0, 2, 1, 0, 0, 0]),
  (![0, 0, 1, 0, 1], ![1, 0, 2, 1, 0, 2, 1, 1]),
  (![0, 0, 1, 1, 0], ![0, 2, 1, 0, 2, 1, 2, 2]),
  (![0, 1, 0, 0, 1], ![0, 2, 2, 2, 2, 1, 1, 0]),
  (![0, 1, 1, 0, 0], ![2, 2, 0, 2, 1, 2, 2, 1]),
  (![0, 1, 0, 1, 0], ![2, 0, 2, 1, 2, 2, 0, 2]),
  (![0, 1, 0, 0, 1], ![1, 0, 1, 0, 1, 0, 2, 2]),
  (![0, 1, 1, 0, 0], ![0, 1, 1, 1, 0, 0, 0, 0]),
  (![0, 1, 0, 1, 0], ![1, 1, 0, 0, 0, 1, 1, 1]),
  (![1, 0, 0, 0, 1], ![2, 1, 1, 1, 2, 1, 2, 1]),
  (![1, 0, 1, 0, 0], ![1, 1, 2, 2, 1, 1, 0, 2]),
  (![1, 0, 0, 1, 0], ![1, 2, 1, 1, 1, 2, 1, 0]),
  (![1, 0, 0, 0, 1], ![0, 2, 0, 0, 0, 2, 0, 2]),
  (![1, 0, 1, 0, 0], ![2, 0, 0, 0, 2, 0, 1, 0]),
  (![1, 0, 0, 1, 0], ![0, 0, 2, 2, 0, 0, 2, 1])]

theorem fiveBitsEightTrits_exists : HasCode 5 8 8 18 := by
  refine ⟨fiveBitsEightTrits, ?_⟩
  unfold Separated
  decide +kernel

/-- A code with minimum distance 8. -/
def sixBitsSevenTrits : Fin 14 → Word 6 7 := ![
  (![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]),
  (![0, 0, 0, 0, 0, 1], ![1, 1, 1, 1, 1, 1, 1]),
  (![0, 0, 0, 0, 1, 0], ![1, 2, 2, 2, 2, 2, 2]),
  (![0, 0, 1, 1, 0, 1], ![2, 0, 0, 1, 2, 2, 2]),
  (![0, 0, 1, 1, 1, 1], ![0, 2, 2, 0, 0, 1, 1]),
  (![0, 1, 1, 0, 1, 1], ![2, 1, 1, 2, 2, 0, 0]),
  (![0, 1, 0, 1, 1, 0], ![2, 0, 2, 1, 1, 0, 1]),
  (![0, 1, 1, 1, 0, 0], ![1, 2, 1, 0, 1, 2, 0]),
  (![1, 1, 1, 0, 1, 0], ![0, 0, 1, 1, 0, 1, 2]),
  (![1, 1, 0, 1, 1, 1], ![1, 1, 0, 0, 0, 0, 2]),
  (![1, 1, 0, 1, 0, 0], ![0, 2, 0, 2, 2, 1, 1]),
  (![1, 1, 0, 0, 0, 1], ![2, 2, 2, 1, 0, 2, 0]),
  (![1, 0, 1, 0, 1, 0], ![2, 1, 0, 0, 1, 2, 1]),
  (![1, 0, 0, 1, 1, 1], ![0, 0, 1, 2, 1, 2, 0])]

theorem sixBitsSevenTrits_exists : HasCode 6 7 8 14 := by
  refine ⟨sixBitsSevenTrits, ?_⟩
  unfold Separated
  decide +kernel

/-- A code with minimum distance 9. -/
def fourBitsTenTrits : Fin 18 → Word 4 10 := ![
  (![0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (![0, 0, 0, 0], ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (![0, 0, 0, 0], ![0, 2, 2, 2, 2, 2, 2, 2, 2, 2]),
  (![0, 0, 1, 1], ![1, 0, 1, 2, 0, 1, 2, 0, 1, 2]),
  (![0, 0, 1, 1], ![1, 1, 2, 0, 1, 2, 0, 1, 2, 0]),
  (![0, 0, 1, 1], ![1, 2, 0, 1, 2, 0, 1, 2, 0, 1]),
  (![0, 1, 0, 1], ![2, 0, 2, 1, 0, 2, 1, 0, 2, 1]),
  (![0, 1, 0, 1], ![2, 1, 0, 2, 1, 0, 2, 1, 0, 2]),
  (![0, 1, 0, 1], ![2, 2, 1, 0, 2, 1, 0, 2, 1, 0]),
  (![1, 1, 1, 1], ![0, 0, 0, 0, 1, 1, 1, 2, 2, 2]),
  (![1, 1, 1, 1], ![0, 1, 1, 1, 2, 2, 2, 0, 0, 0]),
  (![1, 1, 1, 1], ![0, 2, 2, 2, 0, 0, 0, 1, 1, 1]),
  (![1, 1, 0, 0], ![1, 0, 1, 2, 1, 2, 0, 2, 0, 1]),
  (![1, 1, 0, 0], ![1, 1, 2, 0, 2, 0, 1, 0, 1, 2]),
  (![1, 1, 0, 0], ![1, 2, 0, 1, 0, 1, 2, 1, 2, 0]),
  (![1, 0, 1, 0], ![2, 0, 2, 1, 1, 0, 2, 2, 1, 0]),
  (![1, 0, 1, 0], ![2, 1, 0, 2, 2, 1, 0, 0, 2, 1]),
  (![1, 0, 1, 0], ![2, 2, 1, 0, 0, 2, 1, 1, 0, 2])]

theorem fourBitsTenTrits_exists : HasCode 4 10 9 18 := by
  refine ⟨fourBitsTenTrits, ?_⟩
  unfold Separated
  decide +kernel

/-- A code with minimum distance 9. -/
def fiveBitsNineTrits : Fin 14 → Word 5 9 := ![
  (![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (![0, 0, 0, 0, 0], ![1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (![0, 0, 0, 0, 0], ![2, 2, 2, 2, 2, 2, 2, 2, 2]),
  (![0, 0, 1, 1, 1], ![0, 0, 0, 1, 1, 1, 2, 2, 2]),
  (![0, 0, 1, 1, 1], ![1, 1, 1, 2, 2, 2, 0, 0, 0]),
  (![0, 1, 0, 1, 1], ![0, 0, 2, 0, 2, 2, 1, 1, 1]),
  (![0, 1, 1, 0, 1], ![1, 2, 1, 0, 0, 0, 1, 2, 2]),
  (![0, 1, 1, 1, 0], ![2, 2, 2, 1, 0, 1, 0, 0, 1]),
  (![1, 0, 0, 1, 1], ![1, 2, 2, 1, 0, 0, 2, 1, 0]),
  (![1, 1, 1, 0, 0], ![1, 0, 0, 2, 2, 1, 2, 1, 0]),
  (![1, 1, 0, 0, 1], ![2, 1, 0, 1, 1, 2, 0, 2, 0]),
  (![1, 0, 1, 0, 1], ![2, 0, 2, 2, 1, 0, 1, 0, 1]),
  (![1, 1, 0, 1, 0], ![0, 1, 1, 2, 1, 0, 2, 0, 2]),
  (![1, 0, 1, 1, 0], ![2, 1, 0, 0, 0, 2, 1, 1, 2])]

theorem fiveBitsNineTrits_exists : HasCode 5 9 9 14 := by
  refine ⟨fiveBitsNineTrits, ?_⟩
  unfold Separated
  decide +kernel

variable {m : ℕ}

theorem threeBitsEightTrits_balance (ex : NoExtension 2 8 7 9 7)
    {w : Fin m → Word 3 8} (hd : Separated 7 w) (hm : 16 ≤ m) (k : Fin 3) :
    size w k 0 = 8 ∧ size w k 1 = 8 := by
  have bound := limit hd ex k (u := 9)
    (fun a => Nat.le_of_lt_succ (section_cap hd (s := 10) (by decide) k a)) (by omega)
  have h₀ := bound 0
  have h₁ := bound 1
  have hs := split_size w k
  omega

theorem threeBitsEightTrits_optimal (ex : NoExtension 2 8 7 9 7) :
    Optimal 3 8 7 16 := by
  refine ⟨threeBitsEightTrits_exists, ?_⟩
  rintro m ⟨w, hd⟩
  by_contra! h
  obtain ⟨h₀, h₁⟩ := threeBitsEightTrits_balance ex hd (by omega) 0
  have hs := split_size w 0
  omega

theorem fiveBitsEightTrits_balance (large : NoExtension 4 8 8 11 6)
    (small : NoExtension 4 8 8 10 7) {w : Fin m → Word 5 8}
    (hd : Separated 8 w) (hm : 18 ≤ m) (k : Fin 5) :
    size w k 0 = 9 ∧ size w k 1 = 9 := by
  have first := limit hd large k (u := 12)
    (fun a => Nat.le_of_lt_succ (section_cap hd (s := 13) (by decide) k a)) (by omega)
  have bound := limit hd small k first (by omega)
  have h₀ := bound 0
  have h₁ := bound 1
  have hs := split_size w k
  omega

theorem fiveBitsEightTrits_optimal (large : NoExtension 4 8 8 11 6)
    (small : NoExtension 4 8 8 10 7) : Optimal 5 8 8 18 := by
  refine ⟨fiveBitsEightTrits_exists, ?_⟩
  rintro m ⟨w, hd⟩
  by_contra! h
  obtain ⟨h₀, h₁⟩ := fiveBitsEightTrits_balance large small hd (by omega) 0
  have hs := split_size w 0
  omega

theorem sixBitsSevenTrits_optimal (empty : NoExtension 5 7 8 9 0)
    (ex : NoExtension 5 7 8 8 7) : Optimal 6 7 8 14 := by
  refine ⟨sixBitsSevenTrits_exists, ?_⟩
  rintro m ⟨w, hd⟩
  by_contra! h
  have first := limit hd empty 0 (u := 9)
    (fun a => Nat.le_of_lt_succ (section_cap hd (s := 10) (by decide) 0 a)) (by omega)
  have bound := limit hd ex 0 first (by omega)
  have h₀ := bound 0
  have h₁ := bound 1
  have hs := split_size w 0
  omega

theorem fourBitsTenTrits_balance (ex : NoExtension 3 10 9 10 8)
    {w : Fin m → Word 4 10} (hd : Separated 9 w) (hm : 18 ≤ m) (k : Fin 4) :
    size w k 0 = 9 ∧ size w k 1 = 9 := by
  have bound := limit hd ex k (u := 10)
    (fun a => Nat.le_of_lt_succ (section_cap hd (s := 11) (by decide) k a)) (by omega)
  have h₀ := bound 0
  have h₁ := bound 1
  have hs := split_size w k
  omega

theorem fourBitsTenTrits_optimal (ex : NoExtension 3 10 9 10 8) :
    Optimal 4 10 9 18 := by
  refine ⟨fourBitsTenTrits_exists, ?_⟩
  rintro m ⟨w, hd⟩
  by_contra! h
  obtain ⟨h₀, h₁⟩ := fourBitsTenTrits_balance ex hd (by omega) 0
  have hs := split_size w 0
  omega

theorem fiveBitsNineTrits_optimal (ex : NoExtension 4 9 9 8 7) :
    Optimal 5 9 9 14 := by
  refine ⟨fiveBitsNineTrits_exists, ?_⟩
  rintro m ⟨w, hd⟩
  by_contra! h
  have bound := limit hd ex 0 (u := 8)
    (fun a => Nat.le_of_lt_succ (section_cap hd (s := 9) (by decide) 0 a)) (by omega)
  have h₀ := bound 0
  have h₁ := bound 1
  have hs := split_size w 0
  omega

theorem distanceSeven_bounds (ex : NoExtension 2 8 7 9 7) :
    (∀ m, HasCode 4 8 7 m → m ≤ 32) ∧ (∀ m, HasCode 5 8 7 m → m ≤ 64) ∧
    (∀ m, HasCode 6 8 7 m → m ≤ 128) := by
  have h := shorten (threeBitsEightTrits_optimal ex).2
  exact ⟨h, shorten h, shorten (shorten h)⟩

theorem distanceEight_eightTrits_bound (large : NoExtension 4 8 8 11 6)
    (small : NoExtension 4 8 8 10 7) : ∀ m, HasCode 6 8 8 m → m ≤ 36 :=
  shorten (fiveBitsEightTrits_optimal large small).2

theorem distanceEight_sevenTrits_bound (empty : NoExtension 5 7 8 9 0)
    (ex : NoExtension 5 7 8 8 7) : ∀ m, HasCode 7 7 8 m → m ≤ 28 :=
  shorten (sixBitsSevenTrits_optimal empty ex).2

end TruthMines.MixedHammingCodes.BinarySections
