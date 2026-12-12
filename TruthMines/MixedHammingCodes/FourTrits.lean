module

public import TruthMines.MixedHammingCodes.RowDeletion

/-!
# Four ternary coordinates at distance seven

The hypothesis used for the upper bounds is verified by the orbit and
completion certificates in `experiments/mixed-code-four-trits`.
The explicit code witnesses the sharp bound when one bit takes a
common value on at least eleven rows.
-/

@[expose] public section

namespace TruthMines.MixedHammingCodes.BinarySections

def nineBitsFourTrits : Fin 18 → Word 9 4 := ![
  (![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0]),
  (![0, 0, 0, 0, 1, 1, 1, 1, 1], ![0, 0, 1, 1]),
  (![0, 0, 1, 1, 0, 0, 1, 1, 1], ![0, 1, 0, 2]),
  (![0, 0, 1, 1, 1, 1, 0, 0, 1], ![0, 2, 2, 0]),
  (![0, 0, 0, 1, 0, 1, 0, 1, 0], ![1, 1, 2, 1]),
  (![0, 1, 0, 0, 0, 0, 1, 1, 1], ![1, 2, 2, 0]),
  (![0, 1, 1, 1, 0, 0, 0, 0, 1], ![1, 0, 1, 1]),
  (![0, 1, 0, 0, 1, 1, 0, 0, 1], ![1, 1, 0, 2]),
  (![0, 1, 0, 1, 1, 0, 1, 0, 0], ![2, 1, 1, 0]),
  (![0, 1, 1, 0, 0, 1, 1, 0, 0], ![2, 2, 0, 1]),
  (![0, 0, 1, 0, 1, 0, 0, 1, 0], ![2, 2, 1, 2]),
  (![1, 1, 0, 1, 0, 1, 0, 0, 0], ![0, 2, 1, 2]),
  (![1, 1, 1, 0, 1, 0, 0, 0, 0], ![0, 1, 2, 1]),
  (![1, 1, 0, 1, 1, 0, 0, 1, 1], ![2, 2, 0, 1]),
  (![1, 0, 1, 0, 0, 1, 1, 0, 1], ![1, 1, 1, 0]),
  (![1, 1, 1, 1, 1, 1, 1, 1, 0], ![0, 0, 0, 0]),
  (![1, 1, 1, 0, 0, 1, 0, 1, 1], ![2, 0, 2, 2]),
  (![1, 0, 0, 1, 1, 0, 1, 0, 1], ![1, 0, 2, 2])]

theorem nineBitsFourTrits_exists :
    Separated 7 nineBitsFourTrits ∧ size nineBitsFourTrits 0 0 = 11 := by
  constructor
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem nineBitsFourTrits_imbalanced (h : NoCompletion 9 4 7 11 8)
    {m : ℕ} {w : Fin m → Word 9 4} (hw : Separated 7 w)
    (k : Fin 9) (a : Fin 2) (ha : 11 ≤ size w k a) : m ≤ 18 := by
  by_contra! hlarge
  exact (h.limit hw hlarge k a).not_ge ha

theorem nineBitsFourTrits_upper (h : NoCompletion 9 4 7 11 8) :
    ∀ m, HasCode 9 4 7 m → m ≤ 20 :=
  h.upper (by decide)

theorem nineBitsFourTrits_balanced (h : NoCompletion 9 4 7 11 8)
    {w : Fin 20 → Word 9 4} (hw : Separated 7 w) (k : Fin 9) :
    size w k 0 = 10 ∧ size w k 1 = 10 := by
  have h₀ := h.limit hw (by decide) k 0
  have h₁ := h.limit hw (by decide) k 1
  have hs := split_size w k
  omega

theorem tenBitsFourTrits_upper (h : NoCompletion 9 4 7 11 8) :
    ∀ m, HasCode 10 4 7 m → m ≤ 40 :=
  shorten (nineBitsFourTrits_upper h)

end TruthMines.MixedHammingCodes.BinarySections
