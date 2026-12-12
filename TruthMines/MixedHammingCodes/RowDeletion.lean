module

public import TruthMines.MixedHammingCodes.BinarySections
public import Mathlib.Data.Fin.VecNotation

/-!
# Five mixed Hamming code optima at distances seven and eight

The hypotheses `NoCompletion` are checked by the separate orbit and clique
certificates in `experiments/mixed-code-row-deletion`. The first group of
rows must have a constant column at some binary position. The second group
can use *either* value there, independently at every row.

The lower bounds are unconditional kernel computations.
-/

@[expose] public section

namespace TruthMines.MixedHammingCodes.BinarySections

open Finset

/-- No n rows constant in one bit admit r more words in the full space. -/
def NoCompletion (B t d n r : ℕ) : Prop :=
  ¬ ∃ (x : Fin n → Word B t) (y : Fin r → Word B t) (k : Fin B) (a : Fin 2),
    (∀ i, (x i).1 k = a) ∧ Separated d x ∧ Separated d y ∧
      ∀ i j, d ≤ distance (x i) (y j)

variable {b t d n r m : ℕ}

/-- Choose the base inside one fibre and the additional rows anywhere in
its complement, including the rest of the same fibre. -/
theorem NoCompletion.limit (h : NoCompletion (b+1) t d n r)
    {w : Fin m → Word (b+1) t} (hw : Separated d w) (hm : n + r ≤ m)
    (k : Fin (b+1)) (a : Fin 2) : size w k a < n := by
  by_contra! hsize
  obtain ⟨s, sub, hs⟩ := exists_subset_card_eq hsize
  have enough : r ≤ (univ \ s).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hs]
    omega
  obtain ⟨u, disj, hu⟩ := exists_subset_card_eq enough
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s |>.trans hs)).symm
  let f := (Fintype.equivFinOfCardEq (Fintype.card_coe u |>.trans hu)).symm
  refine h ⟨fun i => w (e i).val, fun j => w (f j).val, k, a,
    fun i => (mem_filter.mp (sub (e i).property)).2,
    fun _ _ hij => hw _ _ ((Subtype.val_injective.comp e.injective).ne hij),
    fun _ _ hij => hw _ _ ((Subtype.val_injective.comp f.injective).ne hij), ?_⟩
  intro i j
  apply hw
  intro heq
  exact (mem_sdiff.mp (disj (f j).property)).2 (heq ▸ (e i).property)

theorem NoCompletion.upper (h : NoCompletion (b+1) t d n r) (hr : r < n)
    (m : ℕ) (hc : HasCode (b+1) t d m) : m ≤ 2 * (n - 1) := by
  obtain ⟨w, hw⟩ := hc
  by_contra! hm
  have enough : n + r ≤ m := by omega
  have h₀ := h.limit hw enough 0 0
  have h₁ := h.limit hw enough 0 1
  have hs := split_size w 0
  omega

def sixBitsSixTrits : Fin 18 → Word 6 6 := ![
  (![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]),
  (![0, 0, 1, 1, 1, 1], ![0, 0, 0, 1, 1, 1]),
  (![0, 1, 0, 1, 1, 1], ![0, 1, 1, 0, 0, 2]),
  (![0, 0, 0, 0, 1, 1], ![1, 1, 2, 1, 2, 0]),
  (![0, 0, 0, 1, 0, 1], ![2, 2, 1, 2, 1, 0]),
  (![0, 1, 0, 1, 0, 0], ![1, 2, 2, 1, 0, 1]),
  (![0, 0, 1, 1, 0, 0], ![1, 1, 0, 2, 2, 2]),
  (![0, 0, 1, 0, 1, 0], ![2, 2, 1, 0, 2, 1]),
  (![0, 1, 0, 0, 1, 0], ![2, 0, 2, 2, 1, 2]),
  (![1, 1, 1, 1, 0, 0], ![1, 0, 1, 0, 1, 0]),
  (![1, 1, 1, 0, 1, 0], ![2, 1, 0, 1, 0, 0]),
  (![1, 1, 0, 0, 1, 1], ![1, 2, 0, 0, 1, 1]),
  (![1, 0, 1, 1, 0, 1], ![2, 1, 2, 0, 0, 1]),
  (![1, 1, 1, 1, 1, 1], ![0, 2, 2, 2, 2, 0]),
  (![1, 1, 0, 0, 0, 0], ![0, 1, 1, 2, 2, 1]),
  (![1, 0, 1, 0, 1, 1], ![1, 0, 1, 2, 0, 2]),
  (![1, 1, 0, 1, 0, 1], ![2, 0, 0, 1, 2, 2]),
  (![1, 0, 1, 0, 0, 0], ![0, 2, 2, 1, 1, 2])]

theorem sixBitsSixTrits_exists : HasCode 6 6 7 18 := by
  refine ⟨sixBitsSixTrits, ?_⟩
  unfold Separated
  decide +kernel

def tenBitsThreeTrits : Fin 16 → Word 10 3 := ![
  (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0]),
  (![0, 0, 0, 0, 0, 1, 1, 1, 1, 1], ![0, 1, 1]),
  (![0, 0, 0, 1, 1, 0, 0, 1, 1, 1], ![1, 0, 2]),
  (![0, 0, 0, 1, 1, 1, 1, 0, 0, 1], ![2, 2, 0]),
  (![0, 0, 1, 0, 1, 0, 1, 0, 1, 0], ![1, 2, 1]),
  (![0, 1, 1, 1, 1, 1, 1, 1, 1, 0], ![0, 0, 0]),
  (![0, 1, 1, 0, 0, 0, 0, 1, 1, 1], ![2, 2, 0]),
  (![0, 1, 1, 1, 1, 0, 0, 0, 0, 1], ![0, 1, 1]),
  (![0, 1, 0, 1, 0, 1, 0, 1, 0, 0], ![1, 2, 1]),
  (![1, 0, 1, 1, 0, 1, 0, 0, 1, 0], ![2, 0, 1]),
  (![1, 1, 0, 0, 1, 0, 1, 1, 0, 0], ![2, 0, 1]),
  (![1, 1, 0, 1, 0, 0, 1, 0, 1, 0], ![1, 1, 0]),
  (![1, 0, 1, 0, 1, 1, 0, 1, 0, 0], ![1, 1, 0]),
  (![0, 1, 0, 0, 1, 1, 0, 0, 1, 0], ![2, 1, 2]),
  (![0, 0, 1, 1, 0, 0, 1, 1, 0, 0], ![2, 1, 2]),
  (![1, 1, 1, 0, 0, 1, 1, 0, 0, 0], ![0, 2, 2])]

theorem tenBitsThreeTrits_exists : HasCode 10 3 7 16 := by
  refine ⟨tenBitsThreeTrits, ?_⟩
  unfold Separated
  decide +kernel

def twelveBitsTwoTrits : Fin 20 → Word 12 2 := ![
  (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0]),
  (![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1], ![0, 1]),
  (![0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1], ![1, 2]),
  (![0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1], ![0, 0]),
  (![0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0], ![1, 1]),
  (![0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0], ![1, 2]),
  (![0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1], ![2, 1]),
  (![0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0], ![1, 0]),
  (![0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0], ![2, 1]),
  (![0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0], ![2, 2]),
  (![0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1], ![2, 2]),
  (![1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1], ![2, 0]),
  (![1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1], ![0, 0]),
  (![1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0], ![0, 0]),
  (![1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0], ![2, 2]),
  (![1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1], ![1, 2]),
  (![1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], ![0, 2]),
  (![1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0], ![2, 1]),
  (![1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1], ![1, 1]),
  (![1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0], ![1, 1])]

theorem twelveBitsTwoTrits_exists : HasCode 12 2 7 20 := by
  refine ⟨twelveBitsTwoTrits, ?_⟩
  unfold Separated
  decide +kernel

def thirteenBitsOneTrit : Fin 16 → Word 13 1 := ![
  (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0]),
  (![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1], ![1]),
  (![0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1], ![2]),
  (![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1], ![0]),
  (![0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0], ![1]),
  (![0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0], ![0]),
  (![0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0], ![1]),
  (![0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1], ![0]),
  (![0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1], ![1]),
  (![1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0], ![2]),
  (![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0], ![2]),
  (![1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0], ![2]),
  (![0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0], ![2]),
  (![1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1], ![2]),
  (![0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1], ![2]),
  (![1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1], ![2])]

theorem thirteenBitsOneTrit_exists : HasCode 13 1 7 16 := by
  refine ⟨thirteenBitsOneTrit, ?_⟩
  unfold Separated
  decide +kernel

def eightBitsSixTrits : Fin 20 → Word 8 6 := ![
  (![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]),
  (![0, 0, 0, 1, 1, 1, 1, 1], ![0, 0, 0, 1, 1, 1]),
  (![0, 1, 1, 0, 0, 1, 1, 1], ![0, 1, 1, 0, 0, 1]),
  (![0, 1, 1, 1, 1, 0, 0, 1], ![0, 2, 2, 0, 1, 0]),
  (![0, 0, 1, 1, 1, 0, 1, 0], ![1, 1, 1, 1, 0, 0]),
  (![0, 0, 1, 0, 1, 1, 0, 1], ![2, 0, 1, 2, 2, 0]),
  (![0, 0, 1, 0, 0, 1, 0, 0], ![1, 2, 2, 1, 1, 1]),
  (![0, 1, 0, 1, 1, 1, 0, 0], ![1, 0, 2, 2, 0, 2]),
  (![0, 1, 1, 1, 0, 0, 0, 0], ![2, 1, 0, 2, 2, 1]),
  (![0, 0, 0, 1, 0, 1, 1, 0], ![2, 2, 1, 0, 2, 2]),
  (![0, 1, 0, 0, 0, 0, 1, 1], ![1, 2, 0, 2, 1, 2]),
  (![1, 0, 0, 1, 0, 0, 0, 1], ![1, 1, 1, 0, 1, 1]),
  (![1, 1, 0, 1, 0, 0, 1, 0], ![0, 2, 2, 1, 0, 1]),
  (![1, 1, 1, 0, 1, 0, 0, 1], ![1, 0, 0, 1, 0, 1]),
  (![1, 1, 0, 0, 1, 1, 0, 0], ![0, 1, 1, 1, 1, 0]),
  (![1, 1, 1, 1, 0, 1, 1, 0], ![1, 0, 0, 0, 1, 0]),
  (![1, 0, 0, 0, 1, 1, 1, 1], ![1, 2, 2, 0, 0, 0]),
  (![1, 0, 1, 0, 1, 0, 1, 0], ![0, 0, 2, 2, 1, 2]),
  (![1, 0, 1, 1, 0, 1, 0, 1], ![0, 2, 0, 2, 0, 2]),
  (![1, 1, 1, 1, 1, 1, 1, 1], ![2, 1, 2, 1, 2, 2])]

theorem eightBitsSixTrits_exists : HasCode 8 6 8 20 := by
  refine ⟨eightBitsSixTrits, ?_⟩
  unfold Separated
  decide +kernel

theorem sixBitsSixTrits_optimal (h : NoCompletion 6 6 7 10 8) :
    Optimal 6 6 7 18 :=
  ⟨sixBitsSixTrits_exists, h.upper (by decide)⟩

theorem sixBitsSixTrits_balanced (h : NoCompletion 6 6 7 10 8)
    {w : Fin 18 → Word 6 6} (hw : Separated 7 w) (k : Fin 6) :
    size w k 0 = 9 ∧ size w k 1 = 9 := by
  have h₀ := h.limit hw (by decide) k 0
  have h₁ := h.limit hw (by decide) k 1
  have hs := split_size w k
  omega

theorem sevenBitsSixTrits_upper (h : NoCompletion 6 6 7 10 8) :
    ∀ m, HasCode 7 6 7 m → m ≤ 36 :=
  shorten (sixBitsSixTrits_optimal h).2

theorem eightBitsSixTrits_optimal (h : NoCompletion 8 6 8 11 10) :
    Optimal 8 6 8 20 :=
  ⟨eightBitsSixTrits_exists, h.upper (by decide)⟩

theorem eightBitsSixTrits_distanceSeven_upper (h : NoCompletion 6 6 7 10 8) :
    ∀ m, HasCode 8 6 7 m → m ≤ 72 :=
  shorten (sevenBitsSixTrits_upper h)

theorem tenBitsThreeTrits_optimal (h : NoCompletion 10 3 7 9 8) :
    Optimal 10 3 7 16 :=
  ⟨tenBitsThreeTrits_exists, h.upper (by decide)⟩

theorem twelveBitsTwoTrits_optimal (h : NoCompletion 12 2 7 11 10) :
    Optimal 12 2 7 20 :=
  ⟨twelveBitsTwoTrits_exists, h.upper (by decide)⟩

theorem thirteenBitsOneTrit_optimal (h : NoCompletion 13 1 7 9 8) :
    Optimal 13 1 7 16 :=
  ⟨thirteenBitsOneTrit_exists, h.upper (by decide)⟩

end TruthMines.MixedHammingCodes.BinarySections
