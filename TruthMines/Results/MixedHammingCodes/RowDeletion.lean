module

public import TruthMines.Results.MixedHammingCodes.BinarySections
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

namespace TruthMines.Results.MixedHammingCodes.BinarySections

open Finset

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

def bits6Trits6 : Fin 18 → Word 6 6 := ![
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

theorem bits6Trits6_exists : HasCode 6 6 7 18 := by
  refine ⟨bits6Trits6, ?_⟩
  unfold Separated
  decide +kernel

def bits10Trits3 : Fin 16 → Word 10 3 := ![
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

theorem bits10Trits3_exists : HasCode 10 3 7 16 := by
  refine ⟨bits10Trits3, ?_⟩
  unfold Separated
  decide +kernel

def bits12Trits2 : Fin 20 → Word 12 2 := ![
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

theorem bits12Trits2_exists : HasCode 12 2 7 20 := by
  refine ⟨bits12Trits2, ?_⟩
  unfold Separated
  decide +kernel

def bits13Trit1 : Fin 16 → Word 13 1 := ![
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

theorem bits13Trit1_exists : HasCode 13 1 7 16 := by
  refine ⟨bits13Trit1, ?_⟩
  unfold Separated
  decide +kernel

def bits8Trits6 : Fin 20 → Word 8 6 := ![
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

theorem bits8Trits6_exists : HasCode 8 6 8 20 := by
  refine ⟨bits8Trits6, ?_⟩
  unfold Separated
  decide +kernel

theorem bits6Trits6_optimal (h : NoCompletion 6 6 7 10 8) :
    Optimal 6 6 7 18 :=
  ⟨bits6Trits6_exists, h.upper (by decide)⟩

theorem bits6Trits6_balanced (h : NoCompletion 6 6 7 10 8)
    {w : Fin 18 → Word 6 6} (hw : Separated 7 w) (k : Fin 6) :
    size w k 0 = 9 ∧ size w k 1 = 9 := by
  have h₀ := h.limit hw (by decide) k 0
  have h₁ := h.limit hw (by decide) k 1
  have hs := split_size w k
  omega

theorem bits7Trits6_upper (h : NoCompletion 6 6 7 10 8) :
    ∀ m, HasCode 7 6 7 m → m ≤ 36 :=
  shorten (bits6Trits6_optimal h).2

theorem bits8Trits6_optimal (h : NoCompletion 8 6 8 11 10) :
    Optimal 8 6 8 20 :=
  ⟨bits8Trits6_exists, h.upper (by decide)⟩

theorem bits8Trits6_distance7_upper (h : NoCompletion 6 6 7 10 8) :
    ∀ m, HasCode 8 6 7 m → m ≤ 72 :=
  shorten (bits7Trits6_upper h)

theorem bits10Trits3_optimal (h : NoCompletion 10 3 7 9 8) :
    Optimal 10 3 7 16 :=
  ⟨bits10Trits3_exists, h.upper (by decide)⟩

theorem bits12Trits2_optimal (h : NoCompletion 12 2 7 11 10) :
    Optimal 12 2 7 20 :=
  ⟨bits12Trits2_exists, h.upper (by decide)⟩

theorem bits13Trit1_optimal (h : NoCompletion 13 1 7 9 8) :
    Optimal 13 1 7 16 :=
  ⟨bits13Trit1_exists, h.upper (by decide)⟩

end TruthMines.Results.MixedHammingCodes.BinarySections
