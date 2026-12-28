module

public import TruthMines.Results.CoveringCodeBounds.SplitRadixQuotientEngine

/-!
# Syndrome images on a set of positions

Each position contributes one scalar multiple of a column. Traverse
the sums on a chosen support, combining the bitmaps attached to them.
A bitmap can encode a ball of allowed residual errors or a set of
syndromes in the other component of a split alphabet.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CoveringCodeBounds.Syndrome

/-- The `n` columns have height `r` and are encoded in base `p`, most
significant digit first. -/
structure Columns (p r n : ℕ) where
  col : Fin n → ℕ

variable {p r n : ℕ}

/-- The syndrome of a word in one component of the alphabet. -/
def Columns.syndrome (H : Columns p r n) :
    (Fin n → ZMod p) →+ (Fin r → ZMod p) where
  toFun w k := ∑ j, w j * decodeVec p r (H.col j) k
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]

theorem single_column (H : Columns p r n) (j : Fin n) (a : ℕ) :
    H.syndrome (fun k => if k = j then (a : ZMod p) else 0) =
      (a : ZMod p) • decodeVec p r (H.col j) := by
  funext k
  simp [Columns.syndrome, ite_mul, smul_eq_mul]

def unionBits {α : Type} (l : List α) (f : α → ℕ) : ℕ :=
  l.foldr (fun a z => f a ||| z) 0

theorem bit_union {α : Type} {l : List α} {f : α → ℕ} {u : ℕ}
    (h : (unionBits l f).testBit u = true) :
    ∃ a ∈ l, (f a).testBit u = true := by
  induction l with
  | nil => simp [unionBits] at h
  | cons a l ih =>
    change (f a ||| unionBits l f).testBit u = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ha | hl
    · exact ⟨a, List.mem_cons_self .., ha⟩
    obtain ⟨b, hb, hbit⟩ := ih hl
    exact ⟨b, List.mem_cons_of_mem _ hb, hbit⟩

/-- Traverse the image of the columns in `l`, starting from the
encoded sum `z`. Each leaf contributes the bitmap `f` of the resulting sum. -/
def visit (H : Columns p r n) (f : ℕ → ℕ) :
    List (Fin n) → ℕ → ℕ
  | [], z => f z
  | j :: l, z => unionBits (List.range p) fun a =>
      visit H f l (addBase p r z (scaleBase p r a (H.col j)))

private theorem visit_sound [NeZero p] (H : Columns p r n) (f : ℕ → ℕ)
    (l : List (Fin n)) (z u : ℕ) (hz : z < p ^ r)
    (h : (visit H f l z).testBit u = true) :
    ∃ (v : ℕ) (w : Fin n → ZMod p), v < p ^ r ∧
      (f v).testBit u = true ∧ decodeVec p r z + H.syndrome w = decodeVec p r v ∧
      ∀ j ∉ l, w j = 0 := by
  induction l generalizing z with
  | nil => exact ⟨z, 0, hz, h, by simp, by simp⟩
  | cons j l ih =>
    rw [visit] at h
    obtain ⟨a, _, ha⟩ := bit_union h
    obtain ⟨v, w, hv, hbit, he, hw⟩ :=
      ih _ (addBase_lt (Nat.pos_of_ne_zero (NeZero.ne p)) _ _ _) ha
    refine ⟨v, (fun k => if k = j then (a : ZMod p) else 0) + w, hv, hbit, ?_, ?_⟩
    · rw [map_add, single_column, ← add_assoc]
      rw [decodeVec_addBase, decodeVec_scaleBase] at he
      exact he
    · intro k hk
      simp only [List.mem_cons, not_or] at hk
      simp [hk.1, hw k hk.2]

theorem in_image [NeZero p] (H : Columns p r n) (f : ℕ → ℕ)
    (s : List (Fin n)) (u : ℕ)
    (h : (visit H f s 0).testBit u = true) :
    ∃ (v : ℕ) (w : Fin n → ZMod p), v < p ^ r ∧
      (f v).testBit u = true ∧ H.syndrome w = decodeVec p r v ∧
      ∀ i ∉ s, w i = 0 := by
  obtain ⟨v, w, hv, hbit, he, hw⟩ := visit_sound H f _ 0 u
    (Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne p))) h
  rw [decodeVec_zero, zero_add] at he
  exact ⟨v, w, hv, hbit, he, hw⟩

end TruthMines.Results.CoveringCodeBounds.Syndrome
