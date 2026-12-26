module

public import TruthMines.Results.AffineCapSetBounds.ExtendableProducts
public import TruthMines.Results.AffineCapSetBounds.NoncentralSubstitutionRecords

/-!
# Products from two simultaneous colourings

A pattern assigns a set of addresses to each pair of labels. It suffices
to check unordered triples of boxes with repetitions. When the three
indices are not all equal, a zero sum must be blocked by some coordinate
or excluded by the address sets. Repeated indices in this condition also
ensure disjointness of boxes, even at shared addresses.
-/

@[expose] public section

namespace TruthMines.Results.AffineCapSetBounds.SecantExtension

variable {d n a b k l : ℕ}

namespace ExtendableTriple

variable (T : ExtendableTriple d a b)

def part : Fin 3 → Finset (TernarySpace d)
  | 0 => T.mid
  | 1 => T.pos
  | 2 => T.neg

lemma part_cap (i : Fin 3) : IsCapSet (T.part i) := by
  fin_cases i
  · exact T.mid_cap
  · exact T.pos_cap
  · exact T.neg_cap

lemma part_card (i : Fin 3) : (T.part i).card = if i = 0 then b else a := by
  fin_cases i
  · exact T.mid_card
  · exact T.pos_card
  · exact T.neg_card

/-- Two equal middle indices and a non-middle index, or three distinct indices. -/
def blocked (i j k : Fin 3) : Bool :=
  if i == 0 then j != k
  else if j == 0 then i != k
  else k == 0 && i != j

lemma part_avoid {i j r : Fin 3} (h : blocked i j r = true) :
    Avoid (T.part i) (T.part j) (T.part r) := by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> first
    | exact absurd h (by decide)
    | exact T.pos_avoid
    | exact T.neg_avoid
    | exact T.pos_avoid.rotate
    | exact T.neg_avoid.rotate
    | exact T.pos_avoid.rotate.rotate
    | exact T.neg_avoid.rotate.rotate
    | exact T.mixed
    | exact T.mixed.swap
    | exact T.mixed.rotate
    | exact T.mixed.rotate.swap
    | exact T.mixed.rotate.rotate
    | exact T.mixed.rotate.rotate.swap

structure Symmetric : Prop where
  pos : NegClosed T.pos
  neg : NegClosed T.neg
  mid : NegClosed T.mid

lemma Symmetric.part {T : ExtendableTriple d a b} (h : T.Symmetric) (i : Fin 3) :
    NegClosed (T.part i) := by
  fin_cases i
  · exact h.mid
  · exact h.pos
  · exact h.neg

end ExtendableTriple

lemma negClosed_concat {A : Finset (TernarySpace d)} {B : Finset (TernarySpace n)}
    (hA : NegClosed A) (hB : NegClosed B) : NegClosed (concatSet A B) := by
  refine ⟨fun z hz => ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_concatSet.mp hz
  exact mem_concatSet.mpr ⟨-x, hA.mem_neg x hx, -y, hB.mem_neg y hy, (concatVec_neg x y).symm⟩

lemma ExtendableTriple.Symmetric.product {T : ExtendableTriple d a b}
    {U : ExtendableTriple n k l} (h : T.Symmetric) (g : U.Symmetric) :
    (T.product U).Symmetric := by
  refine ⟨negClosed_concat h.pos g.pos, negClosed_concat h.neg g.neg, ⟨fun x hx => ?_⟩⟩
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Finset.mem_union_left _ ((negClosed_concat h.mid g.pos).mem_neg x hx)
  · exact Finset.mem_union_right _ ((negClosed_concat h.neg g.mid).mem_neg x hx)

namespace TwoColourings

open ExtendableTriple

variable {m : ℕ}

def row (i : Fin 9) : Fin 3 := ⟨i.val / 3, by omega⟩
def col (i : Fin 9) : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

/-- Box `3i+j` takes part `i` of the first triple and part `j` of the second. -/
structure Pattern (m : ℕ) where
  addr : Fin 9 → Finset (TernarySpace m)
  addr_cap : ∀ i, IsCapSet (addr i)
  compatible : ∀ i j r : Fin 9, i ≤ j → j ≤ r → i ≠ r →
    blocked (row i) (row j) (row r) = true ∨
    blocked (col i) (col j) (col r) = true ∨ Avoid (addr i) (addr j) (addr r)

namespace Pattern

variable (P : Pattern m) (T : ExtendableTriple d a b) (U : ExtendableTriple n k l)

def box (i : Fin 9) : Finset (TernarySpace (d + n + m)) :=
  concatSet (concatSet (T.part (row i)) (U.part (col i))) (P.addr i)

def cap := Finset.univ.biUnion (P.box T U)

private lemma ordered {i j r : Fin 9} (h : i ≤ j) (g : j ≤ r) (ne : i ≠ r) :
    Avoid (P.box T U i) (P.box T U j) (P.box T U r) := by
  rcases P.compatible i j r h g ne with h | h | h
  · exact (T.part_avoid h).left.left
  · exact (U.part_avoid h).right.left
  · exact h.right

theorem index_eq {i j r : Fin 9} {x y z : TernarySpace (d + n + m)}
    (hx : x ∈ P.box T U i) (hy : y ∈ P.box T U j) (hz : z ∈ P.box T U r)
    (hs : x + y + z = 0) : i = j ∧ j = r := by
  by_contra hn
  suffices Avoid (P.box T U i) (P.box T U j) (P.box T U r) from this x hx y hy z hz hs
  rcases le_total i j with hij | hji
  · rcases le_total j r with hjr | hrj
    · exact P.ordered T U hij hjr (by omega)
    rcases le_total i r with hir | hri
    · exact (P.ordered T U hir hrj (by omega)).rotate.rotate.swap
    · exact (P.ordered T U hri hij (by omega)).rotate
  · rcases le_total i r with hir | hri
    · exact (P.ordered T U hji hir (by omega)).swap
    rcases le_total j r with hjr | hrj
    · exact (P.ordered T U hjr hri (by omega)).rotate.rotate
    · exact (P.ordered T U hrj hji (by omega)).rotate.swap

theorem isCapSet : IsCapSet (P.cap T U) := by
  intro x hx y hy z hz hs
  obtain ⟨i, _, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨j, _, hy⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨r, _, hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨rfl, rfl⟩ := P.index_eq T U hx hy hz hs
  exact concatSet_isCapSet (concatSet_isCapSet (T.part_cap (row i)) (U.part_cap (col i)))
    (P.addr_cap i) x hx y hy z hz hs

theorem card : (P.cap T U).card =
    ∑ i, (if row i = 0 then b else a) * (if col i = 0 then l else k) * (P.addr i).card := by
  rw [cap, Finset.card_biUnion]
  · simp only [box, card_concatSet, part_card]
  · intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne (P.index_eq T U hx hy hy (funext fun s => zmod3_add_self_three (x s))).1

end Pattern
end TwoColourings
end TruthMines.Results.AffineCapSetBounds.SecantExtension
