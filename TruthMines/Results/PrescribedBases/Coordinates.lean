module

public import TruthMines.Results.PrescribedBases.Plan
public import TruthMines.Results.FixedOrderBases.Slots

/-! # Linear coordinates with one balancing row -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

/-- A position variable and one private variable per row type and bucket. -/
abbrev Input (q k : ℕ) := Option (Pos k × ZMod q)

/-- One balancing row. Each row type has a global row and k+1 rows per bucket. -/
abbrev Addr (q k : ℕ) := Option (Pos k × Row q k)

/-- After specifying positions and the slot, the remaining unknowns are the
last position and the private variables of the k+1 vertices. -/
abbrev Rect (q k : ℕ) := Option (Pos k × ZMod q × Pos k)

def blocks (q k : ℕ) := q * (k+1) + 1
def dim (q k : ℕ) := blocks q k * (k+1) + 1

variable {V S : Type} {q b k : ℕ}

lemma card_input [NeZero q] : Fintype.card (Input q k) = blocks q k := by
  simp [Input, Pos, ZMod.card, blocks, mul_comm]

lemma card_addr [NeZero q] : Fintype.card (Addr q k) = dim q k := by
  rw [Fintype.card_option, Fintype.card_prod, row_card]
  simp [Pos, dim, blocks, height, mul_comm]

def reserved (s : ZMod q) (j : Pos k) : Addr q k := some (j, some (s,none))

noncomputable def regular (s : ZMod q) : Rect q k → Addr q k
  | none => none
  | some (j,r,i) => some (j, useRow s r i)

namespace Plan

variable [Fintype V] [NeZero q] (D : Plan V S q b k)

noncomputable def tap (v : V) (j : Pos k) (r : ZMod q) : ℤ :=
  if j ≠ none ∧ (D.read r v).map Prod.snd = some j then 1 else 0

noncomputable def raw (v : V) (j : Pos k) : Row q k → Input q k → ℤ
  | none, u => u.elim 0 fun a => if j = a.1 then D.w v else 0
  | some (r,i), u =>
      (if u = some (j,r) then atop (mask (D.used r) D.w) D.d v i else 0) +
      (if u = none ∧ i = none then D.tap v j r else 0)

noncomputable def coef (v : V) : Addr q k → Input q k → ℤ
  | none, u => (if u = none then 1 else 0) - ∑ j, ∑ r, D.raw v j r u
  | some (j,r), u => D.raw v j r u

noncomputable def act (v : V) (x : Input q k → ℤ) (a : Addr q k) : ℤ :=
  ∑ u, D.coef v a u * x u

lemma balanced (v : V) (x : Input q k → ℤ) : ∑ a, D.act v x a = x none := by
  unfold act
  rw [sum_comm]
  have hc (u) : ∑ a, D.coef v a u = if u = none then 1 else 0 := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [coef, sub_add_cancel]
  simp_rw [← sum_mul, hc]
  simp

lemma global_row (v : V) (x : Input q k → ℤ) (j : Pos k) :
    D.act v x (some (j,none)) = ∑ r, D.w v * x (some (j,r)) := by
  rw [act, Fintype.sum_option, Fintype.sum_prod_type]
  simp [coef, raw, ite_mul]

lemma local_row (v : V) (x : Input q k → ℤ) (j : Pos k) (r : ZMod q) (i : Pos k) :
    D.act v x (some (j,some (r,i))) =
      atop (mask (D.used r) D.w) D.d v i * x (some (j,r)) +
      (if i = none then D.tap v j r * x none else 0) := by
  simp only [act, coef, raw, add_mul, sum_add_distrib, ite_mul, zero_mul,
    ite_and, sum_ite_eq', mem_univ, ite_true]

lemma at_edge {s : ZMod q} (hs : D.good s) (e : Fin b × S) (i j : Pos k)
    (x : Input q k → ℤ) :
    D.act (D.edge s e i) x (reserved s j) =
      if j ≠ none ∧ i = j then x none else 0 := by
  simp [reserved, D.local_row, atop, mask, D.incident hs e, tap, D.read_edge hs e, ite_mul]

end Plan

end TruthMines.Results.PrescribedBases
