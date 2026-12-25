module

public import TruthMines.Results.BinarySinkReset.Tail

@[expose] public section

/-!
# An eight-bit potential for the entrance

The potential depends only on the occupied control states and a sign.
Charge B one unit. Charge A zero when the sign is positive (false),
two when it is negative (true). The sign changes on B. In either
orientation we can afford four units per point removed, with at most
a bounded loss due to endpoint potentials. Both possible inputs from
the corridor are allowed in every local inequality.

The table is a solution of difference constraints. Draw one edge per
possible step with weight equal to charge minus four times the number
removed, and an edge of weight five for changing the sign alone.
Shortest distances from an extra vertex joined to all vertices at cost
zero, shifted up by 16, give the entries below. Only the inequalities
are needed and they are checked directly by the Lean kernel.
-/

namespace TruthMines.Results.BinarySinkReset

structure Bits where
  x0 : Bool
  x1 : Bool
  x2 : Bool
  x3 : Bool
  x4 : Bool
  x5 : Bool
  x6 : Bool
  x7 : Bool

namespace Bits

def move (s : Bits) (z : Bool) : Bits :=
  ⟨false,s.x1,s.x6,s.x3,z,s.x5,s.x2,s.x4⟩

def flip (s : Bits) : Bits :=
  ⟨s.x1,s.x2,s.x3,s.x0,s.x6,s.x4,s.x7,s.x5⟩

def pick (a b c d : Bool)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ) :=
  if d then
    if c then
      if b then (if a then v15 else v14) else (if a then v13 else v12)
    else
      if b then (if a then v11 else v10) else (if a then v9 else v8)
  else
    if c then
      if b then (if a then v7 else v6) else (if a then v5 else v4)
    else
      if b then (if a then v3 else v2) else (if a then v1 else v0)

def value (s : Bits) (h : Bool) : ℕ :=
  let row := pick s.x0 s.x1 s.x2 s.x3
  let table := pick s.x4 s.x5 s.x6 s.x7
  if h then table
    (row 1 3 3 7 1 7 5 9 5 7 11 15 5 11 13 16)
    (row 1 7 5 11 1 9 5 13 5 11 11 15 5 13 13 16)
    (row 1 3 3 7 1 7 5 9 5 7 14 16 5 11 14 16)
    (row 1 7 5 11 1 9 5 13 5 11 14 16 5 13 14 16)
    (row 1 3 3 7 5 7 5 9 5 7 13 16 9 11 14 16)
    (row 3 7 7 11 5 9 7 13 7 11 13 16 9 13 14 16)
    (row 1 3 3 7 5 7 5 9 5 7 14 16 9 11 14 16)
    (row 3 7 7 11 5 9 7 13 7 11 14 16 9 13 14 16)
    (row 3 3 5 7 5 11 9 11 7 7 11 15 9 15 13 16)
    (row 3 7 7 11 5 11 9 13 7 11 11 15 9 15 13 16)
    (row 3 3 5 7 5 11 9 11 7 9 14 16 9 15 14 16)
    (row 3 7 7 11 5 11 9 13 7 11 14 16 9 15 14 16)
    (row 3 3 5 7 7 11 9 11 7 7 13 16 11 15 14 16)
    (row 3 7 7 11 7 11 9 13 7 11 13 16 11 15 14 16)
    (row 3 3 5 7 7 11 9 11 7 9 14 16 11 15 14 16)
    (row 3 7 7 11 7 11 9 13 7 11 14 16 11 15 14 16)
  else table
    (row 0 4 2 6 2 12 6 14 4 8 6 10 4 16 8 16)
    (row 0 4 2 6 2 14 6 15 4 8 6 10 4 16 8 16)
    (row 2 6 2 6 4 12 6 14 8 12 10 14 8 16 10 16)
    (row 2 8 2 8 4 14 6 15 8 12 10 14 8 16 10 16)
    (row 2 6 6 10 8 12 10 14 4 8 8 12 8 16 12 16)
    (row 2 6 6 10 8 14 10 15 4 8 8 12 8 16 12 16)
    (row 4 8 6 10 8 12 10 14 8 12 10 14 12 16 12 16)
    (row 4 8 6 10 8 14 10 15 8 12 10 14 12 16 12 16)
    (row 0 4 2 6 2 15 6 15 4 8 6 10 4 16 8 16)
    (row 0 4 2 6 2 15 6 15 4 8 6 10 4 16 8 16)
    (row 2 6 2 6 4 15 6 15 8 12 10 14 8 16 10 16)
    (row 2 8 2 8 4 15 6 15 8 12 10 14 8 16 10 16)
    (row 2 6 6 10 8 15 10 15 4 8 8 12 8 16 12 16)
    (row 2 6 6 10 8 15 10 15 4 8 8 12 8 16 12 16)
    (row 4 8 6 10 8 15 10 15 8 12 10 14 12 16 12 16)
    (row 4 8 6 10 8 15 10 15 8 12 10 14 12 16 12 16)

abbrev Valid (s : Bits) :=
  ∀ h : Bool, s.value h ≤ 16 ∧ s.value h ≤ s.value (!h) + 5 ∧
    s.flip.value (!h) ≤ s.value h + 1 ∧
    ∀ z : Bool, (s.move z).value h + (if s.x0 then 4 else 0) ≤
      s.value h + (if h then 2 else 0)

set_option maxHeartbeats 1500000 in
theorem valid (s : Bits) : Valid s := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := s
  revert a b c d e f g h
  decide +kernel

end Bits

end TruthMines.Results.BinarySinkReset
