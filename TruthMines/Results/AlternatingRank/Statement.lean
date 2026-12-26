module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic

/-!
# Parity Decision Trees and Alternating Rank — Statements

Core definitions (`Bit`, `Bits`, `delta`, `diff`, `Degree`, `deriv`, `applyList`, `gram`,
`signBit`, `xorTable`, `Tree`, `Tree.run`, `Tree.depth`) and the main parity-tree depth claim.
-/

@[expose] public section

open Matrix

namespace TruthMines.AlternatingRank

abbrev Bit := ZMod 2
abbrev Bits (ι : Type*) := ι → Bit

section Difference

variable {ι : Type*}

def delta (a : Bits ι) (f : Bits ι → Bit) : Bits ι → Bit := fun x => f (x+a) + f x

def diff : List (Bits ι) → (Bits ι → Bit) → Bits ι → Bit
  | [], f => f
  | a :: l, f => delta a (diff l f)

/-- Degree at most d over the binary field, equivalently the (d+1)-fold
additive derivatives all vanish. -/
def Degree (f : Bits ι → Bit) (d : ℕ) : Prop :=
  ∀ l : List (Bits ι), l.length = d+1 → diff l f = 0

end Difference

section Operator

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def deriv (u : ι → R) (f : Bits ι → R) (x : Bits ι) :=
  ∑ i, u i * (f (x + Pi.single i 1) + f x)

def applyList : List (ι → R) → (Bits ι → R) → Bits ι → R
  | [], f => f
  | u :: l, f => deriv u (applyList l f)

def gram (f : Bits ι → R) (l : List (ι → R)) : Matrix ι ι R :=
  Matrix.of fun i j => applyList l (deriv (Pi.single i 1) (deriv (Pi.single j 1) f)) 0

end Operator

noncomputable section XorRank

def signBit (a : Bit) : ℝ := if a = 0 then 1 else -1

variable {ι : Type*}

def xorTable (f : Bits ι → Bit) : Matrix (Bits ι) (Bits ι) ℝ :=
  of fun x y => signBit (f (x+y))

end XorRank

/-- Each internal node queries one binary linear functional. -/
inductive Tree (ι : Type*) where
  | leaf (a : Bit)
  | ask (q : Bits ι →ₗ[Bit] Bit) (children : Bit → Tree ι)

section TreeOps

variable {ι : Type*}

def Tree.run : Tree ι → Bits ι → Bit
  | .leaf a, _ => a
  | .ask q t, x => (t (q x)).run x

def Tree.depth : Tree ι → ℕ
  | .leaf _ => 0
  | .ask _ t => max (t 0).depth (t 1).depth + 1

end TreeOps

end TruthMines.AlternatingRank

namespace TruthMines.Results.AlternatingRank.Claim

open TruthMines.AlternatingRank

universe u_1

/-- For binary degree at most `k + 2` and real XOR sign rank `r`, the worst-case parity query
depth is at most `1 + 2 (32/3)^⌊k/2⌋ 4^(k mod 2) ⌈log₂ r⌉`. -/
def parity_tree : Prop :=
  ∀ {ι : Type u_1} [Fintype ι] [DecidableEq ι] (k : ℕ) (f : Bits ι → Bit) (_h : Degree f (k+2)),
    ∃ t : AlternatingRank.Tree ι, (∀ x, t.run x = f x) ∧
      3^(k/2) * t.depth ≤ 3^(k/2) +
        2 * 32^(k/2) * 4^(k%2) * Nat.clog 2 (xorTable f).rank

end TruthMines.Results.AlternatingRank.Claim
