module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fintype.Pi

/-!
# Local scores on the wire space of XOR–AND circuits

The budget is the number of dimensions beyond the affine inputs. It bounds the
domain on which the score axioms are imposed. Locality bounds the dimension of
a subspace witnessing the score. These are independent parameters.
-/

@[expose] public section

namespace TruthMines.Results.BudgetedLocality

open Module Submodule

abbrev Bit := ZMod 2
abbrev Table (n : ℕ) := (Fin n → Bit) → Bit
abbrev Space (n : ℕ) := Submodule Bit (Table n)

variable {n : ℕ}

def input (i : Fin n) : Table n := fun x => x i

/-- The constant one and primary inputs, with all XORs available for free. -/
def base (n : ℕ) : Space n := span Bit (insert 1 (Set.range input))

def adjoin (V : Space n) (w : Table n) : Space n := V ⊔ span Bit {w}

/-- At most k dimensions in addition to the free affine inputs. -/
def Fits (k : ℕ) (V : Space n) : Prop :=
  base n ≤ V ∧ finrank Bit V ≤ finrank Bit (base n) + k

/-- An unrestricted computation. Each gate reads any two linear combinations
of all earlier wires and the free inputs. No earlier wire is discarded. -/
inductive Chain (n : ℕ) : ℕ → Space n → Prop
  | start : Chain n 0 (base n)
  | gate {k : ℕ} {V : Space n} {u v : Table n} :
      Chain n k V → u ∈ V → v ∈ V → Chain n (k + 1) (adjoin V (u * v))

def CostLE (f : Table n) (b : ℕ) : Prop :=
  ∃ k ≤ b, ∃ V, Chain n k V ∧ f ∈ V

/-- A monotone score with a local maximum witness, charged at most one per
AND. The axioms apply to *all* spaces in the budget, including unreachable
ones. Values off this domain are immaterial. -/
structure Local (r b : ℕ) (p : Space n → ℕ) : Prop where
  zero : p (base n) = 0
  mono : ∀ {U V}, Fits b U → Fits b V → U ≤ V → p U ≤ p V
  witness : ∀ {V}, Fits b V → ∃ U, Fits r U ∧ U ≤ V ∧ p V ≤ p U
  step : ∀ {V u v}, Fits b V → Fits b (adjoin V (u * v)) →
    u ∈ V → v ∈ V → p (adjoin V (u * v)) ≤ p V + 1

/-- An affine selection tree over the contents of P. At each layer the
two arbitrary coefficient tables are joined as g + x h. The same selector
list is used throughout. In particular every address lookup with leaves in P
belongs to this space. -/
def layer (P : Space n) : List (Table n) → Space n
  | [] => P
  | x :: xs =>
    let W := layer P xs
    W ⊔ W.map (LinearMap.mul Bit (Table n) x)

/-- Charge the current output width up to r, then double the width. -/
def price (r : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => price r k (2 * m) + min r m

/-- Even with a shared circuit prefix, the cost of m selected outputs is
capped by the sum of the layer widths clipped at r. Width is measured
relative to the prefix. The entire selector space may exceed the budget. -/
def Claim.selectors : Prop :=
  ∀ (n r b : ℕ), r + 2 ≤ b → ∀ p : Space n → ℕ, Local r b p →
    ∀ (t : ℕ) (P : Space n), t ≤ b → Chain n t P →
    ∀ xs : List (Table n), (∀ x ∈ xs, x ∈ base n) →
    ∀ (V : Space n) (m : ℕ), Fits b V → V ≤ layer P xs →
      finrank Bit (V ⊔ P : Space n) ≤ finrank Bit P + m →
        p V ≤ t + price r xs.length m

/-- Two spare dimensions imply a universal linear-in-n ceiling, even for
scores chosen separately for each target. -/
def Claim.ceiling : Prop :=
  ∀ (n r b : ℕ), r + 2 ≤ b → ∀ p : Space n → ℕ, Local r b p →
    ∀ V, Fits b V → p V ≤ (n - 1) * r

/-- After three spare dimensions, increasing the budget does not restrict
which scores can occur. The same extension works for all larger domains. -/
def Claim.extension : Prop :=
  ∀ (n r b : ℕ), r + 3 ≤ b → ∀ p : Space n → ℕ, Local r b p →
    ∃ q : Space n → ℕ, (∀ c : ℕ, Local r c q) ∧ ∀ V, Fits b V → q V = p V

def indicator (S : Finset (Fin n → Bit)) : Table n :=
  fun x => if x ∈ S then 1 else 0

/-- No algorithm for the support is assumed. In particular the hash
decoder need not have a small circuit. -/
def Claim.sparse : Prop :=
  ∀ (n r b w : ℕ), r + 3 ≤ b → ∀ p : Space n → ℕ, Local r b p →
    ∀ S : Finset (Fin n → Bit), S.card ≤ 2 ^ w →
      p (adjoin (base n) (indicator S)) ≤ n + 2 * w * r

/-- With at most one spare dimension the method is complete up to budget.
The same score works simultaneously for every output and threshold. -/
def Claim.exact : Prop :=
  ∀ (n r b : ℕ), 1 ≤ r → b ≤ r + 1 → 1 ≤ b →
    ∃ p : Space n → ℕ, Local r b p ∧
      ∀ (f : Table n) (k : ℕ), k ≤ b → (p (adjoin (base n) f) ≤ k ↔ CostLE f k)

/-- Any score satisfying the stated hypotheses gives valid lower bounds. -/
def Claim.sound : Prop :=
  ∀ (n r b : ℕ) (p : Space n → ℕ), Local r b p → 1 ≤ b →
    ∀ (f : Table n) (k : ℕ), k ≤ b → CostLE f k → p (adjoin (base n) f) ≤ k

end TruthMines.Results.BudgetedLocality
