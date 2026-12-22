import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A missing candidate among s + 1 possible proposals

In a promised input each of s rows owns a different candidate.
The only winning proposal is the omitted candidate. On a failure the
student is told the owner's row and sees all witnesses for that row.
The public table is visible from the start. This is the disjoint-disjunction
search game from the accompanying note, restricted to permutation inputs.
-/

set_option autoImplicit false

namespace TruthMines.MissingSlot

open Finset
open scoped Classical

abbrev Candidate (s : ℕ) := Fin (s + 1)
abbrev Order (s : ℕ) := Equiv.Perm (Candidate s)
abbrev Board (s : ℕ) (X : Type) := Fin s → Candidate s → X
abbrev Reply (s : ℕ) (W : Type) := Option (Fin s × (Candidate s → W))
abbrev Replies (s : ℕ) (W : Type) := Candidate s → Reply s W

variable {s : ℕ} {X W Ω : Type}

/-- Zero-based ranks. Each next proposal is computed using only the public
table and the earlier proposals with their replies. The permutation records
the outcome of this run, including arbitrary unused proposals after success. -/
structure Student (s : ℕ) (X W : Type) where
  next : (i : Candidate s) → Board s X →
    (Fin i.val → Candidate s × Reply s W) → Candidate s
  rank : Board s X → Replies s W → Order s
  plays : ∀ x y i, next i x (fun j =>
    let c := (rank x y).symm ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
    (c, y c)) = (rank x y).symm i

/-- A fixed proposal order, including the exhaustive upper bound. -/
def fixedOrder (o : Order s) : Student s X W where
  next i _ _ := o.symm i
  rank _ _ := o
  plays _ _ _ := rfl

/-- The missing candidate has slot zero. Row j owns candidate σ(j+1). -/
def replies (σ : Order s) (w : X → W) (x : Board s X) : Replies s W :=
  fun c => Fin.cases none (fun j => some (j, w ∘ x j)) (σ.symm c)

/-- The rank at which the missing candidate is proposed. -/
def hit (S : Student s X W) (w : X → W) (σ : Order s) (x : Board s X) :
    Candidate s := S.rank x (replies σ w x) (σ 0)

/-- Row j has a positive at σ(j+1) and negatives everywhere else. -/
def Realizes (label : X → Bool) (σ : Order s) (x : Board s X) : Prop :=
  ∀ j c, label (x j c) = decide (σ j.succ = c)

/-- Product sampling with an arbitrary (possibly coupled) pair of
class-conditional samples at each position, using independent seeds. -/
def draw (P : Ω → Bool → X) (σ : Order s) (z : Board s Ω) : Board s X :=
  fun j c => P (z j c) (decide (σ j.succ = c))

/-- The first of two candidates and its time, observable before either reply. -/
def race (o : Order s) (a b : Candidate s) : Candidate s × Bool :=
  (min (o a) (o b), decide (o a < o b))

/-- Advice for a one-input binary test. The entire context is fixed before
the challenge is inserted. It contains no functions of the challenge. -/
inductive Context (s : ℕ) (X W : Type) where
  | constant (bit : Bool)
  | trial (j : Fin s) (a b : Candidate s) (x : Board s X) (r : Replies s W)
    (D : Finset (Candidate s × Bool))

def put (x : Board s X) (j : Fin s) (b : Candidate s) (u : X) : Board s X :=
  Function.update x j (Function.update (x j) b u)

/-- A single run against a fixed reply vector after replacing just one
public cell. In particular the test takes no label or witness oracle. -/
def test (S : Student s X W) (ctx : Context s X W) (u : X) : Bool :=
  match ctx with
  | .constant b => b
  | .trial j a b x r D => decide (race (S.rank (put x j b u) r) a b ∈ D)

def avg {I : Type} [Fintype I] (f : I → ℚ) : ℚ :=
  (∑ i, f i) / Fintype.card I

def rate [Fintype Ω] (P : Ω → Bool → X) (f : X → Bool) (b : Bool) : ℚ :=
  avg fun z => if f (P z b) then 1 else 0

def hitRate [Fintype Ω] (P : Ω → Bool → X) (S : Student s X W) (w : X → W)
    (D : Finset (Candidate s)) : ℚ :=
  avg fun σ : Order s => avg fun z : Board s Ω =>
    if hit S w σ (draw P σ z) ∈ D then 1 else 0

end TruthMines.MissingSlot
