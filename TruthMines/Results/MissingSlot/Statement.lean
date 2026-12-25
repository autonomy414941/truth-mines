module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Statements for Sharp Missing-Slot Bounds on Adaptive Proposals

Defines adaptive students (`Student`), permutation-input boards (`Board`, `Realizes`,
`draw`), single-cell tests (`Context`, `test`), majority votes (`votes`), conditional
multiset pairs (`ClassSample`, `Pairs`, `paired`), and the headline claims
`Claim.rank_extraction`, `Claim.common_distribution`, and `Claim.save_last`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MissingSlot

open Finset
open scoped Classical

abbrev Candidate (s : ℕ) := Fin (s + 1)
abbrev Order (s : ℕ) := Equiv.Perm (Candidate s)
abbrev Board (s : ℕ) (X : Type) := Fin s → Candidate s → X
abbrev Reply (s : ℕ) (W : Type) := Option (Fin s × (Candidate s → W))
abbrev Replies (s : ℕ) (W : Type) := Candidate s → Reply s W

variable {s : ℕ} {X W Ω : Type}

/-- Zero-based ranks. Each next proposal is computed using only the public
table and the earlier proposals with their replies. -/
structure Student (s : ℕ) (X W : Type) where
  next : (i : Candidate s) → Board s X →
    (Fin i.val → Candidate s × Reply s W) → Candidate s
  rank : Board s X → Replies s W → Order s
  plays : ∀ x y i, next i x (fun j =>
    let c := (rank x y).symm ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
    (c, y c)) = (rank x y).symm i

/-- The missing candidate has slot zero. Row `j` owns candidate `σ(j + 1)`. -/
def replies (σ : Order s) (w : X → W) (x : Board s X) : Replies s W :=
  fun c => Fin.cases none (fun j => some (j, w ∘ x j)) (σ.symm c)

/-- The rank at which the missing candidate is proposed. -/
def hit (S : Student s X W) (w : X → W) (σ : Order s) (x : Board s X) :
    Candidate s := S.rank x (replies σ w x) (σ 0)

/-- Row `j` has a positive at `σ(j + 1)` and negatives everywhere else. -/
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
the challenge is inserted. -/
inductive Context (s : ℕ) (X W : Type) where
  | constant (bit : Bool)
  | trial (j : Fin s) (a b : Candidate s) (x : Board s X) (r : Replies s W)
    (D : Finset (Candidate s × Bool))

def put (x : Board s X) (j : Fin s) (b : Candidate s) (u : X) : Board s X :=
  Function.update x j (Function.update (x j) b u)

/-- A single run against a fixed reply vector after replacing just one
public cell. -/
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

def votes {I : Type} (label : X → Bool) (P : I → X → Bool) (l : List I) (x : X) : ℕ :=
  (l.filter (fun i => P i x == label x)).length

/-- An integral weighting conditioned on one label. -/
abbrev ClassSample (u : X → ℕ) (label : X → Bool) (b : Bool) :=
  (x : X) × Fin (if b = label x then u x else 0)

abbrev Pairs (u : X → ℕ) (label : X → Bool) :=
  ClassSample u label false × ClassSample u label true

def paired (u : X → ℕ) (label : X → Bool) (z : Pairs u label) (b : Bool) : X :=
  if b then z.2.1 else z.1.1

def scale (s : ℕ) : ℕ := 2 * (s * (s + 1) + 1)

/-! ## Claims -/

/-- For every event `D` on ranks, the improvement over a uniform rank is
at most `s` times the largest distinguishing gap of a single-cell test. -/
def Claim.rank_extraction : Prop :=
  ∀ {s : ℕ} {X W Ω : Type} [Fintype Ω] [Nonempty Ω] (P : Ω → Bool → X)
    (S : Student s X W) (w : X → W) (D : Finset (Candidate s)) (δ : ℚ),
    (∀ ctx, rate P (test S ctx) true ≤ rate P (test S ctx) false + δ) →
    hitRate P S w D ≤ (D.card : ℚ) / (s + 1 : ℚ) + s * δ

/-- A single pair of class-conditional multisets works simultaneously for
all numbers of candidates, witness functions, and students whose one-cell
tests belong to the prescribed family. -/
def Claim.common_distribution : Prop :=
  ∀ {X : Type} [Fintype X] [Nonempty X] {I : Type}
    (label : X → Bool) (P : I → X → Bool) {K n : ℕ}, 2 ≤ K →
    Fintype.card X ≤ 2 ^ n → (∀ b, ∃ i, P i = fun _ => b) →
    (¬∃ l : List I, l.length = 2 * ((K ^ 2 - 1) * (n + 1)) ∧
      ∀ x, l.length < 2 * votes label P l x) →
    ∃ u : X → ℕ, Nonempty (Pairs u label) ∧
      ∀ (t : ℕ) (V : Type) (S : Student t X V),
        (∀ ctx, ∃ i, P i = test S ctx) → ∀ (w : X → V) (D : Finset (Candidate t)),
        hitRate (paired u label) S w D ≤
          (D.card : ℚ) / (t + 1 : ℚ) + t * (2 / ((K : ℚ) - 1))

/-- Any student guaranteed to save the last proposal on permutation
inputs gives a deterministic strict majority of fixed-context tests
which separates all positive and negative instances simultaneously. -/
def Claim.save_last : Prop :=
  ∀ {s : ℕ} {X W : Type} [Fintype X] [Nonempty X]
    {n : ℕ}, Fintype.card X ≤ 2 ^ n →
    ∀ (label : X → Bool) (w : X → W) (S : Student s X W),
    (∀ σ x, Realizes label σ x → (hit S w σ x).val < s) →
    ∃ l : List (Context s X W), l.length = 2 * ((scale s ^ 2 - 1) * (n + 1)) ∧
      ∀ x, l.length < 2 * votes label (test S) l x

end TruthMines.Results.MissingSlot
