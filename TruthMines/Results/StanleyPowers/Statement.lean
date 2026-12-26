module

public import TruthMines.Core.Combinatorics.StanleyDecomposition
public import TruthMines.Results.StanleyIdeal.Statement
public import Mathlib.Data.Fintype.Sum

/-!
# Statement: Stanley's inequality can fail for every positive power

Specification for `all_powers`.
-/

@[expose] public section

namespace TruthMines.Results.StanleyPowers

open Finset Core.Combinatorics StanleyIdeal

abbrev Vars (W : Type) := W ⊕ Bool

def pack {W : Type} (x : W → ℕ) (a b : ℕ) : Vars W → ℕ :=
  Sum.elim x (fun j => if j then b else a)

abbrev Chain (W : Type) := Finset Bool → Cochain W

def total {W : Type} [DecidableEq W] (f : Chain W) : Chain W :=
  fun y s => delta (f y) s + delta (fun z => f z s) y

def Supported {W : Type} (D : Finset Bool → Set (Finset W)) (T : Finset W) (E : Finset Bool)
    (k a : ℕ) (f : Chain W) : Prop :=
  ∀ y ⊆ E, ∀ s ⊆ T, s.card + y.card + a = k → s ∉ D y → f y s = 0

def ClosedAt {W : Type} [DecidableEq W] (T : Finset W) (E : Finset Bool) (k : ℕ) (f : Chain W) :
    Prop :=
  ∀ y ⊆ E, ∀ s ⊆ T, s.card + y.card = k + 1 → total f y s = 0

def PairExact {W : Type} [DecidableEq W] (D : Finset Bool → Set (Finset W)) (T : Finset W)
    (E : Finset Bool) (k : ℕ) : Prop :=
  ∀ f : Chain W, Supported D T E k 0 f → ClosedAt T E k f →
    ∃ g : Chain W, Supported D T E k 1 g ∧
      ∀ y ⊆ E, ∀ s ⊆ T, s.card + y.card = k → total g y s = f y s

def OutsideExact {W : Type} [DecidableEq W] (D : Finset Bool → Set (Finset W)) (T : Finset W)
    (E : Finset Bool) (k : ℕ) : Prop :=
  ∀ f : Chain W,
    (∀ y ⊆ E, ∀ s ⊆ T, s.card + y.card = k + 1 → s ∉ D y → total f y s = 0) →
      ∃ g : Chain W, ∀ y ⊆ E, ∀ s ⊆ T, s.card + y.card = k → s ∉ D y → total g y s = f y s

def strand {W : Type} [DecidableEq W] [Fintype W] (I : Set (Vars W → ℕ)) (u : W → ℕ)
    (v : Bool → ℕ) (y : Finset Bool) : Set (Finset W) :=
  {s | pack (u + flag s) (v false + flag y false) (v true + flag y true) ∈ I}

def IdealDepth {W : Type} [DecidableEq W] [Fintype W] (I : Set (Vars W → ℕ)) (r : ℕ) : Prop :=
  ∀ (T : Finset W) (E : Finset Bool) (u : W → ℕ) (v : Bool → ℕ),
    supp u ⊆ T → supp v ⊆ E → ∀ k : ℕ,
    k + Fintype.card W + 2 < T.card + E.card + r → PairExact (strand I u v) T E k

def QuotientDepth {W : Type} [DecidableEq W] [Fintype W] (I : Set (Vars W → ℕ)) (r : ℕ) : Prop :=
  ∀ (T : Finset W) (E : Finset Bool) (u : W → ℕ) (v : Bool → ℕ),
    supp u ⊆ T → supp v ⊆ E → ∀ k : ℕ,
    k + Fintype.card W + 2 < T.card + E.card + r → OutsideExact (strand I u v) T E k

/-- An unbounded gap, uniform in the power, on both sides of the
ideal sequence. The variable set is the sum of W and two fresh sites. -/
def Claim.all_powers : Prop :=
  ∀ k : ℕ,
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (I : Set (Vars W → ℕ)) (r : ℕ),
      I.Nonempty ∧ 0 ∉ I ∧ Upper I ∧ r + 1 ≤ Fintype.card W ∧
      ∀ m : ℕ, 0 < m →
        IdealDepth (ordinary I m) (r + 1) ∧ QuotientDepth (ordinary I m) r ∧
        (∃ P, Decomposes (ordinary I m) P) ∧
        (∃ Q, Decomposes (ordinary I m)ᶜ Q) ∧
        (∀ P, Decomposes (ordinary I m) P →
          ∃ p ∈ P, p.free.card + k < r + 1) ∧
        (∀ Q, Decomposes (ordinary I m)ᶜ Q →
          ∃ q ∈ Q, q.free.card + k < r)

end TruthMines.Results.StanleyPowers
