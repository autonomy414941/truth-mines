module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

/-!
# Statement: The bounded-degree Boolean promise CSP dichotomy

States `Claim.bounded_degree_lists` and `Claim.boolean_pcsp_alternative`:
for Boolean operations and promise constraint templates of uniformly bounded
`𝔽₂`-algebraic degree, either there is a symmetric polymorphism at every odd
arity or the polymorphisms admit bounded coordinate lists with adjacent overlap
along every chain of bounded length.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors

open Finset

abbrev Bit := ZMod 2
abbrev Op (I : Type) := (I → Bit) → Bit

def diff {V : Type} [AddCommGroup V] (u : V) (f : V → Bit) : V → Bit :=
  fun x => f (x + u) + f x

/-- Boolean algebraic degree strictly less than the index, by iterated differences. -/
def Low {V : Type} [AddCommGroup V] : ℕ → (V → Bit) → Prop
  | 0, f => ∀ x, f x = 0
  | n + 1, f => ∀ u, Low n (diff u f)

def iv (x : Bit) : ℤ := if x = 0 then 0 else 1

def wt {J : Type} [Fintype J] (x : J → Bit) : ℤ := ∑ j, iv (x j)

def Sym {I : Type} (k : ℕ) (f : Op I) : Prop :=
  ∃ p : I → Fin k, ∀ x y, wt x = wt y → f (x ∘ p) = f (y ∘ p)

abbrev Lists := ∀ n : ℕ, Op (Fin n) → Finset (Fin n)

def Bounded (L : Lists) (b : ℕ) := ∀ n f, (L n f).card ≤ b

/-- Some adjacent arrow of every length-`n` chain hits the next list. -/
def Overlap (L : Lists) (n : ℕ) (a : ℕ → ℕ) (f : ∀ i, Op (Fin (a i)))
    (p : ∀ i, Fin (a i) → Fin (a (i + 1))) : Prop :=
  ∃ i < n, ∃ u ∈ L (a i) (f i), p i u ∈ L (a (i + 1)) (f (i + 1))

def Chain (n : ℕ) (a : ℕ → ℕ) (f : ∀ i, Op (Fin (a i)))
    (p : ∀ i, Fin (a i) → Fin (a (i + 1))) : Prop :=
  ∀ i < n, ∀ x, f (i + 1) x = f i (x ∘ p i)

/-- Algebraic normal form over `𝔽₂` with every monomial of size at most `d`. -/
def DegreeLE {I : Type} (d : ℕ) (f : Op I) : Prop :=
  ∃ S : Finset (Finset I), (∀ s ∈ S, s.card ≤ d) ∧ ∀ x, f x = ∑ s ∈ S, ∏ i ∈ s, x i

/-- A finite Boolean promise constraint language. -/
structure Template where
  size : ℕ
  arity : Fin size → ℕ
  strict : ∀ j, Set (Fin (arity j) → Bit)
  weak : ∀ j, Set (Fin (arity j) → Bit)

namespace Template

variable (P : Template)

/-- Coordinatewise application sends lists of strict tuples to weak tuples. -/
def Pol {n : ℕ} (f : Op (Fin n)) : Prop :=
  ∀ j, ∀ T : Fin n → Fin (P.arity j) → Bit, (∀ i, T i ∈ P.strict j) →
    (fun r => f (fun i => T i r)) ∈ P.weak j

def AllOdd : Prop :=
  ∀ k : ℕ, Odd k → ∃ f : Op (Fin k), P.Pol f ∧ ∀ x y, wt x = wt y → f x = f y

def Layered : Prop :=
  ∃ B N : ℕ, 0 < N ∧ ∃ L : Lists, Bounded L B ∧
    ∀ a f p, Chain N a f p → 0 < a 0 → P.Pol (f 0) → Overlap L N a f p

end Template

/-- Uniform in the operation, the minion, and the arities. Only the first
operation of the chain needs to be tested. -/
def Claim.bounded_degree_lists : Prop :=
  ∀ (d : ℕ) {k : ℕ}, Odd k →
    ∃ B N : ℕ, 0 < N ∧ ∃ L : Lists, Bounded L B ∧
      ∀ a f p, Chain N a f p → Low (d + 1) (f 0) → ¬ Sym k (f 0) → Overlap L N a f p

/-- The structural dichotomy for Boolean promise templates of bounded `𝔽₂` degree. -/
def Claim.boolean_pcsp_alternative : Prop :=
  ∀ (P : Template) (d : ℕ),
    (∀ n : ℕ, 0 < n → ∀ f : Op (Fin n), P.Pol f → DegreeLE d f) →
    (P.Layered ↔ ¬ P.AllOdd)

end TruthMines.Results.BooleanMinors
