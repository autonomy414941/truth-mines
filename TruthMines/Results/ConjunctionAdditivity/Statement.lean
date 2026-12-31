module

public import TruthMines.Results.MultiplicativeComplexity.Statement
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Sharp conjunction-additivity thresholds for unrestricted XOR–AND circuits

The circuit model is the existing unrestricted `MultiplicativeComplexity.Circuit`:
arbitrary affine combinations and fanout are free, only binary AND gates are
counted, and later gates may use earlier nonlinear gate values.

For nonconstant scalar Boolean functions, adjoining a fresh literal is additive
when the essential linear input dimension is at least twice the gate count minus
three, or when the gate count is at most four. The explicit six-input function
below has ANF degree five, essential input dimension six, cost five, and saves
one gate for every positive number of fresh conjunction literals. It therefore
shows sharpness of both the rank threshold and the gate-count cutoff.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open TruthMines.Results.MultiplicativeComplexity

namespace TruthMines.Results.ConjunctionAdditivity

/-- Exact scalar multiplicative complexity in the already established circuit
model, not a restricted quadratic or formula model. -/
def HasExactMC {I : Type} [Fintype I] (g : (I → F) → F) (s : ℕ) : Prop :=
  MCLe (fun x (_ : Unit) => g x) s ∧
    ∀ C : Circuit I Unit, Computes C (fun x (_ : Unit) => g x) → s ≤ C.size

/-- The subspace of translation periods of a scalar Boolean function. Only
zero directional derivatives count, rather than all constant derivatives. -/
def periodSpace {n : ℕ} (g : (Fin n → F) → F) : Submodule F (Fin n → F) where
  carrier := {v | ∀ x, g (x + v) = g x}
  zero_mem' := by
    change ∀ x, g (x + 0) = g x
    simp
  add_mem' := by
    intro u v hu hv
    change ∀ x, g (x + u) = g x at hu
    change ∀ x, g (x + v) = g x at hv
    change ∀ x, g (x + (u + v)) = g x
    intro x
    rw [← add_assoc, hv, hu]
  smul_mem' := by
    intro a v hv
    have ha : a = 0 ∨ a = 1 := by
      revert a
      decide
    change ∀ x, g (x + v) = g x at hv
    change ∀ x, g (x + a • v) = g x
    rcases ha with rfl | rfl
    · simp
    · simpa using hv

/-- The essential linear input dimension, i.e. the codimension of the space of
translation periods. -/
def essentialRank {n : ℕ} (g : (Fin n → F) → F) : ℕ :=
  n - Module.finrank F (periodSpace g)

/-- Adjoin `m` independent fresh input coordinates and multiply them all with
the old function. -/
def conjunction {I : Type} (g : (I → F) → F) (m : ℕ) :
    (Sum I (Fin m) → F) → F :=
  fun x => g (fun i => x (Sum.inl i)) * ∏ j : Fin m, x (Sum.inr j)

/-- The coefficient of the square-free monomial supported on `s` in the
algebraic normal form, by Boolean-lattice Möbius inversion over `F`. -/
def anfCoefficient {n : ℕ} (g : (Fin n → F) → F) (s : Finset (Fin n)) : F :=
  ∑ t ∈ s.powerset, g (fun i => if i ∈ t then 1 else 0)

/-- Degree of the unique algebraic normal form, with degree zero for the
zero function. -/
def anfDegree {n : ℕ} (g : (Fin n → F) → F) : ℕ :=
  ((Finset.univ : Finset (Fin n)).powerset.filter
    (fun s => anfCoefficient g s ≠ 0)).sup Finset.card

/-- The six-input rank-six, degree-five conjunction counterexample. -/
def sharpFunction (x : Fin 6 → F) : F :=
  (1 + x 0 * x 1 * x 2) *
    (x 5 + (x 3 + x 0 * x 1) * (x 4 + x 0 * x 2))

/-- Single-literal conjunction additivity in the two sharp regimes.
The non-constant assumption is necessary (both constant functions have
zero AND complexity). The natural-number inequality avoids subtraction
underflow in the equivalent rank threshold. -/
def Claim.conjunction_additivity : Prop :=
  ∀ (n s : ℕ) (g : (Fin n → F) → F),
    (∃ x y, g x ≠ g y) →
    HasExactMC g s →
    (2 * s ≤ essentialRank g + 3 ∨ s ≤ 4) →
    HasExactMC (conjunction g 1) (s + 1)

/-- The explicit counterexample shows the necessity of the two sharp
thresholds, and gives the exact multiplicative complexity for any positive
number of independent fresh conjunction literals. -/
def Claim.sharp_counterexample : Prop :=
  anfDegree sharpFunction = 5 ∧
  essentialRank sharpFunction = 6 ∧
  HasExactMC sharpFunction 5 ∧
  ∀ m : ℕ, 1 ≤ m → HasExactMC (conjunction sharpFunction m) (m + 4)

end TruthMines.Results.ConjunctionAdditivity
