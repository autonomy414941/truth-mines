module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.Lattice.Nat

/-!
# Definitions and Claims for Sperner Capacity of Alternating Odd Cycles

Defines transitive clique codes and numbers of directed OR powers (`TransitiveCode`,
`transitiveNumber`), the directed generalized Mycielskian `mycielski r` on `Vertex r`, and
non-logarithmic Sperner capacity (`rate`, `spernerCapacity`), matching Csonka and Simonyi
(Definitions 8, 9, 10, 12 and Section 5, Problem 3).
-/

@[expose] public noncomputable section

open Filter Real
open scoped Topology Classical

namespace TruthMines.Combinatorics.SpernerCapacity

/-- Existence of a linearly ordered transitive clique of size `n` in the `d`-th directed OR power
of `D`. -/
def TransitiveCode {V : Type} (D : V → V → Prop) (d n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : LinearOrder I) (w : I → Fin d → V),
    Fintype.card I = n ∧ ∀ i j, i < j → ∃ t, D (w i t) (w j t)

/-- Transitive clique number of the `d`-th directed OR power of `D`. -/
def transitiveNumber {V : Type} (D : V → V → Prop) (d : ℕ) : ℕ :=
  sSup {n | TransitiveCode D d n}

/-- The `r` levels of two vertices and the apex. -/
abbrev Vertex (r : ℕ) := Option (Fin 2 × Fin r)

/-- The directed generalized Mycielskian `M_r(T_2)` of Definition 12.
The two arcs incident to the apex point away from it. -/
def mycielski (r : ℕ) : Vertex r → Vertex r → Prop
  | none, some (_, j) => j.val + 1 = r
  | some (u, i), some (v, j) => u < v ∧
      ((i.val = 0 ∧ j.val = 0) ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val)
  | _, none => False

/-- Root of the transitive clique number of the `d`-th directed OR power. -/
def rate {V : Type} (D : V → V → Prop) (d : ℕ) : ℝ :=
  (transitiveNumber D d : ℝ) ^ (d : ℝ)⁻¹

/-- Non-logarithmic Sperner capacity, Definition 10. -/
def spernerCapacity {V : Type} (D : V → V → Prop) : ℝ :=
  limUnder atTop (rate D)

/-- Convergence of the `d`-th root of the transitive clique number to `spernerCapacity D`. -/
def Claim.tendsto_capacity : Prop :=
  ∀ {V : Type} {D : V → V → Prop} [Fintype V] [Nonempty V],
    (∀ x, ¬ D x x) → Tendsto (rate D) atTop (𝓝 (spernerCapacity D))

/-- Each finite-power root lower-bounds the Sperner capacity. -/
def Claim.rate_le : Prop :=
  ∀ {V : Type} {D : V → V → Prop} [Fintype V] [Nonempty V],
    (∀ x, ¬ D x x) → ∀ {d : ℕ}, 0 < d → rate D d ≤ spernerCapacity D

/-- At `r = s + 2` levels, the `(2 · 3^s)`-th directed OR power contains a transitive clique of
size at least `2^(2 · 3^s) + 1`. -/
def Claim.finite_bound : Prop :=
  ∀ s : ℕ, 2 ^ (2 * 3 ^ s) + 1 ≤ transitiveNumber (mycielski (s + 2)) (2 * 3 ^ s)

/-- Csonka and Simonyi, Section 5, Problem 3: `C_Sp(M_r(T_2)) > 2` for every `r ≥ 2`. -/
def Claim.alternating : Prop :=
  ∀ r : ℕ, 2 ≤ r → 2 < spernerCapacity (mycielski r)

end TruthMines.Combinatorics.SpernerCapacity
