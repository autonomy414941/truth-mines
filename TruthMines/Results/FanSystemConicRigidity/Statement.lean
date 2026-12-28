module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Basic

/-!
# Statements for Sharp Geometric Rigidity of Fan's System `D_2^{(1)}(H)`

Defines the shared ternary determinant, 6-arc, conic, and Fan `D_2^{(1)}` kernel vocabulary
and the headline claim:

* `Claim.fanSystemD21ConicRigidity`
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.FanSystemConicRigidity

section Det3AndConics

variable {K : Type*} [CommRing K]

/-- Explicit `3 × 3` determinant of three vectors in `K³`. -/
def det3 (a b c : Fin 3 → K) : K :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

/-- A 6-arc in `PG(2, K)`: any three distinct vectors are linearly independent. -/
def IsArc6 (v : Fin 6 → Fin 3 → K) : Prop :=
  ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k → det3 (v i) (v j) (v k) ≠ 0

/-- A homogeneous degree-2 polynomial (ternary quadratic form) in three coordinates. -/
structure QuadForm3 (R : Type*) where
  q00 : R
  q11 : R
  q22 : R
  q01 : R
  q02 : R
  q12 : R

/-- Evaluation of a ternary quadratic form at a vector `u : Fin 3 → R`. -/
def QuadForm3.eval (Q : QuadForm3 K) (u : Fin 3 → K) : K :=
  Q.q00 * u 0 ^ 2 + Q.q11 * u 1 ^ 2 + Q.q22 * u 2 ^ 2 +
    Q.q01 * u 0 * u 1 + Q.q02 * u 0 * u 2 + Q.q12 * u 1 * u 2

/-- A ternary quadratic form is nonzero when at least one coefficient is nonzero. -/
def QuadForm3.Nonzero (Q : QuadForm3 K) : Prop :=
  Q.q00 ≠ 0 ∨ Q.q11 ≠ 0 ∨ Q.q22 ≠ 0 ∨ Q.q01 ≠ 0 ∨ Q.q02 ≠ 0 ∨ Q.q12 ≠ 0

/-- Six points in `PG(2, K)` lie on a conic if some nonzero ternary quadratic form vanishes on
all six of them. -/
def LiesOnConic (v : Fin 6 → Fin 3 → K) : Prop :=
  ∃ Q : QuadForm3 K, Q.Nonzero ∧ ∀ i : Fin 6, Q.eval (v i) = 0

end Det3AndConics

section FanSystemDefinitions

variable {K : Type*} [CommRing K]

/-- A skew-symmetric `6 × 6` array with zero diagonal. -/
def IsSkew6 (x : Fin 6 → Fin 6 → K) : Prop :=
  (∀ i : Fin 6, x i i = 0) ∧ (∀ i j : Fin 6, x j i = -x i j)

/-- Entry `x_{i, j} * det(v_u, v_i, v_j)` of Fan's system `D_2^{(1)}(v)`.
For skew-symmetric `x`, this is symmetric in `(i, j)`. -/
def fanEntry (v : Fin 6 → Fin 3 → K) (x : Fin 6 → Fin 6 → K) (u i j : Fin 6) : K :=
  x i j * det3 (v u) (v i) (v j)

/-- Membership in `ker D_2^{(1)}(v)` (skew-symmetric encoding): for every `u` and every
2-matching `{(a, b), (c, d)}` on four distinct vertices disjoint from `u`, the alternating
transversal sum vanishes. -/
def InFanKernelD21 (v : Fin 6 → Fin 3 → K) (x : Fin 6 → Fin 6 → K) : Prop :=
  IsSkew6 x ∧
    ∀ u a b c d : Fin 6,
      a ≠ u → b ≠ u → c ≠ u → d ≠ u →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      fanEntry v x u a c - fanEntry v x u a d - fanEntry v x u b c + fanEntry v x u b d = 0

end FanSystemDefinitions

end TruthMines.FanSystemConicRigidity

namespace TruthMines.Results.FanSystemConicRigidity

open TruthMines.FanSystemConicRigidity

/-- Sharp geometric conic rigidity of Fan's reduced matching system `D_2^{(1)}(H)` on planar
six-arcs over any field with `(2 : K) ≠ 0`, and its exact biconditional conic characterization
in characteristic three. -/
def Claim.fanSystemD21ConicRigidity : Prop :=
  (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
    ∀ (v : Fin 6 → Fin 3 → K), IsArc6 v →
      ∀ (x : Fin 6 → Fin 6 → K), InFanKernelD21 v x →
        (∃ i j : Fin 6, x i j ≠ 0) → LiesOnConic v) ∧
  (∀ (K : Type) [Field K] [CharP K 3] (v : Fin 6 → Fin 3 → K), IsArc6 v →
    ((∃ x : Fin 6 → Fin 6 → K, InFanKernelD21 v x ∧ ∃ i j : Fin 6, x i j ≠ 0) ↔
      LiesOnConic v))

end TruthMines.Results.FanSystemConicRigidity
