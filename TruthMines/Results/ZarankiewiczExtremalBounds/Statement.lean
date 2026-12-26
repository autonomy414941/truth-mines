module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

/-!
# Statements for Extremal Bounds on Zarankiewicz's Problem (`z(n; 2)` and `z(29; 3)`)

Declares the binary-matrix, rectangle-free, `K_{3,3}`-free, unstratified flow-relaxation,
and circulant vocabulary and the eight settled claims.
-/

@[expose] public section

namespace TruthMines.Results.ZarankiewiczExtremalBounds

open Finset

/-- An `n × n` binary (`0`-`1`) matrix represented as a Boolean predicate on `Fin n × Fin n`. -/
abbrev BinaryMatrix (n : ℕ) : Type := Fin n → Fin n → Bool

/-- A binary matrix is rectangle-free (`K_{2,2}`-free) if no two distinct rows share `true` entries
in two distinct columns. -/
def RectangleFree {n : ℕ} (M : BinaryMatrix n) : Prop :=
  ∀ rA rB : Fin n, rA ≠ rB →
    ∀ cA cB : Fin n, cA ≠ cB →
      ¬(M rA cA = true ∧ M rA cB = true ∧ M rB cA = true ∧ M rB cB = true)

/-- A binary matrix is `K_{3,3}`-free if no three rows and three columns form an all-`true`
`3 × 3` submatrix. -/
def K3_3Free {n : ℕ} (M : BinaryMatrix n) : Prop :=
  ¬∃ (R C : Finset (Fin n)), R.card = 3 ∧ C.card = 3 ∧
    ∀ r ∈ R, ∀ c ∈ C, M r c = true

/-- Total number of `true` entries in `M`. -/
def totalOnes {n : ℕ} (M : BinaryMatrix n) : ℕ :=
  (univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = true)).card

/-- Proposition asserting `z(n; 2) ≤ B`: every rectangle-free `n × n` binary matrix has at most
`B` ones. -/
def ZarankiewiczRectangleFreeUpper (n B : ℕ) : Prop :=
  ∀ M : BinaryMatrix n, RectangleFree M → totalOnes M ≤ B

/-- Proposition asserting `z(n; 2) ≥ B`: there exists a rectangle-free `n × n` binary matrix with
at least `B` ones. -/
def ZarankiewiczRectangleFreeLower (n B : ℕ) : Prop :=
  ∃ M : BinaryMatrix n, RectangleFree M ∧ B ≤ totalOnes M

def listGetNat : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetNat xs k

/-- Non-negative integer degree-histogram and degree-incidence flow data `(nr, nc, flow)`
for the unstratified coupled neighborhood-load relaxation at order `n`, weight `T`, and
degree horizon `K`. -/
structure UnstratifiedFlowWitness where
  nr   : List ℕ
  nc   : List ℕ
  flow : List (List ℕ)

def listGetRow : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => listGetRow rs k

def flowEntry (w : UnstratifiedFlowWitness) (i j : ℕ) : ℕ :=
  listGetNat (listGetRow w.flow i) j

/-- Propositional specification of the unstratified pair-capacity, flow-conservation, and
two-sided neighborhood-load relaxation over `range K`. -/
def IsValidUnstratifiedFlow (n T K : ℕ) (w : UnstratifiedFlowWitness) : Prop :=
  (∑ i ∈ range K, listGetNat w.nr i = n) ∧
  (∑ j ∈ range K, listGetNat w.nc j = n) ∧
  (∑ i ∈ range K, i * listGetNat w.nr i = T) ∧
  (∑ j ∈ range K, j * listGetNat w.nc j = T) ∧
  (∑ i ∈ range K, i * (i - 1) * listGetNat w.nr i ≤ n * (n - 1)) ∧
  (∑ j ∈ range K, j * (j - 1) * listGetNat w.nc j ≤ n * (n - 1)) ∧
  (∀ i ∈ range K, ∑ j ∈ range K, flowEntry w i j = i * listGetNat w.nr i) ∧
  (∀ j ∈ range K, ∑ i ∈ range K, flowEntry w i j = j * listGetNat w.nc j) ∧
  (∀ i ∈ range K, ∑ j ∈ range K, j * flowEntry w i j ≤ ((n - 1) + i) * listGetNat w.nr i) ∧
  (∀ j ∈ range K, ∑ i ∈ range K, i * flowEntry w i j ≤ ((n - 1) + j) * listGetNat w.nc j)

/-- The `n × n` circulant binary matrix associated to a cyclic connection set `S ⊆ ZMod n`,
with `(r, c)` entry `true` iff `(c - r : ZMod n) ∈ S`. -/
def circulantMatrix (n : ℕ) (S : Finset (ZMod n)) : BinaryMatrix n :=
  fun r c => decide (((c.1 : ZMod n) - (r.1 : ZMod n)) ∈ S)

/-- A cyclic connection set `S ⊆ ZMod n` is reflection-invariant if there exists a center `c`
such that `x ∈ S → c - x ∈ S` (covering both negation-invariant transpose-symmetric circulants
with `c = 0` and general Hankel circulants). -/
def IsReflectionInvariant {n : ℕ} (S : Finset (ZMod n)) : Prop :=
  ∃ center : ZMod n, ∀ x ∈ S, center - x ∈ S

/-- **Order-33 Zarankiewicz Two-Sided Bracket (`195 ≤ z(33; 2) ≤ 199`)**:
strictly improves the prior best upper bound `202` (Roman `203`) by `3`. -/
def Zarankiewicz33Bracket : Prop :=
  ZarankiewiczRectangleFreeLower 33 195 ∧ ZarankiewiczRectangleFreeUpper 33 199

/-- Claim asserting `Zarankiewicz33Bracket`. -/
def Claim.zarankiewicz33Bracket_proved : Prop :=
  Zarankiewicz33Bracket

/-- **Order-34 Zarankiewicz Two-Sided Bracket (`204 ≤ z(34; 2) ≤ 208`)**:
strictly improves the prior best upper bound `211` (Roman `212`) by `3`. -/
def Zarankiewicz34Bracket : Prop :=
  ZarankiewiczRectangleFreeLower 34 204 ∧ ZarankiewiczRectangleFreeUpper 34 208

/-- Claim asserting `Zarankiewicz34Bracket`. -/
def Claim.zarankiewicz34Bracket_proved : Prop :=
  Zarankiewicz34Bracket

/-- **Order-35 Zarankiewicz Two-Sided Bracket (`213 ≤ z(35; 2) ≤ 216`)**:
strictly improves the prior best upper bound `221` (Roman `221`) by `5`. -/
def Zarankiewicz35Bracket : Prop :=
  ZarankiewiczRectangleFreeLower 35 213 ∧ ZarankiewiczRectangleFreeUpper 35 216

/-- Claim asserting `Zarankiewicz35Bracket`. -/
def Claim.zarankiewicz35Bracket_proved : Prop :=
  Zarankiewicz35Bracket

/-- **Order-36 Zarankiewicz Two-Sided Bracket (`221 ≤ z(36; 2) ≤ 225`)**:
strictly improves the prior best upper bound `230` (Roman `230`) by `5`. -/
def Zarankiewicz36Bracket : Prop :=
  ZarankiewiczRectangleFreeLower 36 221 ∧ ZarankiewiczRectangleFreeUpper 36 225

/-- Claim asserting `Zarankiewicz36Bracket`. -/
def Claim.zarankiewicz36Bracket_proved : Prop :=
  Zarankiewicz36Bracket

/-- **Order-37 Zarankiewicz Two-Sided Bracket (`228 ≤ z(37; 2) ≤ 235`)**:
strictly improves the prior best upper bound `239` (Roman `240`) by `4`. -/
def Zarankiewicz37Bracket : Prop :=
  ZarankiewiczRectangleFreeLower 37 228 ∧ ZarankiewiczRectangleFreeUpper 37 235

/-- Claim asserting `Zarankiewicz37Bracket`. -/
def Claim.zarankiewicz37Bracket_proved : Prop :=
  Zarankiewicz37Bracket

/-- **Order-38 Zarankiewicz Two-Sided Bracket (`238 ≤ z(38; 2) ≤ 246`)**:
strictly improves the prior best upper bound `247` (Roman `249`) by `1`. -/
def Zarankiewicz38Bracket : Prop :=
  ZarankiewiczRectangleFreeLower 38 238 ∧ ZarankiewiczRectangleFreeUpper 38 246

/-- Claim asserting `Zarankiewicz38Bracket`. -/
def Claim.zarankiewicz38Bracket_proved : Prop :=
  Zarankiewicz38Bracket

/-- **Unstratified Coupled Neighborhood-Load LP Hierarchy Separation Barrier (`33 ≤ n ≤ 38`)**:
at every order `n ∈ {33, 34, 35, 36, 37, 38}`, the unstratified degree-distribution and two-sided
neighborhood-load LP relaxation admits an exact integer solution at weights
`201, 210, 220, 230, 239, 247` strictly exceeding the true Zarankiewicz maximum. -/
def ZarankiewiczUnstratifiedHierarchyBarrier : Prop :=
  (∃ K w, IsValidUnstratifiedFlow 33 201 K w ∧
    ¬∃ M : BinaryMatrix 33, RectangleFree M ∧ totalOnes M = 201) ∧
  (∃ K w, IsValidUnstratifiedFlow 34 210 K w ∧
    ¬∃ M : BinaryMatrix 34, RectangleFree M ∧ totalOnes M = 210) ∧
  (∃ K w, IsValidUnstratifiedFlow 35 220 K w ∧
    ¬∃ M : BinaryMatrix 35, RectangleFree M ∧ totalOnes M = 220) ∧
  (∃ K w, IsValidUnstratifiedFlow 36 230 K w ∧
    ¬∃ M : BinaryMatrix 36, RectangleFree M ∧ totalOnes M = 230) ∧
  (∃ K w, IsValidUnstratifiedFlow 37 239 K w ∧
    ¬∃ M : BinaryMatrix 37, RectangleFree M ∧ totalOnes M = 239) ∧
  (∃ K w, IsValidUnstratifiedFlow 38 247 K w ∧
    ¬∃ M : BinaryMatrix 38, RectangleFree M ∧ totalOnes M = 247)

/-- Claim asserting `ZarankiewiczUnstratifiedHierarchyBarrier`. -/
def Claim.zarankiewiczUnstratifiedHierarchyBarrier_proved : Prop :=
  ZarankiewiczUnstratifiedHierarchyBarrier

/-- **Prime-Order Circulant Obstructions for `z(29; 3)`**:
every `K_{3,3}`-free circulant `29 × 29` matrix has weight at most `319`, and every
reflection-symmetric or Hankel `K_{3,3}`-free circulant `29 × 29` matrix has weight at most `290`
(`28` ones below the best known non-circulant construction of weight `318`). -/
def Zarankiewicz29CirculantObstruction : Prop :=
  (∀ S : Finset (ZMod 29), K3_3Free (circulantMatrix 29 S) →
    totalOnes (circulantMatrix 29 S) ≤ 319) ∧
  (∀ S : Finset (ZMod 29), IsReflectionInvariant S →
    K3_3Free (circulantMatrix 29 S) →
    totalOnes (circulantMatrix 29 S) ≤ 290)

/-- Claim asserting `Zarankiewicz29CirculantObstruction`. -/
def Claim.zarankiewicz29CirculantObstruction_proved : Prop :=
  Zarankiewicz29CirculantObstruction

end TruthMines.Results.ZarankiewiczExtremalBounds
