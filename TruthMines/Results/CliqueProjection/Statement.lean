module

public import TruthMines.Results.RegularClique.Statement
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Reading simultaneous lists through a clique

The first claims concern arbitrary graph maps. They impose no efficiency,
degree, or edge-count assumption on the map, beyond the indicated dependence
of each edge on its source records. Ordered positions are counted throughout.
The construction at the end can enforce a common degree on every vertex.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.CliqueProjection

open SimpleGraph Finset
open scoped Classical

abbrev Word (h : ℕ) := Fin h → Bool

def incidence {V : Type} [Fintype V] (E : V → V → Prop) : ℕ :=
  ∑ v, (univ.filter (E v)).card

/-- For an edge assigned to the first word, the second word is irrelevant.
For an edge assigned to the second word, the first word is irrelevant. -/
def Separated {V : Type} {h : ℕ} (F : Word h → Word h → SimpleGraph V)
    (E : V → V → Prop) : Prop :=
  (∀ v w, E v w → E w v) ∧
  (∀ v w, E v w → ∀ x y z, (F x y).Adj v w → (F x z).Adj v w) ∧
  (∀ v w, ¬ E v w → ∀ x y z, (F x y).Adj v w → (F z y).Adj v w)

/-- The accepting inputs to each first-word test form a subcube, possibly
empty. The support does not depend on the accepting input. -/
def Cubes {V : Type} {h : ℕ} (F : Word h → Word h → SimpleGraph V)
    (E : V → V → Prop) (b : ℕ) : Prop :=
  ∀ v w, E v w → ∃ S : Finset (Fin h), S.card ≤ b ∧
    ∀ x y z, (F x y).Adj v w →
      ((F z y).Adj v w ↔ ∀ i ∈ S, z i = x i)

/-- Choose d = 1 for arbitrary local predicates. For tests of b specified
bits take d up to the ceiling of u/b. -/
def Claim.equalityBound : Prop :=
  ∀ (V : Type) [Fintype V] (h k u b d : ℕ)
    (F : Word h → Word h → SimpleGraph V) (E : V → V → Prop),
    0 < k → 2 ≤ u → k * u ≤ h → 0 < d → (d - 1) * b < u →
    Separated F E → (d = 1 ∨ Cubes F E b) →
    (∀ x y, (¬(F x y).CliqueFree k ↔ x = y)) →
    k * 2 ^ (u - 2) * d < incidence E

abbrev Record (t p : ℕ) := Fin t × Fin p

/-- One tag bit followed by h data bits. No promise on either. -/
abbrev Family (t p h : ℕ) := Record t p → Option (Fin h) → Bool

def Distinct {t p h : ℕ} (x : Family t p h) : Prop :=
  ∀ i, Function.Injective (fun j => x (i, j))

def Supported {V : Type} {t p h : ℕ} (F : Family t p h → SimpleGraph V)
    (E : V → V → Finset (Record t p)) (r : ℕ) : Prop :=
  (∀ v w, E v w = E w v) ∧ (∀ v w, (E v w).card ≤ r) ∧
    ∀ v w x y, (∀ i ∈ E v w, x i = y i) → (F x).Adj v w → (F y).Adj v w

def PinTests {V : Type} {t p h : ℕ} (F : Family t p h → SimpleGraph V)
    (E : V → V → Finset (Record t p)) (b : ℕ) : Prop :=
  ∀ v w, ∀ i ∈ E v w, ∃ S : Finset (Option (Fin h)), S.card ≤ b ∧
    ∀ x y, (∀ j, j ≠ i → x j = y j) → (F x).Adj v w →
      ((F y).Adj v w ↔ ∀ e ∈ S, y i e = x i e)

/-- Either each record on average has high incidence or the supports
must pay for covering every pair within lists. The second possibility
disappears for r = 1. -/
def Claim.batchBound : Prop :=
  ∀ (V : Type) [Fintype V] (t p h k u b d r : ℕ)
    (F : Family t p h → SimpleGraph V) (E : V → V → Finset (Record t p)),
    0 < t → 2 ≤ p → p ≤ 2 ^ h → 0 < k → 2 ≤ u → k * u ≤ h →
    0 < d → (d - 1) * b < u → Supported F E r → (d = 1 ∨ PinTests F E b) →
    (∀ x, (F x).CliqueFree k ↔ Distinct x) →
    t * p * (k * 2 ^ (u - 2) * d) < r * (Fintype.card V) ^ 2 ∨
    t * p * (p - 1) ≤ (r - 1) * (r * (Fintype.card V) ^ 2)

open RegularClique

/-- Each input signal is a test that at most b positions of one record have
specified values. The graph may also use the complement or a constant. -/
def boxes (a c p h b : ℕ) : Set (Table a c p h → Bool) :=
  {f | ∃ (i : Fin a) (j : Fin c) (s : Fin p) (z : Fin b → Bool)
    (e : Fin b → Option (Fin h)), ∀ x, f x = true ↔
      ∀ l : Fin b, (e l).elim false (fun n => x (i, j, s, n)) = z l}

/-- g row copies per side, q groups of choices, b bits per comparison.
The h bits need not fill the last block. -/
def Claim.packing : Prop :=
  ∀ a c p h g q b M k : ℕ,
    0 < a → 0 < c → 0 < p → 0 < h → 0 < g → 0 < q → 0 < b →
    h ≤ g * q * b → 2 * g + q + 2 ≤ k →
    2 * g * a * p + q * c * 2 ^ (g * b) + (k - (2 * g + q + 2)) + 2 ≤ M →
    ∃ F : Table a c p h → SimpleGraph (Fin (4 * M)),
      Signed (boxes a c p h b) F ∧
      ∀ x, (F x).IsRegularOfDegree (2 * M) ∧ ((F x).CliqueFree k ↔ Fresh x)

/-- At b = 1 the reduction is directly over individual input bits. -/
def Claim.transfer : Prop :=
  ∀ a c p h g q M k s : ℕ,
    0 < a → 0 < c → 0 < p → 0 < h → 0 < g → 0 < q →
    h ≤ g * q → 2 * g + q + 2 ≤ k →
    2 * g * a * p + q * c * 2 ^ g + (k - (2 * g + q + 2)) + 2 ≤ M →
    Detects (4 * M) (2 * M) k s → Tests a c p h (s + 1)

end TruthMines.Results.CliqueProjection
