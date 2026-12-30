module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fixed-degree clique and simultaneous list distinctness

The independent input lists use two indices for the list name. This lets
one graph hold a full rectangular array of independent tests, even when
one list is much smaller than the graph. Circuits have arbitrary binary
truth tables and unrestricted reuse of available signals.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.RegularClique

open SimpleGraph
open scoped Classical

/-- Each step retains every existing signal. Two input pins can coincide. -/
inductive Run {X : Type} (inputs : Set (X → Bool)) : ℕ → Set (X → Bool) → Prop
  | start : Run inputs 0 inputs
  | gate {s : ℕ} {A : Set (X → Bool)} {f g : X → Bool}
      (before : Run inputs s A) (left : f ∈ A) (right : g ∈ A)
      (op : Bool → Bool → Bool) :
      Run inputs (s + 1) (insert (fun x => op (f x) (g x)) A)

/-- Reach a signal agreeing with the predicate on the promise. -/
def Computes {X : Type} (inputs : Set (X → Bool)) (s : ℕ)
    (promise target : X → Prop) : Prop :=
  ∃ (A : Set (X → Bool)) (f : X → Bool),
    Run inputs s A ∧ f ∈ A ∧ ∀ x, promise x → (f x = true ↔ target x)

/-- An input followed by an arbitrary unary map, including constants. -/
def Literal {X : Type} (inputs : Set (X → Bool)) (P : X → Prop) : Prop :=
  ∃ f ∈ inputs, ∃ g : Bool → Bool, ∀ x, g (f x) = true ↔ P x

/-- Every graph coordinate is a signed projection. -/
def Signed {X V : Type} (inputs : Set (X → Bool)) (F : X → SimpleGraph V) : Prop :=
  ∀ u v : V, Literal inputs (fun x => (F x).Adj u v)

/-- The order of an edge is immaterial. Graph circuits may also use constants. -/
def edges (V : Type) : Set (SimpleGraph V → Bool) :=
  {f | (∃ u v, f = fun G => decide (G.Adj u v)) ∨ ∃ b : Bool, f = fun _ => b}

/-- The circuit need only be correct on graphs of the specified degree. -/
def Detects (m d k s : ℕ) : Prop :=
  Computes (edges (Fin m)) s (fun G => G.IsRegularOfDegree d)
    (fun G => ¬G.CliqueFree k)

/-- A name for a list, a position, and a bit of a record. -/
abbrev Addr (a b p h : ℕ) := Fin a × Fin b × Fin p × Fin h

abbrev Table (a b p h : ℕ) := Addr a b p h → Bool

def bits (a b p h : ℕ) : Set (Table a b p h → Bool) :=
  {f | ∃ u, f = fun x => x u}

def Fresh {a b p h : ℕ} (x : Table a b p h) : Prop :=
  ∀ i j, Function.Injective (fun u e => x (i, j, u, e))

def Tests (a b p h s : ℕ) : Prop :=
  Computes (bits a b p h) s (fun _ => True) Fresh

/-- A black-box regularization valid simultaneously for all input graphs.
The two spare vertices create a fixed edge disjoint from the input. -/
def Claim.regularization : Prop :=
  ∀ n : ℕ, ∃ F : SimpleGraph (Fin n) → SimpleGraph (Fin (4 * (n + 2))),
    Signed (edges (Fin n)) F ∧
    ∀ G, (F G).IsRegularOfDegree (2 * (n + 2)) ∧
      ∀ k : ℕ, 3 ≤ k → ((F G).CliqueFree (k + 2) ↔ G.CliqueFree k)

/-- A projection with room for extra clique vertices and unused labels. -/
def Claim.projection : Prop :=
  ∀ a b p h M k : ℕ, 0 < a → 0 < b → 0 < p → 0 < h →
    h + 4 ≤ k → 2 * a * p + 2 * b * h + (k - (h + 4)) + 2 ≤ M →
    ∃ F : Table a b p h → SimpleGraph (Fin (4 * M)),
      Signed (bits a b p h) F ∧
      ∀ x, (F x).IsRegularOfDegree (2 * M) ∧ ((F x).CliqueFree k ↔ Fresh x)

/-- Every promised circuit gives a circuit for all lists at once. -/
def Claim.transfer : Prop :=
  ∀ a b p h M k s : ℕ, 0 < a → 0 < b → 0 < p → 0 < h →
    h + 4 ≤ k → 2 * a * p + 2 * b * h + (k - (h + 4)) + 2 ≤ M →
    Detects (4 * M) (2 * M) k s → Tests a b p h (s + 1)

/-- The external simultaneous-list inequality, in a deliberately loose
normalization. It is an explicit hypothesis only in the last claim. -/
def ListBound (η : ℝ) : Prop :=
  ∃ W : ℕ, ∀ w a b s : ℕ, W ≤ w → 0 < a → 0 < b →
    (a : ℝ) * b ≤ (2 : ℝ) ^ ((w : ℝ) ^ (1 + η)) →
    Tests a b (2 ^ w) (2 * w) s →
    ((a * b * 2 ^ w * (2 * w) : ℕ) : ℝ) * (w : ℝ) ^ η ≤ 32 * (s + 1 : ℝ)

/-- The batch bound gives a superlinear lower bound even when the clique
parameter is sublogarithmic. All powers and dimensions are explicit. -/
def Claim.amplification : Prop :=
  ∀ η : ℝ, 0 < η → ListBound η →
    ∃ W : ℕ, ∀ w M k s : ℕ, W ≤ w →
      16 * 2 ^ w ≤ M → (M : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((w : ℝ) ^ (1 + η)) →
      2 * w + 4 ≤ k → 2 * k ≤ M → Detects (4 * M) (2 * M) k s →
      (M : ℝ) ^ 2 * (w : ℝ) ^ η ≤ 32768 * (s + 2 : ℝ)

end TruthMines.Results.RegularClique
