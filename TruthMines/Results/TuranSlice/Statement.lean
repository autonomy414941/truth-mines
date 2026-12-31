module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Recovering a clique test from closed non-neighborhoods near the Turán edge count

All pair costs in the specification are directed. The slack parameter t
in the edge layer counts undirected edges. Vertices have fixed labels. The
only information about the hidden partition used by the test comes from
frequent tags computed on the input graph itself.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TuranSlice

open SimpleGraph Finset
open scoped Classical

variable {V I : Type}

def mass (P : V → V → Prop) (S T : Finset V) : ℕ :=
  ∑ v ∈ S, (T.filter (P v)).card

def absent (G : SimpleGraph V) (S T : Finset V) : ℕ :=
  mass (fun v w => ¬G.Adj v w) S T

def inside (G : SimpleGraph V) (S : Finset V) (f : V → I) : ℕ :=
  mass (fun v w => f v = f w ∧ G.Adj v w) S S

def across (G : SimpleGraph V) (S : Finset V) (f : V → I) : ℕ :=
  mass (fun v w => f v ≠ f w ∧ ¬G.Adj v w) S S

def cell (S : Finset V) (f : V → I) (i : I) : Finset V :=
  S.filter (fun v => f v = i)

def holes (G : SimpleGraph V) (S : Finset V) (f : V → I) (v : V) : Finset V :=
  S.filter (fun w => f v ≠ f w ∧ ¬G.Adj v w)

def width (G : SimpleGraph V) (S : Finset V) (f : V → I) (v : V) : ℕ :=
  (S.filter (fun w => f v = f w ∧ G.Adj v w)).card

def Good (G : SimpleGraph V) (S : Finset V) (r : ℕ) : Prop :=
  ∀ T ⊆ S, G.IsClique (T : Set V) → T.card ≤ r

variable [Fintype V]

/-- Closed complement counts include all diagonal positions. In the
balanced case the identity fixes exactly the Turán weight minus t. -/
def Layer (G : SimpleGraph V) (r a t : ℕ) : Prop :=
  absent G univ univ + r * (a * (a + 1)) = (2 * a + 1) * Fintype.card V + 2 * t

/-- A finite statement of internal degree stability, simultaneous for
all parts of one partition. -/
def Claim.stability : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (r a t z : ℕ),
    0 < r → Layer G r a t → G.CliqueFree (r + 1) → 4 * t < z * z →
    ∃ f : V → Fin r, inside G univ f ≤ 2 * t ∧ across G univ f ≤ 4 * t ∧
      (∀ i : Fin r, a ≤ (cell univ f i).card + z ∧ (cell univ f i).card ≤ a + z) ∧
      ∀ v, width G univ f v < z

def closed (G : SimpleGraph V) (v : V) : Finset V :=
  univ.filter (fun w => ¬G.Adj v w)

def low (G : SimpleGraph V) (a b : ℕ) : Finset V :=
  univ.filter (fun v => (closed G v).card ≤ a + b)

def high (G : SimpleGraph V) (a b : ℕ) : Finset V := univ \ low G a b

def richCut (c b : ℕ) : ℕ := 4 * (c + 1) * b

/-- The choice of an admissible scale depends only on degree counts. -/
def Usable (G : SimpleGraph V) (a t z c b : ℕ) : Prop :=
  z + (high G a b).card + 1 ≤ b ∧ 32 * b ≤ a ∧
  t + ((high G a b).card + c) * richCut c b < c * a

variable [LinearOrder V]

/-- Only the first J tags in a row matter. -/
def posted (G : SimpleGraph V) (L : Finset V) (J : ℕ) (j v : V) : Prop :=
  v ∈ L ∧ ¬ G.Adj j v ∧
    (L.filter (fun u => ¬ G.Adj j u ∧ u < v)).card < J

def freq (G : SimpleGraph V) (L : Finset V) (J : ℕ) (i v : V) : ℕ :=
  (L.filter (fun j => ¬G.Adj i j ∧ posted G L J j v)).card

def Accurate (G : SimpleGraph V) (L : Finset V) (J a : ℕ) (w : V → V → ℕ) : Prop :=
  ∀ i ∈ L, ∀ v ∈ L, w i v ≤ freq G L J i v ∧
    16 * freq G L J i v ≤ 16 * w i v + a

def winners (L : Finset V) (a : ℕ) (w : V → V → ℕ) (i : V) : Finset V :=
  L.filter (fun v => a ≤ 2 * w i v)

def decode (L : Finset V) (a : ℕ) (w : V → V → ℕ) (i : V) : V :=
  if h : (winners L a w i).Nonempty then (winners L a w i).min' h else i

def common (G : SimpleGraph V) (S L : Finset V) : Finset V :=
  L.filter (fun v => ∀ u ∈ S, G.Adj u v)

def poor (G : SimpleGraph V) (S L : Finset V) (f : V → V) (g : ℕ) : Finset V :=
  (L.image f).filter (fun i => (cell (common G S L) f i).card < g)

def pool (G : SimpleGraph V) (S L : Finset V) (f : V → V) (g : ℕ) : Finset V :=
  (common G S L).filter (fun v => f v ∈ poor G S L f g)

/-- A negative certificate on the recovered labels. Each case needs only
a clique test on at most c ordinary vertices. The second inequality is
the additional sharp bound on remaining pair conflicts. -/
def Safe (G : SimpleGraph V) (r a t c b : ℕ) (f : V → V) : Prop :=
  let L := low G a b
  let B := high G a b
  let g := richCut c b
  (L.image f).card = r ∧
  (∀ u ∈ L, ∀ v ∈ L, f u = f v → ¬G.Adj u v) ∧
  across G L f ≤ 4 * t ∧
  ∀ S ⊆ B, S.Nonempty → G.IsClique (S : Set V) →
    let D := poor G S L f g
    let U := pool G S L f g
    D.card < S.card + c ∧
    across G L f + 2 * (D.card * a) ≤ 2 * (t + S.card * a + U.card) ∧
    ∀ T ⊆ U, T.card ≤ c → G.IsClique (T : Set V) → S.card + T.card ≤ D.card

/-- Finite power-of-two thresholds. A is a budget used only for the
pigeonhole proof. Its value has no dependence on the graph. -/
def Scales (a t z c B R A : ℕ) : Prop :=
  0 < B ∧ 2 * (z + 1) ≤ B ∧ 2 * A ≤ B * B ∧ 16 * t < R * A ∧
  32 * (2 ^ R * B) ≤ a ∧ t + 4 * (c + 1) * (A + c * (2 ^ R * B)) < c * a

/-- Recovery and bounded selection form an exact test on the layer.
The quantifier over scores allows any implementation satisfying the
stated one-sided error. Exact frequencies always qualify. -/
def Claim.criterion : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (r a t z c B R A : ℕ) (w : ℕ → V → V → ℕ),
    0 < r → 0 < a → 0 < c → 4 * t < z * z →
    Layer G r a t → Scales a t z c B R A →
    (∀ i < R, Accurate G (low G a (2 ^ i * B)) (64 * (c + 1)) a (w i)) →
    (G.CliqueFree (r + 1) ↔
      (∃ i < R, Usable G a t z c (2 ^ i * B)) ∧
      ∀ i < R, Usable G a t z c (2 ^ i * B) →
        Safe G r a t c (2 ^ i * B) (decode (low G a (2 ^ i * B)) a (w i)))

/-- A selection within a finite set. -/
def Has (G : SimpleGraph V) (S : Finset V) (p : ℕ) : Prop :=
  ∃ T ⊆ S, T.card = p ∧ G.IsClique (T : Set V)

def heavy (G : SimpleGraph V) (S W : Finset V) (p : ℕ) : Finset V :=
  (S \ W).filter (fun v => W.card ≤ p * (W.filter (fun u => ¬G.Adj v u)).card)

/-- Reducing a selection of p+1 vertices to a disjunction of smaller
tests. The number of expensive branches is charged to missing pairs. -/
def Claim.selection : Prop :=
  ∀ (V : Type) [LinearOrder V] (G : SimpleGraph V) (S W : Finset V) (p : ℕ),
    0 < p → W ⊆ S → W.Nonempty → (∀ x ∈ W, ∀ y ∈ W, ¬G.Adj x y) →
    let H := heavy G S W p
    H.card * W.card ≤ p * absent G (S \ W) W ∧
    (Has G S (p+1) ↔
      Has G (S \ (W ∪ H)) p ∨ ∃ x ∈ H, Has G (S.filter (G.Adj x)) p)

end TruthMines.Results.TuranSlice
