module

public import TruthMines.Results.MycielskiHaemers.Statement
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Statements for categorical products and the fractional Haemers bound

Declares `withClique`, `categorical`, `TransitiveOnVertices`, and the headline
theorems `Claim.complete_factor`, `Claim.clique_threshold`, and
`Claim.transitive_product`.
-/

@[expose] public noncomputable section

open scoped Classical

namespace TruthMines.Results.HaemersProduct

open MycielskiHaemers

variable {V W : Type}

/-- The categorical product with the complete graph on m labels. -/
def withClique (G : SimpleGraph V) (m : ℕ) : SimpleGraph (V × Fin m) where
  Adj x y := G.Adj x.1 y.1 ∧ x.2 ≠ y.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

def categorical (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := G.loopless.irrefl _ h.1

def TransitiveOnVertices (G : SimpleGraph V) : Prop :=
  ∀ u v, ∃ σ : G ≃g G, σ u = v

def Claim.complete_factor.{u_1} : Prop :=
  ∀ {V : Type} {m : ℕ} [Fintype V] [Nonempty V] (G : SimpleGraph V) (K : Type u_1) [Field K],
    0 < m → bound (withClique G m) K = min (bound G K) m

/-- The categorical product identity whenever the second factor has
a clique reaching the smaller of the two bounds. -/
def Claim.clique_threshold.{u_1} : Prop :=
  ∀ {V W : Type} {m : ℕ} [Fintype V] [Nonempty V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (K : Type u_1) [Field K],
    0 < m → ∀ (f : Fin m → W), (∀ i j, i ≠ j → H.Adj (f i) (f j)) →
    min (bound G K) (bound H K) ≤ m →
    bound (categorical G H) K = min (bound G K) (bound H K)

/-- Both factors are vertex-transitive. There is no restriction on
the field or on the clique numbers. -/
def Claim.transitive_product.{u_1} : Prop :=
  ∀ {V W : Type} [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (K : Type u_1) [Field K],
    TransitiveOnVertices G → TransitiveOnVertices H →
    bound (categorical G H) K = min (bound G K) (bound H K)

end TruthMines.Results.HaemersProduct
