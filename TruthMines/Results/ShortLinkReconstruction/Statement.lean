module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Powerset

/-!
# Statements for marked reconstruction from four- and six-edge links

Declares the combinatorial 3-manifold triangulation model (`facetGraph`, `faces`,
`incident`, `linkFaceCount`, `starConnected`, `ClosedTriangulation`, `FourSix`,
`DualBipartite`), the triangle-link dual vocabulary (`trianglesAtPair`,
`triangleDual`), and the headline claim `Claim.marked_short_link_reconstruction`.
-/

@[expose] public section

namespace TruthMines.Results.ShortLinkReconstruction

open Finset

variable {V : Type*} [DecidableEq V]

/-- The degree-four facet graph of a genuine tetrahedral complex. -/
def facetGraph (facets : Finset (Finset V)) : SimpleGraph ↑facets where
  Adj t u := t ≠ u ∧ (t.val ∩ u.val).card = 3
  symm := ⟨by rintro t u ⟨hne, hthree⟩; exact ⟨hne.symm, by simpa [inter_comm] using hthree⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- All k-element faces in the downward closure of the listed facets. -/
def faces (facets : Finset (Finset V)) (k : ℕ) : Finset (Finset V) :=
  facets.biUnion (fun t => t.powersetCard k)

/-- The tets containing a given face. -/
def incident (facets : Finset (Finset V)) (f : Finset V) : Finset (Finset V) :=
  facets.filter (fun t => f ⊆ t)

def linkFaceCount (facets : Finset (Finset V)) (x : V) (k : ℕ) : ℕ :=
  ((faces facets (k + 1)).filter (fun f => x ∈ f)).card

/-- Facet connectivity relative to a marked face. -/
def starConnected (facets : Finset (Finset V)) (f : Finset V) : Prop :=
  ((facetGraph facets).induce {t | f ⊆ t.val}).Connected

/-- Facet data and combinatorial connectivity/Euler conditions for a closed
connected genuine combinatorial 3-manifold. Every label is used. -/
structure ClosedTriangulation (V : Type*) [DecidableEq V] where
  facets : Finset (Finset V)
  nonempty : facets.Nonempty
  tetCard : ∀ t ∈ facets, t.card = 4
  usesAll : ∀ x : V, ∃ t ∈ facets, x ∈ t
  connected : (facetGraph facets).Connected
  closedRidges : ∀ r ∈ faces facets 3, (incident facets r).card = 2
  edgeLinkConnected : ∀ e ∈ faces facets 2, starConnected facets e
  vertexLinkConnected : ∀ x : V, starConnected facets {x}
  vertexLinkEuler : ∀ x : V,
    linkFaceCount facets x 1 + linkFaceCount facets x 3 =
      linkFaceCount facets x 2 + 2

def FourSix {V : Type*} [DecidableEq V] (S : ClosedTriangulation V) : Prop :=
  ∀ e ∈ faces S.facets 2,
    (incident S.facets e).card = 4 ∨ (incident S.facets e).card = 6

def DualBipartite {V : Type*} [DecidableEq V] (S : ClosedTriangulation V) : Prop :=
  ∃ side : ↑S.facets → Bool,
    ∀ ⦃t u⦄, (facetGraph S.facets).Adj t u → side t ≠ side u

def trianglesAtPair {X : Type*} [DecidableEq X] (F : Finset (Finset X)) (x y : X) :
    Finset (Finset X) :=
  F.filter (fun f => x ∈ f ∧ y ∈ f)

def triangleDual {X : Type*} [DecidableEq X] (F : Finset (Finset X)) : SimpleGraph ↑F where
  Adj t u := t ≠ u ∧ (t.val ∩ u.val).card = 2
  symm := ⟨by rintro t u ⟨h, hc⟩; exact ⟨h.symm, by simpa [Finset.inter_comm] using hc⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Full marked reconstruction in the bounded, bipartite short-link class. -/
def Claim.marked_short_link_reconstruction : Prop :=
  ∀ (n m : ℕ) (S : ClosedTriangulation (Fin n)) (K : ClosedTriangulation (Fin m)),
    FourSix S → DualBipartite S →
    ∀ g : facetGraph S.facets ≃g facetGraph K.facets,
      ∃! e : Fin n ≃ Fin m,
        ∀ t : ↑S.facets, (g t).val = t.val.map e.toEmbedding

end TruthMines.Results.ShortLinkReconstruction
