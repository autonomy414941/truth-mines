module

public import TruthMines.Results.ShortLinkReconstruction.Statement
public import Mathlib.Logic.Relation

/-!
# Statements for one-subdivision marked reconstruction

Declares the finite flag-subdivision and manifold comparator vocabulary
(`TriangleSphereData`, `chartFacet`, `StarStep`, `StarsJoined`, `UsedLabel`,
`RealizesMarking`, `IsMaximalFlag`, `MaximalFlag`, `flagChart`,
`ClosedOriginalRidges`, `indexedDual`, `linkTriangles`, `ComparatorData`) and
the headline claim `Claim.barycentric_reconstruction`.
-/

@[expose] public section

namespace TruthMines.Results.RankedReconstruction

open TruthMines.Results.ShortLinkReconstruction

variable {X Y V : Type*} [DecidableEq X] [DecidableEq Y] [Fintype Y] {n : ℕ}

/-- The finite triangle-link conditions extracted from a codimension-three
face of a closed combinatorial manifold. -/
structure TriangleSphereData (F : Finset (Finset X)) : Prop where
  triangle_card : ∀ t ∈ F, t.card = 3
  edge_two : ∀ x y : X, x ≠ y → (trianglesAtPair F x y).Nonempty →
    (trianglesAtPair F x y).card = 2
  dual_connected : (triangleDual F).Connected
  euler : (faces F 1).card + F.card = (faces F 2).card + 2

def chartFacet (chart : V → Fin n ↪ X) (t : V) : Finset X :=
  Finset.univ.image (chart t)

/-- Adjacencies within the facet star of a label. -/
def StarStep (f : V → Finset X) (n : ℕ) (x : X) (t u : V) : Prop :=
  x ∈ f t ∧ x ∈ f u ∧ (f t ∩ f u).card = n-1

/-- Any two facets in a vertex star can be connected within that star. -/
def StarsJoined (f : V → Finset X) (n : ℕ) : Prop :=
  ∀ x t u, x ∈ f t → x ∈ f u → Relation.ReflTransGen (StarStep f n x) t u

/-- Vertices of the listed facet complex, without extraneous labels. -/
def UsedLabel (f : V → Finset X) := {x : X // ∃ t, x ∈ f t}

/-- A vertex bijection realizing the given facet marking. -/
def RealizesMarking (f : V → Finset X) (g : V → Finset Y)
    (e : UsedLabel f ≃ UsedLabel g) : Prop :=
  ∀ t x, x.val ∈ f t ↔ (e x).val ∈ g t

section Flags

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- A maximal flag in the downward closure of the n-element facets.
The rank of each nonempty face is its cardinality minus one. -/
structure IsMaximalFlag (F : Finset (Finset U)) (q : Fin n → Finset U) : Prop where
  card : ∀ i, (q i).card = i.val+1
  step : ∀ i j : Fin n, i.val+1=j.val → q i ⊆ q j
  facet : ∀ i : Fin n, i.val+1=n → q i ∈ F

abbrev MaximalFlag (F : Finset (Finset U)) (n : ℕ) :=
  {q : Fin n → Finset U // IsMaximalFlag F q}

noncomputable instance maximalFlagFintype (F : Finset (Finset U)) (n : ℕ) :
    Fintype (MaximalFlag F n) := Fintype.ofFinite _

/-- The vertices of the barycentric facet are the nonempty faces in its flag. -/
def flagChart {F : Finset (Finset U)} (t : MaximalFlag F n) : Fin n ↪ Finset U :=
  ⟨t.val,fun i j h => Fin.ext (by
    have he := congrArg Finset.card h
    rw [t.property.card,t.property.card] at he
    omega)⟩

/-- Thinness of the original complex, before passing to maximal flags. -/
def ClosedOriginalRidges (F : Finset (Finset U)) (n : ℕ) : Prop :=
  ∀ f ∈ F, ∀ r ⊆ f, r.card=n-1 → ∃! g, g ∈ F ∧ r ⊆ g ∧ g ≠ f

end Flags

/-- The uncolored facet-ridge graph of the indexed facets. -/
def indexedDual (f : V → Finset X) (n : ℕ) : SimpleGraph V where
  Adj t u := t≠u ∧ (f t ∩ f u).card=n-1
  symm := ⟨fun _ _ h => ⟨h.1.symm,by simpa only [Finset.inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The ordinary triangles of a link whose dimension is two. -/
def linkTriangles (G : Finset (Finset Y)) (C : Finset Y) : Finset (Finset Y) :=
  (G.filter (fun p => C ⊆ p)).image (fun p => p \ C)

/-- Finite data for the comparator. All conditions are ordinary
combinatorial manifold conditions; no colors or subdivision are specified. -/
structure ComparatorData (G : Finset (Finset Y)) (n : ℕ) : Prop where
  uniform : ∀ p ∈ G, p.card=n
  ridges : ClosedOriginalRidges G n
  stars : StarsJoined (fun p : ↑G => p.val) n
  links : ∀ p ∈ G, ∀ C ⊆ p, (p \ C).card=3 → TriangleSphereData (linkTriangles G C)

/-- Finite-kernel statement of marked barycentric reconstruction. -/
def Claim.barycentric_reconstruction : Prop :=
  ∀ (n a b : ℕ) (F : Finset (Finset (Fin a))) (G : Finset (Finset (Fin b))),
    4≤n → (∀ t ∈ F, t.card=n) → ClosedOriginalRidges F n →
    StarsJoined (chartFacet (flagChart (F:=F) (n:=n))) n →
    ComparatorData G n →
    ∀ g : indexedDual (chartFacet (flagChart (F:=F) (n:=n))) n ≃g
      indexedDual (fun p : ↑G => p.val) n,
      ∃! e : UsedLabel (chartFacet (flagChart (F:=F) (n:=n))) ≃
          UsedLabel (fun t : MaximalFlag F n => (g t).val),
        RealizesMarking (chartFacet (flagChart (F:=F) (n:=n))) (fun t => (g t).val) e

end TruthMines.Results.RankedReconstruction
