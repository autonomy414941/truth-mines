module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Vortex.PositiveExpansion
public import TruthMines.Core.MeasureTheory.GaugeTheory.Vortex.SheetTranslation
public import TruthMines.Core.MeasureTheory.GaugeTheory.PlaquetteIncidence
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Center-twist cancellation on disconnected occupied plaquettes

Each link-connected component can choose a different translated sheet that
it avoids. Its link change is glued to the other components' changes without
altering the Haar law; disjointness of component link sets is exact even for
period-one directions.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex

open WilsonGradient

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The link-neighbor graph of four-dimensional positive plaquettes. -/
def faceGraph (L : Fin 4 → ℕ) : SimpleGraph (Plaquette4D L) where
  Adj p q := p ≠ q ∧ ∃ i j : Fin 4, plaquetteEdge p i = plaquetteEdge q j
  symm := ⟨by
    rintro p q ⟨hne,i,j,h⟩
    exact ⟨hne.symm,j,i,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Connected components here are taken *inside* the occupied set. -/
abbrev occupiedGraph (A : Finset (Plaquette4D L)) := (faceGraph L).induce (A : Set _)

/-- Every component misses at least one representative of the center stack. -/
def AvoidsSheet (d : Fin 4) (A : Finset (Plaquette4D L)) : Prop :=
  ∀ c : (occupiedGraph A).ConnectedComponent, ∃ (v : ZMod (L d)) (a : ZMod (L 0)),
    ∀ p : A, (occupiedGraph A).connectedComponentMk p = c → stack d v a p.1 = false

omit [∀ μ, NeZero (L μ)] in
private theorem boundary_congr (s t : Link4D L → Bool) (p : Plaquette4D L)
    (h : ∀ i : Fin 4, s (plaquetteEdge p i) = t (plaquetteEdge p i)) :
    boundarySign s p = boundarySign t p := by
  change (((s (plaquetteEdge p 0) ^^ s (plaquetteEdge p 1)) ^^ s (plaquetteEdge p 2)) ^^
    s (plaquetteEdge p 3)) = (((t (plaquetteEdge p 0) ^^ t (plaquetteEdge p 1)) ^^
    t (plaquetteEdge p 2)) ^^ t (plaquetteEdge p 3))
  simp_rw [h]

/-- On all non-winding occupied sets, the twisted and untwisted integrated
monomials coincide, without using independence of components in the Wilson law. -/
theorem weight_eq_on_avoiding (β : ℝ) (d : Fin 4) (hd : d ≠ 0)
    (A : Finset (Plaquette4D L)) (hA : AvoidsSheet d A) :
    weight β (stack d 0 0) A = weight β (fun _ => false) A := by
  classical
  let G := occupiedGraph A
  choose v a ha using hA
  have existSigns (c : G.ConnectedComponent) := stack_coboundary d hd (v c) (a c)
  choose s hs using existSigns
  let touches (e : Link4D L) (p : A) := ∃ i : Fin 4, plaquetteEdge p.1 i = e
  let glued (e : Link4D L) :=
    if h : ∃ p : A, touches e p then s (G.connectedComponentMk h.choose) e else false
  apply weight_eq_of_local_coboundary β _ A glued
  intro p hp
  let P : A := ⟨p,hp⟩
  have hc (i : Fin 4) : glued (plaquetteEdge p i) = s (G.connectedComponentMk P) (plaquetteEdge p i) := by
    let e := plaquetteEdge p i
    have he : ∃ q : A, touches e q := ⟨P,i,rfl⟩
    change (if h : ∃ q : A, touches e q then s (G.connectedComponentMk h.choose) e else false) = _
    rw [dite_eq_left he]
    by_cases same : he.choose = P
    · rw [same]
    · obtain ⟨j,hj⟩ := he.choose_spec
      have adj : G.Adj he.choose P := ⟨fun h => same (Subtype.ext h), j,i,hj⟩
      rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj adj]
  rw [boundary_congr _ _ _ hc, hs, ha _ P rfl]
  simp

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex
