module

public import TruthMines.Core.MeasureTheory.GaugeTheory.PlaquetteIncidence

/-! The common normalized fundamental Wilson action defect, shared by the
polymer expansion and the block heat-bath construction, together with
exact face/link supports and edge-agreement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

open Finset WilsonGradient

variable {N : ℕ} {L : Fin 4 → ℕ}

/-- The genuine normalized fundamental Wilson defect at one positive face. -/
def plaquetteActionDefect (U : GaugeConfig N L) (p : Plaquette4D L) : ℝ :=
  1-(plaquetteHolonomy U p).1.trace.re/(N:ℝ)

variable [∀ μ, NeZero (L μ)]

/-- The actual link support, forgetting repeated edge occurrences on a
thin torus but retaining all touched coordinate labels. -/
def occupiedLinks (A : Finset (Plaquette4D L)) : Finset (Link4D L) :=
  A.biUnion fun p=>Finset.univ.image (plaquetteEdge p)

theorem mem_occupiedLinks {A : Finset (Plaquette4D L)} {e : Link4D L} :
    e∈occupiedLinks A ↔ ∃ p∈A,∃ i : Fin 4,plaquetteEdge p i=e := by
  simp [occupiedLinks,Finset.mem_biUnion]

theorem occupiedLinks_union (A B : Finset (Plaquette4D L)) :
    occupiedLinks (A∪B)=occupiedLinks A∪occupiedLinks B := by
  ext e
  simp only [mem_occupiedLinks,Finset.mem_union]
  constructor
  · rintro ⟨p,hp,i,hi⟩
    rcases hp with ha|hb
    · exact Or.inl ⟨p,ha,i,hi⟩
    · exact Or.inr ⟨p,hb,i,hi⟩
  · rintro (⟨p,hp,i,hi⟩|⟨p,hp,i,hi⟩)
    · exact ⟨p,Or.inl hp,i,hi⟩
    · exact ⟨p,Or.inr hp,i,hi⟩

theorem plaquetteHolonomy_eq_of_edge_agreement {U V : GaugeConfig N L} (p : Plaquette4D L)
    (h : ∀ i : Fin 4,U (plaquetteEdge p i)=V (plaquetteEdge p i)) :
    plaquetteHolonomy U p=plaquetteHolonomy V p := by
  unfold plaquetteHolonomy
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp [plaquetteEdge] at h0 h1 h2 h3
  rw [h0,h1,h2,h3]

/-- True face roots for a finite link support, counting each face
once even if several marked links occur on it. -/
def sourceFaces (S : Finset (Link4D L)) : Finset (Plaquette4D L) :=
  Finset.univ.filter (fun p=>∃ i : Fin 4,plaquetteEdge p i∈S)

theorem mem_sourceFaces (S : Finset (Link4D L)) (p : Plaquette4D L) :
    p∈sourceFaces S ↔ ∃ i : Fin 4,plaquetteEdge p i∈S := by simp [sourceFaces]

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
