module

public import TruthMines.NonpartitionableBall.Colors
public import TruthMines.NonpartitionableBall.Construction
public import TruthMines.NonpartitionableBall.Ridges
public import TruthMines.AmpleObstruction.Counterexample

/-!
# A nonpartitionable constructible complex satisfying the ball criterion

This is the finite combinatorial certificate for a negative answer to
Duval, Goeckner, Klivans and Martin, Question 4.1. The published ball
criterion is Frohmader, Theorem 2.4, with a ridge of degree one to
exclude a sphere. We verify its combinatorial hypotheses here.
-/

@[expose] public section

namespace TruthMines.NonpartitionableBall

open Finset

open AmpleObstruction

variable {X : Type} [DecidableEq X] [Fintype X]

private theorem cube_represents : Represents (univ : Finset (Finset X)) id := by
  have he : (univ : Finset (Finset X)).shatterer = univ := by
    apply eq_univ_of_forall
    intro s
    apply mem_shatterer.mpr
    exact fun t ht => ⟨t, mem_univ _, inter_eq_right.mpr ht⟩
  refine ⟨?_, ?_⟩
  · rw [he]
    exact Set.bijOn_id _
  intro x _ y _ hn
  by_contra hb
  apply hn
  ext i
  exact ⟨fun hi => by_contra fun hj => hb ⟨i, mem_union_left _ hi, fun h => hj (h.mp hi)⟩,
    fun hi => by_contra fun hj => hb ⟨i, mem_union_right _ hi, fun h => hj (h.mpr hi)⟩⟩

omit [DecidableEq X] in
private theorem positive {C : Finset (Finset X)} (hne : C.Nonempty) (hp : C ≠ univ) :
    0 < Fintype.card X := by
  rw [Fintype.card_pos_iff]
  by_contra hn
  obtain ⟨x, hx⟩ := hne
  apply hp
  apply eq_univ_of_forall
  intro y
  have he : x = y := by
    ext i
    exact (hn ⟨i⟩).elim
  rwa [← he]

/-- A finite pure constructible complex in which every ridge has
degree at most two and some ridge has degree one, with no partition
of its face poset into intervals topped by facets. -/
theorem exists_nonpartitionable :
    ∃ (V : Type) (_ : Fintype V) (K : Set (Finset V)) (d : ℕ),
      Complex K ∧ (∀ f, Facet K f → f.card = d + 1) ∧ Constructible (d + 1) K ∧
      BoundaryIncidence d K ∧ ¬Partitionable K := by
  obtain ⟨X, _, _, C, hne, hc, hno⟩ := exists_ample_without_representation
  have hp : C ≠ univ := by
    rintro rfl
    exact hno ⟨_, cube_represents⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (positive hne hp).ne'
  refine ⟨X × Bool, inferInstance, generated univ C, d, generated_complex _ hne,
    ?_, ?_, boundary_generated hne hp hd,
    fun h => hno (Partitionable.representation h hc)⟩
  · intro f hf
    obtain ⟨x, _, rfl⟩ := facet_iff.mp hf
    simpa only [card_signed, card_univ] using hd
  simpa only [card_univ, hd] using constructible_generated hc hne univ

end TruthMines.NonpartitionableBall
