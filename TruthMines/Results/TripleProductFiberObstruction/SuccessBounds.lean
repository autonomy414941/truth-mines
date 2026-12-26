/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement
public import TruthMines.Results.TripleProductFiberObstruction.Recovery
public import TruthMines.Results.TripleProductFiberObstruction.Specialization

/-!
# Counting actual successful labels and unordered squared pairs

Each choice of a second and a third line contributes only one squared
pair. The same pointwise argument on the central locus controls its
intrinsic measure, without specializing an almost-everywhere bound.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open MeasureTheory
open scoped Classical

variable {k : ℕ} {x r : Circle} {w : Twists} {β : Fin (k+1) → Circle}

private lemma squared_sign (r y : Circle) : squaredPair r (-y) = squaredPair r y := by
  rw [squaredPair,squaredPair,div_neg,neg_sq,neg_sq]

private lemma squared_swap (r y : Circle) : squaredPair r (r/y) = squaredPair r y := by
  rw [squaredPair,squaredPair,div_div_cancel]
  exact Set.pair_comm _ _

private lemma count_squared {X : Set Circle} (h : X ⊆ (candidates x r w β : Set Circle)) :
    (squaredPair r '' X).encard ≤ ↑(2*(k+1)) := by
  let c (t : Fin 2 × Fin (k+1)) := squaredPair r (x * w t.1 * β 0 / (w 0 * β t.2))
  have hs : squaredPair r '' X ⊆ (Finset.univ.image c : Finset (Set Circle)) := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨⟨i,l,a,b⟩,_,rfl⟩ := Finset.mem_image.mp (h hy)
    refine Finset.mem_image.mpr ⟨(i,l),Finset.mem_univ _,?_⟩
    cases a <;> cases b <;> simp only [c,Bool.false_eq_true,↓reduceIte,squared_swap,squared_sign]
  refine (Set.encard_mono hs).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Finset.card_image_le (s := Finset.univ) (f := c)).trans
    (by simp : (Finset.univ : Finset (Fin 2 × Fin (k+1))).card ≤ 2*(k+1))

public lemma success_bounds {μ : Measure Label} (hμ : ae μ = ae reference)
    {w : Side → Twists} {β : Side → Fin (k+1) → Circle} {S : Set Label}
    (bound : ∀ (x : Circle) (s : Side), (x,s) ∈ S →
      {y | (y,s) ∈ S} ⊆ (candidates x s.1 (w s) (β s) : Set Circle)) :
    RecoveryBound w β μ S := by
  have hf (s : Side) : {y | (y,s) ∈ S}.Finite := by
    rcases ({y | (y,s) ∈ S} : Set Circle).eq_empty_or_nonempty with he|⟨x,hx⟩
    · rw [he]
      exact Set.finite_empty
    · exact (Finset.finite_toSet _).subset (bound x s hx)
  refine ⟨?_,null_of_finite_fibers (ν := Measure.haar) hμ hf,?_⟩
  · intro s X
    refine ⟨fun x hx => bound x s hx,?_⟩
    rcases X.eq_empty_or_nonempty with he|⟨x,hx⟩
    · simp [he]
    · refine ⟨(Set.encard_mono (bound x s hx)).trans ?_,count_squared (bound x s hx)⟩
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast candidates_card x s.1 (w s) (β s)
  · exact null_of_finite_fibers (ν := (Measure.haar : Measure (Circle × Circle)))
      (S := {p | (p.1,centralSide p.2) ∈ S}) rfl (fun s => hf (centralSide s))

end TruthMines.Results.TripleProductFiberObstruction
