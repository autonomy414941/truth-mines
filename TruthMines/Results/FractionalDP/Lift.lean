module

public import TruthMines.Results.FractionalDP.Cover
public import TruthMines.Core.Combinatorics.GraphDegeneracy

/-!
# Passing from a degeneracy order to every DP-cover
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.FractionalDP

variable {V : Type*}

open TruthMines.Core.Combinatorics

variable {W : Type*} {G : SimpleGraph V} {t d q : ℕ} [Fintype V] [Fintype W]

namespace Cover

variable (C : Cover G q W)

/-- The order on the base vertices lifts along the cover projection.
The number of possible changes at each step is independent of q. -/
theorem scheme (degen : Degenerate G d) (free : FanFree G t) :
    ∃ S : Scheme W t d, S.G = C.H ∧
      ∀ i, #(S.zone i) ≤ (Fintype.card V + 1)^2 := by
  obtain ⟨f, strict, bound⟩ := degen.rank univ
  let B (y : W) := univ.filter fun i => C.H.Adj i y ∧ f (C.host i) < f (C.host y)
  have he (y : W) : ∀ i ∈ B y, C.H.Adj y i := fun i h => (mem_filter.mp h).2.1.symm
  have size (y : W) : #(B y) ≤ d := by
    refine le_trans (card_le_card_of_injOn C.host ?_ (C.inj (he y))) (bound (C.host y) (mem_univ _))
    exact fun i hi => mem_filter.mpr
      ⟨mem_univ _, C.project (he y i hi), (mem_filter.mp hi).2.2⟩
  let S : Scheme W t d := {
    G := C.H
    time := f ∘ C.host
    pred := B
    strict := fun e => strict _ (mem_univ _) _ (mem_univ _) (C.project e)
    mem := by simp [B]
    size := size
    sparse := fun y => C.lift_free free y (B y) (he y) }
  refine ⟨S, rfl, Scheme.zone_card (fun i => ?_)⟩
  exact (card_insert_le _ _).trans (Nat.add_le_add_right (C.degree i) 1)

theorem select (degen : Degenerate G d) (free : FanFree G t)
    (A : Rates t d) {η : ℝ} (slack : η ≤ A.target)
    (large : (Fintype.card V : ℝ) *
      (Fintype.card V * (((Fintype.card V : ℝ)+1)^2)^2) ≤ q*(A.target-η)^2) :
    ∃ I : Finset W, C.H.IsIndepSet I ∧ ∀ v, (q : ℝ)*η ≤ #(C.part v ∩ I) := by
  obtain ⟨S,eq,bound⟩ := C.scheme degen free
  rw [← eq]
  apply State.select A S (D := ((Fintype.card V : ℝ)+1)^2)
    (fun i => by exact_mod_cast bound i) C.card_part slack
  rw [C.card, Nat.cast_mul]
  convert mul_le_mul_of_nonneg_left large (Nat.cast_nonneg (α := ℝ) q) using 1 <;> ring

end Cover

end TruthMines.Results.FractionalDP
