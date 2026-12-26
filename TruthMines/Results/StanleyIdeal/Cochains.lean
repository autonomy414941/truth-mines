module

public import TruthMines.Results.StanleyIdeal.Statement
public import TruthMines.Results.StanleyIdeal.Certificate
public import TruthMines.Results.MaximumDualVC.Partitions

/-!
# The squarefree Koszul differential over the field of two elements

For total multidegree indexed by T and residual monomial indexed by
s ⊆ T, the exterior factor has support T \\ s. Thus the Koszul boundary
takes a function on k-sets to its sums over the immediate subfaces
of (k+1)-sets. This is the simplex operator in MaximumDualVC.
-/

@[expose] public section

namespace TruthMines.Results.StanleyIdeal

open Finset

open MaximumDualVC.Parity

variable {W : Type} [DecidableEq W] {s t : Finset W} {i : W} {f g : Cochain W}

theorem delta_eq_faces (f : Cochain W) (s : Finset W) : delta f s = faces f s := rfl

theorem delta_add (f g : Cochain W) (s : Finset W) :
    faces (f + g) s = faces f s + faces g s := by
  simp [faces, sum_add_distrib]

theorem delta_congr (h : ∀ i ∈ s, f (s.erase i) = g (s.erase i)) :
    faces f s = faces g s := sum_congr rfl h

/-- Cone contraction at a vertex. -/
def contract (i : W) (f : Cochain W) : Cochain W :=
  fun s => if i ∈ s then 0 else f (insert i s)

theorem contract_eq (h : i ∉ s → faces f (insert i s) = 0) :
    faces (contract i f) s = f s := by
  by_cases hi : i ∈ s
  · unfold faces
    rw [sum_eq_single_of_mem i hi]
    · simp [contract, insert_erase hi]
    intro j _ hj
    simp [contract, hi, Ne.symm hj]
  have he := h hi
  unfold faces at he ⊢
  rw [sum_insert hi, erase_insert hi] at he
  have hc : ∑ j ∈ s, contract i f (s.erase j) =
      ∑ j ∈ s, f ((insert i s).erase j) := by
    refine sum_congr rfl ?_
    intro j hj
    have hn : i ≠ j := by rintro rfl; exact hi hj
    simp [contract, hi, erase_insert_of_ne hn]
  rw [hc]
  exact add_left_cancel (he.trans (twice (f s)).symm)

/-- Exactness on faces of a down-set, at squarefree degree t and
residual monomial size k. -/
def ExactAt (B : Set (Finset W)) (t : Finset W) (k : ℕ) : Prop :=
  ∀ f : Cochain W, (∀ s ⊆ t, s.card = k + 1 → s ∈ B → faces f s = 0) →
    ∃ g : Cochain W, ∀ s ⊆ t, s.card = k → s ∈ B → faces g s = f s

variable [Fintype W]

def RangeExact (B : Set (Finset W)) (r : ℕ) : Prop :=
  ∀ (t : Finset W) (k : ℕ), k + Fintype.card W < t.card + r → ExactAt B t k

theorem simplex_exact (a : Finset W) : RangeExact {s | s ⊆ a} a.card := by
  intro t k h f hf
  have hne : (t ∩ a).Nonempty := by
    have := card_union_add_card_inter t a
    have := card_le_univ (t ∪ a)
    exact card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := hne
  obtain ⟨hit, hia⟩ := mem_inter.mp hi
  refine ⟨contract i f, ?_⟩
  intro s hs hc ha
  apply contract_eq
  intro hn
  exact hf _ (insert_subset_iff.mpr ⟨hit, hs⟩) (by rw [card_insert_of_notMem hn, hc])
    (insert_subset_iff.mpr ⟨hia, ha⟩)

end TruthMines.Results.StanleyIdeal
