module

public import TruthMines.Results.TridiscGrowth.Product
public import Mathlib.Data.Fin.VecNotation

/-!
# Assembling the scalar witness

Each of the three levels multiplies the sum of singleton coefficients by
`t / 2` with `t²` children and preserves the bound one on the torus.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TridiscGrowth

variable {m t : ℕ}

def firstChildren (S : Set (Leaf m)) (b : Axis) (k : ℕ) : Set (Leaf m) :=
  {j | j ∈ S ∧ (j b).val < k}

def child (S : Set (Leaf m)) (b : Axis) (i : Fin m) : Set (Leaf m) :=
  {j | j ∈ S ∧ j b = i}

def AgreeBefore (S : Set (Leaf m)) (b : Axis) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ a, a < b → i a = j a

lemma split_children {S : Set (Leaf m)} {b : Axis} (h : AgreeBefore S b) (i : Fin m) :
    Split b (firstChildren S b i.val) (child S b i) (firstChildren S b (i.val + 1)) := by
  constructor
  · intro j hj
    exact ⟨hj.1, Nat.lt_succ_of_lt hj.2⟩
  · intro j hj
    exact ⟨hj.1, by rw [hj.2]; exact Nat.lt_succ_self _⟩
  · intro j hj k hk a
    have hl : j b < k b := by rw [hk.2]; exact hj.2
    split
    · next he =>
      apply rank_lt_of_first a b (h k hk.1 j hj.1)
      simpa only [he, ite_true] using hl
    · next he =>
      apply rank_lt_of_first a b (h j hj.1 k hk.1)
      simpa only [he, ite_false] using hl

lemma good_node {S : Set (Leaf (t ^ 2))} {b : Axis} {c : ℂ}
    (ht : 0 < t) (h : AgreeBefore S b) (g : ∀ i, Good (child S b i) c) :
    Good S ((t : ℂ) / 2 * c) := by
  have work (k : ℕ) (hk : k ≤ t ^ 2) : partialRow (firstChildren S b k) b t k c := by
    induction k with
    | zero => exact emptyRow _ _ _ _
    | succ k ih =>
      exact (ih (Nat.le_of_succ_le hk)).extend (split_children h ⟨k, hk⟩) (g _)
  have he : firstChildren S b (t ^ 2) = S := by
    ext j
    exact and_iff_left (j b).isLt
  have hh := work (t ^ 2) le_rfl
  rw [he] at hh
  exact hh.finish ht

theorem scalar_wave (ht : 0 < t) :
    Good (Set.univ : Set (Leaf (t ^ 2))) ((t : ℂ) ^ 3 / 8) := by
  rw [show (t : ℂ) ^ 3 / 8 = (t : ℂ) / 2 * (t / 2 * (t / 2 * 1)) by ring]
  refine good_node (b := 0) ht (fun _ _ _ _ a ha => (Fin.not_lt_zero a ha).elim) ?_
  intro i
  refine good_node (b := 1) ht ?_ ?_
  · intro j hj k hk a ha
    have e : a = 0 := (show ∀ x : Fin 3, x < 1 → x = 0 by decide) a ha
    rw [e]
    exact hj.2.trans hk.2.symm
  intro l
  refine good_node (b := 2) ht ?_ ?_
  · intro j hj k hk a ha
    rcases (show ∀ x : Fin 3, x < 2 → x = 0 ∨ x = 1 by decide) a ha with rfl | rfl
    · exact hj.1.2.trans hk.1.2.symm
    · exact hj.2.trans hk.2.symm
  intro r
  exact good_atom (j := ![i, l, r]) ⟨⟨⟨Set.mem_univ _, rfl⟩, rfl⟩, rfl⟩

end TruthMines.Results.TridiscGrowth
