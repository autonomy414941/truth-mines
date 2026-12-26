module

public import TruthMines.Results.StanleyPowers.Statement
public import TruthMines.Results.StanleyIdeal.Koszul

/-!
# Koszul strands in two groups of variables

The second group consists of the two new variables. In characteristic
two we can add the two differentials without a sign convention. A pair
(s,y) indexes the variables retained in the monomial rather than in
the exterior factor. The differential increases their total number.
-/

@[expose] public section

namespace TruthMines.Results.StanleyPowers

open Finset StanleyIdeal MaximumDualVC.Parity

variable {W : Type} [DecidableEq W]

theorem total_add (f g : Chain W) (y : Finset Bool) (s : Finset W) :
    total (f + g) y s = total f y s + total g y s := by
  simp [total, delta, sum_add_distrib, add_add_add_comm]

theorem total_total (f : Chain W) (y : Finset Bool) (s : Finset W) :
    total (total f) y s = 0 := by
  let g := fun t => faces (fun z => f z t) y
  let h := fun z => faces (f z) s
  change faces (faces (f y) + g) s + faces (h + faces (fun z => f z s)) y = 0
  have he : faces g s = faces h y := by
    unfold g h faces
    exact sum_comm
  rw [delta_add, delta_add, faces_faces, faces_faces, zero_add, add_zero, he, twice]

variable {D : Finset Bool → Set (Finset W)} {T : Finset W} {E : Finset Bool} {k : ℕ}

def Rising (D : Finset Bool → Set (Finset W)) : Prop :=
  ∀ y z, y ⊆ z → ∀ s t, s ⊆ t → s ∈ D y → t ∈ D z

theorem total_supported (hd : Rising D) {g : Chain W} (hg : Supported D T E k 1 g) :
    Supported D T E k 0 (total g) := by
  intro y hy s hs hc hn
  unfold total delta
  rw [sum_eq_zero, sum_eq_zero, add_zero]
  · intro j hj
    refine hg _ ((erase_subset j y).trans hy) _ hs ?_
      (fun h => hn (hd _ _ (erase_subset _ _) _ _ Subset.rfl h))
    rw [card_erase_of_mem hj]
    have := card_pos.mpr (show y.Nonempty from ⟨_,hj⟩)
    omega
  intro i hi
  refine hg _ hy _ ((erase_subset i s).trans hs) ?_
    (fun h => hn (hd _ _ Subset.rfl _ _ (erase_subset _ _) h))
  rw [card_erase_of_mem hi]
  have := card_pos.mpr (show s.Nonempty from ⟨_,hi⟩)
  omega

end TruthMines.Results.StanleyPowers
