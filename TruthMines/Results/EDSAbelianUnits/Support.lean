module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Pi.Basic

/-! Support comparison for a commuting block-permuting action.
It forces the live edge gaps in one nontrivially permuted orbit
to agree up to reversal. -/

@[expose] public section

namespace TruthMines.Results.EDSAbelianUnits.Support

variable {I W : Type*} [AddCommGroup W]

def At (u : I → W) (i : I) : Prop :=
  u i ≠ 0 ∧ ∀ j, j ≠ i → u j = 0

theorem at_ne {u : I → W} {i j : I} (h : At u i) (hn : u j ≠ 0) :
    j = i := by
  by_contra hj
  exact hn (h.2 j hj)

/-- When the two edge colours coincide, their negative terms agree.
When they differ, the positive term matching the first colour
cancels its edge difference. -/
theorem compare {u v bu av : I → W} {i j ib ja : I}
    (hu : At u i) (hv : At v j) (hbu : At bu ib) (hav : At av ja)
    (hib : ib ≠ i) (hja : ja ≠ j) (h : bu - u = av - v) :
    u = v ∨ av = -u := by
  classical
  have hi := congrFun h i
  change bu i - u i = av i - v i at hi
  rw [hbu.2 i hib.symm, zero_sub] at hi
  by_cases hij : i = j
  · subst j
    rw [hav.2 i hja.symm, zero_sub] at hi
    have hvEq : u i = v i := neg_injective hi
    left
    funext k
    by_cases hk : k = i
    · simpa [hk] using hvEq
    · rw [hu.2 k hk, hv.2 k hk]
  · rw [hv.2 i hij, sub_zero] at hi
    have hjai : i = ja := at_ne hav (by rw [← hi]; exact neg_ne_zero.mpr hu.1)
    subst ja
    right
    funext k
    by_cases hk : k = i
    · simpa [hk] using hi.symm
    · simp [hav.2 k hk, hu.2 k hk]

/-- If the first translation moves the second edge's colour, then
the other translation cannot fix the first edge's colour. -/
theorem moves_of_compare {u v bu av : I → W} {i j ib ja : I}
    (hu : At u i) (hv : At v j) (hbu : At bu ib) (hav : At av ja)
    (hja : ja ≠ j) (h : bu - u = av - v) : ib ≠ i := by
  intro he
  subst ib
  have hJ : j = i := by
    by_contra hj
    have e := congrFun h j
    change bu j - u j = av j - v j at e
    rw [hbu.2 j hj, hu.2 j hj, sub_self, hav.2 j hja.symm, zero_sub] at e
    exact hv.1 (neg_eq_zero.mp e.symm)
  have hJA : ja = i := by
    by_contra hj
    have e := congrFun h ja
    change bu ja - u ja = av ja - v ja at e
    rw [hbu.2 ja hj, hu.2 ja hj, sub_self, hv.2 ja hja, sub_zero] at e
    exact hav.1 e.symm
  exact hja (hJA.trans hJ.symm)

end TruthMines.Results.EDSAbelianUnits.Support
