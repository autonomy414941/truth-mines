module

public import TruthMines.Results.AffineCapSetBounds.TwoColourings

/-!
# Two simultaneous colourings of Hill's cap

The two partitions disagree at just four of the 112 original addresses.
Each admits a 42-point extension. Choosing the other label on each of
those extensions makes room for 17 further addresses with both labels zero.
-/

@[expose] public section

namespace TruthMines.Results.AffineCapSetBounds.SecantExtension.Hill

open ExtendableTriple TwoColourings

private def checkAvoid (i j r : Fin 9) : Bool :=
  (collect6 (pred i)).all fun x =>
    (collect6 (pred j)).all fun y => !(pred r (negSum6 x y))

private lemma checkAvoid_sound {i j r : Fin 9} (h : checkAvoid i j r = true) :
    Avoid (lift6 (pred i)) (lift6 (pred j)) (lift6 (pred r)) := by
  intro x hx y hy z hz hs
  have hx' := mem_collect6.mpr (mem_lift6.mp hx)
  have hy' := mem_collect6.mpr (mem_lift6.mp hy)
  have hxy := List.all_eq_true.mp (List.all_eq_true.mp h _ hx') _ hy'
  rw [third_code hs, mem_lift6.mp hz] at hxy
  contradiction

set_option maxHeartbeats 8000000 in
private theorem compatibility : ∀ i j r : Fin 9, i ≤ j → j ≤ r → i ≠ r →
    blocked (row i) (row j) (row r) = true ∨
    blocked (col i) (col j) (col r) = true ∨ checkAvoid i j r = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem addresses_cap : ∀ i, checkSecants (pred i) (pred i) = true := by decide +kernel

def pattern : Pattern 6 where
  addr i := lift6 (pred i)
  addr_cap := by
    intro i x hx y hy z hz hs
    obtain rfl := checkSecants_sound (addresses_cap i) hx hy hz hs
    exact ⟨rfl, (ternarySpace_eq_of_two_add_eq_zero hs).symm⟩
  compatible := by
    intro i j r hij hjr hir
    exact (compatibility i j r hij hjr hir).imp_right (Or.imp_right checkAvoid_sound)

theorem card {d n a b k l : ℕ} (T : ExtendableTriple d a b) (U : ExtendableTriple n k l) :
    (pattern.cap T U).card = a * k * 112 + (b * k + a * l) * 42 + b * l * 17 := by
  have count : ∀ i, (collect6 (pred i)).length = (addresses i).length := by decide +kernel
  rw [Pattern.card]
  simp only [pattern, card_lift6, count]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change b*l*17 + (b*k*24 + (b*k*18 + (a*l*24 + (a*k*53 + (a*k*2 +
    (a*l*18 + (a*k*2 + a*k*55))))))) = _
  ring

end TruthMines.Results.AffineCapSetBounds.SecantExtension.Hill
