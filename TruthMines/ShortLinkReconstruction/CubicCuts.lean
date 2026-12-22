module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Three-edge cuts of a cubic bipartite graph
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.ShortLinkReconstruction

private def signOf (b : Bool) : ℤ := if b then 1 else -1

private theorem signOf_ne {a b : Bool} (h : a ≠ b) : signOf a = -signOf b := by
  cases a <;> cases b <;> simp_all [signOf]

/-- If the outer vertices of the three cut edges are distinct, they all
belong to the same bipartition class. This is a signed degree count, with no
planar embedding hypothesis. -/
theorem cubic_bipartite_three_cut_not_mixed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hDeg : ∀ z, (Finset.univ.filter fun w => G.Adj z w).card = 3)
    (color : V → Bool) (hBip : ∀ z w, G.Adj z w → color z ≠ color w)
    (A : Finset V) (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∉ A) (hb : b ∉ A) (hc : c ∉ A)
    (hCut : ∀ z ∉ A, (A.filter fun w => G.Adj z w).card =
      if z ∈ ({a, b, c} : Finset V) then 1 else 0) : color a = color b := by
  let B := Finset.univ \ A
  let w (z t : V) : ℤ := if G.Adj z t then signOf (color z) else 0
  have hAnti (z t : V) : w t z = -w z t := by
    by_cases h : G.Adj z t
    · simpa [w, h, h.symm] using signOf_ne (hBip t z h.symm)
    · have hh : ¬ G.Adj t z := fun he => h he.symm
      simp [w, h, hh]
  have hCount (z : V) (D : Finset V) :
      ∑ t ∈ D, w z t = (↑(D.filter fun t => G.Adj z t).card : ℤ) * signOf (color z) := by
    change (∑ t ∈ D, if G.Adj z t then signOf (color z) else 0) = _
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
  have hInside : (∑ z ∈ A, ∑ t ∈ A, w z t) = 0 := by
    have eq : (∑ z ∈ A, ∑ t ∈ A, w z t) = -(∑ z ∈ A, ∑ t ∈ A, w z t) := calc
      _ = ∑ z ∈ A, ∑ t ∈ A, w t z := Finset.sum_comm
      _ = _ := by
        simp only [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => hAnti z t
    omega
  have hOutside :
      (∑ z ∈ A, ∑ t ∈ B, w z t) = -(∑ t ∈ B, ∑ z ∈ A, w t z) := calc
    _ = ∑ t ∈ B, ∑ z ∈ A, w z t := Finset.sum_comm
    _ = _ := by
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun z _ => hAnti t z
  have hUnion : A ∪ B = Finset.univ := by simp [B]
  have hd : Disjoint A B := Finset.disjoint_sdiff
  have hBoth (z : V) :
      (∑ t ∈ Finset.univ, w z t) = (∑ t ∈ A, w z t) + ∑ t ∈ B, w z t := by
    rw [← Finset.sum_union hd, hUnion]
  have hTot : (∑ z ∈ A, ∑ t ∈ Finset.univ, w z t) = ∑ z ∈ A, ∑ t ∈ B, w z t := by
    simp only [hBoth, Finset.sum_add_distrib, hInside, zero_add]
  have hMultiple : (∑ z ∈ A, ∑ t ∈ Finset.univ, w z t) =
      3 * ∑ z ∈ A, signOf (color z) := by
    simp only [hCount, hDeg, Nat.cast_ofNat, Finset.mul_sum]
  let C : Finset V := {a, b, c}
  have hCBS : C ⊆ B := by
    intro z hz
    change z ∈ ({a, b, c} : Finset V) at hz
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hz :
      z = a ∨ z = b ∨ z = c) with rfl | rfl | rfl <;> simp [B, *]
  have hCards : (∑ t ∈ B, ∑ z ∈ A, w t z) = ∑ t ∈ C, signOf (color t) := calc
    _ = ∑ t ∈ B, if t ∈ C then signOf (color t) else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      have hn : t ∉ A := (Finset.mem_sdiff.mp ht).2
      rw [hCount, hCut t hn]
      change (↑((if t ∈ C then 1 else 0) : ℕ) : ℤ) * signOf (color t) = _
      split <;> simp
    _ = _ := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hCBS]
  have hThree : (∑ t ∈ C, signOf (color t)) =
      signOf (color a) + signOf (color b) + signOf (color c) := by
    simp [C, hab, hac, hbc, add_assoc]
  rw [hMultiple, hOutside, hCards, hThree] at hTot
  by_contra h
  cases hca : color a <;> cases hcb : color b <;> cases hcc : color c <;>
    try simp [hca, hcb] at h
  all_goals simp [signOf, hca, hcb, hcc] at hTot; omega

#print axioms cubic_bipartite_three_cut_not_mixed

end TruthMines.ShortLinkReconstruction
