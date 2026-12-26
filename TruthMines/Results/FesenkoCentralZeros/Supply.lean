module

public import TruthMines.Results.FesenkoCentralZeros.Pairs
public import TruthMines.Results.FesenkoCentralZeros.SquareClasses
public import TruthMines.Results.FesenkoCentralZeros.QuadraticLines

/-!
# A lower bound for sections over the same field as the analytic calculation
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

variable {A B C : ℤ} [(curve A B C).IsElliptic]
  {X : ℕ} {P Q : Finset ℕ} {r : ℕ → ℤ}
  {K : Type*} [Field K] [NumberField K] [DecidableEq K] [IsGalois ℚ K]

theorem section_supply (hx : 2*scale A B C < X)
    (hd : directions A B C X P Q r)
    (hk : ∀ t : ℤ, t.natAbs ≤ scale A B C * X → IsSquare (t : K)) :
    countBound P Q (torsionSize ((curve A B C).baseChange K)) ≤
      Module.finrank ℤ ((curve A B C).baseChange K).toAffine.Point := by
  have hX := scale_leaves_room hx
  have h : ∀ e ∈ P ×ˢ Q, ∃ a b, Lift A B C X r e.1 e.2 a b :=
    fun e he ↦ lift_pair hd hX (mem_product.mp he).1 (mem_product.mp he).2
  choose! a b hl using h
  obtain ⟨T, ht, hsize, hgood⟩ := keep_pairs hx hd a b hl
  let w (e : ℕ × ℕ) := radicand A B C (a e) (b e)
  have hs (p) (hp : p ∈ P ∪ Q) : p.Prime ∧ X < p :=
    ⟨(hd.2.1 p hp).1, (hd.2.1 p hp).2.1⟩
  have hw (e) (he : e ∈ T) : w e ≠ 0 ∧ (w e).natAbs < X^5 ∧
      (e.1 : ℤ) ∣ w e ∧ ¬(e.1 : ℤ)^2 ∣ w e ∧
      (e.2 : ℤ) ∣ w e ∧ ¬(e.2 : ℤ)^2 ∣ w e := by
    have hv := hl e (ht he)
    obtain ⟨hp,hq⟩ := mem_product.mp (ht he)
    obtain ⟨hp₁, hp₂⟩ := exact_divisor (hd.2.1 _ (mem_union_left Q hp))
      hv.redP hv.unitP (hgood e he).1
    have hq' := exact_divisor (hd.2.1 _ (mem_union_right P hq))
      hv.redQ hv.unitQ (hgood e he).2
    refine ⟨?_, (hv.small hx).2, hp₁, hp₂, hq'⟩
    exact mul_ne_zero (fun heq ↦ hv.unitP (heq ▸ dvd_zero _)) hv.nonzero
  obtain ⟨V, hv, hcount, hsq⟩ := distinct_classes (by omega : 1 ≤ X) hs hd.1 w T ht hw
  have hlower : V.card ≤ Module.finrank ℤ ((curve A B C).baseChange K).toAffine.Point +
      torsionSize ((curve A B C).baseChange K) := by
    rw [← Fintype.card_coe]
    refine count_quadratic (fun i : V ↦ a i) (fun i ↦ b i) ?_ ?_ ?_
    · intro i heq
      apply (hl _ (ht (hv i.property))).unitP
      rw [heq]
      exact dvd_zero _
    · intro i
      have hi := ht (hv i.property)
      obtain ⟨hp,hq⟩ := mem_product.mp hi
      refine (hl _ hi).smooth hX (hd.2.1 _ (mem_union_left _ hp))
        (hd.2.1 _ (mem_union_right _ hq)) ?_ hk
      intro heq
      exact disjoint_left.mp hd.1 hp (heq.symm ▸ hq)
    · exact fun i j hne ↦ hsq _ i.property _ j.property (fun e ↦ hne (Subtype.ext e))
  unfold countBound
  omega

end TruthMines.Results.FesenkoCentralZeros
