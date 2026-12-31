module

public import TruthMines.Results.RationalTwists.Slices

/-!
# A uniform linear grid bound

The zero locus of a fixed nonzero bivariate polynomial meets only
O(m) closed cells of any m by m square grid. The same constant works
after arbitrary uniform dilation of the mesh.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open scoped Polynomial.Bivariate

def touched (P : Curve) (r : Finset ℤ) (d : ℝ) :=
  (r ×ˢ r).filter (touches P d)

private lemma interior_cells {P : Curve} {d : ℝ} (hd : 0 < d)
    {i j : ℤ} (h : touches P d (i,j))
    (h₁ : ¬∃ y ∈ slot d j, P.evalEval (edge d i) y = 0)
    (h₂ : ¬∃ x ∈ slot d i, P.evalEval x (edge d j) = 0)
    (h₃ : ¬∃ x ∈ slot d i, P.evalEval x (edge d (j+1)) = 0) :
    derivative P ≠ 0 ∧ touches (derivative P) d (i,j) := by
  refine ⟨?_,(((touch_split hd h).resolve_left h₁).resolve_left h₂).resolve_left h₃⟩
  intro he
  obtain ⟨x,hx,y,_,hz⟩ := h
  apply h₂
  refine ⟨x,hx,?_⟩
  rw [eq_C_of_derivative_eq_zero he,evalEval_C] at hz ⊢
  exact hz

theorem grid_bound (P : Curve) (hP : P ≠ 0) :
    ∃ C : ℕ, ∀ (r : Finset ℤ) (d : ℝ), 0 < d → #(touched P r d) ≤ C * #r := by
  induction P using WellFounded.induction (measure (fun Q : Curve => Q.natDegree)).wf with
  | h P ih =>
    have hQ : Bivariate.swap P ≠ 0 := (map_ne_zero_iff _ (Bivariate.swap.injective)).mpr hP
    obtain ⟨K,hK⟩ : ∃ K : ℕ, ∀ (r : Finset ℤ) (d : ℝ), 0 < d →
        #(if derivative P ≠ 0 then touched (derivative P) r d else ∅) ≤ K * #r := by
      by_cases h : derivative P = 0
      · exact ⟨0,by simp [h]⟩
      obtain ⟨K,hK⟩ := ih (derivative P) (natDegree_derivative_lt (derivative_ne_zero.mp h)) h
      exact ⟨K,by simpa only [ite_eq_left h] using hK⟩
    refine ⟨sliceCost P + sliceCost (Bivariate.swap P) + sliceCost (Bivariate.swap P) + K,?_⟩
    intro r d hd
    let A := slices P r (edge d) (fun _ => d)
    let B := (slices (Bivariate.swap P) r (edge d) (fun _ => d)).image Prod.swap
    let t (j : ℤ) := edge d (j+1)
    let C := (slices (Bivariate.swap P) r t (fun _ => d)).image Prod.swap
    let D := if derivative P ≠ 0 then touched (derivative P) r d else ∅
    have ht : Function.Injective t := fun _ _ h => add_right_cancel (edge_inj hd h)
    have hsub : touched P r d ⊆ A ∪ B ∪ C ∪ D := by
      rintro ⟨i,j⟩ hz
      obtain ⟨hm,hz⟩ := mem_filter.mp hz
      obtain ⟨hi,hj⟩ := mem_product.mp hm
      simp only [mem_union]
      by_cases h₁ : ∃ y ∈ slot d j, P.evalEval (edge d i) y = 0
      · exact Or.inl (Or.inl (Or.inl (mem_slices hi hj hd h₁)))
      by_cases h₂ : ∃ x ∈ slot d i, P.evalEval x (edge d j) = 0
      · exact Or.inl (Or.inl (Or.inr (swapped_slices hi hj hd h₂)))
      by_cases h₃ : ∃ x ∈ slot d i, P.evalEval x (edge d (j+1)) = 0
      · exact Or.inl (Or.inr (swapped_slices hi hj hd h₃))
      obtain ⟨hne,hz'⟩ := interior_cells hd hz h₁ h₂ h₃
      apply Or.inr
      rw [show D = touched (derivative P) r d from ite_eq_left hne]
      exact mem_filter.mpr ⟨hm,hz'⟩
    have ha : #A ≤ sliceCost P * #r := card_slices hP _ (edge_inj hd) _
    have hb : #B ≤ sliceCost (Bivariate.swap P) * #r :=
      card_image_le.trans (card_slices hQ _ (edge_inj hd) _)
    have hc : #C ≤ sliceCost (Bivariate.swap P) * #r :=
      card_image_le.trans (card_slices hQ _ ht _)
    rw [add_mul,add_mul,add_mul]
    exact (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add ha hb)) hc))
      (hK r d hd)))

end RationalTwists
