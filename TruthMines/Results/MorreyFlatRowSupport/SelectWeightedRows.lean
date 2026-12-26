module

public import TruthMines.Results.MorreyFlatRowSupport.AnchorRealization
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! For an arbitrary finite balanced family of nonflat weighted matrices,
there is a pair that can be merged by the actual transport constructions. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

/-- Balanced nonzero coordinates, apart from a single zero, have both signs. -/
private theorem mixed_at_index {I : Type*} [Fintype I] [Nontrivial I]
    (f : I → ℝ) (i : I) (diag : f i = 0) (hf : ∑ j, f j = 0)
    (off : ∀ j, j ≠ i → f j ≠ 0) : ∃ a b, 0 < f a ∧ f b < 0 := by
  classical
  obtain ⟨j,hji⟩ := exists_ne i
  have hz := off j hji
  have pos : ∃ a, 0 < f a := by
    by_contra! nonpos
    have neg : f j < 0 := lt_of_le_of_ne (nonpos j) hz
    have hsum := Finset.sum_neg' (s := Finset.univ) (fun k _ => nonpos k)
      ⟨j,Finset.mem_univ _,neg⟩
    simpa [hf] using hsum
  have neg : ∃ b, f b < 0 := by
    by_contra! nonneg
    have pos' : 0 < f j := lt_of_le_of_ne (nonneg j) (Ne.symm hz)
    have hsum := Finset.sum_pos' (s := Finset.univ) (fun k _ => nonneg k)
      ⟨j,Finset.mem_univ _,pos'⟩
    simpa [hf] using hsum
  obtain ⟨a,ha⟩ := pos
  obtain ⟨b,hb⟩ := neg
  exact ⟨a,b,ha,hb⟩

theorem select_nonflat_rows {I : Type*} [Fintype I] [Nontrivial I] (i₀ : I)
    {K : Set Row} (ho : IsOpen K) (b : Row) (p q : I → Row) (w : I → ℝ)
    (hw : ∀ i, 0 < w i) (hp : ∀ i, p i ≠ b) (hq : ∀ i, q i ∈ K)
    (hbalance : ∀ z ∈ K, ∑ i, lineValue b (w i) (p i) (q i) z = 0) :
    (∃ i j, i ≠ j ∧ lineValue b (w i) (p i) (q i) (q j) = 0) ∨
    (∃ i j, i ≠ j ∧
      (∃ z ∈ K, 0 < lineValue b (w i) (p i) (q i) z ∧
                 0 < lineValue b (w j) (p j) (q j) z) ∧
      (∃ z ∈ K, lineValue b (w i) (p i) (q i) z < 0 ∧
                lineValue b (w j) (p j) (q j) z < 0)) := by
  let L (i : I) (z : K) := lineValue b (w i) (p i) (q i) z
  let anchor (i : I) : K := ⟨q i,hq i⟩
  have diag (i : I) : L i (anchor i) = 0 := by simp [L,anchor,lineValue,area]
  apply Or.imp_right _ (select_at_anchors anchor L i₀ diag (fun i off =>
    mixed_at_index _ i (diag i) (hbalance _ (hq i)) off) ?_ ?_)
  · rintro ⟨i,j,hn,⟨⟨a,ha⟩,h₁,h₂⟩,⟨⟨c,hc⟩,h₃,h₄⟩⟩
    exact ⟨i,j,hn,⟨a,ha,h₁,h₂⟩,c,hc,h₃,h₄⟩
  · intro i j h
    let g := lineValue b (w j) (p j) (q j)
    have hg : IsOpen {z : Row | 0 < g z} :=
      isOpen_lt continuous_const (continuous_lineValue ..)
    obtain ⟨z,hz,hi⟩ := (anchor_both_signs ho (hp i) (hq i) (hw i) _ hg h).1
    exact ⟨⟨z,hz.1⟩,hi,hz.2⟩
  · intro i j h
    let g := lineValue b (w j) (p j) (q j)
    have hg : IsOpen {z : Row | g z < 0} :=
      isOpen_lt (continuous_lineValue ..) continuous_const
    obtain ⟨z,hz,hi⟩ := (anchor_both_signs ho (hp i) (hq i) (hw i) _ hg h).2
    exact ⟨⟨z,hz.1⟩,hi,hz.2⟩

end TruthMines.Results.MorreyFlatRowSupport
end
