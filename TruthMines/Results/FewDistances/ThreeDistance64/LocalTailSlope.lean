module

public import TruthMines.Results.FewDistances.ThreeDistance64.LocalZeroHeight

/-! # Local chords have a uniform height cap near a horizontal edge -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {α β : ℝ} {lam : Fin 3 → ℝ}

private theorem LocalSilhouette.positive_height_le_of_all_coordinates
    (B : BipyramidBalance P U D lam α β) (t : Fin 3 → ℝ) (ht : ∑ i,t i=0)
    {z M : ℝ} (hz : 0<z) (hM : ∀ i,|t i|≤M) (h12 : lam 1≤lam 2)
    (L : LocalSilhouette P U D (z • (U-D)+∑ i,t i • P i))
    (hU : Submodule.span ℝ (Set.range (fun i => P i-U))=⊤)
    (hD : Submodule.span ℝ (Set.range (fun i => P i-D))=⊤) :
    z≤max α β*M/lam 1 := by
  have h := L.apex_arrays_not_all_positive B t ht hz hU hD
  push Not at h
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := h
  have hij : i≠j := by
    intro h
    subst j
    have he : β*(lam i-α*(t i/z))+α*(lam i+β*(t i/z))=lam i := by
      calc
        _ = (α+β)*lam i := by ring
        _ = _ := by rw [B.apex_sum,one_mul]
    have hi' := mul_nonpos_of_nonneg_of_nonpos B.down_pos.le hi
    have hj' := mul_nonpos_of_nonneg_of_nonpos B.up_pos.le hj
    linarith only [he,hi',hj',B.base_pos i]
  have hN (k : Fin 3) (hk : k≠0) : lam 1≤lam k := by
    fin_cases k
    · exact (hk rfl).elim
    · exact le_rfl
    · exact h12
  apply (le_div_iff₀ (B.base_pos 1)).2
  by_cases he : i=0
  · have hj' : j≠0 := fun h => hij (he.trans h.symm)
    have hJ : lam j*z≤β*(-t j) := by
      apply (le_div_iff₀ hz).mp
      rw [mul_neg,neg_div,mul_div_assoc]
      linarith only [hj]
    calc
      _ ≤ lam j*z := by simpa only [mul_comm z] using mul_le_mul_of_nonneg_right (hN j hj') hz.le
      _ ≤ β*(-t j) := hJ
      _ ≤ _ := mul_le_mul (le_max_right _ _) ((neg_le_abs _).trans (hM j))
        (by
          have hh := mul_nonneg (B.base_pos j).le hz.le
          by_contra! hh'
          linarith only [hh,hJ,mul_neg_of_pos_of_neg B.down_pos hh'])
        (B.down_pos.le.trans (le_max_right _ _))
  · have hI : lam i*z≤α*t i := by
      apply (le_div_iff₀ hz).mp
      rw [mul_div_assoc]
      linarith only [hi]
    calc
      _ ≤ lam i*z := by simpa only [mul_comm z] using mul_le_mul_of_nonneg_right (hN i he) hz.le
      _ ≤ α*t i := hI
      _ ≤ _ := mul_le_mul (le_max_left _ _) ((le_abs_self _).trans (hM i))
        (by
          have hh := mul_nonneg (B.base_pos i).le hz.le
          by_contra! hh'
          linarith only [hh,hI,mul_neg_of_pos_of_neg B.up_pos hh'])
        (B.up_pos.le.trans (le_max_left _ _))

/-- The two distinct nonpositive apex coefficients include at least
one of the two larger base weights. -/
theorem LocalSilhouette.height_le_of_all_coordinates
    (B : BipyramidBalance P U D lam α β) (t : Fin 3 → ℝ) (ht : ∑ i,t i=0)
    (z M : ℝ) (hM : ∀ i,|t i|≤M) (h12 : lam 1≤lam 2)
    (L : LocalSilhouette P U D (z • (U-D)+∑ i,t i • P i))
    (hU : Submodule.span ℝ (Set.range (fun i => P i-U))=⊤)
    (hD : Submodule.span ℝ (Set.range (fun i => P i-D))=⊤) :
    |z|≤max α β*M/lam 1 := by
  rcases lt_trichotomy z 0 with h|rfl|h
  · let t' (i : Fin 3) := -t i
    have ht' : ∑ i,t' i=0 := by simp [t',Finset.sum_neg_distrib,ht]
    have hM' (i : Fin 3) : |t' i|≤M := by simpa only [t',abs_neg] using hM i
    have he : (-z) • (U-D)+∑ i,t' i • P i= -(z • (U-D)+∑ i,t i • P i) := by
      simp only [t',neg_smul,Finset.sum_neg_distrib,neg_add]
    have L' : LocalSilhouette P U D ((-z) • (U-D)+∑ i,t' i • P i) := by
      rw [he,← neg_one_smul ℝ]
      exact L.smul (-1)
    rw [abs_of_neg h]
    exact L'.positive_height_le_of_all_coordinates B t' ht' (neg_pos.mpr h) hM' h12 hU hD
  · rw [abs_zero]
    have hA := B.up_pos.le.trans (le_max_left α β)
    have hM' := (abs_nonneg (t 0)).trans (hM 0)
    exact div_nonneg (mul_nonneg hA hM') (B.base_pos 1).le
  · rw [abs_of_pos h]
    exact L.positive_height_le_of_all_coordinates B t ht h hM h12 hU hD

end TruthMines.FewDistances.ThreeDistance64
