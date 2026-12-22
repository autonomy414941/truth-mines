module

public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic
public import Mathlib.Basic.Real.Basic

/-! # A finite common positive direction for the one-chain projection -/

@[expose] public section

open scoped BigOperators

namespace TruthMines.FewDistances.ThreeDistance64

/-- Strict affine half-line constraints have a common solution when every
lower bound is strictly below every upper bound. -/
theorem exists_strict_common_slope {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ)
    (hz : ∀ i ∈ s, b i = 0 → 0 < a i)
    (hlu : ∀ i ∈ s, ∀ j ∈ s, 0 < b i → b j < 0 → -a i / b i < -a j / b j) :
    ∃ q : ℝ, ∀ i ∈ s, 0 < a i + q * b i := by
  let L := s.filter (fun i => 0 < b i)
  let U := s.filter (fun i => b i < 0)
  let r (i : ι) := -a i / b i
  have make (q : ℝ) (hL : ∀ i ∈ L, r i < q) (hU : ∀ i ∈ U, q < r i) :
      ∀ i ∈ s, 0 < a i + q * b i := by
    intro i hi
    rcases lt_trichotomy (b i) 0 with hneg | heq | hpos
    · have h := hU i (Finset.mem_filter.mpr ⟨hi,hneg⟩)
      have hh := (lt_div_iff_of_neg hneg).mp (show q < -a i / b i from h)
      linarith
    · simpa [heq] using hz i hi heq
    · have h := hL i (Finset.mem_filter.mpr ⟨hi,hpos⟩)
      have hh := (div_lt_iff₀ hpos).mp (show -a i / b i < q from h)
      linarith
  by_cases hL : L.Nonempty
  · obtain ⟨i, hi, hiMax⟩ := Finset.exists_max_image L r hL
    by_cases hU : U.Nonempty
    · obtain ⟨j, hj, hjMin⟩ := Finset.exists_min_image U r hU
      have hi' := Finset.mem_filter.mp hi
      have hj' := Finset.mem_filter.mp hj
      have hp : r i < r j := hlu i hi'.1 j hj'.1 hi'.2 hj'.2
      exact ⟨(r i + r j) / 2, make _ (fun k hk => (hiMax k hk).trans_lt (by linarith))
        (fun k hk => (show (r i + r j) / 2 < r j by linarith).trans_le (hjMin k hk))⟩
    · exact ⟨r i + 1, make _ (fun k hk => (hiMax k hk).trans_lt (by linarith))
        (fun k hk => (hU ⟨k,hk⟩).elim)⟩
  · by_cases hU : U.Nonempty
    · obtain ⟨j, hj, hjMin⟩ := Finset.exists_min_image U r hU
      exact ⟨r j - 1, make _ (fun k hk => (hL ⟨k,hk⟩).elim)
        (fun k hk => (show r j - 1 < r j by linarith).trans_le (hjMin k hk))⟩
    · exact ⟨0, make _ (fun k hk => (hL ⟨k,hk⟩).elim) (fun k hk => (hU ⟨k,hk⟩).elim)⟩

/-- Algebraic two-dimensional separation using only the obstruction to
cancelling at most three supports. Values at the two chosen basis
vectors are a and b, with one support normalized to (1,0). -/
theorem exists_common_slope_of_no_three_cancelled {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (e : ι) (he : e ∈ s) (hae : a e = 1) (hbe : b e = 0)
    (hn : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, ∀ u v w : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w →
      0 < u+v+w → u*a i+v*a j+w*a k ≠ 0 ∨ u*b i+v*b j+w*b k ≠ 0) :
    ∃ q : ℝ, ∀ i ∈ s, 0 < a i + q*b i := by
  apply exists_strict_common_slope s a b
  · intro i hi hbi
    by_contra! hai
    have hh := hn i hi e he e he 1 0 (-a i) (by norm_num) (by norm_num) (by linarith) (by linarith)
    simp [hae,hbe,hbi] at hh
  · intro i hi j hj hbi hbj
    let C := (-b j)*a i + b i*a j
    have hc : 0 < C := by
      by_contra! hC
      have hh := hn i hi j hj e he (-b j) (b i) (-C)
        (by linarith) hbi.le (by linarith) (by linarith)
      rcases hh with hh | hh
      · exact hh (by rw [hae,mul_one]; unfold C; ring)
      · exact hh (by rw [hbe,mul_zero,add_zero]; ring)
    change 0 < (-b j)*a i + b i*a j at hc
    have hc' : a j * b i - a i * b j > 0 := by nlinarith only [hc]
    apply (lt_div_iff_of_neg hbj).2
    have hh : (-a i / b i) * b j + a j = (a j * b i - a i*b j) / b i := by
      field_simp [hbi.ne']; ring
    have hp := div_pos hc' hbi
    linarith
/-- A positive combination of three rows having a common lower bound
and a large diagonal is positive in at least one column. Repeated rows or
zero coefficients are permitted. -/
theorem exists_positive_column_of_three_supports (f : Fin 3 → Fin 3 → ℝ) (w : Fin 3 → ℝ)
    {R eps : ℝ} (hR : 3 * eps < R) (heps : 0 ≤ eps) (hw : ∀ i, 0 ≤ w i) (hnz : 0 < ∑ i, w i)
    (hdiag : ∀ i, R - eps ≤ f i i) (hbelow : ∀ i j, -eps ≤ f i j) :
    ∃ j, 0 < ∑ i, w i * f i j := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) w
    Finset.univ_nonempty
  have hmax : (∑ i, w i) ≤ 3 * w j := by
    calc
      _ ≤ ∑ _i : Fin 3, w j := Finset.sum_le_sum hj
      _ = _ := by simp [nsmul_eq_mul]
  have hsum :
      w j * R - (∑ i, w i) * eps ≤ ∑ i, w i * f i j := by
    calc
      _ = ∑ i, ((if i = j then w j * R else 0) - w i * eps) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        simp
      _ ≤ _ := Finset.sum_le_sum (by
        intro i _
        by_cases hij : i = j
        · subst i
          simpa [mul_sub] using mul_le_mul_of_nonneg_left (hdiag j) (hw j)
        · simpa [hij, mul_neg] using mul_le_mul_of_nonneg_left (hbelow i j) (hw i))
  have hRp : 0 < R - 3 * eps := by linarith
  have hjp : 0 < w j := by linarith
  have hh := mul_le_mul_of_nonneg_right hmax heps
  have hp := mul_pos hjp hRp
  exact ⟨j, by nlinarith [hp]⟩

end TruthMines.FewDistances.ThreeDistance64
