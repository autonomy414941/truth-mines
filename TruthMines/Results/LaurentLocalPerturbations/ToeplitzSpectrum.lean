module

public import TruthMines.Results.LaurentLocalPerturbations.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Spectra of the Toeplitz Sections of `z + z⁻¹ / 4`

General facts about spectra of complex square matrices (membership through the determinant or an
eigenvector, and the identification of the spectrum with a set of `n` known eigenvalues), followed
by the exact spectrum of the Toeplitz section `T_j(a)` for `a(z) = z + z⁻¹ / 4`:

  `σ(T_j(a)) = {cos ((k + 1) π / (j + 1)) | k < j}`,

with eigenvectors `v_p = 2^p sin ((p + 1) θ)`. The eigenvalues are `π / (j + 1)`-dense in `[-1, 1]`,
so the Toeplitz limit set is `Λ(a) = lim_j σ(T_j(a)) = [-1, 1]` in the Hausdorff metric.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Real

namespace TruthMines.Results.LaurentLocalPerturbations

/-! ## Spectra of complex square matrices -/

section MatrixSpectrum

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem mem_spectrum_matrix_iff_det (M : Matrix n n ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ M ↔ (algebraMap ℂ (Matrix n n ℂ) μ - M).det = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]

theorem mem_spectrum_of_mulVec_eq {M : Matrix n n ℂ} {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (h : M.mulVec v = μ • v) : μ ∈ spectrum ℂ M := by
  rw [mem_spectrum_matrix_iff_det, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, h, Matrix.algebraMap_eq_diagonal]
  ext i
  simp [Matrix.mulVec_diagonal]

theorem spectrum_matrix_subset_roots (M : Matrix n n ℂ) :
    spectrum ℂ M ⊆ ↑M.charpoly.roots.toFinset := by
  intro μ hμ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero]
  exact hμ

theorem card_charpoly_roots_toFinset_le (M : Matrix n n ℂ) :
    M.charpoly.roots.toFinset.card ≤ Fintype.card n :=
  (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (Matrix.charpoly_natDegree_eq_dim M).le)

/-- If a finite set `E` of at least `card n` complex numbers consists of eigenvalues of `M`, then
`E` is the whole spectrum of `M`. -/
theorem spectrum_matrix_eq_of_card_le (M : Matrix n n ℂ) (E : Finset ℂ)
    (hE : ∀ μ ∈ E, μ ∈ spectrum ℂ M) (hcard : Fintype.card n ≤ E.card) :
    spectrum ℂ M = ↑E := by
  have hER : E ⊆ M.charpoly.roots.toFinset := fun μ hμ => by
    have := spectrum_matrix_subset_roots M (hE μ hμ)
    exact_mod_cast this
  have heq : E = M.charpoly.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hER ((card_charpoly_roots_toFinset_le M).trans hcard)
  apply Subset.antisymm
  · intro μ hμ
    rw [heq]
    exact spectrum_matrix_subset_roots M hμ
  · intro μ hμ
    exact hE μ hμ

end MatrixSpectrum

/-! ## Coefficients and a summation lemma -/

theorem ellipseSymbol_apply (k : ℤ) :
    ellipseSymbol k = if k = 1 then 1 else if k = -1 then 1 / 4 else 0 := by
  by_cases h1 : k = 1
  · subst h1
    simp [ellipseSymbol]
  by_cases h2 : k = -1
  · subst h2
    simp [ellipseSymbol]
  simp [ellipseSymbol, h1, h2]

/-- Summing an indicator of the integer site `t` over `Fin j` picks out the value at `t`, provided
the summand vanishes when `t` lies outside `0, …, j - 1`. -/
theorem sum_fin_ite_coe_eq {j : ℕ} (W : ℤ → ℂ) (t : ℤ) (ht : ¬ (0 ≤ t ∧ t < j) → W t = 0) :
    (∑ q : Fin j, if ((q : ℕ) : ℤ) = t then W ((q : ℕ) : ℤ) else 0) = W t := by
  by_cases h : 0 ≤ t ∧ t < j
  · have hq : t.toNat < j := by omega
    have e : (((⟨t.toNat, hq⟩ : Fin j) : ℕ) : ℤ) = t := by
      simp only
      omega
    rw [Finset.sum_eq_single ⟨t.toNat, hq⟩]
    · simp only [e, ↓reduceIte]
    · intro b _ hb
      split_ifs with hbt
      · exfalso
        apply hb
        exact Fin.ext (by simp only; omega)
      · rfl
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · rw [ht h]
    apply Finset.sum_eq_zero
    intro q _
    have hqlt := q.isLt
    split_ifs with hqt
    · exfalso
      exact h ⟨by omega, by omega⟩
    · rfl

/-- The `p`-th coordinate of `T_j(a) v` for `a(z) = z + z⁻¹ / 4` and `v_q = W q`, when `W`
vanishes at the two outer sites `-1` and `j`. -/
theorem toeplitzSection_mulVec_apply {j : ℕ} (W : ℤ → ℂ) (hW₀ : W (-1) = 0) (hWj : W j = 0)
    (p : Fin j) :
    (toeplitzSection ellipseSymbol j).mulVec (fun q => W ((q : ℕ) : ℤ)) p =
      W (((p : ℕ) : ℤ) - 1) + W (((p : ℕ) : ℤ) + 1) / 4 := by
  have hp := p.isLt
  change (∑ q : Fin j, ellipseSymbol (((p : ℕ) : ℤ) - ((q : ℕ) : ℤ)) * W ((q : ℕ) : ℤ)) = _
  have hsplit : ∀ q : Fin j,
      ellipseSymbol (((p : ℕ) : ℤ) - ((q : ℕ) : ℤ)) * W ((q : ℕ) : ℤ) =
        (if ((q : ℕ) : ℤ) = ((p : ℕ) : ℤ) - 1 then W ((q : ℕ) : ℤ) else 0) +
        (if ((q : ℕ) : ℤ) = ((p : ℕ) : ℤ) + 1 then W ((q : ℕ) : ℤ) / 4 else 0) := by
    intro q
    rw [ellipseSymbol_apply]
    split_ifs <;> first | (exfalso; omega) | ring1
  rw [Finset.sum_congr rfl fun q _ => hsplit q, Finset.sum_add_distrib]
  rw [sum_fin_ite_coe_eq W _ (fun h => by
    have : ((p : ℕ) : ℤ) - 1 = -1 := by omega
    rw [this, hW₀])]
  rw [sum_fin_ite_coe_eq (fun t => W t / 4) _ (fun h => by
    have : ((p : ℕ) : ℤ) + 1 = j := by omega
    simp only [this, hWj, zero_div])]

/-! ## The sine eigenvectors -/

/-- The amplitude `2^t sin ((t + 1) θ)` of the sine eigenvector at the integer site `t`. -/
noncomputable def sineAmplitude (θ : ℝ) (t : ℤ) : ℂ :=
  (2 : ℂ) ^ t * (Real.sin (((t : ℝ) + 1) * θ) : ℂ)

theorem sineAmplitude_recurrence (θ : ℝ) (p : ℤ) :
    sineAmplitude θ (p - 1) + sineAmplitude θ (p + 1) / 4 =
      (Real.cos θ : ℂ) * sineAmplitude θ p := by
  unfold sineAmplitude
  set A := ((p : ℝ) + 1) * θ
  have h1 : (((p - 1 : ℤ) : ℝ) + 1) * θ = A - θ := by simp only [A]; push_cast; ring
  have h2 : (((p + 1 : ℤ) : ℝ) + 1) * θ = A + θ := by simp only [A]; push_cast; ring
  have hs : Real.sin (A - θ) + Real.sin (A + θ) = 2 * Real.cos θ * Real.sin A := by
    rw [Real.sin_sub, Real.sin_add]; ring
  have hc : (Real.sin (A - θ) : ℂ) + (Real.sin (A + θ) : ℂ) =
      2 * (Real.cos θ : ℂ) * (Real.sin A : ℂ) := by exact_mod_cast hs
  rw [h1, h2, zpow_sub₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_one]
  linear_combination (2 : ℂ) ^ p / 2 * hc

theorem sineAmplitude_neg_one (θ : ℝ) : sineAmplitude θ (-1) = 0 := by
  simp [sineAmplitude]

/-- The angle `(k + 1) π / (j + 1)` of the `k`-th eigenvalue of `T_j(a)`. -/
noncomputable def toeplitzAngle (j k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * π / ((j : ℝ) + 1)

theorem sineAmplitude_toeplitzAngle_self (j k : ℕ) :
    sineAmplitude (toeplitzAngle j k) j = 0 := by
  unfold sineAmplitude toeplitzAngle
  have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
  have : ((j : ℤ) : ℝ) + 1 = (j : ℝ) + 1 := by push_cast; ring
  rw [this, show ((j : ℝ) + 1) * (((k : ℝ) + 1) * π / ((j : ℝ) + 1)) = ((k + 1 : ℕ) : ℝ) * π by
    push_cast; field_simp, Real.sin_nat_mul_pi]
  simp

theorem toeplitzAngle_pos (j k : ℕ) : 0 < toeplitzAngle j k := by
  unfold toeplitzAngle
  have := Real.pi_pos
  positivity

theorem toeplitzAngle_lt_pi {j k : ℕ} (hk : k < j) : toeplitzAngle j k < π := by
  unfold toeplitzAngle
  have hpi := Real.pi_pos
  have hkj : (k : ℝ) + 1 < (j : ℝ) + 1 := by
    have : (k : ℝ) < j := by exact_mod_cast hk
    linarith
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- `cos ((k + 1) π / (j + 1))` is an eigenvalue of `T_j(a)` for every `k < j`. -/
theorem cos_toeplitzAngle_mem_spectrum {j : ℕ} (k : Fin j) :
    (Real.cos (toeplitzAngle j k) : ℂ) ∈ spectrum ℂ (toeplitzSection ellipseSymbol j) := by
  set θ := toeplitzAngle j k
  have hj : 0 < j := lt_of_le_of_lt (Nat.zero_le _) k.isLt
  refine mem_spectrum_of_mulVec_eq (v := fun q => sineAmplitude θ ((q : ℕ) : ℤ)) ?_ ?_
  · intro hv
    have h0 := congrFun hv ⟨0, hj⟩
    simp only [Pi.zero_apply, sineAmplitude, Nat.cast_zero, Int.cast_zero, zero_add, one_mul,
      zpow_zero] at h0
    have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi (toeplitzAngle_pos _ _) (toeplitzAngle_lt_pi k.isLt)
    exact hsin.ne' (by exact_mod_cast h0)
  · ext p
    rw [toeplitzSection_mulVec_apply _ (sineAmplitude_neg_one θ)
      (sineAmplitude_toeplitzAngle_self j k), sineAmplitude_recurrence]
    rfl

/-- The `j` eigenvalues `cos ((k + 1) π / (j + 1))`, `k < j`, of `T_j(a)`. -/
noncomputable def toeplitzEigenvalues (j : ℕ) : Finset ℂ :=
  Finset.univ.image fun k : Fin j => (Real.cos (toeplitzAngle j k) : ℂ)

theorem card_toeplitzEigenvalues (j : ℕ) : (toeplitzEigenvalues j).card = j := by
  unfold toeplitzEigenvalues
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro k l hkl
  have hcos : Real.cos (toeplitzAngle j k) = Real.cos (toeplitzAngle j l) :=
    Complex.ofReal_injective hkl
  have hmem : ∀ m : Fin j, toeplitzAngle j m ∈ Icc 0 π := fun m =>
    ⟨(toeplitzAngle_pos _ _).le, (toeplitzAngle_lt_pi m.isLt).le⟩
  have hang := Real.injOn_cos (hmem k) (hmem l) hcos
  unfold toeplitzAngle at hang
  have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hpi := Real.pi_pos.ne'
  rw [div_left_inj' hj] at hang
  have : (k : ℝ) = l := by
    have := mul_right_cancel₀ hpi hang
    linarith
  exact Fin.ext (by exact_mod_cast this)

/-- The exact spectrum of the Toeplitz section: `σ(T_j(a)) = {cos ((k + 1) π / (j + 1)) | k < j}`. -/
theorem spectrum_toeplitzSection (j : ℕ) :
    spectrum ℂ (toeplitzSection ellipseSymbol j) = ↑(toeplitzEigenvalues j) := by
  refine spectrum_matrix_eq_of_card_le _ _ ?_ ?_
  · intro μ hμ
    unfold toeplitzEigenvalues at hμ
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hμ
    exact cos_toeplitzAngle_mem_spectrum k
  · rw [Fintype.card_fin, card_toeplitzEigenvalues]

theorem toeplitzEigenvalues_subset (j : ℕ) :
    (↑(toeplitzEigenvalues j) : Set ℂ) ⊆ (fun x : ℝ => (x : ℂ)) '' Icc (-1) 1 := by
  intro μ hμ
  unfold toeplitzEigenvalues at hμ
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hμ)
  exact ⟨_, ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, rfl⟩

/-- Every `x ∈ [-1, 1]` lies within `π / (j + 1)` of an eigenvalue of `T_j(a)`. -/
theorem exists_toeplitzEigenvalue_near {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∃ k : Fin j, |x - Real.cos (toeplitzAngle j k)| ≤ π / ((j : ℝ) + 1) := by
  set θ := Real.arccos x
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg x
  have hθπ : θ ≤ π := Real.arccos_le_pi x
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  set h := π / ((j : ℝ) + 1) with hhdef
  have hpi := Real.pi_pos
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hh : 0 < h := div_pos hpi hj1
  set t := θ / h with htdef
  have ht0 : 0 ≤ t := div_nonneg hθ0 hh.le
  have htj : t ≤ (j : ℝ) + 1 := by
    rw [htdef, div_le_iff₀ hh, hhdef, mul_div_cancel₀ _ hj1.ne']
    exact hθπ
  have hθt : θ = t * h := by rw [htdef, div_mul_cancel₀ _ hh.ne']
  set m := ⌊t⌋₊ with hmdef
  have hm1 : (m : ℝ) ≤ t := Nat.floor_le ht0
  have hm2 : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
  set c := max 1 (min j m) with hcdef
  have hcases : (m = 0 ∧ c = 1) ∨ (1 ≤ m ∧ m ≤ j ∧ c = m) ∨ (j < m ∧ c = j) := by omega
  have hct : |t - c| ≤ 1 := by
    rw [abs_le]
    rcases hcases with ⟨hm, hc⟩ | ⟨-, -, hc⟩ | ⟨hm, hc⟩
    · rw [hc]; rw [hm] at hm2; push_cast at hm2 ⊢; constructor <;> linarith
    · rw [hc]; constructor <;> linarith
    · rw [hc]
      have : (j : ℝ) + 1 ≤ m := by exact_mod_cast hm
      constructor <;> linarith
  have hc1 : 1 ≤ c := le_max_left _ _
  have hcj : c ≤ j := max_le hj (min_le_left _ _)
  refine ⟨⟨c - 1, by omega⟩, ?_⟩
  have hangle : toeplitzAngle j (c - 1) = c * h := by
    unfold toeplitzAngle
    rw [hhdef, Nat.cast_sub hc1]
    push_cast
    ring
  simp only
  rw [hangle, ← hcos]
  calc |Real.cos θ - Real.cos (c * h)| ≤ |θ - c * h| := Real.abs_cos_sub_cos_le _ _
    _ = h * |t - c| := by
        rw [hθt, show t * h - c * h = h * (t - c) by ring, abs_mul, abs_of_pos hh]
    _ ≤ h * 1 := mul_le_mul_of_nonneg_left hct hh.le
    _ = h := mul_one h

theorem tendsto_pi_div_succ : Tendsto (fun j : ℕ => π / ((j : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem isCompact_unitInterval_complex : IsCompact ((fun x : ℝ => (x : ℂ)) '' Icc (-1) 1) :=
  isCompact_Icc.image Complex.continuous_ofReal

theorem unitInterval_complex_nonempty : ((fun x : ℝ => (x : ℂ)) '' Icc (-1) 1).Nonempty :=
  ⟨0, 0, ⟨by norm_num, by norm_num⟩, by simp⟩

theorem toeplitzEigenvalues_nonempty {j : ℕ} (hj : 1 ≤ j) :
    (↑(toeplitzEigenvalues j) : Set ℂ).Nonempty :=
  ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, hj⟩ : Fin j)))⟩

/-- Every point of `[-1, 1]` lies within `π / (j + 1)` of `σ(T_j(a))`. -/
theorem exists_mem_toeplitzEigenvalues_near {j : ℕ} (hj : 1 ≤ j) {z : ℂ}
    (hz : z ∈ (fun x : ℝ => (x : ℂ)) '' Icc (-1) 1) :
    ∃ y ∈ (↑(toeplitzEigenvalues j) : Set ℂ), dist z y ≤ π / ((j : ℝ) + 1) := by
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨k, hk⟩ := exists_toeplitzEigenvalue_near hj hx
  refine ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ k)), ?_⟩
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hk

/-- The Toeplitz limit set: `Λ(a) = lim_j σ(T_j(a)) = [-1, 1]` in the Hausdorff metric. -/
theorem hausdorffTendsto_spectrum_toeplitzSection :
    HausdorffTendsto (fun j => spectrum ℂ (toeplitzSection ellipseSymbol j))
      ((fun x : ℝ => (x : ℂ)) '' Icc (-1) 1) := by
  refine hausdorffTendsto_of_approx isCompact_unitInterval_complex unitInterval_complex_nonempty
    _ tendsto_pi_div_succ ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  rw [spectrum_toeplitzSection]
  exact ⟨(toeplitzEigenvalues j).finite_toSet.isCompact, toeplitzEigenvalues_nonempty hj,
    toeplitzEigenvalues_subset j, fun z hz => exists_mem_toeplitzEigenvalues_near hj hz⟩

end TruthMines.Results.LaurentLocalPerturbations
