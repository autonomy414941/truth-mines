module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import TruthMines.Results.AbsolutePPTSeparability.Defs
public import TruthMines.Results.AbsolutePPTSeparability.OrthogonalRowBessel
public import TruthMines.Results.AbsolutePPTSeparability.SchmidtHadamard
public import TruthMines.Results.AbsolutePPTSeparability.WernerSumOfSquares

/-!
# Sharp Partial-Transpose Spectral Bounds for Sub-Antisymmetric-Rank Effects

Proves that for every dimension `n ≥ 2` and every bipartite Hermitian operator `P` on `ℂ^n ⊗ ℂ^n`
satisfying `0 ≤ P ≤ 1` and `Re Tr(P) ≤ n(n - 1) / 2`:
- `((((n - 1) / 2 : ℝ) : ℂ) • 1 + partialTransposeB P).PosSemidef`, and
- `(((n / 2 : ℝ) : ℂ) • 1 - partialTransposeB P).PosSemidef`.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.AbsolutePPTSeparability

theorem partialTransposeB_isHermitian_of_isHermitian {n : ℕ}
    {P : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ} (hP : P.IsHermitian) :
    (partialTransposeB P).IsHermitian := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  have h := congrFun (congrFun hP (i₁, j₂)) (i₂, j₁)
  simpa [partialTransposeB, Matrix.conjTranspose_apply] using h

/-- Singular-value-like orthonormal product decomposition of `star η ⬝ᵥ (partialTransposeB P) η`. -/
private theorem partialTransposeB_bilinear_decomp {n : ℕ}
    (P : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (η : Fin n × Fin n → ℂ) :
    ∃ (d s : Fin n → ℝ) (ψ : Fin n → Fin n → (Fin n × Fin n → ℂ)),
      (∀ q : Fin n, 0 ≤ s q) ∧
      (∀ q : Fin n, d q = 0 → s q = 0) ∧
      (∑ q : Fin n, (s q) ^ 2) = (∑ r : Fin n × Fin n, Complex.normSq (η r)) ∧
      (∀ p₁ q₁ p₂ q₂ : Fin n, d q₁ ≠ 0 → d q₂ ≠ 0 →
        (∑ x : Fin n × Fin n, ψ p₁ q₁ x * star (ψ p₂ q₂ x)) =
          if p₁ = p₂ ∧ q₁ = q₂ then 1 else 0) ∧
      star η ⬝ᵥ (partialTransposeB P).mulVec η =
        ∑ p : Fin n, ∑ q : Fin n,
          (s p : ℂ) * (s q : ℂ) * (star (ψ p q) ⬝ᵥ P.mulVec (ψ q p)) := by
  let Ytilde : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => star (η (i, j))
  let HY : Matrix (Fin n) (Fin n) ℂ := Ytilde * Ytildeᴴ
  let hHY : HY.IsHermitian := (mul_conjTranspose_posSemidef Ytilde).1
  let UL : Matrix (Fin n) (Fin n) ℂ := (hHY.eigenvectorUnitary : Matrix _ _ ℂ)
  let d : Fin n → ℝ := hHY.eigenvalues
  have hUL_mem : UL ∈ Matrix.unitaryGroup (Fin n) ℂ := hHY.eigenvectorUnitary.2
  have hUL_inv : ULᴴ * UL = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hUL_mem)
  have hUL_inv' : UL * ULᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hUL_mem)
  have hHY_spec : HY = UL * Matrix.diagonal (fun q => (d q : ℂ)) * ULᴴ := by
    simpa [UL, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hHY.spectral_theorem
  let Yhat : Matrix (Fin n) (Fin n) ℂ := ULᴴ * Ytilde
  have hYtilde_eq : Ytilde = UL * Yhat := by
    dsimp [Yhat]; rw [← Matrix.mul_assoc, hUL_inv', Matrix.one_mul]
  have horth : Yhat * Yhatᴴ = Matrix.diagonal (fun q => (d q : ℂ)) := by
    calc Yhat * Yhatᴴ = ULᴴ * HY * UL := by
          simp only [Yhat, HY, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = (ULᴴ * UL) * Matrix.diagonal (fun q => (d q : ℂ)) * (ULᴴ * UL) := by
          rw [hHY_spec]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun q => (d q : ℂ)) := by
          rw [hUL_inv, Matrix.one_mul, Matrix.mul_one]
  have hd_nn : ∀ q : Fin n, 0 ≤ d q := by
    intro q
    have hdiag : (Yhat * Yhatᴴ) q q = (Matrix.diagonal (fun p => (d p : ℂ))) q q := by rw [horth]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq] at hdiag
    have hre := congrArg Complex.re hdiag
    have hsum : (∑ j : Fin n, Complex.normSq (Yhat q j)) = d q := by
      simpa [Complex.mul_conj] using hre
    rw [← hsum]
    exact Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hsum_d : (∑ q : Fin n, d q) = ∑ r : Fin n × Fin n, Complex.normSq (η r) := by
    have htr : (Matrix.diagonal (fun q => (d q : ℂ))).trace = HY.trace := by
      calc (Matrix.diagonal (fun q => (d q : ℂ))).trace
          = ((ULᴴ * HY) * UL).trace := by rw [← horth]; simp [Yhat, HY, Matrix.mul_assoc]
        _ = (UL * (ULᴴ * HY)).trace := Matrix.trace_mul_comm _ _
        _ = ((UL * ULᴴ) * HY).trace := by rw [Matrix.mul_assoc]
        _ = HY.trace := by rw [hUL_inv', Matrix.one_mul]
    have hre := congrArg Complex.re htr
    have hLHS : (Matrix.diagonal (fun q => (d q : ℂ))).trace.re = ∑ q : Fin n, d q := by
      simp [Matrix.trace, Matrix.diag]
    have hRHS : HY.trace.re = ∑ r : Fin n × Fin n, Complex.normSq (η r) := by
      simp only [HY, Ytilde, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, star_star, Fintype.sum_prod_type]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    linarith
  let s : Fin n → ℝ := fun q => Real.sqrt (d q)
  have hs_nn : ∀ q : Fin n, 0 ≤ s q := fun q => Real.sqrt_nonneg _
  have hs_zero : ∀ q : Fin n, d q = 0 → s q = 0 := fun q hq => by dsimp [s]; rw [hq, Real.sqrt_zero]
  have hs_sq : ∀ q : Fin n, (s q) ^ 2 = d q := fun q => Real.sq_sqrt (hd_nn q)
  let eRow : Fin n → Fin n → ℂ := fun q j =>
    if d q = 0 then 0 else (((s q)⁻¹ : ℝ) : ℂ) * Yhat q j
  have hYhat_eq : ∀ q j : Fin n, Yhat q j = (s q : ℂ) * eRow q j := by
    intro q j
    by_cases hq : d q = 0
    · have hdiag : (Yhat * Yhatᴴ) q q = (Matrix.diagonal (fun p => (d p : ℂ))) q q := by
        rw [horth]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
        hq, Complex.ofReal_zero] at hdiag
      have hre := congrArg Complex.re hdiag
      have hsum0 : (∑ k : Fin n, Complex.normSq (Yhat q k)) = 0 := by
        simpa [Complex.mul_conj] using hre
      have hj0 : Yhat q j = 0 := Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).mp
          hsum0 j (Finset.mem_univ j))
      simp [eRow, hq, hj0]
    · have hpos : 0 < d q := lt_of_le_of_ne (hd_nn q) (Ne.symm hq)
      have hs_ne : (s q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
      dsimp [eRow]; simp only [hq, ↓reduceIte]
      push_cast; rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
  have heRow_orth : ∀ q₁ q₂ : Fin n, d q₁ ≠ 0 → d q₂ ≠ 0 →
      (∑ j : Fin n, eRow q₁ j * star (eRow q₂ j)) = if q₁ = q₂ then 1 else 0 := by
    intro q₁ q₂ h1 h2
    have hpos1 : 0 < s q₁ := Real.sqrt_pos.mpr (lt_of_le_of_ne (hd_nn q₁) (Ne.symm h1))
    have hentry : (Yhat * Yhatᴴ) q₁ q₂ = (Matrix.diagonal (fun p => (d p : ℂ))) q₁ q₂ := by
      rw [horth]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] at hentry
    simp only [eRow, h1, h2, ↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal]
    have hpull : (∑ j : Fin n, (((s q₁)⁻¹ : ℝ) : ℂ) * Yhat q₁ j *
        ((starRingEnd ℂ) (Yhat q₂ j) * (((s q₂)⁻¹ : ℝ) : ℂ))) =
        ((((s q₁)⁻¹ * (s q₂)⁻¹ : ℝ) : ℂ)) * ∑ j : Fin n, Yhat q₁ j * star (Yhat q₂ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [Complex.star_def]; push_cast; ring
    rw [hpull, hentry]
    by_cases hq12 : q₁ = q₂
    · subst hq12
      simp only [↓reduceIte]
      have hd_eq : d q₁ = s q₁ * s q₁ := by rw [← sq, hs_sq q₁]
      rw [hd_eq]; push_cast
      have hs_ne : (s q₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos1.ne'
      field_simp [hs_ne]
    · simp [hq12]
  let ψ : Fin n → Fin n → (Fin n × Fin n → ℂ) :=
    fun p q x => star (UL x.1 p) * eRow q x.2
  have hψ_orth : ∀ p₁ q₁ p₂ q₂ : Fin n, d q₁ ≠ 0 → d q₂ ≠ 0 →
      (∑ x : Fin n × Fin n, ψ p₁ q₁ x * star (ψ p₂ q₂ x)) =
        if p₁ = p₂ ∧ q₁ = q₂ then 1 else 0 := by
    intro p₁ q₁ p₂ q₂ hq1 hq2
    rw [Fintype.sum_prod_type]
    have hfact : (∑ i : Fin n, ∑ j : Fin n, ψ p₁ q₁ (i, j) * star (ψ p₂ q₂ (i, j))) =
        (∑ i : Fin n, star (UL i p₁) * UL i p₂) *
          (∑ j : Fin n, eRow q₁ j * star (eRow q₂ j)) := by
      simp only [ψ, star_mul, star_star, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfact, heRow_orth q₁ q₂ hq1 hq2]
    have hUcol : (ULᴴ * UL) p₁ p₂ = (1 : Matrix (Fin n) (Fin n) ℂ) p₁ p₂ := by rw [hUL_inv]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hUcol
    rw [hUcol]
    by_cases hp : p₁ = p₂ <;> by_cases hq : q₁ = q₂ <;> simp [hp, hq]
  have hquad_ψ : star η ⬝ᵥ (partialTransposeB P).mulVec η =
      ∑ p : Fin n, ∑ q : Fin n,
        (s p : ℂ) * (s q : ℂ) * (star (ψ p q) ⬝ᵥ P.mulVec (ψ q p)) := by
    have hη_bar : ∀ i j : Fin n,
        star (η (i, j)) = ∑ p : Fin n, (s p : ℂ) * UL i p * eRow p j := by
      intro i j
      have h1 : Ytilde i j = (UL * Yhat) i j := by rw [← hYtilde_eq]
      simp only [Ytilde, Matrix.of_apply, Matrix.mul_apply, hYhat_eq] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hη_val : ∀ i j : Fin n, η (i, j) =
        ∑ q : Fin n, (s q : ℂ) * star (UL i q) * star (eRow q j) := by
      intro i j
      have h1 := congrArg star (hη_bar i j)
      simp only [star_star, star_sum, star_mul] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hsq : star (s q : ℂ) = (s q : ℂ) := by simp
      rw [hsq]; ring
    simp only [dotProduct, Matrix.mulVec, partialTransposeB, Matrix.of_apply, Pi.star_apply,
      Fintype.sum_prod_type]
    trans ∑ i₁ : Fin n, ∑ j₁ : Fin n, ∑ i₂ : Fin n, ∑ j₂ : Fin n,
        star (η (i₁, j₁)) * P (i₁, j₂) (i₂, j₁) * η (i₂, j₂)
    · refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ => by ring
    · simp_rw [hη_bar, hη_val, ψ, star_mul, star_star]
      trans ∑ i₁ : Fin n, ∑ j₁ : Fin n, ∑ i₂ : Fin n, ∑ j₂ : Fin n,
          ∑ p : Fin n, ∑ q : Fin n,
            (s p : ℂ) * (s q : ℂ) *
              ((UL i₁ p * star (eRow q j₂)) * (P (i₁, j₂) (i₂, j₁) *
                (star (UL i₂ q) * eRow p j₁)))
      · refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ =>
          Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      · rw [sum_six_reorder]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun i₂ _ =>
          Finset.sum_congr rfl fun j₁ _ => by ring
  exact ⟨d, s, ψ, hs_nn, hs_zero, by simp_rw [hs_sq]; exact hsum_d, hψ_orth, hquad_ψ⟩

/-- Polarizes the bilinear expansion via `schmidtHadamard (le_refl n)` into orthonormal Rayleigh
weights `0 ≤ w r ≤ 1` summing to at most `P.trace.re`. -/
private theorem partialTransposeB_hadamard_weights {n : ℕ}
    {P : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (hP_psd : P.PosSemidef)
    (hIP_psd : ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - P).PosSemidef)
    (d s : Fin n → ℝ) (ψ : Fin n → Fin n → (Fin n × Fin n → ℂ))
    (hs_zero : ∀ q : Fin n, d q = 0 → s q = 0)
    (hψ_orth : ∀ p₁ q₁ p₂ q₂ : Fin n, d q₁ ≠ 0 → d q₂ ≠ 0 →
      (∑ x : Fin n × Fin n, ψ p₁ q₁ x * star (ψ p₂ q₂ x)) =
        if p₁ = p₂ ∧ q₁ = q₂ then 1 else 0) :
    ∃ w : Fin n × Fin n → ℝ,
      (∀ r : Fin n × Fin n, 0 ≤ w r) ∧
      (∀ r : Fin n × Fin n, w r ≤ 1) ∧
      (∑ r : Fin n × Fin n, w r) ≤ P.trace.re ∧
      (∑ p : Fin n, ∑ q : Fin n,
        ((s p : ℂ) * (s q : ℂ) * (star (ψ p q) ⬝ᵥ P.mulVec (ψ q p)))).re =
        (∑ p : Fin n, (s p) ^ 2 * w (p, p)) +
          ∑ p : Fin n, ∑ q : Fin n, if p < q then s p * s q * (w (p, q) - w (q, p)) else 0 := by
  let δ : Fin n × Fin n → ℝ := fun r => if d r.1 ≠ 0 ∧ d r.2 ≠ 0 then 1 else 0
  have hδ_01 : ∀ r : Fin n × Fin n, δ r = 0 ∨ δ r = 1 := fun r => by
    dsimp [δ]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  let Ψmat : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
    Matrix.of fun r x => if d r.1 ≠ 0 ∧ d r.2 ≠ 0 then ψ r.1 r.2 x else 0
  have hΨ_orth : Ψmat * Ψmatᴴ = Matrix.diagonal (fun r => (δ r : ℂ)) := by
    ext r₁ r₂
    simp only [Ψmat, δ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.diagonal_apply]
    by_cases h1 : d r₁.1 ≠ 0 ∧ d r₁.2 ≠ 0 <;> by_cases h2 : d r₂.1 ≠ 0 ∧ d r₂.2 ≠ 0 <;>
      by_cases hr : r₁ = r₂
    · subst hr; simp [h1]; simpa using hψ_orth r₁.1 r₁.2 r₁.1 r₁.2 h1.2 h1.2
    · have hne : ¬ (r₁.1 = r₂.1 ∧ r₁.2 = r₂.2) := fun h => hr (Prod.ext h.1 h.2)
      simp [h1, h2, hr]; simpa [hne] using hψ_orth r₁.1 r₁.2 r₂.1 r₂.2 h1.2 h2.2
    · subst hr; exact (h2 h1).elim
    · simp [h1, h2, hr]
    · subst hr; exact (h1 h2).elim
    · simp [h1, h2, hr]
    · subst hr; simp [h1]
    · simp [h1, hr]
  let H : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := (schmidtHadamard (le_refl n))ᴴ
  have hHH : H * Hᴴ = 1 := by
    dsimp [H]; rw [Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp (schmidtHadamard_mem_unitaryGroup (le_refl n)))
  let Ximat : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := H * Ψmat
  have hXi_orth : Ximat * Ximatᴴ = Matrix.diagonal (fun r => (δ r : ℂ)) := by
    calc Ximat * Ximatᴴ
        = H * (Ψmat * Ψmatᴴ) * Hᴴ := by
            simp only [Ximat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (H * Matrix.diagonal (fun r => (δ r : ℂ))) * Hᴴ := by rw [hΨ_orth]
      _ = Matrix.diagonal (fun r => (δ r : ℂ)) * (H * Hᴴ) := by
            rw [schmidtHadamard_refl_comm_diag d, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun r => (δ r : ℂ)) := by rw [hHH, Matrix.mul_one]
  let ξ : (Fin n × Fin n) → (Fin n × Fin n → ℂ) := fun r x => Ximat r x
  have hξ_orth : ∀ r₁ r₂ : Fin n × Fin n,
      (∑ x : Fin n × Fin n, ξ r₁ x * star (ξ r₂ x)) = if r₁ = r₂ then (δ r₁ : ℂ) else 0 := by
    intro r₁ r₂
    have h := congrFun (congrFun hXi_orth r₁) r₂
    simpa [ξ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] using h
  let c2 : ℝ := (Real.sqrt 2)⁻¹
  have hc2_sq : (c2 : ℂ) * star (c2 : ℂ) = (1 : ℂ) / 2 := by
    have hsc2 : star (c2 : ℂ) = (c2 : ℂ) := by simp
    rw [hsc2]; dsimp [c2]
    have h2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    push_cast; field_simp [hne]; exact_mod_cast h2.symm
  let w : Fin n × Fin n → ℝ := fun r => (star (ξ r) ⬝ᵥ P.mulVec (ξ r)).re
  have hw_nn : ∀ r : Fin n × Fin n, 0 ≤ w r := fun r =>
    (Complex.le_def.mp (hP_psd.dotProduct_mulVec_nonneg (ξ r))).1
  have hw_le1 : ∀ r : Fin n × Fin n, w r ≤ 1 := by
    intro r
    have hdiff_nn : 0 ≤ (star (ξ r) ⬝ᵥ ((1 : Matrix _ _ ℂ) - P).mulVec (ξ r)).re :=
      (Complex.le_def.mp (hIP_psd.dotProduct_mulVec_nonneg (ξ r))).1
    have h1_quad : (star (ξ r) ⬝ᵥ (1 : Matrix _ _ ℂ).mulVec (ξ r)).re = δ r := by
      have hnorm := hξ_orth r r
      simp only [↓reduceIte] at hnorm
      have hdot : star (ξ r) ⬝ᵥ (1 : Matrix _ _ ℂ).mulVec (ξ r) =
          ∑ x : Fin n × Fin n, ξ r x * star (ξ r x) := by
        simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [hdot, hnorm, Complex.ofReal_re]
    have hsub : star (ξ r) ⬝ᵥ ((1 : Matrix _ _ ℂ) - P).mulVec (ξ r) =
        star (ξ r) ⬝ᵥ (1 : Matrix _ _ ℂ).mulVec (ξ r) - star (ξ r) ⬝ᵥ P.mulVec (ξ r) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
    have hre := congrArg Complex.re hsub
    simp only [Complex.sub_re] at hre
    rcases hδ_01 r with h0 | h1 <;> dsimp [w] <;> linarith
  have hw_tr : (∑ r : Fin n × Fin n, w r) ≤ P.trace.re :=
    sum_rayleigh_le_trace_of_orthogonal_rows hP_psd ξ δ hδ_01 hξ_orth
  refine ⟨w, hw_nn, hw_le1, hw_tr, ?_⟩
  rw [Complex.re_sum]
  simp_rw [Complex.re_sum]
  have hterm_re : ∀ p q : Fin n,
      ((s p : ℂ) * (s q : ℂ) * (star (ψ p q) ⬝ᵥ P.mulVec (ψ q p))).re =
        s p * s q * (star (ψ p q) ⬝ᵥ P.mulVec (ψ q p)).re := fun p q => by
    have : (s p : ℂ) * (s q : ℂ) = ((s p * s q : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp_rw [hterm_re]
  have hdiag_w : ∀ p : Fin n,
      (s p) ^ 2 * (star (ψ p p) ⬝ᵥ P.mulVec (ψ p p)).re = (s p) ^ 2 * w (p, p) := by
    intro p
    by_cases hp0 : d p = 0
    · simp [hs_zero p hp0]
    · have hact : d p ≠ 0 ∧ d p ≠ 0 := ⟨hp0, hp0⟩
      have hξp : ξ (p, p) = ψ p p := by
        ext x
        rw [show ξ (p, p) x = ((schmidtHadamard (le_refl n))ᴴ * Ψmat) (p, p) x from rfl,
          (schmidtHadamard_refl_conjTranspose_mul_rows Ψmat).1 p x]
        simp [Ψmat, hact]
      dsimp [w]; rw [hξp]
  have hoff_w : ∀ {p q : Fin n}, p < q →
      s p * s q * ((star (ψ p q) ⬝ᵥ P.mulVec (ψ q p)).re +
        (star (ψ q p) ⬝ᵥ P.mulVec (ψ p q)).re) =
      s p * s q * (w (p, q) - w (q, p)) := by
    intro p q hpq
    by_cases hact : d p ≠ 0 ∧ d q ≠ 0
    · have hact' : d q ≠ 0 ∧ d p ≠ 0 := ⟨hact.2, hact.1⟩
      have hξ1 : ξ (p, q) = fun x => (c2 : ℂ) * (ψ p q x + ψ q p x) := by
        ext x
        rw [show ξ (p, q) x = ((schmidtHadamard (le_refl n))ᴴ * Ψmat) (p, q) x from rfl,
          ((schmidtHadamard_refl_conjTranspose_mul_rows Ψmat).2 hpq x).1]
        simp [Ψmat, c2, hact]
      have hξ2 : ξ (q, p) = fun x => (c2 : ℂ) * (ψ p q x - ψ q p x) := by
        ext x
        rw [show ξ (q, p) x = ((schmidtHadamard (le_refl n))ᴴ * Ψmat) (q, p) x from rfl,
          ((schmidtHadamard_refl_conjTranspose_mul_rows Ψmat).2 hpq x).2]
        simp [Ψmat, c2, hact]
      have hpol : star (ξ (p, q)) ⬝ᵥ P.mulVec (ξ (p, q)) -
          star (ξ (q, p)) ⬝ᵥ P.mulVec (ξ (q, p)) =
          star (ψ p q) ⬝ᵥ P.mulVec (ψ q p) + star (ψ q p) ⬝ᵥ P.mulVec (ψ p q) := by
        rw [hξ1, hξ2]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_mul, star_add, star_sub,
          Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        trans ∑ x₁ : Fin n × Fin n, ∑ x₂ : Fin n × Fin n,
            ((c2 : ℂ) * star (c2 : ℂ)) *
              ((star (ψ p q x₁) + star (ψ q p x₁)) * P x₁ x₂ * (ψ p q x₂ + ψ q p x₂) -
               (star (ψ p q x₁) - star (ψ q p x₁)) * P x₁ x₂ * (ψ p q x₂ - ψ q p x₂))
        · refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
        · simp_rw [hc2_sq]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
      have hre := congrArg Complex.re hpol
      simp only [Complex.sub_re, Complex.add_re] at hre
      dsimp [w]; rw [← hre]
    · have hs0 : s p * s q = 0 := by
        by_cases hp0 : d p = 0
        · simp [hs_zero p hp0]
        · have hq0 : d q = 0 := Classical.not_not.mp fun hq => hact ⟨hp0, hq⟩
          simp [hs_zero q hq0]
      simp [hs0]
  let g : Fin n → Fin n → ℝ := fun p q =>
    s p * s q * (star (ψ p q) ⬝ᵥ P.mulVec (ψ q p)).re
  change (∑ p : Fin n, ∑ q : Fin n, g p q) = _
  rw [sum_fin_trichotomy_split g]
  have hdiag_eq : (∑ p : Fin n, g p p) = ∑ p : Fin n, (s p) ^ 2 * w (p, p) :=
    Finset.sum_congr rfl fun p _ => by dsimp [g]; rw [← sq]; exact hdiag_w p
  have hoff_eq : (∑ p : Fin n, ∑ q : Fin n, if p < q then g p q else 0) +
      (∑ p : Fin n, ∑ q : Fin n, if p < q then g q p else 0) =
      ∑ p : Fin n, ∑ q : Fin n, if p < q then s p * s q * (w (p, q) - w (q, p)) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p < q
    · simp only [hpq, ↓reduceIte, g]
      calc s p * s q * (star (ψ p q) ⬝ᵥ P.mulVec (ψ q p)).re +
            s q * s p * (star (ψ q p) ⬝ᵥ P.mulVec (ψ p q)).re
          = s p * s q * ((star (ψ p q) ⬝ᵥ P.mulVec (ψ q p)).re +
              (star (ψ q p) ⬝ᵥ P.mulVec (ψ p q)).re) := by ring
        _ = s p * s q * (w (p, q) - w (q, p)) := hoff_w hpq
    · simp [hpq]
  linarith

/-- **Sharp Partial-Transpose Spectral Bounds for Sub-Antisymmetric-Rank Effects**:
for every `2 ≤ n` and every `P : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ` satisfying `0 ≤ P ≤ 1`
and `Re Tr(P) ≤ n(n - 1) / 2`, the partial transpose `partialTransposeB P` satisfies
`-((n - 1) / 2) • 1 ≤ partialTransposeB P ≤ (n / 2) • 1`. -/
theorem effect_partialTransposeB_bounds {n : ℕ} (hn : 2 ≤ n)
    {P : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (hP_psd : P.PosSemidef)
    (hIP_psd : ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - P).PosSemidef)
    (hP_tr : P.trace.re ≤ ((n : ℝ) * ((n : ℝ) - 1)) / 2) :
    (((((n : ℝ) - 1) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) +
        partialTransposeB P).PosSemidef ∧
    ((((n : ℝ) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) -
        partialTransposeB P).PosSemidef := by
  have hPT_herm : (partialTransposeB P).IsHermitian :=
    partialTransposeB_isHermitian_of_isHermitian hP_psd.1
  have hL_herm : (((((n : ℝ) - 1) / 2 : ℝ) : ℂ) •
      (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) + partialTransposeB P).IsHermitian :=
    (isHermitian_ofReal_smul (((n : ℝ) - 1) / 2) Matrix.isHermitian_one).add hPT_herm
  have hU_herm : (((((n : ℝ) / 2 : ℝ) : ℂ) •
      (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - partialTransposeB P)).IsHermitian :=
    (isHermitian_ofReal_smul ((n : ℝ) / 2) Matrix.isHermitian_one).sub hPT_herm
  have hcore : ∀ η : Fin n × Fin n → ℂ,
      -((((n : ℝ) - 1) / 2) * (∑ r : Fin n × Fin n, Complex.normSq (η r))) ≤
        (star η ⬝ᵥ (partialTransposeB P).mulVec η).re ∧
      (star η ⬝ᵥ (partialTransposeB P).mulVec η).re ≤
        ((n : ℝ) / 2) * (∑ r : Fin n × Fin n, Complex.normSq (η r)) := by
    intro η
    obtain ⟨d, s, ψ, hs_nn, hs_zero, hsum_s_sq, hψ_orth, hquad_ψ⟩ :=
      partialTransposeB_bilinear_decomp P η
    obtain ⟨w, hw_nn, hw_le1, hw_tr, hre_eq⟩ :=
      partialTransposeB_hadamard_weights hP_psd hIP_psd d s ψ hs_zero hψ_orth
    have hw_sum : (∑ r : Fin n × Fin n, w r) ≤ ((n : ℝ) * ((n : ℝ) - 1)) / 2 :=
      le_trans hw_tr hP_tr
    have hre_decomp : (star η ⬝ᵥ (partialTransposeB P).mulVec η).re =
        (∑ p : Fin n, (s p) ^ 2 * w (p, p)) +
          ∑ p : Fin n, ∑ q : Fin n, if p < q then s p * s q * (w (p, q) - w (q, p)) else 0 := by
      rw [hquad_ψ]; exact hre_eq
    refine ⟨?_, ?_⟩
    · have hlo1 : -(∑ p : Fin n, ∑ q : Fin n, if p < q then s p * s q * w (q, p) else 0) ≤
          (star η ⬝ᵥ (partialTransposeB P).mulVec η).re := by
        rw [hre_decomp]
        have hd_pos : 0 ≤ ∑ p : Fin n, (s p) ^ 2 * w (p, p) :=
          Finset.sum_nonneg fun p _ => mul_nonneg (sq_nonneg _) (hw_nn (p, p))
        have hoff_ge : -(∑ p : Fin n, ∑ q : Fin n, if p < q then s p * s q * w (q, p) else 0) ≤
            ∑ p : Fin n, ∑ q : Fin n, if p < q then s p * s q * (w (p, q) - w (q, p)) else 0 := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun p _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun q _ => ?_
          by_cases hpq : p < q
          · simp only [hpq, ↓reduceIte]
            have : 0 ≤ s p * s q * w (p, q) :=
              mul_nonneg (mul_nonneg (hs_nn p) (hs_nn q)) (hw_nn (p, q))
            linarith
          · simp [hpq]
        linarith
      have hlo2 := werner_offDiag_cap_le s hs_nn (fun p q => w (q, p))
        (fun p q _ => hw_le1 (q, p))
      rw [hsum_s_sq] at hlo2
      linarith
    · have hhi1 : (star η ⬝ᵥ (partialTransposeB P).mulVec η).re ≤
          ∑ p : Fin n, ∑ q : Fin n, if p ≤ q then s p * s q * w (p, q) else 0 := by
        rw [hre_decomp, sum_fin_upperTri_split (fun p q => s p * s q * w (p, q))]
        have hdiag_s : (∑ p : Fin n, s p * s p * w (p, p)) = ∑ p : Fin n, (s p) ^ 2 * w (p, p) :=
          Finset.sum_congr rfl fun p _ => by ring
        rw [hdiag_s]
        have hoff_le :
            (∑ p : Fin n, ∑ q : Fin n, if p < q then s p * s q * (w (p, q) - w (q, p)) else 0) ≤
              ∑ p : Fin n, ∑ q : Fin n, if p < q then s p * s q * w (p, q) else 0 := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
          by_cases hpq : p < q
          · simp only [hpq, ↓reduceIte]
            have : 0 ≤ s p * s q * w (q, p) :=
              mul_nonneg (mul_nonneg (hs_nn p) (hs_nn q)) (hw_nn (q, p))
            linarith
          · simp [hpq]
        linarith
      have hup_cap : (∑ p : Fin n, ∑ q : Fin n, if p ≤ q then w (p, q) else 0) ≤
          ((n : ℝ) * ((n : ℝ) - 1)) / 2 := by
        calc (∑ p : Fin n, ∑ q : Fin n, if p ≤ q then w (p, q) else 0)
            ≤ ∑ p : Fin n, ∑ q : Fin n, w (p, q) := by
                refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
                by_cases hpq : p ≤ q <;> simp [hpq, hw_nn (p, q)]
          _ = ∑ r : Fin n × Fin n, w r := (Fintype.sum_prod_type w).symm
          _ ≤ ((n : ℝ) * ((n : ℝ) - 1)) / 2 := hw_sum
      have hhi2 := werner_upperTri_cap_le hn s hs_nn (fun p q => w (p, q))
        (fun p q _ => hw_nn (p, q)) (fun p q _ => hw_le1 (p, q)) hup_cap
      rw [hsum_s_sq] at hhi2
      linarith
  have h1_dot : ∀ η : Fin n × Fin n → ℂ,
      (star η ⬝ᵥ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ).mulVec η).re =
        ∑ r : Fin n × Fin n, Complex.normSq (η r) := by
    intro η
    simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hL_herm, fun η => ?_⟩
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im,
      isHermitian_dotProduct_mulVec_im_zero hL_herm η, and_true]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      h1_dot η]
    linarith [(hcore η).1]
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hU_herm, fun η => ?_⟩
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im,
      isHermitian_dotProduct_mulVec_im_zero hU_herm η, and_true]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      h1_dot η]
    linarith [(hcore η).2]

end TruthMines.Results.AbsolutePPTSeparability
