import TruthMines.AbsolutePPTSeparability.WernerProjectionPT

/-!
# All-Dimension Werner States and Sufficiency of `-1 / (n - 1) ≤ α ≤ 1 / n` for `APPT`

Defines the bipartite swap operator `swapMatrix n`, the antisymmetric projection `antiSymmProj n`,
and the `n ⊗ n` Werner operator `wernerState n α = (n^2 - n α)⁻¹ • (1 - α • swapMatrix n)`, and
proves `wernerState_isAbsolutelyPPT_of_mem_Icc`: for every `n ≥ 2` and every
`α ∈ [-1 / (n - 1), 1 / n]`, `wernerState n α` is absolutely PPT (`IsAbsolutelyPPT`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

/-- Bipartite swap (flip) operator `S` on `ℂ^n ⊗ ℂ^n`: `S |i, j⟩ = |j, i⟩`, i.e.,
`swapMatrix n (i, j) (k, l) = δ_{i, l} δ_{j, k}`. -/
def swapMatrix (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Antisymmetric subspace orthogonal projection `P_anti = (1 / 2) • (1 - S)` on `ℂ^n ⊗ ℂ^n`. -/
noncomputable def antiSymmProj (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  ((1 : ℂ) / 2) • ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - swapMatrix n)

/-- `n ⊗ n` Werner state `ρ_W(n, α) = (n^2 - n α)⁻¹ • (1 - α • S)` (`arXiv:1405.5853v3`,
Section 6.1, Theorem 5). -/
noncomputable def wernerState (n : ℕ) (α : ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  ((((n : ℝ) ^ 2 - (n : ℝ) * α)⁻¹ : ℝ) : ℂ) •
    ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - (α : ℂ) • swapMatrix n)

theorem swapMatrix_isHermitian (n : ℕ) : (swapMatrix n).IsHermitian := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.conjTranspose_apply, swapMatrix, Matrix.of_apply]
  by_cases h : k = j ∧ l = i
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬ (i = l ∧ j = k) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
    simp [h, h']

theorem swapMatrix_trace (n : ℕ) : (swapMatrix n).trace = (n : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, swapMatrix, Matrix.of_apply, Fintype.sum_prod_type]
  have hrow : ∀ i : Fin n, (∑ j : Fin n, if i = j ∧ j = i then (1 : ℂ) else 0) = 1 := fun i => by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp [hrow]

theorem one_sub_smul_swap_eq_antiSymmProj (n : ℕ) (α : ℝ) :
    (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - (α : ℂ) • swapMatrix n =
      ((1 - α : ℝ) : ℂ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) +
        ((2 * α : ℝ) : ℂ) • antiSymmProj n := by
  ext p q
  simp only [antiSymmProj, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast; ring

theorem antiSymmProj_properties (n : ℕ) :
    (antiSymmProj n).PosSemidef ∧
    ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - antiSymmProj n).PosSemidef ∧
    (antiSymmProj n).trace.re = ((n : ℝ) * ((n : ℝ) - 1)) / 2 := by
  have hS_herm := swapMatrix_isHermitian n
  have h12_eq : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hP_herm : (antiSymmProj n).IsHermitian := by
    unfold antiSymmProj; rw [h12_eq]
    exact isHermitian_ofReal_smul (1 / 2) (Matrix.isHermitian_one.sub hS_herm)
  have hIP_herm : ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - antiSymmProj n).IsHermitian :=
    Matrix.isHermitian_one.sub hP_herm
  have hdot_one : ∀ x : Fin n × Fin n → ℂ,
      (star x ⬝ᵥ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ).mulVec x).re =
        ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (x (i, j)) := by
    intro x
    trans ∑ r : Fin n × Fin n, Complex.normSq (x r)
    · simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    · exact Fintype.sum_prod_type _
  have hdot_S : ∀ x : Fin n × Fin n → ℂ,
      (star x ⬝ᵥ (swapMatrix n).mulVec x).re =
        ∑ i : Fin n, ∑ j : Fin n, (star (x (i, j)) * x (j, i)).re := by
    intro x
    simp only [dotProduct, Matrix.mulVec, swapMatrix, Matrix.of_apply, Pi.star_apply,
      Fintype.sum_prod_type, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsum : (∑ k : Fin n, ∑ l : Fin n,
        (if i = l ∧ j = k then (1 : ℂ) else 0) * x (k, l)) = x (j, i) := by
      have h1 : (∑ q : Fin n × Fin n,
          (if i = q.2 ∧ j = q.1 then (1 : ℂ) else 0) * x q) = x (j, i) := by
        rw [Finset.sum_eq_single (j, i)]
        · simp
        · intro ⟨k, l⟩ _ hne
          have h' : ¬ (i = l ∧ j = k) := fun ⟨h1, h2⟩ => hne (Prod.ext h2.symm h1.symm)
          simp [h']
        · intro h; exact (h (Finset.mem_univ _)).elim
      simpa only [Fintype.sum_prod_type] using h1
    rw [hsum]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hP_herm, fun x => ?_⟩
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im,
      isHermitian_dotProduct_mulVec_im_zero hP_herm x, and_true]
    dsimp [antiSymmProj]
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul,
      h12_eq, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hdot_one x, hdot_S x]
    have hsq : (∑ i : Fin n, ∑ j : Fin n, Complex.normSq (x (i, j) - x (j, i))) =
        2 * (∑ i : Fin n, ∑ j : Fin n, Complex.normSq (x (i, j))) -
          2 * (∑ i : Fin n, ∑ j : Fin n, (star (x (i, j)) * x (j, i)).re) := by
      have hswap : (∑ i : Fin n, ∑ j : Fin n, Complex.normSq (x (j, i))) =
          ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (x (i, j)) := Finset.sum_comm
      have hpt : ∀ i j : Fin n,
          Complex.normSq (x (i, j) - x (j, i)) =
            Complex.normSq (x (i, j)) + Complex.normSq (x (j, i)) -
              2 * (star (x (i, j)) * x (j, i)).re := fun i j => by
        simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
      ring
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (x (i, j) - x (j, i)) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    linarith
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hIP_herm, fun x => ?_⟩
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im,
      isHermitian_dotProduct_mulVec_im_zero hIP_herm x, and_true]
    dsimp [antiSymmProj]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_smul,
      dotProduct_sub, smul_eq_mul, h12_eq, Complex.sub_re, Complex.mul_re, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hdot_one x, hdot_S x]
    have hsq : (∑ i : Fin n, ∑ j : Fin n, Complex.normSq (x (i, j) + x (j, i))) =
        2 * (∑ i : Fin n, ∑ j : Fin n, Complex.normSq (x (i, j))) +
          2 * (∑ i : Fin n, ∑ j : Fin n, (star (x (i, j)) * x (j, i)).re) := by
      have hswap : (∑ i : Fin n, ∑ j : Fin n, Complex.normSq (x (j, i))) =
          ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (x (i, j)) := Finset.sum_comm
      have hpt : ∀ i j : Fin n,
          Complex.normSq (x (i, j) + x (j, i)) =
            Complex.normSq (x (i, j)) + Complex.normSq (x (j, i)) +
              2 * (star (x (i, j)) * x (j, i)).re := fun i j => by
        simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
      ring
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (x (i, j) + x (j, i)) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    linarith
  · have htr : (antiSymmProj n).trace = ((((n : ℝ) * ((n : ℝ) - 1)) / 2 : ℝ) : ℂ) := by
      dsimp [antiSymmProj]
      rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, swapMatrix_trace,
        Fintype.card_prod, Fintype.card_fin]
      simp only [smul_eq_mul, Nat.cast_mul]
      push_cast; ring
    rw [htr, Complex.ofReal_re]

/-- Sufficiency direction: for every `2 ≤ n` and `-1 / (n - 1) ≤ α ≤ 1 / n`,
`wernerState n α` is absolutely PPT (`IsAbsolutelyPPT`). -/
theorem wernerState_isAbsolutelyPPT_of_mem_Icc {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hlo : -1 / ((n : ℝ) - 1) ≤ α) (hhi : α ≤ 1 / (n : ℝ)) :
    IsAbsolutelyPPT (wernerState n α) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hαn : α * (n : ℝ) ≤ 1 := (le_div_iff₀ hn_pos).mp hhi
  have hα_le1 : α ≤ 1 := by nlinarith
  have hα_ge_neg1 : -1 ≤ α := le_trans (by rw [le_div_iff₀ hn1_pos]; linarith) hlo
  let Z : ℝ := (n : ℝ) ^ 2 - (n : ℝ) * α
  have hZ_pos : 0 < Z := by dsimp [Z]; nlinarith
  have hZ_inv_c : (0 : ℂ) ≤ ((Z⁻¹ : ℝ) : ℂ) := by
    rw [Complex.le_def]; simp [inv_nonneg.mpr hZ_pos.le]
  rcases antiSymmProj_properties n with ⟨hP0_psd, hIP0_psd, hP0_tr⟩
  have hZ_def : (n : ℝ) ^ 2 - (n : ℝ) * α = Z := rfl
  have hstate : IsQuantumState (wernerState n α) := by
    refine ⟨?_, ?_⟩
    · have hcomb : (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - (α : ℂ) • swapMatrix n =
          ((1 - α : ℝ) : ℂ) • ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - antiSymmProj n) +
            ((1 + α : ℝ) : ℂ) • antiSymmProj n := by
        rw [one_sub_smul_swap_eq_antiSymmProj]
        ext p q
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      unfold wernerState
      rw [hZ_def, hcomb]
      have hc1 : (0 : ℂ) ≤ ((1 - α : ℝ) : ℂ) := by rw [Complex.le_def]; simp; linarith
      have hc2 : (0 : ℂ) ≤ ((1 + α : ℝ) : ℂ) := by rw [Complex.le_def]; simp; linarith
      exact ((hIP0_psd.smul hc1).add (hP0_psd.smul hc2)).smul hZ_inv_c
    · unfold wernerState
      rw [hZ_def, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul,
        swapMatrix_trace, Fintype.card_prod, Fintype.card_fin]
      simp only [smul_eq_mul, Nat.cast_mul]
      have hZ_eq : ((n : ℂ) * (n : ℂ) - (α : ℂ) * (n : ℂ)) = (Z : ℂ) := by
        dsimp [Z]; push_cast; ring
      rw [hZ_eq, Complex.ofReal_inv]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hZ_pos.ne')
  refine ⟨hstate, fun U hU => ?_⟩
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
  have hUU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  let P : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := unitaryConj U (antiSymmProj n)
  have hconj_psd : ∀ {M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ},
      M.PosSemidef → (unitaryConj U M).PosSemidef := by
    intro M hM
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · unfold unitaryConj
      simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.mul_assoc, hM.1.eq]
    · have hq : star x ⬝ᵥ (unitaryConj U M).mulVec x =
          star (Uᴴ *ᵥ x) ⬝ᵥ M.mulVec (Uᴴ *ᵥ x) := by
        simp [unitaryConj, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
          Matrix.mul_assoc]
      rw [hq]; exact hM.dotProduct_mulVec_nonneg _
  have hP_psd : P.PosSemidef := hconj_psd hP0_psd
  have hIP_psd : ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - P).PosSemidef := by
    have h1 : (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - P =
        unitaryConj U ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - antiSymmProj n) := by
      dsimp [P, unitaryConj]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU]
    rw [h1]; exact hconj_psd hIP0_psd
  have hP_tr : P.trace.re ≤ ((n : ℝ) * ((n : ℝ) - 1)) / 2 := by
    have htr : P.trace = (antiSymmProj n).trace := by
      calc P.trace = ((U * antiSymmProj n) * Uᴴ).trace := rfl
        _ = (Uᴴ * (U * antiSymmProj n)).trace := Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * U) * antiSymmProj n).trace := by rw [Matrix.mul_assoc]
        _ = (antiSymmProj n).trace := by rw [hUU', Matrix.one_mul]
    rw [htr, hP0_tr]
  rcases effect_partialTransposeB_bounds hn hP_psd hIP_psd hP_tr with ⟨hL_pt, hU_pt⟩
  have hconj_W : partialTransposeB (unitaryConj U (wernerState n α)) =
      ((Z⁻¹ : ℝ) : ℂ) •
        (((1 - α : ℝ) : ℂ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) +
          ((2 * α : ℝ) : ℂ) • partialTransposeB P) := by
    have hu : unitaryConj U (wernerState n α) =
        ((Z⁻¹ : ℝ) : ℂ) •
          (((1 - α : ℝ) : ℂ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) +
            ((2 * α : ℝ) : ℂ) • P) := by
      change U * (((Z⁻¹ : ℝ) : ℂ) • (1 - (α : ℂ) • swapMatrix n)) * Uᴴ = _
      rw [one_sub_smul_swap_eq_antiSymmProj]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, hUU, P, unitaryConj]
    have hPT_one : partialTransposeB (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) = 1 := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
        simp [partialTransposeB, Matrix.one_apply, Prod.mk.injEq, hi, hj, eq_comm]
    rw [hu, partialTransposeB_smul, partialTransposeB_add, partialTransposeB_smul,
      partialTransposeB_smul, hPT_one]
  unfold IsPPT
  rw [hconj_W]
  by_cases hα0 : 0 ≤ α
  · have h1nα : 0 ≤ 1 - (n : ℝ) * α := by linarith
    have h2α : 0 ≤ 2 * α := by linarith
    have hlin : (((1 - α : ℝ) : ℂ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) +
        ((2 * α : ℝ) : ℂ) • partialTransposeB P) =
        ((1 - (n : ℝ) * α : ℝ) : ℂ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) +
          ((2 * α : ℝ) : ℂ) •
            (((((n : ℝ) - 1) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) +
              partialTransposeB P) := by
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hlin]
    have hc1 : (0 : ℂ) ≤ ((1 - (n : ℝ) * α : ℝ) : ℂ) := by rw [Complex.le_def]; simp [h1nα]
    have hc2 : (0 : ℂ) ≤ ((2 * α : ℝ) : ℂ) := by rw [Complex.le_def]; simp [h2α]
    exact ((Matrix.PosSemidef.one.smul hc1).add (hL_pt.smul hc2)).smul hZ_inv_c
  · have hα_neg : α < 0 := lt_of_not_ge hα0
    have h1n1α : 0 ≤ 1 + ((n : ℝ) - 1) * α := by
      have h := (div_le_iff₀ hn1_pos).mp hlo
      linarith
    have hm2α : 0 ≤ -2 * α := by linarith
    have hlin : (((1 - α : ℝ) : ℂ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) +
        ((2 * α : ℝ) : ℂ) • partialTransposeB P) =
        ((1 + ((n : ℝ) - 1) * α : ℝ) : ℂ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) +
          ((-2 * α : ℝ) : ℂ) •
            ((((n : ℝ) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) -
              partialTransposeB P) := by
      ext p q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hlin]
    have hc1 : (0 : ℂ) ≤ ((1 + ((n : ℝ) - 1) * α : ℝ) : ℂ) := by
      rw [Complex.le_def]; simp; linarith
    have hc2 : (0 : ℂ) ≤ ((-2 * α : ℝ) : ℂ) := by rw [Complex.le_def]; simp; linarith
    exact ((Matrix.PosSemidef.one.smul hc1).add (hU_pt.smul hc2)).smul hZ_inv_c

end TruthMines.AbsolutePPTSeparability
