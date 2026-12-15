import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import TruthMines.ArbitraryNormQuadraticKreiss.Defs

/-!
# Norm-Independent Asymptotic Nilpotent Shift Lower Bound (`4 ≤ C_{‖·‖}(E)`)

Proves the universal two-dimensional lower bound `4 ≤ normKreissMultiplier E` across **all**
complex normed spaces `E` of dimension at least `2` (`four_le_normKreissMultiplier_of_two_le_finrank`).

Given any nonzero square-zero operator `N : E →L[ℂ] E` (`N ^ 2 = 0`, `N ≠ 0`), the rescaled family
`A_b = (b : ℂ) • N` satisfies `(zI - A_b)⁻¹ = z⁻¹ I + b z⁻² N` for `‖z‖ > 1`, so
`𝒦(A_b) ≤ ‖1‖ + (b / 4) ‖N‖` (via `(r - 1) r⁻² ≤ 1 / 4` for `r > 1`) while `M(A_b) ≥ ‖A_b^1‖ = b ‖N‖`.
Letting `b → ∞` drives `M(A_b) / 𝒦(A_b) → 4`, showing that the **supremum** `normKreissMultiplier E`
is at least `4` for every norm on `E` (without requiring attainment by any single fixed operator).
-/

set_option autoImplicit false

open scoped ENNReal
open TruthMines.QuadraticKreissPowerBounds

namespace TruthMines.ArbitraryNormQuadraticKreiss

private theorem inv_sq_envelope {r : ℝ} (hr : 1 < r) :
    (r - 1) * r⁻¹ ^ 2 ≤ 1 / 4 := by
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r ^ 2 := by positivity
  have h1 : (r - 1) * r⁻¹ ^ 2 = (r - 1) / r ^ 2 := by
    rw [inv_pow, div_eq_mul_inv]
  rw [h1, div_le_div_iff₀ hr2 (by norm_num : (0 : ℝ) < 4)]
  nlinarith [sq_nonneg (r - 2)]

/-- If `N ^ 2 = 0`, then for every `z ≠ 0`, `z ∈ resolventSet ℂ N` and
`resolvent N z = z⁻¹ • 1 + (z⁻¹ ^ 2) • N`. -/
private theorem resolvent_of_sq_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N : E →L[ℂ] E} (hN2 : N ^ 2 = 0) {z : ℂ} (hz : z ≠ 0) :
    z ∈ resolventSet ℂ N ∧
      resolvent N z = z⁻¹ • (1 : E →L[ℂ] E) + (z⁻¹ ^ 2) • N := by
  let Rz : E →L[ℂ] E := z⁻¹ • (1 : E →L[ℂ] E) + (z⁻¹ ^ 2) • N
  have hmul1 : (algebraMap ℂ (E →L[ℂ] E) z - N) * Rz = 1 := by
    dsimp only [Rz]
    rw [Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, mul_add, smul_mul_smul_comm,
      one_mul, smul_mul_smul_comm, one_mul, mul_smul_comm, mul_one, mul_smul_comm, ← sq, hN2,
      smul_zero, add_zero, mul_inv_cancel₀ hz, one_smul]
    have hc : z * z⁻¹ ^ 2 = z⁻¹ := by rw [sq, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    rw [hc]
    abel
  have hmul2 : Rz * (algebraMap ℂ (E →L[ℂ] E) z - N) = 1 := by
    dsimp only [Rz]
    rw [Algebra.algebraMap_eq_smul_one, mul_sub, add_mul, add_mul, smul_mul_smul_comm,
      one_mul, smul_mul_smul_comm, mul_one, smul_mul_assoc, one_mul, smul_mul_assoc, ← sq, hN2,
      smul_zero, add_zero, inv_mul_cancel₀ hz, one_smul]
    have hc : z⁻¹ ^ 2 * z = z⁻¹ := by rw [sq, mul_assoc, inv_mul_cancel₀ hz, mul_one]
    rw [hc]
    abel
  have hres : z ∈ resolventSet ℂ N := ⟨⟨_, Rz, hmul1, hmul2⟩, rfl⟩
  exact ⟨hres, TruthMines.Core.ringInverse_eq_of_mul_eq_one hmul1 hmul2⟩

/-- Any nonzero square-zero operator `N` (`N ^ 2 = 0`, `N ≠ 0`) on a complex normed space `E`
forces the supremum lower bound `4 ≤ normKreissMultiplier E` via rescaling `(b : ℂ) • N` as
`b → ∞`. -/
private theorem four_le_normKreissMultiplier_of_sq_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N : E →L[ℂ] E} (hN2 : N ^ 2 = 0) (hN : N ≠ 0) :
    4 ≤ normKreissMultiplier E := by
  have hNpos : 0 < ‖N‖ := norm_pos_iff.mpr hN
  by_contra hlt
  push Not at hlt
  have hfin : normKreissMultiplier E ≠ ⊤ := ne_top_of_lt hlt
  set m : ℝ := (normKreissMultiplier E).toReal
  have hm_nn : 0 ≤ m := ENNReal.toReal_nonneg
  have hm_eq : normKreissMultiplier E = ENNReal.ofReal m := (ENNReal.ofReal_toReal hfin).symm
  have hm_lt : m < 4 := by
    have h1 : ENNReal.ofReal m < ENNReal.ofReal 4 := by
      simpa [hm_eq] using hlt
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 4)).mp h1
  let b : ℝ := (4 * (m * ‖(1 : E →L[ℂ] E)‖ + 1)) / ((4 - m) * ‖N‖) + 1
  have hb_pos : 0 < b := by positivity
  let A : E →L[ℂ] E := (b : ℂ) • N
  have hA2 : A ^ 2 = 0 := by dsimp only [A]; rw [smul_pow, hN2, smul_zero]
  let Kb : ℝ := ‖(1 : E →L[ℂ] E)‖ + (b / 4) * ‖N‖
  have hKb_pos : 0 < Kb := by positivity
  have hA_K : IsKreissBounded A Kb := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hz; linarith
    obtain ⟨hres, hreq⟩ := resolvent_of_sq_eq_zero hA2 hz0
    refine ⟨hres, ?_⟩
    rw [hreq]
    set r : ℝ := ‖z‖
    have hr1 : 1 < r := hz
    have hr0 : 0 < r := by linarith
    have htri : ‖z⁻¹ • (1 : E →L[ℂ] E) + (z⁻¹ ^ 2) • A‖ ≤
        r⁻¹ * ‖(1 : E →L[ℂ] E)‖ + r⁻¹ ^ 2 * (b * ‖N‖) := by
      calc ‖z⁻¹ • (1 : E →L[ℂ] E) + (z⁻¹ ^ 2) • A‖
          ≤ ‖z⁻¹ • (1 : E →L[ℂ] E)‖ + ‖(z⁻¹ ^ 2) • A‖ := norm_add_le _ _
        _ = r⁻¹ * ‖(1 : E →L[ℂ] E)‖ + r⁻¹ ^ 2 * (b * ‖N‖) := by
            dsimp only [A, r]
            rw [norm_smul, norm_inv, norm_smul, norm_pow, norm_inv, norm_smul,
              Complex.norm_real, Real.norm_of_nonneg hb_pos.le]
    have h1 : (r - 1) * r⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hr0]; linarith
    have h2 : (r - 1) * r⁻¹ ^ 2 ≤ 1 / 4 := inv_sq_envelope hr1
    calc (r - 1) * ‖z⁻¹ • (1 : E →L[ℂ] E) + (z⁻¹ ^ 2) • A‖
        ≤ (r - 1) * (r⁻¹ * ‖(1 : E →L[ℂ] E)‖ + r⁻¹ ^ 2 * (b * ‖N‖)) :=
          mul_le_mul_of_nonneg_left htri (by linarith)
      _ = ((r - 1) * r⁻¹) * ‖(1 : E →L[ℂ] E)‖ + ((r - 1) * r⁻¹ ^ 2) * (b * ‖N‖) := by ring
      _ ≤ 1 * ‖(1 : E →L[ℂ] E)‖ + (1 / 4) * (b * ‖N‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right h2 (by positivity))
      _ = Kb := by dsimp only [Kb]; ring
  have hKA_le : kreissConstant A ≤ ENNReal.ofReal Kb :=
    (kreissConstant_le_ofReal_iff hKb_pos.le).mpr hA_K
  have hKA_fin : kreissConstant A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKA_le
  have hPA_ge : ENNReal.ofReal (b * ‖N‖) ≤ powerSup A := by
    have h1 : ‖A ^ 1‖ = b * ‖N‖ := by
      dsimp only [A]
      rw [pow_one, norm_smul, Complex.norm_real, Real.norm_of_nonneg hb_pos.le]
    rw [← h1]
    exact le_iSup (fun k : ℕ => ENNReal.ofReal ‖A ^ k‖) 1
  have hdiv_ge : ENNReal.ofReal ((b * ‖N‖) / Kb) ≤ powerSup A / kreissConstant A := by
    rw [ENNReal.ofReal_div_of_pos hKb_pos]
    exact ENNReal.div_le_div hPA_ge hKA_le
  have hle_m : ENNReal.ofReal ((b * ‖N‖) / Kb) ≤ ENNReal.ofReal m := by
    rw [← hm_eq]
    exact hdiv_ge.trans (le_iSup₂
      (f := fun (T : E →L[ℂ] E) (_ : kreissConstant T ≠ ⊤) => powerSup T / kreissConstant T)
      A hKA_fin)
  have hreal_le : (b * ‖N‖) / Kb ≤ m :=
    (ENNReal.ofReal_le_ofReal_iff hm_nn).mp hle_m
  have hmul_le : b * ‖N‖ ≤ m * Kb := (div_le_iff₀ hKb_pos).mp hreal_le
  have hb_gt : (4 * (m * ‖(1 : E →L[ℂ] E)‖ + 1)) / ((4 - m) * ‖N‖) < b := by
    dsimp only [b]; linarith
  have hden : 0 < (4 - m) * ‖N‖ := mul_pos (by linarith) hNpos
  have hstrict := (div_lt_iff₀ hden).mp hb_gt
  dsimp only [Kb] at hmul_le
  linarith

/-- **Universal arbitrary-norm Kreiss lower bound in dimension `≥ 2`**: on every finite-dimensional
complex normed space `E` with `2 ≤ Module.finrank ℂ E`, `4 ≤ normKreissMultiplier E`. -/
theorem four_le_normKreissMultiplier_of_two_le_finrank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hdim : 2 ≤ Module.finrank ℂ E) :
    4 ≤ normKreissMultiplier E := by
  let B := Module.finBasis ℂ E
  let i0 : Fin (Module.finrank ℂ E) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℂ E) := ⟨1, by omega⟩
  let L : E →ₗ[ℂ] E := B.constr ℂ fun i => if (i : ℕ) = 1 then B i0 else 0
  let N : E →L[ℂ] E := L.toContinuousLinearMap
  have hL_apply : ∀ i : Fin (Module.finrank ℂ E),
      L (B i) = if (i : ℕ) = 1 then B i0 else 0 := fun i => B.constr_basis ℂ _ i
  have hN2 : N ^ 2 = 0 := by
    ext x
    have hL2 : L ∘ₗ L = 0 := by
      refine B.ext fun i => ?_
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, hL_apply]
      split_ifs with h1
      · simp [hL_apply, i0]
      · simp
    change (L ∘ₗ L) x = 0
    rw [hL2, LinearMap.zero_apply]
  have hN : N ≠ 0 := by
    intro h0
    have happ := congrArg (fun (T : E →L[ℂ] E) => T (B i1)) h0
    simp only [N, LinearMap.coe_toContinuousLinearMap', zero_apply,
      hL_apply, i1, ↓reduceIte] at happ
    exact B.ne_zero i0 happ
  exact four_le_normKreissMultiplier_of_sq_eq_zero hN2 hN

end TruthMines.ArbitraryNormQuadraticKreiss
