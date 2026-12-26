/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.Law
public import Mathlib.MeasureTheory.Integral.Pi

/-! # The Heine–Szegő identity for integrable circle symbols

The actual Toeplitz determinant is the product-symbol expectation under
the genuine CUE eigenvalue measure. This identity holds for arbitrary
integrable complex symbols and uses the native Vandermonde matrix.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Matrix Finset MeasureTheory
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
open UnitaryWeylIntegration SUNWeylIntegration

variable {N : ℕ}

/-- Fourier coefficient with the usual negative character in normalized Haar. -/
def fourierCoefficient (w : UN 1 → ℂ) (j : ℤ) : ℂ :=
  ∫ u, (un1Entry u)^(-j)*w u ∂unHaar 1

/-- Genuine Toeplitz matrix of the symbol on the rank-one unitary circle. -/
def toeplitzMatrix (N : ℕ) (w : UN 1 → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => ∫ u, star ((un1Entry u)^i.val)*(un1Entry u)^j.val*w u ∂unHaar 1

theorem toeplitzMatrix_fourier (w : UN 1 → ℂ) (i j : Fin N) :
    toeplitzMatrix N w i j = fourierCoefficient w ((i.val:ℤ)-j.val) := by
  unfold toeplitzMatrix fourierCoefficient
  apply integral_congr_ae
  filter_upwards [] with u
  rw [star_pow,un1Entry_star]
  rw [show -((i.val:ℤ)-j.val)=-(i.val:ℤ)+j.val by omega,
    zpow_add₀ (un1Entry_ne_zero u),_root_.zpow_neg,zpow_natCast,zpow_natCast,inv_pow]

/-- Simon's j-i Fourier convention is the transpose of the Gram-entry
matrix above, so the genuine determinants agree exactly. -/
theorem toeplitz_det_source_fourier (w : UN 1 → ℂ) :
    (toeplitzMatrix N w).det =
      (Matrix.of (fun i j : Fin N => fourierCoefficient w ((j.val:ℤ)-i.val))).det := by
  rw [← Matrix.det_transpose (toeplitzMatrix N w)]
  congr 1
  ext i j
  exact toeplitzMatrix_fourier w j i

private theorem vandermonde_full_expansion (z : FullTorus N) :
    (Matrix.vandermonde (fun i => un1Entry (z i))).det =
      ∑ σ : Equiv.Perm (Fin N), permSign σ * ∏ i, (un1Entry (z i))^(σ⁻¹ i).val := by
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ hσ
  simp only [permSign]
  congr 1
  exact Fintype.prod_equiv σ _ _ (fun i => by simp [Matrix.vandermonde])

private theorem fullWeight_product_expansion (z : FullTorus N) (w : UN 1 → ℂ) :
    fullWeylWeight N z*(∏ i, w (z i)) =
      ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
        (permSign σ*permSign τ) *
          ∏ i, star ((un1Entry (z i))^(σ⁻¹ i).val)*(un1Entry (z i))^(τ⁻¹ i).val*w (z i) := by
  unfold fullWeylWeight
  rw [vandermonde_full_expansion,star_sum,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [star_mul,permSign_star,star_prod,Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  ring

private theorem integrable_toeplitz_entry {w : UN 1 → ℂ} (hw : Integrable w (unHaar 1)) (i j : ℕ) :
    Integrable (fun u => star ((un1Entry u)^i)*(un1Entry u)^j*w u) (unHaar 1) := by
  have hc : Continuous (fun u => star ((un1Entry u)^i)*(un1Entry u)^j) :=
    (continuous_un1Entry.pow i).star.mul (continuous_un1Entry.pow j)
  apply hw.norm.mono'
  · exact hc.aestronglyMeasurable.mul hw.aestronglyMeasurable
  · exact ae_of_all _ fun u => by simp [norm_pow,un1Entry_norm]

private theorem heine_double_sum (w : UN 1 → ℂ) (hw : Integrable w (unHaar 1)) :
    (∫ z : FullTorus N, ∏ i, w (z i) ∂cueLaw N) =
      (N.factorial:ℂ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          (permSign σ*permSign τ) *
            ∏ i, toeplitzMatrix N w (σ⁻¹ i) (τ⁻¹ i) := by
  rw [integral_cueLaw]
  congr 1
  simp_rw [fullWeight_product_expansion]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro σ hσ
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro τ hτ
      rw [integral_const_mul]
      congr 1
      exact integral_fintype_prod_eq_prod (fun (i : Fin N) u =>
        star ((un1Entry u)^(σ⁻¹ i).val)*(un1Entry u)^(τ⁻¹ i).val*w u)
    · intro τ hτ
      exact (Integrable.fintype_prod (fun i : Fin N => integrable_toeplitz_entry hw (σ⁻¹ i).val (τ⁻¹ i).val)).const_mul _
  · intro σ hσ
    apply integrable_finsetSum
    intro τ hτ
    exact (Integrable.fintype_prod (fun i : Fin N => integrable_toeplitz_entry hw (σ⁻¹ i).val (τ⁻¹ i).val)).const_mul _

private theorem single_perm_det (w : UN 1 → ℂ) (τ : Equiv.Perm (Fin N)) :
    (∑ σ : Equiv.Perm (Fin N), (permSign σ*permSign τ) *
      ∏ i, toeplitzMatrix N w (σ⁻¹ i) (τ⁻¹ i)) = (toeplitzMatrix N w).det := by
  rw [Matrix.det_apply']
  let e : Equiv.Perm (Fin N) ≃ Equiv.Perm (Fin N) :=
    (Equiv.inv (Equiv.Perm (Fin N))).trans (Equiv.mulRight τ)
  apply Fintype.sum_equiv e
  intro σ
  have hsign : permSign (e σ)=permSign σ*permSign τ := by
    simp [e,permSign,Equiv.Perm.sign_mul,Equiv.Perm.sign_inv]
  rw [← hsign]
  congr 1
  apply Fintype.prod_equiv τ⁻¹
  intro i
  simp [e,Equiv.Perm.mul_apply]

/-- **Heine–Szegő identity** for every integrable complex circle symbol. -/
theorem heine_szego (w : UN 1 → ℂ) (hw : Integrable w (unHaar 1)) :
    (toeplitzMatrix N w).det = ∫ z : FullTorus N, ∏ i, w (z i) ∂cueLaw N := by
  rw [heine_double_sum w hw,Finset.sum_comm]
  simp_rw [single_perm_det,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero N),one_mul]

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
