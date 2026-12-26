/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WishartConvergence
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Genuine empirical spectral distributions of Hermitian matrices -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Unitary
open scoped ENNReal BigOperators ComplexOrder
namespace TruthMines.Core.Probability.GaussianWick.Wishart

/-- The actual empirical eigenvalue probability measure, with each
eigenvalue counted with its multiplicity. -/
def empiricalEigenvalues (N : ℕ) [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
    ProbabilityMeasure ℝ :=
  ⟨Measure.sum (fun i : Fin N=>((N:ℝ≥0∞)⁻¹) • Measure.dirac (hA.eigenvalues i)),by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast NeZero.ne N) (by simp)⟩

theorem empiricalEigenvalues_integrable (N : ℕ) [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) (f : ℝ→ℝ) :
    Integrable f (empiricalEigenvalues N A hA : Measure ℝ) := by
  change Integrable f (Measure.sum (fun i : Fin N=>((N:ℝ≥0∞)⁻¹) • Measure.dirac (hA.eigenvalues i)))
  apply integrable_sum_dirac
  · intro i
    exact ENNReal.inv_ne_top.mpr (by exact_mod_cast NeZero.ne N)
  · exact (hasSum_fintype _).summable

theorem empiricalEigenvalues_integral (N : ℕ) [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) (f : ℝ→ℝ) :
    (∫ x,f x ∂(empiricalEigenvalues N A hA : Measure ℝ))=(N:ℝ)⁻¹*∑ i,f (hA.eigenvalues i) := by
  change (∫ x,f x ∂Measure.sum (fun i : Fin N=>((N:ℝ≥0∞)⁻¹) • Measure.dirac (hA.eigenvalues i)))=_
  rw [integral_sum_dirac (fun _=>ENNReal.inv_ne_top.mpr (by exact_mod_cast NeZero.ne N)),tsum_fintype,mul_sum]
  simp [ENNReal.toReal_inv]

theorem empiricalEigenvalues_nonnegative (N : ℕ) [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.PosSemidef) :
    ∀ᵐ x ∂(empiricalEigenvalues N A hA.isHermitian : Measure ℝ),0≤x := by
  rw [ae_iff]
  change (Measure.sum (fun i : Fin N=>((N:ℝ≥0∞)⁻¹) • Measure.dirac (hA.isHermitian.eigenvalues i)))
      {x | ¬0≤x}=0
  have hm : MeasurableSet {x : ℝ | ¬0≤x} :=
    (measurableSet_le (measurable_const : Measurable (fun _ : ℝ=>(0:ℝ))) measurable_id).compl
  rw [Measure.sum_apply _ hm,tsum_fintype]
  apply sum_eq_zero
  intro i _
  simp [Measure.smul_apply,Measure.dirac_apply' _ hm,
    hA.eigenvalues_nonneg i]

theorem trace_pow_eigenvalues (N k : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
    (A^k).trace=∑ i,(hA.eigenvalues i:ℂ)^k := by
  have he := congrArg (fun B : Matrix (Fin N) (Fin N) ℂ=>B^k) hA.spectral_theorem
  change A^k=(conjStarAlgAut ℂ _ hA.eigenvectorUnitary (diagonal (RCLike.ofReal ∘ hA.eigenvalues)))^k at he
  rw [← map_pow,diagonal_pow] at he
  rw [he,conjStarAlgAut_apply,trace_mul_cycle,coe_star_mul_self,one_mul,trace_diagonal]
  rfl

theorem empiricalEigenvalues_moment (N k : ℕ) [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) :
    Complex.ofReal (∫ x : ℝ,x^k ∂(empiricalEigenvalues N A hA : Measure ℝ))=(N:ℂ)⁻¹*(A^k).trace := by
  rw [empiricalEigenvalues_integral,trace_pow_eigenvalues N k A hA,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum]
  simp [Complex.ofReal_pow]

theorem wishartMatrix_posSemidef (N M : ℕ) (z : Fin N×Fin M→ℂ) :
    (wishartMatrix N M z).PosSemidef := by
  unfold wishartMatrix
  have h := (posSemidef_self_mul_conjTranspose (rectangularMatrix N M z)).smul
    (a:=(N:ℝ)⁻¹) (by positivity)
  have he : (N:ℂ)⁻¹ • (rectangularMatrix N M z * (rectangularMatrix N M z)ᴴ) =
      (N:ℝ)⁻¹ • (rectangularMatrix N M z * (rectangularMatrix N M z)ᴴ) := by
    ext i j
    simp [Matrix.smul_apply,smul_eq_mul,RCLike.real_smul_eq_coe_mul,Complex.ofReal_inv]
  rw [he]
  exact h

def wishartEmpirical (N M : ℕ) [NeZero N] (z : Fin N×Fin M→ℂ) : ProbabilityMeasure ℝ :=
  empiricalEigenvalues N (wishartMatrix N M z) (wishartMatrix_hermitian N M z)

theorem wishartEmpirical_moment (N M k : ℕ) [NeZero N] (z : Fin N×Fin M→ℂ) :
    Complex.ofReal (∫ x : ℝ,x^k ∂(wishartEmpirical N M z : Measure ℝ))=wishartMoment N M k z :=
  empiricalEigenvalues_moment N k _ _

theorem wishartEmpirical_nonnegative (N M : ℕ) [NeZero N] (z : Fin N×Fin M→ℂ) :
    ∀ᵐ x ∂(wishartEmpirical N M z : Measure ℝ),0≤x :=
  empiricalEigenvalues_nonnegative N _ (wishartMatrix_posSemidef N M z)

end TruthMines.Core.Probability.GaussianWick.Wishart
