/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ActualHolonomyHalfKernel
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.TransverseCrossingGaussian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

/-!
# Integrate the actual two crossing fields without mixing minor tuples

The two crossing gradient factors integrate independently. Each
neutral tuple receives the strictly positive real Fourier transform
of the crossing Gaussian at its own linear frequency, multiplied
by its nonnegative real signed scalar. The two half minors remain
paired at exactly the same tuple.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private def crossingSingleLinear (α : Fin 4) (b : Bool) :
    TransverseZeroMean L α →ₗ[ℝ] (Bool → TransverseZeroMean L α) where
  toFun v := Pi.single b v
  map_add' v w := by
    funext j
    by_cases h : j=b <;> simp [Pi.single_apply,h]
  map_smul' r v := by
    funext j
    by_cases h : j=b <;> simp [Pi.single_apply,h]

/-- Fourier transform of the true independent pair of mean-zero
crossing gradient Gaussians. -/
theorem crossingPairHaar_linear_fourier (α : Fin 4)
    (a : CrossingModeIndex L α → ℝ) (ha : ∀ i, 0<a i)
    (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (hQ : ∀ y, axialGradientEnergy α (crossingModeChart α b y).val=∑ i, a i*y i^2)
    (ℓ : (Bool → TransverseZeroMean L α) →ₗ[ℝ] ℝ) :
    ∃ c : ℝ, 0<c ∧
      (∫ v : Bool → TransverseZeroMean L α,
        (Real.exp (-∑ j : Bool, axialGradientEnergy α (v j).val) : ℂ) *
          crossingCharacter (ℓ v)
        ∂Measure.pi (fun _ : Bool ↦ crossingHaar α b)) = (c : ℂ) := by
  let ℓ₁ (j : Bool) := ℓ.comp (crossingSingleLinear α j)
  have hlinear (v : Bool → TransverseZeroMean L α) :
      ℓ v = ∑ j : Bool, ℓ₁ j (v j) := by
    have hv : v=∑ j : Bool, crossingSingleLinear α j (v j) := by
      funext j
      simp [crossingSingleLinear,Pi.single_apply,Finset.sum_ite_eq']
    nth_rw 1 [hv]
    rw [map_sum]
    rfl
  have hpos (j : Bool) :
      ∃ c : ℝ, 0<c ∧
        (∫ v : TransverseZeroMean L α, (Real.exp (-axialGradientEnergy α v.val) : ℂ) *
          crossingCharacter (ℓ₁ j v) ∂crossingHaar α b) = (c : ℂ) := by
    exact crossingHaar_linear_fourier α a ha b hQ (ℓ₁ j)
  choose c hc hce using hpos
  have heq (v : Bool → TransverseZeroMean L α) :
      (Real.exp (-∑ j : Bool, axialGradientEnergy α (v j).val) : ℂ) *
          crossingCharacter (ℓ v) =
        ∏ j : Bool, (Real.exp (-axialGradientEnergy α (v j).val) : ℂ)*crossingCharacter (ℓ₁ j (v j)) := by
    rw [hlinear,crossingCharacter_sum,Finset.prod_mul_distrib]
    have hE : Real.exp (-∑ j : Bool, axialGradientEnergy α (v j).val) =
        ∏ j : Bool, Real.exp (-axialGradientEnergy α (v j).val) := by
      rw [← Finset.sum_neg_distrib,Real.exp_sum]
    rw [hE,Complex.ofReal_prod]
  refine ⟨∏ j, c j,Finset.prod_pos (fun j _ ↦ hc j),?_⟩
  simp_rw [heq]
  rw [integral_fintype_prod_eq_prod
    (f := fun j (x : TransverseZeroMean L α) ↦
      (Real.exp (-axialGradientEnergy α x.val) : ℂ)*crossingCharacter (ℓ₁ j x)),Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦ hce j

/-- Integrate the exact neutral half kernel over the two actual
crossing fields. No cross terms between distinct tuples are ever
formed. -/
theorem crossingPair_integral_neutralHalfKernel
    {ι : Type*} [Fintype ι] [DecidableEq ι] (α : Fin 4)
    (a : CrossingModeIndex L α → ℝ) (ha : ∀ i, 0<a i)
    (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (hQ : ∀ y, axialGradientEnergy α (crossingModeChart α b y).val=∑ i, a i*y i^2)
    (N : ℕ) (r : ℝ) (cut leftEnabled rightEnabled : ι → Bool)
    (freq : ι → (Bool → TransverseZeroMean L α) →ₗ[ℝ] ℝ) :
    ∃ w : (Fin N → CutMinorIndex ι) → ℝ, (∀ t, 0≤w t) ∧
      ∀ (A B : Matrix ι ι ℂ),
        (∫ v : Bool → TransverseZeroMean L α,
          (Real.exp (-∑ j : Bool, axialGradientEnergy α (v j).val) : ℂ) *
            neutralHalfKernel N r cut leftEnabled rightEnabled (fun i ↦ freq i v) A B
            ∂Measure.pi (fun _ : Bool ↦ crossingHaar α b)) =
          ∑ t : Fin N → CutMinorIndex ι, (w t : ℂ)*(∏ j, (t j).halfMinor A)*
            star (∏ j, (t j).halfMinor B) := by
  classical
  let ν := Measure.pi (fun _ : Bool ↦ crossingHaar α b)
  let W (v : Bool → TransverseZeroMean L α) : ℂ :=
    Real.exp (-∑ j : Bool, axialGradientEnergy α (v j).val)
  let f (t : Fin N → CutMinorIndex ι) (v : Bool → TransverseZeroMean L α) : ℂ :=
    W v * crossingCharacter (aggregateCrossingLinear N t freq v)
  have hpos (t : Fin N → CutMinorIndex ι) :
      ∃ c : ℝ, 0<c ∧ (∫ v, f t v ∂ν) = (c : ℂ) :=
    crossingPairHaar_linear_fourier α a ha b hQ (aggregateCrossingLinear N t freq)
  choose c hc hce using hpos
  have hfi (t : Fin N → CutMinorIndex ι) : Integrable (f t) ν := by
    by_contra hi
    have h := hce t
    rw [integral_undef hi] at h
    exact (Complex.ofReal_ne_zero.mpr (hc t).ne') h.symm
  let w (t : Fin N → CutMinorIndex ι) := if aggregateCharge N (firstCutFrequency cut) t=0 then
    aggregateCutScalar N r cut leftEnabled rightEnabled t*c t else 0
  refine ⟨w,?_,?_⟩
  · intro t
    by_cases ht : aggregateCharge N (firstCutFrequency cut) t=0
    · simpa only [w,ht,ite_true] using
        mul_nonneg (aggregateCutScalar_nonneg N r cut leftEnabled rightEnabled t ht) (hc t).le
    · simp [w,ht]
  · intro A B
    let g (t : Fin N → CutMinorIndex ι) (v : Bool → TransverseZeroMean L α) : ℂ :=
      if aggregateCharge N (firstCutFrequency cut) t=0 then f t v *
        ((aggregateCutScalar N r cut leftEnabled rightEnabled t : ℂ) *
          (∏ j, (t j).halfMinor A)*star (∏ j, (t j).halfMinor B))
      else 0
    have hg (t : Fin N → CutMinorIndex ι) : Integrable (g t) ν := by
      unfold g
      split_ifs
      · exact (hfi t).mul_const _
      · exact integrable_zero
    have he (v : Bool → TransverseZeroMean L α) :
        W v*neutralHalfKernel N r cut leftEnabled rightEnabled (fun i ↦ freq i v) A B =
          ∑ t, g t v := by
      unfold neutralHalfKernel
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      unfold g f
      by_cases ht : aggregateCharge N (firstCutFrequency cut) t=0
      · simp only [ht,ite_true,aggregateCrossingLinear_apply]
        ring
      · simp [ht]
    change (∫ v, W v*neutralHalfKernel N r cut leftEnabled rightEnabled (fun i ↦ freq i v) A B ∂ν) = _
    simp_rw [he]
    rw [integral_finset_sum _ (fun t _ ↦ hg t)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    unfold g w
    by_cases ht : aggregateCharge N (firstCutFrequency cut) t=0
    · simp only [ht,ite_true,integral_mul_const,hce,Complex.ofReal_mul]
      ring
    · simp [ht]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
