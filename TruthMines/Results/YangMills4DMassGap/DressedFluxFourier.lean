/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.DressedFluxDemocracy
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # True finite character averaging of a dressed flux law

The coefficient is normalized by the cardinality of the actual electric
group. All characters, rather than an ad-hoc sign alphabet, are used.
This gives the directional bound from the charged Fourier sum whenever
that latter estimate has been established.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.DressedFlux

open scoped BigOperators Classical ComplexConjugate
open TruthMines.Core.InformationTheory.UniformAverage

variable {K : Type*} [AddCommGroup K] [Fintype K]

/-- Actual finite Fourier coefficient with the source sign convention. -/
def fluxFourierCoefficient (y : K → ℝ) (χ : AddChar K ℂ) : ℂ :=
  (∑ k, χ k*(y k : ℂ))/(Fintype.card K : ℂ)

theorem fluxFourierCoefficient_trivial (y : K → ℝ) :
    fluxFourierCoefficient y 0 = (avg y : ℂ) := by
  unfold fluxFourierCoefficient
  rw [Fintype.expect_eq_sum_div_card]
  simp

theorem fluxFourier_inversion (y : K → ℝ) (k : K) :
    (∑ χ : AddChar K ℂ, χ (-k)*fluxFourierCoefficient y χ) = (y k : ℂ) := by
  classical
  have hcard : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold fluxFourierCoefficient
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  apply (div_eq_iff hcard).2
  simp_rw [Finset.mul_sum,← mul_assoc,← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,AddChar.sum_apply_eq_ite]
  rw [Finset.sum_eq_single k]
  · simp [mul_comm]
  · intro j _ hj
    have hn : -k+j ≠ 0 := by
      rw [add_comm,← sub_eq_add_neg]
      exact sub_ne_zero.mpr hj
    simp [hn]
  · simp

/-- Exact charged sum controls the deviation from the electric mean. -/
theorem fluxFourier_charged_bound (y : K → ℝ) (k : K) :
    |y k-avg y| ≤
      ∑ χ ∈ (Finset.univ.erase (0 : AddChar K ℂ)), ‖fluxFourierCoefficient y χ‖ := by
  classical
  have he := fluxFourier_inversion y k
  have ht := Finset.sum_erase_add (Finset.univ : Finset (AddChar K ℂ))
    (fun χ => χ (-k)*fluxFourierCoefficient y χ) (Finset.mem_univ 0)
  rw [he] at ht
  simp only [AddChar.zero_apply,one_mul,fluxFourierCoefficient_trivial] at ht
  have hh : ((y k-avg y : ℝ) : ℂ) =
      ∑ χ ∈ (Finset.univ.erase (0 : AddChar K ℂ)), χ (-k)*fluxFourierCoefficient y χ := by
    rw [Complex.ofReal_sub,← ht]
    ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,hh]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro χ _
  rw [norm_mul,χ.norm_apply,one_mul]

/-- The sum over all genuinely nontrivial electric characters. -/
def chargedFourierMass (y : K → ℝ) : ℝ :=
  ∑ χ ∈ (Finset.univ.erase (0 : AddChar K ℂ)), ‖fluxFourierCoefficient y χ‖

/-- Three actual electric charged-sum bounds imply the six-plane
average defect of Lemma 4. The three bounds concern the physical
weights on their respective true electric fibers. -/
theorem charged_flux_mean_defect {A : Type} [AddCommGroup A] [Fintype A]
    (y : SixFlux A → ℝ) {w : ℝ}
    (h0 : ∀ x, chargedFourierMass (fun u => y (electricReplace0 x u)) ≤ w)
    (h1 : ∀ x, chargedFourierMass (fun u => y (electricReplace1 x u)) ≤ w)
    (h2 : ∀ x, chargedFourierMass (fun u => y (electricReplace2 x u)) ≤ w)
    (x : SixFlux A) : |y x-avg y| ≤ 3*w := by
  apply flux_mean_defect y _ _ _ x
  · intro z
    exact (fluxFourier_charged_bound (fun u => y (electricReplace0 z u)) z.2).trans (h0 z)
  · intro z
    exact (fluxFourier_charged_bound (fun u => y (electricReplace1 z u))
      (z.1.1,z.1.2.1,z.2.1)).trans (h1 z)
  · intro z
    exact (fluxFourier_charged_bound (fun u => y (electricReplace2 z u))
      (z.1.1,z.1.2.2,z.2.2.1)).trans (h2 z)


end TruthMines.Results.YangMills4DMassGap.DressedFlux
