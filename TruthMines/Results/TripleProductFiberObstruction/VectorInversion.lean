/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.VectorAdjoint

/-!
# Fourier inversion at every translation level

One application of self-adjointness with a modulated lattice gives
the square of the transform up to a volume product. Compute that
product by applying the same identity to the self-dual lattice.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory
open scoped ComplexConjugate Classical

variable (D : InducingData) {b : Kˣ} {f : V → ℂ}

private def modulated (x : V) (b : Kˣ) (y : V) : ℂ :=
  D.ψ (pairing x y) * (lattice b).indicator (fun _ => 1) y

private lemma modulated_transform (x z : V) :
    integralTransform D (modulated D x b⁻¹) z =
      (lattice b).indicator (fun _ => (vectorMass.real (lattice b⁻¹) : ℂ)) (z-x) := by
  have h := lattice_transform D b⁻¹ (z-x)
  rw [inv_inv] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with y
  have he : pairing y z + pairing x y = pairing y (z-x) := by
    unfold pairing
    simp only [Prod.fst_sub,Prod.snd_sub]
    ring
  rw [modulated,← mul_assoc,← AddChar.map_add_eq_mul,he]

private lemma square_at_level (h : Adapted b f) (x : V) :
    integralTransform D (integralTransform D f) x =
      (vectorMass.real (lattice b) : ℂ) * vectorMass.real (lattice b⁻¹) * f x := by
  have hc : Continuous (modulated D x b⁻¹) :=
    ((phase_cts D).comp (pairing_cts.comp (continuous_const.prodMk continuous_id))).mul
      ((show IsClopen (lattice b⁻¹) from ⟨(lattice_compact _).isClosed,lattice_open _⟩
        ).continuous_indicator continuous_const)
  have hs : HasCompactSupport (modulated D x b⁻¹) := by
    apply HasCompactSupport.of_support_subset_isCompact (lattice_compact b⁻¹)
    intro y hy
    by_contra hn
    exact hy (show modulated D x b⁻¹ y = 0 by
      rw [modulated,Set.indicator_of_notMem hn,mul_zero])
  trans ∫ y, conj (modulated D x b⁻¹ y) * integralTransform D f y ∂vectorMass
  · apply integral_congr_ae
    filter_upwards with y
    by_cases hy : integralTransform D f y = 0
    · rw [hy,mul_zero,mul_zero]
    · rw [modulated,Set.indicator_of_mem ((h.transform D).support y hy),mul_one,conjugate_kernel]
  rw [vector_adjoint D h.local_const.continuous h.compact hc hs]
  rw [← integral_add_left_eq_self (μ := vectorMass) _ x]
  trans ∫ u, (lattice b).indicator (fun _ =>
    (vectorMass.real (lattice b⁻¹) : ℂ) * f x) u ∂vectorMass
  · apply integral_congr_ae
    filter_upwards with u
    rw [modulated_transform, add_sub_cancel_left]
    by_cases hu : u ∈ lattice b
    · rw [Set.indicator_of_mem hu,Set.indicator_of_mem hu,Complex.conj_ofReal,h.invariant x u hu]
    · rw [Set.indicator_of_notMem hu,Set.indicator_of_notMem hu,map_zero,zero_mul]
  · rw [integral_indicator (lattice_open b).measurableSet,setIntegral_const,
      Complex.real_smul,mul_assoc]

public lemma basic_level (hb : ‖b.val‖ ≤ 1) :
    Adapted b ((lattice 1).indicator fun _ => 1) := by
  apply lattice_test
  · intro z hz
    rw [mem_lattice,Units.val_one,norm_one] at hz
    rw [mem_lattice,Units.val_inv_eq_inv_val,norm_inv]
    have h := (one_le_inv₀ (norm_pos_iff.mpr b.ne_zero)).mpr hb
    exact ⟨⟨hz.1.1.trans h,hz.1.2.trans h⟩,hz.2.1.trans_le h,hz.2.2.trans_le h⟩
  · intro z hz
    rw [mem_lattice] at hz
    rw [mem_lattice,Units.val_one,norm_one]
    exact ⟨⟨hz.1.1.trans hb,hz.1.2.trans hb⟩,hz.2.1.trans_le hb,hz.2.2.trans_le hb⟩

public theorem vector_inversion (h : Adapted b f) (hb : ‖b.val‖ ≤ 1) :
    integralTransform D (integralTransform D f) = f := by
  have hc := square_at_level D (basic_level hb) 0
  rw [basic_transform,basic_transform,Set.indicator_of_mem (zero_mem_lattice _),mul_one] at hc
  funext x
  rw [square_at_level D h,← hc,one_mul]

end TruthMines.Results.TripleProductFiberObstruction.Chart
