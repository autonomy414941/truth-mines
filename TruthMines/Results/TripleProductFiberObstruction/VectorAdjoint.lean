/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.VectorKernel
public import TruthMines.Results.TripleProductFiberObstruction.TateConjugation

/-!
# Self-adjointness of the vector-space transform

The skew form changes sign on interchange. This cancels the sign
from complex conjugation. Use compact support in both variables.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory
open scoped ComplexConjugate

variable (D : InducingData) {f g : V → ℂ}

public lemma conjugate_kernel (x y : V) :
    conj (D.ψ (pairing x y)) = D.ψ (pairing y x) := by
  rw [← Complex.inv_eq_conj (char_norm ground D.level _)]
  apply inv_eq_of_mul_eq_one_right
  rw [← AddChar.map_add_eq_mul,pairing_flip,neg_add_cancel,AddChar.map_zero_eq_one]

public theorem vector_adjoint (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g) :
    (∫ y, conj (g y) * integralTransform D f y ∂vectorMass) =
    ∫ x, conj (integralTransform D g x) * f x ∂vectorMass := by
  let H (x y : V) := conj (g y) * (D.ψ (pairing x y) * f x)
  have hc : Continuous (Function.uncurry H) :=
    (hg.comp continuous_snd).star.mul (((phase_cts D).comp pairing_cts).mul (hf.comp continuous_fst))
  have hs : HasCompactSupport (Function.uncurry H) := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((show IsCompact (tsupport f) from hf').prod hg')
    intro p hp
    change conj (g p.2) * (D.ψ (pairing p.1 p.2) * f p.1) ≠ 0 at hp
    exact ⟨subset_closure (show f p.1 ≠ 0 from fun h => hp (by rw [h,mul_zero,mul_zero])),
      subset_closure (show g p.2 ≠ 0 from fun h => hp (by rw [h,map_zero,zero_mul]))⟩
  trans ∫ y, ∫ x, H x y ∂vectorMass ∂vectorMass
  · simp only [H,integral_const_mul,integralTransform]
  rw [← integral_integral_swap_of_hasCompactSupport hc hs]
  apply integral_congr_ae
  filter_upwards with x
  rw [integralTransform,← _root_.integral_conj,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  simp only [H,map_mul,conjugate_kernel]
  ring

public lemma lattice_unit :
    vectorMass.real (lattice 1) = 1 := by
  have hm : vectorMass (lattice 1) = 1 :=
    Measure.addHaarMeasure_self (K₀ := ⟨⟨lattice 1,lattice_compact 1⟩,
      ⟨0,(lattice_open 1).interior_eq.symm ▸ zero_mem_lattice 1⟩⟩)
  rw [Measure.real,hm,ENNReal.toReal_one]

public lemma basic_transform :
    integralTransform D ((lattice 1).indicator (fun _ => 1)) =
      (lattice 1).indicator (fun _ => 1) := by
  funext y
  rw [lattice_transform,inv_one,lattice_unit,Complex.ofReal_one]

end TruthMines.Results.TripleProductFiberObstruction.Chart
