module

public import TruthMines.PlaquetteInfrared.Gram
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integration against continuous positive kernels
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.PlaquetteInfrared

open MeasureTheory Filter Topology

open TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [CompactSpace Y]

section

variable {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem int_of_cont {f : X → E} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end

section

variable [MeasurableSpace Y] [OpensMeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]

theorem cont_int {f : X → Y → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun x => ∫ y, f x y ∂ν := by
  let q : C(Y, C(X, ℝ)) := ContinuousMap.curry ⟨_, hf.comp continuous_swap⟩
  have hi : Integrable q ν := int_of_cont q.continuous
  have he : (fun x => ∫ y, f x y ∂ν) = ⇑(∫ y, q y ∂ν) := by
    funext x
    exact (ContinuousMap.integral_apply hi x).symm
  rw [he]
  exact ContinuousMap.continuous _

end

section

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ]

/-- Integrate the finite Gram inequality using a common continuous quadrature
on both copies of the compact space. -/
theorem Gram.integral_nonneg {K : X → X → ℝ} (h : Gram K)
    (hc : Continuous (Function.uncurry K)) : 0 ≤ ∫ x, ∫ y, K x y ∂μ ∂μ := by
  let k : C(X × X, ℂ) := ⟨fun p => (K p.1 p.2 : ℂ), Complex.continuous_ofReal.comp hc⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨s, φ, _, _, hφ⟩ := exists_finiteKernelQuadrature k hε
  let F (i j : s) (p : X × X) := φ i p.1 * φ j p.2 * K i.val j.val
  have hF (i j : s) : Continuous (F i j) :=
    ((φ i).continuous.comp continuous_fst |>.mul ((φ j).continuous.comp continuous_snd)).mul
      continuous_const
  let G (p : X × X) := ∑ i, ∑ j, F i j p
  have hG : Continuous G := continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => hF i j
  have hb (p : X × X) : G p ≤ K p.1 p.2 + ε := by
    have ht : ‖((K p.1 p.2 - G p : ℝ) : ℂ)‖ ≤ ε := by
      simpa only [k, G, F, ContinuousMap.coe_mk, Complex.ofReal_sub, Complex.ofReal_sum,
        Complex.ofReal_mul] using hφ p.1 p.2
    rw [Complex.norm_real, Real.norm_eq_abs] at ht
    linarith [(abs_le.mp ht).1]
  have hm : (∫ p, G p ∂μ.prod μ) ≤ ∫ p, (K p.1 p.2 + ε) ∂μ.prod μ :=
    integral_mono (int_of_cont hG) (int_of_cont (hc.add continuous_const)) hb
  change Continuous (fun p : X × X => K p.1 p.2) at hc
  rw [integral_add (int_of_cont hc) (integrable_const _), integral_const, probReal_univ,
    one_smul, integral_prod _ (int_of_cont hc)] at hm
  apply le_trans _ hm
  have hi (i j : s) : Integrable (F i j) (μ.prod μ) := int_of_cont (hF i j)
  have he (i j : s) :
      (∫ p, F i j p ∂μ.prod μ) =
        (∫ x, φ i x ∂μ) * (∫ y, φ j y ∂μ) * K i.val j.val := by
    unfold F
    rw [integral_mul_const, integral_prod_mul]
  unfold G
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  have hk (i : s) := integral_finsetSum Finset.univ (fun j _ => hi i j)
  simp_rw [hk, he]
  exact h.nonneg (fun i : s => i.val) fun i => ∫ x, φ i x ∂μ

end

end TruthMines.PlaquetteInfrared
