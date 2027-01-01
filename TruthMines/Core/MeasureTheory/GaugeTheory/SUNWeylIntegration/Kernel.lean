module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.RadialWords
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Calculus.MeanValue

/-! # The radial energy argument

Weighted divergence has zero Haar integral. If the actual group Casimir
annihilates a trace polynomial then integration by parts on the native
torus forces its entire centered angle gradient to vanish. The positive
weight on the dense regular locus is sufficient.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Finset MeasureTheory
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration

open TruthMines.Core.LinearAlgebra

variable {N d : ℕ}

private theorem integrable_continuousMap {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    (f : C(G,ℂ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The weighted torus average annihilates the genuine group Casimir on
the finite trace-polynomial domain. -/
theorem integral_weighted_spanLaplace_zero (hN : 0 < N) (f : traceSpan N d) :
    (∫ t, (weylWeight N * torusRestrict N (spanLaplace hN d f).val) t ∂torusHaar N) = 0 := by
  let _ : Measure.IsMulRightInvariant (torusHaar N) :=
    CompactHarmonic.compactProbability_isMulRightInvariant _
  let q := torusSpanC2 hN d f
  let D (a : Fin N) := firstAlong (phaseMotion hN) q a
  let E (a : Fin N) := secondAlong (phaseMotion hN) q a
  rw [radial_span hN]
  change (∫ t, (∑ a : Fin N, (weightPrime a * D a + weylWeight N * E a)) t ∂torusHaar N) = 0
  simp only [ContinuousMap.sum_apply]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro a _
    exact Along.integral_zero (torusHaar N) (continuous_phaseMotion hN a)
      (phaseMotion_zero hN a) ((weightPrime_spec hN a).mul (secondAlong_spec _ q a))
  · intro a _
    exact integrable_continuousMap _ _

private theorem torus_energy_zero (hN : 0 < N) (f : traceSpan N d)
    (hf : spanLaplace hN d f = 0) (a : Fin N) :
    firstAlong (phaseMotion hN) (torusSpanC2 hN d f) a = 0 := by
  let _ : Measure.IsMulRightInvariant (torusHaar N) :=
    CompactHarmonic.compactProbability_isMulRightInvariant _
  let q := torusSpanC2 hN d f
  let D (b : Fin N) := firstAlong (phaseMotion hN) q b
  let E (b : Fin N) := secondAlong (phaseMotion hN) q b
  let w := weylWeight N
  let A (b : Fin N) := weightPrime b * D b + w * E b
  let B (b : Fin N) := star (D b) * (w * D b)
  have hA : ∑ b : Fin N, A b = 0 := by
    have h := radial_span hN d f
    rw [hf] at h
    simpa only [Submodule.coe_zero,map_zero,mul_zero,q,D,E,w,A] using h.symm
  have hder (b : Fin N) : Along (phaseMotion hN b) (star q.val * (w * D b))
      (B b + star q.val * A b) :=
    ((firstAlong_spec _ q b).star).mul ((weightPrime_spec hN b).mul (secondAlong_spec _ q b))
  have hI (b : Fin N) : (∫ t, (B b + star q.val * A b) t ∂torusHaar N) = 0 :=
    Along.integral_zero (torusHaar N) (continuous_phaseMotion hN b)
      (phaseMotion_zero hN b) (hder b)
  have hB : (∫ t, (∑ b : Fin N, B b) t ∂torusHaar N) = 0 := by
    have he : (∑ b : Fin N, (B b + star q.val * A b)) = ∑ b : Fin N, B b := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,hA,mul_zero,add_zero]
    rw [← he]
    simp only [ContinuousMap.sum_apply]
    rw [integral_finsetSum]
    · simp only [hI,Finset.sum_const_zero]
    · intro b _
      exact integrable_continuousMap _ _
  let R (b : Fin N) (t : Torus N) := (B b t).re
  have hR (b : Fin N) (t : Torus N) : R b t = (w t).re * ‖D b t‖^2 := by
    change (star (D b t) * (w t * D b t)).re = _
    rw [show w t = ((w t).re : ℂ) by rw [show w = weylWeight N from rfl,weylWeight_apply,Complex.ofReal_re]]
    rw [show star (D b t) * (↑((w t).re) * D b t) = ↑((w t).re) * (star (D b t)*D b t) by ring,
      complex_star_mul_eq_norm_sq]
    simp only [← Complex.ofReal_mul,Complex.ofReal_re]
  have hnonneg (b : Fin N) (t : Torus N) : 0 ≤ R b t := by
    rw [hR]
    exact mul_nonneg (weylWeight_re_nonneg t) (sq_nonneg _)
  have hsum : (∑ b : Fin N, ∫ t, R b t ∂torusHaar N) = 0 := by
    simp only [ContinuousMap.sum_apply] at hB
    rw [integral_finsetSum Finset.univ (fun b _ => integrable_continuousMap (torusHaar N) (B b))] at hB
    have he := congrArg Complex.re hB
    simp only [Complex.re_sum,Complex.zero_re] at he
    have hre (b : Fin N) : (∫ t, B b t ∂torusHaar N).re = ∫ t, R b t ∂torusHaar N :=
      (integral_re (integrable_continuousMap (torusHaar N) (B b))).symm
    simpa only [hre] using he
  have hza : (∫ t, R a t ∂torusHaar N) = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => integral_nonneg (hnonneg b))).mp hsum a (Finset.mem_univ _)
  have hc : Continuous (R a) := Complex.continuous_re.comp (B a).continuous
  have ia : Integrable (R a) (torusHaar N) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg (hnonneg a) ia).mp hza
  have hall : R a = 0 := Measure.eq_of_ae_eq hae hc continuous_const
  have hr : Set.EqOn (fun t => D a t) (fun _ => (0:ℂ)) (regularSet N) := by
    intro t ht
    have h := congrFun hall t
    rw [hR] at h
    have hp := (weylWeight_re_pos_iff t).mpr ht
    have hn := (mul_eq_zero.mp h).resolve_left (ne_of_gt hp)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  exact ContinuousMap.ext (congrFun
    (Continuous.ext_on (dense_regularSet hN) (D a).continuous continuous_const hr))

/-- The kernel of the genuine finite-trace Casimir consists of constants. -/
theorem spanLaplace_kernel_const (hN : 0 < N) (f : traceSpan N d)
    (hf : spanLaplace hN d f = 0) : ∃ c : ℂ, f.val = ContinuousMap.const _ c := by
  let q := torusSpanC2 hN d f
  have hmot (t : Torus N) (a : Fin N) (s : ℝ) : q.val (torusMotion hN a s t) = q.val t := by
    have h := firstAlong_spec (phaseMotion hN) q a
    rw [torus_energy_zero hN f hf a] at h
    have hd (u : ℝ) : HasDerivAt (fun v => q.val (torusMotion hN a v t)) 0 u := h t u
    have he := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
      (fun u => (hd u).deriv) s 0
    simpa only [torusMotion_zero] using he
  refine ⟨q.val 1,ContinuousMap.ext ?_⟩
  intro g
  obtain ⟨v,t,hg⟩ := exists_torus_conjugate hN g
  rw [hg,isCentral_iff_conj_apply.mp (traceSpan_isClass f.prop) t.val v]
  exact eq_const_of_motion_invariant hN q.val hmot t

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration
