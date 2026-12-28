/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.ContinuousMap.Compact
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingClosedRange5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingAmbientNormalized5

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Real Set
open scoped ContDiff Real Topology ENNReal

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Normalized integral of a continuous Banach-valued angular profile. -/
def intervalMean (f : ℝ→E) (T : ℝ) : E :=
  T⁻¹ • ∫ t in (0:ℝ)..T, f t

lemma intervalMean_mem_closedConvex {C : Set E} (hc : Convex ℝ C) (hcl : IsClosed C)
    {T : ℝ} (hT : 0<T) {f : ℝ→E}
    (hf : Continuous f) (hm : ∀ t∈Icc (0:ℝ) T, f t∈C) :
    intervalMean f T∈C := by
  have hme : volume (Ioc (0:ℝ) T)≠0 := by
    rw [Real.volume_Ioc,sub_zero]; exact ne_of_gt (ENNReal.ofReal_pos.mpr hT)
  have hmf : volume (Ioc (0:ℝ) T)≠(⊤ : ℝ≥0∞) := by simp [Real.volume_Ioc]
  have hae : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T), f t∈C := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    exact hm t ⟨ht.1.le,ht.2⟩
  have hi : IntegrableOn f (Ioc (0:ℝ) T) volume :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hh := hc.set_average_mem hcl hme hmf hae hi
  rw [average_eq] at hh
  simpa [intervalMean,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,
    ENNReal.toReal_ofReal hT.le,intervalIntegral.integral_of_le hT.le] using hh

omit [CompleteSpace E] in
lemma continuous_intervalMean {F : ℝ×ℝ→E} (hF : Continuous F) (T : ℝ) :
    Continuous (fun a => intervalMean (fun b => F (a,b)) T) := by
  unfold intervalMean
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun a b => F (a,b)) (μ:=volume) hF 0 T).const_smul _

def banachBoxMean (f : ℝ→ℝ→E) : E :=
  intervalMean (fun a => intervalMean (f a) (2*Real.pi)) (2*Real.pi)

lemma banachBoxMean_closedConvex {C : Set E} (hc : Convex ℝ C) (hcl : IsClosed C)
    {f : ℝ→ℝ→E} (hf : Continuous (fun p : ℝ×ℝ => f p.1 p.2))
    (hm : ∀ a b, f a b∈C) :
    banachBoxMean f∈C := by
  unfold banachBoxMean
  apply intervalMean_mem_closedConvex hc hcl Real.two_pi_pos (continuous_intervalMean hf _)
  intro a _
  exact intervalMean_mem_closedConvex hc hcl Real.two_pi_pos
    (hf.comp (continuous_const.prodMk continuous_id)) (fun b _ => hm a b)

lemma intervalMean_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E→L[ℝ] F) {f : ℝ→E} (hf : Continuous f) (T : ℝ) :
    L (intervalMean f T)=intervalMean (L ∘ f) T := by
  unfold intervalMean
  rw [map_smul]
  congr 1
  exact (L.intervalIntegral_comp_comm (hf.intervalIntegrable (0:ℝ) T)).symm

lemma banachBoxMean_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E→L[ℝ] F) {f : ℝ→ℝ→E}
    (hf : Continuous (fun p : ℝ×ℝ => f p.1 p.2)) :
    L (banachBoxMean f)=banachBoxMean (fun a b => L (f a b)) := by
  unfold banachBoxMean
  rw [intervalMean_map L (continuous_intervalMean hf _) _]
  congr 1
  funext a
  exact intervalMean_map L (hf.comp (continuous_const.prodMk continuous_id)) _

lemma banachBoxMean_real (f : ℝ→ℝ→ℝ)
    (_hf : Continuous (fun p : ℝ×ℝ => f p.1 p.2)) :
    banachBoxMean f=boxAverage f := by
  unfold banachBoxMean intervalMean boxAverage
  simp only [smul_eq_mul]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Orbit differences in a closed convex set extend to the true torus
average. The target Banach space can be a space of physical continuous
fields on the compact section, rather than separately sampled points. -/
theorem denseOrbit_boxMean {C : Set E} (hc : Convex ℝ C) (hcl : IsClosed C)
    {f : ℝ→ℝ→E} (hf : Continuous (fun p : ℝ×ℝ => f p.1 p.2))
    (hp₁ : ∀ b, Periodic (fun a => f a b) (2*Real.pi))
    (hp₂ : ∀ a, Periodic (f a) (2*Real.pi))
    {Ω₁ Ω₂ : ℝ} (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁))
    (ho : ∀ t, f (t*Ω₁) (t*Ω₂)∈C) :
    banachBoxMean f∈C := by
  apply banachBoxMean_closedConvex hc hcl hf
  intro a b
  have hclosed : IsClosed ((fun c : ℝ => f a c) ⁻¹' C) :=
      hcl.preimage (hf.comp (continuous_const.prodMk continuous_id))
  have hb : b∈closure ((fun c : ℝ => f a c) ⁻¹' C) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨t,m,j,hm,hj⟩ := exists_orbit_approx_torus2 hΩ₁ hIrr a b hε
      let c := t*Ω₂-2*Real.pi*(j:ℝ)
      refine ⟨c,?_,?_⟩
      · change f a c∈C
        have he₁ : t*Ω₁=a+(m:ℝ)*(2*Real.pi) := by linarith [hm]
        have he₂ : t*Ω₂=c+(j:ℝ)*(2*Real.pi) := by dsimp [c]; ring
        have ho' := ho t
        rw [he₁,he₂] at ho'
        have h1 : f (a+(m:ℝ)*(2*Real.pi)) (c+(j:ℝ)*(2*Real.pi))=f a (c+(j:ℝ)*(2*Real.pi)) := (hp₁ _).int_mul m a
        have h2 : f a (c+(j:ℝ)*(2*Real.pi))=f a c := (hp₂ a).int_mul j c
        rw [h1,h2] at ho'
        exact ho'
      · rw [Real.dist_eq,abs_sub_comm]
        exact hj
  rw [hclosed.closure_eq] at hb
  exact hb

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
