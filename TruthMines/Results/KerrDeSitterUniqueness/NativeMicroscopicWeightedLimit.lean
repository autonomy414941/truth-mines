/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicLapseWindow
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

/-! # Passing the true weighted strip bound to a local L¹ limit

The local limit itself and each local L¹ convergence are explicit
hypotheses. A bound on every eventually contained compact strip
passes to the limit by the elementary absolute-value estimate.
Monotone exhaustion by the actual measurable rectangles then
gives integrability on the whole periodic strip. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness

def microscopicExhaustionRect (m : ℕ) : Set OrbitPlane :=
  Icc 0 2 ×ˢ Icc (-(m:ℝ)) (m:ℝ)

private theorem microscopicExhaustion_mono : Monotone microscopicExhaustionRect := by
  intro m n h p hp
  unfold microscopicExhaustionRect at *
  exact ⟨hp.1,⟨(neg_le_neg (by exact_mod_cast h : (m:ℝ)≤n)).trans hp.2.1,
    hp.2.2.trans (by exact_mod_cast h)⟩⟩

private theorem microscopicExhaustion_meas (m : ℕ) : MeasurableSet (microscopicExhaustionRect m) :=
  measurableSet_Icc.prod measurableSet_Icc

private theorem microscopicExhaustion_union :
    (⋃ m:ℕ,microscopicExhaustionRect m)=Icc (0:ℝ) 2 ×ˢ univ := by
  ext p
  constructor
  · intro hp
    obtain ⟨m,hm⟩ := mem_iUnion.mp hp
    exact ⟨hm.1,mem_univ _⟩
  · intro hp
    obtain ⟨m,hm⟩ := exists_nat_gt |p.2|
    exact mem_iUnion.mpr ⟨m,⟨hp.1,⟨by linarith [neg_le_abs p.2],(le_abs_self _).trans hm.le⟩⟩⟩

private theorem microscopicWeight_le_one' (y : ℝ) : microscopicWeight y≤1 := by
  unfold microscopicWeight
  rw [inv_le_one₀ (by positivity)]
  nlinarith

/-- A local L¹ limit of uniformly weighted integrable functions has
the genuine weighted L¹ estimate on the entire full-period strip. -/
theorem microscopicWeightedLimit_integrable (q : ℕ→OrbitPlane→ℝ) (Q : OrbitPlane→ℝ)
    (hQ : Measurable Q) (hQloc : ∀ m,IntegrableOn Q (microscopicExhaustionRect m) volume)
    (hDiff : ∀ m,∀ᶠ n in atTop,IntegrableOn (fun p=>|q n p-Q p|) (microscopicExhaustionRect m) volume)
    (hlim : ∀ m,Tendsto (fun n=>∫ p in microscopicExhaustionRect m,|q n p-Q p|) atTop (𝓝 0))
    {C : ℝ} (hW : ∀ m,∀ᶠ n in atTop,
      IntegrableOn (fun p=>microscopicWeight p.2*|q n p|) (microscopicExhaustionRect m) volume ∧
      (∫ p in microscopicExhaustionRect m,microscopicWeight p.2*|q n p|)≤C) :
    IntegrableOn (fun p:OrbitPlane=>microscopicWeight p.2*|Q p|) (Icc (0:ℝ) 2 ×ˢ univ) volume := by
  let F := fun p:OrbitPlane=>microscopicWeight p.2*|Q p|
  have hF : Measurable F := (microscopicWeight_continuous.measurable.comp measurable_snd).mul (continuous_abs.measurable.comp hQ)
  have hn (p : OrbitPlane) : 0≤F p := mul_nonneg (microscopicWeight_pos _).le (abs_nonneg _)
  have iF (m : ℕ) : IntegrableOn F (microscopicExhaustionRect m) volume := by
    apply (hQloc m).abs.mono' hF.aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (hn p)]
    exact mul_le_of_le_one_left (abs_nonneg _) (microscopicWeight_le_one' _)
  have BF (m : ℕ) : (∫ p in microscopicExhaustionRect m,F p)≤C := by
    have E : ∀ᶠ n in atTop,(∫ p in microscopicExhaustionRect m,F p)≤C+
        ∫ p in microscopicExhaustionRect m,|q n p-Q p| := by
      filter_upwards [hDiff m,hW m] with n hd hw
      have H (p : OrbitPlane) : F p≤microscopicWeight p.2*|q n p|+|q n p-Q p| := by
        have ht := abs_add_le (q n p) (Q p-q n p)
        rw [show q n p+(Q p-q n p)=Q p by ring,abs_sub_comm] at ht
        have A := mul_le_mul_of_nonneg_left ht (microscopicWeight_pos p.2).le
        have B := mul_le_of_le_one_left (abs_nonneg (q n p-Q p)) (microscopicWeight_le_one' p.2)
        unfold F
        nlinarith
      apply (integral_mono (iF m) (hw.1.add hd) H).trans
      change (∫ p in microscopicExhaustionRect m,microscopicWeight p.2*|q n p|+|q n p-Q p|)≤_
      rw [integral_add hw.1 hd]
      exact add_le_add hw.2 le_rfl
    have h := (tendsto_const_nhds (x:=C)).add (hlim m)
    simp only [add_zero] at h
    exact ge_of_tendsto h E
  let W := fun p=>ENNReal.ofReal (F p)
  have hWmeas : Measurable W := ENNReal.measurable_ofReal.comp hF
  let R := Icc (0:ℝ) 2 ×ˢ (univ:Set ℝ)
  let ψ := fun m:ℕ=>(microscopicExhaustionRect m).indicator W
  have hψm (m : ℕ) : Measurable (ψ m) := hWmeas.indicator (microscopicExhaustion_meas m)
  have hψ : Monotone ψ := by
    intro m n h p
    unfold ψ
    by_cases hm:p∈microscopicExhaustionRect m
    · rw [indicator_of_mem hm,indicator_of_mem (microscopicExhaustion_mono h hm)]
    · rw [indicator_of_notMem hm]
      exact bot_le
  have Ei : (⨆ m,ψ m)=R.indicator W := by
    funext p
    rw [iSup_apply]
    by_cases hp:p∈R
    · obtain ⟨m,hm⟩ : ∃ m,p∈microscopicExhaustionRect m := by
        apply mem_iUnion.mp
        rwa [microscopicExhaustion_union]
      rw [indicator_of_mem hp]
      apply le_antisymm
      · apply iSup_le
        intro n
        exact indicator_le_self' (fun _ _=>bot_le) _
      · rw [←indicator_of_mem hm (f:=W)]
        exact le_iSup (fun n=>ψ n p) m
    · rw [indicator_of_notMem hp]
      apply le_antisymm
      · apply iSup_le
        intro n
        rw [show ψ n p=0 by
          apply indicator_of_notMem
          intro H
          apply hp
          exact ⟨H.1,mem_univ _⟩]
      · exact bot_le
  have hWint (m : ℕ) : (∫⁻ p in microscopicExhaustionRect m,W p)≤ENNReal.ofReal C := by
    rw [←ofReal_integral_eq_lintegral_ofReal (iF m) (Eventually.of_forall hn)]
    exact ENNReal.ofReal_le_ofReal (BF m)
  have hFin : (∫⁻ p in R,W p)≤ENNReal.ofReal C := by
    rw [←lintegral_indicator (measurableSet_Icc.prod MeasurableSet.univ),←Ei]
    simp_rw [iSup_apply]
    rw [lintegral_iSup hψm hψ]
    exact iSup_le fun m=>by
      rw [show ψ m=(microscopicExhaustionRect m).indicator W from rfl,lintegral_indicator (microscopicExhaustion_meas m)]
      exact hWint m
  change IntegrableOn F R volume
  refine ⟨hF.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have e : (fun p=>ENNReal.ofReal ‖F p‖)=W := by
    funext p
    rw [Real.norm_eq_abs,abs_of_nonneg (hn p)]
  rw [e]
  exact hFin.trans_lt ENNReal.ofReal_lt_top

end TruthMines.Results.KerrDeSitterUniqueness
