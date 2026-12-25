/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.LargeDeviationEnergy
public import Mathlib.Probability.Moments.Variance

/-! # Weak law of large numbers for the actual empirical spectrum of independent circle samples. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Topology ENNReal BigOperators ProbabilityTheory
open Set Filter MeasureTheory Finset ProbabilityTheory
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
open UnitaryWeylIntegration

def empiricalProb {N : ℕ} [NeZero N] (z : FullTorus N) : ProbabilityMeasure (UN 1) :=
  ⟨circleEmpirical z, inferInstance⟩

theorem continuous_empiricalProb {N : ℕ} [NeZero N] :
    Continuous (empiricalProb (N:=N)) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.2
  intro f
  change Continuous (fun z : FullTorus N => ∫ u,f u ∂circleEmpirical z)
  simp_rw [circleEmpirical_integral]
  exact continuous_const.mul (continuous_finsetSum _ (fun i _ =>
    f.continuous.comp (continuous_apply i)))

private def empiricalTest {N : ℕ} (f : C(UN 1,ℝ)) (z : FullTorus N) : ℝ :=
  (N:ℝ)⁻¹*∑ i,f (z i)

private theorem empiricalTest_mean (ν : ProbabilityMeasure (UN 1)) (f : C(UN 1,ℝ))
    (N : ℕ) [NeZero N] :
    (∫ z, empiricalTest (N:=N) f z ∂circleProduct ν.toMeasure N)=∫ u,f u ∂ν.toMeasure := by
  unfold empiricalTest
  rw [integral_const_mul,circleProduct_fieldIntegral ν.toMeasure f.continuous N]
  rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast NeZero.ne N),one_mul]

private theorem empiricalTest_variance (ν : ProbabilityMeasure (UN 1)) (f : C(UN 1,ℝ))
    (N : ℕ) [NeZero N] :
    Var[empiricalTest (N:=N) f;circleProduct ν.toMeasure N] =
      (N:ℝ)⁻¹*Var[(f : UN 1→ℝ);ν.toMeasure] := by
  unfold empiricalTest
  rw [variance_const_mul]
  have h : Var[fun z : FullTorus N => ∑ i,f (z i);circleProduct ν.toMeasure N] =
      ∑ _ : Fin N, Var[(f : UN 1→ℝ);ν.toMeasure] := by
    unfold circleProduct
    have hh := variance_sum_pi (μ:=fun _ : Fin N => ν.toMeasure) (X:=fun _ => (f : UN 1→ℝ)) (fun _ => f.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    have he : (fun z : FullTorus N => ∑ i, f (z i)) = ∑ i : Fin N, fun z : FullTorus N => f (z i) := by
      funext z
      rw [Finset.sum_apply]
    rw [he]
    exact hh
  rw [h]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  field_simp

theorem empiricalTest_bad_tendsto (ν : ProbabilityMeasure (UN 1)) (f : C(UN 1,ℝ))
    {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n : ℕ => circleProduct ν.toMeasure (n+1)
      {z | ε≤ |(∫ u, f u ∂(empiricalProb z).toMeasure)-(∫ u,f u ∂ν.toMeasure)|})
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal
      (Var[(f : UN 1→ℝ);ν.toMeasure]/ε^2/((n:ℝ)+1))) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (Var[(f : UN 1→ℝ);ν.toMeasure]/ε^2)).comp
      ((tendsto_add_atTop_iff_nat 1).2 tendsto_id)
    have hh := (ENNReal.continuous_ofReal.tendsto _).comp h
    simpa [Function.comp_def] using hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
  intro n
  let N := n+1
  have hf : Continuous (empiricalTest (N:=N) f) :=
    continuous_const.mul (continuous_finsetSum _ (fun i _ => f.continuous.comp (continuous_apply i)))
  have h := meas_ge_le_variance_div_sq
    (μ:=circleProduct ν.toMeasure N)
    (hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hε
  rw [empiricalTest_mean ν f N,empiricalTest_variance ν f N] at h
  have he (z : FullTorus N) : (∫ u,f u ∂(empiricalProb z).toMeasure)=empiricalTest f z :=
    circleEmpirical_integral z f
  simp_rw [← he] at h
  change _≤ENNReal.ofReal ((N:ℝ)⁻¹*Var[(f : UN 1→ℝ);ν.toMeasure]/ε^2) at h
  convert h using 1
  unfold N
  push_cast
  ring

theorem empiricalProb_open_bad_tendsto (ν : ProbabilityMeasure (UN 1))
    {G : Set (ProbabilityMeasure (UN 1))} (hG : IsOpen G) (hν : ν∈G) :
    Tendsto (fun n : ℕ => circleProduct ν.toMeasure (n+1)
      {z | empiricalProb z∉G}) atTop (𝓝 0) := by
  let I := C(UN 1,ℝ) × Set.Ioi (0:ℝ)
  let U : I → Set (ProbabilityMeasure (UN 1)) := fun p =>
    {μ | (p.2:ℝ)< |(∫ u,p.1 u ∂μ.toMeasure)-(∫ u,p.1 u ∂ν.toMeasure)|}
  have hU (p : I) : IsOpen (U p) :=
    isOpen_lt continuous_const ((ProbabilityMeasure.continuous_integral_continuousMap p.1).sub
      continuous_const).abs
  have hcover : Gᶜ⊆⋃ p, U p := by
    intro μ hμ
    have hne : μ≠ν := by
      intro h
      exact hμ (h.symm ▸ hν)
    have hex : ∃ f : BoundedContinuousFunction (UN 1) ℝ,
        (∫ u, f u ∂μ.toMeasure)≠∫ u, f u ∂ν.toMeasure := by
      by_contra! h
      apply hne
      apply ProbabilityMeasure.toMeasure_injective
      exact ext_of_forall_integral_eq_of_IsFiniteMeasure h
    obtain ⟨f,hf⟩ := hex
    let c : C(UN 1,ℝ) := ⟨f,f.continuous⟩
    have hpos : 0< |(∫ u,c u ∂μ.toMeasure)-(∫ u,c u ∂ν.toMeasure)| :=
      abs_pos.mpr (sub_ne_zero.mpr hf)
    let ε : Set.Ioi (0:ℝ) := ⟨|(∫ u,c u ∂μ.toMeasure)-(∫ u,c u ∂ν.toMeasure)|/2,
      by change 0< |(∫ u,c u ∂μ.toMeasure)-(∫ u,c u ∂ν.toMeasure)|/2; linarith⟩
    apply mem_iUnion.mpr
    refine ⟨(c,ε),?_⟩
    change |(∫ u,c u ∂μ.toMeasure)-(∫ u,c u ∂ν.toMeasure)|/2<
      |(∫ u,c u ∂μ.toMeasure)-(∫ u,c u ∂ν.toMeasure)|
    linarith
  obtain ⟨s,hs⟩ := hG.isClosed_compl.isCompact.elim_finite_subcover U hU hcover
  let B := fun (n : ℕ) (p : I) => {z : FullTorus (n+1) |
    (p.2:ℝ)≤ |(∫ u,p.1 u ∂(empiricalProb z).toMeasure)-(∫ u,p.1 u ∂ν.toMeasure)|}
  have hB (p : I) :
      Tendsto (fun n => circleProduct ν.toMeasure (n+1) (B n p)) atTop (𝓝 0) :=
    empiricalTest_bad_tendsto ν p.1 p.2.prop
  have hsum : Tendsto (fun n => ∑ p ∈ s, circleProduct ν.toMeasure (n+1) (B n p)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum s (fun p _ => hB p)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
  intro n
  have hsub : {z : FullTorus (n+1) | empiricalProb z∉G} ⊆ ⋃ p∈s, B n p := by
    intro z hz
    have hh := hs (show empiricalProb z∈Gᶜ from hz)
    rcases mem_iUnion.mp hh with ⟨p,hp⟩
    rcases mem_iUnion.mp hp with ⟨hp,hp'⟩
    exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hp,(show (p.2:ℝ)<_ from hp').le⟩⟩
  exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
