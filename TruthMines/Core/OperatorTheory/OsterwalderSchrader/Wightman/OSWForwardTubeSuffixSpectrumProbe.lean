import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeFrequencySliceProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeActualSuffixSliceProbe

noncomputable section
open Set Complex MeasureTheory Filter
open scoped Topology SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWActualTemporalBoundary OSWPointJetsComplex OSWPhysicalFlatVolume OSWForwardTubeBoundarySupport
open OSWForwardTubeFrequencySlice OSWForwardTubeSuffixDirection OSWForwardTubeActualSuffixSlice OSWForwardTubeWavePacket

namespace OSWForwardTubeSuffixSpectrum

def suffixAxis {k : ℕ} (j : Fin k) : Flat (k+1) :=
  let d := flat (k+1) (suffixTime j)
  ‖d‖⁻¹ • d

theorem suffixAxis_norm {k : ℕ} (j : Fin k) : ‖suffixAxis j‖=1 := by
  let d := flat (k+1) (suffixTime j)
  have hd : d≠0 := by
    intro h
    apply suffixTime_nonzero j
    exact (flat (k+1)).injective (h.trans (map_zero _).symm)
  change ‖‖d‖⁻¹ • d‖=1
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg d)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]

private theorem compact_negative_margin {C : Set ℝ} (hC : IsCompact C)
    (hneg : ∀ s∈C,s<0) : ∃ δ : ℝ, 0<δ ∧ C⊆Iic (-δ) := by
  by_cases hne : C.Nonempty
  · obtain ⟨s,hs,hmax⟩ := hC.exists_isMaxOn hne (f:=id) continuous_id.continuousOn
    refine ⟨-s,neg_pos.mpr (hneg s hs),fun t ht=>?_⟩
    simpa using hmax ht
  · exact ⟨1,zero_lt_one,fun t ht=>(hne ⟨t,ht⟩).elim⟩

theorem flatRegulator_pair_integrable {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    (k : ℕ) (e : Fin k→ℝ) (he : e∈positiveRealCutoffs k) (q : 𝓢(Flat (k+1),ℂ)) :
    Integrable (fun p : Flat (k+1)=>flatRegulator K k e p*q p) := by
  let b := (flat (k+1))
  let q₀ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ b q
  have hInt := absolute_regulator_pair_integrable K e he q₀
  apply ((flat_preserves_actual_volume (k+1)).integrable_comp_emb
    b.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mp
  have H (x : Tuples (k+1)) :
      K.eval k (fun i=>(e i:ℂ)-I*timeGaps x i) (spaceGaps x)*q₀ x =
          (flatRegulator K k e (b x)*q (b x)) := by
    simp only [q₀,SchwartzMap.compCLMOfContinuousLinearEquiv_apply,Function.comp_apply,flatRegulator,b,
      ContinuousLinearEquiv.symm_apply_apply]
  exact hInt.congr (Eventually.of_forall H)

/-- The actual independent temporal regulator has nonnegative temporal
*sum of later momenta* at every cut, on arbitrary joint Schwartz tests.
This is the spectral statement needed for the full forward tube, not a
separate scalar one-point continuation. -/
theorem suffix_temporal_halfspace_support {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (hW : IsAbsoluteWickBoundary K W) {k : ℕ} (j : Fin k) :
    Distribution.dsupport (fun q : 𝓢(Flat (k+1),ℂ)=>flatBoundary W k (𝓕 q)) ⊆
      {p | 0 ≤ inner ℝ (suffixAxis j) p} := by
  let d := flat (k+1) (suffixTime j)
  let r := ‖d‖
  let v := suffixAxis j
  have hd : d≠0 := by
    intro h
    apply suffixTime_nonzero j
    exact (flat (k+1)).injective (h.trans (map_zero _).symm)
  have hr : 0<r := norm_pos_iff.mpr hd
  have hS : IsClosed {p : Flat (k+1) | 0 ≤ inner ℝ v p} :=
    isClosed_le continuous_const (continuous_const.inner continuous_id)
  apply flat_Wick_fourier_support hW k hS
  intro q hqC hq e he
  let C := (fun p : Flat (k+1)=>inner ℝ v p) '' tsupport (q:Flat (k+1)→ℂ)
  have hC : IsCompact C := hqC.image (continuous_const.inner continuous_id)
  have hneg (s : ℝ) (hs : s∈C) : s<0 := by
    obtain ⟨p,hp,rfl⟩ := hs
    exact not_le.mp (hq hp)
  obtain ⟨δ,hδ,hδC⟩ := compact_negative_margin hC hneg
  simp_rw [mul_comm (flatRegulator K k e _) ((𝓕 q) _)]
  have hI : Integrable (fun x : Flat (k+1)=>(𝓕 q) x*flatRegulator K k e x) :=
    (flatRegulator_pair_integrable K k e he (𝓕 q)).congr
      (Eventually.of_forall fun x=>mul_comm _ _)
  apply compact_axis_frequency_vanish v (suffixAxis_norm j) hC q
    (fun p hp=>⟨p,hp,rfl⟩) (flatRegulator K k e)
    hI
  intro x g hg hgs
  let Y := (flat (k+1)).symm (x:Flat (k+1))
  obtain ⟨J,A,s,hA,hJ,hP,hTrace⟩ := suffixTime_has_halfplane K j Y e he hr
  have hPath (t : ℝ) : (flat (k+1)).symm (t • v+(x:Flat (k+1))) =
      Y+(t/r) • suffixTime j := by
    change (flat (k+1)).symm (t • (r⁻¹ • d)+(x:Flat (k+1))) = _
    rw [map_add,map_smul,map_smul,show (flat (k+1)).symm d=suffixTime j by simp [d],
      ←mul_smul,div_eq_mul_inv]
    exact add_comm _ _
  have hEq (t : ℝ) : flatRegulator K k e (t • v+(x:Flat (k+1))) =
    J (((r*e j:ℝ):ℂ)-I*(t:ℂ)) := by
    unfold flatRegulator
    rw [hPath,hTrace]
  simp_rw [hEq]
  exact polynomial_right_halfplane_negative_pairing J hJ (mul_pos hr (he j)) hA hδ s hP g hg
    (hgs.trans hδC)

#print axioms suffixAxis_norm
#print axioms suffix_temporal_halfspace_support
end OSWForwardTubeSuffixSpectrum
