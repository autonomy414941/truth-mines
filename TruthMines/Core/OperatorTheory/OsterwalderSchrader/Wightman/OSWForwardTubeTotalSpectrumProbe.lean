import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeSuffixSpectrumProbe

noncomputable section
open Set Complex MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointJetsComplex OSWActualTemporalBoundary OSWForwardTubeBoundarySupport
open OSWForwardTubeFrequencySlice OSWForwardTubeSuffixSpectrum

namespace OSWForwardTubeTotalSpectrum

private def diagonalSlots (k : ℕ) (i : Fin 4) : Tuples (k+1) :=
  fun _ => EuclideanSpace.single i (1:ℝ)

def diagonalRaw (k : ℕ) (i : Fin 4) : Flat (k+1) := flat (k+1) (diagonalSlots k i)

def diagonalAxis (k : ℕ) (i : Fin 4) : Flat (k+1) :=
  ‖diagonalRaw k i‖⁻¹ • diagonalRaw k i

theorem diagonalRaw_nonzero (k : ℕ) (i : Fin 4) : diagonalRaw k i ≠ 0 := by
  intro h
  have he := congrArg (fun p : Flat (k+1)=>p (0,i)) h
  change (EuclideanSpace.single i (1:ℝ)) i=(0:ℝ) at he
  simp [EuclideanSpace.single] at he

theorem diagonalAxis_norm (k : ℕ) (i : Fin 4) : ‖diagonalAxis k i‖=1 := by
  unfold diagonalAxis
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (diagonalRaw_nonzero k i))]

private theorem constant_shift_gaps {k : ℕ} (X : Tuples (k+1)) (z : Euclidean4) :
    timeGaps (X+(fun _=>z))=timeGaps X ∧ spaceGaps (X+(fun _=>z))=spaceGaps X := by
  constructor
  · funext j
    simp only [timeGaps,Pi.add_apply,PiLp.add_apply,add_sub_add_right_eq_sub]
  · funext j
    ext i
    change (X j.succ i.succ+z i.succ)-(X j.castSucc i.succ+z i.succ)=_
    rw [add_sub_add_right_eq_sub]
    rfl

private theorem diagonal_axis_regulator_const {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    (k : ℕ) (e : Fin k→ℝ) (i : Fin 4) (x : Flat (k+1)) (t : ℝ) :
    flatRegulator K k e (t • diagonalAxis k i+x) = flatRegulator K k e x := by
  let Y := (flat (k+1)).symm x
  let a := t*‖diagonalRaw k i‖⁻¹
  let z : Euclidean4 := a • EuclideanSpace.single i (1:ℝ)
  have hPath : (flat (k+1)).symm (t • diagonalAxis k i+x)=Y+(fun _=>z) := by
    unfold diagonalAxis
    rw [map_add, map_smul,map_smul,diagonalRaw,ContinuousLinearEquiv.symm_apply_apply,←mul_smul]
    exact add_comm _ _
  change (let X := (flat (k+1)).symm (t • diagonalAxis k i+x)
          K.eval k (fun l=>(e l:ℂ)-I*timeGaps X l) (spaceGaps X)) =
      K.eval k (fun l=>(e l:ℂ)-I*timeGaps Y l) (spaceGaps Y)
  rw [hPath]
  change K.eval k (fun l=>(e l:ℂ)-I*timeGaps (Y+fun _=>z) l) (spaceGaps (Y+fun _=>z))=_
  rw [(constant_shift_gaps Y z).1,(constant_shift_gaps Y z).2]

private theorem integral_fourier_real_at_zero (g : 𝓢(ℝ,ℂ)) :
    (∫ t : ℝ,(𝓕 g) t)=g 0 := by
  calc
    _ = (𝓕 ((𝓕 g : 𝓢(ℝ,ℂ)):ℝ→ℂ)) 0 := by simp [Real.fourier_eq']
    _ = (𝓕⁻ (𝓕 g)) 0 := by
      rw [SchwartzMap.fourierInv_apply_eq]
      change 𝓕 ((𝓕 g : 𝓢(ℝ,ℂ)):ℝ→ℂ) 0 = (𝓕 (𝓕 g)) (-(0:ℝ))
      rw [neg_zero]
      rfl
    _ = _ := by rw [fourierInv_fourier_eq]

/-- Along the common diagonal translation the physical regulated law
is constant, so the Fourier distribution has zero total momentum in
each coordinate before any boost argument is needed. -/
theorem diagonal_zero_frequency_support {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (hW : IsAbsoluteWickBoundary K W) (k : ℕ) (i : Fin 4) :
    Distribution.dsupport (fun q : 𝓢(Flat (k+1),ℂ)=>flatBoundary W k (𝓕 q)) ⊆
      {p | inner ℝ (diagonalAxis k i) p=0} := by
  let v := diagonalAxis k i
  have hS : IsClosed {p : Flat (k+1) | inner ℝ v p=0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  apply flat_Wick_fourier_support hW k hS
  intro q hqC hq e he
  let C := (fun p : Flat (k+1)=>inner ℝ v p) '' tsupport (q:Flat (k+1)→ℂ)
  have hC : IsCompact C := hqC.image (continuous_const.inner continuous_id)
  have hC₀ : (0:ℝ)∉C := by
    rintro ⟨p,hp,hzero⟩
    exact hq hp hzero
  simp_rw [mul_comm (flatRegulator K k e _) ((𝓕 q) _)]
  have hI : Integrable (fun x : Flat (k+1)=>(𝓕 q) x*flatRegulator K k e x) :=
    (flatRegulator_pair_integrable K k e he (𝓕 q)).congr
      (Eventually.of_forall fun x=>mul_comm _ _)
  apply compact_axis_frequency_vanish v (diagonalAxis_norm k i) hC q
    (fun p hp=>⟨p,hp,rfl⟩) (flatRegulator K k e)
    hI
  intro x g _ hgs
  have h0 : g 0=0 := image_eq_zero_of_notMem_tsupport (fun h=>hC₀ (hgs h))
  simp_rw [show ∀ t : ℝ,flatRegulator K k e (t • v+(x:Flat (k+1)))=flatRegulator K k e x from
    fun t=>diagonal_axis_regulator_const K k e i x t]
  rw [integral_mul_const,integral_fourier_real_at_zero,h0,zero_mul]

#print axioms diagonal_zero_frequency_support
end OSWForwardTubeTotalSpectrum
