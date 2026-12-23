import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualFullR0_R5Probe

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open OSWActualRealRotation OSWAbsoluteNormalization OSWPointJetsComplex OSWPhysicalChartGlue
open OSWActualTemporalBoundary BorchersSchwartzProbe

namespace BorchersSchwartzProbe

/-- Uniqueness of the actual holomorphic time tube from its original
real Schwinger trace, before any Minkowski boundary is taken. -/
theorem actual_Wick_real_trace_tube_unique {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (K L : TemperedSchwingerTimeTube F)
    (hK : ∀ k x,DifferentiableOn ℂ (fun z=>K.eval k z x) (positiveProductTube k))
    (hL : ∀ k x,DifferentiableOn ℂ (fun z=>L.eval k z x) (positiveProductTube k))
    (hKr : ∀ k x t,(∀ i,0 < t i) → K.eval k (realPoint t) x=actualRealSchwinger h.analyticInput t x)
    (hLr : ∀ k x t,(∀ i,0 < t i) → L.eval k (realPoint t) x=actualRealSchwinger h.analyticInput t x) :
    ∀ k z,z∈positiveProductTube k → ∀ x,K.eval k z x=L.eval k z x := by
  intro k z hz x
  have hIndex : positiveProductTube k=⋂ i : Fin k,{z : Fin k→ℂ | 0 < (z i).re} := by
    ext z
    simp [positiveProductTube]
  have ht : IsOpen (positiveProductTube k) := hIndex ▸ isOpen_iInter_of_finite (fun i=>
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply i)))
  apply eq_of_real_along_physical_vertical ht (hK k x) (hL k x)
  · intro t ht
    have hp : ∀ i,0 < t i := by intro i; simpa [realPoint] using ht i
    rw [hKr k x t hp,hLr k x t hp]
  · intro t ht i
    simpa [physicalVertical,Complex.mul_re,Complex.mul_im] using hz i

/-- The original real Schwinger trace and normalized vacuum determine the
entire Wightman family, including the independent physical joint boundary. -/
theorem actual_Wick_boundary_unique {F W V : ScalarFamily} {K L : TemperedSchwingerTimeTube F}
    (hK : IsAbsoluteWickBoundary K W) (hL : IsAbsoluteWickBoundary L V)
    (hW : PositiveWightman W) (hV : PositiveWightman V)
    (hEq : ∀ k z,z∈positiveProductTube k → ∀ x,K.eval k z x=L.eval k z x) : W=V := by
  funext n l
  have e : l=(fun _=>PUnit.unit) := Subsingleton.elim l _
  subst l
  ext f
  cases n with
  | zero => rw [hW.normalized,hV.normalized]
  | succ k =>
    haveI : (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)).NeBot := ambient_positiveCutoffs_neBot k
    apply tendsto_nhds_unique (hK k f)
    refine (hL k f).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    apply integral_congr_ae
    refine Eventually.of_forall fun x=>?_
    let z := fun i=>((e i:ℝ):ℂ)-I*timeGaps x i
    have hz : z∈positiveProductTube k := by
      intro i
      simpa [z,timeGaps,Complex.sub_re,Complex.mul_re] using (show 0 < e i from he i)
    change L.eval k z (spaceGaps x)*f x=K.eval k z (spaceGaps x)*f x
    rw [hEq k z hz]

#print axioms actual_Wick_real_trace_tube_unique
#print axioms actual_Wick_boundary_unique
end BorchersSchwartzProbe
