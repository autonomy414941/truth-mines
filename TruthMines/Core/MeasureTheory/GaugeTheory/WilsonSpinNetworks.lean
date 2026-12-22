module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraphSpinNetworks
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPhysicalTransfer

/-!
# Spin networks in the original Wilson physical space

Specialize the finite-graph tensor-word result to the existing special
unitary group, spatial link configurations, product Haar, and Gauss
projection. No new Wilson space or Haar measure is introduced.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal BigOperators InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

noncomputable section

section WilsonSlice

open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer

/-- Restriction of the actual unitary matrix representation to the
canonical special unitary gauge group. -/
def sunUnitaryInclusion (N : ℕ) : SUN N →* Matrix.unitaryGroup (Fin N) ℂ where
  toFun g := ⟨g.1, (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_sunUnitaryInclusion (N : ℕ) : Continuous (sunUnitaryInclusion N) :=
  continuous_subtype_val.subtype_mk _

theorem injective_sunUnitaryInclusion (N : ℕ) : Function.Injective (sunUnitaryInclusion N) :=
  fun _ _ h => Subtype.ext (congrArg (fun g : Matrix.unitaryGroup (Fin N) ℂ => g.1) h)

variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}

/-- The spin networks have dense linear span in the existing physical
Wilson space, with the same Haar measure and Gauss projection. -/
theorem dense_span_WilsonSpinNetworks :
    Dense (Submodule.span ℂ {f : gaugeFixed (S := S) (N := N) |
      ∃ (n : ℕ) (w : Fin n → CoefficientLetter (SliceLink S) (Fin N)),
        f.1 = gaussProjection (sliceToLp (linkCoefficientWord (sunUnitaryInclusion N)
          (continuous_sunUnitaryInclusion N) w))} :
      Set (gaugeFixed (S := S) (N := N))) := by
  let μ := sunHaar N
  let s := sliceGraphSource (S := S)
  let t := sliceGraphTarget (S := S)
  let P := graphGaugeFixed μ s t
  let R := sunUnitaryInclusion N
  have hR := continuous_sunUnitaryInclusion N
  have hP : P = gaugeFixed (S := S) (N := N) := graphGaugeFixed_eq_WilsonGaugeFixed
  have hA : P.starProjection = gaussProjection (S := S) (N := N) :=
    graphProjection_eq_WilsonGaussProjection
  have hV {n : ℕ} (w : Fin n → CoefficientLetter (SliceLink S) (Fin N)) :
      (graphSpinNetworkVector μ R hR s t w : GraphLinkL2 μ) =
        gaussProjection (sliceToLp (linkCoefficientWord R hR w)) := by
    change P.starProjection (graphToL2 μ (linkCoefficientWord R hR w)) = _
    exact DFunLike.congr_fun hA (graphToL2 μ (linkCoefficientWord R hR w))
  have h := dense_span_graphSpinNetworks μ R hR (injective_sunUnitaryInclusion N) s t
  rw [← hP]
  convert h using 3
  ext f
  constructor
  · rintro ⟨n,w,hw⟩
    refine ⟨n,w, Subtype.ext ?_⟩
    exact hw.trans (hV w).symm
  · rintro ⟨n,w,rfl⟩
    exact ⟨n,w, hV w⟩

end WilsonSlice

end
end TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
