/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicOverlapIntegralComparison

/-!
# Finite overlap comparison of nonnegative integrals

The chart-wise overlap estimate is summed using genuine Jacobian
change of variables. The overlap need not cover the entire target
chart; nonnegativity suffices to enlarge its image to the actual
target support. The finite bound applies without assuming any
integral is finite.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Finset MeasureTheory
open scoped ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

theorem finite_overlap_lintegral {ι E:Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ:Measure E) [Measure.IsAddHaarMeasure μ] (K:ι→Set E) (O:ι→ι→Set E)
    (F:ι→ι→E→E) (F':ι→ι→E→E→L[ℝ]E) (G H:ι→E→ℝ≥0∞)
    (hK:∀ i,MeasurableSet (K i)) (hO:∀ i j,MeasurableSet (O i j))
    (hF:∀ i j,∀ x∈O i j,HasFDerivWithinAt (F i j) (F' i j x) (O i j) x)
    (hinj:∀ i j,InjOn (F i j) (O i j)) (hmap:∀ i j,MapsTo (F i j) (O i j) (K j))
    (r:ι→ι→ℝ) (hr:∀ i j,0<r i j) (hdet:∀ i j,∀ x∈O i j,r i j≤|(F' i j x).det|)
    (c d:ℝ≥0∞) (hc:c≠∞) (hd:∀ i j,(ENNReal.ofReal (r i j))⁻¹≤d)
    (hmeas:∀ i j,Measurable ((O i j).indicator (H j∘F i j)))
    (hpoint:∀ i,∀ x∈K i,G i x≤c*(∑ j:ι,(O i j).indicator (H j∘F i j) x)):
    (∑ i:ι,∫⁻ x in K i,G i x ∂μ)≤
      ((Fintype.card ι:ℝ≥0∞)*c*d)*(∑ i:ι,∫⁻ x in K i,H i x ∂μ) :=by
  classical
  have hi(i:ι):(∫⁻ x in K i,G i x ∂μ)≤c*d*(∑ j:ι,∫⁻ x in K j,H j x ∂μ):=by
    rw [←lintegral_indicator (hK i)]
    have hmono:(K i).indicator (G i)≤fun x=>c*(∑ j:ι,(O i j).indicator (H j∘F i j) x):=by
      intro x
      by_cases hx:x∈K i
      · exact Set.indicator_of_mem hx (G i) ▸ hpoint i x hx
      · rw [Set.indicator_of_notMem hx];exact bot_le
    calc
      _≤∫⁻ x,c*(∑ j:ι,(O i j).indicator (H j∘F i j) x) ∂μ:=lintegral_mono hmono
      _=c*(∑ j:ι,∫⁻ x in O i j,H j (F i j x) ∂μ):=by
        rw [lintegral_const_mul' c _ hc,lintegral_finsetSum _ (fun j _=>hmeas i j)]
        congr 1
        exact Finset.sum_congr rfl fun j _=>lintegral_indicator (hO i j) _
      _≤c*(∑ j:ι,d*(∫⁻ x in K j,H j x ∂μ)):=by
        gcongr with j hj
        calc
          _≤(ENNReal.ofReal (r i j))⁻¹*(∫⁻ x in F i j '' O i j,H j x ∂μ):=
            lintegral_overlap_le μ (hO i j) (hF i j) (hinj i j) (hr i j) (hdet i j) (H j)
          _≤d*(∫⁻ x in K j,H j x ∂μ):=
            mul_le_mul' (hd i j) (lintegral_mono_set (hmap i j).image_subset)
      _=_:=by rw [←Finset.mul_sum,mul_assoc]
  calc
    _≤∑ i:ι,c*d*(∑ j:ι,∫⁻ x in K j,H j x ∂μ):=Finset.sum_le_sum fun i _=>hi i
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];rw [←mul_assoc,←mul_assoc]

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
