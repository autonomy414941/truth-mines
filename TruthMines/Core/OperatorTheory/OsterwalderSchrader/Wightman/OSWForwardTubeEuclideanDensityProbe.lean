import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeEuclideanChartProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualNativeVacuum
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open Set Filter MeasureTheory Complex Function
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointJetsComplex OSWActualTemporalBoundary BorchersSchwartzProbe
open OSWForwardTubeCorrectedEndpoint OSWForwardTubeEuclideanDirections OSWForwardTubeEuclideanChart
open OSWChronologicalLocalization

namespace OSWForwardTubeEuclideanDensity

variable {k : ℕ}

private theorem continuous_timeGaps (k : ℕ) : Continuous (timeGaps (k:=k)) := by
  apply continuous_pi
  intro i
  let z : Euclidean4→L[ℝ]ℝ := PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 4=>ℝ) 0
  have hc (j : Fin (k+1)) : Continuous (fun X : Tuples (k+1)=>X j 0) :=
    z.continuous.comp (continuous_apply j)
  exact Complex.continuous_ofReal.comp ((hc i.succ).sub (hc i.castSucc))

private theorem continuous_spaceGaps (k : ℕ) : Continuous (spaceGaps (k:=k)) := by
  apply continuous_pi
  intro i
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3=>ℝ)).symm.continuous.comp
  apply continuous_pi
  intro j
  let z : Euclidean4→L[ℝ]ℝ := PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 4=>ℝ) j.succ
  have hc (l : Fin (k+1)) : Continuous (fun X : Tuples (k+1)=>X l j.succ) :=
    z.continuous.comp (continuous_apply l)
  exact (hc i.succ).sub (hc i.castSucc)

theorem chartKernel_continuousOn {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W) (c : OrderedEuclideanChart (k+1)) :
    ContinuousOn (chartKernel W c) c.domain := by
  apply (((K.joint_cont k).comp
    (((continuous_timeGaps k).prodMk (continuous_spaceGaps k)).comp c.map.continuous).continuousOn
    (fun X hX=>?_)).congr fun X hX=>?_)
  · refine ⟨fun i=>?_,mem_univ _⟩
    have hx : StrictMono (fun j=>c.map X j 0) := hX
    change 0<(timeGaps (c.map X) i).re
    simpa only [timeGaps,ofReal_re] using sub_pos.mpr (hx (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
  · exact canonicalFullKernel_centeredWick hW hInv (c.map X) hX

/-- The rotated, permuted Euclidean charts are compatible at
every point of their intersection; equality as distributions
alone is upgraded using the actual continuous representatives. -/
theorem chartKernels_agree {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (h : CorrectedScalarOSAxioms F) (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W)
    (c d : OrderedEuclideanChart (k+1)) :
    EqOn (chartKernel W c) (chartKernel W d) (c.domain∩d.domain) := by
  let U := c.domain∩d.domain
  let g := chartKernel W c
  let f := chartKernel W d
  have hU : IsOpen U := c.domain_open.inter d.domain_open
  have hg : ContinuousOn g U := (chartKernel_continuousOn hW hInv c).mono inter_subset_left
  have hf : ContinuousOn f U := (chartKernel_continuousOn hW hInv d).mono inter_subset_right
  have loc : LocallyIntegrableOn (fun x=>g x-f x) U (volume:Measure (Tuples (k+1))) :=
    (hg.sub hf).locallyIntegrableOn hU.measurableSet
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero loc
    (fun q hq hc hs=>by
      let r : Tuples (k+1)→ℂ := Complex.ofRealCLM ∘ q
      have hC : HasCompactSupport r := hc.comp_left rfl
      have hr : tsupport r⊆U := (tsupport_comp_subset rfl q).trans hs
      have hd : ContDiff ℝ ∞ r := Complex.ofRealCLM.contDiff.comp hq
      let a : Test (k+1) := hC.toSchwartzMap hd
      obtain ⟨hig,eg⟩ := chartKernel_testing h hW hInv c a (hr.trans inter_subset_left)
      obtain ⟨hif,ef⟩ := chartKernel_testing h hW hInv d a (hr.trans inter_subset_right)
      have e : (fun x=>q x • (g x-f x))=(fun x=>g x*r x-f x*r x) := by
        funext x
        change r x*(g x-f x)=_
        ring
      have hiG : Integrable (fun x=>g x*r x) := hig
      have hiF : Integrable (fun x=>f x*r x) := hif
      have eg' : F (k+1) (fun _=>PUnit.unit) a=∫ x,g x*r x := eg
      have ef' : F (k+1) (fun _=>PUnit.unit) a=∫ x,f x*r x := ef
      rw [e,integral_sub hiG hiF,←eg',←ef',sub_self])
  apply Measure.eqOn_open_of_ae_eq (μ:=(volume:Measure (Tuples (k+1)))) _ hU hg hf
  apply (ae_restrict_iff' hU.measurableSet).mpr
  filter_upwards [hae] with X hX hXU
  exact sub_eq_zero.mp (hX hXU)

def nonCollision (n : ℕ) : Set (Tuples n) := {X | Function.Injective X}

theorem nonCollision_open (n : ℕ) : IsOpen (nonCollision n) := by
  rw [show nonCollision n=⋂ i : Fin n,⋂ j : Fin n,{X | i≠j→X i≠X j} by
    ext X
    simp only [nonCollision,mem_setOf_eq,mem_iInter]
    constructor
    · exact fun h i j hij he=>hij (h he)
    · exact fun h i j he=>by by_contra hn; exact h i j hn he]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases hij : i≠j
  · have hi : Continuous (fun X : Tuples n=>X i) := continuous_apply i
    have hj : Continuous (fun X : Tuples n=>X j) := continuous_apply j
    rw [show {X : Tuples n | i≠j→X i≠X j}=({X : Tuples n | X i=X j})ᶜ by
      ext X; simp [hij]]
    exact (isClosed_eq hi hj).isOpen_compl
  · simpa only [hij,false_implies,Set.setOf_true] using (isOpen_univ : IsOpen (univ : Set (Tuples n)))

theorem exists_chart_of_nonCollision {n : ℕ} {X : Tuples n} (hX : X∈nonCollision n) :
    ∃ c : OrderedEuclideanChart n,X∈c.domain := by
  obtain ⟨_,_,h⟩ := exists_uniform_ordered_rotation n
  obtain ⟨R,p,hR,hP,_⟩ := h X hX
  exact ⟨⟨R,hR,p⟩,by simpa [OrderedEuclideanChart.domain] using hP⟩

/-- The Euclidean value away from collisions is fixed by a rotated
and ordered chart of the same holomorphic forward kernel. The
choices do not change the value. -/
def wickEuclideanDensity (W : ScalarFamily) (X : Tuples (k+1)) : ℂ := by
  classical
  exact if hX : X∈nonCollision (k+1) then chartKernel W (exists_chart_of_nonCollision hX).choose X else 0

theorem wickEuclideanDensity_chart {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (h : CorrectedScalarOSAxioms F) (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W)
    (c : OrderedEuclideanChart (k+1)) {X : Tuples (k+1)} (hX : X∈c.domain) :
    wickEuclideanDensity W X=chartKernel W c X := by
  classical
  have hN : X∈nonCollision (k+1) := c.injective_on_domain hX
  rw [wickEuclideanDensity,dite_eq_left hN]
  exact chartKernels_agree h hW hInv _ c ⟨(exists_chart_of_nonCollision hN).choose_spec,hX⟩

theorem wickEuclideanDensity_continuousOn {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (h : CorrectedScalarOSAxioms F) (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W) :
    ContinuousOn (wickEuclideanDensity (k:=k) W) (nonCollision (k+1)) := by
  intro X hX
  obtain ⟨c,hc⟩ := exists_chart_of_nonCollision hX
  have hV : ∀ᶠ Y in 𝓝 X, Y∈c.domain := c.domain_open.mem_nhds hc
  exact (((chartKernel_continuousOn hW hInv c).continuousAt (c.domain_open.mem_nhds hc)).congr_of_eventuallyEq
    (hV.mono fun Y hY=>wickEuclideanDensity_chart h hW hInv c hY)).continuousWithinAt

/-- The same forward-tube kernel recovers every compact Euclidean
test supported off the collision diagonals. -/
theorem wickEuclideanDensity_compact_testing {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (h : CorrectedScalarOSAxioms F) (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W)
    (q : Test (k+1)) (hq : HasCompactSupport (q:Tuples (k+1)→ℂ))
    (hS : tsupport (q:Tuples (k+1)→ℂ)⊆nonCollision (k+1)) :
    Integrable (fun X=>wickEuclideanDensity W X*q X) ∧
      F (k+1) (fun _=>PUnit.unit) q=∫ X,wickEuclideanDensity W X*q X := by
  apply tested_density_on_compact_support (μ:=volume) (T:=F (k+1) (fun _=>PUnit.unit)) (K:=wickEuclideanDensity W) q hq hS
  intro X hX
  obtain ⟨c,hc⟩ := exists_chart_of_nonCollision hX
  refine ⟨c.domain,c.domain_open,hc,fun r hr=>?_⟩
  have e : (fun X=>wickEuclideanDensity W X*r X)=(fun X=>chartKernel W c X*r X) := by
    funext X
    by_cases hx : X∈tsupport (r:Tuples (k+1)→ℂ)
    · rw [wickEuclideanDensity_chart h hW hInv c (hr hx)]
    · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,mul_zero]
  rw [e]
  exact chartKernel_testing h hW hInv c r hr

#print axioms chartKernels_agree
#print axioms wickEuclideanDensity_compact_testing
end OSWForwardTubeEuclideanDensity
