module


public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWTestedLocalTaylorProbe
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualNativeVacuum
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff NNReal ENNReal BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWAbsoluteNormalization OSWTestedLocalTaylor

namespace OSWLocalWickLine
set_option maxHeartbeats 540000

private def affineGap {k : ℕ} (e : ℝ) (d : Fin k→ℝ) (z : ℂ) : Fin k→ℂ :=
  fun i=>(e:ℂ)+z*(d i:ℂ)

private theorem affineGap_hol {k : ℕ} (e : ℝ) (d : Fin k→ℝ) :
    Differentiable ℂ (affineGap e d) := by
  apply differentiable_pi.2
  intro i
  unfold affineGap
  fun_prop

private theorem affineGap_real {k : ℕ} (e : ℝ) (d : Fin k→ℝ) (t : ℝ) :
    affineGap e d t=OSWPhysicalChartGlue.realPoint (fun i=>e+t*d i) := by
  funext i
  simp [affineGap,OSWPhysicalChartGlue.realPoint]

/-- Continue the same local Euclidean Taylor germ along a single
complex time line and identify it with the actual multigap tube at
the physical imaginary point. This does not presume real analyticity
of a Minkowski distribution at its coincident singularities. -/
theorem polarized_line_matches_regulated_value
    {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (K : TemperedSchwingerTimeTube F)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E→ℂ} {p : FormalMultilinearSeries ℝ E ℂ} {c : E} {r : ℝ≥0∞}
    (hG : HasFPowerSeriesOnBall G p c r)
    (a b : E) (δ : ℝ≥0) (hδ : (↑(4*δ):ℝ≥0∞)<r) (ha : ‖a‖≤δ) (hb : ‖b‖≤δ)
    {k : ℕ} (e : ℝ) (he : 0<e) (v : Fin k→ℝ) (y : Fin k→SpatialGap)
    (hReal : ∀ t : ℝ, |t|<2 → (∀ i,0<e+t*v i) →
      G (c+a+t • b)=actualRealSchwinger h.analyticInput (fun i=>e+t*v i) y) :
    lineExtension p a b (-I)=K.eval k (fun i=>(e:ℂ)-I*(v i:ℂ)) y := by
  have hR : (↑(4*δ):ℝ≥0∞)<p.radius := hδ.trans_le hG.r_le
  have hLine := (lineExtension_cont_hol p δ hR).2 a b ha hb
  let d : ℝ := e/(‖v‖+1)
  have hd : 0<d := div_pos he (by positivity)
  let A : Set ℂ := Complex.reCLM ⁻¹' Ioo (-d) d
  let U := Metric.ball (0:ℂ) 2 ∩ A
  have hA : IsOpen A := isOpen_Ioo.preimage Complex.continuous_re
  have hU : IsOpen U := Metric.isOpen_ball.inter hA
  have hUconv : Convex ℝ U :=
    (convex_ball _ _).inter ((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap)
  have hPos (z : ℂ) (hz : z∈U) (i : Fin k) : 0<(affineGap e v z i).re := by
    have hz' : |z.re|<d := abs_lt.2 hz.2
    have hV : |v i|≤‖v‖+1 :=
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i : |v i|≤‖v‖).trans (by linarith)
    have hp := mul_le_mul_of_nonneg_left hV (abs_nonneg z.re)
    rw [←abs_mul] at hp
    have hh := (lt_div_iff₀ (by positivity : 0<‖v‖+1)).mp hz'
    simp only [affineGap,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
    linarith [neg_abs_le (z.re*v i)]
  have hTube : DifferentiableOn ℂ (fun z => K.eval k (affineGap e v z) y) U :=
    (K.time_hol k y).comp (affineGap_hol e v).differentiableOn hPos
  let Q (z : ℂ) := lineExtension p a b z-K.eval k (affineGap e v z) y
  have hQ : AnalyticOnNhd ℂ Q U := ((hLine.mono inter_subset_left).sub hTube).analyticOnNhd hU
  have hZero : (0:ℂ)∈U := by
    refine ⟨Metric.mem_ball_self (by norm_num),?_⟩
    change (0:ℂ).re∈Ioo (-d) d
    simp [hd]
  have hI : (-I)∈U := by
    refine ⟨?_,?_⟩
    · rw [Metric.mem_ball,dist_zero_right,norm_neg,Complex.norm_I]
      norm_num
    · change (-I).re∈Ioo (-d) d
      simp [hd]
  have hout (t : ℝ) (ht : (t:ℂ)∈U) : Q t=0 := by
    have hT : |t|<2 := by
      simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using ht.1
    have hE (i : Fin k) : 0<e+t*v i := by
      simpa only [affineGap_real,OSWPhysicalChartGlue.realPoint,Complex.ofReal_re] using hPos t ht i
    have hAB : ‖a+t • b‖≤(4:ℝ)*(δ:ℝ) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs]
      have htb := mul_le_mul (le_of_lt hT) hb (norm_nonneg _) (by positivity : (0:ℝ)≤2)
      linarith [δ.property]
    have hB : a+t • b∈Metric.eball 0 r := by
      rw [Metric.mem_eball,edist_zero_right]
      exact ((ENNReal.coe_le_coe.2 (show ‖a+t • b‖₊≤4*δ from hAB))).trans_lt hδ
    dsimp [Q]
    rw [lineExtension_eq_real_of_powerSeries hG a b t hB,hReal t hT hE,affineGap_real,hTrace _ _ _ hE,
      sub_self]
  have hTN : Tendsto (Complex.ofReal : ℝ→ℂ) (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) :=
    (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hT : Tendsto (Complex.ofReal : ℝ→ℂ) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hTN,?_⟩
    filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0)] with t ht
    simpa using (show 0<t from ht).ne'
  have hFq : ∃ᶠ z in 𝓝[≠] (0:ℂ),Q z=0 :=
    hT.frequently ((hTN.eventually (hU.mem_nhds hZero)).mono (fun t ht=>hout t ht)).frequently
  have hh := hQ.eqOn_zero_of_preconnected_of_frequently_eq_zero hUconv.isPreconnected hZero hFq hI
  have heI : affineGap e v (-I) = fun i=>(e:ℂ)-I*(v i:ℂ) := by
    funext i
    change (e:ℂ)+(-I)*(v i:ℂ)=(e:ℂ)-I*(v i:ℂ)
    ring
  have hh' : Q (-I)=0 := hh
  dsimp only [Q] at hh'
  rw [heI] at hh'
  exact sub_eq_zero.mp hh'

end OSWLocalWickLine
