import OSWActualRealGrowthCompleteProbe
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Analytic.Linear
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTestFunctions
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerCutCauchy
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerCutFourier
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Nat.Choose.Bounds
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerPhysicalCut
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Module.Span
import Mathlib.MeasureTheory.Integral.Prod
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerOSII
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerIntrinsicWick
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickOperatorHolomorphy
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

noncomputable section

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace Interval

namespace OSWAngularBoundaryGramProbe

variable {I H : Type*} {l : Filter I} [l.NeBot]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If the actual mixed-regulator reflected diagonal converges as both
heights vanish independently, the regulated words converge in the
original Hilbert space in norm. Same-regulator convergence is not enough. -/
theorem has_norm_limit_of_double_gram (v : I → H) (K : ℂ)
    (hK : Tendsto (fun p : I×I => inner ℂ (v p.1) (v p.2)) (l ×ˢ l) (𝓝 K)) :
    ∃ V : H, Tendsto v l (𝓝 V) := by
  apply cauchy_map_iff_exists_tendsto.mp
  apply cauchy_map_iff'.mpr
  rw [Metric.uniformity_basis_dist.tendsto_right_iff]
  intro ε hε
  have hre : Tendsto (fun p : I×I => (inner ℂ (v p.1) (v p.2)).re) (l ×ˢ l) (𝓝 K.re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hK
  have h₁ : Tendsto (fun p : I×I => (inner ℂ (v p.1) (v p.1)).re) (l ×ˢ l) (𝓝 K.re) :=
    hre.comp (tendsto_fst.prodMk tendsto_fst)
  have h₂ : Tendsto (fun p : I×I => (inner ℂ (v p.2) (v p.2)).re) (l ×ˢ l) (𝓝 K.re) :=
    hre.comp (tendsto_snd.prodMk tendsto_snd)
  have hh := ((h₁.sub (tendsto_const_nhds.mul hre)).add h₂ :
    Tendsto _ _ (𝓝 (K.re-2*K.re+K.re)))
  have h0 : Tendsto (fun p : I×I => ‖v p.1-v p.2‖^2) (l ×ˢ l) (𝓝 (0:ℝ)) := by
    rw [show (0:ℝ) = K.re-2*K.re+K.re by ring]
    apply hh.congr'
    apply Filter.Eventually.of_forall
    intro p
    change (inner ℂ (v p.1) (v p.1)).re - 2*(inner ℂ (v p.1) (v p.2)).re +
      (inner ℂ (v p.2) (v p.2)).re = ‖v p.1-v p.2‖^2
    rw [norm_sub_sq (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp only [← RCLike.ofReal_pow]
    rfl
  filter_upwards [h0.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with p hp
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hp


end OSWAngularBoundaryGramProbe

namespace OSWStrongPointTaylor

private def localBox (r : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| < r ∧ |p.2| < r}

private theorem unit_coord_bound {s u r : ℝ} (hs : |s| < r) (hu : u ∈ Icc (0:ℝ) 1) :
    |s*u| < r := by
  rw [abs_mul,abs_of_nonneg hu.1]
  exact ((mul_le_mul_of_nonneg_left hu.2 (abs_nonneg s)).trans_eq (mul_one _)).trans_lt hs

private theorem normalized_unit_integral (f df : ℝ → ℂ) {s : ℝ} (hs : s ≠ 0)
    (hD : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt f (df (s*u)) (s*u))
    (hC : ContinuousOn (fun u => df (s*u)) (Icc (0:ℝ) 1)) :
    (∫ u : ℝ in 0..1, df (s*u)) = s⁻¹ • (f s - f 0) := by
  have hI : IntervalIntegrable (fun u => s • df (s*u)) volume 0 1 :=
    (hC.const_smul (s:ℝ)).intervalIntegrable_of_Icc zero_le_one
  have hD' (u : ℝ) (hu : u ∈ [[(0:ℝ),1]]) :
      HasDerivAt (fun u => f (s*u)) (s • df (s*u)) u := by
    have hu' : u ∈ Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hu
    have hg : HasDerivAt (fun v : ℝ => s*v) s u := by
      simpa only [mul_one,id_eq] using (hasDerivAt_id u).const_mul s
    exact (hD u hu').scomp u hg
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hD' hI
  simp only [mul_zero,mul_one,intervalIntegral.integral_smul] at e
  rw [← e,smul_smul,inv_mul_cancel₀ hs,one_smul]

private theorem unit_average_close (f : ℝ → ℂ) (hC : ContinuousOn f (Icc (0:ℝ) 1))
    (z : ℂ) (ε : ℝ) (h : ∀ u ∈ Icc (0:ℝ) 1, ‖f u-z‖ ≤ ε) :
    ‖(∫ u : ℝ in 0..1, f u) - z‖ ≤ ε := by
  have e : (∫ _u : ℝ in 0..1, z) = z := by simp
  rw [← e, ← intervalIntegral.integral_sub (hC.intervalIntegrable_of_Icc zero_le_one)
    intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => h u ?_)).trans_eq ?_
  · have hh := uIoc_subset_uIcc hu
    rwa [uIcc_of_le zero_le_one] at hh
  · simp

/-- Cancellation of the mixed divided difference is controlled locally by
the actual continuous mixed derivative, with no relation between the two
step sizes. This is the scalar input to the strong point derivative. -/
theorem mixed_difference_limit (K D₁ D₁₂ : ℝ → ℝ → ℂ) {r : ℝ} (hr : 0 < r)
    (hc₁ : ContinuousOn (fun p : ℝ × ℝ => D₁ p.1 p.2) (localBox r))
    (hc₂ : ContinuousOn (fun p : ℝ × ℝ => D₁₂ p.1 p.2) (localBox r))
    (hD₁ : ∀ x y, (x,y) ∈ localBox r → HasDerivAt (fun x => K x y) (D₁ x y) x)
    (hD₂ : ∀ x y, (x,y) ∈ localBox r → HasDerivAt (D₁ x) (D₁₂ x y) y) :
    Tendsto (fun st : ℝ × ℝ => (st.1⁻¹*st.2⁻¹ : ℝ) •
      ((K st.1 st.2-K 0 st.2)-(K st.1 0-K 0 0)))
      (𝓝[≠] (0:ℝ) ×ˢ 𝓝[≠] (0:ℝ)) (𝓝 (D₁₂ 0 0)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have ho : IsOpen (localBox r) := by
    exact (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have h00 : ((0:ℝ),(0:ℝ)) ∈ localBox r := by simp [localBox,hr]
  have het := hc₂.continuousAt (ho.mem_nhds h00)
  obtain ⟨δ,hδ,hδD⟩ := Metric.continuousAt_iff.1 het (ε/2) (by positivity)
  let η := min r δ
  have hη : 0 < η := lt_min hr hδ
  have hBound (s t : ℝ) (hs : |s| < η) (ht : |t| < η) :
      ‖D₁₂ s t-D₁₂ 0 0‖ ≤ ε/2 := by
    have hDist : dist ((s,t):ℝ×ℝ) ((0,0):ℝ×ℝ) < δ := by
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,max_lt_iff]
      exact ⟨hs.trans_le (min_le_right _ _),ht.trans_le (min_le_right _ _)⟩
    simpa only [dist_eq_norm] using (hδD hDist).le
  have hAbs : Tendsto (fun x : ℝ => |x|) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) := by
    simpa only [abs_zero] using (continuous_abs.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have ev₁ : ∀ᶠ p : ℝ × ℝ in 𝓝[≠] (0:ℝ) ×ˢ 𝓝[≠] (0:ℝ), |p.1| < η :=
    tendsto_fst.eventually (hAbs.eventually (gt_mem_nhds hη))
  have ev₂ : ∀ᶠ p : ℝ × ℝ in 𝓝[≠] (0:ℝ) ×ˢ 𝓝[≠] (0:ℝ), |p.2| < η :=
    tendsto_snd.eventually (hAbs.eventually (gt_mem_nhds hη))
  have enz : ∀ᶠ v : ℝ in 𝓝[≠] (0:ℝ), v ≠ 0 := self_mem_nhdsWithin
  filter_upwards [ev₁,ev₂,tendsto_fst.eventually enz,tendsto_snd.eventually enz] with st hs ht hsn htn
  let s := st.1
  let t := st.2
  have hsR : |s| < r := hs.trans_le (min_le_left _ _)
  have htR : |t| < r := ht.trans_le (min_le_left _ _)
  have h00r : |(0:ℝ)| < r := by simpa only [abs_zero] using hr
  let B := Icc (0:ℝ) 1
  have hB (v : ℝ) (hv : v ∈ B) : |s*v| < r := unit_coord_bound hsR hv
  have hBx (x : ℝ) (hx : |x| < r) :
      ContinuousOn (fun v : ℝ => D₁₂ x (t*v)) B := by
    let e : ℝ → ℝ × ℝ := fun v => (x,t*v)
    have he : Continuous e := by dsimp [e]; fun_prop
    have he' : MapsTo e B (localBox r) := fun v hv => ⟨hx,unit_coord_bound htR hv⟩
    exact hc₂.comp he.continuousOn he'
  have avg₂ (u : ℝ) (hu : u ∈ B) :
      (∫ v : ℝ in 0..1, D₁₂ (s*u) (t*v)) = t⁻¹ • (D₁ (s*u) t-D₁ (s*u) 0) :=
    normalized_unit_integral (D₁ (s*u)) (D₁₂ (s*u)) htn
      (fun v hv => hD₂ _ _ ⟨hB u hu,unit_coord_bound htR hv⟩) (hBx _ (hB u hu))
  have hsc (v : ℝ) (hv : |v| < r) : ContinuousOn (fun u : ℝ => D₁ (s*u) v) B := by
    let e : ℝ → ℝ × ℝ := fun u => (s*u,v)
    have he : Continuous e := by dsimp [e]; fun_prop
    have he' : MapsTo e B (localBox r) := fun j hj => ⟨hB j hj,hv⟩
    exact hc₁.comp he.continuousOn he'
  let D (u : ℝ) := t⁻¹ • (D₁ (s*u) t-D₁ (s*u) 0)
  have hd : ContinuousOn D B := ((hsc t htR).sub (hsc 0 h00r)).const_smul (t⁻¹:ℝ)
  have avg₁ (v : ℝ) (hv : |v| < r) :
      (∫ u : ℝ in 0..1, D₁ (s*u) v) = s⁻¹ • (K s v-K 0 v) :=
    normalized_unit_integral (fun u => K u v) (fun u => D₁ u v) hsn
      (fun u hu => hD₁ _ _ ⟨hB u hu,hv⟩) (hsc v hv)
  have hh : (∫ u : ℝ in 0..1, D u) = (s⁻¹*t⁻¹:ℝ) • ((K s t-K 0 t)-(K s 0-K 0 0)) := by
    dsimp only [D]
    rw [intervalIntegral.integral_smul,
      intervalIntegral.integral_sub ((hsc t htR).intervalIntegrable_of_Icc zero_le_one)
        ((hsc 0 h00r).intervalIntegrable_of_Icc zero_le_one),
      avg₁ t htR,avg₁ 0 h00r,← smul_sub,smul_smul,mul_comm]
  have hclose := unit_average_close D hd (D₁₂ 0 0) (ε/2) (fun u hu => by
    change ‖t⁻¹ • (D₁ (s*u) t-D₁ (s*u) 0)-D₁₂ 0 0‖ ≤ _
    rw [← avg₂ u hu]
    exact unit_average_close _ (hBx _ (hB u hu)) _ _
      (fun v hv => hBound (s*u) (t*v) (unit_coord_bound hs hu) (unit_coord_bound ht hv)))
  change dist ((s⁻¹*t⁻¹:ℝ) • ((K s t-K 0 t)-(K s 0-K 0 0))) (D₁₂ 0 0) < ε
  rw [← hh,dist_eq_norm]
  exact hclose.trans_lt (by linarith)

private theorem inner_normalized_difference {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ℝ → H) (s t : ℝ) :
    inner ℂ (s⁻¹ • (v s-v 0)) (t⁻¹ • (v t-v 0)) =
      (s⁻¹*t⁻¹:ℝ) • ((inner ℂ (v s) (v t)-inner ℂ (v 0) (v t)) -
        (inner ℂ (v s) (v 0)-inner ℂ (v 0) (v 0))) := by
  change inner ℂ (((s⁻¹:ℝ):ℂ) • (v s-v 0)) (((t⁻¹:ℝ):ℂ) • (v t-v 0)) = _
  rw [inner_smul_left,inner_smul_right,inner_sub_right,inner_sub_left,inner_sub_left]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.conj_ofReal]
  ring

/-- Positive point states with a genuinely C² mixed Gram kernel have a
strong Hilbert derivative, realized by the independent finite differences. -/
theorem hasDerivAt_of_C2_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : ℝ → H) (D₁ D₁₂ : ℝ → ℝ → ℂ) {r : ℝ} (hr : 0 < r)
    (hc₁ : ContinuousOn (fun p : ℝ × ℝ => D₁ p.1 p.2) (localBox r))
    (hc₂ : ContinuousOn (fun p : ℝ × ℝ => D₁₂ p.1 p.2) (localBox r))
    (hD₁ : ∀ x y, (x,y) ∈ localBox r → HasDerivAt (fun x => inner ℂ (v x) (v y)) (D₁ x y) x)
    (hD₂ : ∀ x y, (x,y) ∈ localBox r → HasDerivAt (D₁ x) (D₁₂ x y) y) :
    ∃ V : H, HasDerivAt v V 0 ∧ inner ℂ V V = D₁₂ 0 0 := by
  let w (t : ℝ) := t⁻¹ • (v t-v 0)
  have hCross : Tendsto (fun p : ℝ × ℝ => inner ℂ (w p.1) (w p.2))
      (𝓝[≠] (0:ℝ) ×ˢ 𝓝[≠] (0:ℝ)) (𝓝 (D₁₂ 0 0)) := by
    simp only [w,inner_normalized_difference]
    exact mixed_difference_limit (fun x y => inner ℂ (v x) (v y)) D₁ D₁₂ hr hc₁ hc₂ hD₁ hD₂
  obtain ⟨V,hV⟩ := OSWAngularBoundaryGramProbe.has_norm_limit_of_double_gram w _ hCross
  refine ⟨V,hasDerivAt_iff_tendsto_slope_zero.mpr (by simpa [w] using hV),?_⟩
  exact tendsto_nhds_unique ((hV.comp tendsto_fst).inner (hV.comp tendsto_snd)) hCross

#print axioms mixed_difference_limit
#print axioms hasDerivAt_of_C2_gram
end OSWStrongPointTaylor


namespace OSWStrongPointTaylor

private theorem localBox_open (r : ℝ) : IsOpen (localBox r) :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)

/-- Direct instantiation for a real analytic Gram germ of the original
point state. The mixed derivative is extracted, not extra input data. -/
theorem hasDerivAt_of_analytic_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : ℝ → H)
    (hv : AnalyticAt ℝ (fun p : ℝ × ℝ => inner ℂ (v p.1) (v p.2)) (0,0)) :
    ∃ V : H, HasDerivAt v V 0 := by
  let K (p : ℝ × ℝ) := inner ℂ (v p.1) (v p.2)
  have he : ∀ᶠ p in 𝓝 (0,0), AnalyticAt ℝ K p := hv.eventually_analyticAt
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.1 he
  have hAn : AnalyticOnNhd ℝ K (localBox r) := by
    intro p hp
    apply hR
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,max_lt_iff]
    exact hp
  have hK : ContDiffOn ℝ 2 K (localBox r) :=
    hAn.contDiffOn (localBox_open r).uniqueDiffOn
  let D₁ (x y : ℝ) := fderiv ℝ K (x,y) (1,0)
  let L (p : ℝ × ℝ) := D₁ p.1 p.2
  let D₁₂ (x y : ℝ) := fderiv ℝ L (x,y) (0,1)
  have h₁ : ContDiffOn ℝ 1 L (localBox r) :=
    (hK.fderiv_of_isOpen (localBox_open r) (by norm_num)).clm_apply contDiffOn_const
  have h₂ : ContDiffOn ℝ 0 (fun p : ℝ × ℝ => D₁₂ p.1 p.2) (localBox r) :=
    (h₁.fderiv_of_isOpen (localBox_open r) (by norm_num)).clm_apply contDiffOn_const
  have hD₁ (x y : ℝ) (hxy : (x,y) ∈ localBox r) :
      HasDerivAt (fun x => inner ℂ (v x) (v y)) (D₁ x y) x := by
    have hf := ((hK.differentiableOn (by norm_num)) (x,y) hxy).differentiableAt
      ((localBox_open r).mem_nhds hxy)
    have hg : HasDerivAt (fun t : ℝ => (t,y)) (1,0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact hf.hasFDerivAt.comp_hasDerivAt x hg
  have hD₂ (x y : ℝ) (hxy : (x,y) ∈ localBox r) :
      HasDerivAt (D₁ x) (D₁₂ x y) y := by
    have hf := ((h₁.differentiableOn (by norm_num)) (x,y) hxy).differentiableAt
      ((localBox_open r).mem_nhds hxy)
    have hg : HasDerivAt (fun t : ℝ => (x,t)) (0,1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact hf.hasFDerivAt.comp_hasDerivAt y hg
  exact (hasDerivAt_of_C2_gram v D₁ D₁₂ hr h₁.continuousOn h₂.continuousOn hD₁ hD₂).imp
    (fun _ h => h.1)

#print axioms hasDerivAt_of_analytic_gram
end OSWStrongPointTaylor



noncomputable section
open Filter Set
open scoped Topology InnerProductSpace
namespace OSWPointJets

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def stateGram (u v : E → H) (p : E × E) : ℂ :=
  inner ℂ (u p.1) (v p.2)

def stateDir (e : E) (v : E → H) (x : E) : H :=
  deriv (fun t : ℝ => v (x+t • e)) 0

def stateJet (v : E → H) : List E → E → H
  | [] => v
  | e :: es => stateDir e (stateJet v es)

def kernelDir (e : E × E) (K : E × E → ℂ) (p : E × E) : ℂ :=
  fderiv ℝ K p e

def kernelJet (K : E × E → ℂ) : List (E × E) → E × E → ℂ
  | [] => K
  | e :: es => kernelDir e (kernelJet K es)

private theorem affine_analytic (x e : E) :
    AnalyticAt ℝ (fun t : ℝ => x+t • e) 0 := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  exact analyticAt_const.add (L.analyticAt (0:ℝ))

/-- The actual sharp state has a strong directional derivative, deduced
from its original analytic Gram germ. -/
theorem hasDerivAt_stateDir {v : E → H} {x : E}
    (h : AnalyticAt ℝ (stateGram v v) (x,x)) (e : E) :
    HasDerivAt (fun t : ℝ => v (x+t • e)) (stateDir e v x) 0 := by
  let f (p : ℝ × ℝ) := (x+p.1 • e,x+p.2 • e)
  have h₁ : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) (0,0) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (0,0)
  have h₂ : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2) (0,0) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (0,0)
  have hf : AnalyticAt ℝ f (0,0) :=
    ((affine_analytic x e).comp_of_eq h₁ rfl).prod
      ((affine_analytic x e).comp_of_eq h₂ rfl)
  have hx : f (0,0) = (x,x) := by simp [f]
  have hg := h.comp_of_eq hf hx
  obtain ⟨V,hV⟩ :=
    OSWStrongPointTaylor.hasDerivAt_of_analytic_gram (fun t : ℝ => v (x+t • e)) hg
  unfold stateDir
  rwa [hV.deriv]

private theorem apply_kernelDir_analytic {S : Set (E×E)} {K : E×E → ℂ}
    (hK : AnalyticOnNhd ℝ K S) (e : E×E) :
    AnalyticOnNhd ℝ (kernelDir e K) S := by
  intro p hp
  let J : ((E×E) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ e
  change AnalyticAt ℝ (J ∘ fderiv ℝ K) p
  exact (J.analyticAt _).comp (hK.fderiv p hp)

private theorem lineDeriv (x e : E) :
    HasDerivAt (fun t : ℝ => x+t • e) e 0 := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  simpa only [L,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul] using
    (show HasDerivAt L (L 1) (0:ℝ) from L.hasDerivAt).const_add x

omit [CompleteSpace H] in
private theorem stateGram_right {u v : E → H} {x y : E} (e : E)
    (hK : AnalyticAt ℝ (stateGram u v) (x,y))
    (hv : HasDerivAt (fun t : ℝ => v (y+t • e)) (stateDir e v y) 0) :
    stateGram u (stateDir e v) (x,y) = kernelDir (0,e) (stateGram u v) (x,y) := by
  have h₁ := (hasDerivAt_const (0:ℝ) (u x)).inner ℂ hv
  simp only [inner_zero_left,add_zero] at h₁
  have hL : HasDerivAt (fun t : ℝ => (x,y+t • e)) (0,e) 0 :=
    (hasDerivAt_const (0:ℝ) x).prodMk (lineDeriv y e)
  have hEq : (x,y) = (x,y+(0:ℝ) • e) := by simp
  have h' : HasFDerivAt (stateGram u v) (fderiv ℝ (stateGram u v) (x,y)) (x,y) :=
    hK.differentiableAt.hasFDerivAt
  have h₂ : HasDerivAt ((stateGram u v) ∘ fun t : ℝ => (x,y+t • e))
      (fderiv ℝ (stateGram u v) (x,y) (0,e)) 0 :=
    h'.comp_hasDerivAt_of_eq 0 hL hEq
  change HasDerivAt (fun t : ℝ => inner ℂ (u x) (v (y+t • e)))
    (kernelDir (0,e) (stateGram u v) (x,y)) 0 at h₂
  exact h₁.unique h₂

omit [CompleteSpace H] in
private theorem stateGram_left {u v : E → H} {x y : E} (e : E)
    (hK : AnalyticAt ℝ (stateGram u v) (x,y))
    (hu : HasDerivAt (fun t : ℝ => u (x+t • e)) (stateDir e u x) 0) :
    stateGram (stateDir e u) v (x,y) = kernelDir (e,0) (stateGram u v) (x,y) := by
  have h₁ := hu.inner ℂ (hasDerivAt_const (0:ℝ) (v y))
  simp only [inner_zero_right,zero_add] at h₁
  have hL : HasDerivAt (fun t : ℝ => (x+t • e,y)) (e,0) 0 :=
    (lineDeriv x e).prodMk (hasDerivAt_const (0:ℝ) y)
  have hEq : (x,y) = (x+(0:ℝ) • e,y) := by simp
  have h' : HasFDerivAt (stateGram u v) (fderiv ℝ (stateGram u v) (x,y)) (x,y) :=
    hK.differentiableAt.hasFDerivAt
  have h₂ : HasDerivAt ((stateGram u v) ∘ fun t : ℝ => (x+t • e,y))
      (fderiv ℝ (stateGram u v) (x,y) (e,0)) 0 :=
    h'.comp_hasDerivAt_of_eq 0 hL hEq
  change HasDerivAt (fun t : ℝ => inner ℂ (u (x+t • e)) (v y))
    (kernelDir (e,0) (stateGram u v) (x,y)) 0 at h₂
  exact h₁.unique h₂

private theorem analytic_stateGram_right {U : Set E} (hU : IsOpen U) {u v : E → H}
    (hK : AnalyticOnNhd ℝ (stateGram u v) (U ×ˢ U))
    (hv : AnalyticOnNhd ℝ (stateGram v v) (U ×ˢ U)) (e : E) :
    AnalyticOnNhd ℝ (stateGram u (stateDir e v)) (U ×ˢ U) := by
  intro p hp
  apply (apply_kernelDir_analytic hK (0,e) p hp).congr
  filter_upwards [(hU.prod hU).mem_nhds hp] with q hq
  exact (stateGram_right e (hK q hq) (hasDerivAt_stateDir (hv _ ⟨hq.2,hq.2⟩) e)).symm

private theorem analytic_stateGram_left {U : Set E} (hU : IsOpen U) {u v : E → H}
    (hK : AnalyticOnNhd ℝ (stateGram u v) (U ×ˢ U))
    (hu : AnalyticOnNhd ℝ (stateGram u u) (U ×ˢ U)) (e : E) :
    AnalyticOnNhd ℝ (stateGram (stateDir e u) v) (U ×ˢ U) := by
  intro p hp
  apply (apply_kernelDir_analytic hK (e,0) p hp).congr
  filter_upwards [(hU.prod hU).mem_nhds hp] with q hq
  exact (stateGram_left e (hK q hq) (hasDerivAt_stateDir (hu _ ⟨hq.1,hq.1⟩) e)).symm

private theorem analytic_stateGram_jet_self {U : Set E} (hU : IsOpen U) {v : E → H}
    (hK : AnalyticOnNhd ℝ (stateGram v v) (U ×ˢ U)) (ds : List E) :
    AnalyticOnNhd ℝ (stateGram (stateJet v ds) (stateJet v ds)) (U ×ˢ U) := by
  induction ds with
  | nil => exact hK
  | cons e es ih =>
    exact analytic_stateGram_left hU (analytic_stateGram_right hU ih ih e) ih e

/-- All arbitrary finite orders and mixed directions of the states retain
locally analytic Grams, on the very same product of open configurations. -/
theorem analytic_stateGram_jet {U : Set E} (hU : IsOpen U) {u v : E → H}
    (hK : AnalyticOnNhd ℝ (stateGram u v) (U ×ˢ U))
    (hu : AnalyticOnNhd ℝ (stateGram u u) (U ×ˢ U))
    (hv : AnalyticOnNhd ℝ (stateGram v v) (U ×ˢ U)) (us vs : List E) :
    AnalyticOnNhd ℝ (stateGram (stateJet u us) (stateJet v vs)) (U ×ˢ U) := by
  induction us with
  | nil =>
    induction vs with
    | nil => exact hK
    | cons e es ih =>
      exact analytic_stateGram_right hU ih (analytic_stateGram_jet_self hU hv es) e
  | cons e es ih =>
    exact analytic_stateGram_left hU ih (analytic_stateGram_jet_self hU hu es) e

private theorem kernelDir_eqOn {U : Set (E×E)} (hU : IsOpen U)
    {G K : E×E → ℂ} (h : EqOn G K U) (e : E×E) :
    EqOn (kernelDir e G) (kernelDir e K) U := by
  intro p hp
  have he : G =ᶠ[𝓝 p] K := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact h hq
  rw [kernelDir,kernelDir,he.fderiv_eq]

/-- The strong vector jet has exactly the mixed coefficients of the
original analytic Gram, rather than an unrelated growth certificate. -/
theorem stateGram_jet_eq {U : Set E} (hU : IsOpen U) {u v : E → H}
    (hK : AnalyticOnNhd ℝ (stateGram u v) (U ×ˢ U))
    (hu : AnalyticOnNhd ℝ (stateGram u u) (U ×ˢ U))
    (hv : AnalyticOnNhd ℝ (stateGram v v) (U ×ˢ U)) (us vs : List E) :
    EqOn (stateGram (stateJet u us) (stateJet v vs))
      (kernelJet (stateGram u v) ((us.map fun e => (e,0)) ++ (vs.map fun e => (0,e)))) (U ×ˢ U) := by
  have hope := hU.prod hU
  induction us with
  | nil =>
    induction vs with
    | nil => exact fun _ _ => rfl
    | cons e es ih =>
      intro p hp
      have hA := analytic_stateGram_jet hU hK hu hv [] es
      have hB := analytic_stateGram_jet_self hU hv es
      exact (stateGram_right e (hA p hp) (hasDerivAt_stateDir (hB _ ⟨hp.2,hp.2⟩) e)).trans
        (kernelDir_eqOn hope ih (0,e) hp)
  | cons e es ih =>
    intro p hp
    have hA := analytic_stateGram_jet hU hK hu hv es vs
    have hB := analytic_stateGram_jet_self hU hu es
    exact (stateGram_left e (hA p hp) (hasDerivAt_stateDir (hB _ ⟨hp.1,hp.1⟩) e)).trans
      (kernelDir_eqOn hope ih (e,0) hp)

#print axioms hasDerivAt_stateDir
#print axioms analytic_stateGram_jet
#print axioms stateGram_jet_eq
end OSWPointJets


noncomputable section
open Filter Set
open scoped Topology
namespace OSWPointJetsComplex

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]

def complexPartial (e : W) (K : W → ℂ) (x : W) : ℂ := fderiv ℂ K x e

def realPartial (e : E) (K : E → ℂ) (x : E) : ℂ := fderiv ℝ K x e

def complexJet (K : W → ℂ) : List W → W → ℂ
  | [] => K
  | e::es => complexPartial e (complexJet K es)

def realJet (K : E → ℂ) : List E → E → ℂ
  | [] => K
  | e::es => realPartial e (realJet K es)

omit [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] in
private theorem complexPartial_analytic {S : Set W} {K : W → ℂ}
    (hK : AnalyticOnNhd ℂ K S) (e : W) :
    AnalyticOnNhd ℂ (complexPartial e K) S := by
  intro p hp
  let J : (W →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ e
  change AnalyticAt ℂ (J ∘ fderiv ℂ K) p
  exact (J.analyticAt _).comp (hK.fderiv p hp)

omit [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] in
private theorem complexJet_analytic {S : Set W} {K : W → ℂ}
    (hK : AnalyticOnNhd ℂ K S) (es : List W) :
    AnalyticOnNhd ℂ (complexJet K es) S := by
  induction es with
  | nil => exact hK
  | cons e es ih => exact complexPartial_analytic ih e

private theorem affinePartial (I : E →L[ℝ] W) (c : W) {K : W → ℂ}
    {x : E} (e : E) (hK : AnalyticAt ℂ K (I x+c)) :
    realPartial e (fun y => K (I y+c)) x = complexPartial (I e) K (I x+c) := by
  have hF : HasFDerivAt K (fderiv ℂ K (I x+c)) (I x+c) :=
    hK.differentiableAt.hasFDerivAt
  have hI : HasFDerivAt (fun y => I y+c) I x := (I.hasFDerivAt (x := x)).add_const c
  have hd := (hF.restrictScalars ℝ).comp x hI
  exact congrArg (fun A : E →L[ℝ] ℂ => A e) hd.fderiv

/-- The exact real mixed jets used by the norm argument are restrictions
of the complex Taylor jets, on each actual doubled holomorphic chart. -/
theorem realJet_affine_eq_complexJet (I : E →L[ℝ] W) (c : W)
    {S : Set W} (hS : IsOpen S) {K : W → ℂ} (hK : AnalyticOnNhd ℂ K S)
    (es : List E) :
    EqOn (realJet (fun x => K (I x+c)) es)
      (fun x => complexJet K (es.map I) (I x+c)) ((fun x => I x+c) ⁻¹' S) := by
  have hU : IsOpen ((fun y : E => I y+c) ⁻¹' S) :=
    hS.preimage (I.continuous.add continuous_const)
  induction es with
  | nil => exact fun _ _ => rfl
  | cons e es ih =>
    intro x hx
    have he : realJet (fun x => K (I x+c)) es =ᶠ[𝓝 x]
        (fun x => complexJet K (es.map I) (I x+c)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    change realPartial e (realJet (fun x => K (I x+c)) es) x =
      complexPartial (I e) (complexJet K (es.map I)) (I x+c)
    have heq : realPartial e (realJet (fun x => K (I x+c)) es) x =
        realPartial e (fun x => complexJet K (es.map I) (I x+c)) x :=
      congrArg (fun A : E →L[ℝ] ℂ => A e) he.fderiv_eq
    exact heq.trans (affinePartial I c e (complexJet_analytic hK _ _ hx))

#print axioms realJet_affine_eq_complexJet
end OSWPointJetsComplex



noncomputable section
open Filter Set
open scoped Topology
namespace OSWPointJetsComplex

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

private def complexLine (x e : W) (z : ℂ) : W := x+z • e

private theorem derivative_complexLine (x e : W) (z : ℂ) :
    HasDerivAt (complexLine x e) e z := by
  let L : ℂ →L[ℂ] W := (ContinuousLinearMap.id ℂ ℂ).smulRight e
  change HasDerivAt (fun t : ℂ => x+t • e) e z
  simpa only [L,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul]
    using (show HasDerivAt L (L 1) z from L.hasDerivAt).const_add x

private theorem complexLine_partial {K : W → ℂ} (x e : W) (z : ℂ)
    (hK : AnalyticAt ℂ K (complexLine x e z)) :
    deriv (K ∘ complexLine x e) z = complexPartial e K (complexLine x e z) :=
  (hK.differentiableAt.hasFDerivAt.comp_hasDerivAt z (derivative_complexLine x e z)).deriv

theorem complexLine_jet {K : W → ℂ} {U : Set W} (hU : IsOpen U)
    (hK : AnalyticOnNhd ℂ K U) (x e : W) (n : ℕ) :
    EqOn (iteratedDeriv n (K ∘ complexLine x e))
      (complexJet K (List.replicate n e) ∘ complexLine x e) (complexLine x e ⁻¹' U) := by
  have hOpen : IsOpen (complexLine x e ⁻¹' U) := by
    apply hU.preimage
    exact continuous_const.add (continuous_id.smul continuous_const)
  induction n with
  | zero => simp only [iteratedDeriv_zero,List.replicate_zero,complexJet]; exact fun _ _ => rfl
  | succ n ih =>
    intro z hz
    have he : iteratedDeriv n (K ∘ complexLine x e) =ᶠ[𝓝 z]
        complexJet K (List.replicate n e) ∘ complexLine x e := by
      filter_upwards [hOpen.mem_nhds hz] with y hy
      exact ih hy
    rw [iteratedDeriv_succ,he.deriv_eq,List.replicate_succ]
    exact complexLine_partial x e z (complexJet_analytic hK _ _ hz)

/-- The scalar repeated coordinate Taylor coefficient on an actual
complex disc, suitable for the Gram jet/Cauchy induction in the full
doubled polydisc. -/
theorem complexLine_jet_cauchy {K : W → ℂ} {U : Set W} (hU : IsOpen U)
    (hK : AnalyticOnNhd ℂ K U) (x e : W) {r M : ℝ} (hr : 0 < r)
    (hB : MapsTo (complexLine x e) (Metric.closedBall 0 r) U)
    (hM : ∀ z ∈ Metric.closedBall (0:ℂ) r, ‖K (complexLine x e z)‖ ≤ M)
    (n : ℕ) :
    ‖complexJet K (List.replicate n e) x‖ ≤ (n.factorial:ℝ)*M/r^n := by
  have hCenter : complexLine x e (0:ℂ) = x := by simp [complexLine]
  have hz : (0:ℂ) ∈ Metric.closedBall 0 r := Metric.mem_closedBall_self hr.le
  have hEq := complexLine_jet hU hK x e n (hB hz)
  let f := K ∘ complexLine x e
  have hDiff : DiffContOnCl ℂ f (Metric.ball (0:ℂ) r) := by
    have hClosed : closure (Metric.ball (0:ℂ) r) ⊆ Metric.closedBall 0 r :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    have hLineD : Differentiable ℂ (complexLine x e) := fun z => (derivative_complexLine x e z).differentiableAt
    exact ⟨(hK.differentiableOn.comp hLineD.differentiableOn
      (fun _ hz => hB (Metric.ball_subset_closedBall hz))),
      hK.continuousOn.comp hLineD.continuous.continuousOn (fun _ hz => hB (hClosed hz))⟩
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hDiff
    (fun y hy => hM y (Metric.sphere_subset_closedBall hy))
  rw [show (complexJet K (List.replicate n e)) x = iteratedDeriv n f 0 from
    by simpa only [f,Function.comp_apply,hCenter] using hEq.symm]
  exact h

#print axioms complexLine_jet_cauchy
end OSWPointJetsComplex


noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace OSWPointJetsComplex

def coordinateStep {d : ℕ} (i : Fin d) : Fin d → ℂ :=
  fun j => if j = i then 1 else 0

def polyMixedDirections {d : ℕ} (a : Fin d → ℕ) : List (Fin d) → List (Fin d → ℂ)
  | [] => []
  | i :: l => List.replicate (a i) (coordinateStep i) ++ polyMixedDirections a l

def polyBox {d : ℕ} (c : Fin d → ℂ) (r : Fin d → ℝ) : Set (Fin d → ℂ) :=
  {z | ∀ i, ‖z i-c i‖ ≤ r i}

private theorem complexJet_append_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (K : W → ℂ) (l r : List W) :
    complexJet K (l++r) = complexJet (complexJet K r) l := by
  induction l with
  | nil => rfl
  | cons e es ih => simp only [List.cons_append,complexJet,ih]

/-- The coefficient bound over a genuine doubled polydisc is a finite
iteration of one-variable Cauchy estimates. Each processed coordinate
is exactly at its Taylor center; the other coordinates retain their
original radii. The index order is the actual mixed directional list. -/
theorem poly_mixed_jet_cauchy {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {K : (Fin d → ℂ) → ℂ} (hK : AnalyticOnNhd ℂ K U) {c : Fin d → ℂ}
    {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) (hBox : polyBox c r ⊆ U)
    {M : ℝ} (hM : ∀ z ∈ polyBox c r, ‖K z‖ ≤ M)
    (a : Fin d → ℕ) (l : List (Fin d)) (hl : l.Nodup) :
    ∀ z ∈ polyBox c r, (∀ i ∈ l, z i = c i) →
      ‖complexJet K (polyMixedDirections a l) z‖ ≤
        M * (l.map (fun i => ((a i).factorial:ℝ)/r i^(a i))).prod := by
  classical
  induction l with
  | nil =>
    intro z hz _
    simpa only [polyMixedDirections,complexJet,List.map_nil,List.prod_nil,mul_one] using hM z hz
  | cons i l ih =>
    intro z hz hc
    let G := complexJet K (polyMixedDirections a l)
    let Q := (l.map fun j => ((a j).factorial:ℝ)/r j^(a j)).prod
    have hN := List.nodup_cons.mp hl
    have hci : z i = c i := hc i (List.mem_cons_self)
    have hB (t : ℂ) (ht : t ∈ Metric.closedBall (0:ℂ) (r i)) :
        complexLine z (coordinateStep i) t ∈ polyBox c r := by
      intro j
      by_cases hj : j = i
      · subst j
        simp only [complexLine, coordinateStep, Pi.add_apply, Pi.smul_apply, ite_true,
          smul_eq_mul,mul_one,hci,add_sub_cancel_left]
        simpa only [Metric.mem_closedBall,dist_zero_right] using ht
      · simpa only [complexLine,coordinateStep,Pi.add_apply,Pi.smul_apply,ite_eq_right hj,
          smul_zero,add_zero] using hz j
    have hCoeff : ‖complexJet G (List.replicate (a i) (coordinateStep i)) z‖ ≤
        ((a i).factorial:ℝ)*(M*Q)/r i^(a i) := by
      apply complexLine_jet_cauchy hU (complexJet_analytic hK _) z (coordinateStep i)
        (hr i) (fun t ht => hBox (hB t ht)) (fun t ht => ?_)
      apply ih hN.2 _ (hB t ht)
      intro j hj
      have hji : j ≠ i := fun he => hN.1 (he ▸ hj)
      simpa only [complexLine,coordinateStep,Pi.add_apply,Pi.smul_apply,ite_eq_right hji,
        smul_zero,add_zero] using hc j (List.mem_cons_of_mem _ hj)
    rw [polyMixedDirections,complexJet_append_eq]
    refine hCoeff.trans_eq ?_
    simp only [Q,List.map_cons,List.prod_cons]
    ring

#print axioms poly_mixed_jet_cauchy
end OSWPointJetsComplex

private theorem summable_coordinate_geometric {d : ℕ} (r : Fin d → ℝ)
    (hr₀ : ∀ i, 0 ≤ r i) (hr : ∀ i, r i < 1) :
    Summable (fun a : Fin d → ℕ => ∏ i, r i ^ a i) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d+1) => ℕ)
    let w (a : Fin d → ℕ) := ∏ i, r i.succ ^ a i
    have hw := ih (fun i => r i.succ) (fun i => hr₀ _) (fun i => hr _)
    apply e.summable_iff.mp
    have hE : (fun p : ℕ × (Fin d → ℕ) => ∏ i, r i ^ e p i) =
        fun p => r 0 ^ p.1 * w p.2 := by
      funext p
      rw [Fin.prod_univ_succ]
      rfl
    change Summable (fun p : ℕ × (Fin d → ℕ) => ∏ i, r i ^ e p i)
    rw [hE]
    have hnn (p : ℕ × (Fin d → ℕ)) : 0 ≤ r 0^p.1 * w p.2 :=
      mul_nonneg (pow_nonneg (hr₀ 0) _) (Finset.prod_nonneg (fun i _ => pow_nonneg (hr₀ i.succ) _))
    refine (summable_prod_of_nonneg hnn).mpr ⟨fun k : ℕ => hw.mul_left (r 0 ^ k),?_⟩
    have he (k : ℕ) : (∑' a, r 0 ^ k * w a) = r 0 ^ k * ∑' a, w a := tsum_mul_left
    simp_rw [he]
    exact (summable_geometric_of_lt_one (hr₀ 0) (hr 0)).mul_right _


open Set Filter
open scoped BigOperators Topology
namespace OSWPointJetsComplex

private def coordTail {m d : ℕ} (e : Fin (m+1) ↪ Fin d) : Fin m ↪ Fin d :=
  ⟨fun j => e j.succ, fun _ _ h => Fin.succ_injective _ (e.injective h)⟩

private def multiplicity {m d : ℕ} (e : Fin m ↪ Fin d) (a : Fin m → ℕ)
    (i : Fin d) : ℕ := by
  classical
  exact if h : i ∈ range e then a h.choose else 0

private theorem multiplicity_apply {m d : ℕ} (e : Fin m ↪ Fin d) (a : Fin m → ℕ)
    (j : Fin m) : multiplicity e a (e j) = a j := by
  have h : e j ∈ range e := mem_range_self j
  rw [multiplicity, dif_pos h]
  have he := (e.injective h.choose_spec : h.choose = j)
  rw [he]

private def coordList {m d : ℕ} (e : Fin m ↪ Fin d) : List (Fin d) :=
  (List.ofFn fun j => e j).reverse

private theorem mem_coordList {m d : ℕ} (e : Fin m ↪ Fin d) (i : Fin d) :
    i ∈ coordList e ↔ i ∈ range e := by
  rw [coordList,List.mem_reverse,List.mem_ofFn']

private theorem coordList_succ {m d : ℕ} (e : Fin (m+1) ↪ Fin d) :
    coordList e = coordList (coordTail e) ++ [e 0] := by
  simp only [coordList,List.ofFn_succ,List.reverse_cons,coordTail]
  rfl

private theorem directions_list_congr {d : ℕ} {a b : Fin d → ℕ} (l : List (Fin d))
    (h : ∀ i ∈ l, a i = b i) :
    polyMixedDirections a l = polyMixedDirections b l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [polyMixedDirections,polyMixedDirections,h i List.mem_cons_self]
    exact congrArg _ (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem directions_list_append {d : ℕ} (a : Fin d → ℕ) (l r : List (Fin d)) :
    polyMixedDirections a (l++r) = polyMixedDirections a l ++ polyMixedDirections a r := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,polyMixedDirections,ih,List.append_assoc]

def polydiscDirections {m d : ℕ} (e : Fin m ↪ Fin d) (a : Fin m → ℕ) : List (Fin d → ℂ) :=
  polyMixedDirections (multiplicity e a) (coordList e)

private theorem polydiscDirections_succ {m d : ℕ} (e : Fin (m+1) ↪ Fin d)
    (b : ℕ) (a : Fin m → ℕ) :
    polydiscDirections e (Fin.cons b a) =
      polydiscDirections (coordTail e) a ++ List.replicate b (coordinateStep (e 0)) := by
  rw [polydiscDirections,coordList_succ,directions_list_append]
  have h : polyMixedDirections (multiplicity e (Fin.cons b a)) (coordList (coordTail e)) =
      polydiscDirections (coordTail e) a := by
    apply directions_list_congr
    intro i hi
    obtain ⟨j,rfl⟩ := (mem_coordList (coordTail e) i).1 hi
    change multiplicity e (Fin.cons b a) (e j.succ) = multiplicity (coordTail e) a ((coordTail e) j)
    simp only [multiplicity_apply,Fin.cons_succ]
  rw [h]
  simp only [polyMixedDirections,List.append_nil,multiplicity_apply,Fin.cons_zero]

private def freezeCoords {m d : ℕ} (e : Fin m ↪ Fin d) (c x : Fin d → ℂ) :
    Fin d → ℂ := by
  classical
  exact fun i => if i ∈ range e then c i else x i

private theorem freezeCoords_mem {m d : ℕ} (e : Fin m ↪ Fin d) {c x : Fin d → ℂ}
    (hx : x ∈ polyBox c (fun _ => 1)) :
    freezeCoords e c x ∈ polyBox c (fun _ => 1) := by
  intro i
  by_cases hi : i ∈ range e
  · simp [freezeCoords,hi]
  · simpa only [freezeCoords,if_neg hi] using hx i

private theorem freezeCoords_succ {m d : ℕ} (e : Fin (m+1) ↪ Fin d) (c x : Fin d → ℂ) :
    freezeCoords e c x =
      freezeCoords (coordTail e) c (Function.update x (e 0) (c (e 0))) := by
  classical
  funext i
  by_cases hi : i ∈ range (coordTail e)
  · obtain ⟨j,rfl⟩ := hi
    have h : (coordTail e) j ∈ range e := ⟨j.succ,rfl⟩
    simp [freezeCoords,h,mem_range_self]
  · by_cases h0 : i = e 0
    · subst i; simp [freezeCoords,hi,mem_range_self]
    · have h : i ∉ range e := by
        rintro ⟨j,hj⟩
        have hn (z : Fin (m+1)) : e z ≠ i :=
          Fin.cases (fun hEq => h0 hEq.symm) (fun z hEq => hi ⟨z,hEq⟩) z
        exact hn j hj
      simp [freezeCoords,hi,h,h0]

private theorem unit_coordinate_bound {m d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {K : (Fin d → ℂ) → ℂ} (hK : AnalyticOnNhd ℂ K U) {c x : Fin d → ℂ}
    (hBox : polyBox c (fun _ => 1) ⊆ U) (hx : x ∈ polyBox c (fun _ => 1))
    {M : ℝ} (hM : ∀ y ∈ polyBox c (fun _ => 1), ‖K y‖ ≤ M)
    (e : Fin m ↪ Fin d) (a : Fin m → ℕ) :
    ‖complexJet K (polydiscDirections e a) (freezeCoords e c x)‖ ≤
      M * ∏ j, ((a j).factorial : ℝ) := by
  classical
  have hN : (coordList e).Nodup :=
    List.nodup_reverse.2 (List.nodup_ofFn_ofInjective e.injective)
  have h := poly_mixed_jet_cauchy hU hK (fun _ => zero_lt_one) hBox hM
    (multiplicity e a) (coordList e) hN _ (freezeCoords_mem e hx)
    (fun i hi => if_pos ((mem_coordList e i).1 hi))
  change _ ≤ M * ((coordList e).map (fun i => ((multiplicity e a i).factorial:ℝ)/
    1^(multiplicity e a i))).prod at h
  simpa only [polydiscDirections,coordList,one_pow,div_one,List.map_reverse,List.prod_reverse,
    List.map_ofFn,Function.comp_apply,multiplicity_apply,List.prod_ofFn] using h

private def unitScalarTerm {m d : ℕ} (K : (Fin d → ℂ) → ℂ) (e : Fin m ↪ Fin d)
    (c x : Fin d → ℂ) (a : Fin m → ℕ) : ℂ :=
  complexJet K (polydiscDirections e a) (freezeCoords e c x) *
    ∏ j, (x (e j)-c (e j))^(a j) / ((a j).factorial : ℂ)

private theorem norm_unitScalarTerm_le {m d : ℕ} {K : (Fin d → ℂ) → ℂ}
    (e : Fin m ↪ Fin d) (c x : Fin d → ℂ) (a : Fin m → ℕ) {M : ℝ}
    (h : ‖complexJet K (polydiscDirections e a) (freezeCoords e c x)‖ ≤
      M * ∏ j, ((a j).factorial : ℝ)) :
    ‖unitScalarTerm K e c x a‖ ≤ M * ∏ j, ‖x (e j)-c (e j)‖^(a j) := by
  rw [unitScalarTerm,norm_mul,norm_prod]
  simp only [norm_div,norm_pow,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_right h (Finset.prod_nonneg (fun i _ => by positivity))).trans_eq
  rw [mul_assoc,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  field_simp [show ((a i).factorial : ℝ) ≠ 0 by positivity]

private theorem unit_polydisc_compact {d : ℕ} (c : Fin d → ℂ) :
    IsCompact (polyBox c (fun _ => 1)) := by
  have he : polyBox c (fun _ => 1) = Set.pi Set.univ
      (fun i => Metric.closedBall (c i) 1) := by
    ext x
    simp [polyBox,dist_eq_norm]
  rw [he]
  exact isCompact_univ_pi (fun _ => isCompact_closedBall _ _)

private theorem unit_coordinate_line {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {K : (Fin d → ℂ) → ℂ} (hK : AnalyticOnNhd ℂ K U)
    {c x : Fin d → ℂ} (hB : polyBox c (fun _ => 1) ⊆ U)
    (hx : ∀ i, ‖x i - c i‖ < 1) (i : Fin d) :
    HasSum (fun n : ℕ => complexJet K (List.replicate n (coordinateStep i))
      (Function.update x i (c i)) * ((x i-c i)^n/((n.factorial:ℕ):ℂ))) (K x) := by
  let y := Function.update x i (c i)
  let L := complexLine y (coordinateStep i)
  have hL (t : ℂ) (ht : t ∈ Metric.ball (0:ℂ) 1) : L t ∈ U := by
    apply hB
    intro j
    by_cases hj : j = i
    · subst j
      change ‖y i + t • coordinateStep i i-c i‖ ≤ 1
      simpa [y,coordinateStep,smul_eq_mul] using (Metric.mem_ball.1 ht).le
    · change ‖y j + t • coordinateStep i j-c j‖ ≤ 1
      simpa [y,Function.update_of_ne hj,coordinateStep,hj] using (hx j).le
  have hh : DifferentiableOn ℂ (K ∘ L) (Metric.ball (0:ℂ) 1) := by
    intro t ht
    exact ((hK _ (hL t ht)).differentiableAt.comp t
      (derivative_complexLine y (coordinateStep i) t).differentiableAt).differentiableWithinAt
  have hy : L 0 = y := by simp [L,complexLine]
  have hz : L (x i-c i) = x := by
    ext j
    by_cases hj : j = i
    · subst j; simp [L,complexLine,y,coordinateStep,smul_eq_mul]
    · simp [L,complexLine,y,Function.update_of_ne hj,coordinateStep,hj]
  have hT := Complex.hasSum_taylorSeries_on_ball hh (z := x i-c i)
    (by simpa using hx i)
  change HasSum _ (K (L (x i-c i))) at hT
  rw [hz] at hT
  convert hT using 1
  funext n
  rw [complexLine_jet hU hK y (coordinateStep i) n
    (show 0 ∈ L ⁻¹' U from hL 0 (Metric.mem_ball_self zero_lt_one))]
  change _ = (n.factorial : ℂ)⁻¹ • (x i-c i-0)^n •
    complexJet K (List.replicate n (coordinateStep i)) (L 0)
  rw [hy]
  simp only [y,sub_zero,smul_eq_mul,div_eq_mul_inv]
  ring

/-- Exact several-variable Taylor equality for arbitrary distinct active
coordinates.  The nested one-variable sums are reassembled only after
the iterated Cauchy estimate proves absolute summability in the product
index. No separate-analyticity assertion at the boundary is used. -/
theorem unit_polydisc_hasSum {m d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {K : (Fin d → ℂ) → ℂ} (hK : AnalyticOnNhd ℂ K U)
    {c x : Fin d → ℂ} (hB : polyBox c (fun _ => 1) ⊆ U)
    (hx : ∀ i, ‖x i - c i‖ < 1) (e : Fin m ↪ Fin d) :
    HasSum (unitScalarTerm K e c x) (K x) := by
  classical
  induction m generalizing K x with
  | zero =>
    have he : freezeCoords e c x = x := by
      funext i
      have h : i ∉ range e := by rintro ⟨j,_⟩; exact Fin.elim0 j
      simp [freezeCoords,h]
    have hf : unitScalarTerm K e c x = fun _ => K x := by
      funext a
      simp [unitScalarTerm,polydiscDirections,coordList,polyMixedDirections,complexJet,he]
    rw [hf]
    simpa using (hasSum_fintype (fun _ : Fin 0 → ℕ => K x))
  | succ m ih =>
    let y := Function.update x (e 0) (c (e 0))
    have hy (i : Fin d) : ‖y i-c i‖ < 1 := by
      by_cases hi : i = e 0
      · subst i; simp [y]
      · simpa [y,Function.update_of_ne hi] using hx i
    have hY (j : Fin m) : y ((coordTail e) j) = x ((coordTail e) j) := by
      apply Function.update_of_ne
      intro hj
      exact Fin.succ_ne_zero j (e.injective hj)
    let G (n : ℕ) := complexJet K (List.replicate n (coordinateStep (e 0)))
    let w (n : ℕ) : ℂ := (x (e 0)-c (e 0))^n/((n.factorial:ℕ):ℂ)
    let E : (ℕ × (Fin m → ℕ)) ≃ (Fin (m+1) → ℕ) := Fin.consEquiv (fun _ => ℕ)
    have hTerm (n : ℕ) (a : Fin m → ℕ) :
        unitScalarTerm K e c (x) (E (n,a)) =
          (unitScalarTerm (G n) (coordTail e) c y a) * w n := by
      change unitScalarTerm K e c x (Fin.cons n a) = _
      simp only [unitScalarTerm,polydiscDirections_succ,complexJet_append_eq,freezeCoords_succ,
        Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,G,w]
      have hp : (∏ i : Fin m, (x (e i.succ)-c (e i.succ))^(a i)/((a i).factorial:ℂ)) =
          ∏ i : Fin m, (y ((coordTail e) i)-c ((coordTail e) i))^(a i)/((a i).factorial:ℂ) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [hY]
        rfl
      rw [hp]
      ring
    obtain ⟨M,hM⟩ : ∃ M : ℝ, ∀ y ∈ polyBox c (fun _ => 1), ‖K y‖ ≤ M := by
      exact (unit_polydisc_compact c).exists_bound_of_continuousOn
        (hK.continuousOn.mono hB)
    have hS : Summable (unitScalarTerm K e c x) := by
      refine ((summable_coordinate_geometric (fun j => ‖x (e j)-c (e j)‖)
        (fun _ => norm_nonneg _) (fun j => hx (e j))).mul_left M).of_norm_bounded fun a => ?_
      exact norm_unitScalarTerm_le e c x a
        (unit_coordinate_bound hU hK hB (fun i => (hx i).le) hM e a)
    have hFiber (n : ℕ) :
        HasSum (fun a => unitScalarTerm K e c x (E (n,a))) (G n y*w n) := by
      simp_rw [hTerm]
      have ha : HasSum (unitScalarTerm (G n) (coordTail e) c y) (G n y) :=
        ih (K := G n) (x := y) (complexJet_analytic hK (List.replicate n (coordinateStep (e 0))))
          hy (coordTail e)
      exact ha.mul_right (w n)
    have hP : Summable ((unitScalarTerm K e c x) ∘ E) :=
      (Equiv.summable_iff (f := unitScalarTerm K e c x) E).2 hS
    have hHead : HasSum (fun n => G n y*w n) (K x) :=
      unit_coordinate_line hU hK hB hx (e 0)
    have heq := (hP.hasSum.prod_fiberwise hFiber).unique hHead
    have hA : HasSum ((unitScalarTerm K e c x) ∘ E) (K x) := by
      rw [← heq]
      exact hP.hasSum
    exact (Equiv.hasSum_iff (f := unitScalarTerm K e c x) E).1 hA

#print axioms unit_polydisc_hasSum
end OSWPointJetsComplex


noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace OSWPointJetsComplex

private theorem polydiscDirections_by_slots {m d : ℕ} (e : Fin m ↪ Fin d) (a : Fin m → ℕ) :
    polydiscDirections e a =
      ((List.ofFn fun j => List.replicate (a j) (coordinateStep (e j))).reverse).flatten := by
  induction m with
  | zero => simp [polydiscDirections,coordList,polyMixedDirections]
  | succ m ih =>
    have ha : Fin.cons (a 0) (fun j : Fin m => a j.succ) = a := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp
    have h := polydiscDirections_succ e (a 0) (fun j : Fin m => a j.succ)
    rw [ha] at h
    rw [h,ih]
    simp only [List.ofFn_succ,List.reverse_cons,List.flatten_append,List.flatten_cons,
      List.flatten_nil,List.append_nil]
    rfl

private theorem map_flatten_for_dirs {X Y : Type*} (f : X → Y) (l : List (List X)) :
    l.flatten.map f = (l.map (List.map f)).flatten := by
  induction l with
  | nil => rfl
  | cons l r ih => simp only [List.flatten_cons,List.map_append,List.map_cons,ih]

private theorem map_polydiscDirections {m d : ℕ} {Y : Type*} (F : (Fin d → ℂ) → Y)
    (e : Fin m ↪ Fin d) (a : Fin m → ℕ) :
    (polydiscDirections e a).map F =
      ((List.ofFn fun j => List.replicate (a j) (F (coordinateStep (e j)))).reverse).flatten := by
  simp only [polydiscDirections_by_slots,map_flatten_for_dirs,List.map_reverse,List.map_ofFn,
    Function.comp_def,List.map_replicate]

private def leftPad {m n : ℕ} (x : Fin m → ℂ) : Fin (m+n) → ℂ :=
  Fin.append x (0 : Fin n → ℂ)

private def rightPad {m n : ℕ} (x : Fin n → ℂ) : Fin (m+n) → ℂ :=
  Fin.append (0 : Fin m → ℂ) x

private theorem coordinateStep_leftPad {m n : ℕ} (i : Fin m) :
    coordinateStep (Fin.castAdd n i) = leftPad (n := n) (coordinateStep i) := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp [leftPad,coordinateStep,Fin.append_left]
  · have h : Fin.natAdd m k ≠ Fin.castAdd n i := by
      intro h
      have hc := congrArg Fin.val h
      simp at hc
      omega
    simp [leftPad,coordinateStep,Fin.append_right,h]

private theorem coordinateStep_rightPad {m n : ℕ} (i : Fin n) :
    coordinateStep (Fin.natAdd m i) = rightPad (m := m) (coordinateStep i) := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · have h : Fin.castAdd n k ≠ Fin.natAdd m i := by
      intro h
      have hc := congrArg Fin.val h
      simp at hc
      omega
    simp [rightPad,coordinateStep,Fin.append_left,h]
  · simp [rightPad,coordinateStep,Fin.append_right]

private def cutSlotOrder (m n : ℕ) : Fin (n+m) ↪ Fin (m+n) :=
  (finAddFlip : Fin (n+m) ≃ Fin (m+n)).toEmbedding

/-- Iterate genuine coordinate derivatives in right-then-left slot
order, so the strong mixed Gram derivative list is obtained exactly as
left-block directions followed by right-block directions. -/
theorem polydiscDirections_cut {m n : ℕ} (a : Fin m → ℕ) (b : Fin n → ℕ) :
    polydiscDirections (cutSlotOrder m n) (Fin.append b a) =
      (polydiscDirections (Function.Embedding.refl (Fin m)) a).map (leftPad (n := n)) ++
        (polydiscDirections (Function.Embedding.refl (Fin n)) b).map (rightPad (m := m)) := by
  rw [polydiscDirections_by_slots,map_polydiscDirections,map_polydiscDirections]
  have h : (fun j : Fin (n+m) => List.replicate ((Fin.append b a) j)
      (coordinateStep ((cutSlotOrder m n) j))) =
      Fin.append (fun i : Fin n => List.replicate (b i) (rightPad (m := m) (coordinateStep i)))
        (fun i : Fin m => List.replicate (a i) (leftPad (n := n) (coordinateStep i))) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [cutSlotOrder,Fin.append_left,coordinateStep_rightPad]
    · simp [cutSlotOrder,Fin.append_right,coordinateStep_leftPad]
  rw [h,List.ofFn_fin_append,List.reverse_append,List.flatten_append]
  rfl

private def normalizedMonomial {d : ℕ} (a : Fin d → ℕ) (z c : Fin d → ℂ) : ℂ :=
  ∏ i, (z i-c i)^(a i)/((a i).factorial:ℂ)

theorem unitScalarTerm_cut {m n : ℕ} (K : (Fin (m+n) → ℂ) → ℂ)
    (c x : Fin m → ℂ) (e y : Fin n → ℂ) (a : Fin m → ℕ) (b : Fin n → ℕ) :
    unitScalarTerm K (cutSlotOrder m n) (Fin.append c e) (Fin.append x y) (Fin.append b a) =
      complexJet K
       ((polydiscDirections (Function.Embedding.refl (Fin m)) a).map (leftPad (n := n)) ++
        (polydiscDirections (Function.Embedding.refl (Fin n)) b).map (rightPad (m := m)))
        (Fin.append c e) * (normalizedMonomial a x c * normalizedMonomial b y e) := by
  have h : freezeCoords (cutSlotOrder m n) (Fin.append c e) (Fin.append x y) = Fin.append c e := by
    funext i
    have hSur : Function.Surjective (cutSlotOrder m n) :=
      (show Function.Surjective (finAddFlip : Fin (n+m) ≃ Fin (m+n)) from finAddFlip.surjective)
    exact if_pos (hSur i)
  rw [unitScalarTerm,polydiscDirections_cut,h,Fin.prod_univ_add]
  simp only [cutSlotOrder,Equiv.toEmbedding_apply,finAddFlip_apply_castAdd,finAddFlip_apply_natAdd,
    Fin.append_left,Fin.append_right,normalizedMonomial,mul_comm (normalizedMonomial b y e)]
  ring

/-- Actual equality, not just a bound on mixed derivatives: the doubled
scalar kernel is the absolute tensor-index sum of the two ordered block
Taylor coefficients. Distinct block sizes are allowed when a common
mixed chart is actually available. -/
theorem unit_polydisc_cut_hasSum {m n : ℕ} {U : Set (Fin (m+n) → ℂ)} (hU : IsOpen U)
    {K : (Fin (m+n) → ℂ) → ℂ} (hK : AnalyticOnNhd ℂ K U)
    {c x : Fin m → ℂ} {e y : Fin n → ℂ} (hB : polyBox (Fin.append c e) (fun _ => 1) ⊆ U)
    (hx : ∀ i, ‖x i-c i‖ < 1) (hy : ∀ i, ‖y i-e i‖ < 1) :
    HasSum (fun ab : (Fin m → ℕ) × (Fin n → ℕ) =>
      complexJet K
       ((polydiscDirections (Function.Embedding.refl (Fin m)) ab.1).map (leftPad (n := n)) ++
        (polydiscDirections (Function.Embedding.refl (Fin n)) ab.2).map (rightPad (m := m)))
        (Fin.append c e) * (normalizedMonomial ab.1 x c * normalizedMonomial ab.2 y e))
      (K (Fin.append x y)) := by
  have hz (i : Fin (m+n)) : ‖(Fin.append x y) i-(Fin.append c e) i‖ < 1 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hx j
    · simpa only [Fin.append_right] using hy j
  let T : ((Fin m → ℕ) × (Fin n → ℕ)) ≃ (Fin (n+m) → ℕ) :=
    (Equiv.prodComm _ _).trans (Fin.appendEquiv n m)
  have h := (Equiv.hasSum_iff
    (f := unitScalarTerm K (cutSlotOrder m n) (Fin.append c e) (Fin.append x y))
    T).2 (unit_polydisc_hasSum hU hK hB hz (cutSlotOrder m n))
  have he : (unitScalarTerm K (cutSlotOrder m n) (Fin.append c e) (Fin.append x y) ∘ T) =
      fun ab => complexJet K
       ((polydiscDirections (Function.Embedding.refl (Fin m)) ab.1).map (leftPad (n := n)) ++
        (polydiscDirections (Function.Embedding.refl (Fin n)) ab.2).map (rightPad (m := m)))
        (Fin.append c e) * (normalizedMonomial ab.1 x c * normalizedMonomial ab.2 y e) := by
    funext ab
    exact unitScalarTerm_cut K c x e y ab.1 ab.2
  rwa [he] at h

#print axioms unit_polydisc_cut_hasSum
end OSWPointJetsComplex


noncomputable section
open Filter Set
open scoped InnerProductSpace BigOperators Topology
namespace OSWPointTaylorSeries
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev MultiIndex (d : ℕ) := Fin d → ℕ

def deg {d : ℕ} (a : MultiIndex d) : ℕ := ∑ i, a i

def monomial {d : ℕ} (a : MultiIndex d) (z : Fin d → ℂ) : ℂ :=
  ∏ i, z i ^ a i

def jetSum {d : ℕ} (c : MultiIndex d → H) (z : Fin d → ℂ) : H :=
  ∑' a, monomial a z • c a

private theorem summable_coordinate_geometric {d : ℕ} (r : Fin d → ℝ)
    (hr₀ : ∀ i, 0 ≤ r i) (hr : ∀ i, r i < 1) :
    Summable (fun a : MultiIndex d => ∏ i, r i ^ a i) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d+1) => ℕ)
    let w (a : MultiIndex d) := ∏ i, r i.succ ^ a i
    have hw := ih (fun i => r i.succ) (fun i => hr₀ _) (fun i => hr _)
    apply e.summable_iff.mp
    have hE : (fun p : ℕ × MultiIndex d => ∏ i, r i ^ e p i) =
        fun p => r 0 ^ p.1 * w p.2 := by
      funext p
      rw [Fin.prod_univ_succ]
      rfl
    change Summable (fun p : ℕ × MultiIndex d => ∏ i, r i ^ e p i)
    rw [hE]
    have hnn (p : ℕ × MultiIndex d) : 0 ≤ r 0^p.1 * w p.2 :=
      mul_nonneg (pow_nonneg (hr₀ 0) _) (Finset.prod_nonneg (fun i _ => pow_nonneg (hr₀ i.succ) _))
    refine (summable_prod_of_nonneg hnn).mpr ⟨fun k : ℕ => hw.mul_left (r 0 ^ k),?_⟩
    have he (k : ℕ) : (∑' a, r 0 ^ k * w a) = r 0 ^ k * ∑' a, w a := tsum_mul_left
    simp_rw [he]
    exact (summable_geometric_of_lt_one (hr₀ 0) (hr 0)).mul_right _

private theorem summable_degree_geometric {d : ℕ} {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) :
    Summable (fun a : MultiIndex d => r ^ deg a) := by
  simpa only [deg,Finset.prod_pow_eq_pow_sum] using
    summable_coordinate_geometric (fun _ : Fin d => r) (fun _ => hr₀) (fun _ => hr)

private theorem monomial_norm_le {d : ℕ} (a : MultiIndex d) {z : Fin d → ℂ} {r : ℝ}
    (_hr : 0 ≤ r) (hz : ‖z‖ ≤ r) : ‖monomial a z‖ ≤ r ^ deg a := by
  rw [monomial,norm_prod,deg,← Finset.prod_pow_eq_pow_sum]
  simp_rw [norm_pow]
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ i).trans hz) _

/-- A uniform Cauchy bound on the rescaled actual Hilbert Taylor jets
implies absolute norm summability on every smaller open polydisc. -/
theorem jetSum_summable {d : ℕ} (c : MultiIndex d → H) {C : ℝ}
    (_hC : 0 ≤ C) (hc : ∀ a, ‖c a‖ ≤ C) {z : Fin d → ℂ} (hz : ‖z‖ < 1) :
    Summable (fun a => monomial a z • c a) := by
  apply Summable.of_norm
  refine ((summable_degree_geometric (norm_nonneg z) hz).mul_left C).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun a => ?_)
  rw [norm_smul,mul_comm C]
  exact mul_le_mul (monomial_norm_le a (norm_nonneg z) le_rfl) (hc a)
    (norm_nonneg _) (pow_nonneg (norm_nonneg z) _)

private def monomialDerivative {d : ℕ} (a : MultiIndex d) (z : Fin d → ℂ) :
    (Fin d → ℂ) →L[ℂ] ℂ :=
  ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, z j ^ a j) •
    (((a i : ℂ) * z i ^ (a i - 1)) • ContinuousLinearMap.proj i)

private theorem hasFDerivAt_monomial {d : ℕ} (a : MultiIndex d) (z : Fin d → ℂ) :
    HasFDerivAt (monomial a) (monomialDerivative a z) z := by
  have h (i : Fin d) : HasFDerivAt (fun q : Fin d → ℂ => q i ^ a i)
      (((a i : ℂ) * z i ^ (a i-1)) • (ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ)) z := by
    let L : (Fin d → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have hL : HasFDerivAt L L z := L.hasFDerivAt
    simpa only [L,nsmul_eq_mul,ContinuousLinearMap.proj_apply] using hL.pow (a i)
  exact HasFDerivAt.finsetProd (fun i _ => h i)

private theorem monomialDerivative_norm_le {d : ℕ} (a : MultiIndex d)
    {z : Fin d → ℂ} {r : ℝ} (hr : 0 < r) (hz : ‖z‖ ≤ r) :
    ‖monomialDerivative a z‖ ≤ (deg a : ℝ) * r ^ (deg a-1) := by
  classical
  calc
    _ ≤ ∑ i : Fin d, ‖(∏ j ∈ Finset.univ.erase i, z j ^ a j) •
        (((a i : ℂ)*z i ^ (a i-1)) • (ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin d, (a i : ℝ)*r^(deg a-1) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,norm_smul,norm_mul,Complex.norm_natCast,norm_pow,norm_prod]
      simp_rw [norm_pow]
      by_cases h0 : a i = 0
      · simp [h0]
      have hd : (∑ j ∈ Finset.univ.erase i, a j) + (a i-1) = deg a-1 := by
        have ha := Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
        unfold deg
        omega
      have hP : (∏ j ∈ Finset.univ.erase i, ‖z j‖ ^ a j) ≤
          r^(∑ j ∈ Finset.univ.erase i, a j) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ j).trans hz) _)
      have hZ := pow_le_pow_left₀ (norm_nonneg (z i)) ((norm_le_pi_norm _ i).trans hz) (a i-1)
      have hL : ‖(ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ)‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro q
        simpa only [ContinuousLinearMap.proj_apply,one_mul] using norm_le_pi_norm q i
      calc
        _ ≤ r^(∑ j ∈ Finset.univ.erase i, a j)*(((a i : ℝ)*r^(a i-1))*1) := by
          gcongr
        _ = (a i : ℝ)*r^(deg a-1) := by rw [mul_one,← hd,pow_add]; ring
    _ = _ := by rw [← Finset.sum_mul,deg,Nat.cast_sum]

/-- Actual Fréchet holomorphy, using the summed mixed-coordinate
derivatives on a smaller genuine polydisc; separate holomorphy is not
assumed to be joint holomorphy. -/
theorem jetSum_holomorphic {d : ℕ} (c : MultiIndex d → H) {C : ℝ}
    (hC : 0 ≤ C) (hc : ∀ a, ‖c a‖ ≤ C) {z : Fin d → ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (jetSum c) z := by
  obtain ⟨r,hzr,hrs⟩ := exists_between hz
  obtain ⟨s,hrs',hs⟩ := exists_between hrs
  have hr : 0 < r := (norm_nonneg z).trans_lt hzr
  have hs₀ : 0 < s := hr.trans hrs'
  let b := r/s
  have hb : 0 ≤ b := div_nonneg hr.le hs₀.le
  have hb₁ : ‖b‖ < 1 := by
    rw [Real.norm_of_nonneg hb]
    exact (div_lt_one hs₀).2 hrs'
  have hSum : Summable (fun n : ℕ => (n:ℝ)*b^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hb₁
  let B := ∑' n : ℕ, (n:ℝ)*b^n
  have hB : 0 ≤ B := tsum_nonneg (fun _ => by positivity)
  have hBpow (n : ℕ) : (n:ℝ)*r^(n-1) ≤ (B/r)*s^n := by
    by_cases hn : n = 0
    · subst n
      exact (by simpa using div_nonneg hB hr.le)
    have hbound : (n:ℝ)*b^n ≤ B :=
      hSum.le_tsum n (fun _ _ => by positivity)
    have hpow : r^(n-1)*r = r^n := by
      rw [← pow_succ]
      congr 1
      omega
    have he : (n:ℝ)*r^n ≤ B*s^n := by
      dsimp only [b] at hbound
      rw [div_pow,← mul_div_assoc] at hbound
      exact (div_le_iff₀ (pow_pos hs₀ _)).1 hbound
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hr).2
    rw [mul_assoc,hpow]
    exact he
  let U := Metric.ball (0 : Fin d → ℂ) r
  have hS : Summable (fun a : MultiIndex d => (C*(B/r))*s^(deg a)) :=
    (summable_degree_geometric (d := d) hs₀.le hs).mul_left (C*(B/r))
  have hZ : z ∈ U := by simpa [U,dist_zero_right] using hzr
  have h0 : (0 : Fin d → ℂ) ∈ U := Metric.mem_ball_self hr
  refine (hasFDerivAt_tsum_of_isPreconnected (x₀ := 0) hS Metric.isOpen_ball
    (convex_ball (0 : Fin d → ℂ) r).isPreconnected
    (fun a w _ => (hasFDerivAt_monomial a w).smul_const (c a)) ?_ h0
    (jetSum_summable c hC hc (by simp)) hZ).differentiableAt
  intro a w hw
  have hw' : ‖w‖ ≤ r := (show ‖w‖ < r by simpa [U,dist_zero_right] using hw).le
  calc
    _ ≤ ((deg a : ℝ)*r^(deg a-1))*C := by
      have h₁ : ‖(monomialDerivative a w).smulRight (c a)‖ ≤ ‖monomialDerivative a w‖*‖c a‖ := by
        apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro x
        rw [ContinuousLinearMap.smulRight_apply,norm_smul]
        exact (mul_le_mul_of_nonneg_right ((monomialDerivative a w).le_opNorm x) (norm_nonneg _)).trans_eq
          (by ring)
      exact h₁.trans
        (mul_le_mul (monomialDerivative_norm_le a hr hw') (hc a) (norm_nonneg _) (by positivity))
    _ ≤ ((B/r)*s^(deg a))*C := mul_le_mul_of_nonneg_right (hBpow (deg a)) hC
    _ = (C*(B/r))*s^(deg a) := by ring

omit [CompleteSpace H] in
/-- The exact twice-summed Gram is valid for norm-convergent Hilbert
series, retaining conjugation on the left component. -/
theorem inner_jetSum {d e : ℕ} (c : MultiIndex d → H) (f : MultiIndex e → H)
    {z : Fin d → ℂ} {w : Fin e → ℂ}
    (hz : Summable (fun a => monomial a z • c a))
    (hw : Summable (fun b => monomial b w • f b)) :
    inner ℂ (jetSum c z) (jetSum f w) = ∑' a, ∑' b,
      star (monomial a z)*monomial b w*inner ℂ (c a) (f b) := by
  have hLeft := (innerSLFlip ℂ (jetSum f w)).map_tsum hz
  rw [jetSum] at hLeft ⊢
  refine hLeft.trans ?_
  apply tsum_congr
  intro a
  have hRight := (innerSL ℂ (monomial a z • c a)).map_tsum hw
  refine hRight.trans ?_
  apply tsum_congr
  intro b
  simp only [innerSL_apply_apply,inner_smul_left,inner_smul_right,starRingEnd_apply]
  ring

#print axioms jetSum_summable
#print axioms jetSum_holomorphic
#print axioms inner_jetSum
end OSWPointTaylorSeries

noncomputable section
open Set Filter
open scoped Topology BigOperators InnerProductSpace
open OSWPointTaylorSeries
namespace OSWPointJetsComplex

section ActualMixedRestriction

variable {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]

private theorem realJet_eq_kernelJet (K : E×E → ℂ) (ds : List (E×E)) :
    realJet K ds = OSWPointJets.kernelJet K ds := by
  induction ds with
  | nil => rfl
  | cons e es ih =>
    simp only [realJet,OSWPointJets.kernelJet,ih]
    rfl

private theorem realJet_eqOn {U : Set (E×E)} (hU : IsOpen U)
    {K L : E×E → ℂ} (h : EqOn K L U) (ds : List (E×E)) :
    EqOn (realJet K ds) (realJet L ds) U := by
  induction ds with
  | nil => exact h
  | cons e es ih =>
    intro p hp
    have he : realJet K es =ᶠ[𝓝 p] realJet L es := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact ih hq
    rw [realJet,realJet,realPartial,realPartial,he.fderiv_eq]

/-- Actual complex mixed Gram coefficients are the inner products of
the strong real OS state jets on every genuinely contained doubled
chart. The affine map is the real restriction of that chart: no
independent positivity or artificial complex point state is assumed. -/
theorem actual_cut_complexJet_eq_stateGram (I : E×E →L[ℝ] W) (c : W)
    {S : Set W} (hS : IsOpen S) {K : W → ℂ} (hK : AnalyticOnNhd ℂ K S)
    {U : Set E} (hU : IsOpen U) {u v : E → H}
    (hGram : AnalyticOnNhd ℝ (OSWPointJets.stateGram u v) (U ×ˢ U))
    (hu : AnalyticOnNhd ℝ (OSWPointJets.stateGram u u) (U ×ˢ U))
    (hv : AnalyticOnNhd ℝ (OSWPointJets.stateGram v v) (U ×ˢ U))
    (hIn : ∀ p ∈ U ×ˢ U, I p+c ∈ S)
    (hEq : EqOn (fun p => K (I p+c)) (OSWPointJets.stateGram u v) (U ×ˢ U))
    (ds es : List E) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    complexJet K (((ds.map fun e => (e,0)) ++ (es.map fun e => (0,e))).map I) (I (x,y)+c) =
      inner ℂ (OSWPointJets.stateJet u ds x) (OSWPointJets.stateJet v es y) := by
  let L : List (E×E) := (ds.map fun e => (e,0)) ++ (es.map fun e => (0,e))
  have hxy : (x,y) ∈ U ×ˢ U := ⟨hx,hy⟩
  change complexJet K (L.map I) (I (x,y)+c) = _
  have hA := realJet_affine_eq_complexJet I c hS hK L (hIn (x,y) hxy)
  change realJet (fun p => K (I p+c)) L (x,y) =
    complexJet K (L.map I) (I (x,y)+c) at hA
  rw [← hA,realJet_eqOn (hU.prod hU) hEq L hxy,realJet_eq_kernelJet]
  exact (OSWPointJets.stateGram_jet_eq hU hGram hu hv ds es hxy).symm

end ActualMixedRestriction

section ActualDoubleSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def factorialProduct {d : ℕ} (a : Fin d → ℕ) : ℝ :=
  ∏ i, ((a i).factorial : ℝ)

private theorem factorialProduct_pos {d : ℕ} (a : Fin d → ℕ) :
    0 < factorialProduct a := by unfold factorialProduct; positivity

private theorem normalizedMonomial_center_zero {d : ℕ} (a : Fin d → ℕ) (z : Fin d → ℂ) :
    normalizedMonomial a z 0 = monomial a z / (factorialProduct a : ℂ) := by
  simp only [normalizedMonomial,monomial,factorialProduct,Pi.zero_apply,sub_zero,
    Finset.prod_div_distrib,Complex.ofReal_prod,Complex.ofReal_natCast]

private theorem monomial_point_conj {d : ℕ} (a : Fin d → ℕ) (z : Fin d → ℂ) :
    monomial a (fun i => star (z i)) = star (monomial a z) := by
  unfold monomial
  change (∏ i, ((starRingEnd ℂ) (z i))^(a i)) = (starRingEnd ℂ) _
  rw [map_prod]
  simp only [map_pow]

/-- The exact doubled-packet scalar Taylor expansion is the full norm
sum Gram of the actual strong-state coefficients. The only coefficient
input is their equality with mixed scalar jets, as supplied by the
real-restriction theorem on one concrete doubled chart. -/
theorem actual_cut_vector_series_gram {m n : ℕ} {U : Set (Fin (m+n) → ℂ)}
    (hU : IsOpen U) {K : (Fin (m+n) → ℂ) → ℂ} (hK : AnalyticOnNhd ℂ K U)
    (hB : polyBox (0 : Fin (m+n) → ℂ) (fun _ => 1) ⊆ U)
    (u : (Fin m → ℕ) → H) (v : (Fin n → ℕ) → H)
    (hCoeff : ∀ (a : Fin m → ℕ) (b : Fin n → ℕ),
      complexJet K
       ((polydiscDirections (Function.Embedding.refl (Fin m)) a).map (leftPad (n := n)) ++
        (polydiscDirections (Function.Embedding.refl (Fin n)) b).map (rightPad (m := m)))
        0 = inner ℂ (u a) (v b))
    {z : Fin m → ℂ} {w : Fin n → ℂ} (hz₀ : ∀ i, ‖z i‖ < 1) (hw₀ : ∀ i, ‖w i‖ < 1)
    (hz : Summable (fun a => monomial a z • ((1/(factorialProduct a:ℂ)) • u a)))
    (hw : Summable (fun b => monomial b w • ((1/(factorialProduct b:ℂ)) • v b))) :
    inner ℂ (jetSum (fun a => (1/(factorialProduct a:ℂ)) • u a) z)
       (jetSum (fun b => (1/(factorialProduct b:ℂ)) • v b) w) =
      K (Fin.append (fun i => star (z i)) w) := by
  let V (a : Fin m → ℕ) := (1/(factorialProduct a:ℂ)) • u a
  let W (b : Fin n → ℕ) := (1/(factorialProduct b:ℂ)) • v b
  let P (ab : (Fin m → ℕ) × (Fin n → ℕ)) : ℂ :=
    star (monomial ab.1 z) * monomial ab.2 w * inner ℂ (V ab.1) (W ab.2)
  have hzero : Fin.append (0 : Fin m → ℂ) (0 : Fin n → ℂ) = 0 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  have hB' : polyBox (Fin.append (0 : Fin m → ℂ) (0 : Fin n → ℂ)) (fun _ => 1) ⊆ U := by rwa [hzero]
  have h := unit_polydisc_cut_hasSum hU hK hB'
    (x := fun i => star (z i)) (y := w)
    (fun i => by simpa only [Pi.zero_apply,sub_zero,norm_star] using hz₀ i)
    (fun i => by simpa only [Pi.zero_apply,sub_zero] using hw₀ i)
  let S (ab : (Fin m → ℕ) × (Fin n → ℕ)) : ℂ :=
    complexJet K
       ((polydiscDirections (Function.Embedding.refl (Fin m)) ab.1).map (leftPad (n := n)) ++
        (polydiscDirections (Function.Embedding.refl (Fin n)) ab.2).map (rightPad (m := m)))
        (Fin.append (0 : Fin m → ℂ) (0 : Fin n → ℂ)) *
       (normalizedMonomial ab.1 (fun i => star (z i)) 0 * normalizedMonomial ab.2 w 0)
  have hh : HasSum S (K (Fin.append (fun i => star (z i)) w)) := h
  have hSP : S = P := by
    funext ab
    have hInv (r : ℝ) : star (1/(r:ℂ)) = 1/(r:ℂ) := by
      rw [star_div₀,star_one]
      change (1 : ℂ) / ((starRingEnd ℂ) (r:ℂ)) = 1/(r:ℂ)
      rw [Complex.conj_ofReal]
    simp only [S,hzero,hCoeff,normalizedMonomial_center_zero,monomial_point_conj,P,V,W,
      inner_smul_left,inner_smul_right,starRingEnd_apply,hInv]
    ring
  have hSum : HasSum P (K (Fin.append (fun i => star (z i)) w)) := hSP ▸ hh
  have hFiber (a : Fin m → ℕ) : Summable (fun b => P (a,b)) := by
    have hL := (innerSL ℂ (monomial a z • V a)).summable (show Summable (fun b => monomial b w • W b) from hw)
    convert hL using 1
    funext b
    simp only [Function.comp_apply,P,innerSL_apply_apply,inner_smul_left,inner_smul_right,starRingEnd_apply]
    ring
  calc
    _ = ∑' a, ∑' b, P (a,b) := inner_jetSum V W hz hw
    _ = ∑' ab, P ab := (hSum.summable.tsum_prod' hFiber).symm
    _ = _ := hSum.tsum_eq

end ActualDoubleSum
#print axioms actual_cut_complexJet_eq_stateGram
#print axioms actual_cut_vector_series_gram
end OSWPointJetsComplex


noncomputable section
open Set Filter
open scoped Topology BigOperators InnerProductSpace
open OSWPointTaylorSeries
namespace OSWPointJetsComplex

private def realCoordinates (d : ℕ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

private def realPair (d : ℕ) : ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin (d+d) → ℂ) :=
  ContinuousLinearMap.pi fun j => Fin.addCases
    (fun i => (ContinuousLinearMap.proj i).comp
      ((realCoordinates d).comp (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ))))
    (fun i => (ContinuousLinearMap.proj i).comp
      ((realCoordinates d).comp (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)))) j

@[simp] private theorem realCoordinates_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    realCoordinates d x i = (x i : ℂ) := rfl

private theorem realPair_append {d : ℕ} (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    realPair d p = Fin.append (realCoordinates d p.1) (realCoordinates d p.2) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [realPair,ContinuousLinearMap.pi_apply,Fin.addCases_left,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply,Fin.append_left]
    rfl
  · simp only [realPair,ContinuousLinearMap.pi_apply,Fin.addCases_right,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply,Fin.append_right]
    rfl

private def realStep {d : ℕ} (i : Fin d) : Fin d → ℝ :=
  fun j => if j = i then 1 else 0

private theorem realCoordinate_step {d : ℕ} (i : Fin d) :
    realCoordinates d (realStep i) = coordinateStep i := by
  funext j
  by_cases h : j = i <;> simp [realStep,coordinateStep,h]

private def realDirections {d : ℕ} (a : Fin d → ℕ) : List (Fin d → ℝ) :=
  ((List.ofFn fun i => List.replicate (a i) (realStep i)).reverse).flatten

private theorem mapped_realDirections {d : ℕ} {Y : Type*} (f : (Fin d → ℝ) → Y) (a : Fin d → ℕ) :
    (realDirections a).map f =
      ((List.ofFn fun i => List.replicate (a i) (f (realStep i))).reverse).flatten := by
  simp only [realDirections,map_flatten_for_dirs,List.map_reverse,List.map_ofFn,
    Function.comp_def,List.map_replicate]

private def leftEmbedding (d : ℕ) : Fin d ↪ Fin (d+d) :=
  ⟨Fin.castAdd d, fun _ _ h => Fin.ext (congrArg (fun j : Fin (d+d) => j.val) h)⟩

private theorem realPair_dirs_left {d : ℕ} (a : Fin d → ℕ) :
    ((realDirections a).map fun e => (e,0)).map (realPair d) =
      (polydiscDirections (Function.Embedding.refl (Fin d)) a).map (leftPad (n := d)) := by
  rw [List.map_map,mapped_realDirections,map_polydiscDirections]
  simp [Function.comp_def,realPair_append,realCoordinate_step,leftPad]

private theorem realPair_dirs_right {d : ℕ} (a : Fin d → ℕ) :
    ((realDirections a).map fun e => (0,e)).map (realPair d) =
      (polydiscDirections (Function.Embedding.refl (Fin d)) a).map (rightPad (m := d)) := by
  rw [List.map_map,mapped_realDirections,map_polydiscDirections]
  simp [Function.comp_def,realPair_append,realCoordinate_step,rightPad]

private theorem realPair_dirs_leftOnly {d : ℕ} (a : Fin d → ℕ) :
    ((realDirections a).map fun e => (e,0)).map (realPair d) =
      polydiscDirections (leftEmbedding d) a := by
  rw [realPair_dirs_left,map_polydiscDirections,polydiscDirections_by_slots]
  have hs (i : Fin d) : leftPad (n := d) (coordinateStep i) =
      coordinateStep ((leftEmbedding d) i) := (coordinateStep_leftPad i).symm
  simp only [Function.Embedding.refl_apply,hs]

private theorem realPair_frozen_left {d : ℕ} (x y : Fin d → ℝ) :
    freezeCoords (leftEmbedding d) 0 (realPair d (x,y)) = realPair d (0,y) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have hi : Fin.castAdd d i ∈ range (leftEmbedding d) := ⟨i,rfl⟩
    simp [freezeCoords,hi,realPair_append,Fin.append_left]
  · have hi : Fin.natAdd d i ∉ range (leftEmbedding d) := by
      rintro ⟨j,h⟩
      have hh := congrArg Fin.val h
      change j.val = d+i.val at hh
      omega
    rw [freezeCoords,if_neg hi]
    simp only [realPair_append,Fin.append_right]

private theorem realCoord_norm_lt {d : ℕ} {x : Fin d → ℝ} (hx : ‖x‖ < 1) :
    ‖realCoordinates d x‖ < 1 := by
  apply (pi_norm_lt_iff (x := realCoordinates d x) (by norm_num : (0:ℝ)<1)).2
  intro i
  simpa only [realCoordinates_apply,Complex.norm_real] using (norm_le_pi_norm x i).trans_lt hx

private theorem realPair_box {d : ℕ} {x y : Fin d → ℝ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ∀ i, ‖realPair d (x,y) i - (0 : Fin (d+d) → ℂ) i‖ < 1 := by
  intro j
  rw [realPair_append]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [Pi.zero_apply,sub_zero,Fin.append_left,realCoordinates_apply,Complex.norm_real]
      using (norm_le_pi_norm x i).trans_lt hx
  · simpa only [Pi.zero_apply,sub_zero,Fin.append_right,realCoordinates_apply,Complex.norm_real]
      using (norm_le_pi_norm y i).trans_lt hy

private theorem star_realCoord {d : ℕ} (x : Fin d → ℝ) :
    (fun i => star (realCoordinates d x i)) = realCoordinates d x := by
  funext i
  rw [realCoordinates_apply]
  exact Complex.conj_ofReal (x i)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Local complexification of the very same real state, with no change of
Hilbert space and no new positive kernel assumption. The first identity
is on the real states, not just an isometry between two sets of states.
The second identity uses the whole double chart. -/
theorem actual_real_state_polydisc_continuation {d : ℕ} (v : (Fin d → ℝ) → H)
    {U : Set (Fin (d+d) → ℂ)} (hU : IsOpen U) {K : (Fin (d+d) → ℂ) → ℂ}
    (hA : AnalyticOnNhd ℂ K U) (hBox : polyBox 0 (fun _ => 1) ⊆ U) {M : ℝ}
    (hM : 0 ≤ M) (hBound : ∀ q ∈ polyBox 0 (fun _ => 1), ‖K q‖ ≤ M)
    (hGram : ∀ x y : Fin d → ℝ, ‖x‖ < 1 → ‖y‖ < 1 →
      K (realPair d (x,y)) = inner ℂ (v x) (v y)) :
    ∃ W : (Fin d → ℂ) → H, DifferentiableOn ℂ W {z | ‖z‖ < 1} ∧
      (∀ x : Fin d → ℝ, ‖x‖ < 1 → W (realCoordinates d x) = v x) ∧
      (∀ z w, ‖z‖ < 1 → ‖w‖ < 1 →
        inner ℂ (W z) (W w) = K (Fin.append (fun i => star (z i)) w)) ∧
      (∀ z, ‖z‖ < 1 → ‖W z‖ ≤ Real.sqrt M) := by
  let R : Set (Fin d → ℝ) := {x | ‖x‖ < 1}
  have hR : IsOpen R := isOpen_lt continuous_norm continuous_const
  have hzero : (0 : Fin d → ℝ) ∈ R := by simp [R]
  have hB (p : (Fin d → ℝ) × (Fin d → ℝ)) (hp : p ∈ R ×ˢ R) :
      realPair d p ∈ U :=
    hBox (fun i => (realPair_box hp.1 hp.2 i).le)
  have hG : AnalyticOnNhd ℝ (OSWPointJets.stateGram v v) (R ×ˢ R) := by
    intro p hp
    have hka : AnalyticAt ℝ K (realPair d p) := (hA _ (hB p hp)).restrictScalars
    apply (hka.comp ((realPair d).analyticAt p)).congr
    filter_upwards [(hR.prod hR).mem_nhds hp] with q hq
    rcases q with ⟨x,y⟩
    exact hGram x y hq.1 hq.2
  have hCoeff' (a b : Fin d → ℕ) (x y : Fin d → ℝ) (hx : x ∈ R) (hy : y ∈ R) :
      complexJet K
        (((realDirections a).map fun e => (e,0)).map (realPair d) ++
         ((realDirections b).map fun e => (0,e)).map (realPair d)) (realPair d (x,y)) =
        inner ℂ (OSWPointJets.stateJet v (realDirections a) x)
          (OSWPointJets.stateJet v (realDirections b) y) := by
    have hGpt := actual_cut_complexJet_eq_stateGram (realPair d) 0 hU hA hR hG hG hG
      (fun p hp => by rw [add_zero]; exact hB p hp)
      (fun p hp => by
        rcases p with ⟨x,y⟩
        simpa only [add_zero,OSWPointJets.stateGram] using hGram x y hp.1 hp.2)
      (realDirections a) (realDirections b) hx hy
    simpa only [List.map_append,add_zero] using hGpt
  let u (a : Fin d → ℕ) := OSWPointJets.stateJet v (realDirections a) 0
  let c (a : Fin d → ℕ) := (1/(factorialProduct a:ℂ)) • u a
  have hCoeff (a b : Fin d → ℕ) :
      complexJet K
       ((polydiscDirections (Function.Embedding.refl (Fin d)) a).map (leftPad (n := d)) ++
        (polydiscDirections (Function.Embedding.refl (Fin d)) b).map (rightPad (m := d))) 0 =
        inner ℂ (u a) (u b) := by
    simpa only [realPair_dirs_left,realPair_dirs_right,Prod.mk_zero_zero,map_zero,u]
      using hCoeff' a b 0 0 hzero hzero
  have coeffNorm (a : Fin d → ℕ) : ‖c a‖ ≤ Real.sqrt M := by
    have hC := unit_coordinate_bound hU hA hBox
      (show (0 : Fin (d+d) → ℂ) ∈ polyBox 0 (fun _ => 1) from fun i => by simp)
      hBound (cutSlotOrder d d) (Fin.append a a)
    have hFreeze : freezeCoords (cutSlotOrder d d) 0 0 = (0 : Fin (d+d) → ℂ) := by
      funext i; simp [freezeCoords]
    rw [polydiscDirections_cut,hFreeze,hCoeff,inner_self_eq_norm_sq_to_K,norm_pow] at hC
    change ‖((‖u a‖ : ℝ) : ℂ)‖^2 ≤ _ at hC
    rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),Fin.prod_univ_add] at hC
    have hScaled : ‖u a‖^2 ≤ M*(factorialProduct a)^2 := by
      simpa only [Fin.append_left,Fin.append_right,factorialProduct,pow_two] using hC
    have hq := factorialProduct_pos a
    change ‖(1/(factorialProduct a:ℂ)) • u a‖ ≤ Real.sqrt M
    rw [norm_smul,norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg hq.le,
      one_div,mul_comm,← div_eq_mul_inv]
    apply (div_le_iff₀ hq).2
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hM]
    exact hScaled
  let W := jetSum c
  have hS {z : Fin d → ℂ} (hz : ‖z‖ < 1) :
      Summable (fun a => monomial a z • c a) :=
    jetSum_summable c (Real.sqrt_nonneg M) coeffNorm hz
  have hComplex (z w : Fin d → ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
      inner ℂ (W z) (W w) = K (Fin.append (fun i => star (z i)) w) :=
    actual_cut_vector_series_gram hU hA hBox u u hCoeff
      (fun i => (norm_le_pi_norm z i).trans_lt hz) (fun i => (norm_le_pi_norm w i).trans_lt hw)
      (hS hz) (hS hw)
  have hRealSelf (x : Fin d → ℝ) (hx : ‖x‖ < 1) :
      inner ℂ (W (realCoordinates d x)) (W (realCoordinates d x)) = inner ℂ (v x) (v x) := by
    rw [hComplex _ _ (realCoord_norm_lt hx) (realCoord_norm_lt hx),star_realCoord]
    simpa only [realPair_append] using hGram x x hx hx
  refine ⟨W,fun z hz => (jetSum_holomorphic c (Real.sqrt_nonneg M) coeffNorm hz).differentiableWithinAt,
    ?_, hComplex,?_⟩
  · intro x hx
    have hScalar := unit_polydisc_hasSum hU hA hBox (realPair_box hx hx) (leftEmbedding d)
    have hAt (a : Fin d → ℕ) :
        complexJet K (polydiscDirections (leftEmbedding d) a) (realPair d (0,x)) =
          inner ℂ (u a) (v x) := by
      have hJ := hCoeff' a (0 : Fin d → ℕ) 0 x hzero hx
      have hDirs0 : realDirections (0 : Fin d → ℕ) = [] := by simp [realDirections]
      simpa only [hDirs0,List.map_nil,List.append_nil,realPair_dirs_leftOnly,OSWPointJets.stateJet,u]
        using hJ
    let z := realCoordinates d x
    have hTerm : unitScalarTerm K (leftEmbedding d) 0 (realPair d (x,x)) =
        fun a => inner ℂ (monomial a z • c a) (v x) := by
      funext a
      have hmono : (∏ j, ((realPair d (x,x)) ((leftEmbedding d) j) - (0 : Fin (d+d) → ℂ) ((leftEmbedding d) j))^(a j) / ((a j).factorial : ℂ)) =
          normalizedMonomial a z 0 := by
        apply Finset.prod_congr rfl
        intro j _
        change ((realPair d (x,x)) (Fin.castAdd d j) - (0 : Fin (d+d) → ℂ) (Fin.castAdd d j))^(a j) /
          ((a j).factorial : ℂ) = (z j - (0 : Fin d → ℂ) j)^(a j) / ((a j).factorial : ℂ)
        rw [realPair_append,Fin.append_left]
        simp [z]
      have hs (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
      have hinv (r : ℝ) : star (1/(r:ℂ)) = 1/(r:ℂ) := by rw [star_div₀,star_one,hs]
      have hzStar : star (monomial a z) = monomial a z :=
        (monomial_point_conj a z).symm.trans (congrArg (monomial a) (star_realCoord x))
      rw [unitScalarTerm,realPair_frozen_left,hAt,hmono,normalizedMonomial_center_zero]
      simp only [c,inner_smul_left,starRingEnd_apply,hinv,hzStar]
      ring
    have hCross : inner ℂ (W z) (v x) = inner ℂ (v x) (v x) := by
      rw [hTerm] at hScalar
      have hm := (innerSLFlip ℂ (v x)).map_tsum (hS (realCoord_norm_lt hx))
      exact hm.trans (hScalar.tsum_eq.trans (hGram x x hx hx))
    have hCross' : inner ℂ (v x) (W z) = inner ℂ (v x) (v x) := by
      have hh := congrArg (star : ℂ → ℂ) hCross
      change (starRingEnd ℂ) (inner ℂ (W z) (v x)) =
        (starRingEnd ℂ) (inner ℂ (v x) (v x)) at hh
      simpa only [inner_conj_symm] using hh
    have hSelf' : inner ℂ (W z) (W z) = inner ℂ (v x) (v x) := hRealSelf x hx
    have hDiff : inner ℂ (W z-v x) (W z-v x) = 0 := by
      simp only [inner_sub_left,inner_sub_right,hSelf',hCross,hCross',sub_self]
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp hDiff)
  · intro z hz
    have hb : Fin.append (fun i => star (z i)) z ∈ polyBox 0 (fun _ => 1) := by
      intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa only [Pi.zero_apply,sub_zero,Fin.append_left,norm_star] using (norm_le_pi_norm z i).trans hz.le
      · simpa only [Pi.zero_apply,sub_zero,Fin.append_right] using (norm_le_pi_norm z i).trans hz.le
    have hh := hBound _ hb
    rw [← hComplex z z hz hz,inner_self_eq_norm_sq_to_K,norm_pow] at hh
    change ‖((‖W z‖ : ℝ) : ℂ)‖^2 ≤ M at hh
    rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] at hh
    exact (Real.le_sqrt (norm_nonneg _) hM).2 hh

#print axioms actual_real_state_polydisc_continuation
end OSWPointJetsComplex



noncomputable section
namespace OSWPhysicalChartGlue
open Filter Set Complex
open scoped Topology

def realPoint {d : ℕ} (x : Fin d → ℝ) : Fin d → ℂ := fun i => (x i : ℂ)

def physicalVertical {d : ℕ} (z : Fin d → ℂ) (t : ℂ) : Fin d → ℂ :=
  (fun i => ((z i).re:ℂ)) + t • fun i => ((z i).im:ℂ)

private theorem vertical_analytic {d : ℕ} (z : Fin d → ℂ) (t : ℂ) :
    AnalyticAt ℂ (physicalVertical z) t := by
  let X : ℂ →L[ℂ] (Fin d → ℂ) :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight fun i => ((z i).im:ℂ)
  exact analyticAt_const.add (X.analyticAt t)

private theorem vertical_real {d : ℕ} (z : Fin d → ℂ) (t : ℝ) :
    physicalVertical z (t:ℂ) = realPoint (fun i => (z i).re + t*(z i).im) := by
  funext i
  simp [physicalVertical,realPoint]

@[simp] private theorem vertical_I {d : ℕ} (z : Fin d → ℂ) : physicalVertical z I = z := by
  funext i
  apply Complex.ext
  · simp [physicalVertical,Complex.mul_re]
  · simp [physicalVertical,Complex.mul_im,mul_comm]

/-- An angular chart need not itself be convex in physical coordinates.
A single contained path shrinking every imaginary coordinate together
suffices for the exact identity theorem, also with Hilbert-valued germs. -/
theorem eq_of_real_along_physical_vertical {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] {D : Set (Fin d → ℂ)} (hD : IsOpen D)
    {F G : (Fin d → ℂ) → H} (hF : DifferentiableOn ℂ F D) (hG : DifferentiableOn ℂ G D)
    (hEq : ∀ x : Fin d → ℝ, realPoint x ∈ D → F (realPoint x) = G (realPoint x))
    {z : Fin d → ℂ} (hLine : ∀ t ∈ Icc (0:ℝ) 1, physicalVertical z ((t:ℂ)*I) ∈ D) :
    F z = G z := by
  let p := physicalVertical z
  let V := p ⁻¹' D
  have hV : IsOpen V := hD.preimage (continuous_iff_continuousAt.mpr
    fun t => (vertical_analytic z t).continuousAt)
  let q (t : ℝ) : ℂ := (t:ℂ)*I
  let P := q '' Icc (0:ℝ) 1
  have hP : IsPreconnected P := (convex_Icc (0:ℝ) 1).isPreconnected.image q
    ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
  have hPV : P ⊆ V := by
    rintro _ ⟨t,ht,rfl⟩
    exact hLine t ht
  have h0P : (0:ℂ) ∈ P := ⟨0,by simp,by simp [q]⟩
  have hIP : I ∈ P := ⟨1,by simp,by simp [q]⟩
  let C := connectedComponentIn V 0
  have h0V := hPV h0P
  have hVC : IsOpen C := hV.connectedComponentIn
  have hCV : C ⊆ V := connectedComponentIn_subset _ _
  have h0C : (0:ℂ) ∈ C := mem_connectedComponentIn h0V
  have hIC : I ∈ C := hP.subset_connectedComponentIn h0P hPV hIP
  have hFa : DifferentiableOn ℂ (F ∘ p) C := by
    intro t ht
    exact (((hF (p t) (hCV ht)).differentiableAt (hD.mem_nhds (hCV ht))).comp t
      (vertical_analytic z t).differentiableAt).differentiableWithinAt
  have hGa : DifferentiableOn ℂ (G ∘ p) C := by
    intro t ht
    exact (((hG (p t) (hCV ht)).differentiableAt (hD.mem_nhds (hCV ht))).comp t
      (vertical_analytic z t).differentiableAt).differentiableWithinAt
  let s (n : ℕ) : ℂ := ((1/((n:ℝ)+1):ℝ):ℂ)
  have hS : Tendsto s atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0))
    change Tendsto (Complex.ofReal ∘ fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 (0:ℂ))
    simpa only [Complex.ofReal_zero] using h
  have hCl : (0:ℂ) ∈ closure ({t | (F ∘ p) t = (G ∘ p) t} \ {0}) := by
    apply mem_closure_of_tendsto hS
    filter_upwards [hS.eventually_mem (hV.mem_nhds h0V)] with n hn
    have he : p (s n) = realPoint (fun i => (z i).re + (1/((n:ℝ)+1))*(z i).im) :=
      vertical_real z _
    refine ⟨?_,?_⟩
    · change F (p (s n)) = G (p (s n))
      rw [he]
      exact hEq _ (he ▸ hn)
    · have hn' : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
      simpa only [mem_singleton_iff,s,Complex.ofReal_eq_zero] using hn'.ne'
  have hh := (hFa.analyticOnNhd hVC).eqOn_of_preconnected_of_mem_closure
    (hGa.analyticOnNhd hVC) isPreconnected_connectedComponentIn h0C hCl hIC
  simpa only [Function.comp_apply,p,vertical_I] using hh

def realCenteredDisc {d : ℕ} (c r : Fin d → ℝ) : Set (Fin d → ℂ) :=
  {z | ∀ i, ‖z i-(c i:ℂ)‖ < r i}

theorem realCenteredDisc_open {d : ℕ} (c r : Fin d → ℝ) : IsOpen (realCenteredDisc c r) := by
  change IsOpen {z : Fin d → ℂ | ∀ i, ‖z i-(c i:ℂ)‖ < r i}
  rw [show {z : Fin d → ℂ | ∀ i, ‖z i-(c i:ℂ)‖ < r i} =
      ⋂ i, {z : Fin d → ℂ | ‖z i-(c i:ℂ)‖ < r i} from by ext z; simp]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).sub continuous_const).norm continuous_const

private theorem vertical_dist_real {d : ℕ} (z : Fin d → ℂ) (i : Fin d) (c : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖physicalVertical z ((t:ℂ)*I) i-(c:ℂ)‖ ≤ ‖z i-(c:ℂ)‖ := by
  have hRe : (physicalVertical z ((t:ℂ)*I) i).re = (z i).re := by
    simp [physicalVertical,Complex.mul_re,Complex.mul_im]
  have hIm : (physicalVertical z ((t:ℂ)*I) i).im = t*(z i).im := by
    simp [physicalVertical,Complex.mul_re,Complex.mul_im]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_re,Complex.sub_im,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,hRe,hIm]
  have ht2 : t^2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  nlinarith [mul_le_mul_of_nonneg_right ht2 (sq_nonneg (z i).im)]

theorem realCenteredDisc_vertical {d : ℕ} {c r : Fin d → ℝ} {z : Fin d → ℂ}
    (hz : z ∈ realCenteredDisc c r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    physicalVertical z ((t:ℂ)*I) ∈ realCenteredDisc c r :=
  fun i => (vertical_dist_real z i (c i) ht).trans_lt (hz i)

/-- Two independently sized rescalings of genuine doubled Gram charts
glue on their full intersection by agreement with the original state,
even if neither centre belongs to the other chart. -/
theorem realCenteredDisc_unique {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] {c r e s : Fin d → ℝ}
    {F G : (Fin d → ℂ) → H}
    (hF : DifferentiableOn ℂ F (realCenteredDisc c r))
    (hG : DifferentiableOn ℂ G (realCenteredDisc e s))
    (hEq : ∀ x : Fin d → ℝ, realPoint x ∈ realCenteredDisc c r ∩ realCenteredDisc e s →
      F (realPoint x) = G (realPoint x)) :
    EqOn F G (realCenteredDisc c r ∩ realCenteredDisc e s) := by
  intro z hz
  exact eq_of_real_along_physical_vertical ((realCenteredDisc_open _ _).inter (realCenteredDisc_open _ _))
    (hF.mono inter_subset_left) (hG.mono inter_subset_right) hEq
    (fun t ht => ⟨realCenteredDisc_vertical hz.1 ht,realCenteredDisc_vertical hz.2 ht⟩)

#print axioms eq_of_real_along_physical_vertical
#print axioms realCenteredDisc_unique
end OSWPhysicalChartGlue


noncomputable section
open Set
open scoped Topology BigOperators InnerProductSpace
namespace OSWPointJetsComplex

private def coordinateScale {d : ℕ} (r : Fin d → ℝ) :
    (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun i => (r i : ℂ) • ContinuousLinearMap.proj i

private theorem coordinateScale_apply {d : ℕ} (r : Fin d → ℝ) (z : Fin d → ℂ) (i : Fin d) :
    coordinateScale r z i = (r i:ℂ)*z i := rfl

private def physicalScale {d : ℕ} (c r : Fin d → ℝ) (z : Fin d → ℂ) : Fin d → ℂ :=
  realCoordinates d c + coordinateScale r z

private def physicalUnscale {d : ℕ} (c r : Fin d → ℝ) (z : Fin d → ℂ) : Fin d → ℂ :=
  coordinateScale (fun i => (r i)⁻¹) (z-realCoordinates d c)

@[simp] private theorem physicalScale_apply {d : ℕ} (c r : Fin d → ℝ) (z : Fin d → ℂ) (i : Fin d) :
    physicalScale c r z i = (c i:ℂ)+(r i:ℂ)*z i := rfl

@[simp] private theorem physicalUnscale_apply {d : ℕ} (c r : Fin d → ℝ) (z : Fin d → ℂ) (i : Fin d) :
    physicalUnscale c r z i = (z i-(c i:ℂ))/(r i:ℂ) := by
  change (((r i)⁻¹:ℝ):ℂ)*(z i-(c i:ℂ)) = _
  rw [Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

private theorem scale_unscale {d : ℕ} (c r : Fin d → ℝ) (hr : ∀ i, 0 < r i) (z : Fin d → ℂ) :
    physicalScale c r (physicalUnscale c r z) = z := by
  funext i
  rw [physicalScale_apply,physicalUnscale_apply]
  field_simp [Complex.ofReal_ne_zero.mpr (hr i).ne'] <;> ring

private theorem scale_analytic {d : ℕ} (c r : Fin d → ℝ) (z : Fin d → ℂ) :
    AnalyticAt ℂ (physicalScale c r) z :=
  analyticAt_const.add ((coordinateScale r).analyticAt z)

private theorem unscale_analytic {d : ℕ} (c r : Fin d → ℝ) (z : Fin d → ℂ) :
    AnalyticAt ℂ (physicalUnscale c r) z :=
  ((coordinateScale (fun i => (r i)⁻¹)).analyticAt _).comp
    ((ContinuousLinearMap.id ℂ (Fin d → ℂ)).analyticAt z |>.sub analyticAt_const)

private theorem scale_append {m n : ℕ} (c r : Fin m → ℝ) (e s : Fin n → ℝ)
    (z : Fin m → ℂ) (w : Fin n → ℂ) :
    physicalScale (Fin.append c e) (Fin.append r s) (Fin.append z w) =
      Fin.append (physicalScale c r z) (physicalScale e s w) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp only [physicalScale_apply,Fin.append_left,Fin.append_right]

private theorem scale_star {d : ℕ} (c r : Fin d → ℝ) (z : Fin d → ℂ) :
    physicalScale c r (fun i => star (z i)) = fun i => star (physicalScale c r z i) := by
  funext i
  simp only [physicalScale_apply,star_add,star_mul]
  rw [show star ((c i:ℝ):ℂ) = (c i:ℂ) from Complex.conj_ofReal _,
    show star ((r i:ℝ):ℂ) = (r i:ℂ) from Complex.conj_ofReal _]
  ring

private theorem scale_real {d : ℕ} (c r x : Fin d → ℝ) :
    physicalScale c r (realCoordinates d x) = realCoordinates d (fun i => c i+r i*x i) := by
  funext i
  simp only [physicalScale_apply,realCoordinates_apply,Complex.ofReal_add,Complex.ofReal_mul]

private theorem unscale_real {d : ℕ} (c r x : Fin d → ℝ) :
    physicalUnscale c r (realCoordinates d x) =
      realCoordinates d (fun i => (x i-c i)/r i) := by
  funext i
  simp only [physicalUnscale_apply,realCoordinates_apply,Complex.ofReal_sub,Complex.ofReal_div]

private theorem unscale_norm_iff {d : ℕ} (c r : Fin d → ℝ) (hr : ∀ i, 0 < r i) (z : Fin d → ℂ) :
    ‖physicalUnscale c r z‖ < 1 ↔ z ∈ OSWPhysicalChartGlue.realCenteredDisc c r := by
  rw [pi_norm_lt_iff (by norm_num : (0:ℝ)<1)]
  change (∀ i, ‖physicalUnscale c r z i‖ < 1) ↔ (∀ i, ‖z i-(c i:ℂ)‖ < r i)
  apply forall_congr'
  intro i
  rw [physicalUnscale_apply,norm_div,Complex.norm_real,Real.norm_of_nonneg (hr i).le,
    div_lt_iff₀ (hr i),one_mul]

private theorem scale_disk {d : ℕ} (c r : Fin d → ℝ) (hr : ∀ i, 0 < r i)
    {z : Fin d → ℂ} (hz : ‖z‖ < 1) :
    physicalScale c r z ∈ OSWPhysicalChartGlue.realCenteredDisc c r := by
  intro i
  rw [physicalScale_apply,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hr i).le]
  exact mul_lt_of_lt_one_right (hr i) ((norm_le_pi_norm z i).trans_lt hz)

private theorem scale_closed_disk {d : ℕ} (c r : Fin d → ℝ) (hr : ∀ i, 0 < r i)
    {z : Fin d → ℂ} (hz : z ∈ polyBox 0 (fun _ => 1)) :
    physicalScale c r z ∈ polyBox (realCoordinates d c) r := by
  intro i
  rw [physicalScale_apply,realCoordinates_apply,add_sub_cancel_left,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (hr i).le]
  exact mul_le_of_le_one_right (hr i).le (by simpa only [Pi.zero_apply,sub_zero] using hz i)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The same exact OS-state construction in physical time units, on any
genuine product of closed real-centred discs with strictly positive
and independent coordinate radii. The unscaled scalar kernel is retained. -/
theorem same_OS_state_on_physical_polydisc {d : ℕ} (v : (Fin d → ℝ) → H)
    {U : Set (Fin (d+d) → ℂ)} (hU : IsOpen U)
    {K : (Fin (d+d) → ℂ) → ℂ} (hA : AnalyticOnNhd ℂ K U)
    (c r : Fin d → ℝ) (hr : ∀ i, 0 < r i)
    (hBox : polyBox (realCoordinates (d+d) (Fin.append c c)) (Fin.append r r) ⊆ U)
    {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ q ∈ polyBox (realCoordinates (d+d) (Fin.append c c)) (Fin.append r r), ‖K q‖ ≤ M)
    (hGram : ∀ x y : Fin d → ℝ,
      realCoordinates d x ∈ OSWPhysicalChartGlue.realCenteredDisc c r →
      realCoordinates d y ∈ OSWPhysicalChartGlue.realCenteredDisc c r →
      K (realPair d (x,y)) = inner ℂ (v x) (v y)) :
    ∃ W : (Fin d → ℂ) → H, DifferentiableOn ℂ W (OSWPhysicalChartGlue.realCenteredDisc c r) ∧
      (∀ x : Fin d → ℝ, realCoordinates d x ∈ OSWPhysicalChartGlue.realCenteredDisc c r →
        W (realCoordinates d x) = v x) ∧
      (∀ z w, z ∈ OSWPhysicalChartGlue.realCenteredDisc c r →
        w ∈ OSWPhysicalChartGlue.realCenteredDisc c r →
        inner ℂ (W z) (W w) = K (Fin.append (fun i => star (z i)) w)) ∧
      (∀ z ∈ OSWPhysicalChartGlue.realCenteredDisc c r, ‖W z‖ ≤ Real.sqrt M) := by
  let S := physicalScale (Fin.append c c) (Fin.append r r)
  let T := S ⁻¹' U
  let V (x : Fin d → ℝ) := v (fun i => c i+r i*x i)
  have hT : IsOpen T :=
    hU.preimage (continuous_iff_continuousAt.mpr fun z => (scale_analytic _ _ z).continuousAt)
  have hA' : AnalyticOnNhd ℂ (K ∘ S) T := fun z hz => (hA (S z) hz).comp (scale_analytic _ _ z)
  have hR : ∀ i : Fin (d+d), 0 < Fin.append r r i := fun i =>
    Fin.addCases (fun j => by simpa only [Fin.append_left] using hr j)
      (fun j => by simpa only [Fin.append_right] using hr j) i
  have hScale q (hq : q ∈ polyBox 0 (fun _ => 1)) :
      S q ∈ polyBox (realCoordinates (d+d) (Fin.append c c)) (Fin.append r r) :=
    scale_closed_disk _ _ hR hq
  have hB : polyBox 0 (fun _ => 1) ⊆ T := fun q hq => hBox (hScale q hq)
  have hBound' : ∀ q ∈ polyBox 0 (fun _ => 1), ‖(K ∘ S) q‖ ≤ M := fun q hq => hBound _ (hScale q hq)
  have hG' (x y : Fin d → ℝ) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
      (K ∘ S) (realPair d (x,y)) = inner ℂ (V x) (V y) := by
    have hX := scale_disk c r hr (realCoord_norm_lt hx)
    have hY := scale_disk c r hr (realCoord_norm_lt hy)
    rw [scale_real] at hX hY
    simp only [Function.comp_apply,S,realPair_append,scale_append,scale_real]
    simpa only [realPair_append,V] using hGram _ _ hX hY
  obtain ⟨W,hW,hReal,hC,hN⟩ :=
    actual_real_state_polydisc_continuation V hT hA' hB hM hBound' hG'
  let L := physicalUnscale c r
  refine ⟨W ∘ L,?_,?_,?_,?_⟩
  · intro z hz
    have hz' := (unscale_norm_iff c r hr z).2 hz
    exact ((hW _ hz').differentiableAt ((isOpen_lt continuous_norm continuous_const).mem_nhds hz')).comp z
      (unscale_analytic c r z).differentiableAt |>.differentiableWithinAt
  · intro x hx
    have hx' := (unscale_norm_iff c r hr (realCoordinates d x)).2 hx
    change ‖physicalUnscale c r (realCoordinates d x)‖ < 1 at hx'
    rw [unscale_real] at hx'
    have hxn (y : Fin d → ℝ) (hy : ‖realCoordinates d y‖ < 1) : ‖y‖ < 1 := by
      apply (pi_norm_lt_iff (by norm_num : (0:ℝ)<1)).2
      intro i
      simpa only [realCoordinates_apply,Complex.norm_real] using
        (norm_le_pi_norm (realCoordinates d y) i).trans_lt hy
    simp only [Function.comp_apply,L,unscale_real,hReal _ (hxn _ hx'),V]
    congr 1
    funext i
    field_simp [(hr i).ne'] <;> ring
  · intro z w hz hw
    rw [Function.comp_apply,Function.comp_apply,
      hC _ _ ((unscale_norm_iff c r hr z).2 hz) ((unscale_norm_iff c r hr w).2 hw)]
    simp only [Function.comp_apply,S,scale_append,L,scale_star,scale_unscale c r hr]
  · intro z hz
    exact hN _ ((unscale_norm_iff c r hr z).2 hz)

#print axioms same_OS_state_on_physical_polydisc
end OSWPointJetsComplex


noncomputable section
open Complex
namespace OSWPointSector

private theorem squared_distance_real (w : ℂ) (c : ℝ) :
    ‖w-(c:ℂ)‖^2 = (w.re-c)^2+w.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  ring

/-- A point strictly in a right-half-plane sector has a genuine closed
disc, centered at a positive real point, containing it in its interior
and staying in the same sector. This is the doubled Gram chart choice
for the OS strong Hilbert Taylor construction. -/
theorem real_centered_closed_disk_in_sector {z : ℂ} {T : ℝ}
    (hT : 0 < T) (ha : 0 < z.re) (hθ : |z.im| < T*z.re) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ r < c ∧ ‖z-(c:ℂ)‖ < r ∧
      ∀ w : ℂ, ‖w-(c:ℂ)‖ ≤ r → 0 < w.re ∧ |w.im| < T*w.re := by
  let a := z.re
  let b := z.im
  let c := (a^2+b^2)/a
  let s := Real.sqrt (1+T^2)
  let cap := c*T/s
  have hc : 0<c := div_pos (by dsimp [a,b]; positivity) ha
  have hs : 0<s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s^2=1+T^2 := Real.sq_sqrt (by positivity)
  have hcA : c*a=a^2+b^2 := div_mul_cancel₀ _ ha.ne'
  have hb2 : b^2 < (T*a)^2 := by
    simpa only [b,a,sq_abs] using pow_lt_pow_left₀ hθ (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  have hca : c-a<T^2*a := by
    have hh : (c-a)*a < (T^2*a)*a := by nlinarith only [hcA,hb2]
    exact lt_of_mul_lt_mul_right hh ha.le
  have hd : ‖z-(c:ℂ)‖^2=(c-a)*c := by
    rw [squared_distance_real]
    change (a-c)^2+b^2=_
    nlinarith only [hcA]
  have hB : (‖z-(c:ℂ)‖*s)^2 < (c*T)^2 := by
    rw [mul_pow,hd,hs2]
    have ht := mul_lt_mul_of_pos_left hca hc
    nlinarith only [ht]
  have hpos : 0≤‖z-(c:ℂ)‖*s := mul_nonneg (norm_nonneg _) hs.le
  have hB' : ‖z-(c:ℂ)‖*s < c*T := by
    by_contra! hy
    exact (not_le_of_gt hB) (pow_le_pow_left₀ (mul_nonneg hc.le hT.le) hy _)
  have hU : ‖z-(c:ℂ)‖ < cap := (lt_div_iff₀ hs).2 hB'
  have hsT : T<s := by
    by_contra! h
    have ht := pow_le_pow_left₀ hs.le h 2
    linarith only [hs2,ht]
  have hcap : cap<c := (div_lt_iff₀ hs).2 (mul_lt_mul_of_pos_left hsT hc)
  obtain ⟨r,hr1,hr2⟩ := exists_between hU
  have hr : 0<r := (norm_nonneg _).trans_lt hr1
  refine ⟨c,r,hc,hr,hr2.trans hcap,hr1,?_⟩
  intro w hw
  let X := w.re-c
  let Y := |w.im|
  have hW : X^2+Y^2 = ‖w-(c:ℂ)‖^2 := by
    rw [squared_distance_real]
    exact congrArg ((X^2)+·) (sq_abs w.im)
  have hG : (Y-T*X)^2 ≤ (1+T^2)*(X^2+Y^2) := by
    nlinarith only [sq_nonneg (X+T*Y)]
  have hRs : r*s<c*T := (lt_div_iff₀ hs).1 hr2
  have hrs : (1+T^2)*r^2 < (c*T)^2 := by
    have h := pow_lt_pow_left₀ hRs (mul_nonneg hr.le hs.le) (by decide : (2:ℕ) ≠ 0)
    rwa [mul_pow,hs2,mul_comm (r^2)] at h
  have hW2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hJ : (Y-T*X)^2 < (c*T)^2 := hG.trans_lt <|
    (mul_le_mul_of_nonneg_left (hW.trans_le hW2) (by positivity)).trans_lt hrs
  have hY : Y-T*X < c*T := by
    by_contra! hj
    exact (not_le_of_gt hJ) (pow_le_pow_left₀ (mul_nonneg hc.le hT.le) hj _)
  have hE : |w.im| < T*w.re := by dsimp [Y,X] at hY; linarith only [hY]
  exact ⟨pos_of_mul_pos_right ((abs_nonneg _).trans_lt hE) hT.le,hE⟩

#print axioms real_centered_closed_disk_in_sector
end OSWPointSector


noncomputable section
namespace OSWPhysicalChartGlue
open Set Filter
open scoped Topology

def physicalSlope {d : ℕ} (z : Fin d → ℂ) : Fin d → ℝ :=
  fun i => (z i).im/(z i).re

def closedRealCenteredDisc {d : ℕ} (c r : Fin d → ℝ) : Set (Fin d → ℂ) :=
  {z | ∀ i, ‖z i-(c i:ℂ)‖ ≤ r i}

/-- At every genuine diagonal point of a coordinate-solid open
physical cut, one can use the same positive real centres and radii on
both packets while retaining all independent doubled directions. -/
theorem solid_double_chart_real_discs {d : ℕ} {B : Set (Fin (d+d) → ℝ)} (hB : IsOpen B)
    (hsolid : ∀ b ∈ B, ∀ a : Fin (d+d) → ℝ, (∀ i, |a i| ≤ |b i|) → a ∈ B)
    {z : Fin d → ℂ} (hz : ∀ i, 0 < (z i).re)
    (hZZ : Fin.append (physicalSlope z) (physicalSlope z) ∈ B) :
    ∃ c r : Fin d → ℝ, (∀ i, 0 < r i) ∧ z ∈ realCenteredDisc c r ∧
      ∀ q ∈ closedRealCenteredDisc c r, ∀ w ∈ closedRealCenteredDisc c r,
        (∀ i, 0 < (q i).re) ∧ (∀ i, 0 < (w i).re) ∧
          Fin.append (physicalSlope q) (physicalSlope w) ∈ B := by
  let u (i : Fin d) := |physicalSlope z i|
  have hAbs : Fin.append u u ∈ B := by
    apply hsolid _ hZZ
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp only [Fin.append_left,Fin.append_right,u,abs_abs,le_rfl]
  obtain ⟨ε,hε,hεB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds hAbs)
  let R (i : Fin d) := u i + ε/2
  have hR (i : Fin d) : 0 < R i := by dsimp [R,u]; linarith [abs_nonneg (physicalSlope z i)]
  have hRB : Fin.append R R ∈ B := by
    apply hεB
    rw [Metric.mem_ball,dist_eq_norm]
    have hNorm : ‖Fin.append R R - Fin.append u u‖ ≤ ε/2 := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
        simp only [Pi.sub_apply,Fin.append_left,Fin.append_right,R,add_sub_cancel_left,
          Real.norm_of_nonneg (by positivity : 0 ≤ ε/2),le_rfl]
    exact hNorm.trans_lt (by linarith)
  have hSlope (i : Fin d) : |(z i).im| < R i*(z i).re := by
    apply (div_lt_iff₀ (hz i)).1
    have h := show u i < R i from by dsimp [R]; linarith
    simpa only [u,physicalSlope,abs_div,abs_of_pos (hz i)] using h
  choose c r hc hr hRC hIn hDisk using (fun i =>
    OSWPointSector.real_centered_closed_disk_in_sector (hR i) (hz i) (hSlope i))
  refine ⟨c,r,hr,hIn,fun q hq w hw => ?_⟩
  have hq' i := hDisk i (q i) (hq i)
  have hw' i := hDisk i (w i) (hw i)
  refine ⟨fun i => (hq' i).1,fun i => (hw' i).1,?_⟩
  apply hsolid _ hRB
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left,physicalSlope,abs_div,abs_of_pos (hq' i).1,abs_of_pos (hR i)]
    exact ((div_lt_iff₀ (hq' i).1).2 (hq' i).2).le
  · simp only [Fin.append_right,physicalSlope,abs_div,abs_of_pos (hw' i).1,abs_of_pos (hR i)]
    exact ((div_lt_iff₀ (hw' i).1).2 (hw' i).2).le

/-- Gluing the genuine real-centred disks produces one vector-valued
holomorphic function on their union. The pointwise real agreement is
part of the result, not a change of the underlying scalar kernel. -/
theorem glue_actual_real_state_charts {d : ℕ} {I H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] (c r : I → Fin d → ℝ) (v : (Fin d → ℝ) → H)
    (hChart : ∀ i : I, ∃ W : (Fin d → ℂ) → H, DifferentiableOn ℂ W (realCenteredDisc (c i) (r i)) ∧
      ∀ x : Fin d → ℝ, realPoint x ∈ realCenteredDisc (c i) (r i) → W (realPoint x) = v x) :
    ∃ F : (Fin d → ℂ) → H,
      DifferentiableOn ℂ F (⋃ i, realCenteredDisc (c i) (r i)) ∧
      (∀ x : Fin d → ℝ, realPoint x ∈ ⋃ i, realCenteredDisc (c i) (r i) →
        F (realPoint x) = v x) ∧
      ∀ i, EqOn F (hChart i).choose (realCenteredDisc (c i) (r i)) := by
  classical
  let D (i : I) := realCenteredDisc (c i) (r i)
  let W (i : I) := (hChart i).choose
  let F (z : Fin d → ℂ) := if h : ∃ i, z ∈ D i then W h.choose z else 0
  have hWD (i : I) : DifferentiableOn ℂ (W i) (D i) := (hChart i).choose_spec.1
  have hWR (i : I) (x : Fin d → ℝ) (hx : realPoint x ∈ D i) : W i (realPoint x) = v x :=
    (hChart i).choose_spec.2 x hx
  have hEq (i : I) : EqOn F (W i) (D i) := by
    intro z hz
    let h : ∃ j, z ∈ D j := ⟨i,hz⟩
    change (if h' : ∃ j, z ∈ D j then W h'.choose z else 0) = W i z
    rw [dif_pos h]
    refine realCenteredDisc_unique (hWD h.choose) (hWD i) (fun x hmem => ?_) ⟨h.choose_spec,hz⟩
    exact (hWR h.choose x hmem.1).trans (hWR i x hmem.2).symm
  refine ⟨F,?_,?_,hEq⟩
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    apply DifferentiableAt.differentiableWithinAt
    apply ((hWD i z hi).differentiableAt ((realCenteredDisc_open _ _).mem_nhds hi)).congr_of_eventuallyEq
    filter_upwards [(realCenteredDisc_open _ _).mem_nhds hi] with q hq
    exact hEq i hq
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (hEq i hi).trans (hWR i x hi)

#print axioms solid_double_chart_real_discs
#print axioms glue_actual_real_state_charts
end OSWPhysicalChartGlue


noncomputable section
namespace OSWPointJetsComplex
open Set Filter
open scoped Topology InnerProductSpace
open OSWPhysicalChartGlue

private theorem compact_double_box {k : ℕ} (c : Fin k → ℂ) (r : Fin k → ℝ) :
    IsCompact (polyBox c r) := by
  have he : polyBox c r = Set.pi Set.univ (fun i => Metric.closedBall (c i) (r i)) := by
    ext x
    simp [polyBox,dist_eq_norm]
  rw [he]
  exact isCompact_univ_pi (fun _ => isCompact_closedBall _ _)

def solidDiagonalPhysicalDomain {d : ℕ} (B : Set (Fin (d+d) → ℝ)) : Set (Fin d → ℂ) :=
  {z | (∀ i, 0 < (z i).re) ∧ Fin.append (physicalSlope z) (physicalSlope z) ∈ B}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The actual P_N state, throughout the genuine angular diagonal cut.
No smallness or multiplication assumption is imposed on the radii.
The real state, same Hilbert space, and scalar diagonal are all fixed. -/
theorem same_OS_state_on_solid_physical_cut {d : ℕ} (v : (Fin d → ℝ) → H)
    {B : Set (Fin (d+d) → ℝ)} (hB : IsOpen B)
    (hSolid : ∀ b ∈ B, ∀ a : Fin (d+d) → ℝ, (∀ i, |a i| ≤ |b i|) → a ∈ B)
    {U : Set (Fin (d+d) → ℂ)} (hU : IsOpen U)
    {K : (Fin (d+d) → ℂ) → ℂ} (hK : AnalyticOnNhd ℂ K U)
    (hIn : ∀ z w : Fin d → ℂ, (∀ i, 0 < (z i).re) → (∀ i, 0 < (w i).re) →
      Fin.append (physicalSlope z) (physicalSlope w) ∈ B → Fin.append z w ∈ U)
    (hGram : ∀ x y : Fin d → ℝ,
      realCoordinates d x ∈ solidDiagonalPhysicalDomain B →
      realCoordinates d y ∈ solidDiagonalPhysicalDomain B →
      realPair d (x,y) ∈ U →
      K (realPair d (x,y)) = inner ℂ (v x) (v y)) :
    ∃ W : (Fin d → ℂ) → H, DifferentiableOn ℂ W (solidDiagonalPhysicalDomain B) ∧
      (∀ x : Fin d → ℝ, realCoordinates d x ∈ solidDiagonalPhysicalDomain B →
        W (realCoordinates d x) = v x) ∧
      ∀ z ∈ solidDiagonalPhysicalDomain B,
        inner ℂ (W z) (W z) = K (Fin.append (fun i => star (z i)) z) := by
  classical
  let D := solidDiagonalPhysicalDomain B
  let J := {p : (Fin d → ℝ) × (Fin d → ℝ) //
    (∀ i, 0 < p.2 i) ∧ (∀ q ∈ closedRealCenteredDisc p.1 p.2, ∀ w ∈ closedRealCenteredDisc p.1 p.2,
      q ∈ D ∧ w ∈ D ∧ Fin.append q w ∈ U)}
  let c (j : J) := j.val.1
  let r (j : J) := j.val.2
  have hCover : D = ⋃ j : J, realCenteredDisc (c j) (r j) := by
    ext z
    constructor
    · intro hz
      obtain ⟨c₀,r₀,hr₀,hInZ,hClosed⟩ := solid_double_chart_real_discs hB hSolid hz.1 hz.2
      let j : J := ⟨(c₀,r₀),hr₀,fun q hq w hw => by
        obtain ⟨hqRe,hwRe,hqw⟩ := hClosed q hq w hw
        exact ⟨⟨hqRe,(hClosed q hq q hq).2.2⟩,⟨hwRe,(hClosed w hw w hw).2.2⟩,hIn q w hqRe hwRe hqw⟩⟩
      exact mem_iUnion.mpr ⟨j,hInZ⟩
    · intro hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      have hclose : z ∈ closedRealCenteredDisc (c j) (r j) := fun i => (hj i).le
      exact (j.property.2 z hclose z hclose).1
  have hBoxes (j : J) :
      polyBox (realCoordinates (d+d) (Fin.append (c j) (c j))) (Fin.append (r j) (r j)) ⊆ U := by
    intro q hq
    let l (i : Fin d) := q (Fin.castAdd d i)
    let r₀ (i : Fin d) := q (Fin.natAdd d i)
    have hl : l ∈ closedRealCenteredDisc (c j) (r j) := fun i => by
      simpa only [l,realCoordinates_apply,Fin.append_left] using hq (Fin.castAdd d i)
    have hr₀ : r₀ ∈ closedRealCenteredDisc (c j) (r j) := fun i => by
      simpa only [r₀,realCoordinates_apply,Fin.append_right] using hq (Fin.natAdd d i)
    have he : Fin.append l r₀ = q := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        simp only [l,r₀,Fin.append_left,Fin.append_right]
    exact he ▸ (j.property.2 l hl r₀ hr₀).2.2
  have hLocal (j : J) :
      ∃ W : (Fin d → ℂ) → H, DifferentiableOn ℂ W (realCenteredDisc (c j) (r j)) ∧
        (∀ x : Fin d → ℝ, realCoordinates d x ∈ realCenteredDisc (c j) (r j) →
          W (realCoordinates d x) = v x) ∧
        ∀ z ∈ realCenteredDisc (c j) (r j),
          inner ℂ (W z) (W z) = K (Fin.append (fun i => star (z i)) z) := by
    obtain ⟨M,hM⟩ := (compact_double_box _ _).exists_bound_of_continuousOn (hK.continuousOn.mono (hBoxes j))
    obtain ⟨W,hW,hWreal,hWC,_⟩ :=
      same_OS_state_on_physical_polydisc v hU hK (c j) (r j) j.property.1 (hBoxes j)
        (le_max_left 0 M) (fun y hy => (hM y hy).trans (le_max_right 0 M))
        (fun x y hx hy => by
          have hxc : realCoordinates d x ∈ closedRealCenteredDisc (c j) (r j) := fun i => (hx i).le
          have hyc : realCoordinates d y ∈ closedRealCenteredDisc (c j) (r j) := fun i => (hy i).le
          obtain ⟨hxD,hyD,hxy⟩ := j.property.2 _ hxc _ hyc
          exact hGram x y hxD hyD (by rw [realPair_append]; exact hxy))
    exact ⟨W,hW,hWreal,fun z hz => hWC z z hz hz⟩
  let vJ (j : J) := (hLocal j).choose
  have hForGlue (j : J) : ∃ W : (Fin d → ℂ) → H, DifferentiableOn ℂ W (realCenteredDisc (c j) (r j)) ∧
      ∀ x : Fin d → ℝ, realPoint x ∈ realCenteredDisc (c j) (r j) → W (realPoint x) = v x :=
    ⟨vJ j,(hLocal j).choose_spec.1,(hLocal j).choose_spec.2.1⟩
  obtain ⟨W,hW,hWR,_⟩ := glue_actual_real_state_charts c r v hForGlue
  rw [← hCover] at hW hWR
  refine ⟨W,hW,hWR,fun z hz => ?_⟩
  change z ∈ D at hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hCover ▸ hz)
  have hWD : DifferentiableOn ℂ W (realCenteredDisc (c j) (r j)) :=
    hW.mono (fun q hq => hCover.symm ▸ (mem_iUnion.mpr ⟨j,hq⟩))
  have hWj : W z = vJ j z :=
    realCenteredDisc_unique hWD (hLocal j).choose_spec.1
      (fun x hx => (hWR x (hCover.symm ▸ mem_iUnion.mpr ⟨j,hx.1⟩)).trans
        ((hLocal j).choose_spec.2.1 x hx.2).symm) ⟨hj,hj⟩
  rw [hWj]
  exact (hLocal j).choose_spec.2.2 z hj

#print axioms same_OS_state_on_solid_physical_cut
end OSWPointJetsComplex


noncomputable section
namespace OSWPointJetsComplex
open Set Filter
open Complex OSWPhysicalChartGlue
open scoped Topology InnerProductSpace

/-- Absolute order in the reflected packet: the left internal gaps
are reversed, the genuine central gap is inserted, and the right
internal order is retained. Conjugation is on the analytic left state,
not on this complex-affine coordinate map. -/
def insertPhysicalPacketCut {𝕜 : Type*} {d : ℕ} (center : 𝕜) (q : Fin (d+d) → 𝕜) :
    Fin (d+(d+1)) → 𝕜 :=
  Fin.append (fun i : Fin d => q (Fin.castAdd d i.rev))
    (Fin.cons center (fun i : Fin d => q (Fin.natAdd d i)))

private theorem packetCut_map {α β : Type*} {d : ℕ} (f : α → β) (center : α) (q : Fin (d+d) → α) :
    (fun i => f (insertPhysicalPacketCut center q i)) =
      insertPhysicalPacketCut (f center) (fun i => f (q i)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [insertPhysicalPacketCut,Fin.append_left]
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_zero]
    · simp only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_succ]

private theorem packetCut_prop {α : Type*} {d : ℕ} (P : α → Prop)
    (center : α) (q : Fin (d+d) → α) (hcenter : P center) (hq : ∀ i, P (q i)) :
    ∀ i, P (insertPhysicalPacketCut center q i) := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [insertPhysicalPacketCut,Fin.append_left] using hq (Fin.castAdd d i.rev)
  · refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_zero] using hcenter
    · simpa only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_succ] using hq (Fin.natAdd d i)

private def physicalCutLinear (d : ℕ) : (Fin (d+d) → ℂ) →L[ℂ] (Fin (d+(d+1)) → ℂ) :=
  ContinuousLinearMap.pi fun i => Fin.addCases
    (fun j : Fin d => ContinuousLinearMap.proj (Fin.castAdd d j.rev))
    (Fin.cases 0 (fun j : Fin d => ContinuousLinearMap.proj (Fin.natAdd d j))) i

private theorem physicalPacket_affine {d : ℕ} (a : ℂ) (q : Fin (d+d) → ℂ) :
    insertPhysicalPacketCut a q = physicalCutLinear d q + insertPhysicalPacketCut a 0 := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [insertPhysicalPacketCut,physicalCutLinear,ContinuousLinearMap.pi_apply,Fin.addCases_left,
      ContinuousLinearMap.proj_apply,Pi.add_apply,Fin.append_left,Pi.zero_apply,add_zero]
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp only [insertPhysicalPacketCut,physicalCutLinear,ContinuousLinearMap.pi_apply,Fin.addCases_right,
        Fin.cases_zero,ContinuousLinearMap.zero_apply,Pi.add_apply,Fin.append_right,Fin.cons_zero,zero_add]
    · simp only [insertPhysicalPacketCut,physicalCutLinear,ContinuousLinearMap.pi_apply,Fin.addCases_right,
        Fin.cases_succ,ContinuousLinearMap.proj_apply,Pi.add_apply,Fin.append_right,Fin.cons_succ,Pi.zero_apply,add_zero]

private theorem physicalPacket_analytic {d : ℕ} (a : ℂ) (q : Fin (d+d) → ℂ) :
    AnalyticAt ℂ (insertPhysicalPacketCut a) q := by
  have he : (insertPhysicalPacketCut (d := d) a) =
      fun z => physicalCutLinear d z + insertPhysicalPacketCut a 0 := funext (physicalPacket_affine a)
  rw [he]
  exact ((physicalCutLinear d).analyticAt q).add analyticAt_const

def rightArgumentDomain {k : ℕ} (A : Set (Fin k → ℝ)) : Set (Fin k → ℂ) :=
  {z | (∀ i, 0 < (z i).re) ∧ (fun i => (z i).arg) ∈ A}

private theorem rightArgumentDomain_open {k : ℕ} {A : Set (Fin k → ℝ)} (hA : IsOpen A) :
    IsOpen (rightArgumentDomain A) := by
  let P : Set (Fin k → ℂ) := {z | ∀ i, 0 < (z i).re}
  have hP : IsOpen P := by
    change IsOpen {z : Fin k → ℂ | ∀ i, 0 < (z i).re}
    rw [show {z : Fin k → ℂ | ∀ i, 0 < (z i).re} =
      ⋂ i, {z : Fin k → ℂ | 0 < (z i).re} from by ext z; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply i))
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hZ : z ∈ P := hz.1
  have harg : ContinuousAt (fun w : Fin k → ℂ => fun i => (w i).arg) z := by
    apply continuousAt_pi.2
    intro i
    have hArg : ContinuousAt Complex.arg (z i) := Complex.continuousAt_arg (Or.inl (hz.1 i))
    have hEval : ContinuousAt (fun w : Fin k → ℂ => w i) z := (continuous_apply i).continuousAt
    exact hArg.comp_of_eq (f := fun w : Fin k → ℂ => w i) (x := z) hEval rfl
  filter_upwards [hP.mem_nhds hZ,harg.eventually_mem (hA.mem_nhds hz.2)] with w h1 h2
  exact ⟨h1,h2⟩

private theorem arctan_slope {z : ℂ} (hz : 0 < z.re) : Real.arctan (z.im/z.re) = z.arg := by
  rw [← Complex.tan_arg]
  have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  exact Real.arctan_tan h.1 h.2

private theorem abs_arctan_eq (x : ℝ) : |Real.arctan x| = Real.arctan |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx,abs_of_nonneg (by simpa using Real.arctan_mono hx)]
  · rw [abs_of_nonpos hx,abs_of_nonpos (by simpa using Real.arctan_mono hx),Real.arctan_neg]

def physicalSlopeCutBase {d : ℕ} (A : Set (Fin (d+(d+1)) → ℝ)) : Set (Fin (d+d) → ℝ) :=
  {q | insertPhysicalPacketCut 0 (fun i => Real.arctan (q i)) ∈ A}

private theorem physicalSlopeCutBase_open {d : ℕ} {A : Set (Fin (d+(d+1)) → ℝ)} (hA : IsOpen A) :
    IsOpen (physicalSlopeCutBase A) :=
  hA.preimage <| continuous_pi fun j => Fin.addCases
    (fun i : Fin d => (by simpa only [insertPhysicalPacketCut,Fin.append_left,Function.comp_def] using
      (Real.continuous_arctan.comp (continuous_apply (Fin.castAdd d i.rev))) :
        Continuous fun q : Fin (d+d) → ℝ => insertPhysicalPacketCut 0 (fun k => Real.arctan (q k)) (Fin.castAdd (d+1) i)))
    (fun i : Fin (d+1) => Fin.cases
      (by simpa only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_zero] using
        (continuous_const : Continuous fun _ : Fin (d+d) → ℝ => (0:ℝ)))
      (fun j : Fin d => by simpa only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_succ,Function.comp_def] using
        (Real.continuous_arctan.comp (continuous_apply (Fin.natAdd d j)))) i) j

private theorem slopeCut_solid {d : ℕ} {A : Set (Fin (d+(d+1)) → ℝ)}
    (hA : ∀ b ∈ A, ∀ a : Fin (d+(d+1)) → ℝ, (∀ i, |a i| ≤ |b i|) → a ∈ A) :
    ∀ b ∈ physicalSlopeCutBase A, ∀ a : Fin (d+d) → ℝ,
      (∀ i, |a i| ≤ |b i|) → a ∈ physicalSlopeCutBase A := by
  intro b hb a ha
  apply hA _ hb
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [insertPhysicalPacketCut,Fin.append_left,abs_arctan_eq] using
      Real.arctan_mono (ha (Fin.castAdd d i.rev))
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_zero,le_rfl]
    · simpa only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_succ,abs_arctan_eq] using
        Real.arctan_mono (ha (Fin.natAdd d i))

private theorem packet_domain_iff {d : ℕ} {A : Set (Fin (d+(d+1)) → ℝ)} {a : ℝ} (ha : 0<a)
    {z w : Fin d → ℂ} (hz : ∀ i,0<(z i).re) (hw : ∀ i,0<(w i).re) :
    insertPhysicalPacketCut (a:ℂ) (Fin.append z w) ∈ rightArgumentDomain A ↔
      Fin.append (physicalSlope z) (physicalSlope w) ∈ physicalSlopeCutBase A := by
  have hpos : ∀ i,0<(Fin.append z w i).re := fun j =>
    Fin.addCases (fun i => by simpa only [Fin.append_left] using hz i)
      (fun i => by simpa only [Fin.append_right] using hw i) j
  have hArg : (fun i => (Fin.append z w i).arg) =
      fun i => Real.arctan (Fin.append (physicalSlope z) (physicalSlope w) i) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [Fin.append_left,physicalSlope] using (arctan_slope (hz i)).symm
    · simpa only [Fin.append_right,physicalSlope] using (arctan_slope (hw i)).symm
  change (_ ∧ (fun i => (insertPhysicalPacketCut (a:ℂ) (Fin.append z w) i).arg) ∈ A) ↔ _
  rw [packetCut_map,Complex.arg_ofReal_of_nonneg ha.le,hArg]
  exact and_iff_right (packetCut_prop (fun v : ℂ => 0<v.re) _ _
    (by simpa only [Complex.ofReal_re] using ha) hpos)

private theorem slope_abs_star {d : ℕ} (z : Fin d → ℂ) (i : Fin d) :
    |physicalSlope (fun j => star (z j)) i| = |physicalSlope z i| := by
  change |((starRingEnd ℂ) (z i)).im / ((starRingEnd ℂ) (z i)).re| = |(z i).im / (z i).re|
  simp only [Complex.conj_im,Complex.conj_re,neg_div,abs_neg]

def packetStateAngleDomain {d : ℕ} (A : Set (Fin (d+(d+1)) → ℝ)) (a : ℝ) :
    Set (Fin d → ℂ) :=
  {z | (∀ i, 0 < (z i).re) ∧
    insertPhysicalPacketCut (a:ℂ) (Fin.append (fun i => star (z i)) z) ∈ rightArgumentDomain A}

private theorem packetStateAngleDomain_eq {d : ℕ} {A : Set (Fin (d+(d+1)) → ℝ)}
    (hSolid : ∀ b ∈ A, ∀ a : Fin (d+(d+1)) → ℝ, (∀ i, |a i| ≤ |b i|) → a ∈ A)
    {a : ℝ} (ha : 0<a) :
    packetStateAngleDomain A a = solidDiagonalPhysicalDomain (physicalSlopeCutBase A) := by
  ext z
  constructor
  · intro hz
    have hL (i : Fin d) : 0 < (star (z i)).re := by
      change 0 < ((starRingEnd ℂ) (z i)).re
      simpa only [Complex.conj_re] using hz.1 i
    have hB := (packet_domain_iff ha hL hz.1).1 hz.2
    refine ⟨hz.1,slopeCut_solid hSolid _ hB _ ?_⟩
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left,slope_abs_star,le_rfl]
    · simp only [Fin.append_right,le_rfl]
  · intro hz
    have hL (i : Fin d) : 0 < (star (z i)).re := by
      change 0 < ((starRingEnd ℂ) (z i)).re
      simpa only [Complex.conj_re] using hz.1 i
    refine ⟨hz.1,(packet_domain_iff ha hL hz.1).2 (slopeCut_solid hSolid _ hz.2 _ ?_)⟩
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left,slope_abs_star,le_rfl]
    · simp only [Fin.append_right,le_rfl]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Exact OS II diagonal-state step on the angular domain of the true
reversed reflected physical packet, with the exact middle gap. -/
theorem same_OS_state_on_actual_packet_angle_cut {d : ℕ} (v : (Fin d → ℝ) → H)
    {A : Set (Fin (d+(d+1)) → ℝ)} (hA : IsOpen A)
    (hSolid : ∀ b ∈ A, ∀ a : Fin (d+(d+1)) → ℝ, (∀ i, |a i| ≤ |b i|) → a ∈ A)
    {a : ℝ} (ha : 0<a) {K : (Fin (d+(d+1)) → ℂ) → ℂ}
    (hK : AnalyticOnNhd ℂ K (rightArgumentDomain A))
    (hGram : ∀ x y : Fin d → ℝ,
      realCoordinates d x ∈ packetStateAngleDomain A a →
      realCoordinates d y ∈ packetStateAngleDomain A a →
      insertPhysicalPacketCut (a:ℂ) (realPair d (x,y)) ∈ rightArgumentDomain A →
      K (insertPhysicalPacketCut (a:ℂ) (realPair d (x,y))) = inner ℂ (v x) (v y)) :
    ∃ W : (Fin d → ℂ) → H, DifferentiableOn ℂ W (packetStateAngleDomain A a) ∧
      (∀ x : Fin d → ℝ, realCoordinates d x ∈ packetStateAngleDomain A a →
        W (realCoordinates d x) = v x) ∧
      ∀ z ∈ packetStateAngleDomain A a,
        inner ℂ (W z) (W z) = K (insertPhysicalPacketCut (a:ℂ) (Fin.append (fun i => star (z i)) z)) := by
  let R := insertPhysicalPacketCut (d := d) (a:ℂ)
  let U := R ⁻¹' rightArgumentDomain A
  have hU : IsOpen U := (rightArgumentDomain_open hA).preimage
    (continuous_iff_continuousAt.mpr fun q => (physicalPacket_analytic (a:ℂ) q).continuousAt)
  have hKa : AnalyticOnNhd ℂ (K ∘ R) U := fun q hq => (hK (R q) hq).comp (physicalPacket_analytic _ _)
  have hD := packetStateAngleDomain_eq hSolid ha
  have hR (z w : Fin d → ℂ) (hz : ∀ i,0<(z i).re) (hw : ∀ i,0<(w i).re)
      (hb : Fin.append (physicalSlope z) (physicalSlope w) ∈ physicalSlopeCutBase A) :
      Fin.append z w ∈ U := (packet_domain_iff ha hz hw).2 hb
  rw [hD] at hGram ⊢
  exact same_OS_state_on_solid_physical_cut v (physicalSlopeCutBase_open hA) (slopeCut_solid hSolid)
    hU hKa hR hGram

#print axioms same_OS_state_on_actual_packet_angle_cut
end OSWPointJetsComplex


noncomputable section
namespace OSWPointJetsComplex
open Set Filter
open Complex OSWPhysicalChartGlue
open scoped Topology

private theorem vertical_slope {d : ℕ} (z : Fin d → ℂ) (t : ℝ) (i : Fin d) :
    physicalSlope (physicalVertical z ((t:ℂ)*I)) i = t*physicalSlope z i := by
  have hRe : (physicalVertical z ((t:ℂ)*I) i).re = (z i).re := by
    simp [physicalVertical,Complex.mul_re,Complex.mul_im]
  have hIm : (physicalVertical z ((t:ℂ)*I) i).im = t*(z i).im := by
    simp [physicalVertical,Complex.mul_re,Complex.mul_im]
  unfold physicalSlope
  rw [hRe,hIm,mul_div_assoc]

private theorem vertical_positive_re {d : ℕ} (z : Fin d → ℂ) (t : ℝ) (i : Fin d)
    (hz : 0 < (z i).re) : 0 < (physicalVertical z ((t:ℂ)*I) i).re := by
  simpa [physicalVertical,Complex.mul_re,Complex.mul_im] using hz

private theorem vertical_slope_abs_le {d : ℕ} (z : Fin d → ℂ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (i : Fin d) : |physicalSlope (physicalVertical z ((t:ℂ)*I)) i| ≤ |physicalSlope z i| := by
  rw [vertical_slope,abs_mul,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (abs_nonneg _) ht.2

/-- Real projection, and the entire connecting path, remain inside the
actual solid physical angle chart. This is weaker than, and does not
presuppose, ambient convexity in all the complex coordinates. -/
theorem rightArgumentDomain_vertical {k : ℕ} {A : Set (Fin k → ℝ)}
    (hSolid : ∀ b ∈ A, ∀ a : Fin k → ℝ, (∀ i, |a i| ≤ |b i|) → a ∈ A)
    {z : Fin k → ℂ} (hz : z ∈ rightArgumentDomain A) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    physicalVertical z ((t:ℂ)*I) ∈ rightArgumentDomain A := by
  have hp (i : Fin k) := vertical_positive_re z t i (hz.1 i)
  refine ⟨hp,hSolid _ hz.2 _ ?_⟩
  intro i
  have hq := Real.arctan_mono (vertical_slope_abs_le z ht i)
  rw [← abs_arctan_eq,← abs_arctan_eq] at hq
  simpa only [physicalSlope,arctan_slope (hp i),arctan_slope (hz.1 i)] using hq

theorem solidDiagonalPhysicalDomain_vertical {d : ℕ} {B : Set (Fin (d+d) → ℝ)}
    (hSolid : ∀ b ∈ B, ∀ a : Fin (d+d) → ℝ, (∀ i, |a i| ≤ |b i|) → a ∈ B)
    {z : Fin d → ℂ} (hz : z ∈ solidDiagonalPhysicalDomain B) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    physicalVertical z ((t:ℂ)*I) ∈ solidDiagonalPhysicalDomain B := by
  refine ⟨fun i => vertical_positive_re z t i (hz.1 i),hSolid _ hz.2 _ ?_⟩
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [Fin.append_left] using vertical_slope_abs_le z ht i
  · simpa only [Fin.append_right] using vertical_slope_abs_le z ht i

private theorem solidDiagonalPhysicalDomain_open {d : ℕ} {B : Set (Fin (d+d) → ℝ)}
    (hB : IsOpen B) : IsOpen (solidDiagonalPhysicalDomain B) := by
  let P : Set (Fin d → ℂ) := {z | ∀ i, 0 < (z i).re}
  have hP : IsOpen P := by
    change IsOpen {z : Fin d → ℂ | ∀ i, 0 < (z i).re}
    rw [show {z : Fin d → ℂ | ∀ i, 0 < (z i).re} =
      ⋂ i, {z : Fin d → ℂ | 0 < (z i).re} from by ext z; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply i))
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hS (i : Fin d) : ContinuousAt (fun q : Fin d → ℂ => physicalSlope q i) z := by
    have hIm : Continuous (fun q : Fin d → ℂ => (q i).im) := Complex.continuous_im.comp (continuous_apply i)
    have hRe : Continuous (fun q : Fin d → ℂ => (q i).re) := Complex.continuous_re.comp (continuous_apply i)
    exact hIm.continuousAt.div hRe.continuousAt (hz.1 i).ne'
  have hD : ContinuousAt (fun q : Fin d → ℂ => Fin.append (physicalSlope q) (physicalSlope q)) z := by
    apply continuousAt_pi.2
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [Fin.append_left] using hS i
    · simpa only [Fin.append_right] using hS i
  filter_upwards [hP.mem_nhds (show z ∈ P from hz.1),hD.eventually_mem (hB.mem_nhds hz.2)]
    with q hq₁ hq₂
  exact ⟨hq₁,hq₂⟩

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- The real Euclidean advance on the original states transports the
same holomorphic state throughout the physical cut. It is sufficient
to prove advance on the actual real states, not to impose a new
complex covariance or to analytically continue an anchor choice. -/
theorem actual_packet_state_advance {d : ℕ} {A : Set (Fin (d+(d+1)) → ℝ)} (hA : IsOpen A)
    (hSolid : ∀ b ∈ A, ∀ a : Fin (d+(d+1)) → ℝ, (∀ i, |a i| ≤ |b i|) → a ∈ A)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) {U V : (Fin d → ℂ) → H} (Q : H →L[ℂ] H)
    (hU : DifferentiableOn ℂ U (packetStateAngleDomain A a))
    (hV : DifferentiableOn ℂ V (packetStateAngleDomain A b))
    (hReal : ∀ x : Fin d → ℝ, realPoint x ∈ packetStateAngleDomain A a →
      V (realPoint x) = Q (U (realPoint x))) :
    EqOn V (Q ∘ U) (packetStateAngleDomain A a) := by
  rw [packetStateAngleDomain_eq hSolid ha] at hU hReal ⊢
  rw [packetStateAngleDomain_eq hSolid hb] at hV
  intro z hz
  exact eq_of_real_along_physical_vertical
    (solidDiagonalPhysicalDomain_open (physicalSlopeCutBase_open hA))
    hV (Q.differentiable.comp_differentiableOn hU) hReal
    (fun t ht => solidDiagonalPhysicalDomain_vertical (slopeCut_solid hSolid) hz ht)

/-- Any two genuine mixed cuts agree on a common open domain stable
under contracting the physical imaginary coordinates once their
values agree on the original real mixed Gram. -/
theorem actual_mixed_cut_overlap {k : ℕ} {A B : Set (Fin k → ℝ)}
    (hA : IsOpen A) (hB : IsOpen B)
    (hAS : ∀ b ∈ A, ∀ a : Fin k → ℝ, (∀ i, |a i| ≤ |b i|) → a ∈ A)
    (hBS : ∀ b ∈ B, ∀ a : Fin k → ℝ, (∀ i, |a i| ≤ |b i|) → a ∈ B)
    {F G : (Fin k → ℂ) → H}
    (hF : DifferentiableOn ℂ F (rightArgumentDomain A))
    (hG : DifferentiableOn ℂ G (rightArgumentDomain B))
    (hReal : ∀ x : Fin k → ℝ, realPoint x ∈ rightArgumentDomain A ∩ rightArgumentDomain B →
      F (realPoint x) = G (realPoint x)) :
    EqOn F G (rightArgumentDomain A ∩ rightArgumentDomain B) := by
  intro z hz
  exact eq_of_real_along_physical_vertical ((rightArgumentDomain_open hA).inter (rightArgumentDomain_open hB))
    (hF.mono inter_subset_left) (hG.mono inter_subset_right) hReal
    (fun t ht => ⟨rightArgumentDomain_vertical hAS hz.1 ht,rightArgumentDomain_vertical hBS hz.2 ht⟩)

#print axioms actual_packet_state_advance
#print axioms actual_mixed_cut_overlap
end OSWPointJetsComplex

noncomputable section
open scoped InnerProductSpace
namespace OSWReflectedHolomorphy

variable {W H : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Conjugating the reflected variables compensates the conjugate
linearity of the physical Gram. The derivative is genuinely complex
linear in all joint variables, not merely separately holomorphic. -/
theorem reflected_inner_hasFDerivAt (C : W →L⋆[ℂ] W) (CR : W →L[ℝ] W)
    (hCR : ∀ x, CR x = C x) {F G : W → H} {a b : W →L[ℂ] H} {z : W}
    (hF : HasFDerivAt F a (C z)) (hG : HasFDerivAt G b z) :
    HasFDerivAt (fun w => inner ℂ (F (C w)) (G w))
      ((((innerSLFlip ℂ (G z)).comp a).comp C) + (innerSL ℂ (F (C z))).comp b) z := by
  let aR : W →L[ℝ] H := (a.restrictScalars ℝ).comp CR
  let bR : W →L[ℝ] H := b.restrictScalars ℝ
  have hF' : HasFDerivAt (F ∘ CR) aR z := by
    rw [← hCR z] at hF
    exact (hF.restrictScalars ℝ).comp z CR.hasFDerivAt
  have hR := (hF'.inner ℂ (show HasFDerivAt G bR z from hG.restrictScalars ℝ))
  let J : W →L[ℂ] ℂ :=
    (((innerSLFlip ℂ (G z)).comp a).comp C) + (innerSL ℂ (F (C z))).comp b
  let JR : W →L[ℝ] ℂ := (fderivInnerCLM ℂ (F (CR z),G z)).comp (aR.prod bR)
  have hEq : J.restrictScalars ℝ = JR := by
    ext x
    have hL : (J.restrictScalars ℝ) x =
        inner ℂ (a (C x)) (G z) + inner ℂ (F (C z)) (b x) := rfl
    rw [hL]
    change _ = fderivInnerCLM ℂ (F (CR z),G z) (aR x,bR x)
    rw [fderivInnerCLM_apply]
    change _ = inner ℂ (F (CR z)) (b x) + inner ℂ (a (CR x)) (G z)
    simp only [hCR]
    exact add_comm _ _
  have h' : HasFDerivAt (fun w => inner ℂ (F (CR w)) (G w)) JR z := hR
  have h'' : HasFDerivAt (fun w => inner ℂ (F (CR w)) (G w)) J z :=
    hasFDerivAt_of_restrictScalars ℝ h' hEq
  simpa only [hCR] using h''

theorem reflected_inner_differentiableAt (C : W →L⋆[ℂ] W) (CR : W →L[ℝ] W)
    (hCR : ∀ x, CR x = C x) {F G : W → H} {z : W}
    (hF : DifferentiableAt ℂ F (C z)) (hG : DifferentiableAt ℂ G z) :
    DifferentiableAt ℂ (fun w => inner ℂ (F (C w)) (G w)) z :=
  (reflected_inner_hasFDerivAt C CR hCR hF.hasFDerivAt hG.hasFDerivAt).differentiableAt

#print axioms reflected_inner_differentiableAt
end OSWReflectedHolomorphy

noncomputable section
namespace OSWPointJetsComplex
open Set Filter OSWPhysicalChartGlue
open scoped Topology InnerProductSpace

private def conjugateTuple (d : ℕ) : (Fin d → ℂ) →L⋆[ℂ] (Fin d → ℂ) where
  toFun := fun z i => star (z i)
  map_add' := by intro x y; funext i; exact star_add (x i) (y i)
  map_smul' := by
    intro a z
    funext i
    change star (a*z i) = (starRingEnd ℂ a)*star (z i)
    simp only [star_mul,starRingEnd_apply]
    ring
  cont := continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)

private def conjugateTupleR (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj i)

private theorem conjugateTuple_real (d : ℕ) (x : Fin d → ℝ) :
    conjugateTuple d (realPoint x) = realPoint x := by
  funext i
  change (starRingEnd ℂ) ((x i:ℝ):ℂ) = (x i:ℂ)
  exact Complex.conj_ofReal _

def physicalLeftBlock (m n : ℕ) : (Fin (m+n) → ℂ) →L[ℂ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd n i)

def physicalRightBlock (m n : ℕ) : (Fin (m+n) → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd m i)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The exact mixed Gram for two packets of different lengths on their
actual shared analytic chart. Neither of the two diagonal charts need
contain the other's scalar kernel; only the common allowed angular
domain controls this identity. -/
theorem actual_mixed_state_gram_from_real {m n : ℕ}
    {Wl : (Fin m → ℂ) → H} {Wr : (Fin n → ℂ) → H}
    {Ul : Set (Fin m → ℂ)} {Ur : Set (Fin n → ℂ)}
    (hUl : IsOpen Ul) (hUr : IsOpen Ur) (hL : DifferentiableOn ℂ Wl Ul)
    (hR : DifferentiableOn ℂ Wr Ur)
    {D : Set (Fin (m+n) → ℂ)} (hD : IsOpen D) {K : (Fin (m+n) → ℂ) → ℂ}
    (hK : DifferentiableOn ℂ K D)
    (hFace : ∀ z ∈ D, physicalLeftBlock m n (fun i => star (z i)) ∈ Ul ∧ physicalRightBlock m n z ∈ Ur)
    (hReal : ∀ x : Fin (m+n) → ℝ, realPoint x ∈ D →
      K (realPoint x) = inner ℂ (Wl (physicalLeftBlock m n (realPoint x)))
        (Wr (physicalRightBlock m n (realPoint x))))
    (hVertical : ∀ z ∈ D, ∀ t ∈ Icc (0:ℝ) 1, physicalVertical z ((t:ℂ)*Complex.I) ∈ D) :
    EqOn K (fun z => inner ℂ (Wl (physicalLeftBlock m n (fun i => star (z i))))
      (Wr (physicalRightBlock m n z))) D := by
  let C := conjugateTuple (m+n)
  let CR := conjugateTupleR (m+n)
  have hCC (z : Fin (m+n) → ℂ) : CR z = C z := by funext i; rfl
  have hG : DifferentiableOn ℂ
      (fun z => inner ℂ (Wl (physicalLeftBlock m n (C z))) (Wr (physicalRightBlock m n z))) D := by
    intro z hz
    have hl : physicalLeftBlock m n (C z) ∈ Ul := (hFace z hz).1
    have hr : physicalRightBlock m n z ∈ Ur := (hFace z hz).2
    have hLF : DifferentiableAt ℂ (Wl ∘ physicalLeftBlock m n) (C z) :=
      ((hL _ hl).differentiableAt (hUl.mem_nhds hl)).comp (C z) (physicalLeftBlock m n).differentiableAt
    have hRF : DifferentiableAt ℂ (Wr ∘ physicalRightBlock m n) z :=
      ((hR _ hr).differentiableAt (hUr.mem_nhds hr)).comp z (physicalRightBlock m n).differentiableAt
    exact (OSWReflectedHolomorphy.reflected_inner_differentiableAt C CR hCC hLF hRF).differentiableWithinAt
  have hReal' (x : Fin (m+n) → ℝ) (hx : realPoint x ∈ D) :
      K (realPoint x) =
        inner ℂ (Wl (physicalLeftBlock m n (C (realPoint x)))) (Wr (physicalRightBlock m n (realPoint x))) := by
    rw [show C (realPoint x) = realPoint x from conjugateTuple_real (m+n) x]
    exact hReal x hx
  intro z hz
  exact eq_of_real_along_physical_vertical hD hK hG hReal' (hVertical z hz)

#print axioms actual_mixed_state_gram_from_real
end OSWPointJetsComplex

noncomputable section
open Filter Set Complex
open scoped Topology NNReal InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
namespace OSWFullFirstGap

variable {F : Family PUnit}

def anchoredGap (h : ReflectedOSTimeData F) (u v : ℝ≥0 → Hilb h) (a : ℝ≥0) (z : ℂ) : ℂ :=
  inner ℂ (u a) (intrinsicHol h (z-2*realComplex a) (v a))

private theorem recenter {h : ReflectedOSTimeData F} (u v : Hilb h) (t : ℝ≥0)
    {z : ℂ} (hz : z ∈ closedHalf) :
    inner ℂ u (intrinsicHol h (realComplex t+z+realComplex t) v) =
      inner ℂ (intrinsicT h t u) (intrinsicHol h z (intrinsicT h t v)) := by
  have ht : realComplex t ∈ closedHalf := t.property
  have htZ : realComplex t+z ∈ closedHalf := add_nonneg t.property hz
  have hS := (intrinsicHol_semigroup h).2.1
  simp only [hS _ htZ _ ht,hS _ ht _ hz,intrinsicHol_real,mul_apply_eq_comp]
  exact ((intrinsicT_isPositive h t).isSymmetric u (intrinsicHol h z (intrinsicT h t v))).symm

/-- Changing both positive anchors does not change the analytic gap
as soon as the actual Euclidean time advance transports the states. -/
theorem anchoredGap_eq_of_le (h : ReflectedOSTimeData F) (u v : ℝ≥0 → Hilb h)
    (hu : ∀ a t : ℝ≥0, 0 < a → u (a+t) = intrinsicT h t (u a))
    (hv : ∀ a t : ℝ≥0, 0 < a → v (a+t) = intrinsicT h t (v a))
    {a b : ℝ≥0} (ha : 0 < a) (hab : a ≤ b) {z : ℂ} (hz : 2*(b:ℝ) ≤ z.re) :
    anchoredGap h u v a z = anchoredGap h u v b z := by
  let t := b-a
  have ht : a+t=b := by exact add_tsub_cancel_of_le hab
  have hU : u b = intrinsicT h t (u a) := ht ▸ hu a t ha
  have hV : v b = intrinsicT h t (v a) := ht ▸ hv a t ha
  have hz' : z-2*realComplex b ∈ closedHalf := by
    change 0 ≤ (z-2*realComplex b).re
    simpa [realComplex] using (sub_nonneg.mpr hz)
  have ht' : (realComplex a)+(realComplex t) = realComplex b := by
    simpa only [realComplex,NNReal.coe_add,Complex.ofReal_add] using
      congrArg realComplex ht
  have he : z-2*realComplex a =
      realComplex t+(z-2*realComplex b)+realComplex t := by
    rw [← ht']
    ring
  rw [anchoredGap,anchoredGap,hU,hV,he,recenter _ _ _ hz']

def chosenAnchor (z : ℂ) : ℝ≥0 := Real.toNNReal (z.re/4)

private theorem chosenAnchor_pos {z : ℂ} (hz : 0 < z.re) : 0 < chosenAnchor z := by
  rw [chosenAnchor,Real.toNNReal_pos]
  positivity

private theorem chosenAnchor_valid {z : ℂ} (hz : 0 < z.re) :
    2*(chosenAnchor z:ℝ) < z.re := by
  rw [chosenAnchor,Real.coe_toNNReal _ (by positivity)]
  linarith

def fullGap (h : ReflectedOSTimeData F) (u v : ℝ≥0 → Hilb h) (z : ℂ) : ℂ :=
  anchoredGap h u v (chosenAnchor z) z

theorem fullGap_eq_of_anchor (h : ReflectedOSTimeData F) (u v : ℝ≥0 → Hilb h)
    (hu : ∀ a t : ℝ≥0, 0 < a → u (a+t) = intrinsicT h t (u a))
    (hv : ∀ a t : ℝ≥0, 0 < a → v (a+t) = intrinsicT h t (v a))
    {a : ℝ≥0} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re)
    (hza : 2*(a:ℝ) < z.re) :
    fullGap h u v z = anchoredGap h u v a z := by
  unfold fullGap
  rcases le_total (chosenAnchor z) a with hc | hc
  · exact anchoredGap_eq_of_le h u v hu hv (chosenAnchor_pos hz) hc hza.le
  · exact (anchoredGap_eq_of_le h u v hu hv ha hc (chosenAnchor_valid hz).le).symm

/-- The actual gap is holomorphic on the full right half-plane. The
chosen anchor itself is not holomorphic; use a fixed allowable anchor
on each neighborhood and the proved physical covariance. -/
theorem fullGap_holomorphic (h : ReflectedOSTimeData F) (u v : ℝ≥0 → Hilb h)
    (hu : ∀ a t : ℝ≥0, 0 < a → u (a+t) = intrinsicT h t (u a))
    (hv : ∀ a t : ℝ≥0, 0 < a → v (a+t) = intrinsicT h t (v a)) :
    DifferentiableOn ℂ (fullGap h u v) openHalf := by
  intro z hz
  let a := chosenAnchor z
  have hz₀ : 0 < z.re := hz
  have ha : 0 < a := chosenAnchor_pos hz₀
  have hza : 2*(a:ℝ) < z.re := chosenAnchor_valid hz₀
  have hShift : z-2*realComplex a ∈ openHalf := by
    change 0 < (z-2*realComplex a).re
    simpa [realComplex] using (sub_pos.mpr hza)
  have hp : DifferentiableAt ℂ (fun z : ℂ => z-2*realComplex a) z :=
    by fun_prop
  have hHol : DifferentiableOn ℂ (fun w => intrinsicHol h w (v a)) openHalf :=
    evolution_orbit_hol (intrinsicT h 1) (intrinsicT_isPositive h 1) (intrinsicT_norm h 1) _
  have hs : DifferentiableAt ℂ (fun w => intrinsicHol h w (v a)) (z-2*realComplex a) :=
    hHol.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds hShift)
  have hOrbit : DifferentiableAt ℂ (fun w => intrinsicHol h (w-2*realComplex a) (v a)) z :=
    DifferentiableAt.fun_comp' (f := fun w : ℂ => w-2*realComplex a)
      (g := fun w : ℂ => intrinsicHol h w (v a)) z hs hp
  have hFixed : DifferentiableAt ℂ (anchoredGap h u v a) z :=
    DifferentiableAt.fun_comp' (f := fun w : ℂ => intrinsicHol h (w-2*realComplex a) (v a))
      (g := fun u' => inner ℂ (u a) u') z (innerSL ℂ (u a)).differentiableAt hOrbit
  apply (hFixed.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hza] with w hw
  exact fullGap_eq_of_anchor h u v hu hv ha (lt_of_le_of_lt (by positivity : 0 ≤ 2*(a:ℝ)) hw) hw

#print axioms anchoredGap_eq_of_le
#print axioms fullGap_holomorphic
end OSWFullFirstGap
noncomputable section
open Set Filter
open scoped Topology InnerProductSpace NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick

namespace OSWFullFirstGap

/-- The symmetric anchor can use the exact real half-gap. The
remaining time then lies on the closed half-plane, where the physical
extension is contractive. Analyticity still uses a strictly smaller
fixed anchor in a neighborhood. -/
theorem fullGap_eq_closed_anchor {F : Family (PUnit : Type)} (h : ReflectedOSTimeData F)
    (u v : ℝ≥0 → Hilb h)
    (hu : ∀ a t : ℝ≥0, 0<a → u (a+t)=intrinsicT h t (u a))
    (hv : ∀ a t : ℝ≥0, 0<a → v (a+t)=intrinsicT h t (v a))
    {a : ℝ≥0} (ha : 0<a) {z : ℂ} (hz : 0<z.re) (hza : 2*(a:ℝ)≤z.re) :
    fullGap h u v z=anchoredGap h u v a z := by
  unfold fullGap
  rcases le_total (chosenAnchor z) a with hc | hc
  · exact anchoredGap_eq_of_le h u v hu hv (chosenAnchor_pos hz) hc hza
  · exact (anchoredGap_eq_of_le h u v hu hv ha hc (chosenAnchor_valid hz).le).symm

#print axioms fullGap_eq_closed_anchor
end OSWFullFirstGap

namespace OSWPointJetsComplex
open OSWFullFirstGap

private theorem intrinsicHol_contract {F : Family (PUnit : Type)} (h : ReflectedOSTimeData F)
    {z : ℂ} (hz : z∈closedHalf) : ‖intrinsicHol h z‖≤1 :=
  evolution_contracts (intrinsicT h 1) (intrinsicT_isPositive h 1) (intrinsicT_norm h 1) hz

private theorem intrinsicHol_operator_holomorphic {F : Family (PUnit : Type)} (h : ReflectedOSTimeData F) :
    DifferentiableOn ℂ (intrinsicHol h) openHalf :=
  operator_holomorphic_of_strong (isOpen_lt continuous_const Complex.continuous_re) _
    (fun z hz => intrinsicHol_contract h (show 0≤z.re from (show 0<z.re from hz).le))
    (evolution_orbit_hol _ (intrinsicT_isPositive h 1) (intrinsicT_norm h 1))

def actualMixedCenterDomain {k m n : ℕ}
    (L : (Fin k→ℂ)→L[ℂ](Fin m→ℂ)) (M : (Fin k→ℂ)→L[ℂ]ℂ)
    (R : (Fin k→ℂ)→L[ℂ](Fin n→ℂ)) (U : Set (Fin m→ℂ)) (V : Set (Fin n→ℂ)) :
    Set (Fin k→ℂ) := (L ∘ conjugateTuple k) ⁻¹' U ∩ R ⁻¹' V ∩ M ⁻¹' openHalf

private theorem actualMixedCenterDomain_open {k m n : ℕ}
    (L : (Fin k→ℂ)→L[ℂ](Fin m→ℂ)) (M : (Fin k→ℂ)→L[ℂ]ℂ)
    (R : (Fin k→ℂ)→L[ℂ](Fin n→ℂ)) {U : Set (Fin m→ℂ)} {V : Set (Fin n→ℂ)}
    (hU : IsOpen U) (hV : IsOpen V) : IsOpen (actualMixedCenterDomain L M R U V) :=
  ((hU.preimage (L.continuous.comp (conjugateTuple k).continuous)).inter (hV.preimage R.continuous)).inter
    ((isOpen_lt continuous_const Complex.continuous_re).preimage M.continuous)

def actualMixedCenterValue {F : Family (PUnit : Type)} (h : ReflectedOSTimeData F)
    {k m n : ℕ} (L : (Fin k→ℂ)→L[ℂ](Fin m→ℂ)) (M : (Fin k→ℂ)→L[ℂ]ℂ)
    (R : (Fin k→ℂ)→L[ℂ](Fin n→ℂ))
    (A : ℝ≥0→(Fin m→ℂ)→Hilb h) (B : ℝ≥0→(Fin n→ℂ)→Hilb h)
    (z : Fin k→ℂ) : ℂ :=
  fullGap h (fun a => A a (L (conjugateTuple k z))) (fun a => B a (R z)) (M z)

/-- One actual mixed cut is holomorphic in all its internal and
central physical gaps simultaneously. Its central anchor may be
chosen from the real part but must be frozen on each neighborhood.
The compensated left conjugation is essential. -/
theorem actual_mixed_center_holomorphic {F : Family (PUnit : Type)} (h : ReflectedOSTimeData F)
    {k m n : ℕ} (L : (Fin k→ℂ)→L[ℂ](Fin m→ℂ)) (M : (Fin k→ℂ)→L[ℂ]ℂ)
    (R : (Fin k→ℂ)→L[ℂ](Fin n→ℂ))
    (A : ℝ≥0→(Fin m→ℂ)→Hilb h) (B : ℝ≥0→(Fin n→ℂ)→Hilb h)
    {U : Set (Fin m→ℂ)} {V : Set (Fin n→ℂ)} (hU : IsOpen U) (hV : IsOpen V)
    (hA : ∀ a,0<a → DifferentiableOn ℂ (A a) U)
    (hB : ∀ a,0<a → DifferentiableOn ℂ (B a) V)
    (hAd : ∀ x∈U, ∀ a t : ℝ≥0, 0<a → A (a+t) x=intrinsicT h t (A a x))
    (hBd : ∀ x∈V, ∀ a t : ℝ≥0, 0<a → B (a+t) x=intrinsicT h t (B a x)) :
    DifferentiableOn ℂ (actualMixedCenterValue h L M R A B) (actualMixedCenterDomain L M R U V) := by
  let D := actualMixedCenterDomain L M R U V
  have hD := actualMixedCenterDomain_open L M R hU hV
  intro z hz
  have hzC : 0<(M z).re := hz.2
  let a := chosenAnchor (M z)
  have ha : 0<a := chosenAnchor_pos hzC
  have haC : 2*(a:ℝ)<(M z).re := chosenAnchor_valid hzC
  let C := conjugateTuple k
  let CR := conjugateTupleR k
  have hCR (x : Fin k→ℂ) : CR x=C x := by funext i; rfl
  let J : (Fin k→ℂ)→ℂ := fun w => M w-2*realComplex a
  have hj : J z∈openHalf := by
    change 0<(M z-2*realComplex a).re
    have hz' : (2*realComplex a).re = 2*(a:ℝ) := by rw [two_mul]; simp [realComplex,two_mul]
    rw [Complex.sub_re,hz']
    exact sub_pos.mpr haC
  have hJ : DifferentiableAt ℂ J z := M.differentiableAt.sub (differentiableAt_const (2*realComplex a))
  have hop : DifferentiableAt ℂ (intrinsicHol h ∘ J) z :=
    ((intrinsicHol_operator_holomorphic h _ hj).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hj)).comp z hJ
  have hVA : L (C z)∈U := hz.1.1
  have hVB : R z∈V := hz.1.2
  have hL : DifferentiableAt ℂ (A a ∘ L) (C z) :=
    ((hA a ha _ hVA).differentiableAt (hU.mem_nhds hVA)).comp (C z) L.differentiableAt
  have hR : DifferentiableAt ℂ (B a ∘ R) z :=
    ((hB a ha _ hVB).differentiableAt (hV.mem_nhds hVB)).comp z R.differentiableAt
  have hProp : DifferentiableAt ℂ (fun w => intrinsicHol h (J w) (B a (R w))) z :=
    hop.clm_apply hR
  have hfix := OSWReflectedHolomorphy.reflected_inner_differentiableAt C CR hCR hL hProp
  apply (hfix.congr_of_eventuallyEq ?_).differentiableWithinAt
  have hO' : IsOpen {w : Fin k→ℂ | 2*(a:ℝ)<(M w).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp M.continuous)
  have hN := hO'.mem_nhds haC
  filter_upwards [hD.mem_nhds hz,hN] with w hw hwC
  exact fullGap_eq_of_anchor h _ _ (hAd _ hw.1.1) (hBd _ hw.1.2) ha hw.2 hwC

/-- At the exact half-anchor the mixed amplitude is bounded by the
norms of the same two physical states, with no gap lost. -/
theorem actual_mixed_center_bound_at_half {F : Family (PUnit : Type)} (h : ReflectedOSTimeData F)
    {k m n : ℕ} (L : (Fin k→ℂ)→L[ℂ](Fin m→ℂ)) (M : (Fin k→ℂ)→L[ℂ]ℂ)
    (R : (Fin k→ℂ)→L[ℂ](Fin n→ℂ))
    (A : ℝ≥0→(Fin m→ℂ)→Hilb h) (B : ℝ≥0→(Fin n→ℂ)→Hilb h)
    {U : Set (Fin m→ℂ)} {V : Set (Fin n→ℂ)}
    (hAd : ∀ x∈U, ∀ a t : ℝ≥0, 0<a → A (a+t) x=intrinsicT h t (A a x))
    (hBd : ∀ x∈V, ∀ a t : ℝ≥0, 0<a → B (a+t) x=intrinsicT h t (B a x))
    {z : Fin k→ℂ} (hz : z∈actualMixedCenterDomain L M R U V)
    {a : ℝ≥0} (ha : 0<a) (hEq : 2*(a:ℝ)=(M z).re) :
    ‖actualMixedCenterValue h L M R A B z‖≤‖A a (L (conjugateTuple k z))‖*‖B a (R z)‖ := by
  unfold actualMixedCenterValue
  rw [fullGap_eq_closed_anchor h _ _ (hAd _ hz.1.1) (hBd _ hz.1.2) ha hz.2 hEq.le]
  have hj : M z-2*realComplex a∈closedHalf := by
    change 0≤(M z-2*realComplex a).re
    have hz' : (2*realComplex a).re = 2*(a:ℝ) := by rw [two_mul]; simp [realComplex,two_mul]
    rw [Complex.sub_re,hz']
    linarith
  apply (norm_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact ((intrinsicHol h (M z-2*realComplex a)).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (intrinsicHol_contract h hj))

#print axioms actual_mixed_center_holomorphic
#print axioms actual_mixed_center_bound_at_half
/-- Joint continuity in the actual spatial parameters and in all
complex times, on the very same mixed cut. A fixed earlier time
anchor is chosen only on the local neighborhood. -/
theorem actual_mixed_center_joint_continuous {F : Family (PUnit : Type)} (h : ReflectedOSTimeData F)
    {P : Type*} [TopologicalSpace P] {k m n : ℕ}
    (L : (Fin k→ℂ)→L[ℂ](Fin m→ℂ)) (M : (Fin k→ℂ)→L[ℂ]ℂ)
    (R : (Fin k→ℂ)→L[ℂ](Fin n→ℂ))
    (A : ℝ≥0→P→(Fin m→ℂ)→Hilb h) (B : ℝ≥0→P→(Fin n→ℂ)→Hilb h)
    {U : Set (Fin m→ℂ)} {V : Set (Fin n→ℂ)} (hU : IsOpen U) (hV : IsOpen V)
    (hA : ∀ a,0<a →
      ContinuousOn (fun w : P×(Fin m→ℂ) => A a w.1 w.2) ((univ : Set P) ×ˢ U))
    (hB : ∀ a,0<a →
      ContinuousOn (fun w : P×(Fin n→ℂ) => B a w.1 w.2) ((univ : Set P) ×ˢ V))
    (hAd : ∀ p x, x∈U → ∀ a t : ℝ≥0, 0<a → A (a+t) p x=intrinsicT h t (A a p x))
    (hBd : ∀ p x, x∈V → ∀ a t : ℝ≥0, 0<a → B (a+t) p x=intrinsicT h t (B a p x)) :
    ContinuousOn (fun w : P×(Fin k→ℂ) => actualMixedCenterValue h L M R
      (fun a => A a w.1) (fun a => B a w.1) w.2)
      ((univ : Set P) ×ˢ actualMixedCenterDomain L M R U V) := by
  let D := actualMixedCenterDomain L M R U V
  let S := (univ : Set P) ×ˢ D
  have hS : IsOpen S := isOpen_univ.prod (actualMixedCenterDomain_open L M R hU hV)
  let C := conjugateTuple k
  let jL (w : P×(Fin k→ℂ)) := (w.1,L (C w.2))
  let jR (w : P×(Fin k→ℂ)) := (w.1,R w.2)
  have hcL : Continuous jL := continuous_fst.prodMk (L.continuous.comp (C.continuous.comp continuous_snd))
  have hcR : Continuous jR := continuous_fst.prodMk (R.continuous.comp continuous_snd)
  intro z hz
  have hzC : 0<(M z.2).re := hz.2.2
  let a := chosenAnchor (M z.2)
  have ha : 0<a := chosenAnchor_pos hzC
  have haC : 2*(a:ℝ)<(M z.2).re := chosenAnchor_valid hzC
  let J (w : P×(Fin k→ℂ)) := M w.2-2*realComplex a
  have hJ : Continuous J := (M.continuous.comp continuous_snd).sub continuous_const
  have hj : J z∈openHalf := by
    change 0<(M z.2-2*realComplex a).re
    have hz' : (2*realComplex a).re = 2*(a:ℝ) := by rw [two_mul]; simp [realComplex,two_mul]
    rw [Complex.sub_re,hz']
    exact sub_pos.mpr haC
  have hop : ContinuousAt (intrinsicHol h ∘ J) z :=
    ((intrinsicHol_operator_holomorphic h _ hj).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hj)).continuousAt.comp hJ.continuousAt
  have hU' : jL z∈(univ : Set P) ×ˢ U := ⟨mem_univ _,hz.2.1.1⟩
  have hV' : jR z∈(univ : Set P) ×ˢ V := ⟨mem_univ _,hz.2.1.2⟩
  have hcA : ContinuousAt ((fun w : P×(Fin m→ℂ) => A a w.1 w.2) ∘ jL) z :=
    ((hA a ha (jL z) hU').continuousAt ((isOpen_univ.prod hU).mem_nhds hU')).comp hcL.continuousAt
  have hcB : ContinuousAt ((fun w : P×(Fin n→ℂ) => B a w.1 w.2) ∘ jR) z :=
    ((hB a ha (jR z) hV').continuousAt ((isOpen_univ.prod hV).mem_nhds hV')).comp hcR.continuousAt
  have hprop : ContinuousAt (fun w : P×(Fin k→ℂ) => intrinsicHol h (J w) (B a w.1 (R w.2))) z :=
    hop.clm_apply hcB
  have hfix : ContinuousAt (fun w : P×(Fin k→ℂ) =>
      inner ℂ (A a w.1 (L (C w.2))) (intrinsicHol h (J w) (B a w.1 (R w.2)))) z :=
    hcA.inner hprop
  apply (hfix.congr ?_).continuousWithinAt
  have hO' : IsOpen {w : P×(Fin k→ℂ) | 2*(a:ℝ)<(M w.2).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (M.continuous.comp continuous_snd))
  filter_upwards [hS.mem_nhds hz,hO'.mem_nhds haC] with w hw hwC
  exact (fullGap_eq_of_anchor h (fun b' => A b' w.1 (L (C w.2))) (fun b' => B b' w.1 (R w.2))
    (hAd w.1 _ hw.2.1.1) (hBd w.1 _ hw.2.1.2) ha hw.2.2 hwC).symm

#print axioms actual_mixed_center_joint_continuous

end OSWPointJetsComplex

noncomputable section
namespace OSWActualAngleSolid
open Set Filter
open scoped Topology

def CoordinateSolid {n : ℕ} (A : Set (Fin n→ℝ)) : Prop :=
  ∀ x ∈ A, ∀ y : Fin n→ℝ, (∀ i, |y i|≤|x i|) → y∈A

private def scaleCoordinates {n : ℕ} (c : Fin n→ℝ) : (Fin n→ℝ) →ₗ[ℝ] (Fin n→ℝ) where
  toFun x i := c i*x i
  map_add' x y := by funext i; simp [mul_add]
  map_smul' a x := by funext i; simp [smul_eq_mul,mul_left_comm]

private theorem scaleCoordinates_continuous {n : ℕ} (c : Fin n→ℝ) :
    Continuous (scaleCoordinates c) :=
  continuous_pi fun i => continuous_const.mul (continuous_apply i)

private theorem absolute_compression {n : ℕ} {x y : Fin n→ℝ}
    (h : ∀ i, |y i|≤|x i|) :
    ∃ c : Fin n→ℝ, (∀ i, |c i|≤1) ∧ scaleCoordinates c x = y := by
  let c (i : Fin n) := y i/x i
  refine ⟨c,fun i => ?_,?_⟩
  · change |y i/x i|≤1
    by_cases h0 : x i=0
    · simp [h0]
    · rw [abs_div,div_le_one₀ (abs_pos.mpr h0)]
      exact h i
  · funext i
    change y i/x i*x i=y i
    by_cases h0 : x i=0
    · have hy : y i=0 := by simpa only [h0,abs_zero,abs_nonpos_iff] using h i
      simp [hy]
    · exact div_mul_cancel₀ _ h0

private theorem scaleCoordinates_mapsTo {n : ℕ} {A : Set (Fin n→ℝ)}
    (hA : CoordinateSolid A) {c : Fin n→ℝ} (hc : ∀ i, |c i|≤1) :
    MapsTo (scaleCoordinates c) A A := by
  intro x hx
  apply hA x hx
  intro i
  change |c i*x i|≤|x i|
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hc i)

/-- The actual angular convexification preserves coordinatewise
contracts, including noninvertible contractions. -/
theorem coordinateSolid_convexHull {n : ℕ} {A : Set (Fin n→ℝ)}
    (hA : CoordinateSolid A) : CoordinateSolid (convexHull ℝ A) := by
  intro x hx y h
  obtain ⟨c,hc,rfl⟩ := absolute_compression h
  have hm := scaleCoordinates_mapsTo hA hc
  have hConv : Convex ℝ ((scaleCoordinates c) ⁻¹' convexHull ℝ A) :=
    (convex_convexHull ℝ A).linear_preimage (scaleCoordinates c)
  have hpre : A ⊆ (scaleCoordinates c) ⁻¹' convexHull ℝ A := by
    intro z hz
    change scaleCoordinates c z ∈ convexHull ℝ A
    exact subset_convexHull ℝ A (hm hz)
  exact convexHull_min hpre hConv hx

theorem coordinateSolid_closure {n : ℕ} {A : Set (Fin n→ℝ)}
    (hA : CoordinateSolid A) : CoordinateSolid (closure A) := by
  intro x hx y h
  obtain ⟨c,hc,rfl⟩ := absolute_compression h
  have hm := scaleCoordinates_mapsTo hA hc
  have hClosed : IsClosed ((scaleCoordinates c) ⁻¹' closure A) :=
    isClosed_closure.preimage (scaleCoordinates_continuous c)
  have hpre : A ⊆ (scaleCoordinates c) ⁻¹' closure A := by
    intro z hz
    change scaleCoordinates c z ∈ closure A
    exact subset_closure (hm hz)
  exact closure_minimal hpre hClosed hx

/-- Shrinkage preserves the interior too, without assuming the
coordinate contraction is invertible. First move the original
point slightly out in each signed coordinate, then use a full box
about the contracted point. -/
theorem coordinateSolid_interior {n : ℕ} {A : Set (Fin n→ℝ)}
    (hA : CoordinateSolid A) : CoordinateSolid (interior A) := by
  intro x hx y h
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let e := r/2
  have he : 0<e := by dsimp [e]; positivity
  let v (i : Fin n) := if 0≤x i then x i+e else x i-e
  have hv (i : Fin n) : |v i|=|x i|+e := by
    by_cases hi : 0≤x i
    · simp only [v,if_pos hi,abs_of_nonneg hi,abs_of_nonneg (add_nonneg hi he.le)]
    · have hn := le_of_not_ge hi
      simp only [v,if_neg hi,abs_of_nonpos hn,abs_of_nonpos (by linarith : x i-e≤0)]
      ring
  have hdist : ‖v-x‖≤e := by
    apply (pi_norm_le_iff_of_nonneg he.le).2
    intro i
    by_cases hi : 0≤x i
    · change |v i-x i|≤e
      simp only [v,if_pos hi,add_sub_cancel_left,abs_of_pos he,le_rfl]
    · change |v i-x i|≤e
      have h : x i-e-x i = -e := by ring
      simp only [v,if_neg hi,h,abs_neg,abs_of_pos he,le_rfl]
  have hvA : v∈A := hB (by rw [Metric.mem_ball,dist_eq_norm]; exact hdist.trans_lt (by dsimp [e]; linarith))
  have hball : Metric.ball y e⊆A := by
    intro z hz
    apply hA v hvA
    intro i
    have h0 : |z i-y i|≤e := by
      change ‖(z-y) i‖≤e
      have hn : ‖z-y‖≤e := (by simpa only [Metric.mem_ball,dist_eq_norm] using hz : ‖z-y‖<e).le
      exact (pi_norm_le_iff_of_nonneg he.le).1 hn i
    rw [hv]
    calc
      _ = |(z i-y i)+y i| := by rw [sub_add_cancel]
      _ ≤ |z i-y i|+|y i| := abs_add_le _ _
      _ ≤ _ := by linarith [h i]
  exact mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨e,he,hball⟩)

theorem coordinateSolid_closed_convex_interior {n : ℕ} {A : Set (Fin n→ℝ)}
    (hA : CoordinateSolid A) : CoordinateSolid (interior (closure (convexHull ℝ A))) :=
  coordinateSolid_interior (coordinateSolid_closure (coordinateSolid_convexHull hA))

#print axioms coordinateSolid_closed_convex_interior
end OSWActualAngleSolid


noncomputable section
namespace OSWActualAngleSolid
open Set Filter
open scoped Topology BigOperators

/-- A genuine cut: the indicated single middle gap separates a
left packet with reversed slots from a right packet in forward order. -/
structure TimeCut (k : ℕ) where
  left : ℕ
  right : ℕ
  arity : left+(right+1)=k

def TimeCut.paste {k} (s : TimeCut k) (l : Fin s.left→ℝ) (t : ℝ)
    (r : Fin s.right→ℝ) : Fin k→ℝ :=
  fun i => Fin.append (fun j => -l j.rev) (Fin.cons t r) (Fin.cast s.arity.symm i)

@[simp] theorem TimeCut.paste_left {k} (s : TimeCut k) (l : Fin s.left→ℝ) (t : ℝ)
    (r : Fin s.right→ℝ) (j : Fin s.left) :
    s.paste l t r (Fin.cast s.arity (Fin.castAdd (s.right+1) j)) = -l j.rev := by
  simp [TimeCut.paste]

@[simp] theorem TimeCut.paste_middle {k} (s : TimeCut k) (l : Fin s.left→ℝ) (t : ℝ)
    (r : Fin s.right→ℝ) :
    s.paste l t r (Fin.cast s.arity (Fin.natAdd s.left (0:Fin (s.right+1)))) = t := by
  simp [TimeCut.paste]

@[simp] theorem TimeCut.paste_right {k} (s : TimeCut k) (l : Fin s.left→ℝ) (t : ℝ)
    (r : Fin s.right→ℝ) (j : Fin s.right) :
    s.paste l t r (Fin.cast s.arity (Fin.natAdd s.left j.succ)) = r j := by
  simp [TimeCut.paste]

def TimeCut.leftPart {k} (s : TimeCut k) (w : Fin k→ℝ) : Fin s.left→ℝ :=
  fun j => -w (Fin.cast s.arity (Fin.castAdd (s.right+1) j.rev))

def TimeCut.middlePart {k} (s : TimeCut k) (w : Fin k→ℝ) : ℝ :=
  w (Fin.cast s.arity (Fin.natAdd s.left (0:Fin (s.right+1))))

def TimeCut.rightPart {k} (s : TimeCut k) (w : Fin k→ℝ) : Fin s.right→ℝ :=
  fun j => w (Fin.cast s.arity (Fin.natAdd s.left j.succ))

theorem TimeCut.paste_parts {k} (s : TimeCut k) (w : Fin k→ℝ) :
    s.paste (s.leftPart w) (s.middlePart w) (s.rightPart w) = w := by
  funext i
  have h : Fin.cast s.arity (Fin.cast s.arity.symm i)=i := by simp
  rw [←h]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) (Fin.cast s.arity.symm i)
  · simp [TimeCut.leftPart]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [TimeCut.middlePart]
    · simp [TimeCut.rightPart]

def actualDoubleAngle (m : ℕ) (v : Fin m→ℝ) : Fin (m+(m+1))→ℝ :=
  (TimeCut.mk m m rfl).paste v 0 v

theorem paste_abs_domination {k} (s : TimeCut k)
    {l l' : Fin s.left→ℝ} {t t' : ℝ} {r r' : Fin s.right→ℝ}
    (hl : ∀ j, |l' j|≤|l j|) (ht : |t'|≤|t|) (hr : ∀ j, |r' j|≤|r j|) :
    ∀ i, |s.paste l' t' r' i|≤|s.paste l t r i| := by
  intro i
  have h : Fin.cast s.arity (Fin.cast s.arity.symm i)=i := by simp
  rw [←h]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) (Fin.cast s.arity.symm i)
  · simpa only [TimeCut.paste_left,abs_neg] using hl j.rev
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [TimeCut.paste_middle] using ht
    · simpa only [TimeCut.paste_right] using hr j

private def trueClosedCutSeed (θ : ℝ) (D : (m : ℕ) → Set (Fin m→ℝ))
    (k : ℕ) : Set (Fin k→ℝ) :=
  {w | ∃ (s : TimeCut k) (l : Fin s.left→ℝ) (t : ℝ) (r : Fin s.right→ℝ),
      l∈D s.left ∧ t∈Icc (-θ) θ ∧ r∈D s.right ∧ w=s.paste l t r}

def actualClosedAngleStage (θ : ℝ) : (N k : ℕ) → Set (Fin k→ℝ)
  | 0, _ => {0}
  | N+1, k => if k=0 then {0} else closure (convexHull ℝ
      (trueClosedCutSeed θ (fun m => actualDoubleAngle m ⁻¹' actualClosedAngleStage θ N (m+(m+1))) k))

def actualClosedStateAngle (θ : ℝ) (N m : ℕ) : Set (Fin m→ℝ) :=
  actualDoubleAngle m ⁻¹' actualClosedAngleStage θ N (m+(m+1))

private theorem trueClosedCutSeed_solid {θ : ℝ} {D : (m : ℕ) → Set (Fin m→ℝ)}
    (hD : ∀ m,CoordinateSolid (D m)) (k : ℕ) : CoordinateSolid (trueClosedCutSeed θ D k) := by
  intro x hx y h
  obtain ⟨s,l,t,r,hl,ht,hr,rfl⟩ := hx
  have hL : s.leftPart y∈D s.left := by
    apply hD s.left l hl
    intro j
    simpa only [TimeCut.leftPart,TimeCut.paste_left,abs_neg,Fin.rev_rev] using
      h (Fin.cast s.arity (Fin.castAdd (s.right+1) j.rev))
  have hT : s.middlePart y∈Icc (-θ) θ := by
    apply abs_le.mp
    have ht' := abs_le.mpr ht
    exact (show |s.middlePart y|≤|t| by
      simpa only [TimeCut.middlePart,TimeCut.paste_middle] using
        h (Fin.cast s.arity (Fin.natAdd s.left (0:Fin (s.right+1))))).trans ht'
  have hR : s.rightPart y∈D s.right := by
    apply hD s.right r hr
    intro j
    simpa only [TimeCut.rightPart,TimeCut.paste_right] using
      h (Fin.cast s.arity (Fin.natAdd s.left j.succ))
  exact ⟨s,_,_,_,hL,hT,hR,(s.paste_parts y).symm⟩

private theorem singleton_zero_coordinateSolid (k : ℕ) : CoordinateSolid ({0} : Set (Fin k→ℝ)) := by
  intro x hx y h
  have hx0 : x=0 := hx
  apply Set.mem_singleton_iff.mpr
  funext i
  have hn : |y i|≤0 := by simpa [hx0] using h i
  change y i=(0:ℝ)
  simpa only [abs_nonpos_iff] using hn

/-- The simultaneous closed angular recursion has the exact solidity
required by the same-state charts and the regulator-removal argument. -/
theorem actualClosedAngleStage_solid (θ : ℝ) (N k : ℕ) :
    CoordinateSolid (actualClosedAngleStage θ N k) := by
  induction N generalizing k with
  | zero => exact singleton_zero_coordinateSolid k
  | succ N ih =>
    by_cases hk : k=0
    · simpa only [actualClosedAngleStage,if_pos hk] using singleton_zero_coordinateSolid k
    · simp only [actualClosedAngleStage,if_neg hk]
      apply coordinateSolid_closure
      apply coordinateSolid_convexHull
      apply trueClosedCutSeed_solid
      intro m x hx y hy
      apply ih (m+(m+1)) _ hx
      exact paste_abs_domination _ hy (le_refl |(0:ℝ)|) hy

theorem closed_angle_contains_each_reflected_cut (θ : ℝ) (N : ℕ)
    {k : ℕ} (hk : k≠0) (s : TimeCut k)
    {l : Fin s.left→ℝ} {t : ℝ} {r : Fin s.right→ℝ}
    (hl : l∈actualClosedStateAngle θ N s.left) (ht : t∈Icc (-θ) θ)
    (hr : r∈actualClosedStateAngle θ N s.right) :
    s.paste l t r∈actualClosedAngleStage θ (N+1) k := by
  rw [actualClosedAngleStage,if_neg hk]
  exact subset_closure (subset_convexHull ℝ _ ⟨s,l,t,r,hl,ht,hr,rfl⟩)

theorem actualClosedAngleStage_convex (θ : ℝ) (N k : ℕ) :
    Convex ℝ (actualClosedAngleStage θ N k) := by
  cases N with
  | zero => exact convex_singleton _
  | succ N =>
    by_cases hk : k=0
    · simpa only [actualClosedAngleStage,if_pos hk] using (convex_singleton (𝕜 := ℝ) (0 : Fin k→ℝ))
    · rw [actualClosedAngleStage,if_neg hk]
      exact (convex_convexHull ℝ _).closure

#print axioms actualClosedAngleStage_solid
#print axioms closed_angle_contains_each_reflected_cut
theorem TimeCut.paste_zero {k} (s : TimeCut k) : s.paste 0 0 0=0 := by
  have hl : s.leftPart (0:Fin k→ℝ)=0 := by funext j; change -(0:ℝ)=0; simp
  have hm : s.middlePart (0:Fin k→ℝ)=0 := rfl
  have hr : s.rightPart (0:Fin k→ℝ)=0 := rfl
  simpa only [hl,hm,hr] using s.paste_parts (0:Fin k→ℝ)

theorem actualClosedAngleStage_zero {θ : ℝ} (hθ : 0≤θ) (N k : ℕ) :
    0∈actualClosedAngleStage θ N k := by
  induction N generalizing k with
  | zero => exact Set.mem_singleton _
  | succ N ih =>
    by_cases hk : k=0
    · simp [actualClosedAngleStage,hk]
    · let s : TimeCut k := ⟨0,k-1,by omega⟩
      rw [←s.paste_zero]
      apply closed_angle_contains_each_reflected_cut θ N hk s ?_ ⟨by linarith,hθ⟩ ?_
      all_goals
        simp only [actualClosedStateAngle,mem_preimage,actualDoubleAngle,TimeCut.paste_zero]
        exact ih _

def TimeCut.ofIndex {k} (i : Fin k) : TimeCut k :=
  ⟨i.val,k-(i.val+1),by omega⟩

def angularAxis {k} (i : Fin k) (t : ℝ) : Fin k→ℝ :=
  fun j => if j=i then t else 0

theorem TimeCut.paste_zero_sides {k} (i : Fin k) (t : ℝ) :
    (TimeCut.ofIndex i).paste 0 t 0=angularAxis i t := by
  let s := TimeCut.ofIndex i
  change s.paste 0 t 0=_
  funext j
  have h : Fin.cast s.arity (Fin.cast s.arity.symm j)=j := by simp
  rw [←h]
  refine Fin.addCases (fun q => ?_) (fun q => ?_) (Fin.cast s.arity.symm j)
  · have hne : Fin.cast s.arity (Fin.castAdd (s.right+1) q) ≠ i := by
      intro he
      have hv := congrArg Fin.val he
      have hq : q.val < i.val := q.isLt
      change q.val=i.val at hv
      omega
    simp [angularAxis,hne]
  · refine Fin.cases ?_ (fun q => ?_) q
    · have hi : Fin.cast s.arity (Fin.natAdd s.left (0:Fin (s.right+1)))=i := by
        apply Fin.ext
        change s.left+0=i.val
        rfl
      exact (s.paste_middle 0 t 0).trans (by simp [angularAxis,hi])
    · have hne : Fin.cast s.arity (Fin.natAdd s.left q.succ) ≠ i := by
        intro he
        have hv := congrArg Fin.val he
        change s.left+(q.val+1)=i.val at hv
        have hs : s.left=i.val := rfl
        omega
      simp [angularAxis,hne]

theorem actualClosedAngleStage_axis {θ : ℝ} (hθ : 0≤θ) (N : ℕ) {k : ℕ} (i : Fin k)
    {t : ℝ} (ht : |t|≤θ) : angularAxis i t∈actualClosedAngleStage θ (N+1) k := by
  have hk : k≠0 := Nat.ne_of_gt ((Nat.zero_le i.val).trans_lt i.isLt)
  rw [← TimeCut.paste_zero_sides]
  apply closed_angle_contains_each_reflected_cut θ N hk (TimeCut.ofIndex i) ?_ (abs_le.mp ht) ?_
  all_goals
    simp only [actualClosedStateAngle,mem_preimage,actualDoubleAngle,TimeCut.paste_zero]
    exact actualClosedAngleStage_zero hθ N _

theorem actualClosedAngleStage_origin_interior {θ : ℝ} (hθ : 0<θ) (N : ℕ)
    {k : ℕ} (hk : 0<k) : 0∈interior (actualClosedAngleStage θ (N+1) k) := by
  classical
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff]
  refine ⟨θ/((k:ℝ)+1),by positivity,?_⟩
  intro y hy
  have hy' : ‖y‖≤θ/((k:ℝ)+1) := (by simpa only [Metric.mem_ball,dist_zero_right] using hy :
    ‖y‖<θ/((k:ℝ)+1)).le
  let p (i : Fin k) := angularAxis i ((k:ℝ)*y i)
  have hP (i : Fin k) : p i∈actualClosedAngleStage θ (N+1) k := by
    apply actualClosedAngleStage_axis hθ.le
    have hi := (pi_norm_le_iff_of_nonneg (by positivity : 0≤θ/((k:ℝ)+1))).1 hy' i
    rw [abs_mul,abs_of_pos hkR]
    calc
      _ ≤ ((k:ℝ)+1)*(θ/((k:ℝ)+1)) := mul_le_mul (by linarith)
        (by simpa only [Real.norm_eq_abs] using hi) (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hsum : ∑ _i : Fin k, (k:ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hkR.ne']
  have hh := (actualClosedAngleStage_convex θ (N+1) k).sum_mem (t := Finset.univ)
    (fun (_i : Fin k) _ => inv_nonneg.mpr hkR.le) hsum (fun i _ => hP i)
  have hEq : (∑ i, (k:ℝ)⁻¹ • p i) = y := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [p,angularAxis,←mul_assoc,inv_mul_cancel₀ hkR.ne']
    · intro i _ hij
      simp [p,angularAxis,Ne.symm hij]
    · simp
  rwa [hEq] at hh

/-- Interiority of the true diagonal cut is exactly interiority in
its independent packet coordinates, because the scalar angular
chart is convex and contains a neighborhood of zero. -/
theorem linear_preimage_interior_from_origin {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : G→L[ℝ] E) {C : Set E} (hC : Convex ℝ C) (h0 : 0∈interior C) :
    L ⁻¹' interior C = interior (L ⁻¹' C) := by
  apply Set.Subset.antisymm
  · exact interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage L.continuous)
  · intro x hx
    let f (a : ℝ) := a • x
    have hf : Continuous f := continuous_id.smul continuous_const
    have hn : f ⁻¹' (L ⁻¹' C)∈𝓝 (1:ℝ) := by
      apply hf.continuousAt.preimage_mem_nhds
      simpa only [f,one_smul] using mem_interior_iff_mem_nhds.mp hx
    obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hn
    let d := 1+r/2
    have hd : 1<d := by dsimp [d]; linarith
    have hB : d∈Metric.ball (1:ℝ) r := by
      have he : d-1=r/2 := by dsimp [d]; ring
      rw [Metric.mem_ball,Real.dist_eq,he,abs_of_pos (by positivity : 0<r/2)]
      linarith
    have hxD : L (d • x)∈C := hR hB
    have hd0 : 0<d := zero_lt_one.trans hd
    have ht : d⁻¹∈Ico (0:ℝ) 1 := ⟨inv_nonneg.mpr hd0.le,(inv_lt_one₀ hd0).2 hd⟩
    have hs : 1-d⁻¹∈Ioc (0:ℝ) 1 := ⟨sub_pos.mpr ht.2,sub_le_self _ ht.1⟩
    have he : L (d • x)+(1-d⁻¹) • ((0:E)-L (d • x)) = L x := by
      have hmul : (1-d⁻¹)*d=d-1 := by rw [sub_mul,one_mul,inv_mul_cancel₀ hd0.ne']
      rw [map_smul,zero_sub,smul_neg,smul_smul,hmul,sub_smul,one_smul]
      abel
    change L x∈interior C
    rw [←he]
    exact hC.add_smul_sub_mem_interior' (subset_closure hxD) h0 hs

#print axioms actualClosedAngleStage_origin_interior
#print axioms linear_preimage_interior_from_origin

end OSWActualAngleSolid

noncomputable section
namespace OSWAngleHullInterior
open Set Filter
open scoped Topology Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every closed diagonal angular point may be reached by the same
radial scale on the entire physical packet; no boundary angle is used
as an actual seed strip. -/
theorem convex_closed_scale_mem_open {C : Set E} (hC : Convex ℝ C)
    (h0 : (0:E) ∈ interior C) {x : E} (hx : x ∈ closure C)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : t • x ∈ interior C := by
  have hs : 1-t ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr ht.2,sub_le_self _ ht.1⟩
  have he : x + (1-t) • ((0:E)-x) = t • x := by
    simp only [zero_sub,smul_neg,sub_smul,one_smul]
    abel
  rw [← he]
  exact hC.add_smul_sub_mem_interior' hx h0 hs

/-- In extracting the all-angle recursion, replacing the closed
geometric seeds by genuinely admissible open cuts preserves the
entire holomorphic domain, not just a smaller cone or the centre. -/
theorem open_cut_hull_interior_eq {A B : Set E} (hAB : A ⊆ B)
    (hShrink : ∀ b ∈ B, ∀ t ∈ Ico (0:ℝ) 1, t • b ∈ A)
    (h0 : (0:E) ∈ interior (convexHull ℝ A)) :
    interior (convexHull ℝ A) = interior (closure (convexHull ℝ B)) := by
  have hb : B ⊆ closure A := by
    intro b hb
    let s (n : ℕ) : ℝ := 1-1/((n:ℝ)+1)
    have hs : Tendsto s atTop (𝓝 (1:ℝ)) := by
      have hConst : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 (1:ℝ)) := tendsto_const_nhds
      have h := hConst.sub (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0))
      simpa only [sub_zero] using h
    have ht : Tendsto (fun n => s n • b) atTop (𝓝 b) := by
      simpa only [one_smul] using hs.smul_const b
    apply mem_closure_of_tendsto ht
    apply Eventually.of_forall
    intro n
    have hp : 0 < (1:ℝ)/((n:ℝ)+1) := by positivity
    have hq : (1:ℝ)/((n:ℝ)+1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).2
      simp
    exact hShrink b hb (s n) (show s n ∈ Ico (0:ℝ) 1 from ⟨sub_nonneg.mpr hq,sub_lt_self _ hp⟩)
  have hLeft : closure (convexHull ℝ A) ⊆ closure (convexHull ℝ B) :=
    closure_mono (convexHull_mono hAB)
  have hRight : closure (convexHull ℝ B) ⊆ closure (convexHull ℝ A) :=
    closure_minimal
      (convexHull_min (hb.trans (closure_mono (subset_convexHull ℝ A))) (convex_convexHull ℝ A).closure)
      isClosed_closure
  rw [← Set.Subset.antisymm hLeft hRight]
  exact ((convex_convexHull ℝ A).interior_closure_eq_interior_of_nonempty_interior ⟨0,h0⟩).symm

/-- A continuous linear coordinate symmetry that preserves the actual
cut seeds acts throughout the interior of the convex log base. -/
theorem linearSymmetry_preserves_cut_hull_interior {S : Set E} (L : E ≃L[ℝ] E)
    (hS : MapsTo L S S) :
    MapsTo L (interior (convexHull ℝ S)) (interior (convexHull ℝ S)) := by
  have hPre : Convex ℝ (L ⁻¹' convexHull ℝ S) :=
    (convex_convexHull ℝ S).linear_preimage L.toLinearEquiv.toLinearMap
  have hHull : MapsTo L (convexHull ℝ S) (convexHull ℝ S) :=
    convexHull_min (fun x hx => subset_convexHull ℝ S (hS hx)) hPre
  have hImage : L '' interior (convexHull ℝ S) ⊆ convexHull ℝ S := by
    rintro y ⟨x,hx,rfl⟩
    exact hHull (interior_subset hx)
  have hO : IsOpen (L '' interior (convexHull ℝ S)) :=
    L.toHomeomorph.isOpenMap _ isOpen_interior
  intro x hx
  exact interior_maximal hImage hO ⟨x,hx,rfl⟩

#print axioms convex_closed_scale_mem_open
#print axioms open_cut_hull_interior_eq
#print axioms linearSymmetry_preserves_cut_hull_interior
end OSWAngleHullInterior


namespace OSWAngleHullInterior
open Set Filter
open scoped Topology Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- This is the genuine finite packet-cut family. The two state blocks
may live in different gap dimensions for every split. The closure
argument changes neither block nor the middle coordinate independently:
all three are shrunk by the same scalar before forming the log hull. -/
theorem genuine_cut_union_interior_eq {I : Type*} {L R : I → Type*}
    [∀ i, NormedAddCommGroup (L i)] [∀ i, NormedSpace ℝ (L i)]
    [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)]
    (cut : ∀ i, ((L i) × ℝ × (R i)) →ₗ[ℝ] E)
    (A : ∀ i, Set (L i)) (B : ∀ i, Set (R i)) {θ : ℝ} (hθ : 0 < θ)
    (hAc : ∀ i, Convex ℝ (A i)) (hBc : ∀ i, Convex ℝ (B i))
    (hA0 : ∀ i, (0:L i) ∈ interior (A i)) (hB0 : ∀ i, (0:R i) ∈ interior (B i))
    (h0 : (0:E) ∈ interior (convexHull ℝ
      (⋃ i, cut i '' (interior (A i) ×ˢ Ioo (-θ) θ ×ˢ interior (B i))))) :
    interior (convexHull ℝ (⋃ i, cut i '' (interior (A i) ×ˢ Ioo (-θ) θ ×ˢ interior (B i)))) =
      interior (closure (convexHull ℝ (⋃ i, cut i '' (closure (A i) ×ˢ Icc (-θ) θ ×ˢ closure (B i))))) := by
  apply open_cut_hull_interior_eq ?_ ?_ h0
  · intro z hz
    obtain ⟨i,p,⟨hx,hm,hy⟩,rfl⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i,p,⟨subset_closure (interior_subset hx),Ioo_subset_Icc_self hm,
      subset_closure (interior_subset hy)⟩,rfl⟩
  · intro z hz t ht
    obtain ⟨i,p,⟨hx,hm,hy⟩,rfl⟩ := mem_iUnion.mp hz
    have hl : t • p.1 ∈ interior (A i) := convex_closed_scale_mem_open (hAc i) (hA0 i) hx ht
    have hr : t • p.2.2 ∈ interior (B i) := convex_closed_scale_mem_open (hBc i) (hB0 i) hy ht
    have hma : |p.2.1| ≤ θ := abs_le.mpr hm
    have htM : |t*p.2.1| < θ := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left hma ht.1).trans_lt
        (by simpa using mul_lt_mul_of_pos_right ht.2 hθ)
    exact mem_iUnion.mpr ⟨i,t • p,⟨hl,abs_lt.mp htM,hr⟩,(cut i).map_smul t p⟩

#print axioms genuine_cut_union_interior_eq
end OSWAngleHullInterior

noncomputable section
namespace OSWActualAngleSolid
open Set Filter
open scoped Topology BigOperators

theorem TimeCut.paste_smul {k} (s : TimeCut k) (a : ℝ) (l : Fin s.left→ℝ)
    (t : ℝ) (r : Fin s.right→ℝ) :
    s.paste (a • l) (a*t) (a • r) = a • s.paste l t r := by
  funext i
  have h : Fin.cast s.arity (Fin.cast s.arity.symm i)=i := by simp
  rw [←h]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) (Fin.cast s.arity.symm i)
  · simp [smul_eq_mul]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [smul_eq_mul]
    · simp [smul_eq_mul]

/-- The actual vector-angle map has the same reversed first block
and duplicated independent gaps as the physical Hilbert diagonal. -/
def actualDoubleAngleCLM (m : ℕ) : (Fin m→ℝ) →L[ℝ] (Fin (m+(m+1))→ℝ) :=
  ContinuousLinearMap.pi fun j => Fin.addCases
    (fun i : Fin m => -(ContinuousLinearMap.proj i.rev : (Fin m→ℝ)→L[ℝ] ℝ))
    (fun i : Fin (m+1) => Fin.cases (0 : (Fin m→ℝ)→L[ℝ] ℝ)
      (fun q : Fin m => ContinuousLinearMap.proj q) i) j

@[simp] theorem actualDoubleAngleCLM_apply (m : ℕ) (x : Fin m→ℝ) :
    actualDoubleAngleCLM m x = actualDoubleAngle m x := by
  funext j
  refine Fin.addCases (fun i : Fin m => ?_) (fun i : Fin (m+1) => ?_) j
  · simp [actualDoubleAngleCLM,actualDoubleAngle,TimeCut.paste]
  · refine Fin.cases ?_ (fun i : Fin m => ?_) i
    · simp [actualDoubleAngleCLM,actualDoubleAngle,TimeCut.paste]
    · simp [actualDoubleAngleCLM,actualDoubleAngle,TimeCut.paste]

private theorem actualClosedStateAngle_convex (θ : ℝ) (N m : ℕ) :
    Convex ℝ (actualClosedStateAngle θ N m) := by
  change Convex ℝ (actualDoubleAngle m ⁻¹' actualClosedAngleStage θ N (m+(m+1)))
  have he : (⇑(actualDoubleAngleCLM m))=actualDoubleAngle m := funext (actualDoubleAngleCLM_apply m)
  rw [←he]
  exact (actualClosedAngleStage_convex θ N (m+(m+1))).linear_preimage (actualDoubleAngleCLM m).toLinearMap

/-- No loss of angle at the doubled-state preimage: the open
diagonal can be formed before or after taking the interior. -/
theorem actualStateAngle_open_preimage {θ : ℝ} (hθ : 0<θ) {N : ℕ} (hN : 0<N) (m : ℕ) :
    actualDoubleAngle m ⁻¹' interior (actualClosedAngleStage θ N (m+(m+1))) =
      interior (actualClosedStateAngle θ N m) := by
  cases N with
  | zero => omega
  | succ N =>
    have he : (⇑(actualDoubleAngleCLM m))=actualDoubleAngle m := funext (actualDoubleAngleCLM_apply m)
    unfold actualClosedStateAngle
    rw [←he]
    exact linear_preimage_interior_from_origin _ (actualClosedAngleStage_convex θ (N+1) _)
      (actualClosedAngleStage_origin_interior hθ N (by omega))

private theorem actualClosedStateAngle_origin_interior {θ : ℝ} (hθ : 0<θ)
    {N : ℕ} (hN : 0<N) (m : ℕ) :
    0∈interior (actualClosedStateAngle θ N m) := by
  rw [←actualStateAngle_open_preimage hθ hN m]
  rw [mem_preimage,←actualDoubleAngleCLM_apply,map_zero]
  cases N with
  | zero => omega
  | succ N => exact actualClosedAngleStage_origin_interior hθ N (by omega)

def trueOpenCutSeed (θ : ℝ) (N k : ℕ) : Set (Fin k→ℝ) :=
  {w | ∃ (s : TimeCut k) (l : Fin s.left→ℝ) (t : ℝ) (r : Fin s.right→ℝ),
      l∈interior (actualClosedStateAngle θ N s.left) ∧
        t∈Ioo (-θ) θ ∧ r∈interior (actualClosedStateAngle θ N s.right) ∧ w=s.paste l t r}

private theorem trueOpenCutSeed_origin {θ : ℝ} (hθ : 0<θ) {N k : ℕ}
    (hN : 0<N) (hk : 0<k) :
    0∈interior (convexHull ℝ (trueOpenCutSeed θ N k)) := by
  let s : TimeCut k := ⟨0,k-1,by omega⟩
  let V : Set (Fin k→ℝ) :=
    (s.leftPart ⁻¹' interior (actualClosedStateAngle θ N s.left)) ∩
      (s.middlePart ⁻¹' Ioo (-θ) θ) ∩ (s.rightPart ⁻¹' interior (actualClosedStateAngle θ N s.right))
  have hL : Continuous s.leftPart :=
    continuous_pi fun j => (continuous_apply (Fin.cast s.arity (Fin.castAdd (s.right+1) j.rev))).neg
  have hM : Continuous s.middlePart :=
    continuous_apply (Fin.cast s.arity (Fin.natAdd s.left (0:Fin (s.right+1))))
  have hR : Continuous s.rightPart :=
    continuous_pi fun j => continuous_apply (Fin.cast s.arity (Fin.natAdd s.left j.succ))
  have hV : IsOpen V := ((isOpen_interior.preimage hL).inter (isOpen_Ioo.preimage hM)).inter
    (isOpen_interior.preimage hR)
  have h0 : 0∈V := by
    have hl : s.leftPart (0:Fin k→ℝ)=0 := by funext j; change -(0:ℝ)=0; simp
    have hm : s.middlePart (0:Fin k→ℝ)=0 := rfl
    have hr : s.rightPart (0:Fin k→ℝ)=0 := rfl
    simp only [V,mem_inter_iff,mem_preimage,hl,hm,hr]
    exact ⟨⟨actualClosedStateAngle_origin_interior hθ hN _,⟨by linarith,hθ⟩⟩,
      actualClosedStateAngle_origin_interior hθ hN _⟩
  have hU : V ⊆ trueOpenCutSeed θ N k := by
    intro w hw
    exact ⟨s,_,_,_,hw.1.1,hw.1.2,hw.2,(s.paste_parts w).symm⟩
  exact (interior_maximal (hU.trans (subset_convexHull ℝ _)) hV) h0

/-- This is the actual chart boundary for positive iterations: the
analytic envelope of the open reflected cuts equals the interior of
the closed geometric stage, including all angled cuts, not only an
inscribed product box. -/
theorem actual_open_cut_hull_eq_stage {θ : ℝ} (hθ : 0<θ) {N k : ℕ}
    (hN : 0<N) (hk : 0<k) :
    interior (convexHull ℝ (trueOpenCutSeed θ N k)) = interior (actualClosedAngleStage θ (N+1) k) := by
  rw [actualClosedAngleStage,if_neg hk.ne']
  apply OSWAngleHullInterior.open_cut_hull_interior_eq ?_ ?_ (trueOpenCutSeed_origin hθ hN hk)
  · intro z hz
    obtain ⟨s,l,t,r,hl,ht,hr,rfl⟩ := hz
    exact ⟨s,l,t,r,interior_subset hl,Ioo_subset_Icc_self ht,interior_subset hr,rfl⟩
  · intro z hz a ha
    obtain ⟨s,l,t,r,hl,ht,hr,rfl⟩ := hz
    have hL := OSWAngleHullInterior.convex_closed_scale_mem_open
      (actualClosedStateAngle_convex θ N s.left)
      (actualClosedStateAngle_origin_interior hθ hN s.left) (subset_closure hl) ha
    have hR := OSWAngleHullInterior.convex_closed_scale_mem_open
      (actualClosedStateAngle_convex θ N s.right)
      (actualClosedStateAngle_origin_interior hθ hN s.right) (subset_closure hr) ha
    have hT : a*t∈Ioo (-θ) θ := abs_lt.mp (by
      rw [abs_mul,abs_of_nonneg ha.1]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) ha.1).trans_lt
        (by simpa using mul_lt_mul_of_pos_right ha.2 hθ))
    exact ⟨s,_,_,_,hL,hT,hR,(s.paste_smul a l t r).symm⟩

#print axioms actual_open_cut_hull_eq_stage
#print axioms actualStateAngle_open_preimage
end OSWActualAngleSolid


noncomputable section
open Set Filter Complex
open scoped Topology
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open OSWPointJetsComplex OSWActualAngleSolid
namespace OSWActualAngleSolid

@[simp] theorem TimeCut.leftPart_paste {k : ℕ} (s : TimeCut k) (l : Fin s.left→ℝ) (c : ℝ)
    (r : Fin s.right→ℝ) : s.leftPart (s.paste l c r)=l := by
  funext i
  simp [TimeCut.leftPart]

@[simp] theorem TimeCut.middlePart_paste {k : ℕ} (s : TimeCut k) (l : Fin s.left→ℝ) (c : ℝ)
    (r : Fin s.right→ℝ) : s.middlePart (s.paste l c r)=c := by
  simp [TimeCut.middlePart]

@[simp] theorem TimeCut.rightPart_paste {k : ℕ} (s : TimeCut k) (l : Fin s.left→ℝ) (c : ℝ)
    (r : Fin s.right→ℝ) : s.rightPart (s.paste l c r)=r := by
  funext i
  simp [TimeCut.rightPart]

def TimeCut.leftAngleCLM {k : ℕ} (s : TimeCut k) : (Fin k→ℝ)→L[ℝ](Fin s.left→ℝ) :=
  ContinuousLinearMap.pi fun j => -ContinuousLinearMap.proj (Fin.cast s.arity (Fin.castAdd (s.right+1) j.rev))
def TimeCut.middleAngleCLM {k : ℕ} (s : TimeCut k) : (Fin k→ℝ)→L[ℝ]ℝ :=
  ContinuousLinearMap.proj (Fin.cast s.arity (Fin.natAdd s.left (0:Fin (s.right+1))))
def TimeCut.rightAngleCLM {k : ℕ} (s : TimeCut k) : (Fin k→ℝ)→L[ℝ](Fin s.right→ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.cast s.arity (Fin.natAdd s.left j.succ))

@[simp] theorem TimeCut.leftAngleCLM_apply {k : ℕ} (s : TimeCut k) (w : Fin k→ℝ) :
    s.leftAngleCLM w=s.leftPart w := by
  funext i
  simp [TimeCut.leftAngleCLM,TimeCut.leftPart]

@[simp] theorem TimeCut.middleAngleCLM_apply {k : ℕ} (s : TimeCut k) (w : Fin k→ℝ) :
    s.middleAngleCLM w=s.middlePart w := rfl

@[simp] theorem TimeCut.rightAngleCLM_apply {k : ℕ} (s : TimeCut k) (w : Fin k→ℝ) :
    s.rightAngleCLM w=s.rightPart w := by
  funext i
  simp [TimeCut.rightAngleCLM,TimeCut.rightPart]

def actualOpenCutAnglesOf {k : ℕ} (θ : ℝ) (N : ℕ) (s : TimeCut k) : Set (Fin k→ℝ) :=
  (s.leftAngleCLM ⁻¹' interior (actualClosedStateAngle θ N s.left)) ∩
    (s.middleAngleCLM ⁻¹' Ioo (-θ) θ) ∩ (s.rightAngleCLM ⁻¹' interior (actualClosedStateAngle θ N s.right))

theorem actualOpenCutAnglesOf_open {k : ℕ} (θ : ℝ) (N : ℕ) (s : TimeCut k) :
    IsOpen (actualOpenCutAnglesOf θ N s) :=
  ((isOpen_interior.preimage s.leftAngleCLM.continuous).inter
    (isOpen_Ioo.preimage s.middleAngleCLM.continuous)).inter
    (isOpen_interior.preimage s.rightAngleCLM.continuous)

theorem actualOpenCutAnglesOf_convex {k : ℕ} (θ : ℝ) (N : ℕ) (s : TimeCut k) :
    Convex ℝ (actualOpenCutAnglesOf θ N s) :=
  (((actualClosedStateAngle_convex θ N s.left).interior.linear_preimage s.leftAngleCLM.toLinearMap).inter
    ((convex_Ioo (-θ) θ).linear_preimage s.middleAngleCLM.toLinearMap)).inter
    ((actualClosedStateAngle_convex θ N s.right).interior.linear_preimage s.rightAngleCLM.toLinearMap)

theorem trueOpenCutSeed_eq_union {k : ℕ} (θ : ℝ) (N : ℕ) :
    trueOpenCutSeed θ N k=⋃ s : TimeCut k,actualOpenCutAnglesOf θ N s := by
  ext w
  constructor
  · rintro ⟨s,l,t,r,hl,ht,hr,rfl⟩
    apply mem_iUnion.mpr
    refine ⟨s,?_⟩
    simp only [actualOpenCutAnglesOf,mem_inter_iff,mem_preimage,TimeCut.leftAngleCLM_apply,
      TimeCut.middleAngleCLM_apply,TimeCut.rightAngleCLM_apply,TimeCut.leftPart_paste,TimeCut.middlePart_paste,
      TimeCut.rightPart_paste]
    exact ⟨⟨hl,ht⟩,hr⟩
  · intro hw
    obtain ⟨s,hs⟩ := mem_iUnion.mp hw
    simp only [actualOpenCutAnglesOf,mem_inter_iff,mem_preimage,TimeCut.leftAngleCLM_apply,
      TimeCut.middleAngleCLM_apply,TimeCut.rightAngleCLM_apply] at hs
    exact ⟨s,_,_,_,hs.1.1,hs.1.2,hs.2,(s.paste_parts w).symm⟩

/-- The same mixed cut in the actual complex time gap coordinates. The
real-angle map changes sign on the left; the complex-linear coordinate
projection itself merely reverses the order. -/
def TimeCut.leftGapCLM {k : ℕ} (s : TimeCut k) : (Fin k→ℂ)→L[ℂ](Fin s.left→ℂ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.cast s.arity (Fin.castAdd (s.right+1) j.rev))
def TimeCut.middleGapCLM {k : ℕ} (s : TimeCut k) : (Fin k→ℂ)→L[ℂ]ℂ :=
  ContinuousLinearMap.proj (Fin.cast s.arity (Fin.natAdd s.left (0:Fin (s.right+1))))
def TimeCut.rightGapCLM {k : ℕ} (s : TimeCut k) : (Fin k→ℂ)→L[ℂ](Fin s.right→ℂ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.cast s.arity (Fin.natAdd s.left j.succ))

private theorem left_gap_arg_eq_leftAngle {k : ℕ} (s : TimeCut k) {z : Fin k→ℂ}
    (hz : ∀ i,0<(z i).re) :
    (fun i => (s.leftGapCLM (conjugateTuple k z) i).arg) = s.leftPart (fun i => (z i).arg) := by
  funext i
  let w := z (Fin.cast s.arity (Fin.castAdd (s.right+1) i.rev))
  have h : 0<w.re := hz _
  have hc : 0<(starRingEnd ℂ w).re := by simpa only [Complex.conj_re] using h
  change (starRingEnd ℂ w).arg = -w.arg
  rw [← arctan_slope hc,← arctan_slope h]
  simp only [Complex.conj_im,Complex.conj_re,neg_div,Real.arctan_neg]

/-- The inputs of the actual mixed OS central coefficient are exactly
the physical chart of the corresponding open reflected angular cut. -/
theorem mixed_center_domain_eq_actual_open_angles {k : ℕ} (N : ℕ) (s : TimeCut k) :
    actualMixedCenterDomain s.leftGapCLM s.middleGapCLM s.rightGapCLM
      (rightArgumentDomain (interior (actualClosedStateAngle (Real.pi/2) N s.left)))
      (rightArgumentDomain (interior (actualClosedStateAngle (Real.pi/2) N s.right))) =
    rightArgumentDomain (actualOpenCutAnglesOf (Real.pi/2) N s) := by
  ext z
  constructor
  · intro hz
    have hl : s.leftGapCLM (conjugateTuple k z)∈
        rightArgumentDomain (interior (actualClosedStateAngle (Real.pi/2) N s.left)) := hz.1.1
    have hr : s.rightGapCLM z∈rightArgumentDomain
        (interior (actualClosedStateAngle (Real.pi/2) N s.right)) := hz.1.2
    have hm : 0<(s.middleGapCLM z).re := hz.2
    have he (j : Fin k) : 0<(z j).re := by
      have h : Fin.cast s.arity (Fin.cast s.arity.symm j)=j := by simp
      rw [←h]
      refine Fin.addCases (fun i : Fin s.left => ?_) (fun i : Fin (s.right+1) => ?_) (Fin.cast s.arity.symm j)
      · have e := hl.1 i.rev
        change 0<(starRingEnd ℂ (z (Fin.cast s.arity (Fin.castAdd (s.right+1) i.rev.rev)))).re at e
        simpa only [Fin.rev_rev,Complex.conj_re] using e
      · refine Fin.cases ?_ (fun i : Fin s.right => ?_) i
        · exact hm
        · exact hr.1 i
    refine ⟨he,?_⟩
    simp only [actualOpenCutAnglesOf,mem_inter_iff,mem_preimage,TimeCut.leftAngleCLM_apply,
      TimeCut.middleAngleCLM_apply,TimeCut.rightAngleCLM_apply]
    exact ⟨⟨(left_gap_arg_eq_leftAngle s he) ▸ hl.2,
      abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hm))⟩,hr.2⟩
  · intro hz
    have hh := hz.2
    simp only [actualOpenCutAnglesOf,mem_inter_iff,mem_preimage,TimeCut.leftAngleCLM_apply,
      TimeCut.middleAngleCLM_apply,TimeCut.rightAngleCLM_apply] at hh
    have hl : ∀ j, 0<(s.leftGapCLM (conjugateTuple k z) j).re := fun j => by
      change 0<(starRingEnd ℂ (z (Fin.cast s.arity (Fin.castAdd (s.right+1) j.rev)))).re
      rw [Complex.conj_re]
      exact hz.1 _
    have hr : ∀ j, 0<(s.rightGapCLM z j).re := fun j => hz.1 _
    have hm : 0<(s.middleGapCLM z).re := hz.1 _
    refine ⟨⟨⟨hl,?_⟩,⟨hr,hh.2⟩⟩,hm⟩
    change (fun i => (s.leftGapCLM (conjugateTuple k z) i).arg) ∈
      interior (actualClosedStateAngle (Real.pi/2) N s.left)
    rw [left_gap_arg_eq_leftAngle s hz.1]
    exact hh.1.1

#print axioms trueOpenCutSeed_eq_union
#print axioms mixed_center_domain_eq_actual_open_angles
private theorem angle_of_complex_conjugate_of_re_pos {z : ℂ} (hz : 0<z.re) :
    (star z).arg = -z.arg := by
  have hc : 0<(starRingEnd ℂ z).re := by simpa only [Complex.conj_re] using hz
  change (starRingEnd ℂ z).arg = -z.arg
  rw [←arctan_slope hc,←arctan_slope hz]
  simp only [Complex.conj_im,Complex.conj_re,neg_div,Real.arctan_neg]

private theorem actual_diagonal_packet_angles {m : ℕ} {z : Fin m→ℂ}
    (hz : ∀ i,0<(z i).re) {a : ℝ} (ha : 0<a) :
    (fun i => (insertPhysicalPacketCut (a:ℂ) (Fin.append (fun j => star (z j)) z) i).arg) =
      actualDoubleAngle m (fun i => (z i).arg) := by
  funext i
  refine Fin.addCases (fun j : Fin m => ?_) (fun j : Fin (m+1) => ?_) i
  · simpa [insertPhysicalPacketCut,actualDoubleAngle,TimeCut.paste] using
      angle_of_complex_conjugate_of_re_pos (hz j.rev)
  · refine Fin.cases ?_ (fun j : Fin m => ?_) j
    · simp [insertPhysicalPacketCut,actualDoubleAngle,TimeCut.paste,Complex.arg_ofReal_of_nonneg ha.le]
    · simp only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_succ,actualDoubleAngle,TimeCut.paste,Fin.cast_eq_self]

/-- The strong-state continuation and the angular recursion use
exactly the same physical packet domains at all positive stages. -/
theorem actual_packet_state_domain_eq_open_family {N : ℕ} (hN : 0<N) (m : ℕ)
    {a : ℝ} (ha : 0<a) :
    packetStateAngleDomain (interior (actualClosedAngleStage (Real.pi/2) N (m+(m+1)))) a =
    rightArgumentDomain (interior (actualClosedStateAngle (Real.pi/2) N m)) := by
  have he := actualStateAngle_open_preimage (by positivity : 0<Real.pi/2) hN m
  ext z
  constructor
  · intro hz
    refine ⟨hz.1,?_⟩
    change (fun i => (z i).arg) ∈ interior (actualClosedStateAngle (Real.pi/2) N m)
    rw [←he]
    change actualDoubleAngle m (fun i => (z i).arg)∈
      interior (actualClosedAngleStage (Real.pi/2) N (m+(m+1)))
    rw [←actual_diagonal_packet_angles hz.1 ha]
    exact hz.2.2
  · intro hz
    refine ⟨hz.1,?_,?_⟩
    · apply packetCut_prop (fun w : ℂ => 0<w.re) (a:ℂ) _
      · simpa only [Complex.ofReal_re] using ha
      · intro i
        refine Fin.addCases (fun j : Fin m => ?_) (fun j : Fin m => ?_) i
        · rw [Fin.append_left]
          change 0<(starRingEnd ℂ (z j)).re
          simpa only [Complex.conj_re] using hz.1 j
        · simpa only [Fin.append_right] using hz.1 j
    · change (fun i => (insertPhysicalPacketCut (a:ℂ) (Fin.append (fun j => star (z j)) z) i).arg)∈
        interior (actualClosedAngleStage (Real.pi/2) N (m+(m+1)))
      rw [actual_diagonal_packet_angles hz.1 ha]
      exact (show (fun i => (z i).arg)∈ actualDoubleAngle m ⁻¹'
        interior (actualClosedAngleStage (Real.pi/2) N (m+(m+1))) from he.symm ▸ hz.2)

#print axioms actual_packet_state_domain_eq_open_family

end OSWActualAngleSolid
noncomputable section
open Set Filter
open scoped Topology NNReal InnerProductSpace
open OSWActualAngleSolid OSWPhysicalChartGlue
namespace OSWPointJetsComplex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Genuine complex packet states at one actual positive angular
stage, on its exact doubled preimage. Real sharp states and cutoff
central positions, not arbitrary small product boxes, fix the vectors.
The real time-advance identity for those same vectors then continues
to the whole open state chart. -/
theorem same_OS_native_stage_states_with_advance {N : ℕ} (hN : 0<N) (m : ℕ)
    (v : ℝ≥0→(Fin m→ℝ)→H) (T : ℝ≥0→H→L[ℂ]H)
    (K : (Fin (m+(m+1))→ℂ)→ℂ)
    (hK : AnalyticOnNhd ℂ K (rightArgumentDomain
      (interior (actualClosedAngleStage (Real.pi/2) N (m+(m+1))))))
    (hG : ∀ (a : ℝ≥0), 0<a → ∀ x y : Fin m→ℝ, (∀ i,0<x i) → (∀ i,0<y i) →
      K (insertPhysicalPacketCut ((2*(a:ℝ):ℝ):ℂ) (realPair m (x,y))) =
        inner ℂ (v a x) (v a y))
    (hAdvance : ∀ a s : ℝ≥0, 0<a → ∀ x : Fin m→ℝ, (∀ i,0<x i) →
      v (a+s) x = T s (v a x)) :
    let U := rightArgumentDomain (interior (actualClosedStateAngle (Real.pi/2) N m))
    ∃ W : ℝ≥0→(Fin m→ℂ)→H,
      (∀ a,0<a → DifferentiableOn ℂ (W a) U) ∧
      (∀ a,0<a → ∀ x : Fin m→ℝ, (∀ i,0<x i) → W a (realPoint x)=v a x) ∧
      (∀ a,0<a → ∀ z∈U, inner ℂ (W a z) (W a z) =
        K (insertPhysicalPacketCut ((2*(a:ℝ):ℝ):ℂ) (Fin.append (fun i => star (z i)) z))) ∧
      (∀ a s : ℝ≥0,0<a → ∀ z∈U,W (a+s) z=T s (W a z)) := by
  classical
  let A := interior (actualClosedAngleStage (Real.pi/2) N (m+(m+1)))
  let U := rightArgumentDomain (interior (actualClosedStateAngle (Real.pi/2) N m))
  have hU : IsOpen U := rightArgumentDomain_open isOpen_interior
  have hS : CoordinateSolid A :=
    coordinateSolid_interior (actualClosedAngleStage_solid _ _ _)
  have hEq (a : ℝ≥0) (ha : 0<a) : packetStateAngleDomain A (2*(a:ℝ))=U :=
    actual_packet_state_domain_eq_open_family hN m (by exact mul_pos zero_lt_two ha)
  have hReal (x : Fin m→ℝ) : realCoordinates m x=realPoint x := by funext i; rfl
  have hW (a : {a : ℝ≥0 // 0<a}) :
      ∃ W : (Fin m→ℂ)→H,
        DifferentiableOn ℂ W U ∧
          (∀ x : Fin m→ℝ, (∀ i,0<x i) → W (realPoint x)=v a.1 x) ∧
        ∀ z∈U, inner ℂ (W z) (W z) =
          K (insertPhysicalPacketCut ((2*(a.1:ℝ):ℝ):ℂ) (Fin.append (fun i => star (z i)) z)) := by
    have ha : (0:ℝ)<2*(a.1:ℝ) := mul_pos zero_lt_two a.2
    obtain ⟨W,hDiff,hMatch,hGm⟩ := same_OS_state_on_actual_packet_angle_cut (v a.1)
      isOpen_interior hS ha hK (fun x y hx hy _ => by
        have ht (i : Fin m) : 0<x i := by
          have hv := hx.1 i
          simpa only [realCoordinates_apply,Complex.ofReal_re] using hv
        have hs (i : Fin m) : 0<y i := by
          have hv := hy.1 i
          simpa only [realCoordinates_apply,Complex.ofReal_re] using hv
        exact hG a.1 a.2 x y ht hs)
    rw [hEq a.1 a.2] at hDiff hMatch hGm
    refine ⟨W,hDiff,?_,hGm⟩
    intro x hx
    rw [←hReal]
    apply hMatch
    refine ⟨?_,?_⟩
    · intro i
      simpa only [realCoordinates_apply,Complex.ofReal_re] using hx i
    · have h0 : (0:Fin m→ℝ)∈interior (actualClosedStateAngle (Real.pi/2) N m) :=
        actualClosedStateAngle_origin_interior (by positivity) hN m
      have he : (fun i => (realCoordinates m x i).arg) = (0 : Fin m→ℝ) := by
        funext i
        simpa only [realCoordinates_apply,Pi.zero_apply] using Complex.arg_ofReal_of_nonneg (hx i).le
      rwa [he]
  choose W0 hD hMatch hGram using hW
  let W (a : ℝ≥0) := if ha : 0<a then W0 ⟨a,ha⟩ else 0
  have hWa (a : ℝ≥0) (ha : 0<a) : W a=W0 ⟨a,ha⟩ := by simp [W,ha]
  refine ⟨W,?_,?_,?_,?_⟩
  · intro a ha
    rw [hWa a ha]
    exact hD ⟨a,ha⟩
  · intro a ha
    rw [hWa a ha]
    exact hMatch ⟨a,ha⟩
  · intro a ha
    rw [hWa a ha]
    exact hGram ⟨a,ha⟩
  · intro a s ha
    have hb : 0<a+s := lt_of_lt_of_le ha (self_le_add_right _ _)
    have hDa : DifferentiableOn ℂ (W a) (packetStateAngleDomain A (2*(a:ℝ))) := by
      rw [hEq a ha,hWa a ha]
      exact hD ⟨a,ha⟩
    have hDb : DifferentiableOn ℂ (W (a+s)) (packetStateAngleDomain A (2*((a+s:ℝ≥0):ℝ))) := by
      rw [hEq _ hb,hWa _ hb]
      exact hD ⟨a+s,hb⟩
    have hWaR (x : Fin m→ℝ) (hx : ∀ i,0<x i) : W a (realPoint x)=v a x := by
      rw [hWa a ha]
      exact hMatch ⟨a,ha⟩ x hx
    have hWbR (x : Fin m→ℝ) (hx : ∀ i,0<x i) : W (a+s) (realPoint x)=v (a+s) x := by
      rw [hWa _ hb]
      exact hMatch ⟨a+s,hb⟩ x hx
    have hRes := actual_packet_state_advance isOpen_interior hS
      (mul_pos zero_lt_two ha : (0:ℝ)<2*(a:ℝ))
      (mul_pos zero_lt_two hb : (0:ℝ)<2*((a+s:ℝ≥0):ℝ)) (T s) hDa hDb
      (fun x hx => by
        have hpos (i : Fin m) :0<x i := by
          have hv := hx.1 i
          simpa only [realPoint,Complex.ofReal_re] using hv
        rw [hWaR x hpos,hWbR x hpos,hAdvance a s ha x hpos])
    intro z hz
    exact hRes ((hEq _ ha).symm ▸ hz)

#print axioms same_OS_native_stage_states_with_advance
end OSWPointJetsComplex


noncomputable section
namespace OSWPointJetsComplex
open Set Filter Complex OSWPhysicalChartGlue
open scoped Topology

private def addCommonRealGap {d : ℕ} (a : ℝ) (z : Fin d → ℂ) : Fin d → ℂ :=
  fun j => z j+(a:ℂ)

private theorem addCommonRealGap_analytic {d : ℕ} (a : ℝ) (z : Fin d → ℂ) :
    AnalyticAt ℂ (addCommonRealGap a) z := by
  exact analyticAt_id.add analyticAt_const

private theorem addCommonRealGap_continuous {d : ℕ} (a : ℝ) :
    Continuous (addCommonRealGap (d := d) a) := continuous_id.add continuous_const

private theorem addCommonRealGap_inv {d : ℕ} (a : ℝ) (z : Fin d → ℂ) :
    addCommonRealGap a (addCommonRealGap (-a) z) = z := by
  funext i
  simp [addCommonRealGap]

private theorem shrink_right_argument {z : ℂ} (hz : 0<z.re) {a : ℝ} (ha : 0≤a) :
    |(z+(a:ℂ)).arg|≤|z.arg| := by
  have hl : 0<(z+(a:ℂ)).re := by simp only [Complex.add_re,Complex.ofReal_re]; linarith
  rw [← arctan_slope hl,← arctan_slope hz,abs_arctan_eq,abs_arctan_eq]
  apply Real.arctan_mono
  simp only [Complex.add_im,Complex.ofReal_im,add_zero,Complex.add_re,Complex.ofReal_re,abs_div,
    abs_of_pos hz,abs_of_pos (show 0<z.re+a by linarith)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hz (le_add_of_nonneg_right ha)

private theorem addCommonRealGap_rightArgument {d : ℕ} {A : Set (Fin d → ℝ)}
    (hS : ∀ x ∈ A, ∀ y : Fin d → ℝ, (∀ i, |y i|≤|x i|) → y∈A)
    {a : ℝ} (ha : 0≤a) {z : Fin d → ℂ} (hz : z∈rightArgumentDomain A) :
    addCommonRealGap a z∈rightArgumentDomain A := by
  refine ⟨fun i => ?_,hS _ hz.2 _ (fun i => shrink_right_argument (hz.1 i) ha)⟩
  simp only [addCommonRealGap,Complex.add_re,Complex.ofReal_re]
  exact add_pos_of_pos_of_nonneg (hz.1 i) ha

def shiftedRegulatedChart {d : ℕ} (A : Set (Fin d → ℝ)) (ε : ℝ) : Set (Fin d → ℂ) :=
  addCommonRealGap (-ε) ⁻¹' rightArgumentDomain A

private theorem shiftedRegulatedChart_open {d : ℕ} {A : Set (Fin d→ℝ)} (hA : IsOpen A) (ε : ℝ) :
    IsOpen (shiftedRegulatedChart A ε) := (rightArgumentDomain_open hA).preimage (addCommonRealGap_continuous _)

private theorem physical_vertical_add_common {d : ℕ} (z : Fin d→ℂ) (a t : ℝ) :
    addCommonRealGap a (physicalVertical z ((t:ℂ)*I)) =
      physicalVertical (addCommonRealGap a z) ((t:ℂ)*I) := by
  funext i
  simp only [addCommonRealGap,physicalVertical,realPoint,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Complex.add_re,Complex.ofReal_re,Complex.add_im,Complex.ofReal_im,add_zero,Complex.ofReal_add]
  ring

private theorem shiftedRegulatedChart_vertical {d : ℕ} {A : Set (Fin d→ℝ)}
    (hS : ∀ x ∈ A, ∀ y : Fin d → ℝ, (∀ i, |y i|≤|x i|) → y∈A)
    {ε : ℝ} {z : Fin d→ℂ} (hz : z∈shiftedRegulatedChart A ε) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    physicalVertical z ((t:ℂ)*I)∈shiftedRegulatedChart A ε := by
  change addCommonRealGap (-ε) (physicalVertical z ((t:ℂ)*I))∈rightArgumentDomain A
  rw [physical_vertical_add_common]
  exact rightArgumentDomain_vertical hS hz ht

private theorem rightArgument_exists_positive_regulator {d : ℕ} {A : Set (Fin d→ℝ)} (hA : IsOpen A)
    {z : Fin d→ℂ} (hz : z∈rightArgumentDomain A) :
    ∃ ε : ℝ, 0<ε ∧ z∈shiftedRegulatedChart A ε := by
  let f : ℝ→Fin d→ℂ := fun ε => addCommonRealGap (-ε) z
  have hf : Continuous f := by
    unfold f addCommonRealGap
    exact continuous_pi fun i => continuous_const.add (Complex.continuous_ofReal.comp continuous_neg)
  have h0 : f 0 = z := by funext i; simp [f,addCommonRealGap]
  have hN : f ⁻¹' rightArgumentDomain A∈𝓝 (0:ℝ) := by
    apply hf.continuousAt.preimage_mem_nhds
    rw [h0]
    exact (rightArgumentDomain_open hA).mem_nhds hz
  obtain ⟨δ,hδ,hδf⟩ := Metric.mem_nhds_iff.mp hN
  have he : (0:ℝ)<δ/2 := by positivity
  have hb : δ/2∈Metric.ball (0:ℝ) δ := by
    simp only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he]
    linarith
  exact ⟨δ/2,he,hδf hb⟩

private theorem shiftedRegulatedChart_subset {d : ℕ} {A : Set (Fin d→ℝ)}
    (hS : ∀ x ∈ A, ∀ y : Fin d → ℝ, (∀ i, |y i|≤|x i|) → y∈A)
    {ε : ℝ} (hε : 0≤ε) : shiftedRegulatedChart A ε⊆rightArgumentDomain A := by
  intro z hz
  rw [← addCommonRealGap_inv ε z]
  exact addCommonRealGap_rightArgument hS hε hz

/-- Remove the common cutoff on the true angular chart. The unnormalized
analytic representatives agree on their shifted overlaps by a vertical
line from the original real distribution, not by assuming convergence
as the common regulator tends to zero. The same glued value remains
jointly continuous in the actual spatial parameters. -/
theorem actual_common_regulator_gluing {d : ℕ} {P : Type*} [TopologicalSpace P]
    {A : Set (Fin d→ℝ)} (hA : IsOpen A)
    (hS : ∀ x ∈ A, ∀ y : Fin d → ℝ, (∀ i, |y i|≤|x i|) → y∈A)
    (R : P → (Fin d→ℝ) → ℂ) (G : ℝ → P → (Fin d→ℂ) → ℂ)
    (hG : ∀ ε,0<ε → ∀ p, AnalyticOnNhd ℂ (G ε p) (shiftedRegulatedChart A ε))
    (hC : ∀ ε,0<ε → ContinuousOn (fun w : P×(Fin d→ℂ) => G ε w.1 w.2)
      ((univ : Set P) ×ˢ shiftedRegulatedChart A ε))
    (hR : ∀ ε,0<ε → ∀ p x, realPoint x∈shiftedRegulatedChart A ε → G ε p (realPoint x)=R p x) :
    ∃ W : P→(Fin d→ℂ)→ℂ,
      (∀ p, AnalyticOnNhd ℂ (W p) (rightArgumentDomain A)) ∧
      ContinuousOn (fun w : P×(Fin d→ℂ) => W w.1 w.2) ((univ : Set P) ×ˢ rightArgumentDomain A) ∧
      (∀ ε,0<ε → ∀ p, EqOn (W p) (G ε p) (shiftedRegulatedChart A ε)) := by
  classical
  have hAgree (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) (p : P) :
      EqOn (G ε p) (G δ p) (shiftedRegulatedChart A ε∩shiftedRegulatedChart A δ) := by
    intro z hz
    exact eq_of_real_along_physical_vertical ((shiftedRegulatedChart_open hA ε).inter (shiftedRegulatedChart_open hA δ))
      ((hG ε hε p).differentiableOn.mono inter_subset_left) ((hG δ hδ p).differentiableOn.mono inter_subset_right)
      (fun x hx => (hR ε hε p x hx.1).trans (hR δ hδ p x hx.2).symm)
      (fun t ht => ⟨shiftedRegulatedChart_vertical hS hz.1 ht,shiftedRegulatedChart_vertical hS hz.2 ht⟩)
  let W (p : P) (z : Fin d→ℂ) :=
    if h : ∃ ε : ℝ, 0<ε ∧ z∈shiftedRegulatedChart A ε then G h.choose p z else 0
  have hEq (ε : ℝ) (hε : 0<ε) (p : P) : EqOn (W p) (G ε p) (shiftedRegulatedChart A ε) := by
    intro z hz
    let e : ∃ δ : ℝ, 0<δ ∧ z∈shiftedRegulatedChart A δ := ⟨ε,hε,hz⟩
    simp only [W,dif_pos e]
    exact hAgree e.choose ε e.choose_spec.1 hε p ⟨e.choose_spec.2,hz⟩
  refine ⟨W,?_,?_,hEq⟩
  · intro p z hz
    obtain ⟨ε,hε,hz'⟩ := rightArgument_exists_positive_regulator hA hz
    apply (hG ε hε p z hz').congr
    filter_upwards [(shiftedRegulatedChart_open hA ε).mem_nhds hz'] with x hx
    exact (hEq ε hε p hx).symm
  · intro z hz
    obtain ⟨ε,hε,hz'⟩ := rightArgument_exists_positive_regulator hA hz.2
    have hO : IsOpen ((univ : Set P) ×ˢ shiftedRegulatedChart A ε) :=
      isOpen_univ.prod (shiftedRegulatedChart_open hA ε)
    have hzn := hO.mem_nhds (show z ∈ (univ : Set P) ×ˢ shiftedRegulatedChart A ε from ⟨mem_univ _,hz'⟩)
    apply ContinuousAt.continuousWithinAt
    apply ((hC ε hε z ⟨mem_univ _,hz'⟩).continuousAt hzn).congr
    filter_upwards [hzn] with x hx
    exact (hEq ε hε x.1 hx.2).symm

#print axioms actual_common_regulator_gluing
end OSWPointJetsComplex

noncomputable section
open Set Filter Complex
open scoped Topology NNReal InnerProductSpace BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open OSWActualAngleSolid OSWPhysicalChartGlue
namespace OSWPointJetsComplex

/-- Physical, conjugate left/right diagonal used in the actual norm
of one sharp OS packet. The central time is real and independent
of the two copies of the internal complex times. -/
def stateDiagonalTime {m : ℕ} (c : ℝ) (z : Fin m→ℂ) : Fin (m+(m+1))→ℂ :=
  insertPhysicalPacketCut (c:ℂ) (Fin.append (fun i => star (z i)) z)

def independentCutTime {m n : ℕ} (l : Fin m→ℂ) (c : ℂ) (r : Fin n→ℂ) :
    Fin (m+(n+1))→ℂ :=
  Fin.append (fun i => star (l i.rev)) (Fin.cons c r)

def independentCutSpace {m n : ℕ} (l : Fin m→SpatialGap) (c : SpatialGap) (r : Fin n→SpatialGap) :
    Fin (m+(n+1))→SpatialGap :=
  Fin.append (fun i => -l i.rev) (Fin.cons c r)

private theorem stateDiagonalTime_eq {m : ℕ} (c : ℝ) (z : Fin m→ℂ) :
    stateDiagonalTime c z=independentCutTime z (c:ℂ) z := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [stateDiagonalTime,insertPhysicalPacketCut,independentCutTime,Fin.append_left]
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp only [stateDiagonalTime,insertPhysicalPacketCut,independentCutTime,Fin.append_right,Fin.cons_zero]
    · simp only [stateDiagonalTime,insertPhysicalPacketCut,independentCutTime,Fin.append_right,Fin.cons_succ]

private theorem independentCut_sum {m n : ℕ} (l : Fin m→ℂ) (c : ℂ) (r : Fin n→ℂ) :
    ∑ i, independentCutTime l c r i = (∑ i,star (l i))+c+∑ i,r i := by
  classical
  unfold independentCutTime
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  have hL : (∑ i : Fin m, star (l i.rev))=∑ i : Fin m, star (l i) :=
    Equiv.sum_comp (Fin.revPerm : Fin m≃Fin m) (fun i => star (l i))
  rw [hL]
  ring

@[simp] private theorem stage_star_re (z : ℂ) : (star z).re=z.re := Complex.conj_re z
@[simp] private theorem stage_star_im (z : ℂ) : (star z).im=-z.im := Complex.conj_im z

private theorem sumComplex_re {m : ℕ} (z : Fin m→ℂ) :
    (∑ i,z i).re=∑ i,(z i).re := map_sum Complex.reCLM _ _

private theorem sumComplex_im {m : ℕ} (z : Fin m→ℂ) :
    (∑ i,z i).im=∑ i,(z i).im := map_sum Complex.imCLM _ _

def stateDiagonalTimeMass {m : ℕ} (c : ℝ) (z : Fin m→ℂ) : ℝ :=
  1+c+2*∑ i,(z i).re

private theorem stateDiagonalTimeMass_nonneg {m : ℕ} {c : ℝ} (hc : 0≤c) {z : Fin m→ℂ}
    (hz : ∀ i,0≤(z i).re) : 0≤stateDiagonalTimeMass c z := by
  have hs : 0≤∑ i,(z i).re := Finset.sum_nonneg (fun i _ => hz i)
  unfold stateDiagonalTimeMass
  positivity

private theorem stateDiagonalTime_sumExactly {m : ℕ} (c : ℝ) (z : Fin m→ℂ) :
    (1+∑ i,stateDiagonalTime c z i:ℂ) = (stateDiagonalTimeMass c z:ℂ) := by
  rw [stateDiagonalTime_eq,independentCut_sum]
  apply Complex.ext
  · simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re,sumComplex_re,stage_star_re,
      stateDiagonalTimeMass]
    ring
  · simp only [Complex.add_im,Complex.one_im,Complex.ofReal_im,sumComplex_im,stage_star_im,
      Finset.sum_neg_distrib,zero_add,add_zero,neg_add_cancel]

theorem stateDiagonalTimeMass_norm {m : ℕ} {c : ℝ} (hc : 0≤c) {z : Fin m→ℂ}
    (hz : ∀ i,0≤(z i).re) :
    ‖(1+∑ i,stateDiagonalTime c z i)/((m+(m+1):ℕ):ℂ)‖ =
      stateDiagonalTimeMass c z/((m+(m+1):ℕ):ℝ) := by
  rw [stateDiagonalTime_sumExactly,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (stateDiagonalTimeMass_nonneg hc hz),RCLike.norm_natCast]

theorem cut_reflected_diagonal_masses_exact {m n : ℕ} (l : Fin m→ℂ) (c : ℂ) (r : Fin n→ℂ) :
    stateDiagonalTimeMass c.re l+stateDiagonalTimeMass c.re r =
      2*(1+∑ i,independentCutTime l c r i:ℂ).re := by
  rw [independentCut_sum]
  simp only [Complex.add_re,Complex.one_re,sumComplex_re,stage_star_re,
    stateDiagonalTimeMass]
  ring

private theorem stateDiagonalTime_add_shift {m : ℕ} (c e : ℝ) (z : Fin m→ℂ) :
    addCommonRealGap e (stateDiagonalTime c z)=stateDiagonalTime (c+e) (addCommonRealGap e z) := by
  rw [stateDiagonalTime_eq,stateDiagonalTime_eq]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [addCommonRealGap,independentCutTime,Fin.append_left,star_add]
    rw [show star (e:ℂ)=(e:ℂ) from Complex.conj_ofReal e]
  · refine Fin.cases ?_ (fun l => ?_) j
    · simp only [addCommonRealGap,independentCutTime,Fin.append_right,Fin.cons_zero,Complex.ofReal_add]
    · simp only [addCommonRealGap,independentCutTime,Fin.append_right,Fin.cons_succ]

theorem stateDiagonalTime_common_regularized {N m : ℕ} (hN : 0<N) {c : ℝ} (hc : 0<c) (e : ℝ)
    {z : Fin m→ℂ} (hz : z∈rightArgumentDomain (interior (actualClosedStateAngle (Real.pi/2) N m))) :
    ∃ q ∈ rightArgumentDomain (interior (actualClosedAngleStage (Real.pi/2) N (m+(m+1)))),
      addCommonRealGap e q=stateDiagonalTime (c+e) (addCommonRealGap e z) := by
  refine ⟨stateDiagonalTime c z,?_,stateDiagonalTime_add_shift c e z⟩
  have h : z∈packetStateAngleDomain (interior (actualClosedAngleStage (Real.pi/2) N (m+(m+1)))) c :=
    (actual_packet_state_domain_eq_open_family hN m hc).symm ▸ hz
  exact h.2

private theorem independentCutSpace_bound {m n : ℕ} {R : ℝ} (hR : 0≤R)
    {l : Fin m→SpatialGap} {c : SpatialGap} {r : Fin n→SpatialGap}
    (hl : ‖l‖≤R) (hc : ‖c‖≤R) (hr : ‖r‖≤R) : ‖independentCutSpace l c r‖≤R := by
  apply (pi_norm_le_iff_of_nonneg hR).2
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [independentCutSpace,Fin.append_left,norm_neg] using
      (norm_le_pi_norm l j.rev).trans hl
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [independentCutSpace,Fin.append_right,Fin.cons_zero] using hc
    · simpa only [independentCutSpace,Fin.append_right,Fin.cons_succ] using
        (norm_le_pi_norm r j).trans hr

theorem reflected_cut_spatial_diagonal_norms {m n : ℕ}
    (l : Fin m→SpatialGap) (c : SpatialGap) (r : Fin n→SpatialGap) :
    ‖independentCutSpace l 0 l‖≤‖independentCutSpace l c r‖ ∧
    ‖independentCutSpace r 0 r‖≤‖independentCutSpace l c r‖ := by
  let x := independentCutSpace l c r
  have hL : ‖l‖≤‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
    intro j
    simpa only [x,independentCutSpace,Fin.append_left,norm_neg,Fin.rev_rev] using
      norm_le_pi_norm x (Fin.castAdd (n+1) j.rev)
  have hR : ‖r‖≤‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
    intro j
    simpa only [x,independentCutSpace,Fin.append_right,Fin.cons_succ] using
      norm_le_pi_norm x (Fin.natAdd m j.succ)
  constructor
  · exact independentCutSpace_bound (norm_nonneg x) hL (by simpa using norm_nonneg x) hL
  · exact independentCutSpace_bound (norm_nonneg x) hR (by simpa using norm_nonneg x) hR

#print axioms stateDiagonalTimeMass_norm
#print axioms cut_reflected_diagonal_masses_exact
#print axioms stateDiagonalTime_common_regularized
#print axioms reflected_cut_spatial_diagonal_norms
end OSWPointJetsComplex

open scoped BigOperators

namespace OSTubeIterationBoundProbe

/-- Weighted binomial-tail majorant behind the exponential angular
exhaustion in Osterwalder–Schrader II, equations (5.27)–(5.28). -/
theorem binomial_prefix_weight_bound (N k : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (∑ j ∈ Finset.range k, (N.choose j : ℝ)) * r ^ (k-1) ≤ (1+r)^N := by
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ Finset.range k, (N.choose j : ℝ) * r ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j < k := Finset.mem_range.mp hj
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr.le hr1 (by omega)) (by positivity)
    _ ≤ ∑ j ∈ Finset.range (max k (N+1)), (N.choose j : ℝ) * r ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (le_max_left _ _)) (fun _ _ _ => by positivity)
    _ = ∑ j ∈ Finset.range (N+1), (N.choose j : ℝ) * r ^ j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
      intro j _ hj
      have hj' : N < j := by
        rw [Finset.mem_range, not_lt] at hj
        omega
      rw [Nat.choose_eq_zero_of_lt hj', Nat.cast_zero, zero_mul]
    _ = (1+r)^N := by
      rw [show (1+r)^N = (r+1)^N by rw [add_comm], add_pow]
      simp [mul_comm]

/-- The normalized binomial prefix is bounded uniformly in the iteration
number by \((1+\sqrt 2)^{k-1}\), with no hidden dependence on the cutoff. -/
theorem angularTail_uniform (N k : ℕ) :
    (∑ j ∈ Finset.range k, (N.choose j : ℝ)) / (Real.sqrt 2)^N ≤ (1+Real.sqrt 2) ^ (k-1) := by
  have hsq : Real.sqrt 2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have h0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : 1 < Real.sqrt 2 := by nlinarith
  have h2 : Real.sqrt 2 ≤ 2 := by nlinarith
  let r := Real.sqrt 2 - 1
  have hr : 0 < r := by dsimp [r]; linarith
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have h := binomial_prefix_weight_bound N k hr hr1
  have hh : 1 + r = Real.sqrt 2 := by dsimp [r]; ring
  rw [hh] at h
  have hx : r * (1+Real.sqrt 2) = 1 := by dsimp [r]; nlinarith
  have hpow : r ^ (k-1) * (1+Real.sqrt 2) ^ (k-1) = 1 := by rw [← mul_pow, hx, one_pow]
  apply (div_le_iff₀ (pow_pos h0 _)).2
  have hp : 0 ≤ (1 + Real.sqrt 2) ^ (k-1) := by positivity
  have hb := mul_le_mul_of_nonneg_right h hp
  rw [mul_assoc, hpow, mul_one] at hb
  simpa only [mul_comm] using hb

#print axioms angularTail_uniform



open scoped NNReal

/-- The exact mixed-block arithmetic-geometric mean in OS II (6.24):
the weights of the two diagonal normalizations are their relative orders. -/
theorem block_AMGM {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u/(p:ℝ))^p * (v/(q:ℝ))^q ≤ ((u+v)/((p+q:ℕ):ℝ))^(p+q) := by
  let r : ℝ := (p+q:ℕ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  let a : ℝ := u / p
  let b : ℝ := v / q
  have ha : 0 ≤ a := div_nonneg hu hp'.le
  have hb : 0 ≤ b := div_nonneg hv hq'.le
  have hw : (p:ℝ)/r + (q:ℝ)/r = 1 := by
    rw [← add_div]
    change ((p:ℝ)+(q:ℝ))/r = 1
    simpa only [r, Nat.cast_add] using div_self hr.ne'
  have h := Real.geom_mean_le_arith_mean2_weighted
    (div_nonneg hp'.le hr.le) (div_nonneg hq'.le hr.le) ha hb hw
  change a^((p:ℝ)/r)*b^((q:ℝ)/r) ≤ (p:ℝ)/r*a+(q:ℝ)/r*b at h
  have h1 := pow_le_pow_left₀ (show 0 ≤ a^((p:ℝ)/r)*b^((q:ℝ)/r) by positivity) h (p+q)
  have hpa : (a^((p:ℝ)/r))^(p+q) = a^p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    change a ^ (((p:ℝ)/r)*r) = a^p
    rw [div_mul_cancel₀ _ hr.ne', Real.rpow_natCast]
  have hqb : (b^((q:ℝ)/r))^(p+q) = b^q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
    change b ^ (((q:ℝ)/r)*r) = b^q
    rw [div_mul_cancel₀ _ hr.ne', Real.rpow_natCast]
  have he : (p:ℝ)/r*a+(q:ℝ)/r*b = (u+v)/r := by
    dsimp [a,b]
    field_simp [hp'.ne', hq'.ne', hr.ne']
  rwa [mul_pow, hpa, hqb, he] at h1

/-- Explicit removal of the succession cutoff. The analytic input has already
reached every angular point whose defect exceeds the binomial tail. -/
theorem find_angular_step (k : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ N : ℕ, (2 * (1+Real.sqrt 2)^(k-1)*D < (Real.sqrt 2)^N) ∧
      (Real.sqrt 2)^N ≤ 2*Real.sqrt 2*(1+Real.sqrt 2)^(k-1)*D := by
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]
  let G : ℝ := (1+Real.sqrt 2)^(k-1)
  have hG : 1 ≤ G := one_le_pow₀ (by linarith)
  let T : ℝ := 2*G*D
  have hT : 1 ≤ T := by
    dsimp [T]
    nlinarith [mul_nonneg (sub_nonneg.mpr hG) (sub_nonneg.mpr hD)]
  have ex : ∃ n : ℕ, T < (Real.sqrt 2)^n := by
    have hh := ((Filter.tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt hs1)) (T+1)).exists
    obtain ⟨j,hj⟩ := hh
    exact ⟨j, (lt_add_one T).trans_le hj⟩
  let N := Nat.find ex
  have hN : T < (Real.sqrt 2)^N := Nat.find_spec ex
  refine ⟨N,hN,?_⟩
  have hn : N ≠ 0 := by
    intro hz
    rw [hz,pow_zero] at hN
    linarith
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hm : (Real.sqrt 2)^r ≤ T :=
    le_of_not_gt (Nat.find_min ex (show r < N by rw [hr]; omega))
  rw [hr,pow_succ]
  exact (mul_le_mul_of_nonneg_right hm hs0.le).trans_eq (by dsimp [T,G]; ring)

/-- Once the reflected Gram and normalized tube bounds are available, the
iteration factor has linear polynomial degree and quadratic-log constants. -/
theorem angular_growth_factor (k B : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ N : ℕ,
      ((∑ j ∈ Finset.range k, (N.choose j : ℝ)) / (2:ℝ)^N) < D⁻¹ ∧
      (2:ℝ)^(B*k*N) ≤ (2*Real.sqrt 2)^(2*B*k) *
        (1+Real.sqrt 2)^(2*B*k*k) * D^(2*B*k) := by
  obtain ⟨N,hN,hNu⟩ := find_angular_step k hD
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hG : 0 < (1+Real.sqrt 2)^(k-1) := pow_pos (by positivity) _
  have hD' : 0 < D := by linarith
  have hss : Real.sqrt 2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have hdN : (2:ℝ)^N = (Real.sqrt 2)^N * (Real.sqrt 2)^N := by
    calc
      (2:ℝ)^N = ((Real.sqrt 2)^2)^N := congrArg (fun x : ℝ => x^N) hss.symm
      _ = _ := by rw [sq, mul_pow]
  refine ⟨N,?_ ,?_⟩
  · rw [hdN, ← div_div]
    apply (div_lt_iff₀ (pow_pos hs0 _)).2
    refine (angularTail_uniform N k).trans_lt ?_
    have hh := mul_lt_mul_of_pos_left hN (inv_pos.mpr hD')
    have hcancel : D⁻¹ * (2*(1+Real.sqrt 2)^(k-1)*D) =
        2*(1+Real.sqrt 2)^(k-1) := by field_simp
    rw [hcancel] at hh
    linarith
  · have hEq : (2:ℝ)^(B*k*N) = ((Real.sqrt 2)^N)^(2*B*k) := by
      calc
        (2:ℝ)^(B*k*N) = ((Real.sqrt 2)^2)^(B*k*N) :=
          congrArg (fun x : ℝ => x^(B*k*N)) hss.symm
        _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [hEq]
    refine (pow_le_pow_left₀ (by positivity) hNu _).trans ?_
    rw [mul_pow, mul_pow, ← pow_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_right₀ (by linarith)
    exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans_eq (Nat.mul_comm _ _)

#print axioms block_AMGM
#print axioms angular_growth_factor



end OSTubeIterationBoundProbe
noncomputable section

open scoped BigOperators

namespace OSWRegulatorGrowthProbe

def timeWeight {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  (1+∑ i, ‖z i‖) * (1+∑ i, (z i).re⁻¹)

private def shift {n : ℕ} (z : Fin n → ℂ) (e : ℝ) : Fin n → ℂ :=
  fun i => z i - (e : ℂ)

/-- Removal of the common epsilon in the actual OS II normalization (6.21),
using the reciprocal sum as a common regulator. All original time gaps
remain strictly in the right half-plane; the scalar growth price is
uniform in the order. -/
theorem find_rightHalf_regulator {n : ℕ} (hn : n ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ i, 0 < (z i).re) :
    ∃ e : ℝ, 0 < e ∧ (∀ i, 0 < (shift z e i).re) ∧
      timeWeight (shift z e) ≤ 3*timeWeight z ∧
      ‖(1+∑ i, z i)/(n:ℂ)‖ * ((n:ℝ)⁻¹ + e⁻¹) ≤ 2*timeWeight z := by
  let S := ∑ i : Fin n, (z i).re⁻¹
  have hS : 0 < S :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (hz i)) ⟨⟨0,Nat.pos_of_ne_zero hn⟩,Finset.mem_univ _⟩
  let e := (2*S)⁻¹
  have he : 0 < e := by dsimp [e]; positivity
  have hE (i) : e ≤ (z i).re/2 := by
    have hle : (z i).re⁻¹ ≤ S :=
      Finset.single_le_sum (f := fun j => (z j).re⁻¹)
        (fun j _ => inv_nonneg.mpr (hz j).le) (Finset.mem_univ i)
    calc
      e ≤ (2*(z i).re⁻¹)⁻¹ :=
        inv_anti₀ (mul_pos (by norm_num) (inv_pos.mpr (hz i)))
          (mul_le_mul_of_nonneg_left hle (by norm_num))
      _ = _ := by field_simp [(hz i).ne']
  have hzR (i) : (shift z e i).re = (z i).re-e := by simp [shift]
  have hpos (i) : 0 < (shift z e i).re := by rw [hzR]; linarith [hz i, hE i]
  have hnorm (i) : ‖shift z e i‖ ≤ (3/2:ℝ)*‖z i‖ := by
    have hr := (Complex.re_le_norm (z i))
    calc
      _ ≤ ‖z i‖+‖(e:ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos he]; linarith [hE i]
  have hinv (i) : (shift z e i).re⁻¹ ≤ 2*(z i).re⁻¹ := by
    have hh : (z i).re/2 ≤ (shift z e i).re := by rw [hzR]; linarith [hE i]
    refine (inv_anti₀ (div_pos (hz i) (by norm_num)) hh).trans_eq ?_
    field_simp [(hz i).ne']
  have hsum₁ : 1 + ∑ i, ‖shift z e i‖ ≤ (3/2:ℝ)*(1+∑ i, ‖z i‖) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hnorm i)
    rw [← Finset.mul_sum] at hh
    linarith
  have hsum₂ : 1 + ∑ i, (shift z e i).re⁻¹ ≤ 2*(1+S) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hinv i)
    rw [← Finset.mul_sum] at hh
    change ∑ i, (shift z e i).re⁻¹ ≤ 2*S at hh
    linarith
  have hs : 0 ≤ 1+S := by positivity
  refine ⟨e,he,hpos,?_ ,?_⟩
  · unfold timeWeight
    change (1+∑ i, ‖shift z e i‖)*(1+∑ i, (shift z e i).re⁻¹) ≤
      3*((1+∑ i, ‖z i‖)*(1+S))
    calc
      _ ≤ ((3/2:ℝ)*(1+∑ i, ‖z i‖)) * (2*(1+S)) :=
        mul_le_mul hsum₁ hsum₂
          (by exact add_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hpos i).le))
          (by positivity)
      _ = _ := by ring
  · have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hs₁ : ‖(1+∑ i, z i)/(n:ℂ)‖ ≤ 1+∑ i, ‖z i‖ := by
      rw [norm_div, RCLike.norm_natCast]
      apply (div_le_self (norm_nonneg _) hn₁).trans
      exact (norm_add_le _ _).trans (by rw [norm_one]; gcongr; exact norm_sum_le _ _)
    have hs₂ : (n:ℝ)⁻¹ + e⁻¹ ≤ 2*(1+S) := by
      have hN : (n:ℝ)⁻¹ ≤ 1 :=
        (inv_anti₀ (by norm_num) hn₁).trans_eq inv_one
      dsimp [e]
      rw [inv_inv]
      linarith
    change _ ≤ 2*((1+∑ i, ‖z i‖)*(1+S))
    calc
      _ ≤ (1+∑ i, ‖z i‖)*(2*(1+S)) := mul_le_mul hs₁ hs₂ (by positivity) (by positivity)
      _ = _ := by ring

#print axioms find_rightHalf_regulator

end OSWRegulatorGrowthProbe

namespace OSWRegulatorGrowthProbe

open OSTubeIterationBoundProbe

private theorem timeWeight_one_le {k : ℕ} (z : Fin k → ℂ) (hz : ∀ i, 0 < (z i).re) :
    1 ≤ timeWeight z := by
  unfold timeWeight
  exact one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right <| Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (le_add_of_nonneg_right <| Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hz i).le)

private theorem add_shift {k : ℕ} (z : Fin k → ℂ) (e : ℝ) :
    (fun i => shift z e i + (e : ℂ)) = z := by
  funext i
  simp [shift]

/-- Quantitative removal of both optimization parameters from (6.28).
The premise is the normalized tube estimate *already proved on all*
angular stages, expressed using the sufficient angular-tail criterion.
There is no premise here that it follows from reflection positivity. -/
theorem normalized_tube_bound_to_OSII_polynomial {k B t : ℕ} (hk : k ≠ 0)
    (F : (Fin k → ℂ) → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hstep : ∀ (N : ℕ) (e : ℝ), 0 < e → ∀ w : Fin k → ℂ,
      (∀ i, 0 < (w i).re) →
      ((∑ j ∈ Finset.range k, (N.choose j : ℝ))/(2:ℝ)^N) < (2*timeWeight w)⁻¹ →
      ‖F (fun i => w i+(e:ℂ))‖ ≤ A * (2:ℝ)^(B*k*N) *
        (‖(1+∑ i, (w i+(e:ℂ)))/(k:ℂ)‖ * ((k:ℝ)⁻¹+e⁻¹))^(t*k))
    (z : Fin k → ℂ) (hz : ∀ i, 0 < (z i).re) :
    ‖F z‖ ≤ A * (12*Real.sqrt 2)^(2*B*k) * (1+Real.sqrt 2)^(2*B*k*k)
      * 2^(t*k) * timeWeight z^((2*B+t)*k) := by
  obtain ⟨e,he,hw,hW,hR⟩ := find_rightHalf_regulator hk z hz
  let D := timeWeight z
  let w := shift z e
  have hD : 1 ≤ D := timeWeight_one_le z hz
  have h_dw : timeWeight w ≤ 3*D := hW
  have hN0 : 1 ≤ 2*timeWeight w := by linarith [timeWeight_one_le w hw]
  obtain ⟨N,hnth,hnb⟩ := angular_growth_factor k B hN0
  have hB : (2:ℝ)^(B*k*N) ≤
      (2*Real.sqrt 2)^(2*B*k) * (1+Real.sqrt 2)^(2*B*k*k) * (6*D)^(2*B*k) := by
    refine hnb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ?_ _) (by positivity))
    linarith
  have hb := hstep N e he w hw hnth
  rw [show (fun i => w i+(e:ℂ)) = z from add_shift z e] at hb
  have hpow : (‖(1+∑ i, z i)/(k:ℂ)‖ * ((k:ℝ)⁻¹+e⁻¹))^(t*k) ≤ (2*D)^(t*k) :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (add_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (inv_nonneg.mpr he.le))) hR _
  calc
    ‖F z‖ ≤ _ := hb
    _ ≤ A * ((2*Real.sqrt 2)^(2*B*k) * (1+Real.sqrt 2)^(2*B*k*k) * (6*D)^(2*B*k)) *
          (2*D)^(t*k) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hB hA) hpow
        (pow_nonneg (mul_nonneg (norm_nonneg _) (add_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (inv_nonneg.mpr he.le))) _) (by positivity)
    _ = _ := by
      change _ = A * (12*Real.sqrt 2)^(2*B*k) * (1+Real.sqrt 2)^(2*B*k*k) *
        2^(t*k) * D^((2*B+t)*k)
      rw [show (12*Real.sqrt 2) = (2*Real.sqrt 2)*6 by ring,
        mul_pow (2*Real.sqrt 2), mul_pow (6:ℝ), mul_pow (2:ℝ), add_mul, pow_add]
      ring

#print axioms normalized_tube_bound_to_OSII_polynomial
end OSWRegulatorGrowthProbe

namespace OSWRegulatorGrowthProbe
open OSTubeIterationBoundProbe

def angleTail (N m : ℕ) : ℝ :=
  (∑ j ∈ Finset.range m, (N.choose j : ℝ))/(2:ℝ)^N

private theorem re_div_norm_ge_inverse_weight {k : ℕ} (z : Fin k → ℂ)
    (hz : ∀ i, 0 < (z i).re) (i : Fin k) :
    (timeWeight z)⁻¹ ≤ (z i).re / ‖z i‖ := by
  have hzn : z i ≠ 0 := by
    intro he
    simpa [he] using hz i
  have hn : 0 < ‖z i‖ := norm_pos_iff.mpr hzn
  have h₁ : ‖z i‖ ≤ 1+∑ j, ‖z j‖ :=
    (Finset.single_le_sum (f := fun j => ‖z j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have h₂ : (z i).re⁻¹ ≤ 1+∑ j, (z j).re⁻¹ :=
    (Finset.single_le_sum (f := fun j => (z j).re⁻¹)
      (fun j _ => inv_nonneg.mpr (hz j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have h₃ : ‖z i‖ * (z i).re⁻¹ ≤ timeWeight z :=
    mul_le_mul h₁ h₂ (inv_nonneg.mpr (hz i).le) (by positivity)
  calc
    _ ≤ (‖z i‖*(z i).re⁻¹)⁻¹ := inv_anti₀ (mul_pos hn (inv_pos.mpr (hz i))) h₃
    _ = _ := by field_simp [hn.ne', (hz i).ne']

/-- Corollary 5.3: the reciprocal time-growth weight certifies that the
actual complex tuple lies within the strict angular box. The single
maximal-order tail controls the smaller-order tails at once. -/
theorem angular_inclusion_from_time_weight {k N : ℕ} (z : Fin k → ℂ)
    (hz : ∀ i, 0 < (z i).re) (h : angleTail N k < (2*timeWeight z)⁻¹)
    (i : Fin k) {m : ℕ} (hm : m ≤ k) :
    |(z i).arg| < Real.pi/2 * (1-angleTail N m) := by
  have hzm : z i ≠ 0 := by
    intro he
    simpa [he] using hz i
  have hang : |(z i).arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl (hz i))
  let δ := Real.pi/2-|(z i).arg|
  have hδ : 0 ≤ δ := sub_nonneg.mpr hang.le
  have hsin := le_abs_self (Real.sin δ - Real.sin 0)
  have haux := (hsin.trans (Real.abs_sin_sub_sin_le δ 0))
  rw [Real.sin_zero, sub_zero, sub_zero, abs_of_nonneg hδ] at haux
  change Real.sin (Real.pi / 2 - |(z i).arg|) ≤ δ at haux
  rw [Real.sin_pi_div_two_sub, Real.cos_abs, Complex.cos_arg hzm] at haux
  have hb := (re_div_norm_ge_inverse_weight z hz i).trans haux
  have hsub : angleTail N m ≤ angleTail N k := by
    unfold angleTail
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
      (by intros; positivity)) (by positivity)
  have ht := mul_lt_mul_of_pos_left (hsub.trans_lt h) (show 0 < Real.pi/2 by positivity)
  have hD : 0 < timeWeight z := lt_of_lt_of_le zero_lt_one (timeWeight_one_le z hz)
  have hc : Real.pi/2 * (2*timeWeight z)⁻¹ ≤ (timeWeight z)⁻¹ := by
    rw [show Real.pi/2 * (2*timeWeight z)⁻¹ = (Real.pi/4)*(timeWeight z)⁻¹ by
      field_simp
      norm_num]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hD.le) (by linarith [Real.pi_lt_four])
  dsimp [δ] at hb
  linarith [ht.trans_le (hc.trans hb)]

/-- The actual angular-box variant of the denominator-removal step. -/
theorem angular_box_bound_to_OSII_polynomial {k B t : ℕ} (hk : k ≠ 0)
    (F : (Fin k → ℂ) → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hstep : ∀ (N : ℕ) (e : ℝ), 0 < e → ∀ w : Fin k → ℂ,
      (∀ i, 0 < (w i).re) →
      (∀ i, |(w i).arg| < Real.pi/2 * (1-angleTail N (i.val+1))) →
      ‖F (fun i => w i+(e:ℂ))‖ ≤ A * (2:ℝ)^(B*k*N) *
        (‖(1+∑ i, (w i+(e:ℂ)))/(k:ℂ)‖ * ((k:ℝ)⁻¹+e⁻¹))^(t*k))
    (z : Fin k → ℂ) (hz : ∀ i, 0 < (z i).re) :
    ‖F z‖ ≤ A * (12*Real.sqrt 2)^(2*B*k) * (1+Real.sqrt 2)^(2*B*k*k)
      * 2^(t*k) * timeWeight z^((2*B+t)*k) :=
  normalized_tube_bound_to_OSII_polynomial hk F hA
    (fun N e he w hw h => hstep N e he w hw
      (fun i => angular_inclusion_from_time_weight w hw h i (Nat.succ_le_of_lt i.isLt))) z hz

#print axioms angular_inclusion_from_time_weight
#print axioms angular_box_bound_to_OSII_polynomial
end OSWRegulatorGrowthProbe


namespace OSWActualStageProbe
open OSTubeIterationBoundProbe

private def regulator (k : ℕ) (e : ℝ) := (k:ℝ)⁻¹+e⁻¹

/-- Both actual mixed complex denominators from OS II (6.24–26).
The real parts encode the two reflected diagonal Schwinger arguments. -/
theorem packet_normalization {p q k : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hk : p+q=2*k) {X Y e : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (he : 0 < e)
    (S : ℂ) (hS : X+Y=2*S.re) :
    (X/(p:ℝ)*regulator p e)^p * (Y/(q:ℝ)*regulator q e)^q ≤
      (‖S/(k:ℂ)‖*regulator k e)^(2*k) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hk₀ : 0 < k := by omega
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk₀
  have hkx : ((p+q:ℕ):ℝ) = 2*(k:ℝ) := by exact_mod_cast hk
  have hden : (X+Y)/((p+q:ℕ):ℝ) ≤ ‖S/(k:ℂ)‖ := by
    rw [hS,hkx,norm_div,RCLike.norm_natCast]
    refine (show (2*S.re)/(2*(k:ℝ)) = S.re/(k:ℝ) by field_simp).le.trans ?_
    exact div_le_div_of_nonneg_right (Complex.re_le_norm S) hk'.le
  have hu : (X/(p:ℝ))^p * (Y/(q:ℝ))^q ≤ ‖S/(k:ℂ)‖^(2*k) := by
    refine (block_AMGM hp hq hX hY).trans ?_
    rw [← hk]
    exact pow_le_pow_left₀ (div_nonneg (add_nonneg hX hY) (Nat.cast_nonneg _)) hden _
  let A : ℝ := 1+(p:ℝ)/e
  let B : ℝ := 1+(q:ℝ)/e
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ep : A/(p:ℝ) = regulator p e := by
    dsimp [A,regulator]
    field_simp [hp'.ne',he.ne']
  have eq : B/(q:ℝ) = regulator q e := by
    dsimp [B,regulator]
    field_simp [hq'.ne',he.ne']
  have ew : (A+B)/((p+q:ℕ):ℝ) = regulator k e := by
    have hsum : (p:ℝ)+(q:ℝ)=2*(k:ℝ) := by simpa only [Nat.cast_add] using hkx
    dsimp [A,B,regulator]
    rw [hkx]
    field_simp [he.ne',hk'.ne']
    nlinarith [congrArg (fun w : ℝ => w*(k:ℝ)) hsum]
  have hr := block_AMGM hp hq hA hB
  rw [ep,eq,ew,hk] at hr
  calc
    _ = ((X/(p:ℝ))^p * (Y/(q:ℝ))^q) * ((regulator p e)^p*(regulator q e)^q) := by rw [mul_pow,mul_pow]; ring
    _ ≤ ‖S/(k:ℂ)‖^(2*k)*(regulator k e)^(2*k) :=
      mul_le_mul hu hr (by unfold regulator; positivity) (by positivity)
    _ = _ := by rw [mul_pow]

private def stageEnvelope (A : ℝ) (B k N : ℕ) :=
  A^k*(k:ℝ)^(B*k)*(2:ℝ)^(B*k*N)

/-- The induction cost of replacing two diagonal bounds by their geometric
mean is exactly one angular step, with no >linear loss in k. -/
theorem stage_geometric_mean {A : ℝ} (hA : 0 ≤ A) (B N : ℕ)
    {p q k : ℕ} (hk : p+q=2*k) :
    stageEnvelope A B p N * stageEnvelope A B q N ≤ (stageEnvelope A B k (N+1))^2 := by
  have hp : (p:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show p ≤ 2*k by omega)
  have hq : (q:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show q ≤ 2*k by omega)
  let Z : ℝ := 2*(k:ℝ)
  have hp' : (p:ℝ)^(B*p) ≤ Z^(B*p) := pow_le_pow_left₀ (Nat.cast_nonneg _) hp _
  have hq' : (q:ℝ)^(B*q) ≤ Z^(B*q) := pow_le_pow_left₀ (Nat.cast_nonneg _) hq _
  have e₁ : B*p+B*q=2*(B*k) := by rw [← mul_add,hk]; ring
  have eN : B*p*N+B*q*N=2*(B*k*N) := by rw [← add_mul,e₁]; ring
  calc
    _ = (A^p*A^q)*((p:ℝ)^(B*p)*(q:ℝ)^(B*q)) * ((2:ℝ)^(B*p*N)*(2:ℝ)^(B*q*N)) :=
      by unfold stageEnvelope; ring
    _ ≤ (A^p*A^q)*(Z^(B*p)*Z^(B*q)) * ((2:ℝ)^(B*p*N)*(2:ℝ)^(B*q*N)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul hp' hq' (by positivity) (by dsimp [Z]; positivity))
        (by positivity)
    _ = _ := by
      rw [← pow_add,← pow_add,← pow_add,hk,e₁,eN]
      dsimp [Z,stageEnvelope]
      simp only [mul_pow, ← pow_mul]
      have hc : (B*k*(N+1))*2 = 2*(B*k) + 2*(B*k*N) := by ring
      rw [hc,pow_add]
      rw [Nat.mul_comm k 2, Nat.mul_comm (B*k) 2]
      ring

#print axioms packet_normalization
#print axioms stage_geometric_mean
end OSWActualStageProbe

namespace OSWActualStageProbe
open scoped InnerProductSpace

/-- The reflected Hilbert contraction supplies the mixed-cut estimate in
the actual common-regulator geometry. Old diagonal bounds and the actual
two independent order weights give the next normalized stage. -/
theorem reflected_cut_stage {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1)
    (u v : H) {p q k : ℕ} (hp : 0 < p) (hq : 0 < q) (hk : p+q=2*k)
    {A X Y e R : ℝ} (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) (he : 0 < e) (hR : 0 ≤ R)
    (B N t : ℕ) (S : ℂ) (hS : X+Y=2*S.re)
    (hu : ‖u‖^2 ≤ stageEnvelope A B p N * (X/(p:ℝ)*regulator p e * R)^(p*t))
    (hv : ‖v‖^2 ≤ stageEnvelope A B q N * (Y/(q:ℝ)*regulator q e * R)^(q*t)) :
    ‖inner ℂ u (T v)‖ ≤
      stageEnvelope A B k (N+1) * (‖S/(k:ℂ)‖*regulator k e * R)^(k*t) := by
  let d₁ := X/(p:ℝ)*regulator p e * R
  let d₂ := Y/(q:ℝ)*regulator q e * R
  let D := ‖S/(k:ℂ)‖*regulator k e * R
  have hd₁ : 0 ≤ d₁ := by dsimp [d₁,regulator]; positivity
  have hd₂ : 0 ≤ d₂ := by dsimp [d₂,regulator]; positivity
  have hD : 0 ≤ D := by dsimp [D,regulator]; positivity
  have h₁ : d₁^p*d₂^q ≤ D^(2*k) := by
    dsimp [d₁,d₂,D]
    rw [mul_pow,mul_pow,mul_pow]
    calc
      _ = ((X/(p:ℝ)*regulator p e)^p*(Y/(q:ℝ)*regulator q e)^q) * (R^p*R^q) := by ring
      _ ≤ (‖S/(k:ℂ)‖*regulator k e)^(2*k) * (R^p*R^q) :=
        mul_le_mul_of_nonneg_right (packet_normalization hp hq hk hX hY he S hS) (by positivity)
      _ = _ := by rw [← pow_add,hk]; simp only [mul_pow]
  have h₂ : d₁^(p*t)*d₂^(q*t) ≤ (D^(k*t))^2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ d₁^p*d₂^q by positivity) h₁ t
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at h
    rw [show 2*k*t=k*t*2 by ring] at h
    exact h.trans_eq (pow_mul D (k*t) 2)
  have hc : ‖inner ℂ u (T v)‖ ≤ ‖u‖*‖v‖ := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (T.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hT)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hc 2
  rw [mul_pow] at hsq
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by unfold stageEnvelope; positivity) (pow_nonneg hD _))).mp
  calc
    _ ≤ ‖u‖^2 * ‖v‖^2 := hsq
    _ ≤ (stageEnvelope A B p N * d₁^(p*t)) * (stageEnvelope A B q N * d₂^(q*t)) :=
      mul_le_mul hu hv (by positivity) (by unfold stageEnvelope; positivity)
    _ = (stageEnvelope A B p N * stageEnvelope A B q N) * (d₁^(p*t)*d₂^(q*t)) := by ring
    _ ≤ (stageEnvelope A B k (N+1))^2 * (D^(k*t))^2 := by
      apply mul_le_mul (stage_geometric_mean hA B N hk) h₂ (by positivity) (by positivity)
    _ = _ := (mul_pow (stageEnvelope A B k (N+1)) (D^(k*t)) 2).symm

#print axioms reflected_cut_stage
end OSWActualStageProbe

noncomputable section
open Set Filter Complex
open scoped Topology NNReal InnerProductSpace BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open OSWActualAngleSolid OSWPhysicalChartGlue OSWFullFirstGap
namespace OSWPointJetsComplex
open OSWActualStageProbe

def stageAngles (N k : ℕ) : Set (Fin k→ℂ) :=
  rightArgumentDomain (interior (actualClosedAngleStage (Real.pi/2) N k))

def stateAngles (N k : ℕ) : Set (Fin k→ℂ) :=
  rightArgumentDomain (interior (actualClosedStateAngle (Real.pi/2) N k))

private theorem shift_stateAngles {N k : ℕ} {e : ℝ} (he : 0≤e) {z : Fin k→ℂ}
    (hz : z∈stateAngles N k) : addCommonRealGap e z∈stateAngles N k := by
  have hS : CoordinateSolid (actualClosedStateAngle (Real.pi/2) N k) := by
    intro v hv w hw
    apply actualClosedAngleStage_solid (Real.pi/2) N (k+(k+1)) _ hv
    exact paste_abs_domination (TimeCut.mk k k rfl) hw (le_refl |(0:ℝ)|) hw
  exact addCommonRealGap_rightArgument (coordinateSolid_interior hS) he hz

private theorem independentCutTime_common {m n : ℕ} (l : Fin m→ℂ) (c : ℂ) (r : Fin n→ℂ) (e : ℝ) :
    independentCutTime (addCommonRealGap e l) (c+(e:ℂ)) (addCommonRealGap e r) =
      addCommonRealGap e (independentCutTime l c r) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [independentCutTime,addCommonRealGap,Fin.append_left,star_add]
    rw [show star (e:ℂ)=(e:ℂ) from Complex.conj_ofReal e]
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp only [independentCutTime,addCommonRealGap,Fin.append_right,Fin.cons_zero]
    · simp only [independentCutTime,addCommonRealGap,Fin.append_right,Fin.cons_succ]

/-- This is the quantitative induction step on a genuine reflected
cut, after adding the common cutoff to every physical time. The
diagonal inputs are the exact old Schwinger functions of geometrically
reindexed packets. There is no fictitious old scalar value or assumed
new bound. -/
theorem actual_native_cut_step_bound {F : ScalarFamily} (h : ReflectedOSTimeData F)
    {N m n : ℕ} (hN : 0<N) {C : ℝ} (hC : 0≤C) (B M : ℕ)
    (J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ)
    (old : ∀ k,0<k → ∀ x (e : ℝ),0<e → ∀ z,z∈stageAngles N k →
      ‖J k x (addCommonRealGap e z)‖ ≤ stageEnvelope C B k N*
        (‖(1+∑ i, addCommonRealGap e z i)/(k:ℂ)‖*regulator k e*(1+‖x‖))^(M*k))
    (U : ℝ≥0→(Fin m→ℂ)→Hilb h) (V : ℝ≥0→(Fin n→ℂ)→Hilb h)
    (hU : ∀ z∈stateAngles N m,∀ a t : ℝ≥0,0<a → U (a+t) z=intrinsicT h t (U a z))
    (hV : ∀ z∈stateAngles N n,∀ a t : ℝ≥0,0<a → V (a+t) z=intrinsicT h t (V a z))
    (x : Fin m→SpatialGap) (cₓ : SpatialGap) (y : Fin n→SpatialGap)
    (hLU : ∀ a : ℝ≥0,0<a → ∀ z∈stateAngles N m,
      inner ℂ (U a z) (U a z) =
        J (m+(m+1)) (independentCutSpace x 0 x) (stateDiagonalTime (2*(a:ℝ)) z))
    (hRV : ∀ a : ℝ≥0,0<a → ∀ z∈stateAngles N n,
      inner ℂ (V a z) (V a z) =
        J (n+(n+1)) (independentCutSpace y 0 y) (stateDiagonalTime (2*(a:ℝ)) z))
    {e : ℝ} (he : 0<e) {l : Fin m→ℂ} {r : Fin n→ℂ} {c : ℂ} (hc : 0<c.re)
    (hl : l∈stateAngles N m) (hr : r∈stateAngles N n) :
    let k := m+(n+1)
    let Z := addCommonRealGap e (independentCutTime l c r)
    ‖fullGap h (fun a => U a (addCommonRealGap e l)) (fun a => V a (addCommonRealGap e r))
      (c+(e:ℂ))‖ ≤ stageEnvelope C B k (N+1)*
        (‖(1+∑ i,Z i)/(k:ℂ)‖*regulator k e*(1+‖independentCutSpace x cₓ y‖))^(M*k) := by
  let p := m+(m+1)
  let q := n+(n+1)
  let k := m+(n+1)
  let Z := addCommonRealGap e (independentCutTime l c r)
  let X := independentCutSpace x cₓ y
  let ZL := addCommonRealGap e l
  let ZR := addCommonRealGap e r
  let c' := c+(e:ℂ)
  have hc' : 0<c'.re := by simpa only [c',Complex.add_re,Complex.ofReal_re] using add_pos hc he
  let a : ℝ≥0 := ⟨c'.re/2,by positivity⟩
  have ha : 0<a := by exact div_pos hc' (by norm_num)
  have haE : 2*(a:ℝ)=c'.re := by
    change 2*(c'.re/2)=c'.re
    ring
  have hcE : c.re+e=c'.re := by simp [c']
  have hp : 0<p := by dsimp [p]; omega
  have hq : 0<q := by dsimp [q]; omega
  have hpq : p+q=2*k := by dsimp [p,q,k]; omega
  have hZL : ZL∈stateAngles N m := shift_stateAngles he.le hl
  have hZR : ZR∈stateAngles N n := shift_stateAngles he.le hr
  obtain ⟨u,hu,huE⟩ := stateDiagonalTime_common_regularized hN hc e hl
  obtain ⟨v,hv,hvE⟩ := stateDiagonalTime_common_regularized hN hc e hr
  obtain ⟨hsp,hsq⟩ := reflected_cut_spatial_diagonal_norms x cₓ y
  let T : Hilb h→L[ℂ]Hilb h := intrinsicHol h (c'-2*realComplex a)
  have hT : ‖T‖≤1 := by
    apply intrinsicHol_contract h
    change 0≤(c'-2*realComplex a).re
    have eT : (2*realComplex a).re=2*(a:ℝ) := by rw [two_mul]; simp [realComplex,two_mul]
    rw [Complex.sub_re,eT,haE,sub_self]
  have hV₁ :
      ‖fullGap h (fun a => U a ZL) (fun a => V a ZR) c'‖ =
        ‖inner ℂ (U a ZL) (T (V a ZR))‖ := by
    rw [fullGap_eq_closed_anchor h _ _ (hU _ hZL) (hV _ hZR) ha hc' haE.le]
    rfl
  let P := stateDiagonalTimeMass c'.re ZL
  let Q := stateDiagonalTimeMass c'.re ZR
  have hP : 0≤P := stateDiagonalTimeMass_nonneg hc'.le (fun i => (hZL.1 i).le)
  have hQ : 0≤Q := stateDiagonalTimeMass_nonneg hc'.le (fun i => (hZR.1 i).le)
  have hS : P+Q=2*(1+∑ i,Z i:ℂ).re := by
    change _=2*(1+∑ i,addCommonRealGap e (independentCutTime l c r) i).re
    rw [←independentCutTime_common]
    exact cut_reflected_diagonal_masses_exact ZL c' ZR
  have h₁ : ‖U a ZL‖^2 ≤ stageEnvelope C B p N*
      (P/(p:ℝ)*regulator p e*(1+‖X‖))^(p*M) := by
    have hh := old p hp (independentCutSpace x 0 x) e he u hu
    rw [huE,hcE,stateDiagonalTimeMass_norm hc'.le (fun i => (hZL.1 i).le)] at hh
    have hSame := congrArg norm (hLU a ha ZL hZL)
    rw [haE,inner_self_eq_norm_sq_to_K (𝕜:=ℂ),norm_pow] at hSame
    change ‖((‖U a ZL‖:ℝ):ℂ)‖^2 = _ at hSame
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hSame
    change ‖U a ZL‖^2 = ‖J p (independentCutSpace x 0 x) (stateDiagonalTime c'.re ZL)‖ at hSame
    rw [hSame,Nat.mul_comm p M]
    refine hh.trans ?_
    change stageEnvelope C B p N*(P/(p:ℝ)*regulator p e*(1+‖independentCutSpace x 0 x‖))^(M*p) ≤ _
    have hR₀ : 0≤regulator p e := by unfold regulator; positivity
    gcongr <;> unfold stageEnvelope <;> positivity
  have h₂ : ‖V a ZR‖^2 ≤ stageEnvelope C B q N*
      (Q/(q:ℝ)*regulator q e*(1+‖X‖))^(q*M) := by
    have hh := old q hq (independentCutSpace y 0 y) e he v hv
    rw [hvE,hcE,stateDiagonalTimeMass_norm hc'.le (fun i => (hZR.1 i).le)] at hh
    have hSame := congrArg norm (hRV a ha ZR hZR)
    rw [haE,inner_self_eq_norm_sq_to_K (𝕜:=ℂ),norm_pow] at hSame
    change ‖((‖V a ZR‖:ℝ):ℂ)‖^2 = _ at hSame
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hSame
    change ‖V a ZR‖^2 = ‖J q (independentCutSpace y 0 y) (stateDiagonalTime c'.re ZR)‖ at hSame
    rw [hSame,Nat.mul_comm q M]
    refine hh.trans ?_
    change stageEnvelope C B q N*(Q/(q:ℝ)*regulator q e*(1+‖independentCutSpace y 0 y‖))^(M*q) ≤ _
    have hR₀ : 0≤regulator q e := by unfold regulator; positivity
    gcongr <;> unfold stageEnvelope <;> positivity
  change ‖fullGap h (fun a => U a ZL) (fun a => V a ZR) c'‖ ≤ _
  rw [hV₁,Nat.mul_comm M k]
  exact reflected_cut_stage T hT _ _ hp hq hpq hC hP hQ he (by positivity : 0≤1+‖X‖)
    B N M (1+∑ i,Z i) hS h₁ h₂

#print axioms actual_native_cut_step_bound
end OSWPointJetsComplex

noncomputable section
open Set Filter Complex
open scoped Topology NNReal InnerProductSpace
open OSWActualAngleSolid OSWPhysicalChartGlue
namespace OSWPointJetsComplex

private theorem packet_left_conj_vertical {m n : ℕ} (q : Fin (m+n)→ℂ) (t : ℝ) :
    physicalLeftBlock m n (fun i => star (physicalVertical q ((t:ℂ)*I) i)) =
      physicalVertical (physicalLeftBlock m n (fun i => star (q i))) ((t:ℂ)*I) := by
  funext i
  change star (physicalVertical q ((t:ℂ)*I) (Fin.castAdd n i)) = _
  apply Complex.ext
  · simp [physicalLeftBlock,physicalVertical,Complex.mul_re,Complex.mul_im]
  · simp [physicalLeftBlock,physicalVertical,Complex.mul_re,Complex.mul_im]

private theorem packet_right_vertical {m n : ℕ} (q : Fin (m+n)→ℂ) (t : ℝ) :
    physicalRightBlock m n (physicalVertical q ((t:ℂ)*I)) =
      physicalVertical (physicalRightBlock m n q) ((t:ℂ)*I) := by
  funext i
  rfl

private theorem packet_cut_vertical {m : ℕ} (a : ℝ) (q : Fin (m+m)→ℂ) (t : ℝ) :
    insertPhysicalPacketCut (a:ℂ) (physicalVertical q ((t:ℂ)*I)) =
      physicalVertical (insertPhysicalPacketCut (a:ℂ) q) ((t:ℂ)*I) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [insertPhysicalPacketCut,physicalVertical,Fin.append_left]
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp [insertPhysicalPacketCut,physicalVertical,Fin.append_right,Fin.cons_zero]
    · simp [insertPhysicalPacketCut,physicalVertical,Fin.append_right,Fin.cons_succ]

private theorem physical_cut_pair_continuous {m : ℕ} :
    Continuous (fun q : (Fin m→ℂ)×(Fin m→ℂ) => Fin.append (fun i => star (q.1 i)) q.2) := by
  apply continuous_pi
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have he : (fun q : (Fin m→ℂ)×(Fin m→ℂ) =>
        Fin.append (fun j => star (q.1 j)) q.2 (Fin.castAdd m i)) =
        fun q => (starRingEnd ℂ) (q.1 i) := by
        funext q
        rw [Fin.append_left]
        rfl
    rw [he]
    exact Complex.continuous_conj.comp ((continuous_apply i).comp continuous_fst)
  · have he : (fun q : (Fin m→ℂ)×(Fin m→ℂ) =>
        Fin.append (fun j => star (q.1 j)) q.2 (Fin.natAdd m i)) = fun q => q.2 i := by
        funext q
        exact Fin.append_right _ _ _
    rw [he]
    exact (continuous_apply i).comp continuous_snd

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- The actual complex packet vectors depend strongly and jointly on
the original spatial parameters and complex gaps. The proof uses
near-diagonal mixed data from the same old stage and never assumes
that two independently chosen angular state points form an allowed
mixed Gram point. -/
theorem actual_joint_native_stage_states {N : ℕ} (hN : 0<N) (m : ℕ)
    (v : ℝ≥0→P→(Fin m→ℝ)→H) (T : ℝ≥0→H→L[ℂ]H)
    (K : X→(Fin (m+(m+1))→ℂ)→ℂ) (mix : P×P→X) (hmix : Continuous mix)
    (hK : ∀ X', AnalyticOnNhd ℂ (K X') (rightArgumentDomain
      (interior (actualClosedAngleStage (Real.pi/2) N (m+(m+1))))))
    (hKc : ContinuousOn (fun w : X×(Fin (m+(m+1))→ℂ) => K w.1 w.2)
      ((univ : Set X) ×ˢ rightArgumentDomain (interior (actualClosedAngleStage (Real.pi/2) N (m+(m+1))))))
    (hG : ∀ (a : ℝ≥0), 0<a → ∀ p q : P, ∀ x y : Fin m→ℝ, (∀ i,0<x i) → (∀ i,0<y i) →
      K (mix (p,q)) (insertPhysicalPacketCut ((2*(a:ℝ):ℝ):ℂ) (realPair m (x,y))) =
        inner ℂ (v a p x) (v a q y))
    (hA : ∀ a s : ℝ≥0, 0<a → ∀ p : P, ∀ x : Fin m→ℝ, (∀ i,0<x i) →
      v (a+s) p x = T s (v a p x)) :
    let U := rightArgumentDomain (interior (actualClosedStateAngle (Real.pi/2) N m))
    ∃ W : ℝ≥0→P→(Fin m→ℂ)→H,
      (∀ a,0<a → ∀ p, DifferentiableOn ℂ (W a p) U) ∧
      (∀ a,0<a → ∀ p x, (∀ i,0<x i) → W a p (realPoint x)=v a p x) ∧
      (∀ a,0<a → ∀ p z, z∈U → inner ℂ (W a p z) (W a p z) =
        K (mix (p,p)) (insertPhysicalPacketCut ((2*(a:ℝ):ℝ):ℂ)
          (Fin.append (fun i => star (z i)) z))) ∧
      (∀ a s : ℝ≥0,0<a → ∀ p z,z∈U → W (a+s) p z=T s (W a p z)) ∧
      ∀ a,0<a → ContinuousOn (fun w : P×(Fin m→ℂ) => W a w.1 w.2) ((univ : Set P) ×ˢ U) := by
  classical
  let A := interior (actualClosedAngleStage (Real.pi/2) N (m+(m+1)))
  let D₀ := rightArgumentDomain A
  let B := interior (actualClosedStateAngle (Real.pi/2) N m)
  let U := rightArgumentDomain B
  have hDo : IsOpen D₀ := rightArgumentDomain_open isOpen_interior
  have hUo : IsOpen U := rightArgumentDomain_open isOpen_interior
  have hAs : CoordinateSolid A := coordinateSolid_interior (actualClosedAngleStage_solid _ _ _)
  have hBs : CoordinateSolid B := by
    apply coordinateSolid_interior
    intro x hx y hy
    apply actualClosedAngleStage_solid (Real.pi/2) N (m+(m+1)) _ hx
    exact paste_abs_domination (TimeCut.mk m m rfl) hy (le_refl |(0:ℝ)|) hy
  choose W hD hR hDiag hAdv using fun p : P =>
    same_OS_native_stage_states_with_advance hN m (fun a => v a p) T (K (mix (p,p))) (hK _)
      (fun a ha x y hx hy => hG a ha p p x y hx hy) (fun a s ha x hx => hA a s ha p x hx)
  refine ⟨fun a p => W p a,fun a ha p => hD p a ha,fun a ha p => hR p a ha,
    fun a ha p => hDiag p a ha,fun a s ha p => hAdv p a s ha,?_⟩
  intro a ha
  let c : ℝ := 2*(a:ℝ)
  have hc : 0<c := mul_pos zero_lt_two ha
  let Q := insertPhysicalPacketCut (d:=m) (c:ℂ)
  have hQc : Continuous Q := continuous_iff_continuousAt.mpr fun z => (physicalPacket_analytic (c:ℂ) z).continuousAt
  let L := physicalLeftBlock m m
  let R := physicalRightBlock m m
  let C := conjugateTuple (m+m)
  let D := Q ⁻¹' D₀ ∩ ((L ∘ C) ⁻¹' U ∩ R ⁻¹' U)
  have hO : IsOpen D :=
    (hDo.preimage hQc).inter ((hUo.preimage (L.continuous.comp C.continuous)).inter
      (hUo.preimage R.continuous))
  have hIsGram (p q : P) :
      EqOn (K (mix (p,q)) ∘ Q)
        (fun z => inner ℂ (W p a (L (fun i => star (z i)))) (W q a (R z))) D := by
    apply actual_mixed_state_gram_from_real hUo hUo (hD p a ha) (hD q a ha) hO
    · intro z hz
      exact ((hK (mix (p,q)) _ hz.1).comp (physicalPacket_analytic (c:ℂ) z)).differentiableAt.differentiableWithinAt
    · intro z hz
      exact hz.2
    · intro x hx
      let l : Fin m→ℝ := fun i => x (Fin.castAdd m i)
      let r : Fin m→ℝ := fun i => x (Fin.natAdd m i)
      have hl (i : Fin m) : 0<l i := by
        have e := hx.2.1.1 i
        simpa [L,physicalLeftBlock,C,conjugateTuple,realPoint,l] using e
      have hr (i : Fin m) : 0<r i := by
        have e := hx.2.2.1 i
        simpa [R,physicalRightBlock,realPoint,r] using e
      have hQL : L (realPoint x)=realPoint l := by funext i; rfl
      have hQR : R (realPoint x)=realPoint r := by funext i; rfl
      have hP : realPair m (l,r)=realPoint x := by
        rw [realPair_append]
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp [l,realPoint,Fin.append_left]
        · rw [Fin.append_right]; rfl
      rw [hQL,hQR,hR p a ha l hl,hR q a ha r hr]
      simpa only [Function.comp_apply,Q,c,hP] using hG a ha p q l r hl hr
    · intro z hz t ht
      refine ⟨?_,?_,?_⟩
      · change insertPhysicalPacketCut (c:ℂ) (physicalVertical z ((t:ℂ)*I)) ∈ D₀
        rw [packet_cut_vertical]
        exact rightArgumentDomain_vertical hAs hz.1 ht
      · change L (fun i => star (physicalVertical z ((t:ℂ)*I) i))∈U
        rw [packet_left_conj_vertical]
        exact rightArgumentDomain_vertical hBs hz.2.1 ht
      · change R (physicalVertical z ((t:ℂ)*I))∈U
        rw [packet_right_vertical]
        exact rightArgumentDomain_vertical hBs hz.2.2 ht
  let S := (univ : Set P) ×ˢ U
  let Z := P×(Fin m→ℂ)
  let J (w : Z×Z) := Fin.append (fun i => star (w.1.2 i)) w.2.2
  let G (w : Z×Z) : X×(Fin (m+(m+1))→ℂ) := (mix (w.1.1,w.2.1),Q (J w))
  have hJ : Continuous J := physical_cut_pair_continuous.comp
    ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  have hG' : Continuous G :=
    (hmix.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
      (hQc.comp hJ)
  have hProject (x y : Z) :
      L (fun i => star (J (x,y) i))=x.2 ∧ R (J (x,y))=y.2 := by
    constructor
    · funext i
      simp [J,L,physicalLeftBlock,Fin.append_left]
    · funext i
      change Fin.append (fun j => star (x.2 j)) y.2 (Fin.natAdd m i)=y.2 i
      exact Fin.append_right _ _ _
  intro x hx
  have hxJ : J (x,x)∈D := by
    have hh : x.2∈packetStateAngleDomain A c :=
      (actual_packet_state_domain_eq_open_family hN m hc).symm ▸ hx.2
    refine ⟨hh.2,?_⟩
    obtain ⟨h₁,h₂⟩ := hProject x x
    constructor
    · change L (fun i => star (J (x,x) i))∈U
      rw [h₁]
      exact hx.2
    · change R (J (x,x))∈U
      rw [h₂]
      exact hx.2
  let l : Filter Z := 𝓝[S] x
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hx)
  let G₁ (w : Z×Z) := K (G w).1 (G w).2
  have hContG : ContinuousAt G₁ (x,x) := by
    let M : Set (X×(Fin (m+(m+1))→ℂ)) := univ ×ˢ D₀
    have hM : IsOpen M := isOpen_univ.prod hDo
    have hGx : G (x,x) ∈ M := ⟨mem_univ _,hxJ.1⟩
    exact ((hKc _ hGx).continuousAt (hM.mem_nhds hGx)).comp hG'.continuousAt
  have hF : Tendsto G₁ (l ×ˢ l) (𝓝 (G₁ (x,x))) := by
    apply hContG.tendsto.mono_left
    rw [nhds_prod_eq]
    exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
  have hNN : ∀ᶠ w : Z×Z in l ×ˢ l, J w∈D := by
    have hh : Tendsto J (l ×ˢ l) (𝓝 (J (x,x))) := by
      apply hJ.continuousAt.tendsto.mono_left
      rw [nhds_prod_eq]
      exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
    exact hh.eventually_mem (hO.mem_nhds hxJ)
  have hEq : G₁ =ᶠ[l ×ˢ l] (fun w => inner ℂ (W w.1.1 a w.1.2) (W w.2.1 a w.2.2)) := by
    filter_upwards [hNN] with w hw
    obtain ⟨h₁,h₂⟩ := hProject w.1 w.2
    have e := hIsGram w.1.1 w.2.1 hw
    simpa only [G₁,G,Function.comp_apply,h₁,h₂,Prod.mk.eta] using e
  obtain ⟨y,hy⟩ := OSWAngularBoundaryGramProbe.has_norm_limit_of_double_gram
    (fun w : Z => W w.1 a w.2) (G₁ (x,x)) (hF.congr' hEq)
  have hp : Tendsto (fun w : Z => W w.1 a w.2) (pure x) (𝓝 y) := hy.mono_left (pure_le_nhdsWithin hx)
  have hq : Tendsto (fun w : Z => W w.1 a w.2) (pure x) (𝓝 (W x.1 a x.2)) := by
    change Filter.map _ (pure x) ≤ _
    rw [Filter.map_pure]
    exact (show (pure : H → Filter H) ≤ 𝓝 from pure_le_nhds) (W x.1 a x.2)
  change Tendsto (fun w : Z => W w.1 a w.2) l (𝓝 (W x.1 a x.2))
  rw [←tendsto_nhds_unique hp hq]
  exact hy

#print axioms actual_joint_native_stage_states
end OSWPointJetsComplex

noncomputable section
open Set Filter Complex
open scoped Topology NNReal InnerProductSpace BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open OSWActualAngleSolid OSWPhysicalChartGlue OSWFullFirstGap
namespace OSWPointJetsComplex
open OSWActualStageProbe

/-- The literal spatial projections paired with the physical time
cut. Only the left relative spatial increments reverse and negate;
the middle is the difference of the two first spatial anchors. -/
def _root_.OSWActualAngleSolid.TimeCut.leftSpace {k : ℕ} (s : TimeCut k) (x : Fin k→SpatialGap) : Fin s.left→SpatialGap :=
  fun i => -x (Fin.cast s.arity (Fin.castAdd (s.right+1) i.rev))
def _root_.OSWActualAngleSolid.TimeCut.middleSpace {k : ℕ} (s : TimeCut k) (x : Fin k→SpatialGap) : SpatialGap :=
  x (Fin.cast s.arity (Fin.natAdd s.left (0:Fin (s.right+1))))
def _root_.OSWActualAngleSolid.TimeCut.rightSpace {k : ℕ} (s : TimeCut k) (x : Fin k→SpatialGap) : Fin s.right→SpatialGap :=
  fun i => x (Fin.cast s.arity (Fin.natAdd s.left i.succ))

private theorem leftSpace_continuous {k : ℕ} (s : TimeCut k) : Continuous s.leftSpace :=
  continuous_pi fun _ => (continuous_apply _).neg
private theorem middleSpace_continuous {k : ℕ} (s : TimeCut k) : Continuous s.middleSpace :=
  continuous_apply _
private theorem rightSpace_continuous {k : ℕ} (s : TimeCut k) : Continuous s.rightSpace :=
  continuous_pi fun _ => continuous_apply _

private theorem physical_time_cut_assemble {m n : ℕ} (z : Fin (m+(n+1))→ℂ) :
    let j : TimeCut (m+(n+1)) := ⟨m,n,rfl⟩
    independentCutTime (j.leftGapCLM (conjugateTuple _ z)) (j.middleGapCLM z) (j.rightGapCLM z)=z := by
  refine funext fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [independentCutTime,Fin.append_left,TimeCut.leftGapCLM,ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply,Fin.rev_rev,Fin.cast_eq_self]
    change star (star (z (Fin.castAdd (n+1) j)))=_
    exact star_star _
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp only [independentCutTime,Fin.append_right,Fin.cons_zero,TimeCut.middleGapCLM,
        ContinuousLinearMap.proj_apply,Fin.cast_eq_self]
    · simp only [independentCutTime,Fin.append_right,Fin.cons_succ,TimeCut.rightGapCLM,
        ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply,Fin.cast_eq_self]

private theorem physical_space_cut_assemble {m n : ℕ} (x : Fin (m+(n+1))→SpatialGap) :
    let j : TimeCut (m+(n+1)) := ⟨m,n,rfl⟩
    independentCutSpace (j.leftSpace x) (j.middleSpace x) (j.rightSpace x)=x := by
  refine funext fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [independentCutSpace,Fin.append_left,TimeCut.leftSpace,Fin.rev_rev,Fin.cast_eq_self,neg_neg]
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp only [independentCutSpace,Fin.append_right,Fin.cons_zero,TimeCut.middleSpace,Fin.cast_eq_self]
    · simp only [independentCutSpace,Fin.append_right,Fin.cons_succ,TimeCut.rightSpace,Fin.cast_eq_self]

private theorem physical_spatial_pair_continuous (m n : ℕ) :
    Continuous (fun v : (SpatialGap×(Fin m→SpatialGap)) × (SpatialGap×(Fin n→SpatialGap)) =>
      independentCutSpace v.1.2 (v.2.1-v.1.1) v.2.2) := by
  apply continuous_pi
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [independentCutSpace,Fin.append_left]
    exact ((continuous_apply i.rev).comp (continuous_snd.comp continuous_fst)).neg
  · refine Fin.cases ?_ (fun l => ?_) i
    · simp only [independentCutSpace,Fin.append_right,Fin.cons_zero]
      exact (continuous_fst.comp continuous_snd).sub (continuous_fst.comp continuous_fst)
    · simp only [independentCutSpace,Fin.append_right,Fin.cons_succ]
      exact (continuous_apply l).comp (continuous_snd.comp continuous_snd)

private theorem fullGap_real_exact {F : ScalarFamily} (h : ReflectedOSTimeData F)
    (u v : ℝ≥0→Hilb h)
    (hU : ∀ a t : ℝ≥0,0<a → u (a+t)=intrinsicT h t (u a))
    (hV : ∀ a t : ℝ≥0,0<a → v (a+t)=intrinsicT h t (v a))
    {a : ℝ≥0} (ha : 0<a) :
    fullGap h u v ((2*(a:ℝ):ℝ):ℂ)=inner ℂ (u a) (v a) := by
  have he : ((2*(a:ℝ):ℝ):ℂ) = 2*realComplex a := by simp [realComplex,Complex.ofReal_mul]
  have hz : 0<(((2*(a:ℝ):ℝ):ℂ)).re := by
    rw [Complex.ofReal_re]
    exact mul_pos zero_lt_two ha
  rw [fullGap_eq_closed_anchor h u v hU hV ha hz (by rw [Complex.ofReal_re])]
  unfold anchoredGap
  rw [he,sub_self,show (0:ℂ)=realComplex 0 by rfl,intrinsicHol_real,intrinsicT_zero] <;> rfl

private theorem realPair_insert_exact {m : ℕ} (a : ℝ) (t u : Fin m→ℝ) :
    insertPhysicalPacketCut ((2*a:ℝ):ℂ) (realPair m (t,u)) =
      realPoint (Fin.append (fun i : Fin m => t i.rev) (Fin.cons (2*a) u)) := by
  rw [realPair_append]
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [insertPhysicalPacketCut,Fin.append_left,realPoint,realCoordinates_apply]
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_zero,realPoint]
    · simp only [insertPhysicalPacketCut,Fin.append_right,Fin.cons_succ,realPoint,realCoordinates_apply]

/-- For every positive stage and every physical split, the next
mixed cut is constructed from the same real states, not introduced
as a holomorphic extension assumption. Old scalar analyticity,
continuity and growth at the true stage enter respectively through
the diagonal Hilbert Taylor theorem, mixed local Gram continuity and
the exact weight comparison. -/
theorem actual_construct_next_stage_cuts {F : ScalarFamily} (h : ReflectedOSTimeData F)
    {N k : ℕ} (hN : 0<N) {C : ℝ} (hC : 0≤C) (B M : ℕ)
    (R : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℝ)→ℂ)
    (u : (m : ℕ)→ℝ≥0→(SpatialGap×(Fin m→SpatialGap))→(Fin m→ℝ)→Hilb h)
    (hAdvance : ∀ m (a s : ℝ≥0),0<a → ∀ p t,(∀ i,0<t i) → u m (a+s) p t=intrinsicT h s (u m a p t))
    (hG : ∀ m n (a : ℝ≥0),0<a → ∀ p q (t : Fin m→ℝ) (v : Fin n→ℝ),
      (∀ i,0<t i) → (∀ i,0<v i) →
      inner ℂ (u m a p t) (u n a q v) =
        R (m+(n+1)) (independentCutSpace p.2 (q.1-p.1) q.2)
          (Fin.append (fun i : Fin m => t i.rev) (Fin.cons (2*(a:ℝ)) v)))
    (J : (d : ℕ)→(Fin d→SpatialGap)→(Fin d→ℂ)→ℂ)
    (hJ : ∀ d x,AnalyticOnNhd ℂ (J d x) (stageAngles N d))
    (hJc : ∀ d,ContinuousOn (fun w : (Fin d→SpatialGap)×(Fin d→ℂ) => J d w.1 w.2)
      ((univ : Set (Fin d→SpatialGap)) ×ˢ stageAngles N d))
    (hJr : ∀ d x t,(∀ i,0<t i) → J d x (realPoint t)=R d x t)
    (hJb : ∀ d,0<d → ∀ x (e : ℝ),0<e → ∀ z,z∈stageAngles N d →
      ‖J d x (addCommonRealGap e z)‖≤stageEnvelope C B d N*
        (‖(1+∑ i,addCommonRealGap e z i)/(d:ℂ)‖*regulator d e*(1+‖x‖))^(M*d)) :
    ∃ K : TimeCut k→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ,
      (∀ j x,DifferentiableOn ℂ (K j x) (rightArgumentDomain (actualOpenCutAnglesOf (Real.pi/2) N j))) ∧
      (∀ j,ContinuousOn (fun w : (Fin k→SpatialGap)×(Fin k→ℂ) => K j w.1 w.2)
        ((univ : Set (Fin k→SpatialGap)) ×ˢ rightArgumentDomain (actualOpenCutAnglesOf (Real.pi/2) N j))) ∧
      (∀ j x t,(∀ i,0<t i) → K j x (realPoint t)=R k x t) ∧
      ∀ j x (e : ℝ),0<e → ∀ z,z∈rightArgumentDomain (actualOpenCutAnglesOf (Real.pi/2) N j) →
        ‖K j x (addCommonRealGap e z)‖≤stageEnvelope C B k (N+1)*
          (‖(1+∑ i,addCommonRealGap e z i)/(k:ℂ)‖*regulator k e*(1+‖x‖))^(M*k) := by
  classical
  have hex (m : ℕ) :=
    actual_joint_native_stage_states hN m (u m) (intrinsicT h) (J (m+(m+1)))
      (fun v => independentCutSpace v.1.2 (v.2.1-v.1.1) v.2.2)
      (physical_spatial_pair_continuous m m) (hJ _) (hJc _) (by
        intro a ha p q t v ht hv
        rw [realPair_insert_exact,hJr _ _ _ (by
          intro i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simpa only [Fin.append_left] using ht j.rev
          · refine Fin.cases ?_ (fun j => ?_) j
            · simpa only [Fin.append_right,Fin.cons_zero] using (mul_pos zero_lt_two ha : 0<2*(a:ℝ))
            · simpa only [Fin.append_right,Fin.cons_succ] using hv j)]
        exact (hG m m a ha p q t v ht hv).symm) (hAdvance m)
  choose W hWa hWr hWd hWs hWc using hex
  let A (j : TimeCut k) (a : ℝ≥0) (x : Fin k→SpatialGap) := W j.left a (0,j.leftSpace x)
  let B' (j : TimeCut k) (a : ℝ≥0) (x : Fin k→SpatialGap) := W j.right a (j.middleSpace x,j.rightSpace x)
  let K (j : TimeCut k) (x : Fin k→SpatialGap) :=
    actualMixedCenterValue h j.leftGapCLM j.middleGapCLM j.rightGapCLM
      (fun a => A j a x) (fun a => B' j a x)
  have hAo (m : ℕ) : IsOpen (stateAngles N m) := rightArgumentDomain_open isOpen_interior
  have hD (j : TimeCut k) : actualMixedCenterDomain j.leftGapCLM j.middleGapCLM j.rightGapCLM
      (stateAngles N j.left) (stateAngles N j.right) =
        rightArgumentDomain (actualOpenCutAnglesOf (Real.pi/2) N j) := mixed_center_domain_eq_actual_open_angles N j
  have hAs (j : TimeCut k) (x : Fin k→SpatialGap) :
      ∀ z∈stateAngles N j.left,∀ a s : ℝ≥0,0<a → A j (a+s) x z=intrinsicT h s (A j a x z) :=
    fun z hz a s ha => hWs j.left a s ha _ z hz
  have hBs (j : TimeCut k) (x : Fin k→SpatialGap) :
      ∀ z∈stateAngles N j.right,∀ a s : ℝ≥0,0<a → B' j (a+s) x z=intrinsicT h s (B' j a x z) :=
    fun z hz a s ha => hWs j.right a s ha _ z hz
  refine ⟨K,?_,?_,?_,?_⟩
  · intro j x
    rw [←hD]
    exact actual_mixed_center_holomorphic h _ _ _ _ _ (hAo _) (hAo _)
      (fun a ha => hWa _ a ha _) (fun a ha => hWa _ a ha _) (hAs j x) (hBs j x)
  · intro j
    rw [←hD]
    refine actual_mixed_center_joint_continuous h j.leftGapCLM j.middleGapCLM j.rightGapCLM
      (A j) (B' j) (hAo j.left) (hAo j.right) ?_ ?_ ?_ ?_
    · intro a ha
      let G (w : (Fin k→SpatialGap)×(Fin j.left→ℂ)) := (((0:SpatialGap),j.leftSpace w.1),w.2)
      have hg : Continuous G := (continuous_const.prodMk
        ((leftSpace_continuous j).comp continuous_fst)).prodMk continuous_snd
      have hm : MapsTo G ((univ : Set (Fin k→SpatialGap)) ×ˢ stateAngles N j.left)
          ((univ : Set (SpatialGap×(Fin j.left→SpatialGap))) ×ˢ stateAngles N j.left) :=
        fun w hw => ⟨mem_univ _,hw.2⟩
      exact (hWc j.left a ha).comp hg.continuousOn hm
    · intro a ha
      let G (w : (Fin k→SpatialGap)×(Fin j.right→ℂ)) := ((j.middleSpace w.1,j.rightSpace w.1),w.2)
      have hg : Continuous G := (((middleSpace_continuous j).comp continuous_fst).prodMk
        ((rightSpace_continuous j).comp continuous_fst)).prodMk continuous_snd
      have hm : MapsTo G ((univ : Set (Fin k→SpatialGap)) ×ˢ stateAngles N j.right)
          ((univ : Set (SpatialGap×(Fin j.right→SpatialGap))) ×ˢ stateAngles N j.right) :=
        fun w hw => ⟨mem_univ _,hw.2⟩
      exact (hWc j.right a ha).comp hg.continuousOn hm
    · exact fun p => hAs j p
    · exact fun p => hBs j p
  · intro j x t ht
    rcases j with ⟨m,n,e⟩
    subst k
    let j : TimeCut (m+(n+1)) := ⟨m,n,rfl⟩
    let tL (i : Fin m) := t (Fin.castAdd (n+1) i.rev)
    let tR (i : Fin n) := t (Fin.natAdd m i.succ)
    let c := t (Fin.natAdd m (0:Fin (n+1)))
    have hc : 0<c := ht _
    let a : ℝ≥0 := ⟨c/2,by positivity⟩
    have ha : 0<a := by exact div_pos hc (by norm_num)
    have ha' : 2*(a:ℝ)=c := by change 2*(c/2)=c; ring
    have hl (i : Fin m) : 0<tL i := ht _
    have hr (i : Fin n) : 0<tR i := ht _
    have hL : j.leftGapCLM (conjugateTuple _ (realPoint t))=realPoint tL := by
      funext i
      change (starRingEnd ℂ) ((tL i:ℝ):ℂ)=((tL i:ℝ):ℂ)
      exact Complex.conj_ofReal _
    have hR : j.rightGapCLM (realPoint t)=realPoint tR := rfl
    have hCen : j.middleGapCLM (realPoint t)=((2*(a:ℝ):ℝ):ℂ) := by
      rw [ha']
      rfl
    have hRealIn {d : ℕ} (u : Fin d→ℝ) (hu : ∀ i,0<u i) : realPoint u∈stateAngles N d := by
      refine ⟨fun i => hu i,?_⟩
      have e : (fun i => (realPoint u i).arg)=(0:Fin d→ℝ) := by
        funext i
        exact Complex.arg_ofReal_of_nonneg (hu i).le
      rw [e]
      exact actualClosedStateAngle_origin_interior (by positivity) hN d
    have hWord : Fin.append (fun i : Fin m => tL i.rev) (Fin.cons (2*(a:ℝ)) tR)=t := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.append_left,tL,Fin.rev_rev]
      · refine Fin.cases ?_ (fun k => ?_) j
        · simp only [Fin.append_right,Fin.cons_zero,ha',c]
        · simp only [Fin.append_right,Fin.cons_succ,tR]
    change K j x (realPoint t)=_
    unfold K actualMixedCenterValue
    rw [hL,hR,hCen,fullGap_real_exact h _ _ (hAs j x _ (hRealIn tL hl))
      (hBs j x _ (hRealIn tR hr)) ha]
    change inner ℂ (W m a (0,j.leftSpace x) (realPoint tL))
      (W n a (j.middleSpace x,j.rightSpace x) (realPoint tR))=_
    rw [hWr m a ha _ _ hl,hWr n a ha _ _ hr,
      hG m n a ha (0,j.leftSpace x) (j.middleSpace x,j.rightSpace x) tL tR hl hr]
    rw [hWord,sub_zero,physical_space_cut_assemble x]
  · intro j x e he z hz
    rcases j with ⟨m,n,hk⟩
    subst k
    let j : TimeCut (m+(n+1)) := ⟨m,n,rfl⟩
    let l := j.leftGapCLM (conjugateTuple _ z)
    let r := j.rightGapCLM z
    let c := j.middleGapCLM z
    have hh : z∈actualMixedCenterDomain j.leftGapCLM j.middleGapCLM j.rightGapCLM
        (stateAngles N m) (stateAngles N n) := (hD j).symm ▸ hz
    have hl : l∈stateAngles N m := hh.1.1
    have hr : r∈stateAngles N n := hh.1.2
    have hc : 0<c.re := hh.2
    have hL : j.leftGapCLM (conjugateTuple _ (addCommonRealGap e z))=addCommonRealGap e l := by
      funext i
      let v := z (Fin.castAdd (n+1) i.rev)
      change (starRingEnd ℂ) (v+(e:ℂ))=(starRingEnd ℂ) v+(e:ℂ)
      rw [map_add,Complex.conj_ofReal]
    have hR : j.rightGapCLM (addCommonRealGap e z)=addCommonRealGap e r := rfl
    have hMid : j.middleGapCLM (addCommonRealGap e z)=c+(e:ℂ) := rfl
    have hLdiag (a : ℝ≥0) (ha : 0<a) (w : Fin m→ℂ) (hw : w∈stateAngles N m) :
        inner ℂ (A j a x w) (A j a x w) =
          J (m+(m+1)) (independentCutSpace (j.leftSpace x) 0 (j.leftSpace x)) (stateDiagonalTime (2*(a:ℝ)) w) := by
      simpa only [A,sub_self,stateDiagonalTime] using hWd m a ha (0,j.leftSpace x) w hw
    have hRdiag (a : ℝ≥0) (ha : 0<a) (w : Fin n→ℂ) (hw : w∈stateAngles N n) :
        inner ℂ (B' j a x w) (B' j a x w) =
          J (n+(n+1)) (independentCutSpace (j.rightSpace x) 0 (j.rightSpace x)) (stateDiagonalTime (2*(a:ℝ)) w) := by
      simpa only [B',sub_self,stateDiagonalTime] using hWd n a ha (j.middleSpace x,j.rightSpace x) w hw
    have hBound := actual_native_cut_step_bound h hN hC B M J hJb
      (fun a => A j a x) (fun a => B' j a x) (hAs j x) (hBs j x)
      (j.leftSpace x) (j.middleSpace x) (j.rightSpace x) hLdiag hRdiag he hc hl hr
    change ‖K j x (addCommonRealGap e z)‖ ≤ _
    unfold K actualMixedCenterValue
    rw [hL,hR,hMid]
    have hTimeEq : independentCutTime l c r=z := physical_time_cut_assemble z
    have hSpaceEq : independentCutSpace (j.leftSpace x) (j.middleSpace x) (j.rightSpace x)=x :=
      physical_space_cut_assemble x
    dsimp only at hBound
    rwa [hTimeEq,hSpaceEq] at hBound

#print axioms physical_time_cut_assemble
#print axioms physical_space_cut_assemble
#print axioms fullGap_real_exact
#print axioms actual_construct_next_stage_cuts
end OSWPointJetsComplex

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace OSWActualAngleSolid

def strictCenterAxis (θ : ℝ) (k : ℕ) : Set (Fin k→ℝ) :=
  {w | ∃ (i : Fin k) (t : ℝ), |t|<θ ∧ w=angularAxis i t}

private theorem zero_stage_state_exact (θ : ℝ) (m : ℕ) :
    actualClosedStateAngle θ 0 m = {0} := by
  ext w
  change (actualDoubleAngle m w=0) ↔ w=0
  constructor
  · intro e
    let s : TimeCut (m+(m+1)) := ⟨m,m,rfl⟩
    have h := congrArg s.rightPart e
    change s.rightPart (s.paste w 0 w)=s.rightPart 0 at h
    rw [TimeCut.rightPart_paste] at h
    exact h
  · rintro rfl
    exact (TimeCut.mk m m rfl).paste_zero

private theorem TimeCut.ofIndex_middlePoint {k : ℕ} (s : TimeCut k) :
    TimeCut.ofIndex (Fin.cast s.arity (Fin.natAdd s.left (0:Fin (s.right+1))))=s := by
  rcases s with ⟨m,n,ha⟩
  have h : k-(m+1)=n := by omega
  simp only [TimeCut.ofIndex,Fin.val_cast,Fin.val_natAdd,Fin.val_zero,add_zero,h]

private theorem zeroStageCutSeed_closedAxis (θ : ℝ) (k : ℕ) :
    trueClosedCutSeed θ (fun m => actualClosedStateAngle θ 0 m) k =
      {w | ∃ (i : Fin k) (t : ℝ), |t|≤θ ∧ w=angularAxis i t} := by
  ext w
  constructor
  · rintro ⟨s,l,t,r,hl,ht,hr,hw⟩
    change l∈actualClosedStateAngle θ 0 s.left at hl
    change r∈actualClosedStateAngle θ 0 s.right at hr
    rw [zero_stage_state_exact] at hl hr
    change l=0 at hl
    change r=0 at hr
    subst l
    subst r
    let i := Fin.cast s.arity (Fin.natAdd s.left (0:Fin (s.right+1)))
    have hs : TimeCut.ofIndex i=s := TimeCut.ofIndex_middlePoint s
    exact ⟨i,t,abs_le.mpr ht,hw.trans (hs ▸ (TimeCut.paste_zero_sides i t))⟩
  · rintro ⟨i,t,ht,rfl⟩
    refine ⟨TimeCut.ofIndex i,0,t,0,?_,abs_le.mp ht,?_,(TimeCut.paste_zero_sides i t).symm⟩
    · change 0∈actualClosedStateAngle θ 0 (TimeCut.ofIndex i).left
      rw [zero_stage_state_exact]; exact Set.mem_singleton _
    · change 0∈actualClosedStateAngle θ 0 (TimeCut.ofIndex i).right
      rw [zero_stage_state_exact]; exact Set.mem_singleton _

private theorem strictAxis_origin_interior {θ : ℝ} (hθ : 0<θ) {k : ℕ} (hk : 0<k) :
    (0:Fin k→ℝ)∈interior (convexHull ℝ (strictCenterAxis θ k)) := by
  classical
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff]
  refine ⟨θ/((k:ℝ)+1),by positivity,?_⟩
  intro y hy
  have hy' : ‖y‖<θ/((k:ℝ)+1) := by simpa only [Metric.mem_ball,dist_zero_right] using hy
  let p (i : Fin k) := angularAxis i ((k:ℝ)*y i)
  have hP (i : Fin k) : p i∈strictCenterAxis θ k := by
    refine ⟨i,(k:ℝ)*y i,?_,rfl⟩
    have hi : |y i|<θ/((k:ℝ)+1) :=
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i : |y i|≤‖y‖).trans_lt hy'
    rw [abs_mul,abs_of_pos hkR]
    calc
      _ < (k:ℝ)*(θ/((k:ℝ)+1)) := mul_lt_mul_of_pos_left hi hkR
      _ ≤ ((k:ℝ)+1)*(θ/((k:ℝ)+1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp
  have hsum : ∑ _i : Fin k, (k:ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hkR.ne']
  have hh := (convex_convexHull ℝ (strictCenterAxis θ k)).sum_mem (t := Finset.univ)
    (fun (_i : Fin k) _ => inv_nonneg.mpr hkR.le) hsum
    (fun i _ => subset_convexHull ℝ _ (hP i))
  have hEq : (∑ i, (k:ℝ)⁻¹ • p i) = y := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [p,angularAxis,←mul_assoc,inv_mul_cancel₀ hkR.ne']
    · intro i _ hij
      simp [p,angularAxis,Ne.symm hij]
    · simp
  rwa [hEq] at hh

/-- The first genuine holomorphic envelope fills exactly the original
open C¹ angle set. The axial real germ is not replaced by an arbitrary
thin open sector, nor is any closure boundary used in the Fourier contour. -/
theorem strict_first_axis_envelope_geometry {θ : ℝ} (hθ : 0<θ) {k : ℕ} (hk : 0<k) :
    interior (convexHull ℝ (strictCenterAxis θ k)) = interior (actualClosedAngleStage θ 1 k) := by
  have hh := strictAxis_origin_interior hθ hk
  rw [actualClosedAngleStage,if_neg hk.ne']
  change _ = interior (closure (convexHull ℝ
    (trueClosedCutSeed θ (fun m => actualClosedStateAngle θ 0 m) k)))
  rw [zeroStageCutSeed_closedAxis]
  apply OSWAngleHullInterior.open_cut_hull_interior_eq ?_ ?_ hh
  · rintro _ ⟨i,s,hs,rfl⟩
    exact ⟨i,s,hs.le,rfl⟩
  · rintro _ ⟨i,s,hs,rfl⟩ t ht
    refine ⟨i,t*s,?_,?_⟩
    · rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left hs ht.1).trans_lt
        (by simpa using mul_lt_mul_of_pos_right ht.2 hθ)
    · funext j
      by_cases e : j=i <;> simp [angularAxis,e]

#print axioms strict_first_axis_envelope_geometry
end OSWActualAngleSolid

noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology Interval RealInnerProductSpace

namespace OSWGaussianTube

/-- One fully convergent contour shift for the tube extension: two
horizontal lines and decaying vertical ends, with no appeal to an
uncomputed integral over a boundary at infinity. -/
theorem horizontal_contour_shift (f : ℂ → ℂ) {y : ℝ} (hy : 0 ≤ y)
    (hf : DifferentiableOn ℂ f {z | z.im ∈ Icc 0 y})
    (h0 : Integrable (fun t : ℝ => f (t:ℂ))) (h1 : Integrable (fun t : ℝ => f (t+y*I)))
    (M : ℝ → ℝ) (hM : ∀ t v : ℝ, v ∈ Icc 0 y → ‖f (t+v*I)‖ ≤ M t)
    (hpos : Tendsto M atTop (𝓝 0)) (hneg : Tendsto M atBot (𝓝 0)) :
    (∫ t : ℝ, f (t:ℂ)) = ∫ t : ℝ, f (t+y*I) := by
  let F₀ (R : ℝ) := ∫ t : ℝ in -R..R, f (t:ℂ)
  let F₁ (R : ℝ) := ∫ t : ℝ in -R..R, f (t+y*I)
  let G (t : ℝ) := ∫ v : ℝ in 0..y, f (t+v*I)
  have hF₀ : Tendsto F₀ atTop (𝓝 (∫ t : ℝ, f (t:ℂ))) :=
    intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id
  have hF₁ : Tendsto F₁ atTop (𝓝 (∫ t : ℝ, f (t+y*I))) :=
    intervalIntegral_tendsto_integral h1 tendsto_neg_atTop_atBot tendsto_id
  have hG (t : ℝ) : ‖G t‖ ≤ M t*y := by
    simpa only [sub_zero,abs_of_nonneg hy] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun v : ℝ => f (t+v*I))
        (a := 0) (b := y) (C := M t) fun v hv =>
          hM t v (by have hi := uIoc_subset_uIcc hv; rwa [uIcc_of_le hy] at hi))
  have hG₀ : Tendsto G atTop (𝓝 0) := by
    apply (tendsto_zero_iff_norm_tendsto_zero).mpr
    refine squeeze_zero (fun _ => norm_nonneg _) hG ?_
    simpa only [zero_mul] using hpos.mul_const y
  have hG₁ : Tendsto G atBot (𝓝 0) := by
    apply (tendsto_zero_iff_norm_tendsto_zero).mpr
    refine squeeze_zero (fun _ => norm_nonneg _) hG ?_
    simpa only [zero_mul] using hneg.mul_const y
  have hC (R : ℝ) : F₀ R-F₁ R + I•G R-I•G (-R) = 0 := by
    let z : ℂ := ⟨-R,0⟩
    let w : ℂ := ⟨R,y⟩
    have hr : DifferentiableOn ℂ f ([[z.re,w.re]] ×ℂ [[z.im,w.im]]) := by
      refine hf.mono (fun x hx => ?_)
      change x.im ∈ Icc 0 y
      have hv : x.im ∈ [[(0:ℝ),y]] := hx.2
      rwa [uIcc_of_le hy] at hv
    simpa only [z,w,F₀,F₁,G,ofReal_zero,zero_mul,add_zero] using
      integral_boundary_rect_eq_zero_of_differentiableOn f z w hr
  have hGp : Tendsto (fun R : ℝ => I • G R) atTop (𝓝 (I•(0:ℂ))) :=
    hG₀.const_smul I
  have hGn : Tendsto (fun R : ℝ => I • G (-R)) atTop (𝓝 (I•(0:ℂ))) :=
    (hG₁.comp tendsto_neg_atTop_atBot).const_smul I
  have hL := ((hF₀.sub hF₁).add hGp).sub hGn
  simp only [smul_zero,add_zero,sub_zero] at hL
  have he : Tendsto (fun R : ℝ => F₀ R-F₁ R + I•G R-I•G (-R)) atTop (𝓝 (0:ℂ)) :=
    tendsto_const_nhds.congr (fun R => (hC R).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique hL he)

/-- Gaussian-regulated Fourier slices have the same integral at every
height in the prescribed positive strip. -/
theorem gaussian_horizontal_contour_shift (f : ℂ → ℂ) {y ε B : ℝ}
    (hy : 0 ≤ y) (hε : 0 < ε) (hB : 0 ≤ B)
    (hf : DifferentiableOn ℂ f {z | z.im ∈ Icc 0 y})
    (h : ∀ t v : ℝ, v ∈ Icc 0 y → ‖f (t+v*I)‖ ≤ B*Real.exp (-ε*t^2)) :
    (∫ t : ℝ, f (t:ℂ)) = ∫ t : ℝ, f (t+y*I) := by
  let M (t : ℝ) := B*Real.exp (-ε*t^2)
  have hIntM : Integrable M := (integrable_exp_neg_mul_sq hε).const_mul _
  have hI (v : ℝ) (hv : v ∈ Icc 0 y) : Integrable (fun t : ℝ => f (t+v*I)) := by
    have hc : Continuous (fun t : ℝ => f (t+v*I)) := by
      apply hf.continuousOn.comp_continuous (by fun_prop)
      intro t
      change (↑t+(v:ℂ)*I).im ∈ Icc 0 y
      simpa [Complex.add_im,Complex.mul_im] using hv
    exact hIntM.mono' hc.aestronglyMeasurable (Eventually.of_forall (fun t => h t v hv))
  have h0 : Integrable (fun t : ℝ => f (t:ℂ)) := by
    simpa using hI 0 ⟨le_rfl,hy⟩
  have hpos : Tendsto M atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => -ε*t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hε)
    have hh : Tendsto (fun t : ℝ => B*Real.exp (-ε*t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero] using (Real.tendsto_exp_atBot.comp ht).const_mul B
    refine squeeze_zero' (Eventually.of_forall (fun _ => by dsimp [M]; positivity)) ?_ hh
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht₁
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
    have haux : t ≤ t^2 := by nlinarith [mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ t-1 by linarith)]
    exact mul_le_mul_of_nonpos_left haux (neg_nonpos.mpr hε.le)
  have hneg : Tendsto M atBot (𝓝 0) := by
    refine (hpos.comp tendsto_neg_atBot_atTop).congr (fun t => ?_)
    simp [M,Function.comp_apply]
  exact horizontal_contour_shift f hy hf h0 (hI y ⟨hy,le_rfl⟩) M h hpos hneg

#print axioms horizontal_contour_shift
#print axioms gaussian_horizontal_contour_shift
end OSWGaussianTube


namespace OSWGaussianFubini

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Exact orthogonal-product geometry of normalized Euclidean volume:
the slice perpendicular to the displacement can be integrated last. -/
theorem integral_orthogonal_unit_slices (u : E) (hu : ‖u‖ = 1)
    (f : E → ℂ) (hf : Integrable f) :
    (∫ x : E, f x) =
      ∫ p : (ℝ ∙ u)ᗮ, ∫ t : ℝ, f ((p:E)+t•u) := by
  let K : Submodule ℝ E := ℝ ∙ u
  let S : ℝ ≃ₗᵢ[ℝ] K := LinearIsometryEquiv.toSpanUnitSingleton u hu
  let P : WithLp 2 (ℝ × Kᗮ) ≃ₗᵢ[ℝ] WithLp 2 (K × Kᗮ) :=
    LinearIsometryEquiv.withLpProdCongr 2 S (LinearIsometryEquiv.refl ℝ Kᗮ)
  let L := P.trans K.orthogonalDecomposition.symm
  let e : (ℝ × Kᗮ) ≃ᵐ E :=
    (MeasurableEquiv.toLp 2 (ℝ × Kᗮ)).trans L.toMeasurableEquiv
  have he : MeasurePreserving e :=
    (WithLp.volume_preserving_toLp ℝ Kᗮ).trans L.measurePreserving
  have hInt : Integrable (fun q : ℝ × Kᗮ => f (e q)) (volume.prod volume) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hf
  have hr (t : ℝ) (p : Kᗮ) : e (t,p) = (p:E)+t•u := by
    change ((K.orthogonalDecomposition.symm)
      (P (WithLp.toLp 2 (t,p)) )) = _
    rw [Submodule.orthogonalDecomposition_symm_apply]
    change ((S t : K):E) + (p:E) = _
    rw [show ((S t : K):E) = t•u from rfl,add_comm]
  calc
    _ = ∫ q : ℝ × Kᗮ, f (e q) := (he.integral_comp' _).symm
    _ = ∫ p : Kᗮ, ∫ t : ℝ, f (e (t,p)) := integral_prod_symm _ hInt
    _ = _ := by simp only [hr]; rfl

/-- A Gaussian-regularized shift of a genuine multidimensional Euclidean
slice, proved by the analytic line integral and actual orthogonal Fubini.
The certificate allows each transverse fiber its own finite scalar bound. -/
theorem multidimensional_gaussian_shift (F : E → E → ℂ) (u : E) (hu : ‖u‖ = 1)
    {y ε : ℝ} (hy : 0 ≤ y) (hε : 0 < ε)
    (hF₀ : Integrable (fun x : E => F x 0))
    (hF₁ : Integrable (fun x : E => F x (y•u)))
    (hHol : ∀ p : (ℝ ∙ u)ᗮ, DifferentiableOn ℂ
      (fun z : ℂ => F ((p:E)+z.re•u) (z.im•u)) {z | z.im ∈ Icc 0 y})
    (hB : ∀ p : (ℝ ∙ u)ᗮ, ∃ B ≥ 0, ∀ t v : ℝ, v ∈ Icc 0 y →
      ‖F ((p:E)+t•u) (v•u)‖ ≤ B*Real.exp (-ε*t^2)) :
    (∫ x : E, F x 0) = ∫ x : E, F x (y•u) := by
  rw [integral_orthogonal_unit_slices u hu _ hF₀,
    integral_orthogonal_unit_slices u hu _ hF₁]
  apply integral_congr_ae
  filter_upwards [] with p
  obtain ⟨B,hB₀,hBp⟩ := hB p
  let f (z : ℂ) := F ((p:E)+z.re•u) (z.im•u)
  have hh (t v : ℝ) (hv : v ∈ Icc 0 y) : ‖f (t+v*I)‖ ≤ B*Real.exp (-ε*t^2) := by
    simpa only [f,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,zero_add]
      using hBp t v hv
  have h := OSWGaussianTube.gaussian_horizontal_contour_shift f hy hε hB₀ (hHol p) hh
  simpa only [f,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,zero_add,zero_smul]
    using h

#print axioms integral_orthogonal_unit_slices
#print axioms multidimensional_gaussian_shift
end OSWGaussianFubini


noncomputable section
open Complex Filter Set MeasureTheory
open scoped RealInnerProductSpace
namespace OSWGaussianTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gaussianQuadratic (a x y : E) : ℂ :=
  (‖x-a‖^2 - ‖y‖^2:ℝ) + 2*I*(inner ℝ (x-a) y:ℝ)

def gaussianRegularization (F : E → E → ℂ) (ε : ℝ) (a : E) (x y : E) : ℂ :=
  F x y*Complex.exp (-(ε:ℂ)*gaussianQuadratic a x y)

def gaussianFourierCarrier (F : E → E → ℂ) (ε : ℝ) (a q x y : E) : ℂ :=
  gaussianRegularization F ε a x y *
    Complex.exp ((inner ℝ q y:ℝ)-I*(inner ℝ q x:ℝ))

private theorem complexification_quadratic (a p u : E) (hu : ‖u‖ = 1) (z : ℂ) :
    gaussianQuadratic a (p+z.re • u) (z.im • u) =
    (‖p-a‖^2:ℝ) + 2*(inner ℝ (p-a) u:ℝ)*z + z^2 := by
  have hv : p+z.re • u-a = (p-a)+z.re • u := by abel
  have hN (s : ℝ) : ‖s • u‖^2 = s^2 := by
    rw [norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs]
  unfold gaussianQuadratic
  rw [hv,norm_add_sq_real,real_inner_smul_right,hN,hN,
    real_inner_smul_right,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
  apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,pow_two] <;> ring

private theorem complexification_phase (p q u : E) (z : ℂ) :
    ((inner ℝ q (z.im • u):ℝ):ℂ)-I*(inner ℝ q (p+z.re • u):ℝ) =
      -I*((inner ℝ q p:ℝ) + (inner ℝ q u:ℝ)*z) := by
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,pow_two] <;> ring

/-- The genuinely multidimensional Gaussian and Fourier phase restrict
to entire polynomials on every physical line of the log tube. -/
theorem gaussianFourierCarrier_hol_line (F : E → E → ℂ) (ε : ℝ) (a p q u : E)
    (hu : ‖u‖ = 1) {S : Set ℂ}
    (hF : DifferentiableOn ℂ (fun z : ℂ => F (p+z.re • u) (z.im • u)) S) :
    DifferentiableOn ℂ (fun z : ℂ => gaussianFourierCarrier F ε a q (p+z.re • u) (z.im • u)) S := by
  have hE : (fun z : ℂ => gaussianFourierCarrier F ε a q (p+z.re • u) (z.im • u)) =
      fun z : ℂ => F (p+z.re • u) (z.im • u)*
        Complex.exp (-(ε:ℂ)*((‖p-a‖^2:ℝ)+2*(inner ℝ (p-a) u:ℝ)*z+z^2))*
        Complex.exp (-I*((inner ℝ q p:ℝ)+(inner ℝ q u:ℝ)*z)) := by
    funext z
    simp only [gaussianFourierCarrier,gaussianRegularization,complexification_quadratic a p u hu,
      complexification_phase]
  rw [hE]
  exact (hF.mul (by fun_prop)).mul (by fun_prop)

theorem gaussianFourierCarrier_norm (F : E → E → ℂ) (ε : ℝ) (a q x y : E) :
    ‖gaussianFourierCarrier F ε a q x y‖ =
      ‖F x y‖ * Real.exp (-(ε*‖x-a‖^2)+ε*‖y‖^2+inner ℝ q y) := by
  rw [gaussianFourierCarrier,gaussianRegularization,norm_mul,norm_mul,
    Complex.norm_exp,Complex.norm_exp, mul_assoc,← Real.exp_add]
  congr 2
  simp [gaussianQuadratic,Complex.add_re,Complex.mul_re,Complex.sub_re, ← Complex.ofReal_pow]
  ring

/-- Linear exponential growth of the original seed in the real log
coordinates is absorbed by half the actual Gaussian. -/
theorem gaussianFourierCarrier_bound (F : E → E → ℂ) (ε : ℝ) (a q : E)
    {A M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (x y : E)
    (hf : ‖F x y‖ ≤ M*Real.exp (A*‖x-a‖)) :
    ‖gaussianFourierCarrier F ε a q x y‖ ≤
      (M*Real.exp (A^2/(2*ε)+ε*‖y‖^2+inner ℝ q y))*Real.exp (-(ε/2)*‖x-a‖^2) := by
  rw [gaussianFourierCarrier_norm]
  have he : -(ε*‖x-a‖^2)+A*‖x-a‖ ≤ A^2/(2*ε)-(ε/2)*‖x-a‖^2 := by
    have h : A*‖x-a‖ - (ε/2)*‖x-a‖^2 ≤ A^2/(2*ε) := by
      apply (le_div_iff₀ (show 0 < 2*ε by positivity)).2
      nlinarith [sq_nonneg (A-ε*‖x-a‖)]
    linarith
  calc
    _ ≤ (M*Real.exp (A*‖x-a‖))*Real.exp (-(ε*‖x-a‖^2)+ε*‖y‖^2+inner ℝ q y) :=
      mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
    _ = M*Real.exp (A*‖x-a‖+(-(ε*‖x-a‖^2)+ε*‖y‖^2+inner ℝ q y)) := by
      rw [mul_assoc,← Real.exp_add]
    _ ≤ M*Real.exp ((A^2/(2*ε)+ε*‖y‖^2+inner ℝ q y)+(-(ε/2)*‖x-a‖^2)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM
    _ = _ := by rw [Real.exp_add,← mul_assoc]

#print axioms gaussianFourierCarrier_hol_line
#print axioms gaussianFourierCarrier_bound
end OSWGaussianTube

noncomputable section
open Filter MeasureTheory

namespace OSWGaussianTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- The Fourier majorant survives every polynomial derivative needed
for the holomorphic inverse integral on an interior convex tube. -/
theorem integrable_norm_pow_exp_neg_mul_norm (μ : Measure E) [μ.HasTemperateGrowth]
    {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    Integrable (fun x : E => ‖x‖^k*Real.exp (-(δ*‖x‖))) μ := by
  let f (x : E) := Real.exp (-(δ*‖x‖))
  let l := k+μ.integrablePower
  have h₁ (x : E) : ‖f x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h₂ (x : E) : ‖x‖^l * ‖f x‖ ≤ (l.factorial:ℝ)/δ^l := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hx : 0 ≤ δ*‖x‖ := by positivity
    have hp : (δ*‖x‖)^l ≤ (l.factorial:ℝ)*Real.exp (δ*‖x‖) := by
      have hh := (div_le_iff₀ (show 0 < (l.factorial:ℝ) by positivity)).mp
        (Real.pow_div_factorial_le_exp _ hx l)
      simpa only [mul_comm] using hh
    have he : (δ*‖x‖)^l * Real.exp (-(δ*‖x‖)) ≤ (l.factorial:ℝ) := by
      rw [Real.exp_neg,← div_eq_mul_inv]
      exact (div_le_iff₀ (Real.exp_pos _)).2 hp
    rw [mul_pow] at he
    refine (le_div_iff₀ (pow_pos hδ _)).2 ?_
    convert he using 1
    ring
  have hm : AEStronglyMeasurable f μ := (show Continuous f by dsimp [f]; fun_prop).aestronglyMeasurable
  have hI := integrable_of_le_of_pow_mul_le (μ := μ) h₁ h₂ hm
  convert hI using 1
  ext x
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]


/-- An interior exponential Fourier margin yields actual complex
Fréchet differentiability of the inverse integral. In the log tube,
L is the complex frequency pairing and the margin comes from a
genuine family of contour-shifted seed slices. -/
theorem tube_inverse_holomorphic_at {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (μ : Measure E) [μ.HasTemperateGrowth]
    (L : E → H →L[ℂ] ℂ) (hL : Continuous L) (f : E → ℂ)
    (hf : AEStronglyMeasurable f μ) (z₀ : H)
    {δ M D : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hN : ∀ x, ‖L x‖ ≤ D*‖x‖)
    (hB : ∀ᵐ x ∂μ, ‖f x*Complex.exp (L x z₀)‖ ≤ M*Real.exp (-(δ*‖x‖))) :
    DifferentiableAt ℂ (fun z : H => ∫ x, f x*Complex.exp (L x z) ∂μ) z₀ := by
  let F (z : H) (x : E) := f x * Complex.exp (L x z)
  let F' (z : H) (x : E) := F z x • L x
  let r := δ/(2*(D+1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrD : D*r ≤ δ/2 := by
    dsimp only [r]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2*(D+1))).2
    nlinarith
  have hFc (z : H) : Continuous (fun x => Complex.exp (L x z)) :=
    Complex.continuous_exp.comp ((ContinuousLinearMap.apply ℂ ℂ z).continuous.comp hL)
  have hF (z : H) : AEStronglyMeasurable (F z) μ := hf.mul (hFc z).aestronglyMeasurable
  have hInt0 : Integrable (F z₀) μ := by
    have hI := (integrable_norm_pow_exp_neg_mul_norm μ hδ 0).const_mul M
    simp only [pow_zero,one_mul] at hI
    exact hI.mono' (hF z₀) hB
  have hI1 := (integrable_norm_pow_exp_neg_mul_norm μ (show 0 < δ/2 by positivity) 1).const_mul (M*D)
  have hI1' : Integrable (fun a => (M*D)*(‖a‖*Real.exp (-((δ/2)*‖a‖)))) μ := by
    simpa only [pow_one] using hI1
  apply (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (s := Metric.ball z₀ r) (F := F) (F' := F')
    (bound := fun a => (M*D)*(‖a‖*Real.exp (-((δ/2)*‖a‖))))
    (Metric.ball_mem_nhds _ hr) (Eventually.of_forall hF) hInt0
    ((hF z₀).smul hL.aestronglyMeasurable) ?_ hI1' ?_).differentiableAt
  · filter_upwards [hB] with x hx z hz
    have hΔ : (L x (z-z₀)).re ≤ (δ/2)*‖x‖ := by
      calc
        _ ≤ ‖L x (z-z₀)‖ := Complex.re_le_norm _
        _ ≤ ‖L x‖*‖z-z₀‖ := (L x).le_opNorm _
        _ ≤ (D*‖x‖)*r := mul_le_mul (hN x)
          (by simpa only [dist_eq_norm] using (Metric.mem_ball.1 hz).le)
          (norm_nonneg _) (by positivity)
        _ = (D*r)*‖x‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hrD (norm_nonneg _)
    have he : F z x = F z₀ x * Complex.exp (L x (z-z₀)) := by
      dsimp only [F]
      rw [map_sub,mul_assoc,← Complex.exp_add]
      congr 2
      ring
    have hM' : ‖F z x‖ ≤ M*Real.exp (-((δ/2)*‖x‖)) := by
      rw [he,norm_mul,Complex.norm_exp]
      calc
        _ ≤ (M*Real.exp (-(δ*‖x‖)))*Real.exp ((δ/2)*‖x‖) :=
          mul_le_mul hx (Real.exp_le_exp.mpr hΔ) (Real.exp_pos _).le (by positivity)
        _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; ring
    change ‖F z x • L x‖ ≤ _
    rw [norm_smul]
    refine (mul_le_mul hM' (hN x) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  · apply Eventually.of_forall
    intro x z _
    have h0 : HasFDerivAt (L x) (L x) z := (L x).hasFDerivAt
    have hDiff := h0.cexp.const_smul (f x)
    have he : (f x • fun y : H => Complex.exp (L x y)) =
        (fun y : H => F y x) := by
      funext y
      rw [Pi.smul_apply,smul_eq_mul]
    rw [he] at hDiff
    simpa only [F,F',smul_eq_mul,smul_smul] using hDiff

#print axioms tube_inverse_holomorphic_at

#print axioms integrable_norm_pow_exp_neg_mul_norm
end OSWGaussianTube


noncomputable section
open Set
open scoped RealInnerProductSpace

namespace OSWGaussianTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A uniform angular margin in the convexified domain supplies a seed
slice whose Fourier phase decays in each prescribed frequency direction. -/
theorem select_decay_slice {B : Set E} {y : E} {δ : ℝ} (hδ : 0 < δ)
    (hB : Metric.ball y (2*δ) ⊆ convexHull ℝ B) (q : E) :
    ∃ v ∈ B, (inner ℝ q v)-(inner ℝ q y) ≤ -δ*‖q‖ := by
  let v₀ := y-(δ/‖q‖) • q
  have hr (h : ‖q‖ ≠ 0) : (δ/‖q‖)*‖q‖^2 = δ*‖q‖ := by field_simp
  have hn : ‖(δ/‖q‖) • q‖ ≤ δ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    by_cases h : ‖q‖ = 0
    · simp [h,hδ.le]
    · rw [div_mul_cancel₀ _ h]
  have hv₀ : v₀ ∈ convexHull ℝ B := hB <| Metric.mem_ball.2 (by
    rw [dist_eq_norm,show v₀-y = -((δ/‖q‖) • q) by dsimp [v₀]; abel,norm_neg]
    exact hn.trans_lt (by linarith))
  have hv : (inner ℝ q v₀) = (inner ℝ q y) - δ*‖q‖ := by
    dsimp only [v₀]
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    by_cases h : ‖q‖ = 0
    · simp [h]
    · rw [hr h]
  by_contra! hnone
  let L : E →L[ℝ] ℝ := innerSL ℝ q
  let S : Set E := { v | (inner ℝ q y) - δ*‖q‖ < L v }
  have hconv : Convex ℝ S := convex_halfSpace_gt L.isLinear _
  have hSub : B ⊆ S := by
    intro v hv
    have ht := hnone v hv
    change (inner ℝ q y) - δ*‖q‖ < (inner ℝ q v)
    linarith
  have hh := convexHull_min hSub hconv hv₀
  change (inner ℝ q y) - δ*‖q‖ < (inner ℝ q v₀) at hh
  rw [hv] at hh
  exact (lt_irrefl _ hh)

/-- One common regularized Fourier transform on all seed slices has
an actual exponentially decaying inverse kernel at every interior angle. -/
theorem frequency_decay_in_convex_tube {B : Set E} {y : E} {δ M : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hB : Metric.ball y (2*δ) ⊆ convexHull ℝ B)
    (f : E → ℂ) (hf : ∀ q v, v ∈ B → ‖f q‖ ≤ M*Real.exp (inner ℝ q v)) (q : E) :
    ‖f q‖ * Real.exp (-(inner ℝ q y)) ≤ M*Real.exp (-δ*‖q‖) := by
  obtain ⟨v,hv,hq⟩ := select_decay_slice hδ hB q
  calc
    _ ≤ (M*Real.exp (inner ℝ q v)) * Real.exp (-(inner ℝ q y)) :=
      mul_le_mul_of_nonneg_right (hf q v hv) (Real.exp_pos _).le
    _ = M*Real.exp ((inner ℝ q v)-(inner ℝ q y)) := by rw [mul_assoc,← Real.exp_add,sub_eq_add_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) hM

#print axioms select_decay_slice
#print axioms frequency_decay_in_convex_tube
end OSWGaussianTube



noncomputable section
open Set Filter MeasureTheory Complex
open scoped RealInnerProductSpace BigOperators Topology
namespace OSWGaussianTube

abbrev RealLog (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev ComplexLog (d : ℕ) := EuclideanSpace ℂ (Fin d)

def logIm {d : ℕ} (z : ComplexLog d) : RealLog d :=
  WithLp.toLp 2 (fun i => (z i).im)

def FourierPhase {d : ℕ} (q : RealLog d) : ComplexLog d →L[ℂ] ℂ :=
  Complex.I • ∑ i : Fin d,
    (q i : ℂ) • (PiLp.proj 2 (fun _ : Fin d => ℂ) i)

private theorem fourierPhase_apply {d : ℕ} (q : RealLog d) (z : ComplexLog d) :
    FourierPhase q z = Complex.I*∑ i, (q i:ℂ)*z i := by
  simp only [FourierPhase,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    PiLp.proj_apply,smul_eq_mul]

private theorem continuous_fourierPhase {d : ℕ} : Continuous (FourierPhase (d := d)) := by
  let f (q : RealLog d) : ComplexLog d →L[ℂ] ℂ :=
    ∑ i : Fin d, (q i : ℂ) • (PiLp.proj 2 (fun _ : Fin d => ℂ) i : ComplexLog d →L[ℂ] ℂ)
  have hf : Continuous f :=
    continuous_finset_sum _ (fun i _ =>
      (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)).smul continuous_const)
  exact hf.const_smul Complex.I

private theorem fourierPhase_re {d : ℕ} (q : RealLog d) (z : ComplexLog d) :
    (FourierPhase q z).re = -(inner ℝ q (logIm z)) := by
  rw [fourierPhase_apply,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub]
  rw [PiLp.inner_apply]
  congr 1
  rw [Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,add_zero,
    logIm]
  rw [RCLike.inner_apply]
  simp [mul_comm]

private theorem fourierPhase_norm {d : ℕ} (q : RealLog d) :
    ‖FourierPhase q‖ ≤ (d:ℝ)*‖q‖ := by
  rw [FourierPhase,norm_smul,Complex.norm_I,one_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin d, ‖q‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,Complex.norm_real]
      have hp : ‖(PiLp.proj 2 (fun _ : Fin d => ℂ) i : ComplexLog d →L[ℂ] ℂ)‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro z
        simpa only [PiLp.proj_apply,one_mul] using PiLp.norm_apply_le z i
      exact (mul_le_mul (PiLp.norm_apply_le q i) hp (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    _ = _ := by simp

/-- The genuinely common regularized Fourier transform of a log seed
family gives a holomorphic inverse on the interior of the convexified
angular tube, by a strict margin at each point. -/
theorem log_tube_inverse_is_holomorphic {d : ℕ} (B : Set (RealLog d))
    (f : RealLog d → ℂ) (hf : AEStronglyMeasurable f volume) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ q v, v ∈ B → ‖f q‖ ≤ M*Real.exp (inner ℝ q v))
    (z : ComplexLog d) (hz : logIm z ∈ interior (convexHull ℝ B)) :
    DifferentiableAt ℂ (fun w : ComplexLog d => ∫ q : RealLog d, f q*Complex.exp (FourierPhase q w)) z := by
  have hN : convexHull ℝ B ∈ 𝓝 (logIm z) := mem_interior_iff_mem_nhds.mp hz
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hN
  have hR' : Metric.ball (logIm z) (2*(r/2)) ⊆ convexHull ℝ B := by
    have he : 2*(r/2)=r := by ring
    simpa only [he] using hR
  refine tube_inverse_holomorphic_at volume FourierPhase continuous_fourierPhase f hf z
    (show 0 < r/2 by positivity) hM (Nat.cast_nonneg d) fourierPhase_norm ?_
  apply Eventually.of_forall
  intro q
  rw [norm_mul,Complex.norm_exp,fourierPhase_re]
  simpa only [neg_mul] using frequency_decay_in_convex_tube (show 0 < r/2 by positivity) hM hR' f hB q

#print axioms log_tube_inverse_is_holomorphic
end OSWGaussianTube


open Set Filter MeasureTheory
open scoped RealInnerProductSpace FourierTransform Topology
namespace OSWGaussianTube

section RealSeed
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def rayHull (B : Set E) : Set E := insert 0 {y | ∃ v ∈ B, ∃ t ∈ Icc (0 : ℝ) 1, y = t • v}

private theorem rayHull_has_ray {B : Set E} {v : E} (hv : v ∈ B) :
    v ∈ rayHull B := Or.inr ⟨v,hv,1,⟨zero_le_one,le_rfl⟩,by simp⟩

private theorem rayHull_seg {B : Set E} {v : E} (hv : v ∈ B) (hV : 0 < ‖v‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) ‖v‖) :
    t • (‖v‖⁻¹ • v) ∈ rayHull B := by
  refine Or.inr ⟨v,hv,t/‖v‖,⟨div_nonneg ht.1 hV.le,(div_le_one hV).2 ht.2⟩,?_⟩
  rw [smul_smul,div_eq_mul_inv]

private theorem integrable_euclideanGaussian : Integrable (fun x : E => Real.exp (-‖x‖^2)) := by
  have h := (integrable_norm_pow_exp_neg_mul_norm (volume : Measure E) (δ := 1) zero_lt_one 0).const_mul
    (Real.exp 1)
  refine h.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [pow_zero,one_mul,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖x‖-(1:ℝ)/2)])

private def carrierSlice (F : E → E → ℂ) (q x y : E) : ℂ :=
  gaussianFourierCarrier F 1 0 ((2*Real.pi) • q) x y

private theorem carrierSlice_norm (F : E → E → ℂ) (q x y : E) :
    ‖carrierSlice F q x y‖ =
      ‖F x y‖ * Real.exp (-‖x‖^2 + ‖y‖^2 + (2*Real.pi)*(inner ℝ q y)) := by
  simp only [carrierSlice,gaussianFourierCarrier_norm,sub_zero,one_mul,real_inner_smul_left]

private theorem carrierSlice_integrable {F : E → E → ℂ} (q y : E)
    (hC : Continuous fun x => F x y) {M : ℝ} (hB : ∀ x, ‖F x y‖ ≤ M) :
    Integrable (fun x => carrierSlice F q x y) := by
  let C := M*Real.exp (‖y‖^2+(2*Real.pi)*(inner ℝ q y))
  have hC' : Continuous (fun x => carrierSlice F q x y) := by
    simp only [carrierSlice,gaussianFourierCarrier,gaussianRegularization,gaussianQuadratic]
    fun_prop
  apply (integrable_euclideanGaussian.const_mul C).mono' hC'.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [carrierSlice_norm,show -‖x‖^2+‖y‖^2+(2*Real.pi)*(inner ℝ q y) =
    (‖y‖^2+(2*Real.pi)*(inner ℝ q y))+(-‖x‖^2) by ring,Real.exp_add]
  apply (mul_le_mul_of_nonneg_right (hB x) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans_eq
  dsimp [C]
  ring

private def realRegSeed (F : E → E → ℂ) (x : E) : ℂ :=
  F x 0 * Complex.exp ((-‖x‖^2 : ℝ) : ℂ)

private theorem fourier_realRegSeed (F : E → E → ℂ) (q : E) :
    𝓕 (realRegSeed F) q = ∫ x, carrierSlice F q x 0 := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [realRegSeed,carrierSlice,gaussianFourierCarrier,gaussianRegularization,
    gaussianQuadratic,sub_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    inner_zero_right,mul_zero,add_zero,sub_zero,neg_one_mul,real_inner_smul_left,smul_eq_mul,
    Complex.ofReal_neg, Complex.ofReal_mul]
  rw [real_inner_comm q x]
  simp
  ring

private theorem carrier_pairDecay {F : E → E → ℂ} {B : Set E} {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ v ∈ rayHull B, ∀ x, ‖F x v‖ ≤ M)
    (q : E) {v : E} (hv : v ∈ B) (hV : 0 < ‖v‖)
    (p : E) :
    ∃ A ≥ 0, ∀ t s : ℝ, s ∈ Icc (0:ℝ) ‖v‖ →
      ‖carrierSlice F q (p+t • (‖v‖⁻¹ • v)) (s • (‖v‖⁻¹ • v))‖ ≤
        A*Real.exp (-(1/2:ℝ)*t^2) := by
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [show u=‖v‖⁻¹ • v from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hV.le),
      inv_mul_cancel₀ hV.ne']
  let A := M*Real.exp (‖p‖^2+‖v‖^2+(2*Real.pi)*‖q‖*‖v‖)
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro t s hs
  change ‖carrierSlice F q (p+t • u) (s • u)‖ ≤ _
  have hT : |t| ≤ ‖p+t•u‖+‖p‖ := by
    have hN := norm_sub_le (p+t•u) p
    rw [show p+t•u-p=t•u by abel,norm_smul,hu,mul_one,Real.norm_eq_abs] at hN
    exact hN
  have hSq : -(‖p+t•u‖^2) ≤ ‖p‖^2-(1/2:ℝ)*t^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg t) hT 2
    rw [sq_abs] at h
    nlinarith [sq_nonneg (‖p+t•u‖-‖p‖)]
  have hS : ‖s•u‖ ≤ ‖v‖ := by rw [norm_smul,hu,mul_one,Real.norm_of_nonneg hs.1]; exact hs.2
  have hSn : ‖s•u‖^2 ≤ ‖v‖^2 := pow_le_pow_left₀ (norm_nonneg _) hS _
  have hi : (inner ℝ q (s•u)) ≤ ‖q‖*‖v‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hS (norm_nonneg _))
  rw [carrierSlice_norm]
  calc
    _ ≤ M*Real.exp (-‖p+t•u‖^2+‖s•u‖^2+(2*Real.pi)*(inner ℝ q (s•u))) :=
      mul_le_mul_of_nonneg_right (hBound _ (rayHull_seg hv hV hs) _) (Real.exp_pos _).le
    _ ≤ M*Real.exp (‖p‖^2+‖v‖^2+(2*Real.pi)*‖q‖*‖v‖+(-(1/2:ℝ)*t^2)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
      linarith [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2*Real.pi)]
    _ = _ := by dsimp [A]; rw [Real.exp_add,← mul_assoc]

/-- One transform, constructed on the real slice with Mathlib's actual
Fourier normalization. Each seed ray supplies its exponential estimate
for this same transform, not a ray-dependent transform. -/
theorem normalized_seed_explicit_fourier_decay (B : Set E) (F : E → E → ℂ)
    {M R : ℝ} (hM : 0 ≤ M) (hRad : ∀ v ∈ B, ‖v‖ ≤ R)
    (hCont : ∀ y ∈ rayHull B, Continuous (fun x => F x y))
    (hF : ∀ y ∈ rayHull B, ∀ x, ‖F x y‖ ≤ M)
    (hHol : ∀ v ∈ B, 0 < ‖v‖ → ∀ p : E, DifferentiableOn ℂ
      (fun z : ℂ => F (p+z.re • (‖v‖⁻¹ • v)) (z.im • (‖v‖⁻¹ • v)))
      {z | z.im ∈ Icc (0:ℝ) ‖v‖}) :
    ∀ q v, v ∈ B →
      ‖𝓕 (realRegSeed F) q‖ ≤
        ((M*Real.exp (R^2))*(∫ x : E, Real.exp (-‖x‖^2)))*Real.exp ((2*Real.pi)*(inner ℝ q v)) := by
  let J : ℝ := ∫ x : E, Real.exp (-‖x‖^2)
  let D := (M*Real.exp (R^2))*J
  intro q v hv
  have h0 : (0:E) ∈ rayHull B := Or.inl rfl
  have hv' := rayHull_has_ray hv
  have hI₀ := carrierSlice_integrable q (0:E) (hCont _ h0) (hF _ h0)
  have hI₁ := carrierSlice_integrable q v (hCont _ hv') (hF _ hv')
  have hEq : (∫ x, carrierSlice F q x (0:E)) = ∫ x, carrierSlice F q x v := by
    by_cases hV : v = 0
    · simp [hV]
    · have hVp : 0 < ‖v‖ := norm_pos_iff.mpr hV
      let u := ‖v‖⁻¹ • v
      have hu : ‖u‖ = 1 := by
        rw [show u=‖v‖⁻¹ • v from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hVp.le),
          inv_mul_cancel₀ hVp.ne']
      have huv : ‖v‖ • u = v := by
        dsimp only [u]
        rw [smul_smul,mul_inv_cancel₀ hVp.ne',one_smul]
      have haux : Integrable (fun x => carrierSlice F q x (‖v‖ • u)) := by rw [huv]; exact hI₁
      have h := OSWGaussianFubini.multidimensional_gaussian_shift (carrierSlice F q) u hu
        hVp.le (show 0 < (1/2:ℝ) by norm_num) hI₀ haux
        (fun p => gaussianFourierCarrier_hol_line F 1 0 (p:E) ((2*Real.pi) • q) u hu
          (hHol v hv hVp (p:E)))
        (fun p => carrier_pairDecay hM hF q hv hVp (p:E))
      simpa only [huv] using h
  rw [fourier_realRegSeed,hEq]
  refine (norm_integral_le_integral_norm _).trans ?_
  let C := D*Real.exp ((2*Real.pi)*(inner ℝ q v))
  let K := M*Real.exp (R^2+(2*Real.pi)*(inner ℝ q v))
  have he : C = K*J := by dsimp [C,D,K]; rw [Real.exp_add]; ring
  change _ ≤ C
  rw [he,← integral_const_mul]
  apply integral_mono hI₁.norm (integrable_euclideanGaussian.const_mul K)
  intro x
  change ‖carrierSlice F q x v‖ ≤ K*Real.exp (-‖x‖^2)
  rw [carrierSlice_norm]
  calc
    _ ≤ M*Real.exp (-‖x‖^2+‖v‖^2+(2*Real.pi)*(inner ℝ q v)) :=
      mul_le_mul_of_nonneg_right (hF _ hv' _) (Real.exp_pos _).le
    _ ≤ M*Real.exp ((R^2+(2*Real.pi)*(inner ℝ q v))+(-‖x‖^2)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
      have hs := pow_le_pow_left₀ (norm_nonneg v) (hRad v hv) 2
      linarith
    _ = _ := by dsimp [K]; rw [Real.exp_add,← mul_assoc]

theorem bounded_real_seed_fourier_decay (B : Set E) (F : E → E → ℂ)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hRad : ∀ v ∈ B, ‖v‖ ≤ R)
    (hCont : ∀ y ∈ rayHull B, Continuous (fun x => F x y))
    (hF : ∀ y ∈ rayHull B, ∀ x, ‖F x y‖ ≤ M)
    (hHol : ∀ v ∈ B, 0 < ‖v‖ → ∀ p : E, DifferentiableOn ℂ
      (fun z : ℂ => F (p+z.re • (‖v‖⁻¹ • v)) (z.im • (‖v‖⁻¹ • v)))
      {z | z.im ∈ Icc (0:ℝ) ‖v‖}) :
    ∃ D ≥ 0, ∀ q v, v ∈ B →
      ‖𝓕 (realRegSeed F) q‖ ≤ D*Real.exp ((2*Real.pi)*(inner ℝ q v)) := by
  let J : ℝ := ∫ x : E, Real.exp (-‖x‖^2)
  let D := (M*Real.exp (R^2))*J
  have hJ : 0 ≤ J := integral_nonneg fun _ => (Real.exp_pos _).le
  exact ⟨D,mul_nonneg (mul_nonneg hM (Real.exp_pos _).le) hJ,
    normalized_seed_explicit_fourier_decay B F hM hRad hCont hF hHol⟩

end RealSeed
#print axioms bounded_real_seed_fourier_decay
end OSWGaussianTube


open Set Filter MeasureTheory Complex
open scoped RealInnerProductSpace BigOperators FourierTransform Topology
namespace OSWGaussianTube

def ofRealLog {d : ℕ} (x : RealLog d) : ComplexLog d :=
  WithLp.toLp 2 (fun i => (x i : ℂ))

private def scaledFourierPhase {d : ℕ} (q : RealLog d) : ComplexLog d →L[ℂ] ℂ :=
  ((2*Real.pi : ℝ):ℂ) • FourierPhase q

private theorem scaledFourierPhase_re {d : ℕ} (q : RealLog d) (z : ComplexLog d) :
    (scaledFourierPhase q z).re = -(2*Real.pi)*(inner ℝ q (logIm z)) := by
  rw [scaledFourierPhase,ContinuousLinearMap.smul_apply,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,fourierPhase_re,mul_neg,neg_mul]

private theorem scaledFourierPhase_norm {d : ℕ} (q : RealLog d) :
    ‖scaledFourierPhase q‖ ≤ (2*Real.pi*(d:ℝ))*‖q‖ := by
  have hπ : 0 ≤ 2*Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
  rw [scaledFourierPhase,norm_smul,Complex.norm_real,Real.norm_of_nonneg hπ]
  exact (mul_le_mul_of_nonneg_left (fourierPhase_norm q) hπ).trans_eq (mul_assoc _ _ _).symm

private theorem log_frequency_margin {d : ℕ} (B : Set (RealLog d)) (f : RealLog d → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ q v, v ∈ B → ‖f q‖ ≤ M*Real.exp ((2*Real.pi)*inner ℝ q v))
    {y : RealLog d} (hy : y ∈ interior (convexHull ℝ B)) :
    ∃ δ > 0, ∀ q, ‖f q‖ * Real.exp (-(2*Real.pi)*inner ℝ q y) ≤
      M*Real.exp (-(δ*‖q‖)) := by
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have hR : Metric.ball y (2*(r/2)) ⊆ convexHull ℝ B := by
    rw [show 2*(r/2)=r by ring]
    exact hrB
  refine ⟨2*Real.pi*(r/2),by positivity,?_⟩
  intro q
  obtain ⟨v,hv,hq⟩ := select_decay_slice (show 0 < r/2 by positivity) hR q
  calc
    _ ≤ (M*Real.exp ((2*Real.pi)*inner ℝ q v))*Real.exp (-(2*Real.pi)*inner ℝ q y) :=
      mul_le_mul_of_nonneg_right (hB q v hv) (Real.exp_pos _).le
    _ = M*Real.exp ((2*Real.pi)*(inner ℝ q v-inner ℝ q y)) := by
      rw [mul_assoc,← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
      have h := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2*Real.pi)
      convert h using 1 <;> ring

private theorem scaled_inverse_holomorphic {d : ℕ} (B : Set (RealLog d))
    (f : RealLog d → ℂ) (hf : AEStronglyMeasurable f volume) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ q v, v ∈ B → ‖f q‖ ≤ M*Real.exp ((2*Real.pi)*inner ℝ q v))
    (z : ComplexLog d) (hz : logIm z ∈ interior (convexHull ℝ B)) :
    DifferentiableAt ℂ (fun w : ComplexLog d => ∫ q : RealLog d,
      f q*Complex.exp (scaledFourierPhase q w)) z := by
  have hC : Continuous (scaledFourierPhase (d := d)) := by
    change Continuous (fun q : RealLog d => ((2*Real.pi : ℝ):ℂ) • FourierPhase q)
    exact continuous_fourierPhase.const_smul ((2*Real.pi : ℝ):ℂ)
  obtain ⟨δ,hδ,hδB⟩ := log_frequency_margin B f hM hB hz
  apply tube_inverse_holomorphic_at volume scaledFourierPhase hC f hf z hδ hM
    (show 0 ≤ 2*Real.pi*(d:ℝ) by positivity) scaledFourierPhase_norm
  apply Eventually.of_forall
  intro q
  rw [norm_mul,Complex.norm_exp,scaledFourierPhase_re]
  exact hδB q

private theorem scaled_inverse_real {d : ℕ} (f : RealLog d → ℂ) (x : RealLog d) :
    (∫ q : RealLog d, f q*Complex.exp (scaledFourierPhase q (ofRealLog x))) = 𝓕⁻ f x := by
  rw [Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [] with q
  simp only [smul_eq_mul]
  rw [mul_comm (f q)]
  congr 1
  have h : (∑ i : Fin d, (q i:ℂ)*((ofRealLog x) i)) = ((inner ℝ q x:ℝ):ℂ) := by
    rw [PiLp.inner_apply,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (q i:ℂ)*(x i:ℂ) = ((inner ℝ (q i) (x i):ℝ):ℂ)
    rw [RCLike.inner_apply]
    simp [mul_comm]
  rw [scaledFourierPhase,ContinuousLinearMap.smul_apply,smul_eq_mul,fourierPhase_apply,h]
  push_cast
  ring

private def complexGaussianInverse {d : ℕ} (z : ComplexLog d) : ℂ :=
  Complex.exp (∑ i, (z i)^2)

private theorem complexGaussianInverse_real {d : ℕ} (x : RealLog d) :
    complexGaussianInverse (ofRealLog x) = Complex.exp ((‖x‖^2 : ℝ):ℂ) := by
  unfold complexGaussianInverse
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (x i:ℂ)^2 = (((x i)^2 : ℝ):ℂ)
  push_cast
  rfl


end OSWGaussianTube

noncomputable section
open Set Filter MeasureTheory Complex
open scoped BigOperators Topology NNReal ENNReal
namespace OSWGaussianTube

section MomentPowerSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

private def frequencyMonomial (n : ℕ) (L : H →L[ℂ] ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => H) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap (fun _ => L)

private theorem continuous_frequencyMonomial (n : ℕ) :
    Continuous (frequencyMonomial (H := H) n) :=
  (ContinuousMultilinearMap.compContinuousLinearMapLRight
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ)).cont.comp
      (continuous_pi (fun _ => continuous_id))

private theorem norm_frequencyMonomial_le (n : ℕ) (L : H →L[ℂ] ℂ) :
    ‖frequencyMonomial n L‖ ≤ ‖L‖^n := by
  simpa only [frequencyMonomial,ContinuousMultilinearMap.norm_mkPiAlgebra,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_mul] using
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ)
      (fun _ : Fin n => L))

private theorem frequencyMonomial_diagonal (n : ℕ) (L : H →L[ℂ] ℂ) (h : H) :
    frequencyMonomial n L (fun _ => h) = (L h)^n := by
  simp only [frequencyMonomial,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- The actual inverse Fourier integral is jointly analytic whenever
there is a genuine exponential margin. Its coefficients are the Bochner
integrals of the full multilinear moments on the complex gap space. -/
theorem tube_inverse_analytic_at (μ : Measure E) [μ.HasTemperateGrowth]
    (L : E → H →L[ℂ] ℂ) (hL : Continuous L) (f : E → ℂ)
    (hf : AEStronglyMeasurable f μ) (z₀ : H)
    {δ M D : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hN : ∀ x, ‖L x‖ ≤ D*‖x‖)
    (hB : ∀ᵐ x ∂μ, ‖f x*Complex.exp (L x z₀)‖ ≤ M*Real.exp (-(δ*‖x‖))) :
    AnalyticAt ℂ (fun z : H => ∫ x, f x*Complex.exp (L x z) ∂μ) z₀ := by
  have h2D : 0 < 2*(D+1) := mul_pos (by norm_num) (by linarith)
  have hr0 : 0 < δ/(2*(D+1)) := div_pos hδ h2D
  let r : ℝ≥0 := ⟨δ/(2*(D+1)),hr0.le⟩
  have hr : 0 < (r:ℝ) := hr0
  have hrD : D*(r:ℝ) ≤ δ/2 := by
    change D*(δ/(2*(D+1))) ≤ δ/2
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2*(D+1))).2
    nlinarith
  let a (x : E) := f x*Complex.exp (L x z₀)
  let g (x : E) := M * Real.exp (-((δ/2)*‖x‖))
  have hg : Integrable g μ := by
    have h := (integrable_norm_pow_exp_neg_mul_norm μ (show 0<δ/2 by positivity) 0).const_mul M
    simpa only [g,pow_zero,one_mul] using h
  have hEva (z : H) : Continuous (fun x : E => L x z) :=
    (ContinuousLinearMap.apply ℂ ℂ z).continuous.comp hL
  have hA : AEStronglyMeasurable a μ :=
    hf.mul (Complex.continuous_exp.comp (hEva z₀)).aestronglyMeasurable
  let J (n : ℕ) (x : E) : ContinuousMultilinearMap ℂ (fun _ : Fin n => H) ℂ :=
    (a x/(n.factorial:ℂ)) • frequencyMonomial n (L x)
  have hJmeas (n : ℕ) : AEStronglyMeasurable (J n) μ := by
    change AEStronglyMeasurable (fun x : E => (a x/(n.factorial:ℂ)) • frequencyMonomial n (L x)) μ
    simp only [div_eq_mul_inv]
    exact (hA.mul aestronglyMeasurable_const).smul
      ((continuous_frequencyMonomial n).comp hL).aestronglyMeasurable
  have hWeighted (n : ℕ) : ∀ᵐ x ∂μ, ‖J n x‖*(r:ℝ)^n ≤ g x := by
    filter_upwards [hB] with x hx
    have hLin : ‖L x‖*(r:ℝ) ≤ (δ/2)*‖x‖ := by
      calc
        _ ≤ (D*‖x‖)*(r:ℝ) := mul_le_mul_of_nonneg_right (hN x) hr.le
        _ = (D*(r:ℝ))*‖x‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hrD (norm_nonneg _)
    have hPow := pow_le_pow_left₀ (mul_nonneg (norm_nonneg (L x)) hr.le) hLin n
    rw [mul_pow] at hPow
    have hExp := Real.pow_div_factorial_le_exp _ (show 0 ≤ (δ/2)*‖x‖ by positivity) n
    have hAq : ‖a x‖ ≤ M*Real.exp (-(δ*‖x‖)) := hx
    change ‖(a x/(n.factorial:ℂ)) • frequencyMonomial n (L x)‖*(r:ℝ)^n ≤ g x
    rw [norm_smul,norm_div,Complex.norm_natCast,mul_assoc]
    calc
      _ ≤ (‖a x‖/(n.factorial:ℝ))*(‖L x‖^n*(r:ℝ)^n) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_frequencyMonomial_le n (L x)) (pow_nonneg hr.le _))
          (by positivity)
      _ ≤ (‖a x‖/(n.factorial:ℝ))*(((δ/2)*‖x‖)^n) :=
        mul_le_mul_of_nonneg_left hPow (by positivity)
      _ = ‖a x‖*(((δ/2)*‖x‖)^n/(n.factorial:ℝ)) := by ring
      _ ≤ ‖a x‖*Real.exp ((δ/2)*‖x‖) := mul_le_mul_of_nonneg_left hExp (norm_nonneg _)
      _ ≤ (M*Real.exp (-(δ*‖x‖)))*Real.exp ((δ/2)*‖x‖) :=
        mul_le_mul_of_nonneg_right hAq (Real.exp_pos _).le
      _ = g x := by
        rw [mul_assoc,← Real.exp_add]
        congr 2
        ring
  have hJint (n : ℕ) : Integrable (J n) μ := by
    refine (hg.div_const ((r:ℝ)^n)).mono' (hJmeas n) ?_
    filter_upwards [hWeighted n] with q hq
    exact (le_div_iff₀ (pow_pos hr _)).2 hq
  let p : FormalMultilinearSeries ℂ H ℂ := fun n => ∫ x, J n x ∂μ
  let A₀ : ℝ := ∫ x, g x ∂μ
  have hRadius : (r : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound A₀
    intro n
    calc
      _ ≤ (∫ x, ‖J n x‖ ∂μ)*(r:ℝ)^n :=
        mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (pow_nonneg hr.le _)
      _ = ∫ x, ‖J n x‖*(r:ℝ)^n ∂μ := (integral_mul_const _ _).symm
      _ ≤ A₀ := integral_mono_ae ((hJint n).norm.mul_const _) hg (hWeighted n)
  refine ⟨p, (r:ℝ≥0∞),⟨hRadius,ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hr),?_⟩⟩
  intro h hh
  have hh' : ‖h‖ < (r:ℝ) := by
    simpa only [Metric.eball_coe,Metric.mem_ball,dist_zero_right] using hh
  let s := ‖h‖/(r:ℝ)
  have hs₀ : 0 ≤ s := div_nonneg (norm_nonneg _) hr.le
  have hs₁ : s < 1 := (div_lt_one hr).2 hh'
  let T (n : ℕ) (x : E) : ℂ := J n x (fun _ => h)
  have hTval (n : ℕ) (x : E) :
      T n x = a x*((L x h)^n/(n.factorial:ℂ)) := by
    simp only [T,J,ContinuousMultilinearMap.smul_apply,frequencyMonomial_diagonal,smul_eq_mul]
    ring
  have hTint (n : ℕ) : Integrable (T n) μ := by
    exact (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => H) ℂ (fun _ => h)).integrable_comp
      (hJint n)
  have hScale (n : ℕ) : (r:ℝ)^n*s^n = ‖h‖^n := by
    rw [← mul_pow]
    have he : (r:ℝ)*s = ‖h‖ := by dsimp [s]; field_simp [hr.ne']
    rw [he]
  have hTBound (n : ℕ) : ∀ᵐ x ∂μ, ‖T n x‖ ≤ g x*s^n := by
    filter_upwards [hWeighted n] with q hq
    calc
      _ ≤ ‖J n q‖ * ‖h‖^n := by
        simpa only [T,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
          ((J n q).le_opNorm (fun _ => h))
      _ = (‖J n q‖*(r:ℝ)^n)*s^n := by rw [mul_assoc,hScale]
      _ ≤ _ := mul_le_mul_of_nonneg_right hq (pow_nonneg hs₀ _)
  have hTsum : Summable (fun n => ∫ x, ‖T n x‖ ∂μ) := by
    apply ((summable_geometric_of_lt_one hs₀ hs₁).mul_left A₀).of_norm_bounded
    intro n
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ ≤ ∫ x, g x*s^n ∂μ := integral_mono_ae (hTint n).norm (hg.mul_const _) (hTBound n)
      _ = A₀*s^n := integral_mul_const _ _
  have hTerm (n : ℕ) : (p n fun _ => h) = ∫ x, T n x ∂μ :=
    ContinuousMultilinearMap.integral_apply (hJint n) _
  have hSumz (x : E) :
      HasSum (fun n => T n x) (f x*Complex.exp (L x (z₀+h))) := by
    simp only [hTval]
    rw [map_add,Complex.exp_add,← mul_assoc]
    apply HasSum.mul_left
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hS := hasSum_integral_of_summable_integral_norm hTint hTsum
  have heq : (∫ x, ∑' n, T n x ∂μ) = ∫ x, f x*Complex.exp (L x (z₀+h)) ∂μ := by
    exact integral_congr_ae (Eventually.of_forall fun x => (hSumz x).tsum_eq)
  rw [heq] at hS
  have heqTerm : (fun n : ℕ => ∫ x, T n x ∂μ) =
      (fun n : ℕ => p n (fun _ : Fin n => h)) := by
    funext n
    exact (hTerm n).symm
  rw [heqTerm] at hS
  exact hS

end MomentPowerSeries

/-- Actual all-angle Fourier inverse admits a joint complex power series,
with the strict margin obtained from the same seed angular hull. -/
theorem scaled_inverse_analytic_at {d : ℕ} (B : Set (RealLog d))
    (f : RealLog d → ℂ) (hf : AEStronglyMeasurable f volume) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ q v, v ∈ B → ‖f q‖ ≤ M*Real.exp ((2*Real.pi)*inner ℝ q v))
    (z : ComplexLog d) (hz : logIm z ∈ interior (convexHull ℝ B)) :
    AnalyticAt ℂ (fun w : ComplexLog d => ∫ q : RealLog d,
      f q*Complex.exp (scaledFourierPhase q w)) z := by
  have hC : Continuous (scaledFourierPhase (d := d)) := by
    change Continuous (fun q : RealLog d => ((2*Real.pi : ℝ):ℂ) • FourierPhase q)
    exact continuous_fourierPhase.const_smul ((2*Real.pi : ℝ):ℂ)
  obtain ⟨δ,hδ,hδB⟩ := log_frequency_margin B f hM hB hz
  apply tube_inverse_analytic_at volume scaledFourierPhase hC f hf z hδ hM
    (show 0 ≤ 2*Real.pi*(d:ℝ) by positivity) scaledFourierPhase_norm
  apply Eventually.of_forall
  intro q
  rw [norm_mul,Complex.norm_exp,scaledFourierPhase_re]
  exact hδB q

#print axioms tube_inverse_analytic_at
#print axioms scaled_inverse_analytic_at
end OSWGaussianTube


namespace OSWGaussianTube

private theorem complexGaussianInverse_analytic {d : ℕ} (z : ComplexLog d) :
    AnalyticAt ℂ complexGaussianInverse z := by
  classical
  let M (i : Fin d) := (PiLp.proj 2 (fun _ : Fin d => ℂ) i : ComplexLog d →L[ℂ] ℂ)
  have hP (i : Fin d) : AnalyticAt ℂ (fun w : ComplexLog d => (M i w)^2) z :=
    ((M i).analyticAt z).pow 2
  have hS (s : Finset (Fin d)) : AnalyticAt ℂ (fun w : ComplexLog d => ∑ i ∈ s, (M i w)^2) z := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (analyticAt_const : AnalyticAt ℂ (fun _ : ComplexLog d => (0:ℂ)) z)
    | @insert i s hi ih =>
      convert (hP i).add ih using 1
      funext w
      simp [Finset.sum_insert hi]
  exact (hS Finset.univ).cexp


/-- Fourier-Laplace extension of the bounded normalized physical seed
to the interior of the common log convex hull.  The real trace is the
original seed by the actual Euclidean Fourier inversion theorem. -/
theorem bounded_log_seed_analytic_extension {d : ℕ} (B : Set (RealLog d))
    (hOrigin : (0:RealLog d) ∈ interior (convexHull ℝ B))
    (F : RealLog d → RealLog d → ℂ)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hRad : ∀ v ∈ B, ‖v‖ ≤ R)
    (hCont : ∀ y ∈ rayHull B, Continuous (fun x => F x y))
    (hF : ∀ y ∈ rayHull B, ∀ x, ‖F x y‖ ≤ M)
    (hHol : ∀ v ∈ B, 0 < ‖v‖ → ∀ p : RealLog d, DifferentiableOn ℂ
      (fun z : ℂ => F (p+z.re • (‖v‖⁻¹ • v)) (z.im • (‖v‖⁻¹ • v)))
      {z | z.im ∈ Icc (0:ℝ) ‖v‖}) :
    ∃ G : ComplexLog d → ℂ,
      AnalyticOnNhd ℂ G {z | logIm z ∈ interior (convexHull ℝ B)} ∧
      ∀ x : RealLog d, G (ofRealLog x) = F x 0 := by
  obtain ⟨D,hD,hDec⟩ := bounded_real_seed_fourier_decay B F hM hR hRad hCont hF hHol
  let g := realRegSeed F
  let f := 𝓕 g
  let P (z : ComplexLog d) := ∫ q : RealLog d, f q*Complex.exp (scaledFourierPhase q z)
  have h0 : (0:RealLog d) ∈ rayHull B := Or.inl rfl
  have hG : Continuous g := by
    change Continuous (fun x : RealLog d => F x 0 * Complex.exp ((-‖x‖^2 : ℝ):ℂ))
    exact (hCont _ h0).mul (by fun_prop)
  have hg : Integrable g := by
    apply (integrable_euclideanGaussian.const_mul M).mono' hG.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    change ‖F x 0 * Complex.exp ((-‖x‖^2 : ℝ):ℂ)‖ ≤ M*Real.exp (-‖x‖^2)
    rw [norm_mul,Complex.norm_exp,Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_right (hF _ h0 x) (Real.exp_pos _).le
  have hfc : Continuous f := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  have hfmeas := hfc.aestronglyMeasurable (μ := (volume : Measure (RealLog d)))
  have hf : Integrable f := by
    obtain ⟨δ,hδ,h⟩ := log_frequency_margin B f hD hDec hOrigin
    apply ((integrable_norm_pow_exp_neg_mul_norm volume hδ 0).const_mul D).mono' hfmeas
    apply Eventually.of_forall
    intro q
    simpa using h q
  refine ⟨fun z => P z * complexGaussianInverse z, ?_, ?_⟩
  · intro z hz
    exact (scaled_inverse_analytic_at B f hfmeas hD hDec z hz).mul (complexGaussianInverse_analytic z)
  · intro x
    change P (ofRealLog x)*complexGaussianInverse (ofRealLog x) = F x 0
    rw [show P (ofRealLog x) = 𝓕⁻ f x from scaled_inverse_real f x,
      show 𝓕⁻ f x = g x from hg.fourierInv_fourier_eq hf hG.continuousAt,
      complexGaussianInverse_real]
    unfold g realRegSeed
    rw [mul_assoc,← Complex.exp_add,← Complex.ofReal_add,neg_add_cancel,Complex.ofReal_zero,
      Complex.exp_zero,mul_one]

#print axioms bounded_log_seed_analytic_extension
end OSWGaussianTube


open Set Filter MeasureTheory Complex
open scoped BigOperators RealInnerProductSpace FourierTransform Topology
namespace OSWGaussianTube

def logTube {d : ℕ} (B : Set (RealLog d)) : Set (ComplexLog d) :=
  {z | logIm z ∈ interior (convexHull ℝ B)}

private theorem logIm_continuous {d : ℕ} : Continuous (logIm (d := d)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp <| continuous_pi fun i =>
    Complex.continuous_im.comp (PiLp.continuous_apply 2 (fun _ : Fin d => ℂ) i)

private theorem logTube_open {d : ℕ} (B : Set (RealLog d)) : IsOpen (logTube B) :=
  isOpen_interior.preimage logIm_continuous

private theorem logIm_ofRealLog {d : ℕ} (x : RealLog d) :
    logIm (ofRealLog x) = 0 := by
  ext i
  change ((x i : ℝ):ℂ).im = 0
  exact Complex.ofReal_im _

private def logVertical {d : ℕ} (z : ComplexLog d) (t : ℂ) : ComplexLog d :=
  ofRealLog (WithLp.toLp 2 (fun i => (z i).re))+t • (ofRealLog (logIm z))

private theorem logVertical_analytic {d : ℕ} (z : ComplexLog d) (t : ℂ) :
    AnalyticAt ℂ (logVertical z) t := by
  let D : ℂ →L[ℂ] ComplexLog d := (ContinuousLinearMap.id ℂ ℂ).smulRight (ofRealLog (logIm z))
  exact analyticAt_const.add (D.analyticAt t)

private theorem logVertical_im {d : ℕ} (z : ComplexLog d) (t : ℂ) :
    logIm (logVertical z t) = t.im • logIm z := by
  ext i
  change (((z i).re:ℂ)+t*((z i).im:ℂ)).im = t.im*(z i).im
  simp [Complex.mul_im,mul_comm]

private theorem logVertical_real {d : ℕ} (z : ComplexLog d) (t : ℝ) :
    logVertical z (t:ℂ) =
      ofRealLog (WithLp.toLp 2 (fun i => (z i).re+t*(z i).im)) := by
  ext i
  change (z i).re+t*((z i).im:ℂ) = (((z i).re+t*(z i).im : ℝ):ℂ)
  push_cast
  rfl

private theorem logVertical_at_I {d : ℕ} (z : ComplexLog d) :
    logVertical z I = z := by
  ext i
  change (z i).re+I*((z i).im:ℂ) = z i
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

/-- Uniqueness on the actual Euclidean log tube, using one vertical
complex line so inactive real coordinate directions are not mistaken
for a complex open patch. -/
theorem logTube_eqOn_of_real {d : ℕ} (B : Set (RealLog d))
    (h0 : (0:RealLog d) ∈ interior (convexHull ℝ B)) {f g : ComplexLog d → ℂ}
    (hf : DifferentiableOn ℂ f (logTube B)) (hg : DifferentiableOn ℂ g (logTube B))
    (he : ∀ x : RealLog d, f (ofRealLog x) = g (ofRealLog x)) :
    EqOn f g (logTube B) := by
  intro z hz
  let p := logVertical z
  let V := p ⁻¹' logTube B
  have hV : IsOpen V := (logTube_open B).preimage
    (continuous_iff_continuousAt.mpr fun t => (logVertical_analytic z t).continuousAt)
  have hcv : Convex ℝ V := by
    intro a ha b hb c e hc he' hs
    change logIm (p (c • a+e • b)) ∈ interior (convexHull ℝ B)
    change logIm (p a) ∈ interior (convexHull ℝ B) at ha
    change logIm (p b) ∈ interior (convexHull ℝ B) at hb
    rw [logVertical_im] at ha hb ⊢
    have h : (c • a+e • b).im • logIm z = c • (a.im • logIm z)+e • (b.im • logIm z) := by
      simp only [Complex.add_im,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,add_zero,add_smul,smul_smul]
    rw [h]
    exact (convex_convexHull ℝ B).interior ha hb hc he' hs
  have hp0 : (0:ℂ) ∈ V := by
    change logIm (p 0) ∈ interior (convexHull ℝ B)
    simpa only [p,logVertical_im,Complex.zero_im,zero_smul] using h0
  have hI : I ∈ V := by change logVertical z I ∈ logTube B; rwa [logVertical_at_I]
  have hFa : DifferentiableOn ℂ (f ∘ p) V := by
    intro u hu
    exact (((hf (p u) hu).differentiableAt ((logTube_open B).mem_nhds hu)).comp u
      (logVertical_analytic z u).differentiableAt).differentiableWithinAt
  have hGa : DifferentiableOn ℂ (g ∘ p) V := by
    intro u hu
    exact (((hg (p u) hu).differentiableAt ((logTube_open B).mem_nhds hu)).comp u
      (logVertical_analytic z u).differentiableAt).differentiableWithinAt
  let s (n : ℕ) : ℂ := ((1/((n:ℝ)+1):ℝ):ℂ)
  have hS : Tendsto s atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0))
    change Tendsto (Complex.ofReal ∘ fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 (0:ℂ))
    simpa only [Complex.ofReal_zero] using h
  have hCl : (0:ℂ) ∈ closure ({u | (f ∘ p) u = (g ∘ p) u} \ {0}) := by
    apply mem_closure_of_tendsto hS
    filter_upwards [] with n
    refine ⟨?_,?_⟩
    · change f (p (s n)) = g (p (s n))
      rw [show p (s n) = ofRealLog
        (WithLp.toLp 2 (fun i => (z i).re+(1/((n:ℝ)+1))*(z i).im)) from logVertical_real z _]
      exact he _
    · have hP : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
      simpa only [mem_singleton_iff,s,Complex.ofReal_eq_zero] using hP.ne'
  have hEq := (hFa.analyticOnNhd hV).eqOn_of_preconnected_of_mem_closure
    (hGa.analyticOnNhd hV) hcv.isPreconnected hp0 hCl hI
  simpa only [Function.comp_apply,p,logVertical_at_I] using hEq

/-- Convexification preserves the exact normalized seed bound.  The
reciprocal uses the same original scalar on each cut and the very same
Fourier extension theorem, not an unproved global strip envelope. -/
theorem bounded_log_seed_analytic_extension_with_exact_bound {d : ℕ} (B : Set (RealLog d))
    (hOrigin : (0:RealLog d) ∈ interior (convexHull ℝ B))
    (F : RealLog d → RealLog d → ℂ)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hRad : ∀ v ∈ B, ‖v‖ ≤ R)
    (hCont : ∀ y ∈ rayHull B, Continuous (fun x => F x y))
    (hF : ∀ y ∈ rayHull B, ∀ x, ‖F x y‖ ≤ M)
    (hHol : ∀ v ∈ B, 0 < ‖v‖ → ∀ p : RealLog d, DifferentiableOn ℂ
      (fun z : ℂ => F (p+z.re • (‖v‖⁻¹ • v)) (z.im • (‖v‖⁻¹ • v)))
      {z | z.im ∈ Icc (0:ℝ) ‖v‖}) :
    ∃ G : ComplexLog d → ℂ, AnalyticOnNhd ℂ G (logTube B) ∧
      (∀ x : RealLog d, G (ofRealLog x) = F x 0) ∧ ∀ z ∈ logTube B, ‖G z‖ ≤ M := by
  obtain ⟨G,hG,hGa⟩ := bounded_log_seed_analytic_extension B hOrigin F hM hR hRad hCont hF hHol
  refine ⟨G,hG,hGa,?_⟩
  intro z hz
  by_contra! hNo
  let A := G z
  let J (x y : RealLog d) := (F x y-A)⁻¹
  have hn (x y : RealLog d) (hy : y ∈ rayHull B) : F x y-A ≠ 0 := by
    intro h
    have hd := hF y hy x
    rw [sub_eq_zero.mp h] at hd
    exact (not_lt_of_ge hd hNo)
  have hJc (y : RealLog d) (hy : y ∈ rayHull B) : Continuous (fun x => J x y) :=
    ((hCont y hy).sub continuous_const).inv₀ (fun x => hn x y hy)
  have hJb (y : RealLog d) (hy : y ∈ rayHull B) (x : RealLog d) :
      ‖J x y‖ ≤ (‖A‖-M)⁻¹ := by
    rw [show J x y = (F x y-A)⁻¹ from rfl,norm_inv]
    have hT : ‖A‖ ≤ ‖F x y‖+‖F x y-A‖ := by
      have h := norm_sub_le (F x y) (F x y-A)
      simpa only [sub_sub_cancel] using h
    apply inv_anti₀ (sub_pos.mpr hNo)
    linarith [hF y hy x]
  have hJh (v : RealLog d) (hv : v ∈ B) (hvp : 0 < ‖v‖) (p : RealLog d) :
      DifferentiableOn ℂ (fun u : ℂ => J (p+u.re • (‖v‖⁻¹ • v)) (u.im • (‖v‖⁻¹ • v)))
      {u | u.im ∈ Icc (0:ℝ) ‖v‖} := by
    apply ((hHol v hv hvp p).sub (differentiableOn_const A)).inv
    intro u hu
    exact hn _ _ (rayHull_seg hv hvp hu)
  obtain ⟨Q,hQ,hQa⟩ := bounded_log_seed_analytic_extension B hOrigin J
    (inv_nonneg.mpr (sub_nonneg.mpr hNo.le)) hR hRad hJc hJb hJh
  have he : EqOn (fun w => (G w-A)*Q w) (fun _ => (1:ℂ)) (logTube B) :=
    logTube_eqOn_of_real B hOrigin (((hG.sub analyticOnNhd_const).mul hQ).differentiableOn) (differentiableOn_const (1:ℂ))
    (fun x => by rw [hGa,hQa,show J x 0 = (F x 0-A)⁻¹ from rfl,mul_inv_cancel₀ (hn x 0 (Or.inl rfl))])
  have h := he hz
  simp [A] at h

#print axioms logTube_eqOn_of_real
#print axioms bounded_log_seed_analytic_extension_with_exact_bound
end OSWGaussianTube


noncomputable section
open Set Filter MeasureTheory Complex
open scoped BigOperators Topology
namespace OSWGaussianTube

/-- Use the true coordinate principal logarithm of right-half-plane
physical gaps, with the common Euclidean log-space norm. -/
def physicalLog {d : ℕ} (z : Fin d → ℂ) : ComplexLog d :=
  WithLp.toLp 2 (fun i => Complex.log (z i))

def physicalExp {d : ℕ} (w : ComplexLog d) : Fin d → ℂ :=
  fun i => Complex.exp (w i)

def rightGapChart {d : ℕ} (B : Set (RealLog d)) : Set (Fin d → ℂ) :=
  {z | (∀ i, 0 < (z i).re) ∧ physicalLog z ∈ logTube B}

private theorem physicalLog_analytic {d : ℕ} {z : Fin d → ℂ}
    (hz : ∀ i, 0 < (z i).re) : AnalyticAt ℂ physicalLog z := by
  let J := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d => ℂ)).symm.toContinuousLinearMap
  have hcoord (i : Fin d) : AnalyticAt ℂ (fun w : Fin d → ℂ => Complex.log (w i)) z := by
    have hs : z i ∈ Complex.slitPlane := Or.inl (hz i)
    let Q : (Fin d → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have hlog : AnalyticAt ℂ Complex.log (Q z) := analyticAt_clog (show Q z ∈ Complex.slitPlane from hs)
    change AnalyticAt ℂ (Complex.log ∘ Q) z
    exact hlog.comp (Q.analyticAt z)
  have h : AnalyticAt ℂ (fun w : Fin d → ℂ => fun i => Complex.log (w i)) z := AnalyticAt.pi hcoord
  exact (J.analyticAt _).comp h

private theorem physicalExp_log {d : ℕ} {z : Fin d → ℂ}
    (hz : ∀ i, 0 < (z i).re) : physicalExp (physicalLog z) = z := by
  funext i
  change Complex.exp (Complex.log (z i)) = z i
  apply Complex.exp_log
  intro hn
  have h := hz i
  rw [hn,Complex.zero_re] at h
  exact (lt_irrefl _ h)

private theorem physical_log_realExp {d : ℕ} (x : RealLog d) :
    physicalLog (physicalExp (ofRealLog x)) = ofRealLog x := by
  ext i
  change Complex.log (Complex.exp ((x i:ℝ):ℂ)) = ((x i:ℝ):ℂ)
  exact Complex.log_exp (by simpa only [Complex.ofReal_im,neg_lt_zero] using Real.pi_pos)
    (by simpa only [Complex.ofReal_im] using Real.pi_pos.le)

/-- The common normalised seed extends by an actual jointly analytic
function of the physical complex time gaps and retains its exact
bound. A positive-real point is compared with the actual real
Fourier trace, not with a new postulated evaluated distribution. -/
theorem bounded_physical_gap_analytic_extension {d : ℕ} (B : Set (RealLog d))
    (hOrigin : (0:RealLog d) ∈ interior (convexHull ℝ B))
    (F : RealLog d → RealLog d → ℂ)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hRad : ∀ v ∈ B, ‖v‖ ≤ R)
    (hCont : ∀ y ∈ rayHull B, Continuous (fun x => F x y))
    (hF : ∀ y ∈ rayHull B, ∀ x, ‖F x y‖ ≤ M)
    (hHol : ∀ v ∈ B, 0 < ‖v‖ → ∀ p : RealLog d, DifferentiableOn ℂ
      (fun z : ℂ => F (p+z.re • (‖v‖⁻¹ • v)) (z.im • (‖v‖⁻¹ • v)))
      {z | z.im ∈ Icc (0:ℝ) ‖v‖}) :
    ∃ G : (Fin d → ℂ) → ℂ, AnalyticOnNhd ℂ G (rightGapChart B) ∧
      (∀ x : RealLog d, G (physicalExp (ofRealLog x)) = F x 0) ∧
      ∀ z ∈ rightGapChart B, ‖G z‖ ≤ M := by
  obtain ⟨G,hA,hE,hN⟩ := bounded_log_seed_analytic_extension_with_exact_bound
    B hOrigin F hM hR hRad hCont hF hHol
  refine ⟨G ∘ physicalLog,?_,?_,?_⟩
  · intro z hz
    exact (hA (physicalLog z) hz.2).comp (physicalLog_analytic hz.1)
  · intro x
    show G (physicalLog (physicalExp (ofRealLog x))) = F x 0
    rw [physical_log_realExp,hE]
  · intro z hz
    exact hN (physicalLog z) hz.2

#print axioms bounded_physical_gap_analytic_extension
end OSWGaussianTube



noncomputable section
open Set Filter MeasureTheory Complex
open scoped BigOperators RealInnerProductSpace FourierTransform Topology
namespace OSWGaussianTube

section ParametricInverse
variable {E P H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]
  [TopologicalSpace P] [FirstCountableTopology P]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Pulling all parameters through the same exponentially damped
Fourier-Laplace integral gives joint continuity. The quantitative
exponential domination must be uniform in the parameter. -/
theorem tube_inverse_joint_continuous_at (μ : Measure E) [μ.HasTemperateGrowth]
    (L : E → H →L[ℂ] ℂ) (hL : Continuous L) (f : P → E → ℂ)
    (hf : ∀ p, AEStronglyMeasurable (f p) μ)
    {p₀ : P} {z₀ : H} (hPf : ∀ x, ContinuousAt (fun p => f p x) p₀)
    {δ M D : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hN : ∀ x, ‖L x‖ ≤ D*‖x‖)
    (hB : ∀ p, ∀ᵐ x ∂μ, ‖f p x*Complex.exp (L x z₀)‖ ≤ M*Real.exp (-(δ*‖x‖))) :
    ContinuousAt (fun a : P×H => ∫ x, f a.1 x*Complex.exp (L x a.2) ∂μ) (p₀,z₀) := by
  let F (p : P×H) (x : E) := f p.1 x * Complex.exp (L x p.2)
  let r : ℝ := δ/(2*(D+1))
  have hr : 0 < r := div_pos hδ (mul_pos (by norm_num) (by linarith))
  have hd : D*r ≤ δ/2 := by
    change D*(δ/(2*(D+1))) ≤ δ/2
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity : 0 < 2*(D+1))).2 (by nlinarith)
  have hFc (z : H) : Continuous (fun x => Complex.exp (L x z)) :=
    Complex.continuous_exp.comp ((ContinuousLinearMap.apply ℂ ℂ z).continuous.comp hL)
  have hMeas (p : P×H) : AEStronglyMeasurable (F p) μ := (hf p.1).mul (hFc p.2).aestronglyMeasurable
  have hDom : Integrable (fun x : E => M*Real.exp (-((δ/2)*‖x‖))) μ := by
    simpa only [pow_zero,one_mul] using
      (integrable_norm_pow_exp_neg_mul_norm μ (show 0 < δ/2 by positivity) 0).const_mul M
  have hC : ∀ᵐ x ∂μ, ContinuousAt (fun a : P×H => F a x) (p₀,z₀) := by
    apply Eventually.of_forall
    intro x
    have hp : ContinuousAt (fun a : P×H => f a.1 x) (p₀,z₀) := by
      change ContinuousAt ((fun p : P => f p x) ∘ Prod.fst) (p₀,z₀)
      exact (hPf x).comp continuous_fst.continuousAt
    have hz : Continuous (fun a : P×H => Complex.exp (L x a.2)) :=
      Complex.continuous_exp.comp ((L x).continuous.comp continuous_snd)
    exact hp.mul hz.continuousAt
  refine continuousAt_of_dominated (F := F) (Eventually.of_forall hMeas) ?_ hDom hC
  · have hBall := (continuous_snd.tendsto (p₀,z₀)).eventually_mem (Metric.ball_mem_nhds z₀ hr)
    filter_upwards [hBall] with p hp
    filter_upwards [hB p.1] with x hx
    have hΔ : (L x (p.2-z₀)).re ≤ (δ/2)*‖x‖ := by
      calc
        _ ≤ ‖L x (p.2-z₀)‖ := Complex.re_le_norm _
        _ ≤ ‖L x‖*‖p.2-z₀‖ := (L x).le_opNorm _
        _ ≤ (D*‖x‖)*r := mul_le_mul (hN x)
          (by simpa only [dist_eq_norm] using (Metric.mem_ball.1 hp).le)
          (norm_nonneg _) (by positivity)
        _ = (D*r)*‖x‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    have he : F p x = (f p.1 x*Complex.exp (L x z₀))*Complex.exp (L x (p.2-z₀)) := by
      dsimp only [F]
      rw [map_sub,mul_assoc,← Complex.exp_add]
      congr 2
      ring
    rw [he,norm_mul,Complex.norm_exp]
    calc
      _ ≤ (M*Real.exp (-(δ*‖x‖)))*Real.exp ((δ/2)*‖x‖) :=
        mul_le_mul hx (Real.exp_le_exp.mpr hΔ) (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; ring
end ParametricInverse

private theorem real_seed_integrable_param {d : ℕ}
    (F : RealLog d → RealLog d → ℂ) {M : ℝ}
    (hC : Continuous (fun x => F x 0)) (hB : ∀ x, ‖F x 0‖ ≤ M) :
    Integrable (realRegSeed F) := by
  have hG : Continuous (realRegSeed F) := hC.mul (by fun_prop)
  apply (integrable_euclideanGaussian.const_mul M).mono' hG.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  change ‖F x 0*Complex.exp ((-‖x‖^2 : ℝ):ℂ)‖ ≤ M*Real.exp (-‖x‖^2)
  rw [norm_mul,Complex.norm_exp,Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (hB x) (Real.exp_pos _).le

theorem actual_real_seed_fourier_continuous_at {d : ℕ} {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P]
    (F : P → RealLog d → RealLog d → ℂ) {M : ℝ}
    (hC : ∀ p, Continuous (fun x => F p x 0))
    (hB : ∀ p x, ‖F p x 0‖ ≤ M)
    {p₀ : P} (hP : ∀ x, ContinuousAt (fun p => F p x 0) p₀) (q : RealLog d) :
    ContinuousAt (fun p => 𝓕 (realRegSeed (F p)) q) p₀ := by
  simp only [fourier_realRegSeed]
  refine continuousAt_of_dominated (F := fun p x => carrierSlice (F p) q x 0)
    (Eventually.of_forall fun p => (carrierSlice_integrable q 0 (hC p) (hB p)).aestronglyMeasurable) ?_
    (integrable_euclideanGaussian.const_mul M) ?_
  · apply Eventually.of_forall
    intro p
    apply Eventually.of_forall
    intro x
    rw [carrierSlice_norm,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,
      inner_zero_right,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_right (hB p x) (Real.exp_pos _).le
  · apply Eventually.of_forall
    intro x
    simp only [carrierSlice,gaussianFourierCarrier,gaussianRegularization]
    exact ((hP x).mul continuousAt_const).mul continuousAt_const

def actualParametricLogLift {d : ℕ} {P : Type*} (F : P → RealLog d → RealLog d → ℂ)
    (p : P) (z : ComplexLog d) : ℂ :=
  (∫ q : RealLog d, (𝓕 (realRegSeed (F p)) q)*Complex.exp (scaledFourierPhase q z)) *
    complexGaussianInverse z

/-- The constructed, canonically normalized continuation is jointly
continuous in the real external parameters and the complex log chart.
The margin exists simultaneously for all parameters because the same
rotated Gaussian bound is used on every cut. -/
theorem actual_parametric_log_lift_continuous_at {d : ℕ} {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P]
    (B : Set (RealLog d)) (F : P → RealLog d → RealLog d → ℂ)
    {M R : ℝ} (hM : 0 ≤ M) (_hR : 0 ≤ R)
    (hRad : ∀ v ∈ B, ‖v‖ ≤ R)
    (hCont : ∀ p y, y ∈ rayHull B → Continuous (fun x => F p x y))
    (hF : ∀ p y, y ∈ rayHull B → ∀ x, ‖F p x y‖ ≤ M)
    (hHol : ∀ p v, v ∈ B → 0 < ‖v‖ → ∀ x : RealLog d, DifferentiableOn ℂ
      (fun z : ℂ => F p (x+z.re • (‖v‖⁻¹ • v)) (z.im • (‖v‖⁻¹ • v)))
      {z | z.im ∈ Icc (0:ℝ) ‖v‖})
    {p₀ : P} (hP : ∀ x, ContinuousAt (fun p => F p x 0) p₀)
    {z₀ : ComplexLog d} (hz : z₀ ∈ logTube B) :
    ContinuousAt (fun w : P×ComplexLog d => actualParametricLogLift F w.1 w.2) (p₀,z₀) := by
  let M' := (M*Real.exp (R^2))*(∫ x : RealLog d, Real.exp (-‖x‖^2))
  have hM' : 0 ≤ M' := mul_nonneg (mul_nonneg hM (Real.exp_pos _).le)
    (integral_nonneg fun x => (Real.exp_pos (-‖x‖^2)).le)
  let f (p : P) (q : RealLog d) := 𝓕 (realRegSeed (F p)) q
  have hDecay (p : P) (q v : RealLog d) (hv : v ∈ B) :
      ‖f p q‖ ≤ M'*Real.exp ((2*Real.pi)*(inner ℝ q v)) :=
    normalized_seed_explicit_fourier_decay B (F p) hM hRad (hCont p) (hF p) (hHol p) q v hv
  have h0 : (0:RealLog d) ∈ rayHull B := Or.inl rfl
  have hFmeas (p : P) : AEStronglyMeasurable (f p) volume :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (real_seed_integrable_param (F p) (hCont p 0 h0) (hF p 0 h0))).aestronglyMeasurable
  have hFP (q : RealLog d) : ContinuousAt (fun p => f p q) p₀ :=
    actual_real_seed_fourier_continuous_at F (fun p => hCont p 0 h0) (fun p => hF p 0 h0) hP q
  have hL : Continuous (scaledFourierPhase (d := d)) := by
    change Continuous (fun q : RealLog d => ((2*Real.pi:ℝ):ℂ) • FourierPhase q)
    exact continuous_fourierPhase.const_smul ((2*Real.pi:ℝ):ℂ)
  change logIm z₀ ∈ interior (convexHull ℝ B) at hz
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have hR' : Metric.ball (logIm z₀) (2*(r/2)) ⊆ convexHull ℝ B := by
    rw [show 2*(r/2)=r by ring]
    exact hrB
  let δ := 2*Real.pi*(r/2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hUniform (p : P) : ∀ᵐ q ∂(volume : Measure (RealLog d)),
      ‖f p q*Complex.exp (scaledFourierPhase q z₀)‖ ≤ M'*Real.exp (-(δ*‖q‖)) := by
    apply Eventually.of_forall
    intro q
    obtain ⟨v,hv,hq⟩ := select_decay_slice (show 0 < r/2 by positivity) hR' q
    rw [norm_mul,Complex.norm_exp,scaledFourierPhase_re]
    calc
      _ ≤ (M'*Real.exp ((2*Real.pi)*inner ℝ q v))*Real.exp (-(2*Real.pi)*inner ℝ q (logIm z₀)) :=
        mul_le_mul_of_nonneg_right (hDecay p q v hv) (Real.exp_pos _).le
      _ = M'*Real.exp ((2*Real.pi)*(inner ℝ q v-inner ℝ q (logIm z₀))) := by
        rw [mul_assoc,← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM'
        have h := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2*Real.pi)
        convert h using 1 <;> dsimp [δ] <;> ring
  have hh := tube_inverse_joint_continuous_at volume scaledFourierPhase hL f hFmeas hFP
    hδ hM' (show 0 ≤ 2*Real.pi*(d:ℝ) by positivity) scaledFourierPhase_norm hUniform
  have hGaussian : ContinuousAt (complexGaussianInverse (d := d)) z₀ :=
    (complexGaussianInverse_analytic z₀).continuousAt
  have hGaussProd : ContinuousAt (complexGaussianInverse ∘ (Prod.snd : P×ComplexLog d → _)) (p₀,z₀) :=
    hGaussian.comp continuous_snd.continuousAt
  exact hh.mul hGaussProd

#print axioms actual_parametric_log_lift_continuous_at
end OSWGaussianTube


noncomputable section
open Set Filter MeasureTheory Complex
open scoped BigOperators RealInnerProductSpace FourierTransform Topology
namespace OSWGaussianTube

/-- The actual single parametric analytic lift has the exact original
real trace, the sharp seed norm bound on the convex angular domain,
and joint continuity; the continuous family is not selected arbitrarily
from separate pointwise existential statements. -/
theorem actual_parametric_bounded_log_extension {d : ℕ} {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P]
    (B : Set (RealLog d)) (hOrigin : (0:RealLog d) ∈ interior (convexHull ℝ B))
    (F : P → RealLog d → RealLog d → ℂ)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hRad : ∀ v ∈ B, ‖v‖ ≤ R)
    (hCont : ∀ p y, y ∈ rayHull B → Continuous (fun x => F p x y))
    (hF : ∀ p y, y ∈ rayHull B → ∀ x, ‖F p x y‖ ≤ M)
    (hHol : ∀ p v, v ∈ B → 0 < ‖v‖ → ∀ x : RealLog d, DifferentiableOn ℂ
      (fun z : ℂ => F p (x+z.re • (‖v‖⁻¹ • v)) (z.im • (‖v‖⁻¹ • v)))
      {z | z.im ∈ Icc (0:ℝ) ‖v‖})
    (hP : ∀ p₀ x, ContinuousAt (fun p => F p x 0) p₀) :
    (∀ p, AnalyticOnNhd ℂ (actualParametricLogLift F p) (logTube B)) ∧
    (∀ p x, actualParametricLogLift F p (ofRealLog x) = F p x 0) ∧
    (∀ p z, z ∈ logTube B → ‖actualParametricLogLift F p z‖ ≤ M) ∧
    ContinuousOn (fun a : P×ComplexLog d => actualParametricLogLift F a.1 a.2)
      ((univ : Set P) ×ˢ logTube B) := by
  let M' := (M*Real.exp (R^2))*(∫ x : RealLog d, Real.exp (-‖x‖^2))
  have hM' : 0 ≤ M' := mul_nonneg (mul_nonneg hM (Real.exp_pos _).le)
    (integral_nonneg fun x => (Real.exp_pos (-‖x‖^2)).le)
  have h0 : (0:RealLog d) ∈ rayHull B := Or.inl rfl
  have hjoint : ContinuousOn (fun a : P×ComplexLog d => actualParametricLogLift F a.1 a.2)
      ((univ : Set P) ×ˢ logTube B) :=
    fun w hw => (actual_parametric_log_lift_continuous_at B F hM hR hRad hCont hF hHol
      (hP w.1) hw.2).continuousWithinAt
  have hLocal (p : P) : AnalyticOnNhd ℂ (actualParametricLogLift F p) (logTube B) ∧
      ∀ x, actualParametricLogLift F p (ofRealLog x) = F p x 0 := by
    let g := realRegSeed (F p)
    let f := 𝓕 g
    have hg := real_seed_integrable_param (F p) (hCont p 0 h0) (hF p 0 h0)
    have hG : Continuous g := (hCont p 0 h0).mul (by fun_prop)
    have hFC : Continuous f := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
    have hfMeas := hFC.aestronglyMeasurable (μ := (volume : Measure (RealLog d)))
    have hDecay : ∀ q v, v ∈ B → ‖f q‖ ≤ M'*Real.exp ((2*Real.pi)*inner ℝ q v) :=
      normalized_seed_explicit_fourier_decay B (F p) hM hRad (hCont p) (hF p) (hHol p)
    have hf : Integrable f := by
      obtain ⟨δ,hδ,h⟩ := log_frequency_margin B f hM' hDecay hOrigin
      apply ((integrable_norm_pow_exp_neg_mul_norm volume hδ 0).const_mul M').mono' hfMeas
      apply Eventually.of_forall
      intro q
      simpa using h q
    refine ⟨?_,?_⟩
    · intro z hz
      exact (scaled_inverse_analytic_at B f hfMeas hM' hDecay z hz).mul (complexGaussianInverse_analytic z)
    · intro x
      change (∫ q : RealLog d, f q*Complex.exp (scaledFourierPhase q (ofRealLog x)))*complexGaussianInverse (ofRealLog x) = F p x 0
      rw [scaled_inverse_real f x,
        show 𝓕⁻ f x = g x from hg.fourierInv_fourier_eq hf hG.continuousAt,
        complexGaussianInverse_real]
      unfold g realRegSeed
      rw [mul_assoc,← Complex.exp_add,← Complex.ofReal_add,neg_add_cancel,Complex.ofReal_zero,
        Complex.exp_zero,mul_one]
  refine ⟨fun p => (hLocal p).1,fun p => (hLocal p).2,?_,hjoint⟩
  intro p z hz
  obtain ⟨G,hG,hGreal,hGn⟩ :=
    bounded_log_seed_analytic_extension_with_exact_bound B hOrigin (F p) hM hR hRad (hCont p) (hF p) (hHol p)
  have he := logTube_eqOn_of_real B hOrigin (hLocal p).1.differentiableOn hG.differentiableOn
    (fun x => ((hLocal p).2 x).trans (hGreal x).symm) hz
  rw [he]
  exact hGn z hz

#print axioms actual_parametric_bounded_log_extension
end OSWGaussianTube


noncomputable section
namespace OSWGaussianTube
open Set Filter Complex
open scoped Topology

private def angularChartTube {d : ℕ} (A : Set (RealLog d)) : Set (ComplexLog d) :=
  logIm ⁻¹' A

private theorem angularChartTube_open {d : ℕ} {A : Set (RealLog d)} (hA : IsOpen A) :
    IsOpen (angularChartTube A) := hA.preimage logIm_continuous

private theorem angularChartTube_eq_logTube {d : ℕ} {A : Set (RealLog d)}
    (hA : IsOpen A) (hC : Convex ℝ A) :
    angularChartTube A = logTube A := by
  have h : interior (convexHull ℝ A)=A := by rw [hC.convexHull_eq,hA.interior_eq]
  ext z
  change logIm z∈A ↔ logIm z∈interior (convexHull ℝ A)
  rw [h]

private def joinLog {d : ℕ} (x y : RealLog d) : ComplexLog d :=
  ofRealLog x + I • ofRealLog y

@[simp] private theorem joinLog_im {d : ℕ} (x y : RealLog d) :
    logIm (joinLog x y) = y := by
  ext i
  simp [logIm,joinLog,ofRealLog,Complex.mul_im]

@[simp] private theorem joinLog_zero {d : ℕ} (x : RealLog d) : joinLog x 0 = ofRealLog x := by
  ext i
  simp [joinLog,ofRealLog]

private theorem joinLog_continuous_in_real {d : ℕ} (y : RealLog d) :
    Continuous (fun x => joinLog x y) := by
  have h : Continuous (ofRealLog (d := d)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp <|
      continuous_pi fun i => Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)
  exact h.add continuous_const

private theorem joinLog_on_line {d : ℕ} (x w : RealLog d) (z : ℂ) :
    joinLog (x+z.re • w) (z.im • w) = ofRealLog x+z • ofRealLog w := by
  ext i
  simp [joinLog,ofRealLog]
  calc
    _ = (x i:ℂ)+((z.re:ℂ)+(z.im:ℂ)*I)*(w i:ℂ) := by ring
    _ = _ := by rw [Complex.re_add_im]

/-- One log-angle envelope of the genuine reflected cut charts. All
cut charts are joined by the real OS germ they already share. A common
pointwise normalized bound, and continuity in the spatial parameters,
survive extension to the full open convex hull. No envelope, gluing
identity, or uniform bound on the filled hull is assumed. -/
theorem actual_regulated_cut_envelope_differentiable {d : ℕ} {J P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] (j₀ : J)
    (A : J → Set (RealLog d)) (hA : ∀ j, IsOpen (A j)) (hCv : ∀ j, Convex ℝ (A j))
    (h₀ : ∀ j, (0:RealLog d) ∈ A j)
    (G : J → P → ComplexLog d → ℂ) (g : P → RealLog d → ℂ)
    (hG : ∀ j p, DifferentiableOn ℂ (G j p) (angularChartTube (A j)))
    (hCont : ∀ j, ContinuousOn (fun w : P×ComplexLog d => G j w.1 w.2)
      ((univ : Set P) ×ˢ angularChartTube (A j)))
    (hReal : ∀ j p x, G j p (ofRealLog x) = g p x)
    {M R : ℝ} (hM : 0≤M) (hR : 0≤R)
    (hBound : ∀ j p z, z∈angularChartTube (A j) → ‖G j p z‖≤M)
    (hRad : ∀ j v, v∈A j → ‖v‖≤R) :
    ∃ W : P → ComplexLog d → ℂ,
      (∀ p, AnalyticOnNhd ℂ (W p) (logTube (⋃ j, A j))) ∧
      ContinuousOn (fun w : P×ComplexLog d => W w.1 w.2) ((univ : Set P) ×ˢ logTube (⋃ j, A j)) ∧
      (∀ p z, z∈logTube (⋃ j, A j) → ‖W p z‖≤M) ∧
      (∀ j p, EqOn (W p) (G j p) (angularChartTube (A j))) := by
  classical
  let B := ⋃ j, A j
  have hSub (j : J) : A j⊆interior (convexHull ℝ B) := by
    calc
      A j = interior (A j) := (hA j).interior_eq.symm
      _ ⊆ _ := interior_mono ((Set.subset_iUnion A j).trans (subset_convexHull ℝ B))
  have hOrigin := hSub j₀ (h₀ j₀)
  have hOverlap (i j : J) (p : P) :
      EqOn (G i p) (G j p) (angularChartTube (A i)∩angularChartTube (A j)) := by
    have ht : angularChartTube (A i)∩angularChartTube (A j) = logTube (A i∩A j) :=
      angularChartTube_eq_logTube ((hA i).inter (hA j)) ((hCv i).inter (hCv j))
    have hzero : (0:RealLog d)∈interior (convexHull ℝ (A i∩A j)) := by
      rw [((hCv i).inter (hCv j)).convexHull_eq,((hA i).inter (hA j)).interior_eq]
      exact ⟨h₀ i,h₀ j⟩
    rw [ht]
    apply logTube_eqOn_of_real _ hzero
    · rw [←ht]
      exact (hG i p).mono inter_subset_left
    · rw [←ht]
      exact (hG j p).mono inter_subset_right
    · intro x
      rw [hReal i p x,hReal j p x]
  let H (p : P) (z : ComplexLog d) :=
    if h : ∃ j, z∈angularChartTube (A j) then G h.choose p z else 0
  have hH (j : J) (p : P) : EqOn (H p) (G j p) (angularChartTube (A j)) := by
    intro z hz
    let q : ∃ i, z∈angularChartTube (A i) := ⟨j,hz⟩
    simp only [H,dif_pos q]
    exact hOverlap q.choose j p ⟨q.choose_spec,hz⟩
  have hRay : rayHull B⊆B := by
    intro y hy
    rcases hy with rfl|⟨v,hv,t,ht,rfl⟩
    · exact mem_iUnion.mpr ⟨j₀,h₀ j₀⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hv
      have hc := hCv j (h₀ j) hj (show 0≤1-t by linarith [ht.2]) ht.1 (by ring : (1-t)+t=1)
      exact mem_iUnion.mpr ⟨j,by simpa only [smul_zero,zero_add] using hc⟩
  let F (p : P) (x y : RealLog d) := H p (joinLog x y)
  have hFR (p : P) (x : RealLog d) : F p x 0 = g p x := by
    change H p (joinLog x 0) = g p x
    rw [joinLog_zero]
    have ha : ofRealLog x∈angularChartTube (A j₀) := by
      change logIm (ofRealLog x)∈A j₀
      simpa only [logIm_ofRealLog] using h₀ j₀
    exact (hH j₀ p ha).trans (hReal j₀ p x)
  have hCR (p : P) (y : RealLog d) (hy : y∈rayHull B) : Continuous (fun x => F p x y) := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hRay hy)
    have hM' (x : RealLog d) : joinLog x y∈angularChartTube (A j) := by
      change logIm (joinLog x y)∈A j
      rwa [joinLog_im]
    have hF : (fun x => F p x y) = fun x => G j p (joinLog x y) := funext fun x => hH j p (hM' x)
    rw [hF]
    have h := (hG j p).continuousOn.comp (joinLog_continuous_in_real y).continuousOn
      (fun x (_ : x∈univ) => hM' x)
    exact continuousOn_univ.mp h
  have hNorm (p : P) (y : RealLog d) (hy : y∈rayHull B) (x : RealLog d) : ‖F p x y‖≤M := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hRay hy)
    have hz : joinLog x y∈angularChartTube (A j) := by
      change logIm (joinLog x y)∈A j
      rwa [joinLog_im]
    change ‖H p (joinLog x y)‖≤M
    rw [hH j p hz]
    exact hBound j p _ hz
  have hLine (p : P) (v : RealLog d) (hv : v∈B) (hv₀ : 0<‖v‖) (x : RealLog d) :
      DifferentiableOn ℂ (fun z : ℂ => F p (x+z.re • (‖v‖⁻¹ • v)) (z.im • (‖v‖⁻¹ • v)))
        {z | z.im∈Icc (0:ℝ) ‖v‖} := by
    let e := ‖v‖⁻¹ • v
    let T : ℂ →L[ℂ] ComplexLog d := (ContinuousLinearMap.id ℂ ℂ).smulRight (ofRealLog e)
    let r := fun z : ℂ => ofRealLog x+T z
    have hr : ∀ z, AnalyticAt ℂ r z := fun z => analyticAt_const.add (T.analyticAt z)
    have hEq : (fun z : ℂ => F p (x+z.re • e) (z.im • e)) = H p ∘ r := by
      funext z
      rw [show F p (x+z.re • e) (z.im • e) = H p (joinLog (x+z.re • e) (z.im • e)) by rfl,joinLog_on_line]
      rfl
    change DifferentiableOn ℂ (fun z : ℂ => F p (x+z.re • e) (z.im • e)) _
    rw [hEq]
    intro z hz
    have hy : z.im • e∈rayHull B := by
      right
      refine ⟨v,hv,z.im/‖v‖,⟨div_nonneg hz.1 hv₀.le,(div_le_one₀ hv₀).2 hz.2⟩,?_⟩
      rw [div_eq_mul_inv,← smul_smul]
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hRay hy)
    have hh : r z∈angularChartTube (A j) := by
      change logIm (ofRealLog x+z • ofRealLog e) ∈ A j
      rw [← joinLog_on_line,joinLog_im]
      exact hj
    have hLoc : G j p =ᶠ[𝓝 (r z)] H p := by
      filter_upwards [(angularChartTube_open (hA j)).mem_nhds hh] with w hw
      exact (hH j p hw).symm
    have hDiff := (hG j p).differentiableAt ((angularChartTube_open (hA j)).mem_nhds hh)
    exact (((hDiff.congr_of_eventuallyEq hLoc.symm).comp z (hr z).differentiableAt)).differentiableWithinAt
  have hPar (p : P) (x : RealLog d) : ContinuousAt (fun p => F p x 0) p := by
    have hp : (p,ofRealLog x) ∈ (univ : Set P) ×ˢ angularChartTube (A j₀) := by
      refine ⟨mem_univ _,?_⟩
      change logIm (ofRealLog x) ∈ A j₀
      simpa only [logIm_ofRealLog] using h₀ j₀
    have ho : IsOpen ((univ : Set P) ×ˢ angularChartTube (A j₀)) :=
      isOpen_univ.prod (angularChartTube_open (hA j₀))
    have ha := (hCont j₀ _ hp).continuousAt (ho.mem_nhds hp)
    have he : (fun p => F p x 0) = fun p => G j₀ p (ofRealLog x) :=
      funext fun p => (hFR p x).trans (hReal j₀ p x).symm
    rw [he]
    change ContinuousAt ((fun w : P×ComplexLog d => G j₀ w.1 w.2) ∘ fun q : P => (q,ofRealLog x)) p
    have hb : ContinuousAt (fun q : P => (q,ofRealLog x)) p :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact ha.comp_of_eq (f := fun q : P => (q,ofRealLog x)) (x := p) hb rfl
  obtain ⟨hA',hE,hN,hC⟩ := actual_parametric_bounded_log_extension B hOrigin F hM hR
    (fun v hv => by obtain ⟨j,hj⟩ := mem_iUnion.mp hv; exact hRad j v hj) hCR hNorm hLine hPar
  refine ⟨actualParametricLogLift F,hA',hC,hN,?_⟩
  intro j p
  rw [angularChartTube_eq_logTube (hA j) (hCv j)]
  have hc : (0:RealLog d) ∈ interior (convexHull ℝ (A j)) := by
    simpa only [(hCv j).convexHull_eq,(hA j).interior_eq] using h₀ j
  apply logTube_eqOn_of_real _ hc
  · apply (hA' p).differentiableOn.mono
    exact preimage_mono (interior_mono (convexHull_mono (Set.subset_iUnion A j)))
  · rw [← angularChartTube_eq_logTube (hA j) (hCv j)]
    exact hG j p
  · intro x
    rw [hE p x,hFR p x,hReal j p x]

#print axioms actual_regulated_cut_envelope_differentiable
end OSWGaussianTube

noncomputable section
namespace OSWGaussianTube
open Set Filter Complex
open scoped Topology

def axisLogSupport {d : ℕ} (i : Fin d) (y : RealLog d) : Prop :=
  ∀ j : Fin d, j≠i → y j=0

def openAxisLogSeed (θ : ℝ) (d : ℕ) : Set (RealLog d) :=
  {y | ∃ i,axisLogSupport i y ∧ |y i|<θ}

private theorem openAxisLog_contraction {θ : ℝ} {d : ℕ} {y : RealLog d}
    (hy : y∈openAxisLogSeed θ d) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    t • y∈openAxisLogSeed θ d := by
  obtain ⟨i,hi,hiy⟩ := hy
  refine ⟨i,fun j hj => ?_,?_⟩
  · change t*y j=0
    rw [hi j hj,mul_zero]
  · change |t*y i|<θ
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hiy

private theorem openAxisLog_rayHull {θ : ℝ} (hθ : 0<θ) {d : ℕ} (hd : 0<d) :
    rayHull (openAxisLogSeed θ d)=openAxisLogSeed θ d := by
  apply Set.Subset.antisymm
  · intro y hy
    rcases hy with rfl|⟨v,hv,t,ht,rfl⟩
    · exact ⟨⟨0,hd⟩,fun _ _ => rfl,by simpa using hθ⟩
    · exact openAxisLog_contraction hv ht
  · intro y hy
    right
    exact ⟨y,hy,1,⟨zero_le_one,le_rfl⟩,(one_smul ℝ y).symm⟩

private theorem axis_indices_eq_of_nonzero {d : ℕ} {i j : Fin d} {y : RealLog d}
    (hy : y≠0) (hi : axisLogSupport i y) (hj : axisLogSupport j y) : i=j := by
  by_contra hn
  apply hy
  ext k
  by_cases e : k=i
  · subst k
    exact hj i hn
  · exact hi k e

private noncomputable def actualAxisLogSeed {d : ℕ} {P : Type*} (θ : ℝ)
    (A : Fin d→P→RealLog d→ℂ→ℂ) (g : P→RealLog d→ℂ)
    (p : P) (x y : RealLog d) : ℂ := by
  classical
  exact if h : y∈openAxisLogSeed θ d
    then A h.choose p x ((x h.choose:ℂ)+(y h.choose:ℂ)*I) else g p x

private theorem actualAxisLogSeed_eq_on_axis {d : ℕ} {P : Type*} {θ : ℝ}
    {A : Fin d→P→RealLog d→ℂ→ℂ} {g : P→RealLog d→ℂ}
    (hReal : ∀ i p x, A i p x (x i:ℂ)=g p x)
    {i : Fin d} {y : RealLog d} (hi : axisLogSupport i y) (hy : |y i|<θ) (p : P) (x : RealLog d) :
    actualAxisLogSeed θ A g p x y = A i p x ((x i:ℂ)+(y i:ℂ)*I) := by
  classical
  have hY : y∈openAxisLogSeed θ d := ⟨i,hi,hy⟩
  simp only [actualAxisLogSeed,dif_pos hY]
  by_cases h0 : y=0
  · subst y
    simpa only [PiLp.zero_apply,ofReal_zero,zero_mul,add_zero,hReal] 
  · rw [axis_indices_eq_of_nonzero h0 hY.choose_spec.1 hi]

/-- The first all-angle stage does not require pretending that the
real-only stage has open diagonal charts. The single-center
holomorphic coefficients on each log axis, with a common real
seed, force the bounded holomorphic function on the open convex hull.
The spatial parameters are kept in the same joint function. -/
theorem actual_first_center_envelope {d : ℕ} (hd : 0<d) {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P]
    {θ : ℝ} (hθ : 0<θ)
    (hO : (0:RealLog d)∈interior (convexHull ℝ (openAxisLogSeed θ d)))
    (A : Fin d→P→RealLog d→ℂ→ℂ) (g : P→RealLog d→ℂ)
    (hReal : ∀ i p x, A i p x (x i:ℂ)=g p x)
    (hIgnore : ∀ i p x y z, (∀ j : Fin d,j≠i → x j=y j) → A i p x z=A i p y z)
    (hG : ∀ i p x,DifferentiableOn ℂ (A i p x) {z | |z.im|<θ})
    (hC : ∀ (i : Fin d) (p : P) (s : ℝ), |s|<θ →
      Continuous (fun x : RealLog d => A i p x ((x i:ℂ)+(s:ℂ)*I)))
    (hParam : ∀ x : RealLog d, Continuous (fun p => g p x))
    {M R : ℝ} (hM : 0≤M) (hR : 0≤R)
    (hRad : ∀ y∈openAxisLogSeed θ d, ‖y‖≤R)
    (hB : ∀ i p x z, |z.im|<θ → ‖A i p x z‖≤M) :
    ∃ F : P→ComplexLog d→ℂ,
      (∀ p,AnalyticOnNhd ℂ (F p) (logTube (openAxisLogSeed θ d))) ∧
      (∀ p x,F p (ofRealLog x)=g p x) ∧
      (∀ p z,z∈logTube (openAxisLogSeed θ d) → ‖F p z‖≤M) ∧
      ContinuousOn (fun w : P×ComplexLog d => F w.1 w.2)
        ((univ : Set P) ×ˢ logTube (openAxisLogSeed θ d)) := by
  let S := openAxisLogSeed θ d
  let F := actualAxisLogSeed θ A g
  have hEq {i : Fin d} {y : RealLog d} (hi : axisLogSupport i y) (hy : |y i|<θ)
      (p : P) (x : RealLog d) : F p x y=A i p x ((x i:ℂ)+(y i:ℂ)*I) :=
    actualAxisLogSeed_eq_on_axis hReal hi hy p x
  have hF0 (p : P) (x : RealLog d) : F p x 0=g p x := by
    let i : Fin d := ⟨0,hd⟩
    rw [hEq (i:=i) (fun _ _ => rfl) (by simpa using hθ)]
    simpa only [PiLp.zero_apply,ofReal_zero,zero_mul,add_zero] using hReal i p x
  have hRay : rayHull S = S := openAxisLog_rayHull hθ hd
  have hSCont (p : P) (y : RealLog d) (hy : y∈rayHull S) : Continuous (fun x => F p x y) := by
    rw [hRay] at hy
    obtain ⟨i,hi,hy⟩ := hy
    simpa only [hEq hi hy] using hC i p (y i) hy
  have hSn (p : P) (y : RealLog d) (hy : y∈rayHull S) (x : RealLog d) : ‖F p x y‖≤M := by
    rw [hRay] at hy
    obtain ⟨i,hi,hy⟩ := hy
    rw [hEq hi hy]
    apply hB
    simpa [Complex.mul_im] using hy
  have hAn (p : P) (v : RealLog d) (hv : v∈S) (hv₀ : 0<‖v‖) (x : RealLog d) :
      DifferentiableOn ℂ (fun z : ℂ => F p (x+z.re • (‖v‖⁻¹ • v)) (z.im • (‖v‖⁻¹ • v)))
        {z | z.im ∈ Icc (0:ℝ) ‖v‖} := by
    obtain ⟨i,hi,hvθ⟩ := hv
    let e : RealLog d := ‖v‖⁻¹ • v
    let T (z : ℂ) := (x i:ℂ)+z*(e i:ℂ)
    have hT : Differentiable ℂ T := by
      unfold T
      fun_prop
    have hMaps : MapsTo T {z : ℂ | z.im∈Icc (0:ℝ) ‖v‖} {z : ℂ | |z.im|<θ} := by
      intro z hz
      let s : ℝ := z.im/‖v‖
      have hs : s∈Icc (0:ℝ) 1 := ⟨div_nonneg hz.1 hv₀.le,(div_le_one₀ hv₀).mpr hz.2⟩
      have h' : |s*v i|<θ := by
        rw [abs_mul,abs_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt hvθ
      change |(T z).im|<θ
      have hI : (T z).im=s*v i := by
        change (((x i:ℝ):ℂ)+z*((‖v‖⁻¹*v i:ℝ):ℂ)).im = (z.im/‖v‖)*v i
        simp only [Complex.add_im,Complex.ofReal_im,zero_add,Complex.mul_im,Complex.ofReal_re,
          mul_zero,div_eq_mul_inv,mul_assoc]
      rwa [hI]
    apply ((hG i p x).comp hT.differentiableOn hMaps).congr
    intro z hz
    have h1 : axisLogSupport i (z.im • e) := by
      intro j hj
      change z.im*(‖v‖⁻¹*v j)=0
      rw [hi j hj,mul_zero,mul_zero]
    have h2 : |(z.im • e) i|<θ := by
      have h := hMaps hz
      change |(T z).im|<θ at h
      simpa [T,Complex.mul_im] using h
    change F p (x+z.re • e) (z.im • e) = A i p x (T z)
    rw [hEq h1 h2,hIgnore i p (x+z.re • e) x _ (fun j hj => by
      change x j+z.re*(‖v‖⁻¹*v j)=x j
      rw [hi j hj,mul_zero,mul_zero,add_zero])]
    congr 1
    apply Complex.ext
    · simp [T,Complex.mul_re]
    · simp [T,Complex.mul_im]
  have hPC (p : P) (x : RealLog d) : ContinuousAt (fun q => F q x 0) p := by
    simpa only [hF0] using (hParam x).continuousAt
  obtain ⟨hG',hTrace,hNorm,hJoint⟩ := actual_parametric_bounded_log_extension S hO F hM hR hRad hSCont hSn hAn hPC
  exact ⟨actualParametricLogLift F,hG',fun p x => (hTrace p x).trans (hF0 p x),hNorm,hJoint⟩

#print axioms actual_first_center_envelope
end OSWGaussianTube
noncomputable section
namespace OSWGaussianTube
open Set Filter Complex
open scoped Topology BigOperators
open OSWPointJetsComplex OSWActualAngleSolid

/-- The angular coordinates for the Gaussian Fourier construction
are the exact Euclidean re-norming of the physical coordinate array. -/
def realAngleEuclidean (d : ℕ) : (Fin d→ℝ)≃L[ℝ]RealLog d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm

private theorem image_interior_equiv {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (L : E≃L[ℝ]F) (S : Set E) :
    L '' interior S=interior (L '' S) := by
  apply Set.Subset.antisymm
  · exact interior_maximal (Set.image_mono interior_subset) (L.toHomeomorph.isOpenMap _ isOpen_interior)
  · intro y hy
    obtain ⟨x,rfl⟩ := L.surjective y
    refine ⟨x,?_,rfl⟩
    have hP : L ⁻¹' interior (L '' S)⊆S := by
      intro p hp
      obtain ⟨q,hq,h⟩ := interior_subset hp
      exact L.injective h ▸ hq
    exact interior_maximal hP (isOpen_interior.preimage L.continuous) hy

private theorem image_convexHull_equiv {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (L : E≃L[ℝ]F) (S : Set E) :
    L '' convexHull ℝ S=convexHull ℝ (L '' S) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have hs : S⊆L ⁻¹' convexHull ℝ (L '' S) :=
      fun y hy => subset_convexHull ℝ _ ⟨y,hy,rfl⟩
    exact convexHull_min hs ((convex_convexHull ℝ _).linear_preimage L.toLinearEquiv.toLinearMap) hx
  · exact convexHull_min (Set.image_mono (subset_convexHull ℝ S))
      ((convex_convexHull ℝ S).linear_image L.toLinearEquiv.toLinearMap)

private theorem logIm_physicalLog {d : ℕ} (z : Fin d→ℂ) :
    logIm (physicalLog z)=realAngleEuclidean d (fun i => (z i).arg) := by
  ext i
  change (Complex.log (z i)).im=(z i).arg
  exact Complex.log_im _

theorem physical_chart_exact_reindex (d : ℕ) (B : Set (Fin d→ℝ)) :
    rightGapChart (realAngleEuclidean d '' B)=rightArgumentDomain (interior (convexHull ℝ B)) := by
  ext z
  unfold rightGapChart logTube rightArgumentDomain
  simp only [mem_setOf_eq,mem_preimage,logIm_physicalLog,←image_convexHull_equiv,←image_interior_equiv]
  constructor
  · rintro ⟨h,θ,hθ,eq⟩
    exact ⟨h,(realAngleEuclidean d).injective eq ▸ hθ⟩
  · exact fun ⟨h,hθ⟩ => ⟨h,_,hθ,rfl⟩

theorem openAxisLogSeed_eq_exact_image (d : ℕ) (θ : ℝ) :
    openAxisLogSeed θ d=realAngleEuclidean d '' strictCenterAxis θ d := by
  ext y
  constructor
  · rintro ⟨i,hi,hy⟩
    refine ⟨angularAxis i (y i),⟨i,y i,hy,rfl⟩,?_⟩
    ext j
    change angularAxis i (y i) j=y j
    by_cases e : j=i
    · subst j
      simp [angularAxis]
    · simp only [angularAxis,if_neg e,hi j e]
  · rintro ⟨_,⟨i,t,ht,rfl⟩,rfl⟩
    refine ⟨i,fun j hj => ?_,?_⟩
    · change angularAxis i t j=0
      simp [angularAxis,hj]
    · change |angularAxis i t i|<θ
      simpa [angularAxis] using ht

theorem openAxisLogSeed_origin_exact {θ : ℝ} (hθ : 0<θ) {d : ℕ} (hd : 0<d) :
    (0:RealLog d)∈interior (convexHull ℝ (openAxisLogSeed θ d)) := by
  rw [openAxisLogSeed_eq_exact_image,←image_convexHull_equiv,←image_interior_equiv]
  exact ⟨0,strictAxis_origin_interior hθ hd,map_zero _⟩

theorem exact_first_physical_envelope {d : ℕ} (hd : 0<d) :
    rightGapChart (openAxisLogSeed (Real.pi/2) d) =
      rightArgumentDomain (interior (actualClosedAngleStage (Real.pi/2) 1 d)) := by
  rw [openAxisLogSeed_eq_exact_image,physical_chart_exact_reindex,
    strict_first_axis_envelope_geometry (by positivity) hd]

theorem exact_next_physical_envelope {N d : ℕ} (hN : 0<N) (hd : 0<d) :
    rightGapChart (⋃ s : TimeCut d, realAngleEuclidean d '' actualOpenCutAnglesOf (Real.pi/2) N s) =
      rightArgumentDomain (interior (actualClosedAngleStage (Real.pi/2) (N+1) d)) := by
  have e : (⋃ s : TimeCut d, realAngleEuclidean d '' actualOpenCutAnglesOf (Real.pi/2) N s) =
      realAngleEuclidean d '' (⋃ s : TimeCut d, actualOpenCutAnglesOf (Real.pi/2) N s) := by
    ext y
    constructor
    · intro hy
      obtain ⟨s,x,hx,rfl⟩ := mem_iUnion.mp hy
      exact ⟨x,mem_iUnion.mpr ⟨s,hx⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨s,hx⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨s,x,hx,rfl⟩
  rw [e,physical_chart_exact_reindex,←trueOpenCutSeed_eq_union,
    actual_open_cut_hull_eq_stage (by positivity) hN hd]

theorem exact_individual_physical_cut {N d : ℕ} (s : TimeCut d) :
    rightGapChart (realAngleEuclidean d '' actualOpenCutAnglesOf (Real.pi/2) N s) =
      rightArgumentDomain (actualOpenCutAnglesOf (Real.pi/2) N s) := by
  rw [physical_chart_exact_reindex,(actualOpenCutAnglesOf_convex _ _ _).convexHull_eq,
    (actualOpenCutAnglesOf_open _ _ _).interior_eq]

#print axioms exact_first_physical_envelope
#print axioms exact_next_physical_envelope
#print axioms exact_individual_physical_cut
end OSWGaussianTube

noncomputable section
namespace OSWGaussianTube
open Set Filter Complex
open scoped Topology

private theorem physicalExp_analytic_everywhere {d : ℕ} (z : ComplexLog d) :
    AnalyticAt ℂ physicalExp z := by
  apply AnalyticAt.pi
  intro j
  let L : ComplexLog d →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin d => ℂ) j
  change AnalyticAt ℂ (Complex.exp ∘ L) z
  exact analyticAt_cexp.comp (L.analyticAt z)

private theorem physicalExp_im_in_right {d : ℕ} {w : ComplexLog d}
    (h : ∀ i,|(w i).im|<Real.pi/2) : ∀ i, 0<(physicalExp w i).re := by
  intro i
  change 0<(Complex.exp (w i)).re
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp (h i)))

private theorem physicalLog_exp_in_angle_strip {d : ℕ} {w : ComplexLog d}
    (h : ∀ i,|(w i).im|<Real.pi/2) : physicalLog (physicalExp w)=w := by
  ext i
  change Complex.log (Complex.exp (w i))=w i
  have e := abs_lt.mp (h i)
  exact Complex.log_exp (by linarith [e.1,Real.pi_pos]) (by linarith [e.2,Real.pi_pos])

private theorem physicalExp_real_at {d : ℕ} (w : RealLog d) :
    physicalExp (ofRealLog w) = fun i => ((Real.exp (w i):ℝ):ℂ) := by
  funext i
  exact (Complex.ofReal_exp (w i)).symm

/-- Transport the bounded canonical logarithmic lift back to the
actual physical time variables, preserving its spatial joint
continuity as well as the original real trace. -/
theorem physical_time_envelope_transport {d : ℕ} {P : Type*} [TopologicalSpace P]
    (B : Set (RealLog d)) (G : P→ComplexLog d→ℂ)
    (hA : ∀ p, AnalyticOnNhd ℂ (G p) (logTube B))
    (hJ : ContinuousOn (fun w : P×ComplexLog d => G w.1 w.2) ((univ : Set P)×ˢ logTube B))
    (g : P→RealLog d→ℂ) (hE : ∀ p x, G p (ofRealLog x)=g p x)
    {M : ℝ} (hB : ∀ p z,z∈logTube B → ‖G p z‖≤M) :
    let H := fun p z => G p (physicalLog z)
    (∀ p, AnalyticOnNhd ℂ (H p) (rightGapChart B)) ∧
    ContinuousOn (fun w : P×(Fin d→ℂ) => H w.1 w.2) ((univ : Set P)×ˢ rightGapChart B) ∧
    (∀ p x, H p (fun i => ((Real.exp (x i):ℝ):ℂ))=g p x) ∧
    ∀ p z,z∈rightGapChart B → ‖H p z‖≤M := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p z hz
    exact (hA p _ hz.2).comp (physicalLog_analytic hz.1)
  · let L : P×(Fin d→ℂ)→P×ComplexLog d := fun w => (w.1,physicalLog w.2)
    have hC : ContinuousOn L ((univ : Set P) ×ˢ rightGapChart B) := by
      intro w hw
      exact continuous_fst.continuousAt.continuousWithinAt.prodMk
        ((physicalLog_analytic hw.2.1).continuousAt.comp continuous_snd.continuousAt).continuousWithinAt
    exact hJ.comp hC (fun w hw => ⟨mem_univ _,hw.2.2⟩)
  · intro p x
    rw [←physicalExp_real_at]
    change G p (physicalLog (physicalExp (ofRealLog x)))=g p x
    rw [physical_log_realExp,hE]
  · intro p z hz
    exact hB p _ hz.2

/-- Glue the actual physical cut functions. The angular sets live in
Euclidean log space, with no auxiliary cut values asserted on their
complex hull. This wraps the rigorous bounded extension, preserving
the exact agreement on every physical seed chart. -/
theorem actual_physical_cut_regulated_envelope {d : ℕ} {J P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] (j₀ : J)
    (A : J→Set (RealLog d)) (hA : ∀ j,IsOpen (A j)) (hCv : ∀ j,Convex ℝ (A j))
    (h₀ : ∀ j,(0:RealLog d)∈A j)
    (hAng : ∀ j y,y∈A j → ∀ i,|y i|<Real.pi/2)
    (F : J→P→(Fin d→ℂ)→ℂ) (g : P→RealLog d→ℂ)
    (hF : ∀ j p,DifferentiableOn ℂ (F j p) (rightGapChart (A j)))
    (hC : ∀ j,ContinuousOn (fun w : P×(Fin d→ℂ) => F j w.1 w.2) ((univ : Set P)×ˢ rightGapChart (A j)))
    (hReal : ∀ j p x,F j p (fun i => ((Real.exp (x i):ℝ):ℂ))=g p x)
    {M R : ℝ} (hM : 0≤M) (hR : 0≤R) (hRad : ∀ j y,y∈A j→‖y‖≤R)
    (hBd : ∀ j p z,z∈rightGapChart (A j)→‖F j p z‖≤M) :
    let B := ⋃ j, A j
    ∃ G : P→(Fin d→ℂ)→ℂ,
      (∀ p,AnalyticOnNhd ℂ (G p) (rightGapChart B)) ∧
      ContinuousOn (fun w : P×(Fin d→ℂ) => G w.1 w.2) ((univ : Set P) ×ˢ rightGapChart B) ∧
      (∀ p x,G p (fun i => ((Real.exp (x i):ℝ):ℂ))=g p x) ∧
      (∀ p z,z∈rightGapChart B → ‖G p z‖≤M) ∧
      ∀ j p,EqOn (G p) (F j p) (rightGapChart (A j)) := by
  let B := ⋃ j,A j
  have hMap (j : J) : MapsTo physicalExp (angularChartTube (A j)) (rightGapChart (A j)) := by
    intro w hw
    have hθ : ∀ i,|(w i).im|<Real.pi/2 := hAng j _ hw
    refine ⟨physicalExp_im_in_right hθ,?_⟩
    rw [physicalLog_exp_in_angle_strip hθ,←angularChartTube_eq_logTube (hA j) (hCv j)]
    exact hw
  let U (j : J) (p : P) (w : ComplexLog d) := F j p (physicalExp w)
  have hD (j : J) (p : P) : DifferentiableOn ℂ (U j p) (angularChartTube (A j)) :=
    (hF j p).comp (fun w _ => (physicalExp_analytic_everywhere w).differentiableAt.differentiableWithinAt) (hMap j)
  have hU (j : J) :
      ContinuousOn (fun w : P×ComplexLog d => U j w.1 w.2) ((univ : Set P) ×ˢ angularChartTube (A j)) := by
    let Z (w : P×ComplexLog d) := (w.1,physicalExp w.2)
    have hZ : Continuous Z := continuous_fst.prodMk
      ((continuous_iff_continuousAt.mpr fun w => (physicalExp_analytic_everywhere w).continuousAt).comp continuous_snd)
    exact (hC j).comp hZ.continuousOn (fun w hw => ⟨mem_univ _,hMap j hw.2⟩)
  obtain ⟨H,hHA,hHJ,hHB,hHE⟩ := actual_regulated_cut_envelope_differentiable j₀ A hA hCv h₀ U g hD hU
    (fun j p x => (congrArg (F j p) (physicalExp_real_at x)).trans (hReal j p x))
    hM hR (fun j p w hw => hBd j p _ (hMap j hw)) hRad
  have hTr (p : P) (x : RealLog d) : H p (ofRealLog x)=g p x := by
    have hx : ofRealLog x ∈ angularChartTube (A j₀) := by
      change logIm (ofRealLog x) ∈ A j₀
      simpa only [logIm_ofRealLog] using h₀ j₀
    exact (hHE j₀ p hx).trans ((congrArg (F j₀ p) (physicalExp_real_at x)).trans (hReal j₀ p x))
  obtain ⟨ha,hj,he,hb⟩ := physical_time_envelope_transport B H hHA hHJ g hTr hHB
  refine ⟨fun p z => H p (physicalLog z),ha,hj,he,hb,?_⟩
  intro j p z hz
  have hz' : physicalLog z∈angularChartTube (A j) := by
    rw [angularChartTube_eq_logTube (hA j) (hCv j)]
    exact hz.2
  exact (hHE j p hz').trans (congrArg (F j p) (physicalExp_log hz.1))

#print axioms physical_time_envelope_transport
#print axioms actual_physical_cut_regulated_envelope
end OSWGaussianTube

noncomputable section
namespace OSWPointJetsComplex
open Set Filter Complex OSWPhysicalChartGlue
open scoped Topology BigOperators

/-- The holomorphic reciprocal-regulator factor from the actual OS
stage, including the spatial comparison constant for this parameter. -/
def stageHolFactor {k : ℕ} (M : ℕ) (ε s : ℝ) (z : Fin k→ℂ) : ℂ :=
  (((1+∑ i,z i)/(k:ℂ))*((((k:ℝ)⁻¹+ε⁻¹)*s:ℝ):ℂ))^(M*k)

private theorem stageHolFactor_analytic {k : ℕ} (M : ℕ) (ε s : ℝ) (z : Fin k→ℂ) :
    AnalyticAt ℂ (stageHolFactor M ε s) z := by
  let L : (Fin k→ℂ)→L[ℂ]ℂ := ∑ i : Fin k, ContinuousLinearMap.proj i
  have hL : (fun w : Fin k→ℂ => ∑ i,w i) = L := by
    funext w
    simp [L]
  have hSum : AnalyticAt ℂ (fun w : Fin k→ℂ => ∑ i,w i) z := by rw [hL]; exact L.analyticAt z
  unfold stageHolFactor
  simp_rw [div_eq_mul_inv]
  exact (((analyticAt_const.add hSum).mul analyticAt_const).mul analyticAt_const).pow _

private theorem stageHolFactor_joint_continuous {k : ℕ} {P : Type*} [TopologicalSpace P]
    (M : ℕ) (ε : ℝ) {s : P→ℝ} (hS : Continuous s) :
    Continuous (fun w : P×(Fin k→ℂ) => stageHolFactor M ε (s w.1) w.2) := by
  unfold stageHolFactor
  have hL : Continuous (fun w : P×(Fin k→ℂ) => ∑ i,w.2 i) :=
    continuous_finset_sum _ (fun i _ => (continuous_apply i).comp continuous_snd)
  have hsR : Continuous (fun w : P×(Fin k→ℂ) => ((k:ℝ)⁻¹+ε⁻¹)*s w.1) :=
    continuous_const.mul (hS.comp continuous_fst)
  have hS' := Complex.continuous_ofReal.comp hsR
  exact (((continuous_const.add hL).div_const (k:ℂ)).mul hS').pow _

private theorem norm_stageHolFactor {k : ℕ} (M : ℕ) {ε s : ℝ}
    (hε : 0<ε) (hs : 0≤s) (z : Fin k→ℂ) :
    ‖stageHolFactor M ε s z‖ =
      (‖(1+∑ i,z i)/(k:ℂ)‖*((k:ℝ)⁻¹+ε⁻¹)*s)^(M*k) := by
  have hQ : 0≤((k:ℝ)⁻¹+ε⁻¹)*s := by positivity
  unfold stageHolFactor
  rw [norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hQ,mul_assoc]

/-- Pass from the genuine common-regulator angular envelopes to one
scalar stage with the actual unnormalized polynomial factors. The
quantitative bound holds for every regulator, not merely a sequence
along which a limit happened to be taken. -/
theorem actual_stage_from_normalized_envelopes {k : ℕ} {P : Type*} [TopologicalSpace P]
    {A : Set (Fin k→ℝ)} (hA : IsOpen A) (hS : ∀ x∈A,∀ y : Fin k→ℝ,(∀ i,|y i|≤|x i|) → y∈A)
    (M : ℕ) {s : P→ℝ} (hsc : Continuous s) (hs : ∀ p,0≤s p) (R : P→(Fin k→ℝ)→ℂ)
    (G : ℝ→P→(Fin k→ℂ)→ℂ)
    (hG : ∀ ε,0<ε → ∀ p, AnalyticOnNhd ℂ (G ε p) (rightArgumentDomain A))
    (hC : ∀ ε,0<ε → ContinuousOn (fun w : P×(Fin k→ℂ) => G ε w.1 w.2)
      ((univ : Set P) ×ˢ rightArgumentDomain A))
    (hReal : ∀ ε,0<ε → ∀ p x, realPoint x∈shiftedRegulatedChart A ε →
      stageHolFactor M ε (s p) (realPoint x)*G ε p (addCommonRealGap (-ε) (realPoint x))=R p x)
    {C : ℝ} (hBound : ∀ ε,0<ε → ∀ p z, z∈rightArgumentDomain A → ‖G ε p z‖≤C) :
    ∃ W : P→(Fin k→ℂ)→ℂ,
      (∀ p, AnalyticOnNhd ℂ (W p) (rightArgumentDomain A)) ∧
      ContinuousOn (fun w : P×(Fin k→ℂ) => W w.1 w.2) ((univ : Set P) ×ˢ rightArgumentDomain A) ∧
      (∀ p x, realPoint x∈rightArgumentDomain A → W p (realPoint x)=R p x) ∧
      ∀ ε,0<ε → ∀ p z, z∈rightArgumentDomain A →
        ‖W p (addCommonRealGap ε z)‖ ≤ C *
          (‖(1+∑ i,addCommonRealGap ε z i)/(k:ℂ)‖*((k:ℝ)⁻¹+ε⁻¹)*s p)^(M*k) := by
  let H (ε : ℝ) (p : P) (z : Fin k→ℂ) :=
    stageHolFactor M ε (s p) z*G ε p (addCommonRealGap (-ε) z)
  have hH (ε : ℝ) (hε : 0<ε) (p : P) :
      AnalyticOnNhd ℂ (H ε p) (shiftedRegulatedChart A ε) :=
    fun z hz => (stageHolFactor_analytic M ε (s p) z).mul
      (((hG ε hε p) (addCommonRealGap (-ε) z) hz).comp (addCommonRealGap_analytic (-ε) z))
  have hHc (ε : ℝ) (hε : 0<ε) :
      ContinuousOn (fun w : P×(Fin k→ℂ) => H ε w.1 w.2)
        ((univ : Set P) ×ˢ shiftedRegulatedChart A ε) := by
    have hL := stageHolFactor_joint_continuous (k := k) M ε hsc
    let J (w : P×(Fin k→ℂ)) := (w.1,addCommonRealGap (-ε) w.2)
    have hJ : Continuous J := continuous_fst.prodMk ((addCommonRealGap_continuous (-ε)).comp continuous_snd)
    have hJm : MapsTo J ((univ : Set P) ×ˢ shiftedRegulatedChart A ε)
        ((univ : Set P) ×ˢ rightArgumentDomain A) := fun w hw => ⟨mem_univ _,hw.2⟩
    exact hL.continuousOn.mul ((hC ε hε).comp hJ.continuousOn hJm)
  obtain ⟨W,hW,hWc,hE⟩ := actual_common_regulator_gluing hA hS R H hH hHc hReal
  refine ⟨W,hW,hWc,?_,?_⟩
  · intro p x hx
    obtain ⟨ε,hε,hz⟩ := rightArgument_exists_positive_regulator hA hx
    exact (hE ε hε p hz).trans (hReal ε hε p x hz)
  · intro ε hε p z hz
    have hInv : addCommonRealGap (-ε) (addCommonRealGap ε z)=z := by
      simpa only [neg_neg] using addCommonRealGap_inv (-ε) z
    have hshift : addCommonRealGap ε z∈shiftedRegulatedChart A ε := by
      change addCommonRealGap (-ε) (addCommonRealGap ε z)∈rightArgumentDomain A
      rwa [hInv]
    rw [hE ε hε p hshift]
    change ‖stageHolFactor M ε (s p) (addCommonRealGap ε z)*
      G ε p (addCommonRealGap (-ε) (addCommonRealGap ε z))‖ ≤ _
    rw [hInv,norm_mul,norm_stageHolFactor M hε (hs p),mul_comm C]
    have hp : 0≤s p := hs p
    exact mul_le_mul_of_nonneg_left (hBound ε hε p z hz) (by positivity)

#print axioms actual_stage_from_normalized_envelopes
end OSWPointJetsComplex


noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace OSWActualAngleSolid

def angularHardBox (θ : ℝ) (k : ℕ) : Set (Fin k→ℝ) :=
  {w | ∀ i, w i∈Icc (-θ) θ}

private theorem angleBox_isClosed (θ : ℝ) (k : ℕ) : IsClosed (angularHardBox θ k) := by
  have e : angularHardBox θ k = ⋂ i : Fin k, (fun w : Fin k→ℝ => w i) ⁻¹' Icc (-θ) θ := by
    ext w
    simp [angularHardBox]
  rw [e]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)

private theorem angleBox_convex (θ : ℝ) (k : ℕ) : Convex ℝ (angularHardBox θ k) := by
  intro x hx y hy a b ha hb hab i
  exact (convex_Icc (-θ) θ) (hx i) (hy i) ha hb hab

private theorem hardBox_paste {θ : ℝ} {k : ℕ} (s : TimeCut k) {l : Fin s.left→ℝ}
    {c : ℝ} {r : Fin s.right→ℝ} (hl : l∈angularHardBox θ s.left) (hc : c∈Icc (-θ) θ)
    (hr : r∈angularHardBox θ s.right) : s.paste l c r∈angularHardBox θ k := by
  intro i
  have e : Fin.cast s.arity (Fin.cast s.arity.symm i)=i := by simp
  rw [←e]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) (Fin.cast s.arity.symm i)
  · rw [TimeCut.paste_left]
    exact abs_le.mp (by rw [abs_neg]; exact abs_le.mpr (hl j.rev))
  · refine Fin.cases ?_ (fun j => ?_) j
    · rwa [TimeCut.paste_middle]
    · simpa only [TimeCut.paste_right] using hr j

private theorem hardBox_state_from_diagonal {θ : ℝ} {m : ℕ} {w : Fin m→ℝ}
    (h : actualDoubleAngle m w∈angularHardBox θ (m+(m+1))) : w∈angularHardBox θ m := by
  intro i
  let s : TimeCut (m+(m+1)) := ⟨m,m,rfl⟩
  have e := h (Fin.cast s.arity (Fin.natAdd m i.succ))
  change s.paste w 0 w (Fin.cast s.arity (Fin.natAdd s.left i.succ))∈Icc (-θ) θ at e
  rwa [TimeCut.paste_right] at e

theorem actualClosedAngleStage_hardBox {θ : ℝ} (hθ : 0≤θ) (N k : ℕ) :
    actualClosedAngleStage θ N k⊆angularHardBox θ k := by
  have h0 (k : ℕ) : (0:Fin k→ℝ)∈angularHardBox θ k := by
    intro i
    exact ⟨neg_nonpos.mpr hθ,hθ⟩
  induction N generalizing k with
  | zero =>
    intro w hw
    change w=0 at hw
    exact hw.symm ▸ h0 k
  | succ N ih =>
    by_cases hk : k=0
    · intro w hw
      subst k
      have e : w=0 := Subsingleton.elim _ _
      exact e.symm ▸ h0 0
    · rw [actualClosedAngleStage,if_neg hk]
      apply closure_minimal ?_ (angleBox_isClosed θ k)
      apply convexHull_min ?_ (angleBox_convex θ k)
      rintro w ⟨s,l,c,r,hl,hc,hr,rfl⟩
      exact hardBox_paste s (hardBox_state_from_diagonal (ih _ hl)) hc
        (hardBox_state_from_diagonal (ih _ hr))

private theorem openInsideHardBox_strict {θ : ℝ} {k : ℕ} {A : Set (Fin k→ℝ)}
    (hA : IsOpen A) (hB : A⊆angularHardBox θ k) {x : Fin k→ℝ} (hx : x∈A) (i : Fin k) :
    |x i|<θ := by
  let L (s : ℝ) : Fin k→ℝ := x+angularAxis i s
  have hC : Continuous L := by
    apply continuous_pi
    intro j
    by_cases e : j=i
    · subst j
      simp only [L,Pi.add_apply,angularAxis,if_pos rfl]
      exact continuous_const.add continuous_id
    · simp only [L,Pi.add_apply,angularAxis,if_neg e,add_zero]
      exact continuous_const
  have hZ : L 0=x := by
    funext j
    by_cases e : j=i <;> simp [L,angularAxis,e]
  have hN : L ⁻¹' A∈𝓝 (0:ℝ) := hC.continuousAt.preimage_mem_nhds
    (hA.mem_nhds (hZ.symm ▸ hx))
  obtain ⟨e,he,hE⟩ := Metric.mem_nhds_iff.mp hN
  have hP : (e/2:ℝ)∈Metric.ball 0 e := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos (by positivity : 0<e/2)]
    linarith
  have hM : (-e/2:ℝ)∈Metric.ball 0 e := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_neg (by linarith : -e/2<0)]
    linarith
  have hU : (x i+e/2)∈Icc (-θ) θ := by
    simpa [L,angularAxis] using hB (hE hP) i
  have hD : (x i+-e/2)∈Icc (-θ) θ := by
    simpa [L,angularAxis] using hB (hE hM) i
  exact abs_lt.mpr ⟨by linarith [hD.1],by linarith [hU.2]⟩

theorem actual_open_cut_strict_coordinate_angles {θ : ℝ} (hθ : 0≤θ) {N k : ℕ}
    (s : TimeCut k) {w : Fin k→ℝ} (hw : w∈actualOpenCutAnglesOf θ N s) :
    ∀ i, |w i|<θ := by
  apply openInsideHardBox_strict (actualOpenCutAnglesOf_open θ N s) ?_ hw
  intro z hz
  simp only [actualOpenCutAnglesOf,mem_inter_iff,mem_preimage,TimeCut.leftAngleCLM_apply,
    TimeCut.middleAngleCLM_apply,TimeCut.rightAngleCLM_apply] at hz
  rw [←s.paste_parts z]
  apply hardBox_paste s ?_ (Ioo_subset_Icc_self hz.1.2) ?_
  · have hh : s.leftPart z ∈ actualClosedStateAngle θ N s.left := interior_subset hz.1.1
    exact hardBox_state_from_diagonal (actualClosedAngleStage_hardBox hθ N _ hh)
  · have hh : s.rightPart z ∈ actualClosedStateAngle θ N s.right := interior_subset hz.2
    exact hardBox_state_from_diagonal (actualClosedAngleStage_hardBox hθ N _ hh)

theorem actual_open_cut_origin {θ : ℝ} (hθ : 0<θ) {N k : ℕ} (hN : 0<N) (s : TimeCut k) :
    (0:Fin k→ℝ)∈actualOpenCutAnglesOf θ N s := by
  have hL : s.leftPart (0:Fin k→ℝ)=0 := by funext j; simp [TimeCut.leftPart]
  have hM : s.middlePart (0:Fin k→ℝ)=0 := rfl
  have hR : s.rightPart (0:Fin k→ℝ)=0 := rfl
  simp only [actualOpenCutAnglesOf,mem_inter_iff,mem_preimage,TimeCut.leftAngleCLM_apply,
    TimeCut.middleAngleCLM_apply,TimeCut.rightAngleCLM_apply,hL,hM,hR]
  exact ⟨⟨actualClosedStateAngle_origin_interior hθ hN _,⟨by linarith,hθ⟩⟩,
    actualClosedStateAngle_origin_interior hθ hN _⟩

#print axioms actualClosedAngleStage_hardBox
#print axioms actual_open_cut_strict_coordinate_angles
#print axioms actual_open_cut_origin
end OSWActualAngleSolid

noncomputable section
open Set Filter Complex
open scoped Topology BigOperators
open OSWActualAngleSolid OSWPhysicalChartGlue OSWGaussianTube
namespace OSWPointJetsComplex

private theorem solid_state_angle (θ : ℝ) (N m : ℕ) :
    CoordinateSolid (actualClosedStateAngle θ N m) := by
  intro z hz w hw
  apply actualClosedAngleStage_solid θ N (m+(m+1)) _ hz
  exact paste_abs_domination (TimeCut.mk m m rfl) hw (le_refl |(0:ℝ)|) hw

private theorem solid_actual_cut_angles {k : ℕ} (θ : ℝ) (N : ℕ) (s : TimeCut k) :
    CoordinateSolid (actualOpenCutAnglesOf θ N s) := by
  intro x hx y hy
  simp only [actualOpenCutAnglesOf,mem_inter_iff,mem_preimage,TimeCut.leftAngleCLM_apply,
    TimeCut.middleAngleCLM_apply,TimeCut.rightAngleCLM_apply] at hx ⊢
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply coordinateSolid_interior (solid_state_angle θ N s.left) _ hx.1.1
    intro i
    simpa only [TimeCut.leftPart,abs_neg] using hy (Fin.cast s.arity (Fin.castAdd (s.right+1) i.rev))
  · apply abs_lt.mp
    exact (hy (Fin.cast s.arity (Fin.natAdd s.left (0:Fin (s.right+1))))).trans_lt (abs_lt.mpr hx.1.2)
  · apply coordinateSolid_interior (solid_state_angle θ N s.right) _ hx.2
    intro i
    exact hy (Fin.cast s.arity (Fin.natAdd s.left i.succ))

private theorem stageHolFactor_ne_zero {k : ℕ} (hk : 0<k) (M : ℕ) {e s : ℝ} (he : 0<e)
    (hs : 0<s) {z : Fin k→ℂ} (hz : ∀ i,0<(z i).re) : stageHolFactor M e s z≠0 := by
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have h₁ : (1+∑ i,z i:ℂ).re>0 := by
    have e : (∑ i,z i).re = ∑ i,(z i).re := map_sum Complex.reCLM _ _
    rw [Complex.add_re,Complex.one_re,e]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hz i).le)
  have h₂ : (1+∑ i,z i:ℂ)≠0 := by
    intro e; simp only [e,Complex.zero_re,lt_self_iff_false] at h₁
  have h₃ : 0<((k:ℝ)⁻¹+e⁻¹)*s := by positivity
  unfold stageHolFactor
  exact pow_ne_zero _ (mul_ne_zero (div_ne_zero h₂ (by exact_mod_cast hk.ne')) (by exact_mod_cast h₃.ne'))

private theorem bound_angle_log_norm {d : ℕ} {v : RealLog d} {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀ i,|v i|≤θ) : ‖v‖≤Real.sqrt ((d:ℝ)*θ^2) := by
  have h : 0≤(d:ℝ)*θ^2 := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt h,PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _ : Fin d,θ^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hV i) _
    _ = _ := by simp [nsmul_eq_mul]

/-- From the genuine physical cut functions of the next stage,
with their common normalized bound, form the unique jointly
continuous holomorphic extension and retain the same sharp bound
at every common regulator. The angle chart is exactly C^(N+1),
not a selected smaller sector. -/
theorem actual_positive_next_stage_envelope {N k : ℕ} (hN : 0<N) (hk : 0<k) {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] (M : ℕ)
    (s : P→ℝ) (hsc : Continuous s) (hs : ∀ p,0<s p)
    (R : P→(Fin k→ℝ)→ℂ)
    (K : TimeCut k→P→(Fin k→ℂ)→ℂ)
    (hK : ∀ j p,DifferentiableOn ℂ (K j p) (rightArgumentDomain (actualOpenCutAnglesOf (Real.pi/2) N j)))
    (hC : ∀ j,ContinuousOn (fun w : P×(Fin k→ℂ) => K j w.1 w.2)
      ((univ : Set P)×ˢ rightArgumentDomain (actualOpenCutAnglesOf (Real.pi/2) N j)))
    (hReal : ∀ j p x,(∀ i,0<x i) → K j p (realPoint x)=R p x)
    {C : ℝ} (hC₀ : 0≤C)
    (hB : ∀ j p e,0<e → ∀ z,z∈rightArgumentDomain (actualOpenCutAnglesOf (Real.pi/2) N j) →
      ‖K j p (addCommonRealGap e z)‖≤C*
        (‖(1+∑ i,addCommonRealGap e z i)/(k:ℂ)‖*((k:ℝ)⁻¹+e⁻¹)*s p)^(M*k)) :
    let A := interior (actualClosedAngleStage (Real.pi/2) (N+1) k)
    ∃ W : P→(Fin k→ℂ)→ℂ,
      (∀ p,AnalyticOnNhd ℂ (W p) (rightArgumentDomain A)) ∧
      ContinuousOn (fun w : P×(Fin k→ℂ) => W w.1 w.2) ((univ : Set P)×ˢ rightArgumentDomain A) ∧
      (∀ p x,realPoint x∈rightArgumentDomain A → W p (realPoint x)=R p x) ∧
      ∀ e,0<e → ∀ p z,z∈rightArgumentDomain A →
        ‖W p (addCommonRealGap e z)‖≤C*
          (‖(1+∑ i,addCommonRealGap e z i)/(k:ℂ)‖*((k:ℝ)⁻¹+e⁻¹)*s p)^(M*k) := by
  classical
  let A := interior (actualClosedAngleStage (Real.pi/2) (N+1) k)
  let θ : ℝ := Real.pi/2
  let j₀ := TimeCut.ofIndex (⟨0,hk⟩:Fin k)
  let Q (j : TimeCut k) := realAngleEuclidean k '' actualOpenCutAnglesOf θ N j
  let D (j : TimeCut k) := rightArgumentDomain (actualOpenCutAnglesOf θ N j)
  have hQopen (j : TimeCut k) : IsOpen (Q j) :=
    (realAngleEuclidean k).toHomeomorph.isOpenMap _ (actualOpenCutAnglesOf_open _ _ _)
  have hQcv (j : TimeCut k) : Convex ℝ (Q j) :=
    (actualOpenCutAnglesOf_convex _ _ _).linear_image (realAngleEuclidean k).toLinearEquiv.toLinearMap
  have hQ₀ (j : TimeCut k) : (0:RealLog k)∈Q j :=
    ⟨0,actual_open_cut_origin (by positivity) hN j,map_zero _⟩
  have hQang (j : TimeCut k) (x : RealLog k) (hx : x∈Q j) (i : Fin k) : |x i|<θ := by
    obtain ⟨x,hx,rfl⟩ := hx
    exact actual_open_cut_strict_coordinate_angles (by positivity) j hx i
  have hQrad (j : TimeCut k) (x : RealLog k) (hx : x∈Q j) :
      ‖x‖≤Real.sqrt ((k:ℝ)*θ^2) :=
    bound_angle_log_norm (by positivity) (fun i => (hQang j x hx i).le)
  have hD (j : TimeCut k) : D j=rightGapChart (Q j) :=
    (exact_individual_physical_cut (N:=N) j).symm
  let g (e : ℝ) (p : P) (x : RealLog k) :=
    R p (fun i => Real.exp (x i)+e) /
      stageHolFactor M e (s p) (realPoint (fun i => Real.exp (x i)+e))
  have hG (e : ℝ) (he : 0<e) : ∃ V : P→(Fin k→ℂ)→ℂ,
      (∀ p,AnalyticOnNhd ℂ (V p) (rightArgumentDomain A)) ∧
      ContinuousOn (fun w : P×(Fin k→ℂ) => V w.1 w.2) ((univ : Set P) ×ˢ rightArgumentDomain A) ∧
      (∀ p x,V p (fun i => ((Real.exp (x i):ℝ):ℂ))=g e p x) ∧
      ∀ p z,z∈rightArgumentDomain A→‖V p z‖≤C := by
    let V (j : TimeCut k) (p : P) (z : Fin k→ℂ) :=
      K j p (addCommonRealGap e z) / stageHolFactor M e (s p) (addCommonRealGap e z)
    have hShift (j : TimeCut k) : MapsTo (addCommonRealGap e) (D j) (D j) :=
      fun _ hz => addCommonRealGap_rightArgument (solid_actual_cut_angles θ N j) he.le hz
    have hVa (j : TimeCut k) (p : P) : DifferentiableOn ℂ (V j p) (rightGapChart (Q j)) := by
      rw [←hD]
      intro z hz
      have hn := stageHolFactor_ne_zero hk M he (hs p) (hShift j hz).1
      have hAnalyticShift : DifferentiableOn ℂ (addCommonRealGap e) (D j) :=
        fun z _ => (addCommonRealGap_analytic e z).differentiableAt.differentiableWithinAt
      have hNum : DifferentiableOn ℂ (K j p ∘ addCommonRealGap e) (D j) :=
        (hK j p).comp hAnalyticShift (hShift j)
      have hDen : DifferentiableWithinAt ℂ (stageHolFactor M e (s p) ∘ addCommonRealGap e) (D j) z :=
        ((stageHolFactor_analytic M e (s p) _).comp (addCommonRealGap_analytic e z)).differentiableAt.differentiableWithinAt
      unfold V
      simp only [div_eq_mul_inv]
      exact (hNum z hz).fun_mul (hDen.fun_inv hn)
    have hVj (j : TimeCut k) : ContinuousOn (fun w : P×(Fin k→ℂ) => V j w.1 w.2)
        ((univ : Set P) ×ˢ rightGapChart (Q j)) := by
      rw [←hD]
      let L (w : P×(Fin k→ℂ)) := (w.1,addCommonRealGap e w.2)
      have hL : Continuous L := continuous_fst.prodMk ((addCommonRealGap_continuous e).comp continuous_snd)
      have hLm : MapsTo L ((univ : Set P) ×ˢ D j) ((univ : Set P) ×ˢ D j) :=
        fun w hw => ⟨hw.1,hShift j hw.2⟩
      exact ((hC j).comp hL.continuousOn hLm).div
        (((stageHolFactor_joint_continuous (k:=k) M e hsc).comp hL).continuousOn)
        (fun w hw => stageHolFactor_ne_zero hk M he (hs w.1) (hShift j hw.2).1)
    have hVr (j : TimeCut k) (p : P) (x : RealLog k) :
        V j p (fun i => ((Real.exp (x i):ℝ):ℂ))=g e p x := by
      have hE : addCommonRealGap e (fun i => ((Real.exp (x i):ℝ):ℂ)) =
          realPoint (fun i => Real.exp (x i)+e) := by
        funext i
        exact (Complex.ofReal_add _ _).symm
      unfold V g
      rw [hE,hReal j p _ (fun i => add_pos (Real.exp_pos _) he)]
    have hVb (j : TimeCut k) (p : P) (z : Fin k→ℂ) (hz : z∈rightGapChart (Q j)) : ‖V j p z‖≤C := by
      rw [←hD] at hz
      have hn := stageHolFactor_ne_zero hk M he (hs p) (hShift j hz).1
      change ‖K j p (addCommonRealGap e z) / stageHolFactor M e (s p) (addCommonRealGap e z)‖≤C
      rw [norm_div,(div_le_iff₀ (norm_pos_iff.mpr hn)),norm_stageHolFactor M he (hs p).le]
      exact hB j p e he z hz
    obtain ⟨W,hWa,hWj,hWr,hWb,_⟩ :=
      actual_physical_cut_regulated_envelope j₀ Q hQopen hQcv hQ₀ hQang V (g e) hVa hVj hVr
        hC₀ (Real.sqrt_nonneg _) hQrad hVb
    have hEq : rightGapChart (⋃ j, Q j) = rightArgumentDomain A :=
      exact_next_physical_envelope hN hk
    rw [hEq] at hWa hWj hWb
    exact ⟨W,hWa,hWj,hWr,hWb⟩
  choose W hWa hWj hWr hWb using fun e : {e : ℝ // 0<e} => hG e.1 e.2
  let G (e : ℝ) : P→(Fin k→ℂ)→ℂ := if h : 0<e then W ⟨e,h⟩ else 0
  have hG₁ (e : ℝ) (he : 0<e) : G e=W ⟨e,he⟩ := by simp [G,he]
  apply actual_stage_from_normalized_envelopes isOpen_interior
    (coordinateSolid_interior (actualClosedAngleStage_solid _ _ _)) M hsc (fun p => (hs p).le) R G
  · intro e he
    rw [hG₁ e he]
    exact hWa _
  · intro e he
    rw [hG₁ e he]
    exact hWj _
  · intro e he p x hx
    let t : RealLog k := WithLp.toLp 2 (fun i : Fin k => Real.log (x i-e))
    have hxq : addCommonRealGap (-e) (realPoint x)∈rightArgumentDomain A := hx
    have hX (i : Fin k) : 0<x i-e := by
      have hh := hxq.1 i
      simpa [addCommonRealGap,realPoint,sub_eq_add_neg] using hh
    have ht (i : Fin k) : Real.exp (t i)=x i-e := Real.exp_log (hX i)
    have hShiftEq : addCommonRealGap (-e) (realPoint x) = fun i => ((Real.exp (t i):ℝ):ℂ) := by
      funext i
      rw [ht]
      simp [addCommonRealGap,realPoint,Complex.ofReal_sub,sub_eq_add_neg]
    have hEq : (fun i => Real.exp (t i)+e)=x := by
      funext i
      simp only [ht,sub_add_cancel]
    have hxP (i : Fin k) : 0<(realPoint x i).re := by
      change 0<x i
      linarith [hX i]
    rw [hG₁ e he,hShiftEq,hWr ⟨e,he⟩ p t]
    unfold g
    rw [hEq]
    field_simp [stageHolFactor_ne_zero hk M he (hs p) hxP]
  · intro e he
    rw [hG₁ e he]
    exact hWb _

#print axioms actual_positive_next_stage_envelope
end OSWPointJetsComplex
noncomputable section
open Set Filter Complex
open scoped Topology BigOperators
open OSWActualAngleSolid OSWPhysicalChartGlue OSWGaussianTube
namespace OSWPointJetsComplex

/-- Close the first positive stage using analytic data only on
true center axes. Its real trace is the same actual common shifted
Schwinger value as in all later stages. -/
theorem first_OS_stage_from_normalized_axes {k : ℕ} (hk : 0<k) {P : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] (M : ℕ)
    (s : P→ℝ) (hsc : Continuous s) (hs : ∀ p,0<s p)
    (R : P→(Fin k→ℝ)→ℂ)
    (A : ℝ→Fin k→P→RealLog k→ℂ→ℂ) {C : ℝ} (hC : 0≤C)
    (hReal : ∀ e,0<e → ∀ i p (x : RealLog k),
      A e i p x (x i:ℂ)=R p (fun j => Real.exp (x j)+e) /
        stageHolFactor M e (s p) (realPoint (fun j => Real.exp (x j)+e)))
    (hIgnore : ∀ e,0<e → ∀ i p x y z,(∀ j : Fin k,j≠i → x j=y j) → A e i p x z=A e i p y z)
    (hA : ∀ e,0<e → ∀ i p x,DifferentiableOn ℂ (A e i p x) {z | |z.im|<Real.pi/2})
    (hCont : ∀ e,0<e → ∀ (i : Fin k) (p : P) (a : ℝ), |a|<Real.pi/2 →
      Continuous (fun x : RealLog k => A e i p x ((x i:ℂ)+(a:ℂ)*I)))
    (hG : ∀ e,0<e → ∀ x : RealLog k,
      Continuous (fun p => R p (fun j => Real.exp (x j)+e) /
        stageHolFactor M e (s p) (realPoint (fun j => Real.exp (x j)+e))))
    (hNorm : ∀ e,0<e → ∀ i p x z, |z.im|<Real.pi/2 → ‖A e i p x z‖≤C) :
    let U := interior (actualClosedAngleStage (Real.pi/2) 1 k)
    ∃ W : P→(Fin k→ℂ)→ℂ,
      (∀ p,AnalyticOnNhd ℂ (W p) (rightArgumentDomain U)) ∧
      ContinuousOn (fun w : P×(Fin k→ℂ) => W w.1 w.2) ((univ : Set P) ×ˢ rightArgumentDomain U) ∧
      (∀ p x,realPoint x∈rightArgumentDomain U → W p (realPoint x)=R p x) ∧
      ∀ e,0<e → ∀ p z,z∈rightArgumentDomain U →
        ‖W p (addCommonRealGap e z)‖≤C*
          (‖(1+∑ i,addCommonRealGap e z i)/(k:ℂ)‖*((k:ℝ)⁻¹+e⁻¹)*s p)^(M*k) := by
  classical
  let U := interior (actualClosedAngleStage (Real.pi/2) 1 k)
  let B := openAxisLogSeed (Real.pi/2) k
  let g (e : ℝ) (p : P) (x : RealLog k) := R p (fun j => Real.exp (x j)+e) /
    stageHolFactor M e (s p) (realPoint (fun j => Real.exp (x j)+e))
  have hRad (x : RealLog k) (hx : x∈B) : ‖x‖≤Real.sqrt ((k:ℝ)*(Real.pi/2)^2) := by
    obtain ⟨i,hi,hh⟩ := hx
    apply bound_angle_log_norm (by positivity)
    intro j
    by_cases h : j=i
    · exact h.symm ▸ hh.le
    · rw [hi j h,abs_zero]
      positivity
  have hV (e : ℝ) (he : 0<e) : ∃ V : P→(Fin k→ℂ)→ℂ,
      (∀ p,AnalyticOnNhd ℂ (V p) (rightArgumentDomain U)) ∧
      ContinuousOn (fun w : P×(Fin k→ℂ) => V w.1 w.2) ((univ : Set P) ×ˢ rightArgumentDomain U) ∧
      (∀ p x,V p (fun i => ((Real.exp (x i):ℝ):ℂ))=g e p x) ∧
      ∀ p z,z∈rightArgumentDomain U→‖V p z‖≤C := by
    obtain ⟨F,hF,hE,hB,hJ⟩ := actual_first_center_envelope hk (by positivity)
      (openAxisLogSeed_origin_exact (by positivity) hk) (A e) (g e) (hReal e he)
      (hIgnore e he) (hA e he) (hCont e he) (hG e he)
      hC (Real.sqrt_nonneg _) hRad (hNorm e he)
    obtain ⟨hA',hC',hEq,hN'⟩ := physical_time_envelope_transport B F hF hJ (g e) hE hB
    have hDom : rightGapChart B=rightArgumentDomain U := exact_first_physical_envelope hk
    rw [hDom] at hA' hC' hN'
    exact ⟨_,hA',hC',hEq,hN'⟩
  choose W hWa hWj hWr hWb using fun e : {e : ℝ // 0<e} => hV e.1 e.2
  let G (e : ℝ) : P→(Fin k→ℂ)→ℂ := if h : 0<e then W ⟨e,h⟩ else 0
  have hG₁ (e : ℝ) (he : 0<e) : G e=W ⟨e,he⟩ := by simp [G,he]
  apply actual_stage_from_normalized_envelopes isOpen_interior
    (coordinateSolid_interior (actualClosedAngleStage_solid _ _ _)) M hsc (fun p => (hs p).le) R G
  · intro e he
    rw [hG₁ e he]
    exact hWa _
  · intro e he
    rw [hG₁ e he]
    exact hWj _
  · intro e he p x hx
    let t : RealLog k := WithLp.toLp 2 (fun i : Fin k => Real.log (x i-e))
    have hxq : addCommonRealGap (-e) (realPoint x)∈rightArgumentDomain U := hx
    have hX (i : Fin k) : 0<x i-e := by
      have hh := hxq.1 i
      simpa [addCommonRealGap,realPoint,sub_eq_add_neg] using hh
    have ht (i : Fin k) : Real.exp (t i)=x i-e := Real.exp_log (hX i)
    have hShiftEq : addCommonRealGap (-e) (realPoint x) = fun i => ((Real.exp (t i):ℝ):ℂ) := by
      funext i
      rw [ht]
      simp [addCommonRealGap,realPoint,sub_eq_add_neg]
    have hEq : (fun i => Real.exp (t i)+e)=x := by
      funext i
      simp only [ht,sub_add_cancel]
    have hxP (i : Fin k) : 0<(realPoint x i).re := by
      change 0<x i
      linarith [hX i]
    rw [hG₁ e he,hShiftEq,hWr ⟨e,he⟩ p t]
    unfold g
    rw [hEq]
    field_simp [stageHolFactor_ne_zero hk M he (hs p) hxP]
  · intro e he
    rw [hG₁ e he]
    exact hWb _

#print axioms first_OS_stage_from_normalized_axes
end OSWPointJetsComplex

noncomputable section
open Set Filter Complex
open scoped Topology NNReal InnerProductSpace BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open OSWActualAngleSolid OSWPhysicalChartGlue OSWFullFirstGap
namespace OSWPointJetsComplex
open OSWActualStageProbe

private theorem diagonalTime_real_projection {n : ℕ} (a : ℝ) (z : Fin n→ℂ) :
    (fun i => (stateDiagonalTime a z i).re) =
      Fin.append (fun i : Fin n => (z i.rev).re) (Fin.cons a (fun j : Fin n => (z j).re)) := by
  rw [stateDiagonalTime_eq]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [independentCutTime,Fin.append_left,stage_star_re]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [independentCutTime,Fin.append_right,Fin.cons_zero,Complex.ofReal_re]
    · simp only [independentCutTime,Fin.append_right,Fin.cons_succ]

private theorem positive_realPoint_stateAngles {n : ℕ} (t : Fin n→ℝ) (ht : ∀ i,0<t i) :
    realPoint t∈stateAngles 1 n := by
  refine ⟨fun i => ht i,?_⟩
  have h : (fun i => (realPoint t i).arg)=(0:Fin n→ℝ) := by
    funext i
    exact Complex.arg_ofReal_of_nonneg (ht i).le
  rw [h]
  exact actualClosedStateAngle_origin_interior (by positivity) (by decide) n

private theorem two_stage_prefactor_to_first (C : ℝ) (B k : ℕ) :
    stageEnvelope C B k 2 = stageEnvelope ((2:ℝ)^B*C) B k 1 := by
  unfold stageEnvelope
  rw [mul_pow,←pow_mul,Nat.mul_one,show B*k*2=B*k+B*k by ring,pow_add]
  ring

/-- The exact all-arity initial complex ray estimate, taking the old
functions' real projections only in the Hilbert diagonal bound.
No old-stage complex analyticity or open real-only base is assumed.
The cost of this reuse is one uniform change of the arity constant. -/
theorem actual_first_axis_budget_from_real {F : ScalarFamily} (h : ReflectedOSTimeData F)
    {m n : ℕ} {C : ℝ} (hC : 0≤C) (B M : ℕ)
    (R : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℝ)→ℂ)
    (old : ∀ d,0<d → ∀ x (t : Fin d→ℝ),(∀ i,0<t i) → ∀ e:ℝ,0<e →
      ‖R d x (fun i => t i+e)‖≤C^d*(d:ℝ)^(B*d)*
        (((1+∑ i,(t i+e))/(d:ℝ))*regulator d e*(1+‖x‖))^(M*d))
    (u : ℝ≥0→(Fin m→ℝ)→Hilb h) (v : ℝ≥0→(Fin n→ℝ)→Hilb h)
    (hU : ∀ t,(∀ i,0<t i) → ∀ a s : ℝ≥0,0<a → u (a+s) t=intrinsicT h s (u a t))
    (hV : ∀ t,(∀ i,0<t i) → ∀ a s : ℝ≥0,0<a → v (a+s) t=intrinsicT h s (v a t))
    (x : Fin m→SpatialGap) (cₓ : SpatialGap) (y : Fin n→SpatialGap)
    (hL : ∀ a : ℝ≥0,0<a → ∀ t : Fin m→ℝ,(∀ i,0<t i) →
      inner ℂ (u a t) (u a t) = R (m+(m+1)) (independentCutSpace x 0 x)
        (Fin.append (fun i : Fin m => t i.rev) (Fin.cons (2*(a:ℝ)) t)))
    (hR : ∀ a : ℝ≥0,0<a → ∀ t : Fin n→ℝ,(∀ i,0<t i) →
      inner ℂ (v a t) (v a t) = R (n+(n+1)) (independentCutSpace y 0 y)
        (Fin.append (fun i : Fin n => t i.rev) (Fin.cons (2*(a:ℝ)) t)))
    {e : ℝ} (he : 0<e) (l : Fin m→ℝ) (r : Fin n→ℝ) {c : ℂ} (hc : 0<c.re)
    (hl : ∀ i,0<l i) (hr : ∀ i,0<r i) :
    let k := m+(n+1)
    let Z := addCommonRealGap e (independentCutTime (realPoint l) c (realPoint r))
    ‖fullGap h (fun a => u a (fun i => l i+e)) (fun a => v a (fun i => r i+e)) (c+(e:ℂ))‖ ≤
      stageEnvelope ((2:ℝ)^B*C) B k 1 *
        (‖(1+∑ i,Z i)/(k:ℂ)‖*regulator k e*(1+‖independentCutSpace x cₓ y‖))^(M*k) := by
  let J (k : ℕ) (x : Fin k→SpatialGap) (z : Fin k→ℂ) := R k x (fun i => (z i).re)
  have hOld (d : ℕ) (hd : 0<d) (x : Fin d→SpatialGap) (q : ℝ) (hq : 0<q)
      (z : Fin d→ℂ) (hz : z∈stageAngles 1 d) :
      ‖J d x (addCommonRealGap q z)‖≤stageEnvelope C B d 1*
        (‖(1+∑ i,addCommonRealGap q z i)/(d:ℂ)‖*regulator d q*(1+‖x‖))^(M*d) := by
    have ht (i : Fin d) : 0<(z i).re := hz.1 i
    have h := old d hd x (fun i => (z i).re) ht q hq
    have se (i : Fin d) : (addCommonRealGap q z i).re=(z i).re+q := Complex.add_re _ _
    have hx : 0≤1+∑ i,((z i).re+q) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => (add_pos (ht i) hq).le)
    have hBase : (1+∑ i,((z i).re+q))/(d:ℝ)≤‖(1+∑ i,addCommonRealGap q z i)/(d:ℂ)‖ := by
      have hSum : (1+∑ i,addCommonRealGap q z i:ℂ).re=1+∑ i,((z i).re+q) := by
        rw [Complex.add_re,Complex.one_re,sumComplex_re]
        simp only [se]
      rw [norm_div,RCLike.norm_natCast,←hSum]
      exact div_le_div_of_nonneg_right (Complex.re_le_norm _) (Nat.cast_nonneg _)
    simp only [J,se]
    refine h.trans ?_
    have hc' : 0≤C^d*(d:ℝ)^(B*d) := by positivity
    have hD : 1≤(2:ℝ)^(B*d*1) := one_le_pow₀ (by norm_num)
    have hCoef : C^d*(d:ℝ)^(B*d) ≤ stageEnvelope C B d 1 := by
      unfold stageEnvelope
      exact le_mul_of_one_le_right hc' hD
    have hReg : 0≤regulator d q := by unfold regulator; positivity
    have hR₀ : 0≤((1+∑ i,((z i).re+q))/(d:ℝ))*regulator d q*(1+‖x‖) := by positivity
    have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBase hReg)
      (show 0≤1+‖x‖ by positivity)
    exact mul_le_mul hCoef (pow_le_pow_left₀ hR₀ hb _) (pow_nonneg hR₀ _) (by unfold stageEnvelope; positivity)
  let U (a : ℝ≥0) (z : Fin m→ℂ) := u a (fun i => (z i).re)
  let V (a : ℝ≥0) (z : Fin n→ℂ) := v a (fun i => (z i).re)
  have hu (z : Fin m→ℂ) (hz : z∈stateAngles 1 m) (a s : ℝ≥0) (ha : 0<a) :
      U (a+s) z=intrinsicT h s (U a z) := hU _ hz.1 a s ha
  have hv (z : Fin n→ℂ) (hz : z∈stateAngles 1 n) (a s : ℝ≥0) (ha : 0<a) :
      V (a+s) z=intrinsicT h s (V a z) := hV _ hz.1 a s ha
  have hLu (a : ℝ≥0) (ha : 0<a) (z : Fin m→ℂ) (hz : z∈stateAngles 1 m) :
      inner ℂ (U a z) (U a z)=J (m+(m+1)) (independentCutSpace x 0 x) (stateDiagonalTime (2*(a:ℝ)) z) := by
    unfold J U
    rw [diagonalTime_real_projection]
    exact hL a ha _ hz.1
  have hRv (a : ℝ≥0) (ha : 0<a) (z : Fin n→ℂ) (hz : z∈stateAngles 1 n) :
      inner ℂ (V a z) (V a z)=J (n+(n+1)) (independentCutSpace y 0 y) (stateDiagonalTime (2*(a:ℝ)) z) := by
    unfold J V
    rw [diagonalTime_real_projection]
    exact hR a ha _ hz.1
  have hh := actual_native_cut_step_bound h (N:=1) (by decide) hC B M J hOld U V hu hv
    x cₓ y hLu hRv he hc (positive_realPoint_stateAngles l hl) (positive_realPoint_stateAngles r hr)
  dsimp only at hh
  rw [two_stage_prefactor_to_first] at hh
  simpa only [U,V,addCommonRealGap,realPoint,Complex.add_re,Complex.ofReal_re] using hh

#print axioms actual_first_axis_budget_from_real
end OSWPointJetsComplex

noncomputable section
open Set Filter Complex
open scoped Topology InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open OSWActualAngleSolid OSWPhysicalChartGlue OSWFullFirstGap OSWGaussianTube
namespace OSWPointJetsComplex
open OSWActualStageProbe

private theorem pure_fullGap_joint {F : ScalarFamily} (h : ReflectedOSTimeData F)
    {P : Type*} [TopologicalSpace P] (U V : ℝ≥0→P→Hilb h)
    (hU : ∀ a,0<a → Continuous (U a)) (hV : ∀ a,0<a → Continuous (V a))
    (hU' : ∀ p a s,0<a → U (a+s) p=intrinsicT h s (U a p))
    (hV' : ∀ p a s,0<a → V (a+s) p=intrinsicT h s (V a p)) :
    ContinuousOn (fun (w : P × ℂ) => fullGap h (fun a => U a w.1) (fun a => V a w.1) w.2)
      ((univ : Set P) ×ˢ openHalf) := by
  intro w hw
  let a := chosenAnchor w.2
  have ha := chosenAnchor_pos (show 0<w.2.re from hw.2)
  have hwa := chosenAnchor_valid (show 0<w.2.re from hw.2)
  let Q (p : P × ℂ) := p.2-2*realComplex a
  have hcQ : Continuous Q := continuous_snd.sub continuous_const
  have hQa : Q w∈openHalf := by
    change 0<(w.2-2*realComplex a).re
    simpa [realComplex] using sub_pos.mpr hwa
  have hOp := ((intrinsicHol_operator_holomorphic h _ hQa).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hQa)).continuousAt.comp hcQ.continuousAt
  have hC : ContinuousAt (fun (p : P × ℂ) => inner ℂ (U a p.1) (intrinsicHol h (Q p) (V a p.1))) w :=
    (((hU a ha).comp continuous_fst).continuousAt).inner
    (hOp.clm_apply (((hV a ha).comp continuous_fst).continuousAt))
  apply (hC.congr ?_).continuousWithinAt
  filter_upwards [(isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).mem_nhds hwa] with p hp
  exact (fullGap_eq_of_anchor h (fun b => U b p.1) (fun b => V b p.1) (hU' p.1) (hV' p.1) ha
    (lt_of_le_of_lt (by positivity : 0≤2*(a:ℝ)) hp) hp).symm

private def axisMiddle {k : ℕ} (j : TimeCut k) : Fin k :=
  Fin.cast j.arity (Fin.natAdd j.left (0 : Fin (j.right+1)))

private def axisLeft {k : ℕ} (j : TimeCut k) (p : Fin k→ℝ) (i : Fin j.left) : ℝ :=
  p (Fin.cast j.arity (Fin.castAdd (j.right+1) i.rev))

private def axisRight {k : ℕ} (j : TimeCut k) (p : Fin k→ℝ) (i : Fin j.right) : ℝ :=
  p (Fin.cast j.arity (Fin.natAdd j.left i.succ))

private theorem axisMiddle_index {k : ℕ} (i : Fin k) : axisMiddle (TimeCut.ofIndex i) = i := by
  apply Fin.ext
  change i.val+0=i.val
  simp

private theorem axisLeft_off_middle {k : ℕ} (j : TimeCut k) (i : Fin j.left) :
    Fin.cast j.arity (Fin.castAdd (j.right+1) i.rev) ≠ axisMiddle j := by
  intro h
  have q := congrArg Fin.val h
  change i.rev.val=j.left+0 at q
  exact (Nat.ne_of_lt i.rev.isLt) (by simpa using q)

private theorem axisRight_off_middle {k : ℕ} (j : TimeCut k) (i : Fin j.right) :
    Fin.cast j.arity (Fin.natAdd j.left i.succ) ≠ axisMiddle j := by
  intro h
  have q := congrArg Fin.val h
  change j.left+(i.val+1)=j.left+0 at q
  omega

private def centerAxisTime {k : ℕ} (j : TimeCut k) (p : Fin k→ℝ) (c : ℂ) : Fin k→ℂ :=
  Function.update (realPoint p) (axisMiddle j) c

private theorem centerAxisTime_assemble {m n : ℕ} (p : Fin (m+(n+1))→ℝ) (c : ℂ) :
    let j : TimeCut (m+(n+1)) := ⟨m,n,rfl⟩
    independentCutTime (realPoint (axisLeft j p)) c (realPoint (axisRight j p))=centerAxisTime j p c := by
  classical
  let j : TimeCut (m+(n+1)) := ⟨m,n,rfl⟩
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · have hn : Fin.castAdd (n+1) a≠axisMiddle j := by simpa [j] using axisLeft_off_middle j a.rev
    simp only [independentCutTime,Fin.append_left,realPoint,Complex.conj_ofReal,centerAxisTime,
      Function.update_of_ne hn,axisLeft,Fin.rev_rev,Fin.cast_eq_self,j]
    exact Complex.conj_ofReal _
  · refine Fin.cases ?_ (fun b => ?_) b
    · simp [independentCutTime,centerAxisTime,axisMiddle,j]
    · have hn : Fin.natAdd m b.succ≠axisMiddle j := axisRight_off_middle j b
      simp only [independentCutTime,Fin.append_right,Fin.cons_succ,realPoint,centerAxisTime,
        Function.update_of_ne hn,axisRight,Fin.cast_eq_self,j]

private theorem exp_re_pos_on_axis {w : ℂ} (hw : |w.im|<Real.pi/2) : 0<(Complex.exp w).re := by
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hw))

private theorem nativeAxisRaw_real {F : ScalarFamily} (h : ReflectedOSTimeData F)
    (R : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℝ)→ℂ)
    (u : (m : ℕ)→ℝ≥0→(SpatialGap×(Fin m→SpatialGap))→(Fin m→ℝ)→Hilb h)
    (hAdvance : ∀ m (a s : ℝ≥0),0<a → ∀ p t,(∀ i,0<t i) → u m (a+s) p t=intrinsicT h s (u m a p t))
    (hG : ∀ m n (a : ℝ≥0),0<a → ∀ p q (t : Fin m→ℝ) (v : Fin n→ℝ),
      (∀ i,0<t i) → (∀ i,0<v i) →
      inner ℂ (u m a p t) (u n a q v) = R (m+(n+1)) (independentCutSpace p.2 (q.1-p.1) q.2)
          (Fin.append (fun i : Fin m => t i.rev) (Fin.cons (2*(a:ℝ)) v)))
    {k : ℕ} (j : TimeCut k) (p : Fin k→SpatialGap) (t : Fin k→ℝ) (ht : ∀ i,0<t i) :
    fullGap h (fun a => u j.left a (0,j.leftSpace p) (axisLeft j t))
      (fun a => u j.right a (j.middleSpace p,j.rightSpace p) (axisRight j t)) (t (axisMiddle j):ℂ)
      =R k p t := by
  rcases j with ⟨m,n,hk⟩
  subst k
  let j : TimeCut (m+(n+1)) := ⟨m,n,rfl⟩
  let l := axisLeft j t
  let r := axisRight j t
  let a : ℝ≥0 := ⟨t (axisMiddle j)/2,(div_pos (ht _) (by norm_num)).le⟩
  have ha : 0<a := by exact div_pos (ht _) (by norm_num)
  have he : 2*(a:ℝ)=t (axisMiddle j) := by change 2*(t (axisMiddle j)/2)=_; ring
  have hl : ∀ i,0<l i := fun _ => ht _
  have hr : ∀ i,0<r i := fun _ => ht _
  have htEq : Fin.append (fun i : Fin m => l i.rev) (Fin.cons (2*(a:ℝ)) r)=t := by
    funext q
    refine Fin.addCases (fun i => ?_) (fun i => ?_) q
    · simp only [Fin.append_left,l,axisLeft,Fin.rev_rev,Fin.cast_eq_self,j]
    · refine Fin.cases ?_ (fun x => ?_) i
      · simp only [Fin.append_right,Fin.cons_zero,he,axisMiddle,Fin.cast_eq_self,j]
      · simp only [Fin.append_right,Fin.cons_succ,r,axisRight,Fin.cast_eq_self,j]
  change fullGap h (fun a => u m a (0,j.leftSpace p) l)
    (fun a => u n a (j.middleSpace p,j.rightSpace p) r) (t (axisMiddle j):ℂ)=_
  rw [←he,fullGap_real_exact h _ _
    (fun a s ha => hAdvance m a s ha _ _ hl)
    (fun a s ha => hAdvance n a s ha _ _ hr) ha,hG m n a ha _ _ l r hl hr]
  rw [htEq,sub_zero,physical_space_cut_assemble p]

#print axioms pure_fullGap_joint
#print axioms centerAxisTime_assemble
#print axioms nativeAxisRaw_real
end OSWPointJetsComplex

noncomputable section
open Set Filter Complex
open scoped Topology InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open OSWActualAngleSolid OSWPhysicalChartGlue OSWFullFirstGap OSWGaussianTube
namespace OSWPointJetsComplex
open OSWActualStageProbe

private theorem centerAxisTime_continuous {k : ℕ} (j : TimeCut k) :
    Continuous (fun (w : (Fin k→ℝ) × ℂ) => centerAxisTime j w.1 w.2) := by
  apply continuous_pi
  intro i
  by_cases hi : i=axisMiddle j
  · subst i
    simpa only [centerAxisTime,Function.update_self] using
      (continuous_snd : Continuous (Prod.snd : (Fin k→ℝ) × ℂ → ℂ))
  · simpa only [centerAxisTime,Function.update_of_ne hi,realPoint,Function.comp_def] using
      Complex.continuous_ofReal.comp ((continuous_apply i).comp
        (continuous_fst : Continuous (Prod.fst : (Fin k→ℝ) × ℂ → (Fin k→ℝ))))

set_option maxHeartbeats 600000 in
/-- Close the first positive angular stage from the original sharp
real states and their real estimate, using only one complex physical
gap on each axis and the genuine common translation operator. -/
theorem actual_OS_first_stage_from_real {F : ScalarFamily} (h : ReflectedOSTimeData F)
    {C : ℝ} (hC : 0≤C) (B M : ℕ)
    (R : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℝ)→ℂ)
    (hR : ∀ k t,(∀ i,0<t i) → Continuous (fun x => R k x t))
    (old : ∀ d,0<d → ∀ x (t : Fin d→ℝ),(∀ i,0<t i) → ∀ e:ℝ,0<e →
      ‖R d x (fun i => t i+e)‖≤C^d*(d:ℝ)^(B*d)*
        (((1+∑ i,(t i+e))/(d:ℝ))*regulator d e*(1+‖x‖))^(M*d))
    (u : (m : ℕ)→ℝ≥0→(SpatialGap×(Fin m→SpatialGap))→(Fin m→ℝ)→Hilb h)
    (hAdvance : ∀ m (a s : ℝ≥0),0<a → ∀ p t,(∀ i,0<t i) → u m (a+s) p t=intrinsicT h s (u m a p t))
    (hUC : ∀ m a,0<a → ContinuousOn
      (fun w : (SpatialGap×(Fin m→SpatialGap))×(Fin m→ℝ) => u m a w.1 w.2)
      ((univ : Set (SpatialGap×(Fin m→SpatialGap))) ×ˢ {t | ∀ i,0<t i}))
    (hG : ∀ m n (a : ℝ≥0),0<a → ∀ p q (t : Fin m→ℝ) (v : Fin n→ℝ),
      (∀ i,0<t i) → (∀ i,0<v i) →
      inner ℂ (u m a p t) (u n a q v) = R (m+(n+1)) (independentCutSpace p.2 (q.1-p.1) q.2)
          (Fin.append (fun i : Fin m => t i.rev) (Fin.cons (2*(a:ℝ)) v)))
    {k : ℕ} (hk : 0<k) :
    ∃ J : (Fin k→SpatialGap)→(Fin k→ℂ)→ℂ,
      (∀ x,AnalyticOnNhd ℂ (J x) (stageAngles 1 k)) ∧
      ContinuousOn (fun w : (Fin k→SpatialGap)×(Fin k→ℂ) => J w.1 w.2)
        ((univ : Set (Fin k→SpatialGap)) ×ˢ stageAngles 1 k) ∧
      (∀ x t,(∀ i,0<t i) → J x (realPoint t)=R k x t) ∧
      ∀ x (e : ℝ),0<e → ∀ z,z∈stageAngles 1 k →
        ‖J x (addCommonRealGap e z)‖≤stageEnvelope ((2:ℝ)^B*C) B k 1*
          (‖(1+∑ i,addCommonRealGap e z i)/(k:ℂ)‖*regulator k e*(1+‖x‖))^(M*k) := by
  classical
  let s (p : Fin k→SpatialGap) := 1+‖p‖
  let C' := stageEnvelope ((2:ℝ)^B*C) B k 1
  let U (e : ℝ) (j : TimeCut k) (p : Fin k→SpatialGap) (a : ℝ≥0) (t : Fin k→ℝ) :=
    u j.left a (0,j.leftSpace p) (axisLeft j (fun i => t i+e))
  let V (e : ℝ) (j : TimeCut k) (p : Fin k→SpatialGap) (a : ℝ≥0) (t : Fin k→ℝ) :=
    u j.right a (j.middleSpace p,j.rightSpace p) (axisRight j (fun i => t i+e))
  let Z (e : ℝ) (j : TimeCut k) (t : Fin k→ℝ) (c : ℂ) :=
    addCommonRealGap e (centerAxisTime j t c)
  let E (x : RealLog k) : Fin k→ℝ := fun i => Real.exp (x i)
  let Q (e : ℝ) (j : TimeCut k) (p : Fin k→SpatialGap) (t : Fin k→ℝ) (c : ℂ) :=
    fullGap h (fun a => U e j p a t) (fun a => V e j p a t) (c+(e:ℂ))
      /stageHolFactor M e (s p) (Z e j t c)
  let A (e : ℝ) (i : Fin k) (p : Fin k→SpatialGap) (x : RealLog k) (w : ℂ) :=
    Q e (TimeCut.ofIndex i) p (E x) (Complex.exp w)
  have hs (p : Fin k→SpatialGap) : 0<s p := by unfold s; positivity
  have hsc : Continuous s := continuous_const.add continuous_norm
  have hC' : 0≤C' := by dsimp [C',stageEnvelope]; positivity
  have hRe (e : ℝ) (he : 0<e) (j : TimeCut k) (t : Fin k→ℝ) (ht : ∀ i,0<t i)
      (c : ℂ) (hc : 0<c.re) : ∀ i,0<(Z e j t c i).re := by
    intro i
    unfold Z centerAxisTime addCommonRealGap
    by_cases hi : i=axisMiddle j
    · subst i; rw [Function.update_self,Complex.add_re,Complex.ofReal_re]; positivity
    · simp only [Function.update_of_ne hi,realPoint,Complex.add_re,Complex.ofReal_re]
      exact add_pos (ht i) he
  have hReal (e : ℝ) (he : 0<e) (i : Fin k) (p : Fin k→SpatialGap) (x : RealLog k) :
      A e i p x (x i:ℂ)=R k p (fun j => Real.exp (x j)+e) /
        stageHolFactor M e (s p) (realPoint (fun j => Real.exp (x j)+e)) := by
    let j := TimeCut.ofIndex i
    let t : Fin k→ℝ := fun i' => E x i'+e
    have ht (i' : Fin k) : 0<t i' := add_pos (Real.exp_pos _) he
    have hw : Complex.exp (x i:ℂ)=(E x i:ℂ) := by rw [←Complex.ofReal_exp]
    have hz : Z e j (E x) (E x i:ℂ)=realPoint t := by
      funext q
      by_cases hq : q=i
      · subst q; simp [Z,centerAxisTime,axisMiddle_index,j,addCommonRealGap,realPoint,t]
      · simp [Z,centerAxisTime,axisMiddle_index,j,addCommonRealGap,realPoint,t,hq]
    have hMiddle : ((E x i:ℝ):ℂ)+(e:ℂ)=(t (axisMiddle j):ℂ) := by
      simp [axisMiddle_index,j,t]
    change Q e j p (E x) (Complex.exp (x i:ℂ))=_
    rw [hw]
    unfold Q
    rw [hz,hMiddle]
    apply congrArg (fun z => z / stageHolFactor M e (s p) (realPoint t))
    exact nativeAxisRaw_real h R u hAdvance hG j p t ht
  have hIgnore (e : ℝ) (_he : 0<e) (i : Fin k) (p : Fin k→SpatialGap) (x y : RealLog k) (w : ℂ)
      (hxy : ∀ j : Fin k,j≠i → x j=y j) : A e i p x w=A e i p y w := by
    let j := TimeCut.ofIndex i
    have hmid : axisMiddle j=i := axisMiddle_index _
    have heq (q) (hq : q≠axisMiddle j) : E x q=E y q := by
      dsimp only [E]; exact congrArg Real.exp (hxy q (hmid ▸ hq))
    have hL : axisLeft j (fun i => E x i+e)=axisLeft j (fun i => E y i+e) := by
      funext a; exact congrArg (fun u : ℝ => u+e) (heq _ (axisLeft_off_middle j a))
    have hR' : axisRight j (fun i => E x i+e)=axisRight j (fun i => E y i+e) := by
      funext a; exact congrArg (fun u : ℝ => u+e) (heq _ (axisRight_off_middle j a))
    have hZ : Z e j (E x) (Complex.exp w)=Z e j (E y) (Complex.exp w) := by
      apply congrArg (addCommonRealGap e)
      funext a
      by_cases ha : a=axisMiddle j
      · subst a; simp [centerAxisTime]
      · simp [centerAxisTime,ha,realPoint,heq a ha]
    change Q e j p (E x) (Complex.exp w)=Q e j p (E y) (Complex.exp w)
    unfold Q U V
    rw [hZ,hL,hR']
  have hAnal (e : ℝ) (he : 0<e) (i : Fin k) (p : Fin k→SpatialGap) (x : RealLog k) :
      DifferentiableOn ℂ (A e i p x) {z | |z.im|<Real.pi/2} := by
    intro w hw
    let j := TimeCut.ofIndex i
    let W (z : ℂ) := Complex.exp z+(e:ℂ)
    have ht : ∀ q,0<E x q := fun _ => Real.exp_pos _
    have hu (a b : ℝ≥0) (ha : 0<a) : U e j p (a+b) (E x)=intrinsicT h b (U e j p a (E x)) :=
      hAdvance _ a b ha _ _ (fun q => add_pos (ht _) he)
    have hv (a b : ℝ≥0) (ha : 0<a) : V e j p (a+b) (E x)=intrinsicT h b (V e j p a (E x)) :=
      hAdvance _ a b ha _ _ (fun q => add_pos (ht _) he)
    have hw' : W w∈openHalf := by
      change 0<(Complex.exp w+(e:ℂ)).re
      simp only [Complex.add_re,Complex.ofReal_re]
      exact add_pos (exp_re_pos_on_axis hw) he
    have hW : DifferentiableAt ℂ W w := by dsimp [W]; fun_prop
    have hGa := (fullGap_holomorphic h (fun a => U e j p a (E x)) (fun a => V e j p a (E x)) hu hv).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw')
    have hRaw := DifferentiableAt.fun_comp' w hGa hW
    have hZ : DifferentiableAt ℂ (fun z => Z e j (E x) (Complex.exp z)) w := by
      apply differentiableAt_pi.2
      intro q
      by_cases hq : q=axisMiddle j
      · subst q
        simpa only [Z,addCommonRealGap,centerAxisTime,Function.update_self] using hW
      · simp only [Z,addCommonRealGap,centerAxisTime,Function.update_of_ne hq,realPoint]
        exact differentiableAt_const _
    have hFac := (stageHolFactor_analytic M e (s p) (Z e j (E x) (Complex.exp w))).differentiableAt.comp w hZ
    exact (hRaw.fun_div hFac (stageHolFactor_ne_zero hk M he (hs p) (hRe e he j (E x) ht _ (exp_re_pos_on_axis hw)))).differentiableWithinAt
  have hCont (e : ℝ) (he : 0<e) (i : Fin k) (p : Fin k→SpatialGap) (δ : ℝ) (hδ : |δ|<Real.pi/2) :
      Continuous (fun x : RealLog k => A e i p x ((x i:ℂ)+(δ:ℂ)*I)) := by
    let j := TimeCut.ofIndex i
    let Y (x : RealLog k) := Complex.exp ((x i:ℂ)+(δ:ℂ)*I)
    have hY : Continuous Y := by
      apply Complex.continuous_exp.comp
      exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) i)).add continuous_const
    have hYpos (x : RealLog k) : 0<(Y x).re := by
      apply exp_re_pos_on_axis
      simpa using hδ
    have hE : Continuous E :=
      continuous_pi fun q => Real.continuous_exp.comp (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) q)
    have hUc (a : ℝ≥0) (ha : 0<a) : Continuous (fun x => U e j p a (E x)) := by
      let X (x : RealLog k) : (SpatialGap×(Fin j.left→SpatialGap))×(Fin j.left→ℝ) :=
        ((0,j.leftSpace p),axisLeft j (fun i => E x i+e))
      have hX : Continuous X := continuous_const.prodMk
        (continuous_pi fun q => ((continuous_apply _).comp hE).add continuous_const)
      exact continuousOn_univ.1 ((hUC j.left a ha).comp hX.continuousOn
        (show MapsTo X univ _ from fun x _ => ⟨mem_univ _,fun _ => add_pos (Real.exp_pos _) he⟩))
    have hVc (a : ℝ≥0) (ha : 0<a) : Continuous (fun x => V e j p a (E x)) := by
      let X (x : RealLog k) : (SpatialGap×(Fin j.right→SpatialGap))×(Fin j.right→ℝ) :=
        ((j.middleSpace p,j.rightSpace p),axisRight j (fun i => E x i+e))
      have hX : Continuous X := continuous_const.prodMk
        (continuous_pi fun q => ((continuous_apply _).comp hE).add continuous_const)
      exact continuousOn_univ.1 ((hUC j.right a ha).comp hX.continuousOn
        (show MapsTo X univ _ from fun x _ => ⟨mem_univ _,fun _ => add_pos (Real.exp_pos _) he⟩))
    have hc := pure_fullGap_joint h (fun a x => U e j p a (E x)) (fun a x => V e j p a (E x)) hUc hVc
      (fun x a s ha => hAdvance _ a s ha _ _ (fun q => add_pos (Real.exp_pos _) he))
      (fun x a s ha => hAdvance _ a s ha _ _ (fun q => add_pos (Real.exp_pos _) he))
    have hQ := continuousOn_univ.1 (hc.comp (continuous_id.prodMk (hY.add continuous_const)).continuousOn
      (show MapsTo (fun x : RealLog k => (x,Y x+(e:ℂ))) univ _ from
        fun x _ => ⟨mem_univ _,by change 0<(Y x+(e:ℂ)).re; rw [Complex.add_re,Complex.ofReal_re]; exact add_pos (hYpos x) he⟩))
    have hZ : Continuous (fun x => Z e j (E x) (Y x)) :=
      (addCommonRealGap_continuous e).comp ((centerAxisTime_continuous j).comp (hE.prodMk hY))
    let L (x : RealLog k) : (Fin k→SpatialGap)×(Fin k→ℂ) := (p,Z e j (E x) (Y x))
    have hL : Continuous L := continuous_const.prodMk hZ
    have hFac := (stageHolFactor_joint_continuous (k:=k) M e hsc).comp hL
    exact hQ.div hFac (fun x => stageHolFactor_ne_zero hk M he (hs p)
      (hRe e he j (E x) (fun _ => Real.exp_pos _) _ (hYpos x)))
  have hNorm (e : ℝ) (he : 0<e) (j : TimeCut k) (p : Fin k→SpatialGap) (t : Fin k→ℝ)
      (ht : ∀ i,0<t i) (c : ℂ) (hc : 0<c.re) : ‖Q e j p t c‖≤C' := by
    have hDen := stageHolFactor_ne_zero hk M he (hs p) (hRe e he j t ht c hc)
    rcases j with ⟨m,n,hk'⟩
    subst k
    let j : TimeCut (m+(n+1)) := ⟨m,n,rfl⟩
    let l := axisLeft j t
    let r := axisRight j t
    let a (b : ℝ≥0) (x : Fin m→ℝ) := u m b (0,j.leftSpace p) x
    let b (b : ℝ≥0) (y : Fin n→ℝ) := u n b (j.middleSpace p,j.rightSpace p) y
    have hl : ∀ i,0<l i := fun _ => ht _
    have hr : ∀ i,0<r i := fun _ => ht _
    have hL (q : ℝ≥0) (hq : 0<q) (x : Fin m→ℝ) (hx : ∀ i,0<x i) :
        inner ℂ (a q x) (a q x)=R (m+(m+1)) (independentCutSpace (j.leftSpace p) 0 (j.leftSpace p))
          (Fin.append (fun i : Fin m => x i.rev) (Fin.cons (2*(q:ℝ)) x)) := by
      simpa only [a,sub_self] using hG m m q hq (0,j.leftSpace p) (0,j.leftSpace p) x x hx hx
    have hR' (q : ℝ≥0) (hq : 0<q) (y : Fin n→ℝ) (hy : ∀ i,0<y i) :
        inner ℂ (b q y) (b q y)=R (n+(n+1)) (independentCutSpace (j.rightSpace p) 0 (j.rightSpace p))
          (Fin.append (fun i : Fin n => y i.rev) (Fin.cons (2*(q:ℝ)) y)) := by
      simpa only [b,sub_self] using hG n n q hq (j.middleSpace p,j.rightSpace p) (j.middleSpace p,j.rightSpace p) y y hy hy
    have hraw := actual_first_axis_budget_from_real h hC B M R old a b
      (fun t ht a s ha => hAdvance m a s ha _ t ht) (fun t ht a s ha => hAdvance n a s ha _ t ht)
      (j.leftSpace p) (j.middleSpace p) (j.rightSpace p) hL hR' he l r hc hl hr
    dsimp only at hraw
    rw [centerAxisTime_assemble t c,physical_space_cut_assemble p] at hraw
    change ‖Q e j p t c‖≤_
    unfold Q
    rw [norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hDen)).2
    rw [norm_stageHolFactor M he (hs p).le]
    change ‖fullGap h (fun a' => a a' (fun i => l i+e)) (fun b' => b b' (fun i => r i+e)) (c+(e:ℂ))‖ ≤
      C'*(‖(1+∑ i,Z e j t c i)/((m+(n+1):ℕ):ℂ)‖*regulator (m+(n+1)) e*s p)^(M*(m+(n+1)))
    exact hraw
  have hSeed (e : ℝ) (he : 0<e) (x : RealLog k) :
      Continuous (fun p => R k p (fun j => Real.exp (x j)+e) /
        stageHolFactor M e (s p) (realPoint (fun j => Real.exp (x j)+e))) := by
    have ht (q : Fin k) : 0<Real.exp (x q)+e := add_pos (Real.exp_pos _) he
    let t : Fin k→ℝ := fun q => Real.exp (x q)+e
    let d : ℂ := (1+∑ i,realPoint t i)/(k:ℂ)
    have hPos : ∀ q,0<(realPoint t q).re := ht
    have hZ : Continuous (fun p => (((k:ℝ)⁻¹+e⁻¹)*s p : ℝ)) := continuous_const.mul hsc
    have hFac : Continuous (fun p => stageHolFactor M e (s p) (realPoint t)) :=
      ((continuous_const : Continuous (fun _ : Fin k→SpatialGap => d)).mul
        (Complex.continuous_ofReal.comp hZ)).pow (M*k)
    exact (hR k t ht).div hFac (fun p => stageHolFactor_ne_zero hk M he (hs p) hPos)
  obtain ⟨J,hJa,hJc,hJr,hJb⟩ :=
    first_OS_stage_from_normalized_axes hk M s hsc hs (R k) A hC' hReal hIgnore hAnal hCont hSeed
      (fun e he i p x w hw => hNorm e he (TimeCut.ofIndex i) p (E x)
        (fun _ => Real.exp_pos _) _ (exp_re_pos_on_axis hw))
  refine ⟨J,hJa,hJc,?_,?_⟩
  · intro p t ht
    apply hJr
    refine ⟨ht,?_⟩
    have h : (fun i => (realPoint t i).arg)=(0:Fin k→ℝ) := by
      funext i; exact Complex.arg_ofReal_of_nonneg (ht i).le
    rw [h]
    exact actualClosedAngleStage_origin_interior (by positivity) 0 hk
  · intro p e he z hz
    simpa only [stageAngles,C',s,regulator,mul_assoc] using hJb e he p z hz

#print axioms actual_OS_first_stage_from_real
end OSWPointJetsComplex

noncomputable section
namespace OSWAngularCuts

def angularHeight (a : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => a
  | 0, _ + 1 => 0
  | N + 1, j + 1 => (angularHeight a N (j + 1) + angularHeight a N j) / 2

def angularProfile (a : ℝ) (N s : ℕ) : List ℝ :=
  List.ofFn fun i : Fin s => angularHeight a N (i.val + 1)

def angleMidpoint (l r : List ℝ) : List ℝ :=
  List.zipWith (fun x y => (x+y)/2) l r

def reflectedAngles (x : List ℝ) : List ℝ :=
  (x.map (fun y => -y)).reverse

def joinCut (x : List ℝ) (θ : ℝ) (y : List ℝ) : List ℝ :=
  reflectedAngles x ++ [θ] ++ y

@[simp] private theorem angleProfile_length (a : ℝ) (N s : ℕ) :
    (angularProfile a N s).length = s := by simp [angularProfile]

@[simp] private theorem angleProfile_nil (a : ℝ) (N : ℕ) :
    angularProfile a N 0 = [] := by simp [angularProfile]

private theorem profile_zero_stage (a : ℝ) (s : ℕ) :
    angularProfile a 0 s = List.replicate s 0 := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [angularProfile,angularHeight]

private theorem step_profile (a : ℝ) (N s : ℕ) :
    angleMidpoint (a :: angularProfile a N s) (angularProfile a N (s+1)) =
      angularProfile a (N+1) (s+1) := by
  apply List.ext_getElem
  · simp [angleMidpoint]
  · intro i hi hj
    simp only [angleMidpoint,List.getElem_zipWith]
    cases i with
    | zero => simp [angularProfile,angularHeight,add_comm]
    | succ i => simp [angularProfile,angularHeight,add_comm]

private theorem angleMidpoint_append (a b c d : List ℝ) (h : a.length = b.length) :
    angleMidpoint (a++c) (b++d) = angleMidpoint a b ++ angleMidpoint c d := by
  induction a generalizing b with
  | nil =>
      have hb : b = [] := List.length_eq_zero_iff.mp h.symm
      subst b; simp [angleMidpoint]
  | cons x a ih =>
      cases b with
      | nil => simp at h
      | cons y b =>
        simpa only [List.cons_append,angleMidpoint,List.zipWith_cons_cons] using
          (congrArg (List.cons ((x+y)/2)) (ih b (Nat.succ.inj h)))

private theorem angleMidpoint_comm (l r : List ℝ) : angleMidpoint l r = angleMidpoint r l := by
  induction l generalizing r with
  | nil => simp [angleMidpoint]
  | cons a l ih =>
      cases r with
      | nil => simp [angleMidpoint]
      | cons b r =>
        simpa [angleMidpoint,add_comm] using congrArg (List.cons ((a+b)/2)) (ih r)

private theorem angleMidpoint_refl (l : List ℝ) : angleMidpoint l l = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : (a+a)/2=a := by ring
    simpa [angleMidpoint,ha] using congrArg (List.cons a) ih

@[simp] private theorem reflected_length (l : List ℝ) : (reflectedAngles l).length = l.length := by
  simp [reflectedAngles]

private theorem reflected_append (x y : List ℝ) :
    reflectedAngles (x++y) = reflectedAngles y ++ reflectedAngles x := by
  simp [reflectedAngles]

private theorem reflected_cons (a : ℝ) (x : List ℝ) :
    reflectedAngles (a::x) = reflectedAngles x ++ [-a] := by
  simp [reflectedAngles]

private theorem reflected_zeros (n : ℕ) :
    reflectedAngles (List.replicate n (0:ℝ)) = List.replicate n 0 := by
  simp [reflectedAngles]

private theorem angleMidpoint_reflected (l r : List ℝ) (h : l.length = r.length) :
    angleMidpoint (reflectedAngles l) (reflectedAngles r) =
      reflectedAngles (angleMidpoint l r) := by
  induction l generalizing r with
  | nil =>
    have hr : r = [] := List.length_eq_zero_iff.mp h.symm
    subst r; rfl
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      have h' := Nat.succ.inj h
      have he : (-a + -b)/2 = -((a+b)/2) := by ring
      rw [reflected_cons,reflected_cons,angleMidpoint_append _ _ _ _ (by simpa using h'),ih r h']
      change reflectedAngles (angleMidpoint l r) ++ [(-a + -b)/2] =
        reflectedAngles (((a+b)/2) :: angleMidpoint l r)
      rw [he,reflected_cons]

/-- The exact two cuts generating the next symmetric physical angle
profile use the old unpadded short block and the old long block
with the full central stretch of zero angles. This is also valid
for empty short blocks and for no initial zero padding. -/
theorem padded_cut_midpoint (a : ℝ) (N s t : ℕ) :
    angleMidpoint
      (joinCut (List.replicate (2*t+1) 0 ++ angularProfile a N (s+1)) a (angularProfile a N s))
      (joinCut (angularProfile a N s) (-a) (List.replicate (2*t+1) 0 ++ angularProfile a N (s+1))) =
    joinCut (List.replicate t 0 ++ angularProfile a (N+1) (s+1)) 0
      (List.replicate t 0 ++ angularProfile a (N+1) (s+1)) := by
  let F := angularProfile a N (s+1)
  let L := angularProfile a N s
  let P := angularProfile a (N+1) (s+1)
  let Z := List.replicate (2*t+1) (0:ℝ)
  let Z' := List.replicate t (0:ℝ)
  have hlen : F.length = (a::L).length := by simp [F,L,Nat.add_comm]
  have hstep : angleMidpoint (a::L) F = P := step_profile a N s
  have hstep' : angleMidpoint F (a::L) = P := (angleMidpoint_comm _ _).trans hstep
  have hd : joinCut (Z++F) a L = reflectedAngles F ++ (Z ++ (a::L)) := by
    simp [joinCut,reflected_append,Z,reflected_zeros,List.append_assoc]
  have he : joinCut L (-a) (Z++F) = reflectedAngles (a::L) ++ (Z++F) := by
    simp [joinCut,reflected_cons,List.append_assoc]
  have hZ : Z = Z' ++ ([0] ++ Z') := by
    have hh : List.replicate (1+t) (0:ℝ) = [0] ++ List.replicate t 0 := by
      rw [List.replicate_add]
      rfl
    change List.replicate (2*t+1) (0:ℝ) = List.replicate t 0 ++ ([0] ++ List.replicate t 0)
    rw [show 2*t+1 = t+(1+t) by omega,List.replicate_add,hh]
  change angleMidpoint (joinCut (Z++F) a L) (joinCut L (-a) (Z++F)) =
    joinCut (Z'++P) 0 (Z'++P)
  rw [hd,he,angleMidpoint_append _ _ _ _ (by simpa using hlen),
    angleMidpoint_append _ _ _ _ rfl,angleMidpoint_reflected _ _ hlen,
    angleMidpoint_refl,hstep,hstep',hZ,joinCut,reflected_append]
  simp [Z',reflected_zeros,List.append_assoc]

/-- What convexity gives at the real log bases of the OS charts: the
whole padded corner inductively lies in the standard diagonal state
base. The hypotheses apply to the single-cut region and to its actual
convex hull; nothing here asserts a holomorphic extension by itself. -/
theorem cuts_grow_all_padded_corners (a : ℝ) (ha : 0 ≤ a)
    (C D : ℕ → List ℝ → Prop)
    (hreal : ∀ n, D 0 (List.replicate n 0))
    (hcut : ∀ N l r θ, D N l → D N r → θ ∈ Set.Icc (-a) a → C (N+1) (joinCut l θ r))
    (hmid : ∀ N l r, l.length = r.length → C N l → C N r → C N (angleMidpoint l r))
    (hdiag : ∀ N l, C N (joinCut l 0 l) → D N l) :
    ∀ N s t, D N (List.replicate t 0 ++ angularProfile a N s) := by
  intro N
  induction N with
  | zero =>
    intro s t
    rw [profile_zero_stage,← List.replicate_add]
    exact hreal _
  | succ N ih =>
    intro s t
    cases s with
    | zero =>
      simp only [angleProfile_nil,List.append_nil]
      apply hdiag
      exact hcut N _ _ 0 (by simpa using ih 0 t) (by simpa using ih 0 t) ⟨by linarith,ha⟩
    | succ s =>
      have hlong := ih (s+1) (2*t+1)
      have hshort : D N (angularProfile a N s) := by simpa using ih s 0
      have hleft := hcut N _ _ a hlong hshort ⟨by linarith,le_rfl⟩
      have hright := hcut N _ _ (-a) hshort hlong ⟨le_rfl,by linarith⟩
      have h := hmid (N+1) _ _ (by simp [joinCut]; omega) hleft hright
      rw [padded_cut_midpoint] at h
      exact hdiag (N+1) _ h

#print axioms cuts_grow_all_padded_corners
end OSWAngularCuts


namespace OSWAngularCuts
open scoped BigOperators

private def choosePrefix (N i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, (N.choose j : ℝ)

private theorem choosePrefix_succ_right (N i : ℕ) :
    choosePrefix N (i+1) = choosePrefix N i + (N.choose i : ℝ) := by
  exact Finset.sum_range_succ (fun j => (N.choose j : ℝ)) i

private theorem choosePrefix_pascal (N i : ℕ) :
    choosePrefix (N+1) (i+1) = choosePrefix N (i+1) + choosePrefix N i := by
  induction i with
  | zero => simp [choosePrefix]
  | succ i ih =>
    rw [choosePrefix_succ_right (N+1) (i+1),ih,Nat.choose_succ_succ',Nat.cast_add,
      choosePrefix_succ_right N (i+1),choosePrefix_succ_right N i]
    ring

private theorem choosePrefix_zero_left (i : ℕ) : choosePrefix 0 (i+1) = 1 := by
  induction i with
  | zero => simp [choosePrefix]
  | succ i ih =>
    rw [choosePrefix_succ_right,ih,Nat.choose_eq_zero_of_lt (by omega : 0 < i+1),Nat.cast_zero,add_zero]

/-- The closed physical profile has exactly the binomial defect used in
the normalized angular exhaustion bound, not merely a monotone lower bound. -/
theorem angularHeight_binomial (a : ℝ) (N i : ℕ) :
    angularHeight a N i = a*(1- (∑ j ∈ Finset.range i, (N.choose j : ℝ))/(2:ℝ)^N) := by
  change angularHeight a N i = a*(1-choosePrefix N i/(2:ℝ)^N)
  induction N generalizing i with
  | zero =>
    cases i with
    | zero => simp [angularHeight,choosePrefix]
    | succ i => simp [angularHeight,choosePrefix_zero_left]
  | succ N ih =>
    cases i with
    | zero => simp [angularHeight,choosePrefix]
    | succ i =>
      rw [angularHeight,ih,ih,choosePrefix_pascal,pow_succ]
      field_simp
      ring

theorem cuts_grow_scalar_corners (a : ℝ) (ha : 0 ≤ a)
    (C D : ℕ → List ℝ → Prop)
    (hreal : ∀ n, D 0 (List.replicate n 0))
    (hcut : ∀ N l r θ, D N l → D N r → θ ∈ Set.Icc (-a) a → C (N+1) (joinCut l θ r))
    (hmid : ∀ N l r, l.length = r.length → C N l → C N r → C N (angleMidpoint l r))
    (hdiag : ∀ N l, C N (joinCut l 0 l) → D N l)
    (N k : ℕ) : C (N+1) (a :: angularProfile a N k) := by
  have hP := cuts_grow_all_padded_corners a ha C D hreal hcut hmid hdiag N
  have hnil : D N [] := by simpa using hP 0 0
  have hprofile : D N (angularProfile a N k) := by simpa using hP k 0
  exact hcut N [] _ a hnil hprofile ⟨by linarith,le_rfl⟩

#print axioms angularHeight_binomial
#print axioms cuts_grow_scalar_corners
end OSWAngularCuts

noncomputable section
open Filter
open scoped Topology

namespace OSWAngularGrowth

/-- Normalized angular deficits in the reflected-block convexification
recursion. Zero is the extra gap where the one-variable half-plane is used. -/
def deficit : ℕ → ℕ → ℝ
  | 0, 0 => 0
  | 0, _+1 => 1
  | _+1, 0 => 0
  | N+1, j+1 => (deficit N (j+1) + deficit N j)/2

theorem deficit_exponential (N j : ℕ) :
    deficit N j ≤ (3/4:ℝ)^N * 2^j := by
  induction N generalizing j with
  | zero => cases j with
    | zero => norm_num [deficit]
    | succ j =>
      simp only [deficit,pow_zero,one_mul]
      exact one_le_pow₀ (by norm_num)
  | succ N ih =>
    cases j with
    | zero => simp only [deficit,pow_zero,mul_one]; positivity
    | succ j =>
      simp only [deficit]
      calc
        _ ≤ ((3/4:ℝ)^N * 2^(j+1) + (3/4:ℝ)^N*2^j)/2 :=
          div_le_div_of_nonneg_right (add_le_add (ih (j+1)) (ih j)) (by norm_num)
        _ = _ := by rw [pow_succ (2:ℝ) j, pow_succ (3/4:ℝ) N]; ring

/-- A common stage for all k gaps. Its cost eliminates the stage index
from the bound without changing the linear degree of the boundary power. -/
theorem exists_common_stage (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ N : ℕ, (∀ j ≤ k, deficit N j < δ) ∧
      (2:ℝ)^N ≤ 2 * ((2:ℝ)^k/δ)^3 := by
  have hlim : Tendsto (fun n : ℕ => (3/4:ℝ)^n * (2:ℝ)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (3/4:ℝ) by norm_num)
      (by norm_num)).mul_const ((2:ℝ)^k)
  have he : ∃ n : ℕ, (3/4:ℝ)^n * 2^k < δ :=
    (hlim.eventually (gt_mem_nhds hδ)).exists
  let N := Nat.find he
  have hN : (3/4:ℝ)^N * 2^k < δ := Nat.find_spec he
  refine ⟨N,?_ ,?_⟩
  · intro j hj
    exact ((deficit_exponential N j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) hj) (by positivity))).trans_lt hN
  · cases hNeq : N with
    | zero =>
      rw [pow_zero]
      have h : 1 ≤ (2:ℝ)^k/δ := (le_div_iff₀ hδ).2 (by
        simpa using hδ₁.trans (one_le_pow₀ (by norm_num)))
      linarith [one_le_pow₀ h (n := 3)]
    | succ m =>
      have hMin : δ ≤ (3/4:ℝ)^m * 2^k :=
        le_of_not_gt (Nat.find_min he (by change m < N; omega))
      have hsmall : (δ/(2:ℝ)^k)^3 ≤ ((3/4:ℝ)^3)^m := by
        rw [← pow_mul, mul_comm 3 m, pow_mul]
        exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).2 hMin) 3
      have hhalf : (δ/(2:ℝ)^k)^3 ≤ (2:ℝ)⁻¹^m := hsmall.trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
      have hh : (δ/(2:ℝ)^k)^3 * (2:ℝ)^m ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right hhalf (show 0 ≤ (2:ℝ)^m by positivity)
        rw [← mul_pow,inv_mul_cancel₀ (show (2:ℝ) ≠ 0 by norm_num),one_pow] at h
        exact h
      have hm : (2:ℝ)^m ≤ ((2:ℝ)^k/δ)^3 := by
        rw [div_pow] at hh ⊢
        apply (le_div_iff₀ (pow_pos hδ _)).2
        apply (le_of_mul_le_mul_right ?_ (show 0 < (((2:ℝ)^k)^3)⁻¹ by positivity))
        calc
          _ = δ^3 / ((2:ℝ)^k)^3 * 2^m := by rw [div_eq_mul_inv]; ring
          _ ≤ 1 := hh
          _ = _ := by rw [mul_inv_cancel₀ (by positivity)]
      rw [pow_succ]
      calc _ ≤ ((2:ℝ)^k/δ)^3*2 := mul_le_mul_of_nonneg_right hm (by norm_num)
           _ = _ := mul_comm _ _

/-- OS II (6.28) quantitative scale, preserving the factorial-class
degree factor at a given angular stage. -/
def stageBudget (A : ℝ) (b k N : ℕ) : ℝ :=
  A^k * (k:ℝ)^(b*k) * (2:ℝ)^(b*k*N)

theorem stage_budget_doubling {A : ℝ} (hA : 0 ≤ A)
    {b r s k N : ℕ} (h : r+s = 2*k) :
    Real.sqrt (stageBudget A b r N * stageBudget A b s N) ≤ stageBudget A b k (N+1) := by
  unfold stageBudget
  apply (Real.sqrt_le_left (by positivity)).2
  have hr : (r:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show r ≤ 2*k by omega)
  have hs : (s:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show s ≤ 2*k by omega)
  let L (l : ℕ) : ℝ := A^l * (2*(k:ℝ))^(b*l) * (2:ℝ)^(b*l*N)
  have hh (l : ℕ) (hl : (l:ℝ) ≤ 2*(k:ℝ)) :
      A^l * (l:ℝ)^(b*l) * (2:ℝ)^(b*l*N) ≤ L l := by
    dsimp [L]
    gcongr
  refine (mul_le_mul (hh r hr) (hh s hs) (by positivity) (by dsimp [L]; positivity)).trans_eq ?_
  dsimp only [L]
  have hh₁ : b*r+b*s = (b*k)*2 := by rw [← Nat.mul_add,h]; ring
  have hh₂ : b*r*N+b*s*N = ((b*k)*N)*2 := by rw [← Nat.add_mul,hh₁]; ring
  calc
    _ = A^(r+s) * (2*(k:ℝ))^(b*r+b*s) * (2:ℝ)^(b*r*N+b*s*N) := by
      simp only [pow_add]; ring
    _ = _ := by
      rw [h,hh₁,hh₂,Nat.mul_succ]
      simp only [mul_pow,pow_mul,pow_add]
      ring

#print axioms deficit_exponential
#print axioms exists_common_stage
#print axioms stage_budget_doubling
end OSWAngularGrowth


noncomputable section
namespace OSWActualAngleSolid
open Set Filter
open scoped Topology BigOperators
open OSWAngularCuts

private theorem reflected_ofFn {m : ℕ} (l : Fin m→ℝ) :
    List.ofFn (fun j : Fin m => -l j.rev) = reflectedAngles (List.ofFn l) := by
  unfold reflectedAngles
  rw [List.map_ofFn]
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
  simp only [Function.comp_apply]
  congr 1
  apply congrArg l
  apply Fin.ext
  simp only [Fin.val_rev,Fin.val_mk,List.length_ofFn]
  omega

private theorem paste_ofFn {k : ℕ} (s : TimeCut k) (l : Fin s.left→ℝ) (t : ℝ)
    (r : Fin s.right→ℝ) :
    List.ofFn (s.paste l t r) = joinCut (List.ofFn l) t (List.ofFn r) := by
  rcases s with ⟨m,n,h⟩
  subst k
  change List.ofFn (Fin.append (fun i : Fin m => -l i.rev) (Fin.cons t r)) = _
  rw [List.ofFn_add]
  have h₁ : (fun j : Fin m => Fin.append (fun i : Fin m => -l i.rev)
      (Fin.cons t r) (Fin.castLE (Nat.le_add_right m (n+1)) j)) = fun i => -l i.rev := by
    funext j
    exact Fin.append_left _ _ j
  rw [h₁]
  simp only [Fin.append_right,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,reflected_ofFn,joinCut,
    List.append_assoc,List.singleton_append]

private def wordMembership (A : (k : ℕ) → Set (Fin k→ℝ)) (l : List ℝ) : Prop :=
  l.get∈A l.length

private theorem vector_mem_cast_iff (A : (k : ℕ) → Set (Fin k→ℝ)) {m k : ℕ} (h : m=k)
    (u : Fin k→ℝ) : (fun i => u (Fin.cast h i))∈A m ↔ u∈A k := by
  subst k
  rfl

private theorem wordMembership_ofFn (A : (k : ℕ) → Set (Fin k→ℝ))
    {k : ℕ} (u : Fin k→ℝ) : wordMembership A (List.ofFn u) ↔ u∈A k := by
  unfold wordMembership
  have h : (List.ofFn u).length=k := List.length_ofFn
  have he : (List.ofFn u).get = fun i => u (Fin.cast h i) := funext (List.get_ofFn u)
  rw [he]
  exact vector_mem_cast_iff A h u

private theorem true_midpoint_words {θ : ℝ} (N : ℕ) {l r : List ℝ} (hLen : l.length=r.length)
    (hl : wordMembership (actualClosedAngleStage θ N) l)
    (hr : wordMembership (actualClosedAngleStage θ N) r) :
    wordMembership (actualClosedAngleStage θ N) (angleMidpoint l r) := by
  let x : Fin l.length→ℝ := l.get
  let y (i : Fin l.length) := r.get (Fin.cast hLen i)
  let z : Fin l.length→ℝ := (1/2:ℝ) • x+(1/2:ℝ) • y
  have hy := (vector_mem_cast_iff (actualClosedAngleStage θ N) hLen r.get).2 hr
  have hz : z∈actualClosedAngleStage θ N l.length :=
    actualClosedAngleStage_convex θ N l.length hl hy (by norm_num) (by norm_num) (by norm_num)
  have he : List.ofFn z=angleMidpoint l r := by
    apply List.ext_getElem
    · simp [angleMidpoint,hLen]
    · intro i hi hj
      simp only [List.getElem_ofFn,angleMidpoint,List.getElem_zipWith]
      have hL : i<l.length := by simpa only [List.length_ofFn] using hi
      have hR : i<r.length := hLen ▸ hL
      change (1/2:ℝ)*l[i]'hL+(1/2:ℝ)*r[i]'hR=(l[i]'hL+r[i]'hR)/2
      ring
  rw [←he]
  exact (wordMembership_ofFn (actualClosedAngleStage θ N) z).2 hz

private theorem true_closed_cut_words {θ : ℝ} (N : ℕ) (l r : List ℝ) (t : ℝ)
    (hl : wordMembership (actualClosedStateAngle θ N) l)
    (hr : wordMembership (actualClosedStateAngle θ N) r) (ht : t∈Icc (-θ) θ) :
    wordMembership (actualClosedAngleStage θ (N+1)) (joinCut l t r) := by
  let s : TimeCut (l.length+(r.length+1)) := ⟨l.length,r.length,rfl⟩
  have hc := closed_angle_contains_each_reflected_cut θ N (by omega) s hl ht hr
  have he := (wordMembership_ofFn (actualClosedAngleStage θ (N+1)) _).2 hc
  simpa only [paste_ofFn,List.ofFn_get] using he

private theorem true_diagonal_words {θ : ℝ} (N : ℕ) (l : List ℝ)
    (h : wordMembership (actualClosedAngleStage θ N) (joinCut l 0 l)) :
    wordMembership (actualClosedStateAngle θ N) l := by
  change actualDoubleAngle l.length l.get∈actualClosedAngleStage θ N (l.length+(l.length+1))
  apply (wordMembership_ofFn (actualClosedAngleStage θ N) _).1
  simpa only [actualDoubleAngle,paste_ofFn,List.ofFn_get] using h

private theorem true_zero_diagonal_word (θ : ℝ) (n : ℕ) :
    wordMembership (actualClosedStateAngle θ 0) (List.replicate n 0) := by
  rw [←List.ofFn_const n (0:ℝ)]
  apply (wordMembership_ofFn (actualClosedStateAngle θ 0) (0:Fin n→ℝ)).2
  change actualDoubleAngle n 0∈({0}:Set (Fin (n+(n+1))→ℝ))
  simp only [actualDoubleAngle,TimeCut.paste_zero,Set.mem_singleton_iff]

/-- The previously checked padded-cut corner is now a corner of the
actual simultaneous angle family, not a relation on abstract lists. -/
theorem actual_closed_angle_has_OSII_corner {θ : ℝ} (hθ : 0≤θ) (N k : ℕ) :
    (fun i : Fin (k+1) => angularHeight θ N i.val) ∈ actualClosedAngleStage θ (N+1) (k+1) := by
  have h := cuts_grow_scalar_corners θ hθ
    (fun n => wordMembership (actualClosedAngleStage θ n))
    (fun n => wordMembership (actualClosedStateAngle θ n))
    (true_zero_diagonal_word θ) (fun n l r t hl hr ht => true_closed_cut_words n l r t hl hr ht)
    (fun n _ _ h hl hr => true_midpoint_words n h hl hr)
    (true_diagonal_words (θ := θ)) N k
  apply (wordMembership_ofFn (actualClosedAngleStage θ (N+1)) _).1
  have he : List.ofFn (fun i : Fin (k+1) => angularHeight θ N i.val) =
      θ :: angularProfile θ N k := by
    rw [List.ofFn_succ]
    simp [angularProfile,angularHeight]
  rwa [he]

private theorem angularHeight_nonnegative {θ : ℝ} (hθ : 0≤θ) (N i : ℕ) :
    0≤angularHeight θ N i := by
  induction N generalizing i with
  | zero => cases i <;> simp [angularHeight,hθ]
  | succ N ih => cases i with
    | zero => simpa only [angularHeight]
    | succ i =>
      change 0≤(angularHeight θ N (i+1)+angularHeight θ N i)/2
      exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

/-- The strict all-angle box belongs to the real analytic interior of
the exact physical stage. Extending along every physical gap is now a
matter of the already checked binomial tail tending to zero. -/
theorem actual_open_angle_box {θ : ℝ} (hθ : 0≤θ) (N k : ℕ)
    {w : Fin (k+1)→ℝ} (hw : ∀ i, |w i|<angularHeight θ N i.val) :
    w∈interior (actualClosedAngleStage θ (N+1) (k+1)) := by
  let U : Set (Fin (k+1)→ℝ) := ⋂ i : Fin (k+1), {v | |v i|<angularHeight θ N i.val}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_abs.comp (continuous_apply i)) continuous_const
  have hc := actual_closed_angle_has_OSII_corner hθ N k
  have hsub : U ⊆ actualClosedAngleStage θ (N+1) (k+1) := by
    intro v hv
    apply actualClosedAngleStage_solid θ (N+1) (k+1) _ hc
    intro i
    change |v i|≤|angularHeight θ N i.val|
    rw [abs_of_nonneg (angularHeight_nonnegative hθ N _)]
    exact (mem_iInter.mp hv i).le
  exact (interior_maximal hsub hU) (mem_iInter.mpr hw)

#print axioms actual_closed_angle_has_OSII_corner
#print axioms actual_open_angle_box
/-- The exact closed stage domains are increasing simultaneously in
every arity. -/
theorem actualClosedAngleStage_monotone_step {θ : ℝ} (hθ : 0≤θ) (N k : ℕ) :
    actualClosedAngleStage θ N k ⊆ actualClosedAngleStage θ (N+1) k := by
  induction N generalizing k with
  | zero =>
    intro x hx
    have e : x=0 := hx
    subst x
    exact actualClosedAngleStage_zero hθ 1 k
  | succ N ih =>
    by_cases hk : k=0
    · simp only [actualClosedAngleStage,if_pos hk,subset_rfl]
    · simp only [actualClosedAngleStage,if_neg hk]
      apply closure_mono
      apply convexHull_mono
      intro z hz
      obtain ⟨s,l,t,r,hl,ht,hr,rfl⟩ := hz
      exact ⟨s,l,t,r,ih _ hl,ht,ih _ hr,rfl⟩

private theorem height_eq_one_sub_deficit (θ : ℝ) (N i : ℕ) :
    angularHeight θ N i = θ*(1-OSWAngularGrowth.deficit N i) := by
  induction N generalizing i with
  | zero => cases i <;> simp [angularHeight,OSWAngularGrowth.deficit]
  | succ N ih =>
    cases i with
    | zero => simp [angularHeight,OSWAngularGrowth.deficit]
    | succ i =>
      simp only [angularHeight,OSWAngularGrowth.deficit,ih]
      ring

theorem actual_angle_stage_covers_every_right_angle {θ : ℝ} (hθ : 0<θ) (k : ℕ)
    {w : Fin (k+1)→ℝ} (hw : ∀ i, |w i|<θ) :
    ∃ N : ℕ, w∈interior (actualClosedAngleStage θ (N+1) (k+1)) := by
  classical
  let δ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (k+1) => 1-|w i|/θ)
  have hδ' (i : Fin (k+1)) : δ≤1-|w i|/θ :=
    Finset.inf'_le _ (Finset.mem_univ i)
  have hδ : 0<δ := (Finset.lt_inf'_iff _).2 (fun i _ =>
    sub_pos.mpr ((div_lt_one₀ hθ).2 (hw i)))
  have hδ₁ : δ≤1 := (hδ' 0).trans (sub_le_self _ (by positivity))
  obtain ⟨N,hN,_⟩ := OSWAngularGrowth.exists_common_stage k hδ hδ₁
  refine ⟨N,actual_open_angle_box hθ.le N k fun i => ?_⟩
  rw [height_eq_one_sub_deficit]
  have hi := (hN i.val (Nat.le_of_lt_succ i.isLt)).trans_le (hδ' i)
  have he : |w i|/θ < 1-OSWAngularGrowth.deficit N i.val := by linarith
  rw [mul_comm]
  exact (div_lt_iff₀ hθ).1 he

/-- The exact binomial-tail angle threshold entering the quantitative
cutoff estimate implies membership in the actual stage, with the one
extra step for the unrestricted middle gap. -/
theorem actual_angle_box_from_binomial_tail {θ : ℝ} (hθ : 0≤θ) (N k : ℕ)
    {w : Fin (k+1)→ℝ}
    (h : ∀ i, |w i|<θ*(1-(∑ j ∈ Finset.range (i.val+1), (N.choose j:ℝ))/(2:ℝ)^N)) :
    w∈interior (actualClosedAngleStage θ (N+1) (k+1)) := by
  apply actual_open_angle_box hθ N k
  intro i
  rw [angularHeight_binomial]
  refine (h i).trans_le ?_
  apply mul_le_mul_of_nonneg_left _ hθ
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

#print axioms actualClosedAngleStage_monotone_step
#print axioms actual_angle_stage_covers_every_right_angle
#print axioms actual_angle_box_from_binomial_tail

end OSWActualAngleSolid


noncomputable section
open Set Filter Complex
open scoped Topology
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open OSWActualAngleSolid OSWPhysicalChartGlue
namespace OSWPointJetsComplex

/-- Positive-stage index N denotes the physical domain of the
geometric stage N+1, with the real-only stage treated separately. -/
def actualStagePhysicalDomain (N k : ℕ) : Set (Fin k→ℂ) :=
  rightArgumentDomain (interior (actualClosedAngleStage (Real.pi/2) (N+1) k))

private theorem actualStagePhysicalDomain_open (N k : ℕ) : IsOpen (actualStagePhysicalDomain N k) :=
  rightArgumentDomain_open isOpen_interior

private theorem actualStagePhysicalDomain_cover {k : ℕ} (hk : 0<k) {z : Fin k→ℂ}
    (hz : z∈positiveProductTube k) : ∃ N, z∈actualStagePhysicalDomain N k := by
  cases k with
  | zero => omega
  | succ d =>
    obtain ⟨N,h⟩ := actual_angle_stage_covers_every_right_angle (by positivity : 0<Real.pi/2) d
      (w := fun i => (z i).arg) (fun i => Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hz i)))
    exact ⟨N,hz,h⟩

/-- The actual full time tube gets one scalar value, not a selection
of inconsistent sector values. The stages are the exact OS angle
domains, which cover all positive-real gaps, and agree because
they represent the same original real Schwinger slice. -/
theorem glue_actual_OS_time_stages {k : ℕ} (hk : 0<k) {P : Type*} [TopologicalSpace P]
    (R : P→(Fin k→ℝ)→ℂ)
    (G : ℕ→P→(Fin k→ℂ)→ℂ)
    (hG : ∀ N p, AnalyticOnNhd ℂ (G N p) (actualStagePhysicalDomain N k))
    (hGc : ∀ N, ContinuousOn (fun w : P×(Fin k→ℂ) => G N w.1 w.2)
      ((univ : Set P) ×ˢ actualStagePhysicalDomain N k))
    (hR : ∀ N p x, (∀ i,0<x i) → G N p (realPoint x)=R p x) :
    ∃ W : P→(Fin k→ℂ)→ℂ,
      (∀ p, AnalyticOnNhd ℂ (W p) (positiveProductTube k)) ∧
      ContinuousOn (fun w : P×(Fin k→ℂ) => W w.1 w.2) ((univ : Set P) ×ˢ positiveProductTube k) ∧
      (∀ N p, EqOn (W p) (G N p) (actualStagePhysicalDomain N k)) ∧
      ∀ p x, (∀ i,0<x i) → W p (realPoint x)=R p x := by
  classical
  have hSolid (N : ℕ) : CoordinateSolid (interior (actualClosedAngleStage (Real.pi/2) (N+1) k)) :=
    coordinateSolid_interior (actualClosedAngleStage_solid _ _ _)
  have hAgree (N M : ℕ) (p : P) :
      EqOn (G N p) (G M p) (actualStagePhysicalDomain N k∩actualStagePhysicalDomain M k) :=
    actual_mixed_cut_overlap isOpen_interior isOpen_interior (hSolid N) (hSolid M)
      (hG N p).differentiableOn (hG M p).differentiableOn
      (fun x hx => by
        have hP (i : Fin k) : 0<x i := by
          have hv := hx.1.1 i
          simpa only [realPoint,Complex.ofReal_re] using hv
        exact (hR N p x hP).trans (hR M p x hP).symm)
  let W (p : P) (z : Fin k→ℂ) :=
    if h : ∃ N, z∈actualStagePhysicalDomain N k then G h.choose p z else 0
  have hEq (N : ℕ) (p : P) : EqOn (W p) (G N p) (actualStagePhysicalDomain N k) := by
    intro z hz
    let e : ∃ M, z∈actualStagePhysicalDomain M k := ⟨N,hz⟩
    simp only [W,dif_pos e]
    exact hAgree e.choose N p ⟨e.choose_spec,hz⟩
  refine ⟨W,?_,?_,hEq,?_⟩
  · intro p z hz
    obtain ⟨N,hn⟩ := actualStagePhysicalDomain_cover hk hz
    apply (hG N p z hn).congr
    filter_upwards [(actualStagePhysicalDomain_open N k).mem_nhds hn] with w hw
    exact (hEq N p hw).symm
  · intro z hz
    obtain ⟨N,hn⟩ := actualStagePhysicalDomain_cover hk hz.2
    have hU : IsOpen ((univ : Set P) ×ˢ actualStagePhysicalDomain N k) :=
      isOpen_univ.prod (actualStagePhysicalDomain_open N k)
    have hN := hU.mem_nhds (show z∈(univ : Set P) ×ˢ actualStagePhysicalDomain N k from ⟨mem_univ _,hn⟩)
    apply ContinuousAt.continuousWithinAt
    apply ((hGc N z ⟨mem_univ _,hn⟩).continuousAt hN).congr
    filter_upwards [hN] with w hw
    exact (hEq N w.1 hw.2).symm
  · intro p x hx
    have ht : realPoint x∈positiveProductTube k := by
      intro i
      simpa only [realPoint,Complex.ofReal_re] using hx i
    obtain ⟨N,hn⟩ := actualStagePhysicalDomain_cover hk ht
    exact (hEq N p hn).trans (hR N p x hx)

#print axioms actualStagePhysicalDomain_cover
#print axioms glue_actual_OS_time_stages
end OSWPointJetsComplex


noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open OSWActualAngleSolid OSWPhysicalChartGlue
open OSWRegulatorGrowthProbe
namespace OSWPointJetsComplex

private theorem nat_le_two_pow_arity (n : ℕ) : n≤2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have hn : 0<2^n := Nat.pow_pos (by decide)
    omega

private theorem angular_coefficient_exp {C : ℝ} (hC : 0≤C) (B M k : ℕ) (hk : 0<k) :
    let E := max 1 C*(2:ℝ)^(2*B+M)*(12*Real.sqrt 2)^(2*B)*(1+Real.sqrt 2)^(2*B)
    0<E ∧
    C^k*(k:ℝ)^(B*k)*2^(B*k)*(12*Real.sqrt 2)^(2*B*k)*
      (1+Real.sqrt 2)^(2*B*k*k)*2^(M*k)≤Real.exp (E*(k:ℝ)^2) := by
  dsimp only
  let a := max 1 C
  let b : ℝ := 12*Real.sqrt 2
  let c : ℝ := 1+Real.sqrt 2
  let E : ℝ := a*2^(2*B+M)*b^(2*B)*c^(2*B)
  change 0<E ∧ C^k*(k:ℝ)^(B*k)*2^(B*k)*b^(2*B*k)*c^(2*B*k*k)*2^(M*k)≤Real.exp (E*(k:ℝ)^2)
  have hae : 1≤a := le_max_left 1 C
  have hc₀ : C≤a := le_max_right 1 C
  have hs : 1≤Real.sqrt 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2]
  have hb : 1≤b := by dsimp [b]; linarith
  have hc : 1≤c := by dsimp [c]; linarith
  have he : 0<E := by dsimp [E]; positivity
  have hkSq : k≤k*k := by simpa using Nat.mul_le_mul_left k hk
  have hk₀ : (k:ℝ)≤(2:ℝ)^k := by exact_mod_cast nat_le_two_pow_arity k
  have ha' : C^k≤a^(k*k) :=
    (pow_le_pow_left₀ hC hc₀ k).trans (pow_le_pow_right₀ hae hkSq)
  have hk' : (k:ℝ)^(B*k)≤(2:ℝ)^(B*(k*k)) := by
    simpa only [←pow_mul,show k*(B*k)=B*(k*k) by ring] using
      pow_le_pow_left₀ (Nat.cast_nonneg k) hk₀ (B*k)
  have h₂ : (2:ℝ)^(B*k)≤2^(B*(k*k)) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left B hkSq)
  have hb' : b^(2*B*k)≤b^(2*B*(k*k)) := pow_le_pow_right₀ hb (Nat.mul_le_mul_left (2*B) hkSq)
  have hM' : (2:ℝ)^(M*k)≤2^(M*(k*k)) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left M hkSq)
  refine ⟨he,?_⟩
  calc
    _ ≤ a^(k*k)*2^(B*(k*k))*2^(B*(k*k))*b^(2*B*(k*k))*
        c^(2*B*k*k)*2^(M*(k*k)) := by gcongr
    _ = E^(k*k) := by
      unfold E
      rw [show 2*B*k*k=2*B*(k*k) by ring]
      simp only [mul_pow,←pow_mul]
      rw [show (2*B+M)*(k*k)=B*(k*k)+B*(k*k)+M*(k*k) by ring,pow_add,pow_add]
      ring
    _ ≤ (Real.exp E)^(k*k) := pow_le_pow_left₀ he.le (by linarith [Real.add_one_le_exp E]) _
    _ = _ := by rw [←Real.exp_nat_mul]; congr 1; push_cast; ring

/-- All-stage angular control for the original scalar distribution.
The stage index N starts with the first open stage, while the real
starting estimate is kept separately. -/
structure ControlledOSTimeStages (R : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℝ)→ℂ)
    (C : ℝ) (B M : ℕ) where
  val : (N k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ
  hol : ∀ N k x, AnalyticOnNhd ℂ (val N k x) (actualStagePhysicalDomain N k)
  cont : ∀ N k, ContinuousOn (fun w : (Fin k→SpatialGap)×(Fin k→ℂ) => val N k w.1 w.2)
    ((univ : Set (Fin k→SpatialGap)) ×ˢ actualStagePhysicalDomain N k)
  real : ∀ N k,0<k → ∀ x t,(∀ i,0<t i) → val N k x (realPoint t)=R k x t
  bound : ∀ N k,0<k → ∀ x (e : ℝ),0<e → ∀ z,z∈actualStagePhysicalDomain N k →
    ‖val N k x (addCommonRealGap e z)‖ ≤
      C^k*(k:ℝ)^(B*k)*(2:ℝ)^(B*k*(N+1))*
        (‖(1+∑ i,addCommonRealGap e z i)/(k:ℂ)‖*((k:ℝ)⁻¹+e⁻¹)*(1+‖x‖))^(M*k)

/-- Here the exact scalar stage estimates give the requested literal
Core output type, including all nonseparated original Schwartz tests
and the arity-dependent tempered growth. This is horizontal (4.6),
not yet the Minkowski boundary or its support. -/
theorem full_tempered_OS_time_tube_with_native_trace {F : ScalarFamily}
    (R : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℝ)→ℂ)
    (hTest : ∀ k (f : Test (k+1)),ChronologicalFlat f →
      Integrable (fun x : Fin (k+1)→Euclidean4 => R k (spaceGaps x) (fun j => (timeGaps x j).re)*f x) ∧
      F (k+1) (fun _ => PUnit.unit) f =
        ∫ x : Fin (k+1)→Euclidean4, R k (spaceGaps x) (fun j => (timeGaps x j).re)*f x)
    {C : ℝ} (hC : 0≤C) {B M : ℕ} (hM : 0<M) (s : ControlledOSTimeStages R C B M) :
    ∃ K : TemperedSchwingerTimeTube F,
      (∀ k x, AnalyticOnNhd ℂ (fun z => K.eval k z x) (positiveProductTube k)) ∧
        ∀ k x t,(∀ i,0<t i) → K.eval k (realPoint t) x=R k x t := by
  classical
  choose W hW hWc hWE hWR using fun k : {k : ℕ // 0<k} =>
    glue_actual_OS_time_stages k.2 (R k.1) (fun N => s.val N k.1)
      (fun N x => s.hol N k.1 x) (fun N => s.cont N k.1) (fun N p x => s.real N k.1 k.2 p x)
  let O (k : ℕ) (z : Fin k→ℂ) (x : Fin k→SpatialGap) :=
    if h : 0<k then W ⟨k,h⟩ x z else R k x 0
  have hOp (k : ℕ) (hk : 0<k) : O k = fun z x => W ⟨k,hk⟩ x z := by
    funext z x
    simp only [O,dif_pos hk]
  have hOz : O 0 = fun _ _ => R 0 0 0 := by
    funext z x
    rw [Subsingleton.elim x 0]
    simp [O]
  let E : ℝ := max 1 C*(2:ℝ)^(2*B+M)*(12*Real.sqrt 2)^(2*B)*(1+Real.sqrt 2)^(2*B)
  let A : ℝ := max 1 ‖R 0 0 0‖
  have hA : 1≤A := le_max_left _ _
  have hE : 0<E := (angular_coefficient_exp hC B M 1 (by decide)).1
  refine ⟨⟨O,?_,?_,?_,⟨2*B+M,A,E,by omega,by linarith,hE,?_⟩⟩,?_,?_⟩
  · intro k x
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [hOz]
      exact differentiableOn_const _
    · rw [hOp k hk]
      exact (hW ⟨k,hk⟩ x).differentiableOn
  · intro k
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [hOz]; exact continuousOn_const
    · rw [hOp k hk]
      exact (hWc ⟨k,hk⟩).comp continuous_swap.continuousOn (fun w hw => ⟨hw.2,hw.1⟩)
  · intro k f hf
    have hh := hTest k f hf
    have heq (x : Fin (k+1)→Euclidean4) :
        O k (timeGaps x) (spaceGaps x)*f x = R k (spaceGaps x) (fun j => (timeGaps x j).re)*f x := by
      by_cases ht : StrictMono (fun i => x i 0)
      · rcases Nat.eq_zero_or_pos k with rfl|hk
        · rw [hOz,Subsingleton.elim (spaceGaps x) 0,
            Subsingleton.elim (fun j => (timeGaps x j).re) (0:Fin 0→ℝ)]
        · have hRe (j : Fin k) : 0<(timeGaps x j).re := by
            change 0<x j.succ 0-x j.castSucc 0
            exact sub_pos.mpr (ht (by simpa using j.castSucc_lt_succ))
          have hZ : timeGaps x=realPoint (fun j => (timeGaps x j).re) := by
            funext j; simp [timeGaps,realPoint]
          rw [hOp k hk]
          change W ⟨k,hk⟩ (spaceGaps x) (timeGaps x) * f x = _
          exact congrArg (fun q : ℂ => q * f x)
            ((congrArg (W ⟨k,hk⟩ (spaceGaps x)) hZ).trans (hWR ⟨k,hk⟩ _ _ hRe))
      · rw [(hf x ht).1,mul_zero,mul_zero]
    simpa only [heq] using hh
  · intro k z hz x
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [hOz]
      norm_num
      exact le_max_right _ _
    · rw [hOp k hk]
      let U := W ⟨k,hk⟩ x
      let R₀ : ℝ := 1+‖x‖
      let c : ℝ := C^k*(k:ℝ)^(B*k)*(2:ℝ)^(B*k)*R₀^(M*k)
      have hR₀ : 1≤R₀ := le_add_of_nonneg_right (norm_nonneg x)
      have hc : 0≤c := by dsimp [c,R₀]; positivity
      have hN (N : ℕ) (e : ℝ) (he : 0<e) (w : Fin k→ℂ) (hw : ∀ i,0<(w i).re)
          (hAng : ∀ i,|(w i).arg|<Real.pi/2*(1-angleTail N (i.val+1))) :
          ‖U (fun i=>w i+(e:ℂ))‖ ≤ c*(2:ℝ)^(B*k*N)*
            (‖(1+∑ i,(w i+(e:ℂ)))/(k:ℂ)‖*((k:ℝ)⁻¹+e⁻¹))^(M*k) := by
        have hw' : w∈actualStagePhysicalDomain N k := by
          refine ⟨hw,?_⟩
          rcases k with _|d
          · omega
          · exact actual_angle_box_from_binomial_tail (by positivity) N d hAng
        have hSolid : CoordinateSolid (interior (actualClosedAngleStage (Real.pi/2) (N+1) k)) :=
          coordinateSolid_interior (actualClosedAngleStage_solid _ _ _)
        have hZ : addCommonRealGap e w∈actualStagePhysicalDomain N k :=
          addCommonRealGap_rightArgument hSolid he.le hw'
        change ‖U (addCommonRealGap e w)‖ ≤ _
        rw [show U (addCommonRealGap e w)=s.val N k x (addCommonRealGap e w) from hWE ⟨k,hk⟩ N x hZ]
        refine (s.bound N k hk x e he w hw').trans_eq ?_
        dsimp [c,R₀,addCommonRealGap]
        rw [mul_pow,show B*k*(N+1)=B*k*N+B*k by ring,pow_add]
        ring
      have hG := angular_box_bound_to_OSII_polynomial (B:=B) (t:=M) hk.ne' U hc hN z hz
      have he := (angular_coefficient_exp hC B M k hk).2
      have hE' : C^k*(k:ℝ)^(B*k)*2^(B*k)*(12*Real.sqrt 2)^(2*B*k)*
          (1+Real.sqrt 2)^(2*B*k*k)*2^(M*k)≤Real.exp (E*(k:ℝ)^2) := he
      change ‖U z‖ ≤ _
      calc
        _ ≤ _ := hG
        _ = (C^k*(k:ℝ)^(B*k)*2^(B*k)*(12*Real.sqrt 2)^(2*B*k)*
          (1+Real.sqrt 2)^(2*B*k*k)*2^(M*k))*(R₀^(M*k)*timeWeight z^((2*B+M)*k)) := by
            dsimp [c]; ring
        _ ≤ Real.exp (E*(k:ℝ)^2)*(R₀^((2*B+M)*k)*timeWeight z^((2*B+M)*k)) := by
          refine mul_le_mul hE' (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR₀ (Nat.mul_le_mul_right k (by omega : M≤2*B+M))) ?_) ?_ (by positivity)
          all_goals
            have hr := timeWeight_one_le z hz
            positivity
        _ ≤ A*Real.exp (E*(k:ℝ)^2)*(((1+‖x‖)*(1+∑ j,‖z j‖)*(1+∑ j,(z j).re⁻¹))^((2*B+M)*k)) := by
          have hnt := timeWeight_one_le z hz
          let base : ℝ := Real.exp (E*(k:ℝ)^2)*(R₀*timeWeight z)^((2*B+M)*k)
          have hb : 0≤base := mul_nonneg (Real.exp_pos _).le
            (pow_nonneg (mul_nonneg (by linarith) (by linarith)) _)
          calc
            _ = 1 * base := by dsimp [base]; rw [one_mul,mul_pow]
            _ ≤ A * base := mul_le_mul_of_nonneg_right hA hb
            _ = _ := by dsimp [base,R₀,timeWeight]; simp only [mul_assoc]

  · intro k x
    change AnalyticOnNhd ℂ (fun z => O k z x) (positiveProductTube k)
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [hOz]; exact analyticOnNhd_const
    · rw [hOp k hk]; exact hW ⟨k,hk⟩ x
  · intro k x t ht
    change O k (realPoint t) x=R k x t
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [hOz,Subsingleton.elim x 0,Subsingleton.elim t 0]
    · rw [hOp k hk]
      exact hWR ⟨k,hk⟩ x t ht

#print axioms full_tempered_OS_time_tube_with_native_trace
end OSWPointJetsComplex

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open OSWActualAngleSolid OSWPhysicalChartGlue
namespace OSWPointJetsComplex
open OSWActualStageProbe

private structure OneNativePhysicalStage
    (R : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℝ)→ℂ) (C : ℝ) (B M N : ℕ) where
  val : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ
  hol : ∀ d x,AnalyticOnNhd ℂ (val d x) (stageAngles N d)
  cont : ∀ d,ContinuousOn (fun w : (Fin d→SpatialGap)×(Fin d→ℂ) => val d w.1 w.2)
      ((univ : Set (Fin d→SpatialGap)) ×ˢ stageAngles N d)
  real : ∀ d x t,(∀ i,0<t i) → val d x (realPoint t)=R d x t
  bound : ∀ d,0<d → ∀ x (e : ℝ),0<e → ∀ z,z∈stageAngles N d →
      ‖val d x (addCommonRealGap e z)‖≤stageEnvelope C B d N*
        (‖(1+∑ i,addCommonRealGap e z i)/(d:ℂ)‖*regulator d e*(1+‖x‖))^(M*d)

private theorem stage_from_nonzero_arity
    (R : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℝ)→ℂ) (C : ℝ) (B M N : ℕ)
    (h : ∀ {k : ℕ},0<k → ∃ J : (Fin k→SpatialGap)→(Fin k→ℂ)→ℂ,
      (∀ x,AnalyticOnNhd ℂ (J x) (stageAngles N k)) ∧
      ContinuousOn (fun w : (Fin k→SpatialGap)×(Fin k→ℂ) => J w.1 w.2)
        ((univ : Set (Fin k→SpatialGap)) ×ˢ stageAngles N k) ∧
      (∀ x t,(∀ i,0<t i) → J x (realPoint t)=R k x t) ∧
      ∀ x (e : ℝ),0<e → ∀ z,z∈stageAngles N k →
        ‖J x (addCommonRealGap e z)‖≤stageEnvelope C B k N*
          (‖(1+∑ i,addCommonRealGap e z i)/(k:ℂ)‖*regulator k e*(1+‖x‖))^(M*k)) :
    Nonempty (OneNativePhysicalStage R C B M N) := by
  classical
  choose J hJa hJc hJr hJb using fun k : {k : ℕ // 0<k} => h k.2
  let S (k : ℕ) : (Fin k→SpatialGap)→(Fin k→ℂ)→ℂ :=
    if hk : 0<k then J ⟨k,hk⟩ else fun x _ => R k x 0
  have hSo (k : ℕ) (hk : 0<k) : S k=J ⟨k,hk⟩ := by simp [S,hk]
  have hSz : S 0=fun _ _ => R 0 0 0 := by
    funext x z
    rw [show S 0 = (fun y _ => R 0 y 0) from dif_neg (by omega : ¬(0:ℕ)<0)]
    rw [Subsingleton.elim x 0]
  refine ⟨⟨S,?_,?_,?_,?_⟩⟩
  · intro k x
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [hSz]; exact analyticOnNhd_const
    · rw [hSo k hk]; exact hJa ⟨k,hk⟩ x
  · intro k
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [hSz]; exact continuousOn_const
    · rw [hSo k hk]; exact hJc ⟨k,hk⟩
  · intro k x t ht
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [hSz,Subsingleton.elim x 0,Subsingleton.elim t 0]
    · rw [hSo k hk]; exact hJr ⟨k,hk⟩ x t ht
  · intro k hk x e he z hz
    rw [hSo k hk]
    exact hJb ⟨k,hk⟩ x e he z hz

/-- Complete the angular recursion simultaneously in all arities,
with no asymptotic assumption on the family or on an angular extension. -/
theorem actual_controlled_OS_time_stages {F : ScalarFamily} (h : ReflectedOSTimeData F)
    {C : ℝ} (hC : 0≤C) (B M : ℕ)
    (R : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℝ)→ℂ)
    (hR : ∀ k t,(∀ i,0<t i) → Continuous (fun x => R k x t))
    (old : ∀ d,0<d → ∀ x (t : Fin d→ℝ),(∀ i,0<t i) → ∀ e:ℝ,0<e →
      ‖R d x (fun i => t i+e)‖≤C^d*(d:ℝ)^(B*d)*
        (((1+∑ i,(t i+e))/(d:ℝ))*regulator d e*(1+‖x‖))^(M*d))
    (u : (m : ℕ)→ℝ≥0→(SpatialGap×(Fin m→SpatialGap))→(Fin m→ℝ)→Hilb h)
    (hAdvance : ∀ m (a s : ℝ≥0),0<a → ∀ p t,(∀ i,0<t i) → u m (a+s) p t=intrinsicT h s (u m a p t))
    (hUC : ∀ m a,0<a → ContinuousOn
      (fun w : (SpatialGap×(Fin m→SpatialGap))×(Fin m→ℝ) => u m a w.1 w.2)
      ((univ : Set (SpatialGap×(Fin m→SpatialGap))) ×ˢ {t | ∀ i,0<t i}))
    (hG : ∀ m n (a : ℝ≥0),0<a → ∀ p q (t : Fin m→ℝ) (v : Fin n→ℝ),
      (∀ i,0<t i) → (∀ i,0<v i) →
      inner ℂ (u m a p t) (u n a q v) = R (m+(n+1)) (independentCutSpace p.2 (q.1-p.1) q.2)
          (Fin.append (fun i : Fin m => t i.rev) (Fin.cons (2*(a:ℝ)) v))) :
    Nonempty (ControlledOSTimeStages R ((2:ℝ)^B*C) B M) := by
  classical
  let D := (2:ℝ)^B*C
  have hD : 0≤D := by unfold D; positivity
  have All (N : ℕ) : Nonempty (OneNativePhysicalStage R D B M (N+1)) := by
    induction N with
    | zero =>
      exact stage_from_nonzero_arity R D B M 1
        (fun {k} hk => actual_OS_first_stage_from_real h hC B M R hR old u hAdvance hUC hG (k:=k) hk)
    | succ N ih =>
      obtain ⟨I⟩ := ih
      apply stage_from_nonzero_arity
      intro k hk
      have hN : 0<N+1 := Nat.succ_pos N
      obtain ⟨K,hKa,hKc,hKr,hKb⟩ :=
        actual_construct_next_stage_cuts h hN hD B M R u hAdvance hG I.val I.hol I.cont I.real I.bound (k:=k)
      let s (p : Fin k→SpatialGap) := 1+‖p‖
      have hs : Continuous s := continuous_const.add continuous_norm
      have hs0 (p) : 0<s p := by unfold s; positivity
      have hCoef : 0≤stageEnvelope D B k (N+1+1) := by unfold stageEnvelope; positivity
      have hKb' : ∀ j p e,0<e → ∀ z,z∈rightArgumentDomain (actualOpenCutAnglesOf (Real.pi/2) (N+1) j) →
        ‖K j p (addCommonRealGap e z)‖≤stageEnvelope D B k (N+1+1)*
          (‖(1+∑ i,addCommonRealGap e z i)/(k:ℂ)‖*((k:ℝ)⁻¹+e⁻¹)*s p)^(M*k) :=
        fun j p e he z hz => hKb j p e he z hz
      obtain ⟨W,hWa,hWc,hWr,hWb⟩ :=
        actual_positive_next_stage_envelope hN hk M s hs hs0 (R k) K hKa hKc hKr hCoef hKb'
      refine ⟨W,hWa,hWc,?_,?_⟩
      · intro p t ht
        apply hWr
        refine ⟨ht,?_⟩
        have e : (fun i => (realPoint t i).arg)=(0:Fin k→ℝ) := by
          funext i; exact Complex.arg_ofReal_of_nonneg (ht i).le
        rw [e]
        exact actualClosedAngleStage_origin_interior (by positivity) (N+1) hk
      · intro p e he z hz
        exact hWb e he p z hz
  let T (N : ℕ) := Classical.choice (All N)
  exact ⟨⟨fun N => (T N).val,fun N => (T N).hol,fun N => (T N).cont,
    fun N k _ => (T N).real k,fun N => (T N).bound⟩⟩

#print axioms actual_controlled_OS_time_stages
end OSWPointJetsComplex


noncomputable section
open Filter Set MeasureTheory
open scoped SchwartzMap Topology
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWChronologicalExhaustion

def timeRamp (k : ℕ) (e : ℝ) : Fin (k+1) → Euclidean4 :=
  fun i => timeVector (e*i.val)

def pushTest {k : ℕ} (e : ℝ) (f : Test (k+1)) : Test (k+1) :=
  f.compSubConstCLM ℂ (timeRamp k e)

private theorem timeRamp_continuous (k : ℕ) : Continuous (timeRamp k) := by
  apply continuous_pi
  intro i
  have he : (fun e : ℝ => timeRamp k e i) = fun e => (e*(i.val:ℝ)) • timeVector 1 := by
    funext e
    ext j
    by_cases hj : j = 0 <;> simp [timeRamp,timeVector,EuclideanSpace.single,hj]
  rw [he]
  exact (continuous_id.mul continuous_const).smul continuous_const

theorem pushTest_tendsto {k : ℕ} (f : Test (k+1)) :
    Tendsto (fun e : ℝ => pushTest e f) (𝓝 0) (𝓝 f) := by
  have he : timeRamp k 0 = 0 := by
    funext i
    simp [timeRamp,timeVector_zero]
  have ht := (timeRamp_continuous k).tendsto (0:ℝ)
  rw [he] at ht
  exact (translation_parameter_at_zero f).comp ht

private theorem support_weakChronological {k : ℕ} {f : Test (k+1)} (hf : ChronologicalFlat f) :
    tsupport (f : (Fin (k+1) → Euclidean4) → ℂ) ⊆
      {x | ∀ i : Fin k, x i.castSucc 0 ≤ x i.succ 0} := by
  apply closure_minimal
  · intro x hx
    have hX : StrictMono (fun i => x i 0) := by
      by_contra he
      exact hx (hf x he).1
    exact fun i => (hX Fin.castSucc_lt_succ).le
  · rw [show {x : Fin (k+1) → Euclidean4 | ∀ i : Fin k, x i.castSucc 0 ≤ x i.succ 0} =
        ⋂ i : Fin k, {x : Fin (k+1) → Euclidean4 | x i.castSucc 0 ≤ x i.succ 0} by ext x; simp]
    apply isClosed_iInter
    intro i
    exact isClosed_le
      ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).comp (continuous_apply i.castSucc))
      ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).comp (continuous_apply i.succ))

/-- An exact affine translation of the test separates all chronological
faces by the same positive physical mesh; no replacement of the
original distribution by its test restriction on separated products. -/
theorem pushTest_support_gap {k : ℕ} {f : Test (k+1)} (hf : ChronologicalFlat f)
    {e : ℝ} {x : Fin (k+1) → Euclidean4}
    (hx : x ∈ tsupport (pushTest e f : (Fin (k+1) → Euclidean4) → ℂ)) (i : Fin k) :
    e ≤ x i.succ 0-x i.castSucc 0 := by
  let p := Homeomorph.addRight (-timeRamp k e)
  have hpre : tsupport (pushTest e f : (Fin (k+1) → Euclidean4) → ℂ) =
      p ⁻¹' tsupport (f : (Fin (k+1) → Euclidean4) → ℂ) := by
    rw [tsupport,tsupport,p.preimage_closure]
    congr 1
  have hh := support_weakChronological hf (show p x ∈ tsupport (f : (Fin (k+1) → Euclidean4) → ℂ) by
    rwa [hpre] at hx) i
  have htime (j : Fin (k+1)) : p x j 0 = x j 0-e*j.val := by
    change (x j + -(timeVector (e*j.val))) 0 = _
    simp [sub_eq_add_neg]
  rw [htime,htime] at hh
  change x i.castSucc 0-e*(i.val:ℝ) ≤ x i.succ 0-e*((i.val+1:ℕ):ℝ) at hh
  push_cast at hh
  linarith

theorem timeGaps_ramp {k : ℕ} (x : Fin (k+1) → Euclidean4) (e : ℝ) (i : Fin k) :
    timeGaps (x+timeRamp k e) i = timeGaps x i+(e:ℂ) := by
  simp only [timeGaps,timeRamp,Pi.add_apply,PiLp.add_apply,timeVector_time,Fin.val_succ,Fin.val_castSucc,
    Nat.cast_add,Nat.cast_one,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_one]
  ring

theorem spaceGaps_ramp {k : ℕ} (x : Fin (k+1) → Euclidean4) (e : ℝ) :
    spaceGaps (x+timeRamp k e) = spaceGaps x := by
  ext i j
  simp [spaceGaps,timeRamp,timeVector,EuclideanSpace.single,Fin.succ_ne_zero]

#print axioms pushTest_tendsto
#print axioms pushTest_support_gap
#print axioms timeGaps_ramp
#print axioms spaceGaps_ramp
end OSWChronologicalExhaustion


noncomputable section
open Filter Set MeasureTheory
open scoped SchwartzMap Topology
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWChronologicalExhaustion

/-- Once the canonical density represents each translated test within
the strict chronology and the actual pointwise growth supplies one
integrable majorant, one obtains the exact original distribution for
the nonseparated chronological-flat test. No separate-tensor density
or continuity of the putative distribution may substitute for this. -/
theorem recover_original_by_chronological_ramp {k : ℕ} (f : Test (k+1)) (hf : ChronologicalFlat f)
    (T : Test (k+1) →L[ℂ] ℂ) (K : (Fin (k+1) → Euclidean4) → ℂ)
    (hKmeas : Measurable K)
    (hK : ∀ x : Fin (k+1) → Euclidean4, StrictMono (fun i => x i 0) → ContinuousAt K x)
    (bound : (Fin (k+1) → Euclidean4) → ℝ) (hBound : Integrable bound)
    (hUniform : ∀ e ∈ Ioc (0:ℝ) 1,
      ∀ᵐ x : Fin (k+1) → Euclidean4 ∂volume, ‖K (x+timeRamp k e)*f x‖ ≤ bound x)
    (hId : ∀ e ∈ Ioc (0:ℝ) 1, T (pushTest e f) = ∫ x, K (x+timeRamp k e)*f x) :
    T f = ∫ x, K x*f x := by
  let J := Ioc (0:ℝ) 1
  let l : Filter ℝ := 𝓝[J] 0
  have hcl : (0:ℝ) ∈ closure J := by
    dsimp [J]
    rw [closure_Ioc (by norm_num : (0:ℝ)≠1)]
    simp
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hRamp0 : timeRamp k 0=0 := by
    funext i
    simp [timeRamp,timeVector_zero]
  have hRamp : Tendsto (timeRamp k) l (𝓝 0) := by
    have hh := (timeRamp_continuous k).tendsto (0:ℝ)
    rw [hRamp0] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  let F (e : ℝ) (x : Fin (k+1) → Euclidean4) := K (x+timeRamp k e)*f x
  have hMeas : ∀ e, AEStronglyMeasurable (F e) volume := fun e =>
    ((hKmeas.comp (continuous_add_const _).measurable).mul f.continuous.measurable).aestronglyMeasurable
  have hPoint : ∀ᵐ x : Fin (k+1) → Euclidean4 ∂volume,
      Tendsto (fun e => F e x) l (𝓝 (K x*f x)) := by
    apply Eventually.of_forall
    intro x
    by_cases hx : StrictMono (fun i => x i 0)
    · have hX : Tendsto (fun e => x+timeRamp k e) l (𝓝 x) := by
        simpa only [add_zero] using tendsto_const_nhds.add hRamp
      have hCX : Tendsto K (𝓝 x) (𝓝 (K x)) := hK x hx
      exact (hCX.comp hX).mul tendsto_const_nhds
    · have hx0 : f x=0 := (hf x hx).1
      simp only [F,hx0,mul_zero,tendsto_const_nhds]
  have hUni : ∀ᶠ e in l, ∀ᵐ x : Fin (k+1) → Euclidean4 ∂volume, ‖F e x‖ ≤ bound x := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := J)] with e he
    exact hUniform e he
  have hInt : Tendsto (fun e => ∫ x, F e x) l (𝓝 (∫ x, K x*f x)) :=
    tendsto_integral_filter_of_dominated_convergence bound (Eventually.of_forall hMeas) hUni hBound hPoint
  have hPT : Tendsto (fun e => T (pushTest e f)) l (𝓝 (T f)) :=
    (T.continuous.tendsto f).comp ((pushTest_tendsto f).mono_left nhdsWithin_le_nhds)
  have hEvt : (fun e => ∫ x, F e x) =ᶠ[l] (fun e => T (pushTest e f)) := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := J)] with e he
    exact (hId e he).symm
  exact tendsto_nhds_unique hPT (hInt.congr' hEvt)

#print axioms recover_original_by_chronological_ramp
end OSWChronologicalExhaustion

noncomputable section
namespace OSWChronologicalFlatTaylor
open Set
open scoped Topology SchwartzMap ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def weightedJetBudget (f : 𝓢(E,ℂ)) (p j : ℕ) : ℝ :=
  (2:ℝ)^p * (SchwartzMap.seminorm ℝ 0 j f + SchwartzMap.seminorm ℝ p j f)

private theorem weightedJetBudget_nonneg (f : 𝓢(E,ℂ)) (p j : ℕ) :
    0 ≤ weightedJetBudget f p j := by
  unfold weightedJetBudget
  exact mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))

private theorem weightedJetBound (f : 𝓢(E,ℂ)) (p j : ℕ) (x : E) :
    (1+‖x‖)^p*‖iteratedFDeriv ℝ j f x‖ ≤ weightedJetBudget f p j := by
  have h : 1+‖x‖ ≤ 2*max (1:ℝ) ‖x‖ := by
    linarith [le_max_left (1:ℝ) ‖x‖,le_max_right (1:ℝ) ‖x‖]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (norm_nonneg _)).trans
  rw [mul_pow,mul_assoc,weightedJetBudget]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖x‖ 1 with h0 | h1
  · have hS := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f j x
    rw [max_eq_left h0,one_pow,one_mul]
    exact hS.trans (le_add_of_nonneg_right (apply_nonneg _ _))
  · have hS := SchwartzMap.le_seminorm ℝ p j f x
    rw [max_eq_right h1]
    exact hS.trans (le_add_of_nonneg_left (apply_nonneg _ _))

def ray (f : 𝓢(E,ℂ)) (c v : E) (t : ℝ) : ℂ := f (c+t • v)

private theorem ray_iteratedDeriv (f : 𝓢(E,ℂ)) (c v : E) (t : ℝ) (j : ℕ) :
    iteratedDeriv j (ray f c v) t = iteratedFDeriv ℝ j f (c+t • v) (fun _ : Fin j => v) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let g : E → ℂ := fun z => f (z+c)
  have hg : ContDiff ℝ ∞ g := f.smooth'.comp (contDiff_id.add contDiff_const)
  have he : ray f c v = g ∘ L := by
    funext x
    change f (c+x • v) = f (x • v+c)
    rw [add_comm]
  rw [he,iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_right hg t (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,g,iteratedFDeriv_comp_add_right,
    L,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul]
  rw [add_comm (t • v) c]

private theorem ray_smooth (f : 𝓢(E,ℂ)) (c v : E) : ContDiff ℝ ∞ (ray f c v) := by
  have hl : ContDiff ℝ ∞ (fun t : ℝ => c+t • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  exact f.smooth'.comp hl

private theorem ray_jet_norm_le (f : 𝓢(E,ℂ)) (c v : E) (t : ℝ) (j : ℕ) (hv : ‖v‖ ≤ 1) :
    ‖iteratedDeriv j (ray f c v) t‖ ≤ ‖iteratedFDeriv ℝ j f (c+t • v)‖ := by
  rw [ray_iteratedDeriv]
  refine ((iteratedFDeriv ℝ j f (c+t • v)).le_opNorm _).trans ?_
  apply mul_le_of_le_one_right (norm_nonneg _)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact pow_le_one₀ (norm_nonneg _) hv

/-- A flat Schwartz test vanishes to any prescribed power of its
distance from a unit-speed excluded plane, with arbitrary polynomial
decay simultaneously. This is the actual fixed-test integrability
input for removing the ordered time ramp in OS II. -/
theorem weighted_flat_ray (f : 𝓢(E,ℂ)) (p q : ℕ) (c v : E) (hv : ‖v‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (hf : ∀ j ≤ q, iteratedFDeriv ℝ j f c = 0) :
    (1+‖c+t • v‖)^p * ‖f (c+t • v)‖ ≤
      (2:ℝ)^p * weightedJetBudget f p (q+1) * t^(q+1) := by
  let r := ray f c v
  let N := (1+‖c+t • v‖)^p
  let M := (2:ℝ)^p * weightedJetBudget f p (q+1)
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : 0 ≤ M := mul_nonneg (by positivity) (weightedJetBudget_nonneg f p (q+1))
  have hr := ray_smooth f c v
  have hrD (j : ℕ) (u : ℝ) : ContDiffAt ℝ j r u := (hr.of_le (by simp)).contDiffAt
  have hZero (j : ℕ) (hj : j≤q) : iteratedDerivWithin j r (Icc 0 t) 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht.1) (hrD _ _) (left_mem_Icc.mpr ht.1.le)]
    change iteratedDeriv j (ray f c v) 0 = 0
    rw [ray_iteratedDeriv,zero_smul,add_zero,hf j hj]
    rfl
  have hTaylor : taylorWithinEval r q (Icc 0 t) 0 t = 0 := by
    have hAll : ∀ j≤q, taylorWithinEval r j (Icc 0 t) 0 t = 0 := by
      intro j hj
      induction j with
      | zero => simpa using hZero 0 (Nat.zero_le _)
      | succ j ih =>
        rw [taylorWithinEval_succ,ih (by omega),hZero _ hj,smul_zero,add_zero]
    exact hAll q le_rfl
  have hwithin (u : ℝ) (hu : u ∈ Icc (0:ℝ) t) :
      ‖iteratedDerivWithin (q+1) r (Icc 0 t) u‖ ≤ M/N := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht.1) (hrD _ _) hu]
    apply (ray_jet_norm_le f c v u (q+1) hv).trans
    apply (le_div_iff₀ hN).2
    have hNorm : ‖c+t • v‖ ≤ ‖c+u • v‖+1 := by
      have he : c+t • v = (t-u) • v + (c+u • v) := by rw [sub_smul]; abel
      rw [he]
      refine (norm_add_le _ _).trans ?_
      have hV : ‖(t-u) • v‖ ≤ 1 := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.2)]
        exact (mul_le_of_le_one_right (sub_nonneg.mpr hu.2) hv).trans (by linarith [ht.2,hu.1])
      linarith
    have hd : N ≤ (2:ℝ)^p*(1+‖c+u • v‖)^p := by
      dsimp only [N]
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg (c+u • v)]) _
    have h := weightedJetBound f p (q+1) (c+u • v)
    calc
      _ ≤ ‖iteratedFDeriv ℝ (q+1) f (c+u • v)‖ *((2:ℝ)^p*(1+‖c+u • v‖)^p) :=
        mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ = (2:ℝ)^p*((1+‖c+u • v‖)^p*‖iteratedFDeriv ℝ (q+1) f (c+u • v)‖) := by ring
      _ ≤ M := mul_le_mul_of_nonneg_left h (by positivity)
  have hrc : ContDiffOn ℝ (q+1) r (Icc 0 t) := (hr.of_le (by simp)).contDiffOn
  have hR := taylor_mean_remainder_bound ht.1.le hrc (right_mem_Icc.mpr ht.1.le) hwithin
  simp only [hTaylor,sub_zero] at hR
  have hS : 1 ≤ (q.factorial:ℝ) := by exact_mod_cast (Nat.factorial_pos q)
  have hR' : ‖r t‖ ≤ (M/N)*t^(q+1) := hR.trans (div_le_self (mul_nonneg (div_nonneg hM hN.le) (pow_nonneg ht.1.le _)) hS)
  have hh := mul_le_mul_of_nonneg_left hR' hN.le
  change N * ‖r t‖ ≤ M*t^(q+1)
  refine hh.trans_eq ?_
  field_simp [hN.ne']

#print axioms weighted_flat_ray
end OSWChronologicalFlatTaylor

noncomputable section
namespace OSWChronologicalFlatTaylor
open Set
open scoped SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

private theorem timeVector_one_norm : ‖timeVector 1‖ = 1 := by
  change ‖PiLp.single 2 (β := fun _ : Fin 4 => ℝ) (0 : Fin 4) (1:ℝ)‖ = 1
  rw [PiLp.norm_single]
  norm_num

/-- Every one of the actual chronological adjacent gaps can be used
as the flatness parameter. In particular the closest gap gives the
required arbitrary-order pointwise vanishing without needing a
Schwartz convergence theorem for multiplicative boundary cutoffs. -/
theorem chronological_flat_weighted_gap {k : ℕ} (f : Test (k+1)) (hf : ChronologicalFlat f) (p q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Fin (k+1) → Euclidean4, StrictMono (fun j => x j 0) →
      ∀ i : Fin k, (1+‖x‖)^p*‖f x‖ ≤ M * (min 1 (x i.succ 0-x i.castSucc 0))^(q+1) := by
  let M₁ := (2:ℝ)^p*weightedJetBudget f p (q+1)
  let M₀ := weightedJetBudget f p 0
  have hM₁ : 0 ≤ M₁ := mul_nonneg (by positivity) (weightedJetBudget_nonneg f p (q+1))
  have hM₀ : 0 ≤ M₀ := weightedJetBudget_nonneg f p 0
  refine ⟨M₁+M₀,add_nonneg hM₁ hM₀,?_⟩
  intro x hx i
  let t := x i.succ 0-x i.castSucc 0
  have ht : 0<t := sub_pos.mpr (hx (by change i.val < i.val+1; omega))
  change _ ≤ (M₁+M₀) * (min 1 t)^(q+1)
  by_cases hlarge : 1 ≤ t
  · have h := weightedJetBound f p 0 x
    rw [min_eq_left hlarge,one_pow,mul_one]
    exact (by simpa only [norm_iteratedFDeriv_zero] using h : (1+‖x‖)^p*‖f x‖ ≤ M₀).trans
      (le_add_of_nonneg_left hM₁)
  · have hsmall : t ≤ 1 := (lt_of_not_ge hlarge).le
    rw [min_eq_right hsmall]
    let v : Fin (k+1) → Euclidean4 := Function.update 0 i.succ (timeVector 1)
    have hi : i.castSucc ≠ i.succ := by
      intro h
      have hh := congrArg Fin.val h
      change i.val = i.val + 1 at hh
      omega
    have hVi : v i.succ = timeVector 1 := Function.update_self _ _ _
    have hVj : v i.castSucc = 0 := Function.update_of_ne hi _ _
    have hV : ‖v‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).2
      intro j
      by_cases h : j = i.succ
      · subst j
        rw [hVi,timeVector_one_norm]
      · change ‖Function.update (0 : Fin (k+1) → Euclidean4) i.succ (timeVector 1) j‖ ≤ 1
        rw [Function.update_of_ne h]
        simp
    let c := x-t • v
    have hC : ¬ StrictMono (fun j => c j 0) := by
      intro hc
      have h := hc (show i.castSucc < i.succ from by change i.val < i.val+1; omega)
      change x i.castSucc 0-t*(v i.castSucc 0) < x i.succ 0-t*(v i.succ 0) at h
      rw [hVi,hVj] at h
      have ht1 : timeVector 1 0 = 1 := by simp [timeVector,EuclideanSpace.single]
      rw [ht1] at h
      dsimp [t] at h
      simp only [PiLp.zero_apply,mul_zero,mul_one,sub_zero] at h
      linarith
    have hBack : c+t • v = x := by dsimp [c]; abel
    have h₁ := weighted_flat_ray f p q c v hV (t := t) ⟨ht,hsmall⟩
      (fun j _ => (hf c hC).2 j)
    rw [hBack] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM₀) (pow_nonneg ht.le _))

#print axioms chronological_flat_weighted_gap
end OSWChronologicalFlatTaylor

noncomputable section
namespace OSWChronologicalFlatTaylor
open Set
open scoped SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- The true reciprocal-time singularity of the real OS estimate is
uniformly cancelled by each fixed chronological-flat test, with
arbitrary remaining Schwartz decay. The uniformity is for the
actual additive time ramp, including its zero limit. -/
theorem chronological_flat_reciprocal_growth {k : ℕ} (f : Test (k+1))
    (hf : ChronologicalFlat f) (p q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin (k+1) → Euclidean4, StrictMono (fun j => x j 0) →
      ∀ e : ℝ, 0 ≤ e →
      (1+‖x‖)^p *
        (1+∑ i : Fin k, (x i.succ 0-x i.castSucc 0+e)⁻¹)^q * ‖f x‖ ≤ C := by
  obtain ⟨M,hM,hflat⟩ := chronological_flat_weighted_gap f hf p q
  let M₀ := weightedJetBudget f p 0
  let C := ((k:ℝ)+1)^q*(M+M₀)
  have hM₀ : 0 ≤ M₀ := weightedJetBudget_nonneg f p 0
  refine ⟨C,mul_nonneg (by positivity) (add_nonneg hM hM₀),fun x hx e he => ?_⟩
  by_cases hk : k = 0
  · subst k
    have h0 : (1+‖x‖)^p*‖f x‖ ≤ M₀ := by
      simpa only [norm_iteratedFDeriv_zero] using weightedJetBound f p 0 x
    simpa only [Fin.sum_univ_zero,add_zero,pow_one,one_pow,mul_one,Nat.cast_zero,zero_add,one_mul,C]
      using h0.trans (le_add_of_nonneg_left hM)
  · let g (i : Fin k) := x i.succ 0-x i.castSucc 0
    let δ (i : Fin k) := min 1 (g i)
    have hg (i : Fin k) : 0 < g i := sub_pos.mpr (hx (by change i.val < i.val+1; omega))
    have hδ (i : Fin k) : 0 < δ i := lt_min one_pos (hg i)
    have hFin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,Nat.pos_of_ne_zero hk⟩,Finset.mem_univ _⟩
    obtain ⟨j,hj,hmin⟩ := (Finset.univ : Finset (Fin k)).exists_min_image δ hFin
    let d := δ j
    have hd : 0 < d := hδ j
    have hd1 : d ≤ 1 := min_le_left _ _
    have hInv i : (g i+e)⁻¹ ≤ d⁻¹ :=
      inv_anti₀ hd ((hmin i (Finset.mem_univ i)).trans ((min_le_right _ _).trans (le_add_of_nonneg_right he)))
    let Q := 1+∑ i : Fin k, (g i+e)⁻¹
    let V := (1+‖x‖)^p*‖f x‖
    have hQ0 : 0 ≤ Q := by
      apply add_nonneg zero_le_one
      exact Finset.sum_nonneg (fun i _ => inv_nonneg.mpr (add_nonneg (hg i).le he))
    have hQ : Q ≤ ((k:ℝ)+1)*d⁻¹ := by
      have hS : (∑ i : Fin k, (g i+e)⁻¹) ≤ (k:ℝ)*d⁻¹ := by
        simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
          (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun i _ => hInv i))
      have hI : 1 ≤ d⁻¹ := (one_le_inv_iff₀.2 ⟨hd,hd1⟩)
      dsimp [Q]
      linarith
    have hV : V ≤ M*d^(q+1) := hflat x hx j
    have hv0 : 0 ≤ V := by dsimp [V]; positivity
    change (1+‖x‖)^p*Q^q*‖f x‖ ≤ C
    rw [mul_right_comm]
    change V*Q^q ≤ C
    calc
      _ ≤ (M*d^(q+1))*(((k:ℝ)+1)*d⁻¹)^q :=
        mul_le_mul hV (pow_le_pow_left₀ hQ0 hQ _) (pow_nonneg hQ0 _) (mul_nonneg hM (pow_nonneg hd.le _))
      _ = ((k:ℝ)+1)^q*(M*d) := by
        rw [mul_pow,inv_pow,pow_succ]
        field_simp [hd.ne']
      _ ≤ C := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (mul_le_of_le_one_right hM hd1).trans (le_add_of_nonneg_right hM₀)

#print axioms chronological_flat_reciprocal_growth
end OSWChronologicalFlatTaylor

noncomputable section
namespace OSWChronologicalExhaustion
open Set Filter MeasureTheory
open scoped Topology BigOperators SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open OSWChronologicalFlatTaylor

private def spatialPart (u : Euclidean4) : SpatialGap :=
  WithLp.toLp 2 (fun i : Fin 3 => u i.succ)

private theorem spatialPart_norm_le (u : Euclidean4) : ‖spatialPart u‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ]
  change (∑ i : Fin 3, ‖u i.succ‖^2) ≤ ‖u 0‖^2 + ∑ i : Fin 3, ‖u i.succ‖^2
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem spatial_gaps_norm_le {k : ℕ} (x : Fin (k+1) → Euclidean4) :
    ‖spaceGaps x‖ ≤ 2*‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  change ‖spatialPart (x i.succ - x i.castSucc)‖ ≤ 2*‖x‖
  exact ((spatialPart_norm_le _).trans (norm_sub_le _ _)).trans
    (by linarith [norm_le_pi_norm x i.succ,norm_le_pi_norm x i.castSucc])

private theorem temporal_component_le {k : ℕ} (x : Fin (k+1) → Euclidean4) (i j : Fin (k+1)) :
    x j 0-x i 0 ≤ 2*‖x‖ := by
  have hi : |x i 0| ≤ ‖x‖ := (PiLp.norm_apply_le (x i) 0).trans (norm_le_pi_norm x i)
  have hj : |x j 0| ≤ ‖x‖ := (PiLp.norm_apply_le (x j) 0).trans (norm_le_pi_norm x j)
  linarith [neg_abs_le (x i 0),le_abs_self (x j 0)]

/-- The exact degree-linear polynomial density estimate on the real
slice supplies an integrable dominator for every same-test positive
time ramp. This uses the original chronology-flat test, not a bounded
test at spacelike separation or a tensor product assumption. -/
theorem real_density_uniform_ramp_dominator {k q : ℕ} (f : Test (k+1)) (hf : ChronologicalFlat f)
    (K : (Fin (k+1) → Euclidean4) → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hK : ∀ x : Fin (k+1) → Euclidean4, StrictMono (fun j => x j 0) →
      ‖K x‖ ≤ A*((1+‖spaceGaps x‖)*(1+∑ i : Fin k, (x i.succ 0-x i.castSucc 0))*
        (1+∑ i : Fin k, (x i.succ 0-x i.castSucc 0)⁻¹))^q) :
    ∃ bound : (Fin (k+1) → Euclidean4) → ℝ, Integrable bound ∧
      ∀ e ∈ Icc (0:ℝ) 1, ∀ x : Fin (k+1) → Euclidean4, ‖K (x+timeRamp k e)*f x‖ ≤ bound x := by
  let X := Fin (k+1) → Euclidean4
  let μ : Measure X := volume
  haveI : FiniteDimensional ℝ X := by
    change FiniteDimensional ℝ (Fin (k+1) → Euclidean4)
    infer_instance
  haveI : μ.IsAddHaarMeasure := by
    change (volume : Measure (Fin (k+1) → Euclidean4)).IsAddHaarMeasure
    rw [volume_pi]
    infer_instance
  haveI : μ.HasTemperateGrowth := inferInstance
  let s := μ.integrablePower
  obtain ⟨C,hC,hF⟩ := chronological_flat_reciprocal_growth f hf (2*q+s) q
  let A₀ := A*(2*(2*(k:ℝ)+1))^q
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  let bound (x : X) := (A₀*C)*(1+‖x‖)^(-(s:ℝ))
  refine ⟨bound,(μ.integrable_pow_neg_integrablePower).const_mul (A₀*C),?_⟩
  intro e he x
  by_cases hx : StrictMono (fun j => x j 0)
  · let y := x+timeRamp k e
    let g (i : Fin k) := x i.succ 0-x i.castSucc 0
    have hAdd (i : Fin k) : y i.succ 0-y i.castSucc 0 = g i+e := by
      simpa only [y,g,timeGaps,Complex.add_re,Complex.ofReal_re] using
        congrArg Complex.re (timeGaps_ramp x e i)
    have hg (i : Fin k) : 0 < g i := sub_pos.mpr (hx (by change i.val < i.val+1; omega))
    have hy : StrictMono (fun j => y j 0) := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      apply sub_pos.mp
      rw [hAdd]
      linarith [hg i,he.1]
    let P := 1+‖x‖
    let I := 1+∑ i : Fin k, (g i+e)⁻¹
    have hp : 0 < P := by dsimp [P]; positivity
    have hI : 0 ≤ I := by
      apply add_nonneg zero_le_one
      exact Finset.sum_nonneg (fun i _ => inv_nonneg.mpr (add_nonneg (hg i).le he.1))
    have hTime : 1+∑ i : Fin k, (g i+e) ≤ (2*(k:ℝ)+1)*P := by
      have hgB (i : Fin k) : g i+e ≤ 2*‖x‖+1 :=
        add_le_add (temporal_component_le x _ _) he.2
      have hTotal := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun i _ => hgB i)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hTotal
      dsimp [P]
      nlinarith [norm_nonneg x,show (0:ℝ) ≤ k by positivity]
    have hSpace : 1+‖spaceGaps y‖ ≤ 2*P := by
      rw [show spaceGaps y = spaceGaps x from spaceGaps_ramp x e]
      dsimp [P]
      linarith [spatial_gaps_norm_le x]
    have hData := hK y hy
    simp only [hAdd] at hData
    have hPosTime : 0 ≤ 1+∑ i : Fin k, (g i+e) :=
      add_nonneg zero_le_one (Finset.sum_nonneg (fun i _ => add_nonneg (hg i).le he.1))
    have hProd : (1+‖spaceGaps y‖)*(1+∑ i : Fin k, (g i+e))*I ≤
        (2*(2*(k:ℝ)+1))*P^2*I := by
      have h := mul_le_mul hSpace hTime hPosTime (by positivity : 0 ≤ 2*P)
      exact (mul_le_mul_of_nonneg_right h hI).trans_eq (by ring)
    have hGrowth : ‖K y‖ ≤ A₀*P^(2*q)*I^q := by
      refine hData.trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hProd _) hA).trans_eq ?_)
      simp only [mul_pow,← pow_mul,A₀]
      ring
    have hF' : P^(2*q+s)*I^q*‖f x‖ ≤ C := hF x hx e he.1
    change ‖K y*f x‖ ≤ bound x
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_right hGrowth (norm_nonneg _)).trans
    change A₀*P^(2*q)*I^q*‖f x‖ ≤ (A₀*C)*P^(-(s:ℝ))
    rw [Real.rpow_neg hp.le,Real.rpow_natCast,← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hp _)).2
    calc
      _ = A₀*(P^(2*q+s)*I^q*‖f x‖) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hF' hA₀
  · have h0 : f x = 0 := (hf x hx).1
    rw [h0,mul_zero,norm_zero]
    exact mul_nonneg (mul_nonneg hA₀ hC) (Real.rpow_nonneg (by positivity) _)

#print axioms real_density_uniform_ramp_dominator
end OSWChronologicalExhaustion

noncomputable section
namespace OSWChronologicalExhaustion
open Set Filter MeasureTheory
open scoped Topology BigOperators SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- Exact (4.4) testing on every chronological-flat Schwartz function,
once the single canonical density has the real (4.5) bound and already
represents the original distribution on uniformly interior supports. -/
theorem exact_chronological_testing_of_real_density {k q : ℕ} (f : Test (k+1))
    (hf : ChronologicalFlat f) (T : Test (k+1) →L[ℂ] ℂ)
    (K : (Fin (k+1) → Euclidean4) → ℂ) (hKmeas : Measurable K)
    (hKcont : ∀ x : Fin (k+1) → Euclidean4, StrictMono (fun j => x j 0) → ContinuousAt K x)
    {A : ℝ} (hA : 0 ≤ A)
    (hKGrowth : ∀ x : Fin (k+1) → Euclidean4, StrictMono (fun j => x j 0) →
      ‖K x‖ ≤ A*((1+‖spaceGaps x‖)*(1+∑ i : Fin k, (x i.succ 0-x i.castSucc 0))*
        (1+∑ i : Fin k, (x i.succ 0-x i.castSucc 0)⁻¹))^q)
    (hRep : ∀ (g : Test (k+1)) (e : ℝ), 0 < e →
      (∀ x ∈ tsupport (g : (Fin (k+1) → Euclidean4) → ℂ), ∀ i : Fin k, e ≤ x i.succ 0-x i.castSucc 0) →
      T g = ∫ x, K x*g x) :
    Integrable (fun x => K x*f x) ∧ T f = ∫ x, K x*f x := by
  obtain ⟨B,hBI,hB⟩ := real_density_uniform_ramp_dominator f hf K hA hKGrowth
  have h0 : timeRamp k 0 = 0 := by
    funext i
    simp [timeRamp,timeVector_zero]
  have hMeas : AEStronglyMeasurable (fun x => K x*f x) volume :=
    (hKmeas.mul f.continuous.measurable).aestronglyMeasurable
  refine ⟨hBI.mono' hMeas (Eventually.of_forall fun x => by
    simpa only [h0,add_zero] using hB 0 (by simp) x),?_⟩
  refine recover_original_by_chronological_ramp f hf T K hKmeas hKcont B hBI
    (fun e he => Eventually.of_forall (hB e ⟨he.1.le,he.2⟩)) ?_
  intro e he
  rw [hRep (pushTest e f) e he.1 (fun x hx i => pushTest_support_gap hf hx i)]
  let μ : Measure (Fin (k+1) → Euclidean4) := volume
  haveI : μ.IsAddHaarMeasure := by
    change (volume : Measure (Fin (k+1) → Euclidean4)).IsAddHaarMeasure
    rw [volume_pi]
    infer_instance
  rw [← integral_add_right_eq_self (μ := μ) (fun x => K x*pushTest e f x) (timeRamp k e)]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [pushTest,SchwartzMap.compSubConstCLM_apply,add_sub_cancel_right]

#print axioms exact_chronological_testing_of_real_density
end OSWChronologicalExhaustion


noncomputable section
namespace OSWChronologicalLocalization
open Set Filter MeasureTheory
open scoped SchwartzMap Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

structure LocalTestPatch (μ : Measure E) (T : 𝓢(E,ℂ) →L[ℂ] ℂ) (K : E → ℂ) where
  small : Set E
  large : Set E
  smallOpen : IsOpen small
  cutoff : E → ℂ
  smooth : cutoff.HasTemperateGrowth
  cutoff_one : ∀ x ∈ small, cutoff x = 1
  support_subset : tsupport cutoff ⊆ large
  formula : ∀ g : 𝓢(E,ℂ), tsupport (g : E → ℂ) ⊆ large →
    Integrable (fun x => K x*g x) μ ∧ T g = ∫ x, K x*g x ∂μ

/-- Exact finite-patch localisation for the unoriented full Schwartz
test. A compactly supported partition is not an independent
assumption: cut off the first patch, and induct on the remainder,
which vanishes on the open subset where the first cutoff equals one. -/
theorem finite_localization {μ : Measure E} {T : 𝓢(E,ℂ) →L[ℂ] ℂ} {K : E → ℂ}
    (patches : List (LocalTestPatch μ T K)) (f : 𝓢(E,ℂ))
    (hCover : ∀ x ∈ tsupport (f : E → ℂ), ∃ p ∈ patches, x ∈ p.small) :
    Integrable (fun x => K x*f x) μ ∧ T f = ∫ x, K x*f x ∂μ := by
  induction patches generalizing f with
  | nil =>
    have h0 : f = 0 := by
      ext x
      by_contra hn
      obtain ⟨p,hp,_⟩ := hCover x (subset_tsupport (f : E → ℂ) (show f x ≠ 0 from hn))
      exact List.not_mem_nil hp
    simp [h0]
  | cons p ps ih =>
    let g := SchwartzMap.smulLeftCLM ℂ p.cutoff f
    let r := f-g
    have hg (x : E) : g x = p.cutoff x*f x :=
      SchwartzMap.smulLeftCLM_apply_apply p.smooth f x
    have hgSupp : tsupport (g : E → ℂ) ⊆ p.large := by
      apply (closure_minimal ?_ isClosed_closure).trans p.support_subset
      intro x hx
      apply subset_tsupport
      intro h
      apply hx
      rw [hg,h,zero_mul]
    have hRest : tsupport (r : E → ℂ) ⊆ tsupport (f : E → ℂ) ∩ p.smallᶜ := by
      apply closure_minimal ?_ (isClosed_closure.inter p.smallOpen.isClosed_compl)
      intro x hx
      have hr (x : E) : r x = f x - p.cutoff x*f x := by
        change f x-g x = _
        rw [hg]
      refine ⟨subset_tsupport (f : E → ℂ) ?_,?_⟩
      · intro h
        apply hx
        rw [hr,h,mul_zero,sub_zero]
      · intro h
        apply hx
        rw [hr,p.cutoff_one x h,one_mul,sub_self]
    obtain ⟨hgInt,hgEq⟩ := p.formula g hgSupp
    obtain ⟨hrInt,hrEq⟩ := ih r (fun x hx => by
      obtain ⟨q,hq,hqx⟩ := hCover x (hRest hx).1
      rcases List.mem_cons.1 hq with hqp | hq'
      · subst q
        exact False.elim ((hRest hx).2 hqx)
      · exact ⟨q,hq',hqx⟩)
    have hsum : g+r=f := by dsimp [r]; abel
    have hPoint : (fun x => K x*f x) = fun x => (K x*g x)+(K x*r x) := by
      funext x
      nth_rw 1 [← hsum]
      change K x*(g x+r x) = _
      exact mul_add _ _ _
    refine ⟨hPoint.symm ▸ hgInt.add hrInt,?_⟩
    conv_lhs => rw [← hsum,map_add,hgEq,hrEq]
    rw [hPoint,integral_add hgInt hrInt]

#print axioms finite_localization
end OSWChronologicalLocalization

noncomputable section
namespace OSWChronologicalLocalization
open Set Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]

/-- The continuous local representatives of the original density really
give its exact tested distribution on every compact chronological
support. A finite collection of honest smooth cutoffs suffices. -/
theorem tested_density_on_compact_support {μ : Measure E} {T : 𝓢(E,ℂ) →L[ℂ] ℂ} {K : E → ℂ}
    {U : Set E} (f : 𝓢(E,ℂ)) (hCompact : HasCompactSupport (f : E → ℂ)) (hU : tsupport (f : E → ℂ) ⊆ U)
    (hLoc : ∀ x ∈ U, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ ∀ g : 𝓢(E,ℂ),
      tsupport (g : E → ℂ) ⊆ V →
      Integrable (fun z => K z*g z) μ ∧ T g = ∫ z, K z*g z ∂μ) :
    Integrable (fun z => K z*f z) μ ∧ T f = ∫ z, K z*f z ∂μ := by
  classical
  let X := tsupport (f : E → ℂ)
  have hPatch (x : X) : ∃ P : LocalTestPatch μ T K, x.val ∈ P.small := by
    obtain ⟨V,hVo,hVx,hVT⟩ := hLoc x.val (hU x.property)
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds hVx)
    let b : ContDiffBump x.val :=
      ⟨r/4,r/2,by positivity,by linarith⟩
    let χ (z : E) : ℂ := (b z:ℂ)
    have hχSupp : tsupport χ = tsupport (b : E → ℝ) := by
      change closure (Function.support χ) = closure (Function.support (b : E → ℝ))
      congr 1
      ext y
      change ((b y:ℝ):ℂ) ≠ 0 ↔ b y ≠ 0
      exact not_congr Complex.ofReal_eq_zero
    have hχCD : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp b.contDiff
    have hχCS : HasCompactSupport χ := by
      change IsCompact (tsupport χ)
      rw [hχSupp]
      exact b.hasCompactSupport
    let P : LocalTestPatch μ T K :=
      ⟨Metric.ball x.val (r/4),V,Metric.isOpen_ball,χ,hχCS.hasTemperateGrowth hχCD,
        (fun y hy => by
          dsimp [χ]
          rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy),Complex.ofReal_one]),
        (by
          rw [hχSupp,b.tsupport_eq]
          exact (Metric.closedBall_subset_ball (by dsimp [b]; linarith)).trans hball),
        hVT⟩
    exact ⟨P,Metric.mem_ball_self (by positivity)⟩
  choose Q hQ using hPatch
  have hC : X ⊆ ⋃ i : X, (Q i).small := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hQ ⟨x,hx⟩⟩
  obtain ⟨s,hs⟩ := hCompact.elim_finite_subcover (fun i : X => (Q i).small) (fun i => (Q i).smallOpen) hC
  apply finite_localization (s.toList.map Q) f
  intro x hx
  obtain ⟨i,hi,hsmall⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨Q i,List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩,hsmall⟩

#print axioms tested_density_on_compact_support
end OSWChronologicalLocalization

open Filter Set
open scoped SchwartzMap Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def dilationSchwartzCutoff (g : E → ℂ) (hg : HasCompactSupport g)
    (hCg : ContDiff ℝ ∞ g) (f : 𝓢(E, ℂ)) (t : ℝ) : 𝓢(E, ℂ) :=
  if ht : t = 0 then f
  else
    ((hg.comp_smul ht).mul_right (f' := (f : E → ℂ))).toSchwartzMap
      ((hCg.comp (contDiff_const.smul contDiff_id)).mul f.smooth')

private theorem dilationSchwartzCutoff_apply (g : E → ℂ) (hg : HasCompactSupport g)
    (hCg : ContDiff ℝ ∞ g) (hg0 : g 0 = 1) (f : 𝓢(E, ℂ)) (t : ℝ) (x : E) :
    dilationSchwartzCutoff g hg hCg f t x = g (t • x) * f x := by
  by_cases ht : t = 0
  · simp [dilationSchwartzCutoff, ht, hg0]
  · simp [dilationSchwartzCutoff, ht, Pi.mul_apply]

private theorem compactSupport_dilationSchwartzCutoff (g : E → ℂ) (hg : HasCompactSupport g)
    (hCg : ContDiff ℝ ∞ g) (f : 𝓢(E, ℂ)) {t : ℝ} (ht : t ≠ 0) :
    HasCompactSupport (dilationSchwartzCutoff g hg hCg f t : E → ℂ) := by
  rw [dilationSchwartzCutoff, dite_eq_right ht]
  exact (hg.comp_smul ht).mul_right

private theorem zeroOrder_dilation_sub_le {g : E → ℂ} (hCg : ContDiff ℝ ∞ g)
    {C : ℝ} (hC : ∀ x, ‖iteratedFDeriv ℝ 1 g x‖ ≤ C) (hg0 : g 0 = 1) (t : ℝ) (x : E) :
    ‖g (t • x) - 1‖ ≤ C * ‖t‖ * ‖x‖ := by
  have hd : ∀ x : E, ‖fderiv ℝ g x‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_one] using hC
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
    (fun y _ => (hCg.differentiable (by simp)) y)
    (fun y _ => hd y) (convex_univ : Convex ℝ (univ : Set E)) (mem_univ (0:E)) (mem_univ (t • x))
  simpa only [hg0, sub_zero, norm_smul, mul_assoc] using h

private theorem positiveOrder_dilation_sub_le {g : E → ℂ} (hCg : ContDiff ℝ ∞ g)
    {i : ℕ} (hi : 0 < i) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ C) {t : ℝ} (ht : ‖t‖ ≤ 1) (x : E) :
    ‖iteratedFDeriv ℝ i (fun y => g (t • y) - 1) x‖ ≤ C * ‖t‖ := by
  let L : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E
  have hL : ‖L‖ ≤ ‖t‖ :=
    L.opNorm_le_bound (norm_nonneg _) (fun y => by simp [L, norm_smul])
  have hCL : ContDiff ℝ i (g ∘ L) := (hCg.of_le (by simp)).comp L.contDiff
  change ‖iteratedFDeriv ℝ i ((g ∘ L) - fun _ : E => (1:ℂ)) x‖ ≤ _
  rw [iteratedFDeriv_sub hCL contDiff_const, iteratedFDeriv_const_of_ne hi.ne', sub_zero,
    L.iteratedFDeriv_comp_right hCg x (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ i g (L x)‖ * ∏ _j : Fin i, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ C * ∏ _j : Fin i, ‖t‖ := mul_le_mul (hC _) (Finset.prod_le_prod₀
      (fun _ _ => norm_nonneg _) (fun _ _ => hL)) (by positivity) hC0
    _ = C * ‖t‖^i := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC0
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)

private theorem dilationSchwartzCutoff_seminorm_le (g : E → ℂ) (hg : HasCompactSupport g)
    (hCg : ContDiff ℝ ∞ g) (hg0 : g 0 = 1) (f : 𝓢(E, ℂ)) (k j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {t : ℝ}, ‖t‖ ≤ 1 →
      SchwartzMap.seminorm ℂ k j (dilationSchwartzCutoff g hg hCg f t - f) ≤ M * ‖t‖ := by
  obtain ⟨C, hC0, hC⟩ := hg.exists_bound_iteratedFDeriv hCg (max 1 j)
  let A (i : ℕ) : ℝ := SchwartzMap.seminorm ℂ k (j-i) f +
    SchwartzMap.seminorm ℂ (k+1) (j-i) f
  refine ⟨∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * C * A i, by positivity, ?_⟩
  intro t ht
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (mul_nonneg (by positivity) (norm_nonneg _))
  intro x
  have hEq : ((dilationSchwartzCutoff g hg hCg f t - f : 𝓢(E, ℂ)) : E → ℂ) =
      fun y => (g (t • y) - 1) * f y := by
    funext y
    simp only [sub_apply, dilationSchwartzCutoff_apply g hg hCg hg0, sub_mul, one_mul]
  have hCut : ContDiff ℝ ∞ (fun y : E => g (t • y) - 1) :=
    (hCg.comp (contDiff_const.smul contDiff_id)).sub contDiff_const
  rw [hEq]
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hCut f.smooth' x (by simp)) (by positivity)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hI : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  let D (m : ℕ) : ℝ := ‖iteratedFDeriv ℝ m (f : E → ℂ) x‖
  let H (m : ℕ) : ℝ := ‖iteratedFDeriv ℝ m (fun y : E => g (t • y) - 1) x‖
  have hstep : ‖x‖^k * H i * D (j-i) ≤ C * A i * ‖t‖ := by
    by_cases h0 : i = 0
    · subst i
      have hb : H 0 ≤ C * ‖t‖ * ‖x‖ := by
        simpa only [H, norm_iteratedFDeriv_zero] using zeroOrder_dilation_sub_le hCg
          (hC 1 (le_max_left _ _)) hg0 t x
      calc
        _ ≤ ‖x‖^k * (C * ‖t‖ * ‖x‖) * D (j-0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (norm_nonneg _)
        _ = C * (‖x‖^(k+1) * D (j-0)) * ‖t‖ := by rw [pow_succ]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC0) (norm_nonneg _)
          exact (SchwartzMap.le_seminorm ℂ (k+1) (j-0) f x).trans
            (le_add_of_nonneg_left (apply_nonneg _ _))
    · have hb : H i ≤ C * ‖t‖ :=
        positiveOrder_dilation_sub_le hCg (Nat.pos_of_ne_zero h0) hC0
          (hC i (hI.trans (le_max_right _ _))) ht x
      calc
        _ ≤ ‖x‖^k * (C * ‖t‖) * D (j-i) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (norm_nonneg _)
        _ = C * (‖x‖^k * D (j-i)) * ‖t‖ := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC0) (norm_nonneg _)
          exact (SchwartzMap.le_seminorm ℂ k (j-i) f x).trans
            (le_add_of_nonneg_right (apply_nonneg _ _))
  change ‖x‖^k * ((j.choose i : ℝ) * H i * D (j-i)) ≤ ((j.choose i : ℝ) * C * A i) * ‖t‖
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (j.choose i)))

/-- Removal of smooth dilated cutoffs in the topology of the full
Schwartz space, not just for L¹-dominated families. -/
theorem dilationSchwartzCutoff_tendsto (g : E → ℂ) (hg : HasCompactSupport g)
    (hCg : ContDiff ℝ ∞ g) (hg0 : g 0 = 1) (f : 𝓢(E, ℂ)) :
    Tendsto (dilationSchwartzCutoff g hg hCg f) (𝓝 0) (𝓝 f) := by
  apply ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ f).2
  rintro ⟨k,j⟩ ε hε
  obtain ⟨M, _, hM⟩ := dilationSchwartzCutoff_seminorm_le g hg hCg hg0 f k j
  have hnorm := continuous_norm.tendsto (0:ℝ)
  have hlim : Tendsto (fun t : ℝ => M * ‖t‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using hnorm.const_mul M
  have hB : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ ≤ 1 :=
    (hnorm.eventually (Iio_mem_nhds (show ‖(0:ℝ)‖ < 1 by simp))).mono (fun _ h => h.le)
  filter_upwards [hB, hlim.eventually (Iio_mem_nhds hε)] with t ht hm
  exact (hM ht).trans_lt hm

#print axioms dilationSchwartzCutoff_tendsto

noncomputable section
open Set Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff
namespace OSWChronologicalLocalization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]

/-- Extension from compactly supported tests to the original Schwartz
test, with the same support constraint and the same integrable
density. The existing Schwartz dilation convergence is reused. -/
theorem recover_localized_density_on_integrable_test {μ : Measure E}
    (T : 𝓢(E,ℂ) →L[ℂ] ℂ) (K : E → ℂ) (hKm : Measurable K) (f : 𝓢(E,ℂ))
    {U : Set E} (hf : tsupport (f : E → ℂ) ⊆ U) (hInt : Integrable (fun x => K x*f x) μ)
    (hRep : ∀ g : 𝓢(E,ℂ), HasCompactSupport (g : E → ℂ) → tsupport (g : E → ℂ) ⊆ U →
      T g = ∫ x, K x*g x ∂μ) :
    T f = ∫ x, K x*f x ∂μ := by
  let b : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩
  let χ (x : E) : ℂ := (b x:ℂ)
  have hχC : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hχS : HasCompactSupport χ := by
    have hs : tsupport χ = tsupport (b : E → ℝ) := by
      change closure (Function.support χ) = closure (Function.support (b : E → ℝ))
      congr 1
      ext y
      exact not_congr Complex.ofReal_eq_zero
    change IsCompact (tsupport χ)
    rw [hs]
    exact b.hasCompactSupport
  have hχ0 : χ 0 = 1 := by
    dsimp [χ]
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0:ℝ) ≤ 1)),Complex.ofReal_one]
  have hχB (x : E) : ‖χ x‖ ≤ 1 := by
    change ‖(b x:ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_of_nonneg b.nonneg]
    exact b.le_one
  let g := dilationSchwartzCutoff χ hχS hχC f
  have hPoint (t : ℝ) (x : E) : g t x = χ (t • x)*f x :=
    dilationSchwartzCutoff_apply χ hχS hχC hχ0 f t x
  have hSupp (t : ℝ) : tsupport (g t : E → ℂ) ⊆ U := by
    apply (closure_minimal ?_ isClosed_closure).trans hf
    intro x hx
    apply subset_tsupport (f:E→ℂ)
    intro h
    apply hx
    rw [hPoint,h,mul_zero]
  let l : Filter ℝ := 𝓝[Ioi 0] 0
  haveI : l.NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    simp
  have hT : Tendsto (fun t => T (g t)) l (𝓝 (T f)) :=
    (T.continuous.tendsto _).comp ((dilationSchwartzCutoff_tendsto χ hχS hχC hχ0 f).mono_left nhdsWithin_le_nhds)
  have hEq : (fun t => T (g t)) =ᶠ[l] fun t => ∫ x, K x*g t x ∂μ := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht
    exact hRep (g t) (compactSupport_dilationSchwartzCutoff χ hχS hχC f (ne_of_gt ht)) (hSupp t)
  have hFMeas : ∀ᶠ t in l, AEStronglyMeasurable (fun x => K x*g t x) μ :=
    Eventually.of_forall fun t => (hKm.mul (g t).continuous.measurable).aestronglyMeasurable
  have hDom : ∀ᶠ t in l, ∀ᵐ x ∂μ, ‖K x*g t x‖ ≤ ‖K x*f x‖ := by
    apply Eventually.of_forall
    intro t
    apply Eventually.of_forall
    intro x
    rw [hPoint,norm_mul,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hχB _)) (norm_nonneg _)
  have hLim : ∀ᵐ x ∂μ, Tendsto (fun t => K x*g t x) l (𝓝 (K x*f x)) := by
    apply Eventually.of_forall
    intro x
    have hMap : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
    have hT₀ : Tendsto (fun t : ℝ => χ (t • x)) (𝓝 0) (𝓝 (χ ((0:ℝ) • x))) :=
      (hχC.continuous.comp hMap).tendsto (0:ℝ)
    have hh := hT₀.mono_left (show l ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have he : Tendsto (fun t : ℝ => χ (t • x)) l (𝓝 (1:ℂ)) := by
      simpa only [Function.comp_apply,zero_smul,hχ0] using hh
    simpa only [hPoint,one_mul] using (tendsto_const_nhds.mul (he.mul tendsto_const_nhds) :
      Tendsto (fun t : ℝ => K x*(χ (t • x)*f x)) l (𝓝 (K x*(1*f x))))
  have hIntLim := tendsto_integral_filter_of_dominated_convergence (fun x => ‖K x*f x‖)
    hFMeas hDom hInt.norm hLim
  exact tendsto_nhds_unique (hT.congr' hEq) hIntLim

#print axioms recover_localized_density_on_integrable_test
end OSWChronologicalLocalization

noncomputable section
open Filter Set MeasureTheory
open scoped Topology SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWChronologicalExhaustion

/-- The full chronological-flat test identity for a single canonical
real density: genuine tested local representatives and the real
growth bound suffice. The proof first handles compact localisation,
then removes a large-radius smooth cutoff and finally removes the
positive ordered time ramp. Neither limit changes the original test. -/
theorem exact_chronological_testing_from_local_representatives {k q : ℕ}
    (f : Test (k+1)) (hf : ChronologicalFlat f) (T : Test (k+1) →L[ℂ] ℂ)
    (K : (Fin (k+1) → Euclidean4) → ℂ) (hKm : Measurable K)
    (hKcont : ∀ x : Fin (k+1) → Euclidean4, StrictMono (fun j => x j 0) → ContinuousAt K x)
    {A : ℝ} (hA : 0 ≤ A)
    (hKGrowth : ∀ x : Fin (k+1) → Euclidean4, StrictMono (fun j => x j 0) →
      ‖K x‖ ≤ A*((1+‖spaceGaps x‖)*(1+∑ i : Fin k, (x i.succ 0-x i.castSucc 0))*
        (1+∑ i : Fin k, (x i.succ 0-x i.castSucc 0)⁻¹))^q)
    (hLoc : ∀ x : Fin (k+1) → Euclidean4, StrictMono (fun j => x j 0) →
      ∃ V : Set (Fin (k+1) → Euclidean4), IsOpen V ∧ x ∈ V ∧ ∀ g : Test (k+1),
        tsupport (g : (Fin (k+1) → Euclidean4) → ℂ) ⊆ V →
        Integrable (fun z => K z*g z) ∧ T g = ∫ z, K z*g z) :
    Integrable (fun z => K z*f z) ∧ T f = ∫ z, K z*f z := by
  apply exact_chronological_testing_of_real_density f hf T K hKm hKcont hA hKGrowth
  intro g e he hg
  let U : Set (Fin (k+1) → Euclidean4) := {x | StrictMono (fun j => x j 0)}
  have hU : tsupport (g : (Fin (k+1) → Euclidean4) → ℂ) ⊆ U := by
    intro x hx
    apply Fin.strictMono_iff_lt_succ.2
    intro i
    exact sub_pos.mp (he.trans_le (hg x hx i))
  have hgFlat : ChronologicalFlat g := by
    intro x hx
    have hX : x ∉ tsupport (g : (Fin (k+1) → Euclidean4) → ℂ) := fun hm => hx (hU hm)
    refine ⟨image_eq_zero_of_notMem_tsupport hX,fun n => ?_⟩
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hX (tsupport_iteratedFDeriv_subset n h)
  obtain ⟨B,hBI,hB⟩ := real_density_uniform_ramp_dominator g hgFlat K hA hKGrowth
  have hRamp0 : timeRamp k 0 = 0 := by funext i; simp [timeRamp,timeVector_zero]
  have hInt : Integrable (fun x => K x*g x) :=
    hBI.mono' (hKm.mul g.continuous.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [hRamp0,add_zero] using hB 0 (by simp) x)
  apply OSWChronologicalLocalization.recover_localized_density_on_integrable_test T K hKm g hU hInt
  intro g₁ hg₁ hg₁U
  exact (OSWChronologicalLocalization.tested_density_on_compact_support g₁ hg₁ hg₁U hLoc).2

#print axioms exact_chronological_testing_from_local_representatives
end OSWChronologicalExhaustion

noncomputable section
open Set Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWRotatedCut OSWForwardAtlas
namespace OSWAbsoluteNormalization

private theorem canonical_absolute_volume (n : ℕ) : MeasurePreserving (canonicalAbsoluteCoords n) := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finProdFinEquiv : (Fin n × Fin 4) ≃ Fin (n*4))
  exact e.measurePreserving.comp (OSWPhysicalFlatVolume.flat_preserves_actual_volume n)

private theorem canonical_mem_chronological {n : ℕ} (X : Tuples n) :
    canonicalAbsoluteCoords n X ∈ canonicalChronological n ↔ StrictMono (fun i => X i 0) := by
  change strictChronological ((canonicalAbsoluteCoords n).symm (canonicalAbsoluteCoords n X)) ↔ _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- Physical representatives are exactly the common local tested germ
and are extended by zero only off the open chronology. -/
def correctedPhysicalDensity {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {n : ℕ} (hn : 0<n) (X : Tuples n) : ℂ := by
  classical
  exact if hx : canonicalAbsoluteCoords n X ∈ canonicalChronological n then
    canonicalPointValue h hn (canonicalAbsoluteCoords n X) hx
  else 0

private theorem correctedPhysicalDensity_eq_germ {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {n : ℕ} (hn : 0<n) {U : Set (Eucl (n*4))} {g : Eucl (n*4)→ℂ} (hU : IsOpen U)
    (hg : Continuous g) (hG : ∀ f : 𝓢(Eucl (n*4),ℂ), tsupport (f : Eucl (n*4) → ℂ) ⊆ U →
      canonicalAbsoluteDistribution F n f = ∫ y, g y*f y) :
    EqOn (correctedPhysicalDensity h hn) (g ∘ canonicalAbsoluteCoords n)
      ((canonicalAbsoluteCoords n) ⁻¹' (U ∩ canonicalChronological n)) := by
  intro X hX
  let y := canonicalAbsoluteCoords n X
  change y∈U∩canonicalChronological n at hX
  have hX' : canonicalAbsoluteCoords n X ∈ canonicalChronological n := hX.2
  simp only [correctedPhysicalDensity,dif_pos hX',Function.comp_apply]
  change canonicalPointValue h hn y hX.2 = g y
  let q := canonical_OS_analytic_germ h hn y hX.2
  obtain ⟨hV,hyV,hc,_,hQ⟩ := q.choose_spec.choose_spec
  have he : EqOn q.choose_spec.choose g (q.choose∩U) :=
    continuous_representatives_eqOn (hV.inter hU) hc hg (fun f _ hf =>
      (hQ f (hf.trans inter_subset_left)).symm.trans (hG f (hf.trans inter_subset_right)))
  exact he ⟨hyV,hX.1⟩

theorem correctedPhysicalDensity_analytic {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {n : ℕ} (hn : 0<n) :
    AnalyticOnNhd ℝ (correctedPhysicalDensity h hn) {X|StrictMono (fun i => X i 0)} := by
  intro X hX
  let Q := canonicalAbsoluteCoords n
  have hX' := (canonical_mem_chronological X).2 hX
  obtain ⟨U,g,hU,hyU,hg,ha,hr⟩ := canonical_OS_analytic_germ h hn (Q X) hX'
  let V := Q ⁻¹' (U ∩ canonicalChronological n)
  have hV : IsOpen V := (hU.inter (canonicalChronological_isOpen n)).preimage Q.continuous
  have hv : X∈V := ⟨hyU,hX'⟩
  have hc : AnalyticAt ℝ (g ∘ Q) X := (ha (Q X) hyU).comp (Q.toContinuousLinearMap.analyticAt X)
  apply hc.congr
  filter_upwards [hV.mem_nhds hv] with y hy
  exact (correctedPhysicalDensity_eq_germ h hn hU hg hr hy).symm

private theorem correctedPhysicalDensity_measurable {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {n : ℕ} (hn : 0<n) : Measurable (correctedPhysicalDensity h hn) := by
  let U : Set (Tuples n) := {X | StrictMono (fun i => X i 0)}
  let K := correctedPhysicalDensity h hn
  have hU : IsOpen U := strictChronological_open n
  have hm := (correctedPhysicalDensity_analytic h hn).continuousOn.measurable_piecewise
    (continuous_const.continuousOn (s := Uᶜ) : ContinuousOn (fun _ : Tuples n => (0:ℂ)) Uᶜ) hU.measurableSet
  have hEq : U.piecewise K (fun _ => 0) = K := by
    funext X
    by_cases hx : X∈U
    · exact piecewise_eq_of_mem U K _ hx
    · have hN : canonicalAbsoluteCoords n X ∉ canonicalChronological n :=
        fun hp => hx ((canonical_mem_chronological X).1 hp)
      simp only [K,correctedPhysicalDensity,dif_neg hN,piecewise_eq_of_notMem U _ _ hx]
  change Measurable K
  rw [←hEq]
  exact hm

private theorem correctedPhysicalDensity_local_integral {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {n : ℕ} (hn : 0<n) (X : Tuples n) (hX : StrictMono (fun i => X i 0)) :
    ∃ V : Set (Tuples n), IsOpen V ∧ X∈V ∧ ∀ f : Test n,
      tsupport (f : Tuples n → ℂ) ⊆ V →
      Integrable (fun y => correctedPhysicalDensity h hn y*f y) ∧
        F n (fun _ => PUnit.unit) f = ∫ y, correctedPhysicalDensity h hn y*f y := by
  let Q := canonicalAbsoluteCoords n
  let z := Q X
  have hChron := (canonical_mem_chronological X).2 hX
  obtain ⟨U,g,hU,hz,hg,_,hRep⟩ := canonical_OS_analytic_germ h hn z hChron
  obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.mp (hU.inter (canonicalChronological_isOpen n)) z ⟨hz,hChron⟩
  let V := Q ⁻¹' Metric.ball z ε
  refine ⟨V,Metric.isOpen_ball.preimage Q.continuous,Metric.mem_ball_self hε,?_⟩
  intro f hf
  let f' := coordinatePull Q.symm 0 f
  have hf' : tsupport (f' : Eucl (n*4) → ℂ) ⊆ Metric.ball z ε := by
    intro y hy
    change y∈tsupport (coordinatePull Q.symm 0 f : Eucl (n*4) → ℂ) at hy
    rw [coordinatePull_tsupport] at hy
    simp only [mem_preimage,add_zero] at hy
    have hy' : Q.symm y∈V := hf hy
    simpa only [V,mem_preimage,ContinuousLinearEquiv.apply_symm_apply] using hy'
  have hC : HasCompactSupport (f' : Eucl (n*4) → ℂ) :=
    (isCompact_closedBall z ε).of_isClosed_subset (isClosed_tsupport _) (hf'.trans Metric.ball_subset_closedBall)
  have hF : canonicalAbsoluteDistribution F n f' = F n (fun _ => PUnit.unit) f := by
    change F n _ (coordinatePull Q 0 f') = F n _ f
    congr 1
    ext x
    simp only [f',coordinatePull_apply,add_zero,ContinuousLinearEquiv.symm_apply_apply]
  have hI : Integrable (fun y => g y*f' y) :=
    (hg.mul f'.continuous).integrable_of_hasCompactSupport hC.mul_left
  have hEq : (fun y => correctedPhysicalDensity h hn y*f y) = (fun z => g z*f' z) ∘ Q := by
    funext y
    have hb : f' (Q y)=f y := by
      simp only [f',coordinatePull_apply,add_zero,ContinuousLinearEquiv.symm_apply_apply]
    simp only [Function.comp_apply,hb]
    by_cases hy : y∈V
    · rw [correctedPhysicalDensity_eq_germ h hn hU hg hRep (hεU hy)]
      rfl
    · rw [image_eq_zero_of_notMem_tsupport (fun ht => hy (hf ht)),mul_zero,mul_zero]
  rw [hEq]
  exact ⟨(canonical_absolute_volume n).integrable_comp_of_integrable hI,
    hF.symm.trans ((hRep f' (hf'.trans (hεU.trans inter_subset_left))).trans
      ((canonical_absolute_volume n).integral_comp Q.toHomeomorph.measurableEmbedding (fun y => g y*f' y)).symm)⟩

open OSWRealRelativePacket

def relativeTimes {k : ℕ} (X : Tuples (k+1)) : Fin k → ℝ :=
  fun i => X i.succ 0-X i.castSucc 0

theorem chronological_iff_positive_relativeTimes {k : ℕ} (X : Tuples (k+1)) :
    StrictMono (fun i => X i 0) ↔ ∀ i,0<relativeTimes X i := by
  rw [Fin.strictMono_iff_lt_succ]
  simp only [relativeTimes,sub_pos]

private theorem reconstruct_absolute_packet {k : ℕ} (X : Tuples (k+1)) :
    OSWRealRelativePacket.accumulate (X 0) (relativeTimes X) (spaceGaps X) = X := by
  funext j
  induction j using Fin.induction with
  | zero => simp only [OSWRealRelativePacket.accumulate,prefixSum_zero,add_zero]
  | succ j ih =>
    have he := accumulate_adjacent (X 0) (relativeTimes X) (spaceGaps X) j
    have hIncr : spacetimeIncrement (relativeTimes X j) (spaceGaps X j) = X j.succ-X j.castSucc := by
      ext i
      refine Fin.cases ?_ (fun s => ?_) i <;> rfl
    rw [hIncr,ih] at he
    exact sub_left_inj.mp he

/-- Genuine real-slice reconstruction on relative coordinates, with a
zero extension outside strict chronology; the value off that region
never affects the collision-flat ordered tests. -/
def actualRealSchwinger {F : ScalarFamily} (h : CorrectedScalarOSAxioms F) {k : ℕ}
    (t : Fin k → ℝ) (x : Fin k → SpatialGap) : ℂ :=
  if ht : ∀ i,0<t i then exactRealRelativeValue h t x ht else 0

theorem physicalDensity_eq_real_schwinger {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {k : ℕ} (X : Tuples (k+1)) :
    correctedPhysicalDensity h (Nat.succ_pos k) X =
      actualRealSchwinger h (relativeTimes X) (spaceGaps X) := by
  by_cases hX : StrictMono (fun i => X i 0)
  · have ht := (chronological_iff_positive_relativeTimes X).1 hX
    obtain ⟨hC,hC',hOrigin⟩ := canonicalPointValue_first_origin h X hX
    have hacc : (fun i => X i-X 0) = OSWRealRelativePacket.accumulate 0 (relativeTimes X) (spaceGaps X) := by
      funext i
      have hh := congrFun (reconstruct_absolute_packet X) i
      change X 0+prefixSum (fun j => spacetimeIncrement (relativeTimes X j) (spaceGaps X j)) i = X i at hh
      change X i-X 0 = 0+prefixSum (fun j => spacetimeIncrement (relativeTimes X j) (spaceGaps X j)) i
      rw [←hh]
      abel
    rw [correctedPhysicalDensity,dif_pos hC,actualRealSchwinger,dif_pos ht]
    rw [hOrigin]
    unfold exactRealRelativeValue
    have hSame {Y Z : Tuples (k+1)} (he : Y=Z)
        (hy : canonicalAbsoluteCoords (k+1) Y ∈ canonicalChronological (k+1))
        (hz : canonicalAbsoluteCoords (k+1) Z ∈ canonicalChronological (k+1)) :
        canonicalPointValue h (Nat.succ_pos k) _ hy = canonicalPointValue h (Nat.succ_pos k) _ hz := by
      subst Z
      rfl
    exact hSame hacc hC' _
  · have hn : ¬∀ i,0<relativeTimes X i := fun ht => hX ((chronological_iff_positive_relativeTimes X).2 ht)
    have hc : canonicalAbsoluteCoords (k+1) X ∉ canonicalChronological (k+1) :=
      fun ht => hX ((canonical_mem_chronological X).1 ht)
    simp only [correctedPhysicalDensity,dif_neg hc,actualRealSchwinger,dif_neg hn]

theorem corrected_OS_exact_ordered_distribution {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (hS : Summable intWeight) {k : ℕ} (f : Test (k+1)) (hf : ChronologicalFlat f) :
    Integrable (fun X : Tuples (k+1) => actualRealSchwinger h (relativeTimes X) (spaceGaps X)*f X) ∧
      F (k+1) (fun _ => PUnit.unit) f =
        ∫ X : Tuples (k+1), actualRealSchwinger h (relativeTimes X) (spaceGaps X)*f X := by
  obtain ⟨M,B,A,C,_,hA,hC,hG⟩ := corrected_OS_relative_real_growth h hS
  let D := correctedPhysicalDensity h (Nat.succ_pos k)
  have hD : (fun X => actualRealSchwinger h (relativeTimes X) (spaceGaps X)*f X) =
      fun X => D X*f X := by
    funext X
    rw [← physicalDensity_eq_real_schwinger]
  rw [hD]
  apply OSWChronologicalExhaustion.exact_chronological_testing_from_local_representatives
    (q := M*k) f hf (F (k+1) (fun _ => PUnit.unit)) D
    (correctedPhysicalDensity_measurable h _) (fun X hX => (correctedPhysicalDensity_analytic h _ X hX).continuousAt)
    (A := A*C^k*(k.factorial:ℝ)^B) (by positivity)
  · intro X hX
    have ht : ∀ i,0<relativeTimes X i := (chronological_iff_positive_relativeTimes X).1 hX
    change ‖correctedPhysicalDensity h (Nat.succ_pos k) X‖ ≤ _
    rw [physicalDensity_eq_real_schwinger,actualRealSchwinger,dif_pos ht]
    exact hG k (relativeTimes X) (spaceGaps X) ht
  · intro X hX
    exact correctedPhysicalDensity_local_integral h _ X hX

#print axioms canonical_absolute_volume
#print axioms physicalDensity_eq_real_schwinger
#print axioms corrected_OS_exact_ordered_distribution
/-- The actual original real Schwinger slice with exact nonseparated
chronological testing and all-degree factorial growth. This is the
combined real input to the complex angular induction. -/
theorem corrected_OS_real_slice {F : ScalarFamily} (h : CorrectedScalarOSAxioms F) :
    (∀ (k : ℕ) (f : Test (k+1)), ChronologicalFlat f →
      Integrable (fun X : Tuples (k+1) => actualRealSchwinger h (relativeTimes X) (spaceGaps X)*f X) ∧
        F (k+1) (fun _ => PUnit.unit) f =
          ∫ X : Tuples (k+1), actualRealSchwinger h (relativeTimes X) (spaceGaps X)*f X) ∧
    ∃ (M B : ℕ) (A C : ℝ), 0<M ∧ 0<A ∧ 0<C ∧
      ∀ (k : ℕ) (t : Fin k→ℝ) (x : Fin k→SpatialGap), (∀ i,0<t i) →
        ‖actualRealSchwinger h t x‖ ≤ A*C^k*(k.factorial:ℝ)^B*(relativeActualGrowthFactor t x)^(M*k) := by
  have hs := OSWActualAnalyticSeed.intWeight_summable
  refine ⟨fun _ f hf => corrected_OS_exact_ordered_distribution h hs f hf,?_⟩
  obtain ⟨M,B,A,C,hM,hA,hC,hG⟩ := corrected_OS_relative_real_growth h hs
  refine ⟨M,B,A,C,hM,hA,hC,?_⟩
  intro k t x ht
  rw [actualRealSchwinger,dif_pos ht]
  exact hG k t x ht

#print axioms corrected_OS_real_slice

end OSWAbsoluteNormalization

noncomputable section
open Filter Set MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick

namespace OSWPointGramGeometry

private theorem quantize_word_pair {F : Family PUnit} (h : ReflectedOSTimeData F)
    {m n : ℕ} (a : Test m) (b : Test n) (ha : PositiveOrdered a) (hb : PositiveOrdered b) :
    inner ℂ (FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial (makeWord a ha)))
      (FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial (makeWord b hb))) =
      F (m+n) (fun _ => PUnit.unit) (reflectedTestPair timeFlip a b) := by
  rw [FormDomain.inner_quantize]
  change schwingerPair F (wordPolynomial (makeWord a ha)) (wordPolynomial (makeWord b hb)) = _
  have hp := jointAdvance_word (F := F) a b ha hb 0
  have hz : shiftSecondBlock m n (0:ℝ) = 0 := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [shiftSecondBlock]
    · intro j
      ext k
      simp [shiftSecondBlock,timeVector,EuclideanSpace.single]
  have h0 : jointAdvance m n 0 (reflectedTestPair timeFlip a b) = reflectedTestPair timeFlip a b := by
    ext y
    simp only [jointAdvance, SchwartzMap.compSubConstCLM_apply, NNReal.coe_zero, hz, sub_zero]
  rw [h0,advancePolynomial_zero] at hp
  exact hp.symm

private theorem reflected_pair_flat_real {m n : ℕ} (a : Test m) (b : Test n)
    (ha : ∀ u : Flat m, (a ((flat m).symm u)).im = 0)
    (hb : ∀ v : Flat n, (b ((flat n).symm v)).im = 0) (z : Flat (m+n)) :
    reflectedTestPair timeFlip a b ((flat (m+n)).symm z) = (realCutKernel a b z : ℂ) := by
  have ha' := ha (flat m (cutL ((flat (m+n)).symm z)))
  have hb' := hb (flat n (cutR ((flat (m+n)).symm z)))
  simp only [ContinuousLinearEquiv.symm_apply_apply] at ha' hb'
  rw [reflectedTestPair_apply]
  change star (a (cutL ((flat (m+n)).symm z))) * b (cutR ((flat (m+n)).symm z)) = _
  dsimp only [realCutKernel]
  rw [Complex.ofReal_mul]
  congr 1
  · apply Complex.ext <;> simp [ha']
  · apply Complex.ext <;> simp [hb']

structure PointMasks {n : ℕ} (X : Tuples n) where
  test : ℕ → Test n
  radius : ℕ → ℝ
  radiusTendsto : Tendsto radius atTop (𝓝 0)
  forward : ∀ k, PositiveOrdered (test k)
  pos : ∀ k y, 0 ≤ (test k ((flat n).symm y)).re
  real : ∀ k y, (test k ((flat n).symm y)).im = 0
  support : ∀ k, tsupport (fun y : Flat n => test k ((flat n).symm y)) ⊆
    Metric.closedBall (flat n X) (radius k)
  mass : ∀ k, ∫ y : Flat n, (test k ((flat n).symm y)).re = 1

def PointMasks.const {n : ℕ} (X : Tuples n) (hX : PositiveTimeChamber X) : PointMasks X :=
  Classical.choice (show Nonempty (PointMasks X) from by
    obtain ⟨f,r,hr,hlim,hord,hp,hre,hs,hm⟩ := normalized_positive_word_masks X hX
    exact ⟨⟨f,r,hlim,hord,hp,hre,hs,hm⟩⟩)

def shiftedPoint {n : ℕ} (X : Tuples n) (t : ℝ≥0) : Tuples n :=
  X + (fun _ => timeVector t)

private theorem shiftedPoint_chamber {n : ℕ} {X : Tuples n}
    (hX : PositiveTimeChamber X) (t : ℝ≥0) : PositiveTimeChamber (shiftedPoint X t) := by
  have ht (i : Fin n) : (shiftedPoint X t i) 0 = (X i) 0 + (t : ℝ) := by
    change ((X i) 0 + (timeVector t) 0) = _
    simp
  constructor
  · intro i
    rw [ht]
    exact add_pos_of_pos_of_nonneg (hX.1 i) t.property
  · intro i j hij
    simp only [ht]
    linarith [hX.2 hij]

def PointWord.advance (w : PointWord) (t : ℝ≥0) : PointWord :=
  ⟨w.1,⟨shiftedPoint w.config t,shiftedPoint_chamber w.2.property t⟩⟩

def PointMasks.advance {n : ℕ} {X : Tuples n} (A : PointMasks X) (t : ℝ≥0) :
    PointMasks (shiftedPoint X t) := by
  let a : Tuples n := fun _ => timeVector t
  let d : Flat n := flat n a
  let test (k : ℕ) : Test n := translationTest n (-timeVector t) (A.test k)
  have hval (k : ℕ) (y : Flat n) : test k ((flat n).symm y) = A.test k ((flat n).symm (y-d)) := by
    change translationTest n (-timeVector t) (A.test k) ((flat n).symm y) = _
    rw [translationTest_apply,map_sub,show (flat n).symm d = a from (flat n).symm_apply_apply a]
    congr 1

  refine ⟨test,A.radius,A.radiusTendsto,fun k => translationTest_future t (A.forward k),
    fun k y => hval k y ▸ A.pos k (y-d),fun k y => hval k y ▸ A.real k (y-d),?_,?_⟩
  · intro k
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    have hmem : y-d ∈ Function.support (fun z : Flat n => A.test k ((flat n).symm z)) := by
      simp only [Function.mem_support, hval] at hy ⊢
      exact hy
    have hB := A.support k (subset_closure hmem)
    rw [Metric.mem_closedBall,dist_eq_norm] at hB ⊢
    convert hB using 2
    simp only [shiftedPoint,map_add]
    dsimp [a,d]
    abel
  · intro k
    change (∫ y : Flat n, (test k ((flat n).symm y)).re) = 1
    simp_rw [hval,sub_eq_add_neg]
    exact (integral_add_right_eq_self (fun z : Flat n => (A.test k ((flat n).symm z)).re) (-d)).trans (A.mass k)

def maskVector {F : Family PUnit} (h : ReflectedOSTimeData F) {n : ℕ} {X : Tuples n}
    (A : PointMasks X) (k : ℕ) : Hilb h :=
  FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial (makeWord (A.test k) (A.forward k)))

private theorem maskVector_advance {F : Family PUnit} (h : ReflectedOSTimeData F) {n : ℕ}
    {X : Tuples n} (A : PointMasks X) (t : ℝ≥0) (k : ℕ) :
    maskVector h (A.advance t) k = intrinsicT h t (maskVector h A k) := by
  simp only [maskVector,intrinsicT_q,wordPolynomial,advancePolynomial,realizePolynomial_single,one_smul]
  rfl

/-- The canonical configuration states are independent of the two
independently chosen real compact approximate identities used at the cut. -/
theorem actual_mask_pair_tendsto {F : Family PUnit} (h : ReflectedOSTimeData F)
    (K : PointWord → PointWord → ℂ) (w v : PointWord)
    (U : Set (Flat ((w.1+1)+(v.1+1)))) (g : Flat ((w.1+1)+(v.1+1)) → ℂ)
    (hU : IsOpen U) (hcen : cutCenter w v ∈ U) (hg : Continuous g) (hK : g (cutCenter w v) = K w v)
    (hRep : ∀ f : 𝓢(Flat ((w.1+1)+(v.1+1)),ℂ),
      tsupport (f : Flat ((w.1+1)+(v.1+1)) → ℂ) ⊆ U →
      flatSchwinger F _ f = ∫ z, g z * f z)
    (a : PointMasks w.config) (b : PointMasks v.config) :
    Tendsto (fun i : ℕ × ℕ => inner ℂ (maskVector h a i.1) (maskVector h b i.2))
      (atTop ×ˢ atTop) (𝓝 (K w v)) := by
  let m := w.1+1
  let n := v.1+1
  have hA := reflected_kernel_integral_tendsto w.config v.config a.test b.test a.radius b.radius
    a.radiusTendsto b.radiusTendsto a.support b.support a.pos b.pos a.mass b.mass g hg
  rw [show g (flat (m+n) (gluedPoint w.config v.config)) = K w v from hK] at hA
  refine hA.congr' ?_
  obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.1 hU _ hcen
  have hRad : Tendsto (fun i : ℕ × ℕ => a.radius i.1 + b.radius i.2) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [Function.comp_def,add_zero] using
      (a.radiusTendsto.comp tendsto_fst).add (b.radiusTendsto.comp tendsto_snd)
  filter_upwards [hRad.eventually (gt_mem_nhds hε)] with i hi
  let P := reflectedTestPair timeFlip (a.test i.1) (b.test i.2)
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (m+n)).symm P
  have hf (z : Flat (m+n)) : f z = (realCutKernel (a.test i.1) (b.test i.2) z : ℂ) :=
    reflected_pair_flat_real _ _ (a.real i.1) (b.real i.2) z
  have hs : tsupport (f : Flat (m+n) → ℂ) ⊆ U := by
    have he : Function.support (f : Flat (m+n) → ℂ) =
        Function.support (realCutKernel (a.test i.1) (b.test i.2)) := by
      ext z
      simp only [Function.mem_support,hf,Complex.ofReal_ne_zero]
    exact (closure_mono he.le).trans
      ((reflected_kernel_tsupport_radius w.config v.config _ _ (a.support _) (b.support _)).trans
        ((Metric.closedBall_subset_ball hi).trans hεU))
  have hD : flatSchwinger F (m+n) f = F (m+n) (fun _ => PUnit.unit) P := by
    change F (m+n) (fun _ => PUnit.unit) (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat _) f) = _
    congr 1
  change (∫ z, realCutKernel (a.test i.1) (b.test i.2) z • g z) =
    inner ℂ (maskVector h a i.1) (maskVector h b i.2)
  dsimp only [maskVector]
  rw [quantize_word_pair h,← hD,hRep f hs]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [hf, Complex.real_smul]
  exact mul_comm _ _

/-- The real-time Euclidean semigroup shifts the right physical point
configuration itself, not an auxiliary coefficient germ. -/
theorem realize_advance_covariant_point_states {F : Family PUnit} (h : ReflectedOSTimeData F)
    (K : PointWord → PointWord → ℂ)
    (hGerm : ∀ w v : PointWord, ∃ (U : Set (Flat ((w.1+1)+(v.1+1))))
      (g : Flat ((w.1+1)+(v.1+1)) → ℂ), IsOpen U ∧ cutCenter w v ∈ U ∧
      Continuous g ∧ g (cutCenter w v) = K w v ∧
      ∀ f : 𝓢(Flat ((w.1+1)+(v.1+1)),ℂ), tsupport (f : Flat ((w.1+1)+(v.1+1)) → ℂ) ⊆ U →
        flatSchwinger F _ f = ∫ z, g z*f z) :
    ∃ V : PointWord → Hilb h, (∀ w v, inner ℂ (V w) (V v) = K w v) ∧
      (∀ w, Tendsto (maskVector h (PointMasks.const w.config w.2.property)) atTop (𝓝 (V w))) ∧
      ∀ (w : PointWord) (t : ℝ≥0), intrinsicT h t (V w) = V (w.advance t) := by
  let A (w : PointWord) := PointMasks.const w.config w.2.property
  have hA (w v : PointWord) (a : PointMasks w.config) (b : PointMasks v.config) :
      Tendsto (fun i : ℕ × ℕ => inner ℂ (maskVector h a i.1) (maskVector h b i.2))
        (atTop ×ˢ atTop) (𝓝 (K w v)) := by
    obtain ⟨U,g,hU,hX,hg,hgK,hRep⟩ := hGerm w v
    exact actual_mask_pair_tendsto h K w v U g hU hX hg hgK hRep a b
  obtain ⟨V,hV,hG⟩ := OSWBoundaryGramProbe.realize_boundary_gram
    (l := atTop) (fun w k => maskVector h (A w) k) K (fun w v => hA w v (A w) (A v))
  refine ⟨V,hG,hV,fun w t => ?_⟩
  let w' := w.advance t
  let B : PointMasks w'.config := (A w).advance t
  let v := intrinsicT h t (V w)
  have hB : Tendsto (maskVector h B) atTop (𝓝 v) := by
    have ht := ((intrinsicT h t).continuous.tendsto (V w)).comp (hV w)
    refine ht.congr (fun k => ?_)
    exact (maskVector_advance h (A w) t k).symm
  have hlim {u z : Hilb h} (C D : PointMasks w'.config)
      (hC : Tendsto (maskVector h C) atTop (𝓝 u)) (hD : Tendsto (maskVector h D) atTop (𝓝 z)) :
      inner ℂ u z = K w' w' :=
    tendsto_nhds_unique ((hC.comp tendsto_fst).inner (hD.comp tendsto_snd)) (hA w' w' C D)
  have hh : inner ℂ (v-V w') (v-V w') = 0 := by
    rw [inner_sub_left,inner_sub_right,inner_sub_right, hlim B B hB hB,
      hlim B (A w') hB (hV w'),hlim (A w') B (hV w') hB,hG w' w',sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)

#print axioms actual_mask_pair_tendsto
#print axioms realize_advance_covariant_point_states
end OSWPointGramGeometry

namespace OSWPointGramGeometry
open OSWAbsoluteNormalization OSWRotatedCut OSWForwardAtlas
/-- The mixed reflected point states use genuine canonical chronological
germs of the original OS distributions. No point evaluation on an
arbitrary distribution or additional OS positivity assumption is used. -/
theorem corrected_OS_advance_covariant_real_point_states {F : ScalarFamily} (h : CorrectedScalarOSAxioms F) :
    ∃ (K : PointWord → PointWord → ℂ)
      (V : PointWord → FormDomain.PhysicalHilbert (schwingerForm F h.reflected)),
      (∀ w v, inner ℂ (V w) (V v) = K w v) ∧
      (∀ w t, intrinsicT h.reflectedTimeData t (V w) = V (w.advance t)) ∧
      (∀ w, Tendsto (maskVector h.reflectedTimeData (PointMasks.const w.config w.2.property)) atTop (𝓝 (V w))) ∧
      ∀ w v, ∃ (U : Set (Eucl (((w.1+1)+(v.1+1))*4))) (g : Eucl (((w.1+1)+(v.1+1))*4) → ℂ),
        IsOpen U ∧ canonicalAbsoluteCoords _ (gluedPoint w.config v.config) ∈ U ∧
        Continuous g ∧ AnalyticOnNhd ℝ g U ∧
        g (canonicalAbsoluteCoords _ (gluedPoint w.config v.config)) = K w v ∧
        ∀ f : 𝓢(Eucl (((w.1+1)+(v.1+1))*4),ℂ), tsupport (f : Eucl (((w.1+1)+(v.1+1))*4) → ℂ) ⊆ U →
          canonicalAbsoluteDistribution F _ f = ∫ z, g z*f z := by
  have h₀ (w v : PointWord) :
      strictChronological ((canonicalAbsoluteCoords _).symm
        (canonicalAbsoluteCoords _ (gluedPoint w.config v.config))) := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact gluedPoint_chronological w.2.property v.2.property
  choose U g hU hX hG hAnal hEval using
    (fun w v : PointWord => canonical_OS_analytic_germ h
      (show 0 < (w.1+1)+(v.1+1) from by omega)
      (canonicalAbsoluteCoords _ (gluedPoint w.config v.config)) (h₀ w v))
  let K (w v : PointWord) := g w v (canonicalAbsoluteCoords _ (gluedPoint w.config v.config))
  have hGerm (w v : PointWord) : ∃ (A : Set (Flat ((w.1+1)+(v.1+1))))
      (b : Flat ((w.1+1)+(v.1+1)) → ℂ), IsOpen A ∧ cutCenter w v ∈ A ∧
      Continuous b ∧ b (cutCenter w v) = K w v ∧
      ∀ f : 𝓢(Flat ((w.1+1)+(v.1+1)),ℂ), tsupport (f : Flat ((w.1+1)+(v.1+1)) → ℂ) ⊆ A →
        flatSchwinger F _ f = ∫ z, b z * f z := by
    let n := (w.1+1)+(v.1+1)
    let E : Flat n ≃ₗᵢ[ℝ] Eucl (n*4) := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv
    let b : Flat n → ℂ := g w v ∘ E
    refine ⟨E ⁻¹' U w v,b,(hU w v).preimage E.continuous,hX w v,
      (hG w v).comp E.continuous,rfl,fun f hf => ?_⟩
    let φ := coordinatePull E.symm.toContinuousLinearEquiv 0 f
    have hφ (y : Eucl (n*4)) : φ y = f (E.symm y) := by
      simp only [φ,coordinatePull_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,add_zero]
    have hS : tsupport (φ : Eucl (n*4) → ℂ) ⊆ U w v := by
      rw [coordinatePull_tsupport]
      intro y hy
      have hy' : E.symm y ∈ tsupport (f : Flat n → ℂ) := by
        simpa only [mem_preimage,LinearIsometryEquiv.coe_toContinuousLinearEquiv,add_zero] using hy
      have he := hf hy'
      change E (E.symm y) ∈ U w v at he
      rwa [LinearIsometryEquiv.apply_symm_apply] at he
    have he : canonicalAbsoluteDistribution F n φ = flatSchwinger F n f := by
      change F n _ (coordinatePull (canonicalAbsoluteCoords n) 0 φ) =
        F n _ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat n) f)
      congr 1
      ext y
      rw [coordinatePull_apply,add_zero,hφ,SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
      change f (E.symm (E (flat n y))) = f (flat n y)
      rw [LinearIsometryEquiv.symm_apply_apply]
    rw [← he,hEval w v φ hS]
    refine ((E.measurePreserving.integral_comp E.toHomeomorph.measurableEmbedding
      (fun y => g w v y * φ y)).symm).trans ?_
    congr 1
    funext z
    rw [hφ,LinearIsometryEquiv.symm_apply_apply]
    rfl
  obtain ⟨V,hV,hMask,hCov⟩ := realize_advance_covariant_point_states h.reflectedTimeData K hGerm
  exact ⟨K,V,hV,hCov,hMask,fun w v => ⟨U w v,g w v,hU w v,hX w v,hG w v,hAnal w v,rfl,hEval w v⟩⟩


#print axioms corrected_OS_advance_covariant_real_point_states
end OSWPointGramGeometry

noncomputable section
namespace OSWAbsoluteNormalization
open Set Filter MeasureTheory
open scoped Topology SchwartzMap BigOperators InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointGramGeometry

/-- The relative variables are the actual glued reflected packet, with
only a reindexing by equality of the number of slots. -/
def reflectedPacketRelativeSlots (w v : PointWord) : Tuples ((w.1+v.1+1)+1) :=
  fun i => gluedPoint w.config v.config (Fin.cast (by omega) i)

private theorem correctedPhysicalDensity_reindex_arity {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {n m : ℕ} (eq : n=m) (hn : 0<n) (hm : 0<m) (X : Tuples m) :
    correctedPhysicalDensity h hn (fun i => X (Fin.cast eq i)) = correctedPhysicalDensity h hm X := by
  subst m
  rfl

/-- The native sharp Hilbert states use precisely the real Schwinger
density entering (4.4), (4.5), and the common-regulator starting bound.
There is no independent choice of point evaluation in their Gram. -/
theorem corrected_OS_same_Hilbert_real_gram_auto {F : ScalarFamily} (h : CorrectedScalarOSAxioms F) :
    ∃ V : PointWord → FormDomain.PhysicalHilbert (schwingerForm F h.reflected),
      (∀ w t, intrinsicT h.reflectedTimeData t (V w) = V (w.advance t)) ∧
      (∀ w, Tendsto (maskVector h.reflectedTimeData (PointMasks.const w.config w.2.property)) atTop (𝓝 (V w))) ∧
      ∀ w v,
        inner ℂ (V w) (V v) =
          actualRealSchwinger h (relativeTimes (reflectedPacketRelativeSlots w v))
            (spaceGaps (reflectedPacketRelativeSlots w v)) := by
  obtain ⟨K,V,hVK,hCov,hMask,hL⟩ := corrected_OS_advance_covariant_real_point_states h
  refine ⟨V,hCov,hMask,fun w v => ?_⟩
  let X := gluedPoint w.config v.config
  let n := (w.1+1)+(v.1+1)
  let k := w.1+v.1+1
  have hn : 0<n := by dsimp [n]; omega
  have hx : StrictMono (fun i => X i 0) := gluedPoint_chronological w.2.property v.2.property
  have hc := (canonical_mem_chronological X).2 hx
  obtain ⟨U,g,hU,hX,hg,_,he,hRep⟩ := hL w v
  have hEq : correctedPhysicalDensity h hn X = g (canonicalAbsoluteCoords n X) :=
    correctedPhysicalDensity_eq_germ h hn hU hg hRep ⟨hX,hc⟩
  calc
    _ = K w v := hVK _ _
    _ = g (canonicalAbsoluteCoords n X) := he.symm
    _ = correctedPhysicalDensity h hn X := hEq.symm
    _ = correctedPhysicalDensity h (Nat.succ_pos k) (reflectedPacketRelativeSlots w v) :=
      (correctedPhysicalDensity_reindex_arity h (by dsimp [n,k]; omega) (Nat.succ_pos k) hn X).symm
    _ = _ := physicalDensity_eq_real_schwinger _ _

#print axioms corrected_OS_same_Hilbert_real_gram_auto
end OSWAbsoluteNormalization


noncomputable section
open Set Filter MeasureTheory
open scoped Topology SchwartzMap BigOperators InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointGramGeometry OSWRealRelativePacket
namespace OSWAbsoluteNormalization

private theorem normalizedCutSlots_arity (m n : ℕ) :
    (m+(n+1))+1=(m+1)+(n+1) := by omega

def normalizedCutSlots {m n : ℕ} (L : Tuples (m+1)) (R : Tuples (n+1)) :
    Tuples ((m+(n+1))+1) :=
  fun i => gluedPoint L R (Fin.cast (normalizedCutSlots_arity m n) i)

private theorem gluedPoint_left_eval {m n : ℕ} (x : Tuples m) (y : Tuples n) (i : Fin m) :
    gluedPoint x y (Fin.castAdd n i)=timeFlip (x i.rev) := by
  change Fin.append (fun k => timeFlip ((flat m).symm (flat m x) k.rev))
    ((flat n).symm (flat n y)) (Fin.castAdd n i) = _
  rw [Fin.append_left,ContinuousLinearEquiv.symm_apply_apply]

private theorem gluedPoint_right_eval {m n : ℕ} (x : Tuples m) (y : Tuples n) (i : Fin n) :
    gluedPoint x y (Fin.natAdd m i)=y i := by
  change Fin.append (fun k => timeFlip ((flat m).symm (flat m x) k.rev))
    ((flat n).symm (flat n y)) (Fin.natAdd m i) = _
  rw [Fin.append_right,ContinuousLinearEquiv.symm_apply_apply]

private theorem reverse_succ_at_left {m : ℕ} (j : Fin m) : j.succ.rev=j.rev.castSucc := by
  apply Fin.ext
  simp only [Fin.val_rev,Fin.val_succ,Fin.val_castSucc]
  omega

private theorem reverse_castSucc_at_left {m : ℕ} (j : Fin m) : j.castSucc.rev=j.rev.succ := by
  apply Fin.ext
  have := j.isLt
  simp only [Fin.val_rev,Fin.val_succ,Fin.val_castSucc]
  omega

private theorem negativeMirror_increment (t : ℝ) (p : SpatialGap) :
    -timeFlip (spacetimeIncrement t p)=spacetimeIncrement t (-p) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [timeFlip_apply,spacetimeIncrement]
  · simp [timeFlip_apply,spacetimeIncrement]

private theorem betweenAnchors_increment (a b : ℝ) (p q : SpatialGap) :
    spacetimeIncrement b q-timeFlip (spacetimeIncrement a p) = spacetimeIncrement (a+b) (q-p) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [timeFlip_apply,spacetimeIncrement,add_comm]
  · simp [timeFlip_apply,spacetimeIncrement]

/-- All consecutive gaps of a genuinely reflected and glued pair of
positive packets: time gaps on the left reverse in order, spatial
gaps there also change sign, and the exact central gap joins the
two first anchors. The formula includes empty internal blocks. -/
theorem real_normalized_cut_all_increments {m n : ℕ}
    (a b : ℝ) (p q : SpatialGap)
    (tL : Fin m→ℝ) (xL : Fin m→SpatialGap) (tR : Fin n→ℝ) (xR : Fin n→SpatialGap) :
    let L := OSWRealRelativePacket.accumulate (spacetimeIncrement a p) tL xL
    let R := OSWRealRelativePacket.accumulate (spacetimeIncrement b q) tR xR
    let X := normalizedCutSlots L R
    (fun j : Fin (m+(n+1)) => X j.succ-X j.castSucc) =
      Fin.append (fun i : Fin m => spacetimeIncrement (tL i.rev) (-xL i.rev))
        (Fin.cons (spacetimeIncrement (a+b) (q-p)) (fun j : Fin n => spacetimeIncrement (tR j) (xR j))) := by
  dsimp only
  let L := OSWRealRelativePacket.accumulate (spacetimeIncrement a p) tL xL
  let R := OSWRealRelativePacket.accumulate (spacetimeIncrement b q) tR xR
  change (fun j : Fin (m+(n+1)) => normalizedCutSlots L R j.succ-normalizedCutSlots L R j.castSucc) = _
  funext j
  let h := normalizedCutSlots_arity m n
  change gluedPoint L R (Fin.cast h j.succ)-gluedPoint L R (Fin.cast h j.castSucc) = _
  refine Fin.addCases (fun i : Fin m => ?_) (fun i : Fin (n+1) => ?_) j
  · have e₀ : Fin.cast h (Fin.castAdd (n+1) i).castSucc = Fin.castAdd (n+1) i.castSucc := Fin.ext rfl
    have e₁ : Fin.cast h (Fin.castAdd (n+1) i).succ = Fin.castAdd (n+1) i.succ := Fin.ext rfl
    rw [e₀,e₁,gluedPoint_left_eval,gluedPoint_left_eval,Fin.append_left,
      reverse_succ_at_left,reverse_castSucc_at_left]
    calc
      _ = -timeFlip (L i.rev.succ-L i.rev.castSucc) := by rw [map_sub,neg_sub]
      _ = _ := by rw [accumulate_adjacent (spacetimeIncrement a p) tL xL,negativeMirror_increment]
  · refine Fin.cases ?_ (fun i : Fin n => ?_) i
    · have e₀ : Fin.cast h (Fin.natAdd m (0:Fin (n+1))).castSucc = Fin.castAdd (n+1) (Fin.last m) := by
        apply Fin.ext
        change m+0=m
        omega
      have e₁ : Fin.cast h (Fin.natAdd m (0:Fin (n+1))).succ = Fin.natAdd (m+1) (0:Fin (n+1)) := by
        apply Fin.ext
        change m+0+1=m+1+0
        omega
      have hP : L 0=spacetimeIncrement a p := by simp [L,OSWRealRelativePacket.accumulate,prefixSum_zero]
      have hQ : R 0=spacetimeIncrement b q := by simp [R,OSWRealRelativePacket.accumulate,prefixSum_zero]
      rw [e₀,e₁,gluedPoint_right_eval,gluedPoint_left_eval,Fin.append_right,Fin.cons_zero,Fin.rev_last,hP,hQ]
      exact betweenAnchors_increment a b p q
    · have e₀ : Fin.cast h (Fin.natAdd m i.succ).castSucc = Fin.natAdd (m+1) i.castSucc := by
        apply Fin.ext
        change m+(i.val+1)=m+1+i.val
        omega
      have e₁ : Fin.cast h (Fin.natAdd m i.succ).succ = Fin.natAdd (m+1) i.succ := by
        apply Fin.ext
        change m+(i.val+1)+1=m+1+(i.val+1)
        omega
      rw [e₀,e₁,gluedPoint_right_eval,gluedPoint_right_eval,Fin.append_right,Fin.cons_succ]
      exact accumulate_adjacent (spacetimeIncrement b q) tR xR i

/-- Exact cutoff-word parametrization needed to compare the actual
real scalar seed to the Gram on every physical cut. -/
theorem real_normalized_cut_time_space {m n : ℕ} (a b : ℝ) (p q : SpatialGap)
    (tL : Fin m→ℝ) (xL : Fin m→SpatialGap) (tR : Fin n→ℝ) (xR : Fin n→SpatialGap) :
    let X := normalizedCutSlots (OSWRealRelativePacket.accumulate (spacetimeIncrement a p) tL xL)
      (OSWRealRelativePacket.accumulate (spacetimeIncrement b q) tR xR)
    relativeTimes X = Fin.append (fun i : Fin m => tL i.rev) (Fin.cons (a+b) tR) ∧
    spaceGaps X = Fin.append (fun i : Fin m => -xL i.rev) (Fin.cons (q-p) xR) := by
  dsimp only
  have h := real_normalized_cut_all_increments a b p q tL xL tR xR
  dsimp only at h
  constructor
  · funext j
    refine Fin.addCases (fun i : Fin m => ?_) (fun i : Fin (n+1) => ?_) j
    · simpa [relativeTimes,Fin.append_left,spacetimeIncrement] using
        congrArg (fun v : Euclidean4 => v 0) (congrFun h (Fin.castAdd (n+1) i))
    · refine Fin.cases ?_ (fun i : Fin n => ?_) i
      · simpa [relativeTimes,Fin.append_right,Fin.cons_zero,spacetimeIncrement] using
          congrArg (fun v : Euclidean4 => v 0) (congrFun h (Fin.natAdd m (0 : Fin (n+1))))
      · simpa [relativeTimes,Fin.append_right,Fin.cons_succ,spacetimeIncrement] using
          congrArg (fun v : Euclidean4 => v 0) (congrFun h (Fin.natAdd m i.succ))
  · funext j
    ext s
    refine Fin.addCases (fun i : Fin m => ?_) (fun i : Fin (n+1) => ?_) j
    · simpa [spaceGaps,Fin.append_left,spacetimeIncrement] using
        congrArg (fun v : Euclidean4 => v s.succ) (congrFun h (Fin.castAdd (n+1) i))
    · refine Fin.cases ?_ (fun i : Fin n => ?_) i
      · simpa [spaceGaps,Fin.append_right,Fin.cons_zero,spacetimeIncrement] using
          congrArg (fun v : Euclidean4 => v s.succ) (congrFun h (Fin.natAdd m (0 : Fin (n+1))))
      · simpa [spaceGaps,Fin.append_right,Fin.cons_succ,spacetimeIncrement] using
          congrArg (fun v : Euclidean4 => v s.succ) (congrFun h (Fin.natAdd m i.succ))

#print axioms real_normalized_cut_time_space
def positiveRelativePointWord {k : ℕ} (a : ℝ) (p : SpatialGap)
    (t : Fin k→ℝ) (x : Fin k→SpatialGap) (ha : 0<a) (ht : ∀ i,0<t i) : PointWord :=
  ⟨k,⟨OSWRealRelativePacket.accumulate (spacetimeIncrement a p) t x,
    accumulate_positive (spacetimeIncrement a p) t x ha ht⟩⟩

end OSWAbsoluteNormalization

namespace OSWAbsoluteNormalization

open scoped NNReal

private theorem positiveRelativePointWord_advance {k : ℕ} (a : ℝ≥0) (s : ℝ≥0)
    (p : SpatialGap) (t : Fin k→ℝ) (x : Fin k→SpatialGap)
    (ha : 0<a) (ht : ∀ i,0<t i) :
    have hb : 0<a+s := lt_of_lt_of_le ha (self_le_add_right _ _)
    (positiveRelativePointWord a p t x ha ht).advance s =
      positiveRelativePointWord (a+s : ℝ≥0) p t x hb ht := by
  dsimp only
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  funext j
  change OSWRealRelativePacket.accumulate (spacetimeIncrement a p) t x j + timeVector s =
    OSWRealRelativePacket.accumulate (spacetimeIncrement (a+s:ℝ≥0) p) t x j
  have hShift : spacetimeIncrement (a+s : ℝ≥0) p = spacetimeIncrement a p+timeVector s := by
    ext i
    refine Fin.cases ?_ (fun l => ?_) i
    · simp [spacetimeIncrement,timeVector]
    · simp [spacetimeIncrement,timeVector]
  rw [hShift]
  simp only [OSWRealRelativePacket.accumulate]
  abel

/-- The very same actual V has the full mixed relative kernel and
the time-advance identity required by the complex state construction. -/
theorem corrected_OS_native_advance_and_relative_gram {F : ScalarFamily} (h : CorrectedScalarOSAxioms F) :
    ∃ V : PointWord → FormDomain.PhysicalHilbert (schwingerForm F h.reflected),
      (∀ w t,intrinsicT h.reflectedTimeData t (V w)=V (w.advance t)) ∧
      (∀ w, Tendsto (maskVector h.reflectedTimeData (PointMasks.const w.config w.2.property)) atTop (𝓝 (V w))) ∧
      (∀ {k : ℕ} (a s : ℝ≥0) (p : SpatialGap)
        (t : Fin k→ℝ) (x : Fin k→SpatialGap)
        (ha : 0<a) (ht : ∀ i,0<t i),
        have hb : 0<a+s := lt_of_lt_of_le ha (self_le_add_right _ _)
        V (positiveRelativePointWord (a+s:ℝ≥0) p t x hb ht) =
          intrinsicT h.reflectedTimeData s (V (positiveRelativePointWord a p t x ha ht))) ∧
      ∀ {m n : ℕ} (a b : ℝ) (p q : SpatialGap)
        (tL : Fin m→ℝ) (xL : Fin m→SpatialGap) (tR : Fin n→ℝ) (xR : Fin n→SpatialGap)
        (ha : 0<a) (hb : 0<b) (hL : ∀ i,0<tL i) (hR : ∀ i,0<tR i),
        inner ℂ (V (positiveRelativePointWord a p tL xL ha hL))
          (V (positiveRelativePointWord b q tR xR hb hR)) =
          actualRealSchwinger h (Fin.append (fun i : Fin m => tL i.rev) (Fin.cons (a+b) tR))
            (Fin.append (fun i : Fin m => -xL i.rev) (Fin.cons (q-p) xR)) := by
  obtain ⟨V,hCov,hMask,hV⟩ := corrected_OS_same_Hilbert_real_gram_auto h
  refine ⟨V,hCov,hMask,?_,?_⟩
  · intro k a s p t x ha ht
    dsimp only
    rw [hCov,positiveRelativePointWord_advance a s p t x ha ht]
  · intro m n a b p q tL xL tR xR ha hb hL hR
    let w := positiveRelativePointWord a p tL xL ha hL
    let v := positiveRelativePointWord b q tR xR hb hR
    let X := normalizedCutSlots (OSWRealRelativePacket.accumulate (spacetimeIncrement a p) tL xL)
      (OSWRealRelativePacket.accumulate (spacetimeIncrement b q) tR xR)
    have he : reflectedPacketRelativeSlots w v = X := rfl
    obtain ⟨ht,hx⟩ := real_normalized_cut_time_space a b p q tL xL tR xR
    change inner ℂ (V w) (V v)=_
    change relativeTimes X = _ at ht
    change spaceGaps X = _ at hx
    rw [hV w v,he]
    exact congrArg₂ (actualRealSchwinger h) ht hx

#print axioms corrected_OS_native_advance_and_relative_gram
end OSWAbsoluteNormalization

noncomputable section
open Set Filter MeasureTheory
open scoped Topology SchwartzMap NNReal InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open OSWPointGramGeometry OSWRealRelativePacket
namespace OSWAbsoluteNormalization

private theorem spacetimeIncrement_joint_continuous :
    Continuous (fun u : ℝ×SpatialGap => spacetimeIncrement u.1 u.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact continuous_fst
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_snd

private theorem accumulate_zero_joint_continuous (k : ℕ) :
    Continuous (fun u : (Fin k→ℝ)×(Fin k→SpatialGap) => OSWRealRelativePacket.accumulate 0 u.1 u.2) := by
  apply continuous_pi
  intro j
  unfold OSWRealRelativePacket.accumulate prefixSum
  simp only [zero_add]
  apply continuous_finset_sum
  intro i _
  have h : Continuous (fun u : (Fin k→ℝ)×(Fin k→SpatialGap) => (u.1 i,u.2 i)) :=
    ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
  exact spacetimeIncrement_joint_continuous.comp h

def strictRelativeTimes (k : ℕ) : Set (Fin k→ℝ) := {t | ∀ i,0<t i}

theorem strictRelativeTimes_open (k : ℕ) : IsOpen (strictRelativeTimes k) := by
  rw [show strictRelativeTimes k=⋂ i : Fin k,{t : Fin k→ℝ | 0<t i} by ext t; simp [strictRelativeTimes] ]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

/-- Continuity of the original real relative density in all
physical time and spatial variables, from the same canonical
representative used in the exact unseparated real tests. -/
theorem corrected_OS_continuous_relative_seed {F : ScalarFamily} (h : CorrectedScalarOSAxioms F) (k : ℕ) :
    ContinuousOn (fun w : (Fin k→ℝ)×(Fin k→SpatialGap) => actualRealSchwinger h w.1 w.2)
      (strictRelativeTimes k ×ˢ (univ : Set (Fin k→SpatialGap))) := by
  let Q (w : (Fin k→ℝ)×(Fin k→SpatialGap)) := OSWRealRelativePacket.accumulate 0 w.1 w.2
  have hQ : Continuous Q := accumulate_zero_joint_continuous k
  have hd (w : (Fin k→ℝ)×(Fin k→SpatialGap)) :
      correctedPhysicalDensity h (Nat.succ_pos k) (Q w)=actualRealSchwinger h w.1 w.2 := by
    rw [physicalDensity_eq_real_schwinger]
    obtain ⟨ht,hs⟩ := accumulate_original_gaps 0 w.1 w.2
    rw [show spaceGaps (Q w)=w.2 from hs]
    congr 1
    funext i
    have e := congrArg (fun z : Fin k→ℂ => (z i).re) ht
    simpa only [timeGaps,relativeTimes,Complex.ofReal_re,Q] using e
  intro w hw
  have hq : StrictMono (fun j => Q w j 0) := accumulate_strict 0 w.1 w.2 hw.1
  have hC : ContinuousAt (correctedPhysicalDensity h (Nat.succ_pos k)) (Q w) :=
    (correctedPhysicalDensity_analytic h _ _ hq).continuousAt
  exact ((hC.comp hQ.continuousAt).congr (Eventually.of_forall fun z => hd z)).continuousWithinAt

abbrev PacketSpace (m : ℕ) := SpatialGap×(Fin m→SpatialGap)

def realSharpPacket {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (V : PointWord→FormDomain.PhysicalHilbert (schwingerForm F h.reflected))
    {m : ℕ} (a : ℝ≥0) (p : PacketSpace m) (t : Fin m→ℝ) :
    FormDomain.PhysicalHilbert (schwingerForm F h.reflected) := by
  classical
  exact if ha : 0<a then
    if ht : ∀ i,0<t i then V (positiveRelativePointWord a p.1 t p.2 ha ht) else 0 else 0

/-- Joint strong continuity of the actual sharp real positive
packets. In particular the open time axis through the central gap
can be extracted using a fixed earlier anchor without postulating
norm-continuous point fields or a separate Hilbert space. -/
theorem realSharpPacket_joint_continuous {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (V : PointWord→FormDomain.PhysicalHilbert (schwingerForm F h.reflected))
    {m : ℕ} (a : ℝ≥0) (ha : 0<a)
    (hGram : ∀ p q : PacketSpace m, ∀ t u : Fin m→ℝ,
      (∀ j,0<t j) → (∀ j,0<u j) → inner ℂ (realSharpPacket h V a p t) (realSharpPacket h V a q u) =
        actualRealSchwinger h (Fin.append (fun i : Fin m => t i.rev) (Fin.cons (2*(a:ℝ)) u))
          (Fin.append (fun i : Fin m => -p.2 i.rev) (Fin.cons (q.1-p.1) q.2))) :
    ContinuousOn (fun w : (PacketSpace m)×(Fin m→ℝ) => realSharpPacket h V a w.1 w.2)
      ((univ : Set (PacketSpace m))×ˢ strictRelativeTimes m) := by
  let H := FormDomain.PhysicalHilbert (schwingerForm F h.reflected)
  let P := PacketSpace m × (Fin m→ℝ)
  let S : Set P := univ ×ˢ strictRelativeTimes m
  let I (w : P×P) : (Fin (m+(m+1))→ℝ)×(Fin (m+(m+1))→SpatialGap) :=
    (Fin.append (fun i : Fin m => w.1.2 i.rev) (Fin.cons (2*(a:ℝ)) w.2.2),
      Fin.append (fun i : Fin m => -w.1.1.2 i.rev) (Fin.cons (w.2.1.1-w.1.1.1) w.2.1.2))
  have hIc : Continuous I := by
    unfold I
    apply Continuous.prodMk
    · apply continuous_pi
      intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [show (fun w : P×P => Fin.append (fun i : Fin m => w.1.2 i.rev) (Fin.cons (2*(a:ℝ)) w.2.2)
                    (Fin.castAdd (m+1) i))=fun w => w.1.2 i.rev by funext w; exact Fin.append_left _ _ _]
        exact (continuous_apply i.rev).comp (continuous_snd.comp continuous_fst)
      · refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.append_right,Fin.cons_zero] using
            (continuous_const : Continuous (fun _ : P×P => (2*(a:ℝ))))
        · rw [show (fun w : P×P => Fin.append (fun i : Fin m => w.1.2 i.rev) (Fin.cons (2*(a:ℝ)) w.2.2)
                      (Fin.natAdd m j.succ))=fun w => w.2.2 j by
              funext w; rw [Fin.append_right,Fin.cons_succ] ]
          exact (continuous_apply j).comp (continuous_snd.comp continuous_snd)
    · apply continuous_pi
      intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [show (fun w : P×P => Fin.append (fun i : Fin m => -w.1.1.2 i.rev)
                    (Fin.cons (w.2.1.1-w.1.1.1) w.2.1.2) (Fin.castAdd (m+1) i)) =
                    fun w => -w.1.1.2 i.rev by funext w; exact Fin.append_left _ _ _]
        exact ((continuous_apply i.rev).comp (continuous_snd.comp
          (continuous_fst.comp continuous_fst))).neg
      · refine Fin.cases ?_ (fun j => ?_) i
        · have hc : Continuous (fun w : P×P => w.2.1.1-w.1.1.1) :=
            (continuous_fst.comp (continuous_fst.comp continuous_snd)).sub
              (continuous_fst.comp (continuous_fst.comp continuous_fst))
          simpa only [Fin.append_right,Fin.cons_zero] using hc
        · rw [show (fun w : P×P => Fin.append (fun i : Fin m => -w.1.1.2 i.rev)
                      (Fin.cons (w.2.1.1-w.1.1.1) w.2.1.2) (Fin.natAdd m j.succ)) =
                      fun w => w.2.1.2 j by funext w; rw [Fin.append_right,Fin.cons_succ] ]
          exact (continuous_apply j).comp (continuous_snd.comp (continuous_fst.comp continuous_snd))
  have hIm : MapsTo I (S×ˢ S) (strictRelativeTimes (m+(m+1)) ×ˢ univ) := by
    intro u hu
    refine ⟨?_,mem_univ _⟩
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [I,Fin.append_left] using hu.1.2 j.rev
    · refine Fin.cases ?_ (fun l => ?_) j
      · simpa only [I,Fin.append_right,Fin.cons_zero] using mul_pos zero_lt_two (show (0:ℝ)<a from ha)
      · simpa only [I,Fin.append_right,Fin.cons_succ] using hu.2.2 l
  let K (w : P×P) := actualRealSchwinger h (I w).1 (I w).2
  have hK : ContinuousOn K (S×ˢ S) :=
    (corrected_OS_continuous_relative_seed h _).comp hIc.continuousOn hIm
  intro x hx
  let l : Filter P := 𝓝[S] x
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hx)
  have hKT : Tendsto K (l×ˢ l) (𝓝 (K (x,x))) := by
    rw [←nhdsWithin_prod_eq]
    exact hK _ ⟨hx,hx⟩
  let v (w : P) := realSharpPacket h V a w.1 w.2
  have hEq : K =ᶠ[l ×ˢ l] (fun w => inner ℂ (v w.1) (v w.2)) := by
    filter_upwards [tendsto_fst.eventually_mem (self_mem_nhdsWithin : S ∈ l),
      tendsto_snd.eventually_mem (self_mem_nhdsWithin : S ∈ l)] with w wp wq
    exact (hGram w.1.1 w.2.1 w.1.2 w.2.2 wp.2 wq.2).symm
  obtain ⟨y,hy⟩ := OSWBoundaryGramProbe.has_norm_limit_of_double_gram v (K (x,x)) (hKT.congr' hEq)
  have hY : Tendsto v (pure x) (𝓝 y) := hy.mono_left (pure_le_nhdsWithin hx)
  have hX : Tendsto v (pure x) (𝓝 (v x)) := by
    change Filter.map v (pure x) ≤ _
    rw [Filter.map_pure]
    exact (show (pure : H→Filter H) ≤ 𝓝 from pure_le_nhds) (v x)
  change Tendsto v l (𝓝 (v x))
  rw [←tendsto_nhds_unique hY hX]
  exact hy

#print axioms corrected_OS_continuous_relative_seed
#print axioms realSharpPacket_joint_continuous
end OSWAbsoluteNormalization
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap BigOperators InnerProductSpace NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open OSWRotatedCut OSWAbsoluteNormalization OSWForwardAtlas
namespace OSWPointGramGeometry

private theorem scalarFamily_reindex {m n : ℕ} (F : ScalarFamily) (e : m=n)
    (f : Test n) (g : Test m)
    (h : ∀ x,g x=f (fun i => x (Fin.cast e.symm i))) :
    F m (fun _ => PUnit.unit) g=F n (fun _ => PUnit.unit) f := by
  subst n
  congr 1
  ext x
  simpa only [Fin.cast_eq_self] using h x

private theorem intrinsicVacuum_maskVector {F : ScalarFamily} (h : ReflectedOSTimeData F)
    {n : ℕ} {x : Tuples n} (A : PointMasks x) (j : ℕ) :
    inner ℂ (intrinsicVacuum h) (maskVector h A j)=F n (fun _ => PUnit.unit) (A.test j) := by
  let v := vacuumWord PUnit
  have hV : PositiveOrdered (vacuumTest : Test 0) := v.future
  have hv : makeWord vacuumTest hV=v := by
    have hE : (fun _ : Fin 0 => (PUnit.unit : PUnit.{1}))=(Fin.elim0 : Fin 0→PUnit.{1}) :=
      funext fun i => Fin.elim0 i
    simp only [makeWord,v,vacuumWord,hE]
  have e := quantize_word_pair h vacuumTest (A.test j) hV (A.forward j)
  change inner ℂ (FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial (makeWord vacuumTest hV)))
    (maskVector h A j)=_ at e
  rw [hv] at e
  refine e.trans ?_
  apply scalarFamily_reindex F (Nat.zero_add n)
  intro y
  rw [reflectedTestPair_apply,vacuumTest_apply,star_one,one_mul]
  congr 1
  funext i
  congr 1
  apply Fin.ext
  simp

/-- The one-sided normalized compact masks give the actual
continuous value, with no spectator or artificial vacuum insertion
in the function being approximated. -/
private theorem one_mask_tendsto {d : ℕ} (x : Eucl d) (g : Eucl d→ℂ) (hg : Continuous g)
    (a : ℕ→𝓢(Eucl d,ℂ)) (r : ℕ→ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hs : ∀ j,tsupport (a j : Eucl d→ℂ)⊆Metric.closedBall x (r j))
    (hreal : ∀ j y, a j y=(((a j y).re:ℝ):ℂ))
    (hpos : ∀ j y,0≤(a j y).re) (hMass : ∀ j,∫ y,(a j y).re=1) :
    Tendsto (fun j => ∫ y,g y*a j y) atTop (𝓝 (g x)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,hBall⟩ := Metric.continuousAt_iff.1 hg.continuousAt (ε/2) (by positivity)
  filter_upwards [hr.eventually (gt_mem_nhds hδ)] with j hj
  have hSup : HasCompactSupport (a j : Eucl d→ℂ) :=
    (isCompact_closedBall x (r j)).of_isClosed_subset isClosed_closure (hs j)
  have hG' : HasCompactSupport (fun y => g y*a j y) :=
    hSup.mul_left
  have hGI : Integrable (fun y => g y*a j y) :=
    (hg.mul (a j).continuous).integrable_of_hasCompactSupport hG'
  have haI : Integrable (a j : Eucl d→ℂ) := (a j).integrable
  have hA : (∫ y,a j y)=1 := by
    calc
      _ = ∫ y,((a j y).re:ℂ) := integral_congr_ae (Eventually.of_forall (hreal j))
      _ = ((∫ y,(a j y).re:ℝ):ℂ) :=
        integral_complex_ofReal (f:=fun y : Eucl d => (a j y).re)
      _ = _ := by rw [hMass,Complex.ofReal_one]
  have hn (y) : ‖a j y‖=(a j y).re := by
    rw [show ‖a j y‖=‖((a j y).re:ℂ)‖ from congrArg norm (hreal j y),Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (hpos j y)]
  have hDiffI : Integrable (fun y => (g y-g x)*a j y) := by
    convert hGI.sub (haI.const_mul (g x)) using 1
    funext y
    simp only [Pi.sub_apply,sub_mul]
  have hEq : (∫ y,(g y-g x)*a j y)=(∫ y,g y*a j y)-g x := by
    simp only [sub_mul]
    rw [integral_sub hGI (haI.const_mul _),integral_const_mul,hA,mul_one]
  rw [dist_eq_norm,←hEq]
  refine lt_of_le_of_lt ((norm_integral_le_integral_norm _).trans ?_) (by linarith : ε/2<ε)
  calc
    (∫ y,‖(g y-g x)*a j y‖) ≤ ∫ y,(ε/2)*‖a j y‖ := by
      apply integral_mono hDiffI.norm (haI.norm.const_mul _)
      intro y
      change ‖(g y-g x)*a j y‖≤(ε/2)*‖a j y‖
      by_cases hy : a j y=0
      · simp [hy]
      · have hIn : y∈Metric.closedBall x (r j) := hs j (subset_closure hy)
        have hd : dist y x<δ := (Metric.mem_closedBall.mp hIn).trans_lt hj
        have hgd : ‖g y-g x‖≤ε/2 := by simpa only [dist_eq_norm] using (hBall hd).le
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hgd (norm_nonneg _)
    _ = ε/2 := by simp_rw [hn]; rw [integral_const_mul,hMass,mul_one]

set_option backward.isDefEq.respectTransparency false in
private theorem actual_mask_vacuum_tendsto {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (w : PointWord) (A : PointMasks w.config) :
    Tendsto (fun j => inner ℂ (intrinsicVacuum h.reflectedTimeData) (maskVector h.reflectedTimeData A j))
      atTop (𝓝 (actualRealSchwinger h (relativeTimes w.config) (spaceGaps w.config))) := by
  let n := w.1+1
  let x := canonicalAbsoluteCoords n w.config
  let E : Flat n ≃ₗᵢ[ℝ] Eucl (n*4) := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv
  let a (j : ℕ) := coordinatePull (canonicalAbsoluteCoords n).symm 0 (A.test j)
  have ha (j : ℕ) (y : Eucl (n*4)) : a j y=A.test j ((flat n).symm (E.symm y)) := by
    change coordinatePull (canonicalAbsoluteCoords n).symm 0 (A.test j) y=_
    rw [coordinatePull_apply,add_zero]
    rfl
  have hS (j : ℕ) : tsupport (a j : Eucl (n*4)→ℂ)⊆Metric.closedBall x (A.radius j) := by
    change tsupport (coordinatePull (canonicalAbsoluteCoords n).symm 0 (A.test j) : Eucl (n*4)→ℂ)⊆_
    rw [coordinatePull_tsupport]
    intro y hy
    have hs' : tsupport (fun z : Flat n => A.test j ((flat n).symm z))=
        (flat n).symm ⁻¹' tsupport (A.test j : Tuples n→ℂ) := by
      have e : (coordinatePull (flat n).symm (0:Tuples n) (A.test j) : Flat n→ℂ) =
          (fun z : Flat n => A.test j ((flat n).symm z)) := by
        funext z
        rw [coordinatePull_apply,add_zero]
      rw [←e,coordinatePull_tsupport]
      simp only [add_zero]
      rfl
    have hy' : E.symm y∈tsupport (fun z : Flat n => A.test j ((flat n).symm z)) := by
      rw [hs']
      have e : (canonicalAbsoluteCoords n).symm y=(flat n).symm (E.symm y) := rfl
      simpa only [mem_preimage,add_zero,e] using hy
    have hB := A.support j hy'
    rw [Metric.mem_closedBall] at hB ⊢
    change dist y (E (flat n w.config))≤_
    rw [← E.symm.isometry.dist_eq,LinearIsometryEquiv.symm_apply_apply]
    exact hB
  have hReal (j : ℕ) (y : Eucl (n*4)) : a j y=(((a j y).re:ℝ):ℂ) := by
    rw [ha]
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im] using A.real j (E.symm y)
  have hPos (j : ℕ) (y : Eucl (n*4)) : 0≤(a j y).re := by rw [ha]; exact A.pos j (E.symm y)
  have hMass (j : ℕ) : (∫ y,(a j y).re)=1 := by
    calc
      (∫ y,(a j y).re) = ∫ y,(A.test j ((flat n).symm (E.symm y))).re :=
        integral_congr_ae (Eventually.of_forall fun y => congrArg Complex.re (ha j y))
      _ = ∫ z : Flat n,(A.test j ((flat n).symm z)).re :=
        E.symm.measurePreserving.integral_comp E.symm.toHomeomorph.measurableEmbedding
          (fun z : Flat n => (A.test j ((flat n).symm z)).re)
      _ = 1 := A.mass j
  have hx : strictChronological ((canonicalAbsoluteCoords n).symm x) := by
    unfold x
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact w.2.property.2
  obtain ⟨U,g,hU,hxU,hg,_,hr⟩ :=
    canonical_OS_analytic_germ h (Nat.succ_pos w.1) x hx
  have he : g x=actualRealSchwinger h (relativeTimes w.config) (spaceGaps w.config) := by
    rw [←physicalDensity_eq_real_schwinger h w.config]
    exact (correctedPhysicalDensity_eq_germ h (Nat.succ_pos w.1) hU hg hr ⟨hxU,hx⟩).symm
  have hlim := one_mask_tendsto x g hg a A.radius A.radiusTendsto hS hReal hPos hMass
  rw [he] at hlim
  apply hlim.congr'
  obtain ⟨δ,hδ,hδU⟩ := Metric.isOpen_iff.1 hU x hxU
  filter_upwards [A.radiusTendsto.eventually (gt_mem_nhds hδ)] with j hj
  have hAU : tsupport (a j : Eucl (n*4)→ℂ)⊆U :=
    (hS j).trans ((Metric.closedBall_subset_ball hj).trans hδU)
  rw [←hr _ hAU,intrinsicVacuum_maskVector]
  change F n (fun _ => PUnit.unit) (coordinatePull (canonicalAbsoluteCoords n) 0 (a j)) =
    F n (fun _ => PUnit.unit) (A.test j)
  apply congrArg (fun f : Test n => F n (fun _ => PUnit.unit) f)
  ext y
  rw [coordinatePull_apply,add_zero,ha]
  change A.test j ((flat n).symm (E.symm (E (flat n y))))=A.test j y
  rw [LinearIsometryEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

#print axioms intrinsicVacuum_maskVector
#print axioms actual_mask_vacuum_tendsto
end OSWPointGramGeometry
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap BigOperators InnerProductSpace NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open OSWRotatedCut OSWAbsoluteNormalization OSWForwardAtlas OSWRealRelativePacket
namespace OSWPointGramGeometry

/-- The same genuine real sharp vectors have the true one-sided
vacuum coefficient. The point-state construction supplies the
actual mask convergence used here, not an independent value. -/
theorem actual_realSharpPacket_vacuum {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (V : PointWord→Hilb h.reflectedTimeData)
    (hMask : ∀ w,Tendsto (maskVector h.reflectedTimeData (PointMasks.const w.config w.2.property)) atTop (𝓝 (V w)))
    {m : ℕ} {a : ℝ≥0} (ha : 0<a) (p : PacketSpace m) (t : Fin m→ℝ) (ht : ∀ i,0<t i) :
    inner ℂ (intrinsicVacuum h.reflectedTimeData) (realSharpPacket h V a p t)=actualRealSchwinger h t p.2 := by
  let w := positiveRelativePointWord (a:ℝ) p.1 t p.2 ha ht
  have hv : realSharpPacket h V a p t=V w := by
    simp only [realSharpPacket,dif_pos ha,dif_pos ht,w]
  have hw : inner ℂ (intrinsicVacuum h.reflectedTimeData) (V w)=
      actualRealSchwinger h (relativeTimes w.config) (spaceGaps w.config) :=
    tendsto_nhds_unique (tendsto_const_nhds.inner (hMask w))
      (actual_mask_vacuum_tendsto h w (PointMasks.const w.config w.2.property))
  obtain ⟨ht',hs'⟩ := accumulate_original_gaps (spacetimeIncrement (a:ℝ) p.1) t p.2
  change timeGaps w.config=(fun i => (t i : ℂ)) at ht'
  change spaceGaps w.config=p.2 at hs'
  have hTime : relativeTimes w.config=t := by
    funext i
    have e := congrArg (fun z : Fin m→ℂ => (z i).re) ht'
    simpa only [timeGaps,relativeTimes,Complex.ofReal_re] using e
  rw [hv,hw,hTime,hs']
  rfl

#print axioms actual_realSharpPacket_vacuum
end OSWPointGramGeometry

noncomputable section
namespace OSWAbsoluteNormalization
open Filter Set MeasureTheory
open scoped Topology SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

private theorem factorial_le_arity_power (n : ℕ) : n.factorial≤n^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.pow_succ]
    calc
      _ ≤ (n+1)*(n^n) := Nat.mul_le_mul_left _ ih
      _ ≤ (n+1)*((n+1)^n) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) _)
      _ = _ := by ring

def realStageNormalizer {k : ℕ} (a : Fin k→ℝ) (x : Fin k→SpatialGap) (ε : ℝ) : ℝ :=
  ((1+∑ i,a i)/(k:ℝ))*((k:ℝ)⁻¹+ε⁻¹)*(1+‖x‖)

/-- The original corrected OS real slice starts the stage estimate
after the physical common cutoff, using exactly the denominators of
OS II (6.21). No extra polynomial in the cutoff or arity is hidden. -/
theorem corrected_OS_real_stage_zero {F : ScalarFamily} (h : CorrectedScalarOSAxioms F) :
    ∃ (M B : ℕ) (C : ℝ), 0<M ∧ 0<C ∧
      ∀ (k : ℕ), 0<k → ∀ (t : Fin k→ℝ) (x : Fin k→SpatialGap), (∀ i,0<t i) →
        ∀ ε : ℝ, 0<ε →
        ‖actualRealSchwinger h (fun i => t i+ε) x‖ ≤
          C^k*(k:ℝ)^(B*k)*(realStageNormalizer (fun i => t i+ε) x ε)^(M*k) := by
  obtain ⟨_,M,B,A,C,hM,hA,hC,hG⟩ := corrected_OS_real_slice h
  refine ⟨M,B+2*M,max 1 A*C,hM,by positivity,?_⟩
  intro k hk t x ht ε hε
  let a (i : Fin k) := t i+ε
  have ha (i : Fin k) : 0<a i := add_pos (ht i) hε
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hD : ∑ i,(a i)⁻¹ ≤ (k:ℝ)*ε⁻¹ := by
    calc
      _ ≤ ∑ _i : Fin k, ε⁻¹ := by
        apply Finset.sum_le_sum
        intro i _
        apply inv_anti₀ hε
        dsimp [a]
        linarith [ht i]
      _ = _ := by simp [nsmul_eq_mul]
  have hI : 1+∑ i,(a i)⁻¹ ≤ (k:ℝ)*((k:ℝ)⁻¹+ε⁻¹) := by
    rw [mul_add,mul_inv_cancel₀ hkR.ne']
    linarith
  have hSumA : 0≤∑ i,a i := Finset.sum_nonneg (fun i _ => (ha i).le)
  have hSumAInv : 0≤∑ i,(a i)⁻¹ := Finset.sum_nonneg (fun i _ => inv_nonneg.mpr (ha i).le)
  have hT : 0≤1+∑ i,a i := add_nonneg zero_le_one hSumA
  have hX : 0≤1+‖x‖ := by positivity
  let D := realStageNormalizer a x ε
  have hD0 : 0≤D := by unfold D realStageNormalizer; positivity
  have hGeom : relativeActualGrowthFactor a x ≤ (k:ℝ)^2*D := by
    unfold relativeActualGrowthFactor
    calc
      _ ≤ (1+‖x‖)*(1+∑ i,a i)*((k:ℝ)*((k:ℝ)⁻¹+ε⁻¹)) :=
        mul_le_mul_of_nonneg_left hI (mul_nonneg hX hT)
      _ = _ := by
        dsimp only [D,realStageNormalizer]
        field_simp [hkR.ne']
        <;> ring
  have hF : ((k.factorial:ℕ):ℝ) ≤ (k:ℝ)^k := by exact_mod_cast factorial_le_arity_power k
  have hm : 1≤max 1 A := le_max_left 1 A
  have hAk : A≤(max 1 A)^k := (le_max_right 1 A).trans (by
    simpa only [pow_one] using (pow_le_pow_right₀ hm hk : (max 1 A)^1≤(max 1 A)^k))
  have hGeom0 : 0≤relativeActualGrowthFactor a x := by
    unfold relativeActualGrowthFactor
    positivity
  calc
    _ ≤ A*C^k*(k.factorial:ℝ)^B*(relativeActualGrowthFactor a x)^(M*k) := hG k a x ha
    _ ≤ ((max 1 A)^k)*C^k*((k:ℝ)^k)^B*((k:ℝ)^2*D)^(M*k) := by
      gcongr
    _ = _ := by
      rw [mul_pow,← pow_mul,← pow_mul,mul_pow]
      have he : k*B+2*(M*k)=(B+2*M)*k := by ring
      rw [←he,pow_add]
      ring

#print axioms corrected_OS_real_stage_zero
end OSWAbsoluteNormalization


noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open OSWActualAngleSolid OSWPhysicalChartGlue
namespace OSWPointJetsComplex
open OSWActualStageProbe OSWAbsoluteNormalization

/-- The corrected scalar OS axioms imply the actual all-arity
tempered holomorphic multi-time tube, with the exact original
chronological Schwartz distribution. This is the horizontal-time
assertion of Osterwalder–Schrader II (4.6), not yet full Wightman
reconstruction. -/
theorem corrected_OSII_tempered_time_tube_with_real_trace {F : ScalarFamily}
    (h : CorrectedScalarOSAxioms F) :
    ∃ K : TemperedSchwingerTimeTube F,
      (∀ k x, AnalyticOnNhd ℂ (fun z => K.eval k z x) (positiveProductTube k)) ∧
      ∀ k x t,(∀ i,0<t i) → K.eval k (realPoint t) x=actualRealSchwinger h t x := by
  obtain ⟨M,B,C,hM,hC,hOld⟩ := corrected_OS_real_stage_zero h
  obtain ⟨V,_,_,hAdvance,hGram⟩ := corrected_OS_native_advance_and_relative_gram h
  let R (k : ℕ) (x : Fin k→SpatialGap) (t : Fin k→ℝ) := actualRealSchwinger h t x
  let u (m : ℕ) (a : ℝ≥0) (p : SpatialGap×(Fin m→SpatialGap)) (t : Fin m→ℝ) : Hilb h.reflectedTimeData :=
    realSharpPacket h V a p t
  have hu (m : ℕ) (a s : ℝ≥0) (ha : 0<a) (p : SpatialGap×(Fin m→SpatialGap))
      (t : Fin m→ℝ) (ht : ∀ i,0<t i) :
      u m (a+s) p t=intrinsicT h.reflectedTimeData s (u m a p t) := by
    have hs : 0<a+s := lt_of_lt_of_le ha (self_le_add_right _ _)
    simpa only [u,realSharpPacket,dif_pos ha,dif_pos hs,dif_pos ht] using hAdvance a s p.1 t p.2 ha ht
  have hg (m n : ℕ) (a : ℝ≥0) (ha : 0<a)
      (p : SpatialGap×(Fin m→SpatialGap)) (q : SpatialGap×(Fin n→SpatialGap))
      (t : Fin m→ℝ) (v : Fin n→ℝ) (ht : ∀ i,0<t i) (hv : ∀ i,0<v i) :
      inner ℂ (u m a p t) (u n a q v) = R (m+(n+1)) (independentCutSpace p.2 (q.1-p.1) q.2)
          (Fin.append (fun i : Fin m => t i.rev) (Fin.cons (2*(a:ℝ)) v)) := by
    simpa only [u,realSharpPacket,dif_pos ha,dif_pos ht,dif_pos hv,R,independentCutSpace,two_mul]
      using hGram (a:ℝ) (a:ℝ) p.1 q.1 t p.2 v q.2 ha ha ht hv
  have hc (m : ℕ) (a : ℝ≥0) (ha : 0<a) : ContinuousOn
      (fun w : (SpatialGap×(Fin m→SpatialGap))×(Fin m→ℝ) => u m a w.1 w.2)
      ((univ : Set (SpatialGap×(Fin m→SpatialGap))) ×ˢ {t | ∀ i,0<t i}) :=
    realSharpPacket_joint_continuous h V a ha (hg m m a ha)
  have hR (k : ℕ) (t : Fin k→ℝ) (ht : ∀ i,0<t i) : Continuous (fun x => R k x t) :=
    continuousOn_univ.1 ((corrected_OS_continuous_relative_seed h k).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun x : Fin k→SpatialGap => (t,x)) univ _ from fun _ _ => ⟨ht,mem_univ _⟩))
  have hB (d : ℕ) (hd : 0<d) (p : Fin d→SpatialGap) (t : Fin d→ℝ) (ht : ∀ i,0<t i)
      (e : ℝ) (he : 0<e) :
      ‖R d p (fun i => t i+e)‖≤C^d*(d:ℝ)^(B*d)*
        (((1+∑ i,(t i+e))/(d:ℝ))*regulator d e*(1+‖p‖))^(M*d) :=
    hOld d hd t p ht e he
  obtain ⟨J⟩ := actual_controlled_OS_time_stages h.reflectedTimeData hC.le B M R hR hB u hu hc hg
  apply full_tempered_OS_time_tube_with_native_trace R _ (by positivity) hM J
  intro k f hf
  exact (corrected_OS_real_slice h).1 k f hf

theorem corrected_OSII_tempered_time_tube : corrected_OSII_tempered_time_tube_statement :=
  fun F h => (corrected_OSII_tempered_time_tube_with_real_trace h).elim (fun K _ => ⟨K⟩)

#print axioms corrected_OSII_tempered_time_tube_with_real_trace
#print axioms corrected_OSII_tempered_time_tube
end OSWPointJetsComplex

noncomputable section
open Set Filter
open scoped Topology NNReal InnerProductSpace
open OSWActualAngleSolid OSWPhysicalChartGlue
namespace OSWPointJetsComplex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Genuine complex packet states at one actual positive angular
stage, on its exact doubled preimage. Real sharp states and cutoff
central positions, not arbitrary small product boxes, fix the vectors.
The real time-advance identity for those same vectors then continues
to the whole open state chart. -/
private theorem same_OS_native_chart_states_with_advance (m : ℕ)
    (A : Set (Fin (m+(m+1))→ℝ)) (B : Set (Fin m→ℝ))
    (hAo : IsOpen A) (hAs : CoordinateSolid A) (hB0 : (0:Fin m→ℝ)∈B)
    (hDom : ∀ c>0,packetStateAngleDomain A c=rightArgumentDomain B)
    (v : ℝ≥0→(Fin m→ℝ)→H) (T : ℝ≥0→H→L[ℂ]H)
    (K : (Fin (m+(m+1))→ℂ)→ℂ)
    (hK : AnalyticOnNhd ℂ K (rightArgumentDomain A))
    (hG : ∀ (a : ℝ≥0), 0<a → ∀ x y : Fin m→ℝ, (∀ i,0<x i) → (∀ i,0<y i) →
      K (insertPhysicalPacketCut ((2*(a:ℝ):ℝ):ℂ) (realPair m (x,y))) =
        inner ℂ (v a x) (v a y))
    (hAdvance : ∀ a s : ℝ≥0, 0<a → ∀ x : Fin m→ℝ, (∀ i,0<x i) →
      v (a+s) x = T s (v a x)) :
    let U := rightArgumentDomain B
    ∃ W : ℝ≥0→(Fin m→ℂ)→H,
      (∀ a,0<a → DifferentiableOn ℂ (W a) U) ∧
      (∀ a,0<a → ∀ x : Fin m→ℝ, (∀ i,0<x i) → W a (OSWPhysicalChartGlue.realPoint x)=v a x) ∧
      (∀ a,0<a → ∀ z∈U, inner ℂ (W a z) (W a z) =
        K (insertPhysicalPacketCut ((2*(a:ℝ):ℝ):ℂ) (Fin.append (fun i => star (z i)) z))) ∧
      (∀ a s : ℝ≥0,0<a → ∀ z∈U,W (a+s) z=T s (W a z)) := by
  classical
  let U := rightArgumentDomain B
  have hEq (a : ℝ≥0) (ha : 0<a) : packetStateAngleDomain A (2*(a:ℝ))=U :=
    hDom _ (mul_pos zero_lt_two ha)
  have hReal (x : Fin m→ℝ) : realCoordinates m x=OSWPhysicalChartGlue.realPoint x := by funext i; rfl
  have hW (a : {a : ℝ≥0 // 0<a}) :
      ∃ W : (Fin m→ℂ)→H,
        DifferentiableOn ℂ W U ∧
          (∀ x : Fin m→ℝ, (∀ i,0<x i) → W (OSWPhysicalChartGlue.realPoint x)=v a.1 x) ∧
        ∀ z∈U, inner ℂ (W z) (W z) =
          K (insertPhysicalPacketCut ((2*(a.1:ℝ):ℝ):ℂ) (Fin.append (fun i => star (z i)) z)) := by
    have ha : (0:ℝ)<2*(a.1:ℝ) := mul_pos zero_lt_two a.2
    obtain ⟨W,hDiff,hMatch,hGm⟩ := same_OS_state_on_actual_packet_angle_cut (v a.1)
      hAo hAs ha hK (fun x y hx hy _ => by
        have ht (i : Fin m) : 0<x i := by
          have hv := hx.1 i
          simpa only [realCoordinates_apply,Complex.ofReal_re] using hv
        have hs (i : Fin m) : 0<y i := by
          have hv := hy.1 i
          simpa only [realCoordinates_apply,Complex.ofReal_re] using hv
        exact hG a.1 a.2 x y ht hs)
    rw [hEq a.1 a.2] at hDiff hMatch hGm
    refine ⟨W,hDiff,?_,hGm⟩
    intro x hx
    rw [←hReal]
    apply hMatch
    refine ⟨?_,?_⟩
    · intro i
      simpa only [realCoordinates_apply,Complex.ofReal_re] using hx i
    · have he : (fun i => (realCoordinates m x i).arg) = (0 : Fin m→ℝ) := by
        funext i
        simpa only [realCoordinates_apply,Pi.zero_apply] using Complex.arg_ofReal_of_nonneg (hx i).le
      rw [he]
      exact hB0
  choose W0 hD hMatch hGram using hW
  let W (a : ℝ≥0) := if ha : 0<a then W0 ⟨a,ha⟩ else 0
  have hWa (a : ℝ≥0) (ha : 0<a) : W a=W0 ⟨a,ha⟩ := by simp [W,ha]
  refine ⟨W,?_,?_,?_,?_⟩
  · intro a ha
    rw [hWa a ha]
    exact hD ⟨a,ha⟩
  · intro a ha
    rw [hWa a ha]
    exact hMatch ⟨a,ha⟩
  · intro a ha
    rw [hWa a ha]
    exact hGram ⟨a,ha⟩
  · intro a s ha
    have hb : 0<a+s := lt_of_lt_of_le ha (self_le_add_right _ _)
    have hDa : DifferentiableOn ℂ (W a) (packetStateAngleDomain A (2*(a:ℝ))) := by
      rw [hEq a ha,hWa a ha]
      exact hD ⟨a,ha⟩
    have hDb : DifferentiableOn ℂ (W (a+s)) (packetStateAngleDomain A (2*((a+s:ℝ≥0):ℝ))) := by
      rw [hEq _ hb,hWa _ hb]
      exact hD ⟨a+s,hb⟩
    have hWaR (x : Fin m→ℝ) (hx : ∀ i,0<x i) : W a (OSWPhysicalChartGlue.realPoint x)=v a x := by
      rw [hWa a ha]
      exact hMatch ⟨a,ha⟩ x hx
    have hWbR (x : Fin m→ℝ) (hx : ∀ i,0<x i) : W (a+s) (OSWPhysicalChartGlue.realPoint x)=v (a+s) x := by
      rw [hWa _ hb]
      exact hMatch ⟨a+s,hb⟩ x hx
    have hRes := actual_packet_state_advance hAo hAs
      (mul_pos zero_lt_two ha : (0:ℝ)<2*(a:ℝ))
      (mul_pos zero_lt_two hb : (0:ℝ)<2*((a+s:ℝ≥0):ℝ)) (T s) hDa hDb
      (fun x hx => by
        have hpos (i : Fin m) :0<x i := by
          have hv := hx.1 i
          simpa only [OSWPhysicalChartGlue.realPoint,Complex.ofReal_re] using hv
        rw [hWaR x hpos,hWbR x hpos,hAdvance a s ha x hpos])
    intro z hz
    exact hRes ((hEq _ ha).symm ▸ hz)

#print axioms same_OS_native_chart_states_with_advance
end OSWPointJetsComplex


noncomputable section
open Set Filter Complex
open scoped Topology NNReal InnerProductSpace
open OSWActualAngleSolid OSWPhysicalChartGlue
namespace OSWPointJetsComplex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- The actual complex packet vectors depend strongly and jointly on
the original spatial parameters and complex gaps. The proof uses
near-diagonal mixed data from the same old stage and never assumes
that two independently chosen angular state points form an allowed
mixed Gram point. -/
private theorem actual_joint_native_chart_states (m : ℕ)
    (A : Set (Fin (m+(m+1))→ℝ)) (B : Set (Fin m→ℝ))
    (hAo : IsOpen A) (hBo : IsOpen B) (hAs : CoordinateSolid A) (hBs : CoordinateSolid B)
    (hB0 : (0:Fin m→ℝ)∈B)
    (hDom : ∀ c>0,packetStateAngleDomain A c=rightArgumentDomain B)
    (v : ℝ≥0→P→(Fin m→ℝ)→H) (T : ℝ≥0→H→L[ℂ]H)
    (K : X→(Fin (m+(m+1))→ℂ)→ℂ) (mix : P×P→X) (hmix : Continuous mix)
    (hK : ∀ X', AnalyticOnNhd ℂ (K X') (rightArgumentDomain A))
    (hKc : ContinuousOn (fun w : X×(Fin (m+(m+1))→ℂ) => K w.1 w.2)
      ((univ : Set X) ×ˢ rightArgumentDomain A))
    (hG : ∀ (a : ℝ≥0), 0<a → ∀ p q : P, ∀ x y : Fin m→ℝ, (∀ i,0<x i) → (∀ i,0<y i) →
      K (mix (p,q)) (insertPhysicalPacketCut ((2*(a:ℝ):ℝ):ℂ) (realPair m (x,y))) =
        inner ℂ (v a p x) (v a q y))
    (hA : ∀ a s : ℝ≥0, 0<a → ∀ p : P, ∀ x : Fin m→ℝ, (∀ i,0<x i) →
      v (a+s) p x = T s (v a p x)) :
    let U := rightArgumentDomain B
    ∃ W : ℝ≥0→P→(Fin m→ℂ)→H,
      (∀ a,0<a → ∀ p, DifferentiableOn ℂ (W a p) U) ∧
      (∀ a,0<a → ∀ p x, (∀ i,0<x i) → W a p (OSWPhysicalChartGlue.realPoint x)=v a p x) ∧
      (∀ a,0<a → ∀ p z, z∈U → inner ℂ (W a p z) (W a p z) =
        K (mix (p,p)) (insertPhysicalPacketCut ((2*(a:ℝ):ℝ):ℂ)
          (Fin.append (fun i => star (z i)) z))) ∧
      (∀ a s : ℝ≥0,0<a → ∀ p z,z∈U → W (a+s) p z=T s (W a p z)) ∧
      ∀ a,0<a → ContinuousOn (fun w : P×(Fin m→ℂ) => W a w.1 w.2) ((univ : Set P) ×ˢ U) := by
  classical
  let D₀ := rightArgumentDomain A
  let U := rightArgumentDomain B
  have hDo : IsOpen D₀ := rightArgumentDomain_open hAo
  have hUo : IsOpen U := rightArgumentDomain_open hBo
  choose W hD hR hDiag hAdv using fun p : P =>
    same_OS_native_chart_states_with_advance m A B hAo hAs hB0 hDom (fun a => v a p) T (K (mix (p,p))) (hK _)
      (fun a ha x y hx hy => hG a ha p p x y hx hy) (fun a s ha x hx => hA a s ha p x hx)
  refine ⟨fun a p => W p a,fun a ha p => hD p a ha,fun a ha p => hR p a ha,
    fun a ha p => hDiag p a ha,fun a s ha p => hAdv p a s ha,?_⟩
  intro a ha
  let c : ℝ := 2*(a:ℝ)
  have hc : 0<c := mul_pos zero_lt_two ha
  let Q := insertPhysicalPacketCut (d:=m) (c:ℂ)
  have hQc : Continuous Q := continuous_iff_continuousAt.mpr fun z => (physicalPacket_analytic (c:ℂ) z).continuousAt
  let L := physicalLeftBlock m m
  let R := physicalRightBlock m m
  let C := conjugateTuple (m+m)
  let D := Q ⁻¹' D₀ ∩ ((L ∘ C) ⁻¹' U ∩ R ⁻¹' U)
  have hO : IsOpen D :=
    (hDo.preimage hQc).inter ((hUo.preimage (L.continuous.comp C.continuous)).inter
      (hUo.preimage R.continuous))
  have hIsGram (p q : P) :
      EqOn (K (mix (p,q)) ∘ Q)
        (fun z => inner ℂ (W p a (L (fun i => star (z i)))) (W q a (R z))) D := by
    apply actual_mixed_state_gram_from_real hUo hUo (hD p a ha) (hD q a ha) hO
    · intro z hz
      exact ((hK (mix (p,q)) _ hz.1).comp (physicalPacket_analytic (c:ℂ) z)).differentiableAt.differentiableWithinAt
    · intro z hz
      exact hz.2
    · intro x hx
      let l : Fin m→ℝ := fun i => x (Fin.castAdd m i)
      let r : Fin m→ℝ := fun i => x (Fin.natAdd m i)
      have hl (i : Fin m) : 0<l i := by
        have e := hx.2.1.1 i
        simpa [L,physicalLeftBlock,C,conjugateTuple,OSWPhysicalChartGlue.realPoint,l] using e
      have hr (i : Fin m) : 0<r i := by
        have e := hx.2.2.1 i
        simpa [R,physicalRightBlock,OSWPhysicalChartGlue.realPoint,r] using e
      have hQL : L (OSWPhysicalChartGlue.realPoint x)=OSWPhysicalChartGlue.realPoint l := by funext i; rfl
      have hQR : R (OSWPhysicalChartGlue.realPoint x)=OSWPhysicalChartGlue.realPoint r := by funext i; rfl
      have hP : realPair m (l,r)=OSWPhysicalChartGlue.realPoint x := by
        rw [realPair_append]
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp [l,OSWPhysicalChartGlue.realPoint,Fin.append_left]
        · rw [Fin.append_right]; rfl
      rw [hQL,hQR,hR p a ha l hl,hR q a ha r hr]
      simpa only [Function.comp_apply,Q,c,hP] using hG a ha p q l r hl hr
    · intro z hz t ht
      refine ⟨?_,?_,?_⟩
      · change insertPhysicalPacketCut (c:ℂ) (physicalVertical z ((t:ℂ)*I)) ∈ D₀
        rw [packet_cut_vertical]
        exact rightArgumentDomain_vertical hAs hz.1 ht
      · change L (fun i => star (physicalVertical z ((t:ℂ)*I) i))∈U
        rw [packet_left_conj_vertical]
        exact rightArgumentDomain_vertical hBs hz.2.1 ht
      · change R (physicalVertical z ((t:ℂ)*I))∈U
        rw [packet_right_vertical]
        exact rightArgumentDomain_vertical hBs hz.2.2 ht
  let S := (univ : Set P) ×ˢ U
  let Z := P×(Fin m→ℂ)
  let J (w : Z×Z) := Fin.append (fun i => star (w.1.2 i)) w.2.2
  let G (w : Z×Z) : X×(Fin (m+(m+1))→ℂ) := (mix (w.1.1,w.2.1),Q (J w))
  have hJ : Continuous J := physical_cut_pair_continuous.comp
    ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  have hG' : Continuous G :=
    (hmix.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
      (hQc.comp hJ)
  have hProject (x y : Z) :
      L (fun i => star (J (x,y) i))=x.2 ∧ R (J (x,y))=y.2 := by
    constructor
    · funext i
      simp [J,L,physicalLeftBlock,Fin.append_left]
    · funext i
      change Fin.append (fun j => star (x.2 j)) y.2 (Fin.natAdd m i)=y.2 i
      exact Fin.append_right _ _ _
  intro x hx
  have hxJ : J (x,x)∈D := by
    have hh : x.2∈packetStateAngleDomain A c :=
      (hDom c hc).symm ▸ hx.2
    refine ⟨hh.2,?_⟩
    obtain ⟨h₁,h₂⟩ := hProject x x
    constructor
    · change L (fun i => star (J (x,x) i))∈U
      rw [h₁]
      exact hx.2
    · change R (J (x,x))∈U
      rw [h₂]
      exact hx.2
  let l : Filter Z := 𝓝[S] x
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hx)
  let G₁ (w : Z×Z) := K (G w).1 (G w).2
  have hContG : ContinuousAt G₁ (x,x) := by
    let M : Set (X×(Fin (m+(m+1))→ℂ)) := univ ×ˢ D₀
    have hM : IsOpen M := isOpen_univ.prod hDo
    have hGx : G (x,x) ∈ M := ⟨mem_univ _,hxJ.1⟩
    exact ((hKc _ hGx).continuousAt (hM.mem_nhds hGx)).comp hG'.continuousAt
  have hF : Tendsto G₁ (l ×ˢ l) (𝓝 (G₁ (x,x))) := by
    apply hContG.tendsto.mono_left
    rw [nhds_prod_eq]
    exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
  have hNN : ∀ᶠ w : Z×Z in l ×ˢ l, J w∈D := by
    have hh : Tendsto J (l ×ˢ l) (𝓝 (J (x,x))) := by
      apply hJ.continuousAt.tendsto.mono_left
      rw [nhds_prod_eq]
      exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
    exact hh.eventually_mem (hO.mem_nhds hxJ)
  have hEq : G₁ =ᶠ[l ×ˢ l] (fun w => inner ℂ (W w.1.1 a w.1.2) (W w.2.1 a w.2.2)) := by
    filter_upwards [hNN] with w hw
    obtain ⟨h₁,h₂⟩ := hProject w.1 w.2
    have e := hIsGram w.1.1 w.2.1 hw
    simpa only [G₁,G,Function.comp_apply,h₁,h₂,Prod.mk.eta] using e
  obtain ⟨y,hy⟩ := OSWAngularBoundaryGramProbe.has_norm_limit_of_double_gram
    (fun w : Z => W w.1 a w.2) (G₁ (x,x)) (hF.congr' hEq)
  have hp : Tendsto (fun w : Z => W w.1 a w.2) (pure x) (𝓝 y) := hy.mono_left (pure_le_nhdsWithin hx)
  have hq : Tendsto (fun w : Z => W w.1 a w.2) (pure x) (𝓝 (W x.1 a x.2)) := by
    change Filter.map _ (pure x) ≤ _
    rw [Filter.map_pure]
    exact (show (pure : H → Filter H) ≤ 𝓝 from pure_le_nhds) (W x.1 a x.2)
  change Tendsto (fun w : Z => W w.1 a w.2) l (𝓝 (W x.1 a x.2))
  rw [←tendsto_nhds_unique hp hq]
  exact hy

#print axioms actual_joint_native_chart_states
end OSWPointJetsComplex

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open OSWActualAngleSolid OSWPhysicalChartGlue OSWFullFirstGap
namespace OSWPointJetsComplex
open OSWAbsoluteNormalization

private theorem rightArgumentDomain_univ (m : ℕ) :
    rightArgumentDomain (univ : Set (Fin m→ℝ))=positiveProductTube m := by
  ext z; simp [rightArgumentDomain,positiveProductTube]

private theorem solid_univ (m : ℕ) : CoordinateSolid (univ : Set (Fin m→ℝ)) :=
  fun _ _ y _ => mem_univ y

private theorem open_positiveGapTube (m : ℕ) : IsOpen (positiveProductTube m) :=
  (rightArgumentDomain_univ m) ▸ rightArgumentDomain_open isOpen_univ

private theorem whole_packet_angle_chart (m : ℕ) (c : ℝ) (hc : 0<c) :
    packetStateAngleDomain (univ : Set (Fin (m+(m+1))→ℝ)) c =
      rightArgumentDomain (univ : Set (Fin m→ℝ)) := by
  ext z
  constructor
  · intro hz
    exact ⟨hz.1,mem_univ _⟩
  · intro hz
    refine ⟨hz.1,?_,mem_univ _⟩
    apply packetCut_prop (fun w : ℂ => 0<w.re) (c:ℂ) _
    · simpa only [Complex.ofReal_re] using hc
    · intro i
      refine Fin.addCases (fun j : Fin m => ?_) (fun j : Fin m => ?_) i
      · rw [Fin.append_left]
        change 0<(starRingEnd ℂ (z j)).re
        simpa only [Complex.conj_re] using hz.1 j
      · simpa only [Fin.append_right] using hz.1 j

set_option maxHeartbeats 500000 in
/-- Native sharp packet states in the fixed physical Hilbert space.
The field records both actual real mixed Gram values and the complex
diagonal, as well as genuine strong joint continuity and physical
time advance. -/
structure NativeWholeTimeStates {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (K : TemperedSchwingerTimeTube F) where
  val : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData
  hol : ∀ (m : ℕ) (a : ℝ≥0),0<a → ∀ p : PacketSpace m,DifferentiableOn ℂ (val m a p) (positiveProductTube m)
  joint : ∀ (m : ℕ) (a : ℝ≥0),0<a → ContinuousOn
      (fun w : PacketSpace m×(Fin m→ℂ) => val m a w.1 w.2)
      ((univ : Set (PacketSpace m)) ×ˢ positiveProductTube m)
  advance : ∀ (m : ℕ) (a s : ℝ≥0),0<a → ∀ (p : PacketSpace m) (z : Fin m→ℂ),z∈positiveProductTube m →
      val m (a+s) p z=intrinsicT h.reflectedTimeData s (val m a p z)
  diag : ∀ (m : ℕ) (a : ℝ≥0),0<a → ∀ (p : PacketSpace m) (z : Fin m→ℂ),z∈positiveProductTube m →
      inner ℂ (val m a p z) (val m a p z) =
        K.eval (m+(m+1)) (insertPhysicalPacketCut ((2*(a:ℝ):ℝ):ℂ)
          (Fin.append (fun i => star (z i)) z)) (independentCutSpace p.2 0 p.2)
  realGram : ∀ (m n : ℕ) (a : ℝ≥0),0<a → ∀ (p : PacketSpace m) (q : PacketSpace n) (t : Fin m→ℝ) (v : Fin n→ℝ), (∀ i,0<t i) → (∀ i,0<v i) →
    inner ℂ (val m a p (OSWPhysicalChartGlue.realPoint t)) (val n a q (OSWPhysicalChartGlue.realPoint v)) =
      actualRealSchwinger h (Fin.append (fun i : Fin m => t i.rev) (Fin.cons (2*(a:ℝ)) v))
        (independentCutSpace p.2 (q.1-p.1) q.2)
  vacuum : ∀ (m : ℕ) (a : ℝ≥0),0<a → ∀ (p : PacketSpace m) (z : Fin m→ℂ),z∈positiveProductTube m →
    inner ℂ (intrinsicVacuum h.reflectedTimeData) (val m a p z)=K.eval m z p.2

set_option maxHeartbeats 500000 in
/-- From the genuine whole time tube and its canonical real trace,
extend the same real Hilbert vectors on every full product chart,
not by assuming the existence of complex point fields. -/
theorem actual_native_whole_time_states_with_mask_trace {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (K : TemperedSchwingerTimeTube F)
    (hAnalytic : ∀ k x, AnalyticOnNhd ℂ (fun z => K.eval k z x) (positiveProductTube k))
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h t x) :
    ∃ U : NativeWholeTimeStates h K,
      ∃ V : PointWord→Hilb h.reflectedTimeData,
        (∀ w, Tendsto (maskVector h.reflectedTimeData (PointMasks.const w.config w.2.property))
          atTop (𝓝 (V w))) ∧
        ∀ (m : ℕ) (a : ℝ≥0), 0<a → ∀ (p : PacketSpace m) (t : Fin m→ℝ),
          (∀ i,0<t i) →
          U.val m a p (OSWPhysicalChartGlue.realPoint t)=realSharpPacket h V a p t := by
  obtain ⟨V,_,hMask,hAdvance,hGram⟩ := corrected_OS_native_advance_and_relative_gram h
  let u (m : ℕ) (a : ℝ≥0) (p : PacketSpace m) (t : Fin m→ℝ) : Hilb h.reflectedTimeData :=
    realSharpPacket h V a p t
  have hu (m : ℕ) (a s : ℝ≥0) (ha : 0<a) (p : PacketSpace m)
      (t : Fin m→ℝ) (ht : ∀ i,0<t i) :
      u m (a+s) p t=intrinsicT h.reflectedTimeData s (u m a p t) := by
    have hs : 0<a+s := lt_of_lt_of_le ha (self_le_add_right _ _)
    simpa only [u,realSharpPacket,dif_pos ha,dif_pos hs,dif_pos ht] using hAdvance a s p.1 t p.2 ha ht
  have hg (m n : ℕ) (a : ℝ≥0) (ha : 0<a) (p : PacketSpace m) (q : PacketSpace n)
      (t : Fin m→ℝ) (v : Fin n→ℝ) (ht : ∀ i,0<t i) (hv : ∀ i,0<v i) :
      inner ℂ (u m a p t) (u n a q v) =
        actualRealSchwinger h (Fin.append (fun i : Fin m => t i.rev) (Fin.cons (2*(a:ℝ)) v))
          (independentCutSpace p.2 (q.1-p.1) q.2) := by
    simpa only [u,realSharpPacket,dif_pos ha,dif_pos ht,dif_pos hv,independentCutSpace,two_mul]
      using hGram (a:ℝ) (a:ℝ) p.1 q.1 t p.2 v q.2 ha ha ht hv
  have hKa (k : ℕ) (p : Fin k→SpatialGap) :
      AnalyticOnNhd ℂ (fun z => K.eval k z p) (rightArgumentDomain (univ : Set (Fin k→ℝ))) := by
    rw [rightArgumentDomain_univ]
    exact hAnalytic k p
  have hKc (k : ℕ) : ContinuousOn (fun w : (Fin k→SpatialGap)×(Fin k→ℂ) => K.eval k w.2 w.1)
      ((univ : Set (Fin k→SpatialGap)) ×ˢ rightArgumentDomain (univ : Set (Fin k→ℝ))) := by
    rw [rightArgumentDomain_univ]
    exact (K.joint_cont k).comp continuous_swap.continuousOn (fun w hw => ⟨hw.2,hw.1⟩)
  have hG (m : ℕ) (a : ℝ≥0) (ha : 0<a) (p q : PacketSpace m) (t v : Fin m→ℝ)
      (ht : ∀ i,0<t i) (hv : ∀ i,0<v i) :
      K.eval (m+(m+1)) (insertPhysicalPacketCut ((2*(a:ℝ):ℝ):ℂ) (realPair m (t,v)))
        (independentCutSpace p.2 (q.1-p.1) q.2)=inner ℂ (u m a p t) (u m a q v) := by
    rw [realPair_insert_exact,hTrace _ _ _ (by
      intro i
      refine Fin.addCases (fun q => ?_) (fun q => ?_) i
      · simpa only [Fin.append_left] using ht q.rev
      · refine Fin.cases ?_ (fun j => ?_) q
        · simpa only [Fin.append_right,Fin.cons_zero] using (mul_pos zero_lt_two ha : 0<2*(a:ℝ))
        · simpa only [Fin.append_right,Fin.cons_succ] using hv j)]
    exact (hg m m a ha p q t v ht hv).symm
  have ex (m : ℕ) :=
    actual_joint_native_chart_states m univ univ isOpen_univ isOpen_univ (solid_univ _) (solid_univ _)
      (mem_univ _) (whole_packet_angle_chart m) (u m) (intrinsicT h.reflectedTimeData)
      (fun x z => K.eval (m+(m+1)) z x)
      (fun v => independentCutSpace v.1.2 (v.2.1-v.1.1) v.2.2)
      (physical_spatial_pair_continuous m m) (hKa _) (hKc _) (hG m) (hu m)
  choose W hWa hWr hWd hWs hWc using ex
  simp only [rightArgumentDomain_univ] at hWa hWd hWs hWc
  refine ⟨⟨W,hWa,hWc,hWs,?_,?_,?_⟩,V,hMask,?_⟩
  · intro m a ha p z hz
    simpa only [sub_self] using hWd m a ha p z hz
  · intro m n a ha p q t v ht hv
    rw [hWr m a ha p t ht,hWr n a ha q v hv]
    exact hg m n a ha p q t v ht hv
  · intro m a ha p z hz
    let A : Set (Fin m→ℝ) := univ
    have hD : rightArgumentDomain A=positiveProductTube m := rightArgumentDomain_univ m
    have h₁ : DifferentiableOn ℂ
        (fun z => inner ℂ (intrinsicVacuum h.reflectedTimeData) (W m a p z)) (rightArgumentDomain A) := by
      rw [hD]
      exact (innerSL ℂ (intrinsicVacuum h.reflectedTimeData)).differentiable.comp_differentiableOn (hWa m a ha p)
    have h₂ : DifferentiableOn ℂ (fun z => K.eval m z p.2) (rightArgumentDomain A) := by
      rw [hD]
      exact (hAnalytic m p.2).differentiableOn
    have hEq := actual_mixed_cut_overlap (A:=A) (B:=A) isOpen_univ isOpen_univ (solid_univ m) (solid_univ m)
      h₁ h₂ (by
        intro t ht
        have ht' : ∀ i,0<t i := by
          have hPos := ht.1
          rw [hD] at hPos
          intro i
          simpa only [OSWPhysicalChartGlue.realPoint,Complex.ofReal_re] using hPos i
        rw [hWr m a ha p t ht',hTrace m p.2 t ht']
        exact OSWPointGramGeometry.actual_realSharpPacket_vacuum h V hMask ha p t ht')
    rw [hD] at hEq
    exact hEq ⟨hz,hz⟩
  · intro m a ha p t ht
    exact hWr m a ha p t ht

theorem actual_native_whole_time_states {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (K : TemperedSchwingerTimeTube F)
    (hAnalytic : ∀ k x, AnalyticOnNhd ℂ (fun z => K.eval k z x) (positiveProductTube k))
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h t x) :
    Nonempty (NativeWholeTimeStates h K) := by
  obtain ⟨U,_,_,_⟩ := actual_native_whole_time_states_with_mask_trace h K hAnalytic hTrace
  exact ⟨U⟩

#print axioms actual_native_whole_time_states_with_mask_trace
#print axioms actual_native_whole_time_states
end OSWPointJetsComplex

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open OSWActualAngleSolid OSWPhysicalChartGlue OSWFullFirstGap
namespace OSWPointJetsComplex
open OSWAbsoluteNormalization

private theorem whole_actualMixedCenterDomain {k : ℕ} (j : TimeCut k) :
    actualMixedCenterDomain j.leftGapCLM j.middleGapCLM j.rightGapCLM
      (positiveProductTube j.left) (positiveProductTube j.right)=positiveProductTube k := by
  rcases j with ⟨m,n,hk⟩
  subst k
  let j : TimeCut (m+(n+1)) := ⟨m,n,rfl⟩
  ext z
  constructor
  · intro hz i
    refine Fin.addCases (fun q => ?_) (fun q => ?_) i
    · have e := hz.1.1 q.rev
      change 0<(starRingEnd ℂ (z (Fin.castAdd (n+1) q.rev.rev))).re at e
      simpa only [Complex.conj_re,Fin.rev_rev] using e
    · refine Fin.cases ?_ (fun q => ?_) q
      · exact hz.2
      · exact hz.1.2 q
  · intro hz
    refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_⟩
    · change 0<(starRingEnd ℂ (z (Fin.castAdd (n+1) i.rev))).re
      rw [Complex.conj_re]
      exact hz _
    · exact hz _
    · exact hz _

/-- The actual global tube equals the mixed cut coefficient of the
same physical vectors. Agreement is by the original real trace on
the entire open product chart, not by a choice of angular stage. -/
theorem actual_whole_tube_mixed_cut {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (K : TemperedSchwingerTimeTube F) (W : NativeWholeTimeStates h K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h t x)
    {k : ℕ} (j : TimeCut k) (p : Fin k→SpatialGap) (p₀ : SpatialGap) {z : Fin k→ℂ} (hz : z∈positiveProductTube k) :
    K.eval k z p=actualMixedCenterValue h.reflectedTimeData j.leftGapCLM j.middleGapCLM j.rightGapCLM
      (fun a => W.val j.left a (p₀,j.leftSpace p)) (fun a => W.val j.right a (p₀+j.middleSpace p,j.rightSpace p)) z := by
  let J (j : TimeCut k) (p : Fin k→SpatialGap) :=
    actualMixedCenterValue h.reflectedTimeData j.leftGapCLM j.middleGapCLM j.rightGapCLM
      (fun a => W.val j.left a (p₀,j.leftSpace p)) (fun a => W.val j.right a (p₀+j.middleSpace p,j.rightSpace p))
  have hJ (j : TimeCut k) (p : Fin k→SpatialGap) : DifferentiableOn ℂ (J j p) (positiveProductTube k) := by
    rw [←whole_actualMixedCenterDomain j]
    exact actual_mixed_center_holomorphic h.reflectedTimeData j.leftGapCLM j.middleGapCLM j.rightGapCLM _ _
      (open_positiveGapTube j.left) (open_positiveGapTube j.right)
      (fun a ha => W.hol j.left a ha _) (fun a ha => W.hol j.right a ha _)
      (fun x hx a s ha => W.advance j.left a s ha _ x hx)
      (fun x hx a s ha => W.advance j.right a s ha _ x hx)
  have hR (j : TimeCut k) (p : Fin k→SpatialGap) (t : Fin k→ℝ) (ht : ∀ i,0<t i) :
      J j p (OSWPhysicalChartGlue.realPoint t)=actualRealSchwinger h t p := by
    rcases j with ⟨m,n,hk⟩
    subst k
    let j : TimeCut (m+(n+1)) := ⟨m,n,rfl⟩
    let tL (i : Fin m) := t (Fin.castAdd (n+1) i.rev)
    let tR (i : Fin n) := t (Fin.natAdd m i.succ)
    let c := t (Fin.natAdd m (0:Fin (n+1)))
    have hc : 0<c := ht _
    let a : ℝ≥0 := ⟨c/2,(div_pos hc (by norm_num)).le⟩
    have ha : 0<a := by exact div_pos hc (by norm_num)
    have ha' : 2*(a:ℝ)=c := by change 2*(c/2)=c; ring
    have hl (i : Fin m) : 0<tL i := ht _
    have hr (i : Fin n) : 0<tR i := ht _
    have hL : j.leftGapCLM (conjugateTuple _ (OSWPhysicalChartGlue.realPoint t))=OSWPhysicalChartGlue.realPoint tL := by
      funext i
      change (starRingEnd ℂ) ((tL i:ℝ):ℂ)=((tL i:ℝ):ℂ)
      exact Complex.conj_ofReal _
    have hRt : j.rightGapCLM (OSWPhysicalChartGlue.realPoint t)=OSWPhysicalChartGlue.realPoint tR := rfl
    have hCen : j.middleGapCLM (OSWPhysicalChartGlue.realPoint t)=((2*(a:ℝ):ℝ):ℂ) := by
      rw [ha']
      rfl
    have hWord : Fin.append (fun i : Fin m => tL i.rev) (Fin.cons (2*(a:ℝ)) tR)=t := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.append_left,tL,Fin.rev_rev]
      · refine Fin.cases ?_ (fun k => ?_) j
        · simp only [Fin.append_right,Fin.cons_zero,ha',c]
        · simp only [Fin.append_right,Fin.cons_succ,tR]
    change J j p (OSWPhysicalChartGlue.realPoint t)=_
    unfold J actualMixedCenterValue
    rw [hL,hRt,hCen,fullGap_real_exact h.reflectedTimeData _ _
      (fun a' s ha' => W.advance m a' s ha' (p₀,j.leftSpace p) (OSWPhysicalChartGlue.realPoint tL) hl)
      (fun a' s ha' => W.advance n a' s ha' (p₀+j.middleSpace p,j.rightSpace p) (OSWPhysicalChartGlue.realPoint tR) hr) ha,
      W.realGram m n a ha _ _ tL tR hl hr]
    rw [hWord,show p₀+j.middleSpace p-p₀=j.middleSpace p by abel,physical_space_cut_assemble p]
  have hKa : DifferentiableOn ℂ (fun z => K.eval k z p) (rightArgumentDomain (univ : Set (Fin k→ℝ))) :=
    (rightArgumentDomain_univ k).symm ▸ K.time_hol k p
  have hJa : DifferentiableOn ℂ (J j p) (rightArgumentDomain (univ : Set (Fin k→ℝ))) :=
    (rightArgumentDomain_univ k).symm ▸ hJ j p
  have hEq := actual_mixed_cut_overlap isOpen_univ isOpen_univ (solid_univ k) (solid_univ k) hKa hJa
    (fun t ht => (hTrace k p t ht.1.1).trans (hR j p t ht.1.1).symm)
  exact hEq (show z∈_ from ⟨(rightArgumentDomain_univ k).symm ▸ hz,(rightArgumentDomain_univ k).symm ▸ hz⟩)

/-- Independent cutoffs need two unequal packet anchors. The exact
physical half-plane coefficient carries both without replacing them
by an equal but unrelated pair of states. -/
theorem actual_fullGap_bi_anchor {F : ScalarFamily} (h : ReflectedOSTimeData F)
    (u v : ℝ≥0→Hilb h)
    (hU : ∀ a t : ℝ≥0,0<a → u (a+t)=intrinsicT h t (u a))
    (hV : ∀ a t : ℝ≥0,0<a → v (a+t)=intrinsicT h t (v a))
    {a b : ℝ≥0} (ha : 0<a) (hb : 0<b) {z : ℂ} (hz : z.re=(a:ℝ)+(b:ℝ)) :
    fullGap h u v z = inner ℂ (u a) (intrinsicHol h (z-realComplex a-realComplex b) (v b)) := by
  let w := z-realComplex a-realComplex b
  have hw : w∈closedHalf := by
    change 0≤(z-realComplex a-realComplex b).re
    simp only [Complex.sub_re,realComplex,Complex.ofReal_re,hz]
    linarith
  have hz0 : 0<z.re := by rw [hz]; exact add_pos ha hb
  have hS := (intrinsicHol_semigroup h).2.1
  rcases le_total a b with hab | hba
  · let t := b-a
    have ht : a+t=b := add_tsub_cancel_of_le hab
    have ht' : realComplex a+realComplex t=realComplex b := by
      simpa only [realComplex,NNReal.coe_add,Complex.ofReal_add] using congrArg realComplex ht
    have hq : 2*(a:ℝ)≤z.re := by rw [hz]; have h := NNReal.coe_le_coe.mpr hab; linarith
    have ht0 : realComplex t∈closedHalf := t.property
    have hW : z-2*realComplex a=w+realComplex t := by dsimp [w]; rw [←ht']; ring
    rw [fullGap_eq_closed_anchor h u v hU hV ha hz0 hq,anchoredGap,hW,hS _ hw _ ht0,
      mul_apply_eq_comp,intrinsicHol_real,←hV a t ha,ht]
  · let t := a-b
    have ht : b+t=a := add_tsub_cancel_of_le hba
    have ht' : realComplex b+realComplex t=realComplex a := by
      simpa only [realComplex,NNReal.coe_add,Complex.ofReal_add] using congrArg realComplex ht
    have hq : 2*(b:ℝ)≤z.re := by rw [hz]; have h := NNReal.coe_le_coe.mpr hba; linarith
    have ht0 : realComplex t∈closedHalf := t.property
    have hW : z-2*realComplex b=realComplex t+w := by dsimp [w]; rw [←ht']; ring
    rw [fullGap_eq_closed_anchor h u v hU hV hb hz0 hq,anchoredGap,hW,hS _ ht0 _ hw,
      mul_apply_eq_comp,intrinsicHol_real]
    calc
      ⟪u b, intrinsicT h t (intrinsicHol h w (v b))⟫_ℂ =
          ⟪intrinsicT h t (u b), intrinsicHol h w (v b)⟫_ℂ :=
        ((intrinsicT_isPositive h t).isSymmetric (u b) (intrinsicHol h w (v b))).symm
      _ = _ := by rw [←hU b t hb,ht]

#print axioms actual_whole_tube_mixed_cut
#print axioms actual_fullGap_bi_anchor
end OSWPointJetsComplex

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open OSWActualAngleSolid OSWPhysicalChartGlue OSWFullFirstGap
namespace OSWPointJetsComplex

/-- This convention is the physical time action when internal gaps
are later minus earlier and the Wightman distribution uses the
negative imaginary time boundary. -/
def intrinsicPhysicalTime {F : ScalarFamily} (h : ReflectedOSTimeData F)
    (t : ℝ) : Hilb h→L[ℂ]Hilb h :=
  intrinsicHol h (-I*(t:ℂ))

private theorem intrinsicPhysicalTime_arg {t : ℝ} : -I*(t:ℂ)∈closedHalf := by
  change 0≤(-I*(t:ℂ)).re
  simp [Complex.mul_re]

theorem intrinsicPhysicalTime_add {F : ScalarFamily} (h : ReflectedOSTimeData F) (s t : ℝ) :
    intrinsicPhysicalTime h (s+t)=intrinsicPhysicalTime h s*intrinsicPhysicalTime h t := by
  unfold intrinsicPhysicalTime
  rw [Complex.ofReal_add,mul_add]
  exact (intrinsicHol_semigroup h).2.1 _ intrinsicPhysicalTime_arg _ intrinsicPhysicalTime_arg

theorem intrinsicPhysicalTime_zero {F : ScalarFamily} (h : ReflectedOSTimeData F) :
    intrinsicPhysicalTime h 0=1 := by
  unfold intrinsicPhysicalTime
  rw [Complex.ofReal_zero,mul_zero,show (0:ℂ)=realComplex 0 by rfl,intrinsicHol_real,intrinsicT_zero]

private theorem intrinsicPhysicalTime_contract {F : ScalarFamily} (h : ReflectedOSTimeData F)
    (t : ℝ) (x : Hilb h) : ‖intrinsicPhysicalTime h t x‖≤‖x‖ :=
  ((intrinsicPhysicalTime h t).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((intrinsicHol_semigroup h).1 _ intrinsicPhysicalTime_arg))

theorem intrinsicPhysicalTime_norm {F : ScalarFamily} (h : ReflectedOSTimeData F) (t : ℝ) (x : Hilb h) :
    ‖intrinsicPhysicalTime h t x‖=‖x‖ := by
  have e : intrinsicPhysicalTime h (-t) (intrinsicPhysicalTime h t x)=x := by
    change (intrinsicPhysicalTime h (-t)*intrinsicPhysicalTime h t) x=x
    rw [←intrinsicPhysicalTime_add,neg_add_cancel,intrinsicPhysicalTime_zero]
    rfl
  apply le_antisymm (intrinsicPhysicalTime_contract h t x)
  simpa only [e] using intrinsicPhysicalTime_contract h (-t) (intrinsicPhysicalTime h t x)

theorem intrinsicPhysicalTime_inner_sub {F : ScalarFamily} (h : ReflectedOSTimeData F)
    (s t : ℝ) (u v : Hilb h) :
    inner ℂ (intrinsicPhysicalTime h s u) (intrinsicPhysicalTime h t v) =
      inner ℂ u (intrinsicPhysicalTime h (t-s) v) := by
  let U : Hilb h→ₗᵢ[ℂ]Hilb h := ⟨(intrinsicPhysicalTime h s).toLinearMap,intrinsicPhysicalTime_norm h s⟩
  have hV : U (intrinsicPhysicalTime h (t-s) v)=intrinsicPhysicalTime h t v := by
    change (intrinsicPhysicalTime h s*intrinsicPhysicalTime h (t-s)) v=_
    rw [←intrinsicPhysicalTime_add,show s+(t-s)=t by ring]
  rw [←hV]
  exact U.inner_map_map _ _

theorem intrinsicPhysicalTime_continuous {F : ScalarFamily} (h : ReflectedOSTimeData F)
    (x : Hilb h) : Continuous (fun t : ℝ => intrinsicPhysicalTime h t x) := by
  have h := (intrinsicHol_semigroup h).2.2.2.2.1 x
  exact continuousOn_univ.1 (h.comp
    (continuous_const.mul Complex.continuous_ofReal).continuousOn
    (show MapsTo (fun t : ℝ => -I*(t:ℂ)) univ closedHalf from fun t _ => intrinsicPhysicalTime_arg))

theorem intrinsicPhysicalTime_joint_continuous {F : ScalarFamily} (h : ReflectedOSTimeData F) :
    Continuous (fun p : ℝ×Hilb h => intrinsicPhysicalTime h p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  change Tendsto (fun q : ℝ×Hilb h => intrinsicPhysicalTime h q.1 q.2) (𝓝 p)
    (𝓝 (intrinsicPhysicalTime h p.1 p.2))
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hB (q : ℝ×Hilb h) :
      ‖intrinsicPhysicalTime h q.1 q.2-intrinsicPhysicalTime h p.1 p.2‖ ≤
        ‖q.2-p.2‖+‖intrinsicPhysicalTime h q.1 p.2-intrinsicPhysicalTime h p.1 p.2‖ := by
    rw [←sub_add_sub_cancel (intrinsicPhysicalTime h q.1 q.2) (intrinsicPhysicalTime h q.1 p.2)]
    refine (norm_add_le _ _).trans_eq ?_
    rw [←map_sub,intrinsicPhysicalTime_norm]
  have hF : Continuous (fun q : ℝ×Hilb h => ‖q.2-p.2‖+
       ‖intrinsicPhysicalTime h q.1 p.2-intrinsicPhysicalTime h p.1 p.2‖) :=
    (continuous_snd.sub continuous_const).norm.add
      (((intrinsicPhysicalTime_continuous h p.2).comp continuous_fst).sub continuous_const).norm
  apply squeeze_zero (fun _ => norm_nonneg _) hB
  simpa using (hF.continuousAt (x:=p)).tendsto

#print axioms intrinsicPhysicalTime_joint_continuous
#print axioms intrinsicPhysicalTime_inner_sub
end OSWPointJetsComplex
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology InnerProductSpace BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open OSWActualAngleSolid OSWPhysicalChartGlue OSWFullFirstGap
namespace OSWPointJetsComplex
open OSWAbsoluteNormalization

private theorem independentCutTime_mem_positive {m n : ℕ} {l : Fin m→ℂ}
    {r : Fin n→ℂ} {c : ℂ} (hl : l∈positiveProductTube m) (hc : 0<c.re)
    (hr : r∈positiveProductTube n) :
    independentCutTime l c r∈positiveProductTube (m+(n+1)) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [independentCutTime,Fin.append_left]
    change 0<(starRingEnd ℂ (l j.rev)).re
    simpa only [Complex.conj_re] using hl j.rev
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [independentCutTime,Fin.append_right,Fin.cons_zero] using hc
    · simpa only [independentCutTime,Fin.append_right,Fin.cons_succ] using hr j

/-- Algebraic inverse of the cut in genuine independent packet
coordinates. The spatial anchor of each packet is retained. -/
theorem actual_mixed_native_packets_formula {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (K : TemperedSchwingerTimeTube F) (W : NativeWholeTimeStates h K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h t x)
    {m n : ℕ} (p : PacketSpace m) (q : PacketSpace n)
    {l : Fin m→ℂ} {r : Fin n→ℂ} {c : ℂ}
    (hl : l∈positiveProductTube m) (hc : 0<c.re) (hr : r∈positiveProductTube n) :
    K.eval (m+(n+1)) (independentCutTime l c r) (independentCutSpace p.2 (q.1-p.1) q.2) =
      fullGap h.reflectedTimeData (fun a => W.val m a p l) (fun b => W.val n b q r) c := by
  let j : TimeCut (m+(n+1)) := ⟨m,n,rfl⟩
  let x := independentCutSpace p.2 (q.1-p.1) q.2
  let z := independentCutTime l c r
  have hz : z∈positiveProductTube (m+(n+1)) := independentCutTime_mem_positive hl hc hr
  have hXL : j.leftSpace x=p.2 := by
    funext i
    simp only [j,TimeCut.leftSpace,x,independentCutSpace,Fin.cast_eq_self,Fin.append_left,Fin.rev_rev,neg_neg]
  have hXR : j.rightSpace x=q.2 := by
    funext i
    simp only [j,TimeCut.rightSpace,x,independentCutSpace,Fin.cast_eq_self,Fin.append_right,Fin.cons_succ]
  have hXC : j.middleSpace x=q.1-p.1 := by
    simp only [j,TimeCut.middleSpace,x,independentCutSpace,Fin.cast_eq_self,Fin.append_right,Fin.cons_zero]
  have hL : j.leftGapCLM (conjugateTuple _ z)=l := by
    funext i
    change (starRingEnd ℂ) (independentCutTime l c r (Fin.castAdd (n+1) i.rev))=l i
    rw [independentCutTime,Fin.append_left,Fin.rev_rev]
    exact star_star (l i)
  have hR : j.rightGapCLM z=r := by
    funext i
    simp only [j,TimeCut.rightGapCLM,ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply,
      Fin.cast_eq_self,z,independentCutTime,Fin.append_right,Fin.cons_succ]
  have hC : j.middleGapCLM z=c := by
    simp only [j,TimeCut.middleGapCLM,ContinuousLinearMap.proj_apply,
      Fin.cast_eq_self,z,independentCutTime,Fin.append_right,Fin.cons_zero]
  change K.eval _ z x=_
  rw [actual_whole_tube_mixed_cut h K W hTrace j x p.1 hz]
  unfold actualMixedCenterValue
  rw [hL,hR,hC,hXL,hXR,hXC,add_sub_cancel]

/-- Taking unequal real cutoffs gives an honest mixed Hilbert
matrix element. The two real-time translates are those of the
intrinsic boundary representation. -/
theorem actual_mixed_native_packets_physical_Gram {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (K : TemperedSchwingerTimeTube F) (W : NativeWholeTimeStates h K)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h t x)
    {m n : ℕ} (p : PacketSpace m) (q : PacketSpace n)
    {l : Fin m→ℂ} {r : Fin n→ℂ} (hl : l∈positiveProductTube m) (hr : r∈positiveProductTube n)
    {a b : ℝ≥0} (ha : 0<a) (hb : 0<b) (s t : ℝ) :
    let c := realComplex a+realComplex b-I*((t-s:ℝ):ℂ)
    K.eval (m+(n+1)) (independentCutTime l c r) (independentCutSpace p.2 (q.1-p.1) q.2) =
      inner ℂ (intrinsicPhysicalTime h.reflectedTimeData s (W.val m a p l))
        (intrinsicPhysicalTime h.reflectedTimeData t (W.val n b q r)) := by
  let c := realComplex a+realComplex b-I*((t-s:ℝ):ℂ)
  have hc : c.re=(a:ℝ)+(b:ℝ) := by simp [c,realComplex,Complex.mul_re]
  have hc0 : 0<c.re := by rw [hc]; exact add_pos ha hb
  change K.eval _ (independentCutTime l c r) _=_
  rw [actual_mixed_native_packets_formula h K W hTrace p q hl hc0 hr,
    actual_fullGap_bi_anchor h.reflectedTimeData _ _
      (fun a s ha => W.advance m a s ha p l hl)
      (fun a s ha => W.advance n a s ha q r hr) ha hb hc,
    intrinsicPhysicalTime_inner_sub]
  unfold intrinsicPhysicalTime
  rw [show c-realComplex a-realComplex b= -I*((t-s:ℝ):ℂ) by dsimp [c]; ring]

#print axioms actual_mixed_native_packets_formula
#print axioms actual_mixed_native_packets_physical_Gram
end OSWPointJetsComplex
