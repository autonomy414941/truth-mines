module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalFlatTaylor
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.CompactCutoff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.EverywherePos

/-! OS II equation (4.4) on full chronological-flat Schwartz tests, with absolute integrability. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology SchwartzMap BigOperators ContDiff NNReal ENNReal InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalFlatTaylor
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalExhaustion
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.CompactCutoff

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalExhaustion
open Set Filter MeasureTheory
open scoped Topology BigOperators SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalFlatTaylor

private theorem adjacent_gap_bounds {k : ℕ} (x : Tuples (k+1)) :
    ‖spaceGaps x‖ ≤ 2*‖x‖ ∧
      ∀ i : Fin k, x i.succ 0-x i.castSucc 0 ≤ 2*‖x‖ := by
  have h := ((absoluteRead k).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (absolute_gap_read_norm k) (norm_nonneg x))
  change ‖((fun i : Fin k => -(x i.succ 0-x i.castSucc 0)),spaceGaps x)‖ ≤ 2*‖x‖ at h
  rw [Prod.norm_def] at h
  refine ⟨(le_max_right _ _).trans h,fun i => ?_⟩
  have hi := (norm_le_pi_norm (fun i : Fin k => -(x i.succ 0-x i.castSucc 0)) i).trans
    ((le_max_left _ _).trans h)
  simpa only [Real.norm_eq_abs,abs_neg] using
    (le_abs_self (x i.succ 0-x i.castSucc 0)).trans (by simpa only [Real.norm_eq_abs,abs_neg] using hi)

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
        add_le_add ((adjacent_gap_bounds x).2 i) he.2
      have hTotal := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun i _ => hgB i)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hTotal
      dsimp [P]
      nlinarith [norm_nonneg x,show (0:ℝ) ≤ k by positivity]
    have hSpace : 1+‖spaceGaps y‖ ≤ 2*P := by
      rw [show spaceGaps y = spaceGaps x from spaceGaps_ramp x e]
      dsimp [P]
      linarith [(adjacent_gap_bounds x).1]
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

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalExhaustion

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalExhaustion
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
  have h0 : timeRamp k 0 = 0 := timeRamp_zero k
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

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalExhaustion

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalExhaustion

/-- The full chronological Schwartz integral, not just the compact
formula of the real analytic stage. -/
theorem corrected_OS_exact_ordered_distribution {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {k : ℕ} (f : Test (k+1)) (hf : ChronologicalFlat f) :
    Integrable (fun X : Tuples (k+1) => actualRealSchwinger h (relativeTimes X) (spaceGaps X)*f X) ∧
      F (k+1) (fun _ => PUnit.unit) f =
        ∫ X : Tuples (k+1), actualRealSchwinger h (relativeTimes X) (spaceGaps X)*f X := by
  obtain ⟨M,B,A,C,_,hA,hC,hBound⟩ := actualRealSchwinger_growth h
  let D := correctedPhysicalDensity h (k+1)
  have hD : (fun X => actualRealSchwinger h (relativeTimes X) (spaceGaps X)*f X) =
      fun X => D X*f X := by
    funext X
    rw [← physicalDensity_eq_real_schwinger]
  rw [hD]
  have hDm : Measurable D := correctedPhysicalDensity_measurable h (k+1)
  have hDc (X : Tuples (k+1)) (hX : StrictMono (fun i => X i 0)) :
      ContinuousAt D X := correctedPhysicalDensity_continuousAt h hX
  let a := A*C^k*(k.factorial:ℝ)^B
  have ha : 0≤a := by dsimp [a]; positivity
  have hDG (X : Tuples (k+1)) (hX : StrictMono (fun j => X j 0)) :
      ‖D X‖ ≤ a*((1+‖spaceGaps X‖)*(1+∑ i : Fin k, (X i.succ 0-X i.castSucc 0))*
        (1+∑ i : Fin k, (X i.succ 0-X i.castSucc 0)⁻¹))^(M*k) := by
    have ht := (chronological_iff_positive_relativeTimes X).mp hX
    dsimp only [D]
    rw [physicalDensity_eq_real_schwinger]
    simpa only [relativeActualGrowthFactor,relativeTimes,timeGaps,Complex.ofReal_re,a] using
      hBound k (relativeTimes X) (spaceGaps X) ht
  apply exact_chronological_testing_of_real_density (q := M*k) f hf
    (F (k+1) (fun _ => PUnit.unit)) D hDm hDc ha hDG
  intro g e he hgs
  have hOrd : tsupport (g : Tuples (k+1) → ℂ) ⊆ {X | strictChronological X} := by
    intro X hX
    change StrictMono (fun j => X j 0)
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    linarith [hgs X hX i]
  have hgFlat := chronologicalFlat_of_tsupport g hOrd
  obtain ⟨bound,hBI,hDom⟩ := real_density_uniform_ramp_dominator g hgFlat D ha hDG
  have h0 : timeRamp k 0 = 0 := timeRamp_zero k
  have hInt : Integrable (fun X => D X*g X) := by
    apply hBI.mono' (hDm.mul g.continuous.measurable).aestronglyMeasurable
    filter_upwards [] with X
    simpa only [h0,add_zero,Pi.mul_apply] using hDom 0 (by simp) X
  apply TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.CompactCutoff.compact_density_exhaust
    (F (k+1) (fun _ => PUnit.unit)) D hDm g hInt
  intro q hqc hqg
  change F (k+1) (fun _ => PUnit.unit) q = _
  rw [actualRealSchwinger_compact h q hqc (hqg.trans hOrd)]
  apply integral_congr_ae
  filter_upwards [] with X
  rw [← physicalDensity_eq_real_schwinger]

theorem corrected_OS_real_slice {F : ScalarFamily} (h : ScalarOSAnalyticInput F) :
    (∀ (k : ℕ) (f : Test (k+1)), ChronologicalFlat f →
      Integrable (fun X : Tuples (k+1) => actualRealSchwinger h (relativeTimes X) (spaceGaps X)*f X) ∧
        F (k+1) (fun _ => PUnit.unit) f =
          ∫ X : Tuples (k+1), actualRealSchwinger h (relativeTimes X) (spaceGaps X)*f X) ∧
    ∃ (M B : ℕ) (A C : ℝ), 0<M ∧ 0<A ∧ 0<C ∧
      ∀ (k : ℕ) (t : Fin k→ℝ) (x : Fin k→SpatialGap), (∀ i,0<t i) →
        ‖actualRealSchwinger h t x‖ ≤ A*C^k*(k.factorial:ℝ)^B*(relativeActualGrowthFactor t x)^(M*k) :=
  ⟨fun _ f hf => corrected_OS_exact_ordered_distribution h f hf, actualRealSchwinger_growth h⟩

/-- The exact full ordered Schwartz representation of one primitive
OS family: its ambient extension, canonical analytic real representative,
zero extension, all-degree trace and growth, and uniqueness on the
relative chronological chamber. -/
structure PrimitiveOSRealSliceData (S : FlatScalarFamily) {F : ScalarFamily}
    (h : ScalarOSAnalyticInput F) : Prop where
  extension : ∀ n w (f : collisionFlatSpace n), F n w f.val = S n f
  analytic : ∀ k, AnalyticOnNhd ℝ
    (fun w : (Fin k→ℝ)×(Fin k→SpatialGap) => actualRealSchwinger h w.1 w.2)
    (positiveRealCutoffs k ×ˢ (univ : Set (Fin k→SpatialGap)))
  zero : ∀ k (t : Fin k→ℝ) (x : Fin k→SpatialGap),
    t ∉ positiveRealCutoffs k → actualRealSchwinger h t x = 0
  trace : ∀ (k : ℕ) (f : Test (k+1)) (hf : ChronologicalFlat f),
    Integrable (fun X : Tuples (k+1) => actualRealSchwinger h (relativeTimes X) (spaceGaps X)*f X) ∧
    S (k+1) ⟨f,hf.collisionFlat⟩ =
      ∫ X : Tuples (k+1), actualRealSchwinger h (relativeTimes X) (spaceGaps X)*f X
  growth : ∃ (M B : ℕ) (A C : ℝ), 0<M ∧ 0<A ∧ 0<C ∧
      ∀ (k : ℕ) (t : Fin k→ℝ) (x : Fin k→SpatialGap), (∀ i,0<t i) →
        ‖actualRealSchwinger h t x‖ ≤ A*C^k*(k.factorial:ℝ)^B*(relativeActualGrowthFactor t x)^(M*k)
  unique : ∀ (k : ℕ) (g : Eucl (k*4) → ℂ), ContinuousOn g (relativeChronological k) →
    (∀ (f : Test (k+1)), HasCompactSupport (f : Tuples (k+1) → ℂ) →
      ∀ hs : tsupport (f : Tuples (k+1) → ℂ) ⊆ {x | strictChronological x},
        S (k+1) ⟨f,collisionFlat_of_chronological_support f hs⟩ =
        ∫ x : Tuples (k+1), g (canonicalAbsoluteCoords k (relativeIncrement (relativeTimes x) (spaceGaps x)))*f x) →
    EqOn g (relativeDensity (canonicalRealDensity h (k+1))) (relativeChronological k)

/-- Primitive collision-flat OS data, without an assumed analytic or
tempered representative, have an exact all-Schwartz chronological real
trace with genuine all-degree TE0 bounds and canonical uniqueness. -/
theorem primitive_OS_real_slice {S : FlatScalarFamily} (hS : FlatScalarOSAnalyticInput S) :
    ∃ (F : ScalarFamily) (h : ScalarOSAnalyticInput F), PrimitiveOSRealSliceData S h := by
  obtain ⟨F,hF,h⟩ := hS.exists_tempered_extension
  obtain ⟨hTrace,hGrowth⟩ := corrected_OS_real_slice h
  refine ⟨F,h,⟨hF,actualRealSchwinger_analytic h,fun k t x ht => actualRealSchwinger_zero h t x ht,
    ?_,hGrowth,?_⟩⟩
  · intro k f hf
    rw [← hF (k+1) (fun _ => PUnit.unit) ⟨f,hf.collisionFlat⟩]
    exact hTrace k f hf
  · intro k g hg hG
    apply primitive_OS_A0_unique (S:=S) hg
      (relativeDensity_analytic (canonicalRealDensity_analytic h (k+1))).continuousOn hG
    intro f hc hs
    rw [← hF (k+1) (fun _ => PUnit.unit) ⟨f,collisionFlat_of_chronological_support f hs⟩]
    exact actualRealSchwinger_compact h f hc hs

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
