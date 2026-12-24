module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Constructions
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTestFunctions
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.RealDeriv
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerCutCauchy
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerOSII
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerCutFourier
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Choose.Bounds
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerPhysicalCut
public import Mathlib.MeasureTheory.Constructions.Pi
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.TestedTranslations

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators SchwartzMap


open Set Filter
open scoped SchwartzMap ContDiff Topology

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

/-- Rotate every physical slot by the same isometry. -/
def slotRotation (n : ℕ) (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) : Tuples n ≃L[ℝ] Tuples n :=
  ContinuousLinearEquiv.piCongrRight (fun _ : Fin n => R.toContinuousLinearEquiv)

theorem slotRotation_apply {n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) (x : Tuples n) (i : Fin n) :
    slotRotation n R x i = R (x i) := rfl

/-- Actual shifted rotated absolute tuples, with no integration of an
auxiliary Euclidean anchor. -/
def chartPoint {m n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) (a : Euclidean4) (s : ℝ)
    (x : Tuples (m+n)) : Tuples (m+n) :=
  slotRotation (m+n) R x + ((fun _ => a) - shiftSecondBlock m n s)

private theorem chartPoint_left_time {m n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (a : Euclidean4) (s : ℝ) (x : Tuples (m+n)) (i : Fin m) :
    chartPoint (m := m) (n := n) R a s x (Fin.castAdd n i) 0 =
      R (x (Fin.castAdd n i)) 0 + a 0 := by
  simp [chartPoint, slotRotation_apply, shiftSecondBlock, Fin.append_left]

private theorem chartPoint_right_time {m n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (a : Euclidean4) (s : ℝ) (x : Tuples (m+n)) (i : Fin n) :
    chartPoint (m := m) (n := n) R a s x (Fin.natAdd m i) 0 =
      R (x (Fin.natAdd m i)) 0 + (a 0 - s) := by
  simp [chartPoint, slotRotation_apply, shiftSecondBlock, Fin.append_right]

theorem chartPoint_continuous {m n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) (a : Euclidean4) (s : ℝ) :
    Continuous (chartPoint (m := m) (n := n) R a s) :=
  (slotRotation (m+n) R).continuous.add continuous_const

def strictChronological {n : ℕ} (x : Tuples n) : Prop :=
  StrictMono (fun i => x i 0)

theorem strictChronological_open (n : ℕ) :
    IsOpen {x : Tuples n | strictChronological x} := by
  have ct (i : Fin n) : Continuous (fun x : Tuples n => x i 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).comp (continuous_apply i)
  have e : {x : Tuples n | strictChronological x} =
      ⋂ i : Fin n, ⋂ j : Fin n, {x | i < j → x i 0 < x j 0} := by
    ext x
    simp only [strictChronological, mem_ofPred_eq, mem_iInter, StrictMono]
  rw [e]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases hij : i < j
  · simpa only [hij, true_implies] using isOpen_lt (ct i) (ct j)
  · simp [hij]

theorem physicalCut_open (m n : ℕ) :
    IsOpen {x : Tuples (m+n) | PositiveTimeChamber (cutL x) ∧ PositiveTimeChamber (cutR x)} := by
  have hL : Continuous (cutL (m := m) (n := n)) :=
    continuous_pi fun i => timeFlip.continuous.comp (continuous_apply (Fin.castAdd n i.rev))
  have hR : Continuous (cutR (m := m) (n := n)) :=
    continuous_pi fun i => continuous_apply (Fin.natAdd m i)
  exact ((positiveChamber_open m).preimage hL).inter ((positiveChamber_open n).preimage hR)

/-- Choose an actual rotated strict cut at every time gap, with the right
block first moved backward by one quarter of the central gap. -/
theorem physicalChart_center {m n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (X : Tuples ((m+1)+(n+1))) (hX : strictChronological (slotRotation _ R X)) :
    ∃ (a : Euclidean4) (t : ℝ), 0 < t ∧
      let Y := chartPoint (m := m+1) (n := n+1) R a t X
      PositiveTimeChamber (cutL Y : Tuples (m+1)) ∧
        PositiveTimeChamber (cutR Y : Tuples (n+1)) := by
  let l := (R (X (Fin.castAdd (n+1) (Fin.last m)))) 0
  let r := (R (X (Fin.natAdd (m+1) (0 : Fin (n+1))))) 0
  have hlr : l < r := hX (show (Fin.castAdd (n+1) (Fin.last m)) <
    Fin.natAdd (m+1) (0 : Fin (n+1)) by simp [Fin.lt_def])
  let a := timeVector (-(l+r)/2)
  let s := (r-l)/4
  refine ⟨a,s,by dsimp [s]; linarith, ?_⟩
  let Y := chartPoint (m := m+1) (n := n+1) R a s X
  have hL (i : Fin (m+1)) : Y (Fin.castAdd (n+1) i) 0 =
      R (X (Fin.castAdd (n+1) i)) 0 + (-(l+r)/2) := by
    rw [chartPoint_left_time]
    dsimp [a]
    rw [timeVector_time]
  have hR (i : Fin (n+1)) : Y (Fin.natAdd (m+1) i) 0 =
      R (X (Fin.natAdd (m+1) i)) 0 + ((-(l+r)/2) - s) := by
    rw [chartPoint_right_time]
    dsimp [a]
    rw [timeVector_time]
  constructor
  · constructor
    · intro i
      change 0 < timeFlip (Y (Fin.castAdd (n+1) i.rev)) 0
      simp only [timeFlip_apply, hL, eq_self, ite_true]
      have hm : R (X (Fin.castAdd (n+1) i.rev)) 0 ≤ l :=
        hX.monotone (show (Fin.castAdd (n+1) i.rev) ≤ Fin.castAdd (n+1) (Fin.last m) from
          by simpa only [Fin.le_def, Fin.val_castAdd] using (Fin.le_last i.rev))
      linarith
    · intro i j hij
      change timeFlip (Y (Fin.castAdd (n+1) i.rev)) 0 <
        timeFlip (Y (Fin.castAdd (n+1) j.rev)) 0
      simp only [timeFlip_apply, hL, eq_self, ite_true]
      have hm := hX (show (Fin.castAdd (n+1) j.rev) < Fin.castAdd (n+1) i.rev from
        by simpa only [Fin.lt_def, Fin.val_castAdd] using (show j.rev < i.rev from Fin.rev_lt_rev.2 hij))
      change R (X (Fin.castAdd (n+1) j.rev)) 0 < R (X (Fin.castAdd (n+1) i.rev)) 0 at hm
      linarith
  · constructor
    · intro i
      change 0 < Y (Fin.natAdd (m+1) i) 0
      rw [hR]
      have hm : r ≤ R (X (Fin.natAdd (m+1) i)) 0 :=
        hX.monotone (show Fin.natAdd (m+1) (0 : Fin (n+1)) ≤ Fin.natAdd (m+1) i from
          (Fin.natAdd_le_natAdd_iff (m+1)).2 (Fin.zero_le _))
      dsimp [s]
      linarith
    · intro i j hij
      change Y (Fin.natAdd (m+1) i) 0 < Y (Fin.natAdd (m+1) j) 0
      rw [hR,hR]
      apply add_lt_add_left
      exact hX ((Fin.natAdd_lt_natAdd_iff (m+1)).2 hij)

/-- One whole compact absolute support neighbourhood whose image is inside
the true reflected positive chamber. -/
theorem physicalChart_compact_neighborhood {m n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (X : Tuples ((m+1)+(n+1))) (hX : strictChronological X)
    (hRX : strictChronological (slotRotation _ R X)) :
    ∃ (a : Euclidean4) (t : ℝ) (K : Set (Tuples ((m+1)+(n+1)))), 0 < t ∧ IsCompact K ∧
      X ∈ interior K ∧ K ⊆ {x | strictChronological x} ∧
      (∀ x ∈ K, let Y := chartPoint (m := m+1) (n := n+1) R a t x
        PositiveTimeChamber (cutL Y : Tuples (m+1)) ∧
          PositiveTimeChamber (cutR Y : Tuples (n+1))) := by
  obtain ⟨a,t,ht,ha⟩ := physicalChart_center R X hRX
  let U := {x : Tuples ((m+1)+(n+1)) | strictChronological x} ∩
    (chartPoint (m := m+1) (n := n+1) R a t) ⁻¹'
      {y | PositiveTimeChamber (cutL y : Tuples (m+1)) ∧
          PositiveTimeChamber (cutR y : Tuples (n+1))}
  have hU : IsOpen U := (strictChronological_open _).inter
    ((physicalCut_open _ _).preimage (chartPoint_continuous R a t))
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hU X (show X ∈ U from ⟨hX,ha⟩)
  let K := Metric.closedBall X (ε/2)
  have hK : K ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans he
  have hXK : X ∈ interior K :=
    (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)
      (Metric.mem_ball_self (by positivity))
  exact ⟨a,t,K,ht,isCompact_closedBall _ _,hXK,fun x hx => (hK hx).1,
    fun x hx => (hK hx).2⟩


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut

open Set Filter LineDeriv
open scoped SchwartzMap ContDiff Topology BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.TestedDirectionTranslation

/-- The genuine pullback of an absolute test to the affine reflected chart. -/
def chartTest (m n : ℕ) (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) (a : Euclidean4) (s : ℝ) :
    Test (m+n) →L[ℂ] Test (m+n) :=
  (SchwartzMap.compSubConstCLM ℂ ((fun _ : Fin (m+n) => a) - shiftSecondBlock m n s)).comp
    (rotateTest (m+n) R.symm)

theorem chartTest_at_chartPoint {m n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) (a : Euclidean4)
    (s : ℝ) (φ : Test (m+n)) (x : Tuples (m+n)) :
    chartTest m n R a s φ (chartPoint R a s x) = φ x := by
  simp only [chartTest, ContinuousLinearMap.comp_apply, SchwartzMap.compSubConstCLM_apply,
    chartPoint, add_sub_cancel_right, rotateTest_apply]
  congr 1
  funext i
  rw [slotRotation_apply, LinearIsometryEquiv.symm_apply_apply]

theorem chartTest_tsupport_subset {m n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (a : Euclidean4) (s : ℝ) {K : Set (Tuples (m+n))} (hK : IsCompact K) (φ : Test (m+n))
    (hφ : tsupport (φ : Tuples (m+n) → ℂ) ⊆ K) :
    tsupport (chartTest m n R a s φ : Tuples (m+n) → ℂ) ⊆ (chartPoint R a s) '' K := by
  apply closure_minimal _ (hK.image (chartPoint_continuous R a s)).isClosed
  intro y hy
  let c : Tuples (m+n) := (fun _ => a) - shiftSecondBlock m n s
  let x := (slotRotation (m+n) R).symm (y-c)
  have he : chartPoint (m := m) (n := n) R a s x = y := by
    change slotRotation (m+n) R ((slotRotation (m+n) R).symm (y-c)) + c = _
    rw [ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]
  have hxy : φ x ≠ 0 := by
    change chartTest m n R a s φ y ≠ 0 at hy
    rwa [← he, chartTest_at_chartPoint] at hy
  exact ⟨x, hφ (subset_tsupport _ hxy), he⟩

private theorem chartTest_advances_to_centered {m n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (a : Euclidean4) (s : ℝ) (φ : Test (m+n)) :
    (chartTest m n R a s φ).compSubConstCLM ℂ (shiftSecondBlock m n s) =
      translationTest (m+n) (-a) (rotateTest (m+n) R.symm φ) := by
  rw [chartTest, ContinuousLinearMap.comp_apply, SchwartzMap.compSubConstCLM_comp, sub_add_cancel]
  simp only [translationTest, neg_neg]

theorem direction_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : 𝓢(E,ℂ)) (a v : E) :
    ∂_{v} (φ.compSubConstCLM ℂ a) = (∂_{v} φ : 𝓢(E,ℂ)).compSubConstCLM ℂ a := by
  ext x
  have he : (φ.compSubConstCLM ℂ a : E → ℂ) = fun y => φ (y-a) := rfl
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.compSubConstCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, he, fderiv_comp_sub]

private theorem direction_rotate {n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (φ : Test n) (v : Tuples n) :
    ∂_{v} (rotateTest n R φ) = rotateTest n R (∂_{slotRotation n R v} φ) := by
  exact SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv ℂ v (slotRotation n R) φ

private theorem chartTest_direction_powers {m n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (a : Euclidean4) (s : ℝ) (v : Tuples (m+n)) (φ : Test (m+n)) (j : ℕ) :
    ((fun g : Test (m+n) => ∂_{v} g)^[j]) (chartTest m n R a s φ) =
      chartTest m n R a s
        (((fun g : Test (m+n) => ∂_{slotRotation (m+n) R.symm v} g)^[j]) φ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp only [chartTest, ContinuousLinearMap.comp_apply, direction_translate, direction_rotate]

theorem collisionFlat_of_chronological_support {n : ℕ} (φ : Test n)
    (hφ : tsupport (φ : Tuples n → ℂ) ⊆ {x | strictChronological x}) :
    CollisionFlat φ := by
  intro x hx
  obtain ⟨i,j,hij,hx⟩ := hx
  have hx' : x ∉ tsupport (φ : Tuples n → ℂ) := by
    intro hxmem
    have h := (hφ hxmem : strictChronological x)
    exact hij (h.injective (congrArg (fun y : Euclidean4 => y 0) hx))
  refine ⟨image_eq_zero_of_notMem_tsupport hx', fun j => image_eq_zero_of_notMem_tsupport ?_⟩
  exact fun hj => hx' (tsupport_iteratedFDeriv_subset j hj)

private theorem det_rotation_symm {R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4}
    (hR : LinearMap.det R.toLinearEquiv.toLinearMap = 1) :
    LinearMap.det R.symm.toLinearEquiv.toLinearMap = 1 := by
  have he : R.symm.toLinearEquiv.toLinearMap.comp R.toLinearEquiv.toLinearMap =
      LinearMap.id := by
    ext v j
    change R.symm (R v) j = v j
    rw [LinearIsometryEquiv.symm_apply_apply]
  have h := congrArg LinearMap.det he
  rw [LinearMap.det_comp, hR, mul_one, LinearMap.det_id] at h
  exact h

/-- A uniform Cauchy bound for the original absolute Schwartz distribution
along the specified geometric suffix of one oriented time cut chart. -/
theorem corrected_rotated_suffix_cauchy {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {m n : ℕ} (X : Tuples ((m+1)+(n+1))) (hX : strictChronological X)
    (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) (hR : LinearMap.det R.toLinearEquiv.toLinearMap = 1)
    (hRX : strictChronological (slotRotation _ R X)) :
    ∃ (K : Set (Tuples ((m+1)+(n+1)))) (r : ℝ) (p : ℕ) (C : ℝ),
      IsCompact K ∧ X ∈ interior K ∧ 0 < r ∧ 0 ≤ C ∧
      ∃ A : Test ((m+1)+(n+1)) →L[ℂ] 𝓢(Eucl (((m+1)+(n+1))*4),ℂ),
        ∀ (φ : Test ((m+1)+(n+1))) (j : ℕ),
          tsupport (φ : Tuples ((m+1)+(n+1)) → ℂ) ⊆ K →
          let v := slotRotation ((m+1)+(n+1)) R.symm (shiftSecondBlock (m+1) (n+1) 1)
          ‖F ((m+1)+(n+1)) (fun _ => PUnit.unit) (((fun g : Test ((m+1)+(n+1)) => ∂_{v} g)^[j]) φ)‖ ≤
            j.factorial*(C*weightedTorusCost (A φ) p)/r^j := by
  obtain ⟨a,s,K,hs,hK,hXK,hKord,hKcut⟩ := physicalChart_compact_neighborhood R X hX hRX
  let J := chartPoint (m := m+1) (n := n+1) R a s
  let K' := J '' K
  have hK' : IsCompact K' := hK.image (chartPoint_continuous R a s)
  have hK'cut : ∀ x ∈ K', PositiveTimeChamber (cutL x : Tuples (m+1)) ∧
      PositiveTimeChamber (cutR x : Tuples (n+1)) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hKcut x hx
  obtain ⟨p,C,hC,A,hA⟩ := physical_cut_tested_directional_bound h.reflectedTimeData K' hK' hK'cut
  let B := chartTest (m+1) (n+1) R a s
  refine ⟨K,s/2,p,C,hK,hXK,by linarith,hC,A.comp B,fun φ j hφ => ?_⟩
  let v := slotRotation ((m+1)+(n+1)) R.symm (shiftSecondBlock (m+1) (n+1) 1)
  let φj := ((fun g : Test ((m+1)+(n+1)) => ∂_{v} g)^[j]) φ
  have hφj : tsupport (φj : Tuples ((m+1)+(n+1)) → ℂ) ⊆ K := by
    dsimp only [φj]
    rw [← iteratedLineDerivOp_const_eq_iter_lineDerivOp]
    exact (SchwartzMap.tsupport_iteratedLineDerivOp_subset _ _).trans hφ
  have hf := collisionFlat_of_chronological_support φj (hφj.trans hKord)
  have h1 := h.rotations _ (fun _ => PUnit.unit) φj hf R.symm (det_rotation_symm hR)
  have h2 := h.translations _ (fun _ => PUnit.unit) (rotateTest _ R.symm φj)
    (collisionFlat_rotation hf R.symm) (-a)
  have hb := hA (B φ) (chartTest_tsupport_subset R a s hK φ hφ) s (s/2)
    (by linarith) (by linarith) j
  change ‖F _ (fun _ => PUnit.unit) φj‖ ≤ _
  rw [h1,h2]
  change ‖F _ (fun _ => PUnit.unit) (translationTest _ (-a) (rotateTest _ R.symm φj))‖ ≤ _
  change ‖F _ (fun _ => PUnit.unit)
      (((fun g : Test ((m+1)+(n+1)) => ∂_{shiftSecondBlock (m+1) (n+1) 1} g)^[j])
        (chartTest (m+1) (n+1) R a s φ) |>.compSubConstCLM ℂ (shiftSecondBlock (m+1) (n+1) s))‖ ≤ _ at hb
  rw [chartTest_direction_powers, chartTest_advances_to_centered] at hb
  exact hb


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut
open scoped RealInnerProductSpace
open Module Submodule TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ProperRotation

/-- Two genuine hyperplane reflections, not an assumed ability to rotate an
arbitrary chart direction to the OS time axis. -/
theorem exists_proper_isometry {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (u v : E) (h : ‖u‖ = ‖v‖) (hv : v ≠ 0) (hb : u+v ≠ 0) :
    ∃ R : E ≃ₗᵢ[ℝ] E, LinearMap.det R.toLinearEquiv.toLinearMap = 1 ∧ R u = v := by
  let R₁ := ((ℝ ∙ (u+v))ᗮ).reflection
  let R₂ := ((ℝ ∙ v)ᗮ).reflection
  have h₁ : R₁ u = -v := by
    have h' : ‖u‖ = ‖-v‖ := by simpa only [norm_neg] using h
    simpa only [R₁, sub_neg_eq_add] using reflection_sub h'
  have h₂ : R₂ v = -v := reflection_orthogonalComplement_singleton_eq_neg v
  have det₁ : LinearMap.det R₁.toLinearEquiv.toLinearMap = -1 := by
    change LinearMap.det ((ℝ ∙ (u+v))ᗮ).reflection.toLinearMap = _
    rw [det_reflection, orthogonal_orthogonal, finrank_span_singleton hb, pow_one]
  have det₂ : LinearMap.det R₂.toLinearEquiv.toLinearMap = -1 := by
    change LinearMap.det ((ℝ ∙ v)ᗮ).reflection.toLinearMap = _
    rw [det_reflection, orthogonal_orthogonal, finrank_span_singleton hv, pow_one]
  refine ⟨R₁.trans R₂, ?_, ?_⟩
  · change LinearMap.det (R₂.toLinearMap.comp R₁.toLinearMap) = _
    rw [LinearMap.det_comp, det₁, det₂]
    norm_num
  · change R₂ (R₁ u) = v
    rw [h₁, map_neg, h₂, neg_neg]

/-- Every forward tilted direction determines a genuine SO(4) chart whose
time coordinate is the normalized old Euclidean projection. -/
theorem time_rotation_from_positive_direction (v : Euclidean4) (hv : 0 < v 0) :
    ∃ R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4,
      LinearMap.det R.toLinearEquiv.toLinearMap = 1 ∧
      ∀ x : Euclidean4, R x 0 = (‖v‖⁻¹)*inner ℝ v x := by
  let e : Euclidean4 := EuclideanSpace.single 0 1
  let u : Euclidean4 := ‖v‖⁻¹ • v
  have hv' : v ≠ 0 := by
    intro hz
    simp [hz] at hv
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv'
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
  have he' : e ≠ 0 := by intro hz; simp [hz] at he
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hb : u+e ≠ 0 := by
    intro h0
    have h := congrArg (fun y : Euclidean4 => y 0) h0
    change ‖v‖⁻¹ * v 0 + e 0 = 0 at h
    have e0 : e 0 = 1 := by simp [e, EuclideanSpace.single]
    linarith [mul_pos (inv_pos.mpr hn) hv]
  obtain ⟨R,hR,heq⟩ := exists_proper_isometry u e (hu.trans he.symm) he' hb
  refine ⟨R,hR,fun x => ?_⟩
  calc
    R x 0 = inner ℝ e (R x) := by simp [e, EuclideanSpace.inner_single_left]
    _ = inner ℝ u x := by rw [← heq, R.inner_map_map]
    _ = _ := by simp [u, real_inner_smul_left]


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ProperRotation
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas

open Set Filter LineDeriv Module
open scoped ContDiff Topology BigOperators RealInnerProductSpace SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ProperRotation

/-- An actual forward frame made of the old time axis and three nearby
directions, rather than a neighbourhood in a dual parameter space. -/
private def tilt (δ : ℝ) (j : Fin 4) : Euclidean4 :=
  timeVector 1 + (if j = 0 then 0 else δ • EuclideanSpace.single j 1)

private theorem tilt_time (δ : ℝ) (j : Fin 4) : tilt δ j 0 = 1 := by
  by_cases hj : j = 0
  · simp [tilt,hj,timeVector,EuclideanSpace.single]
  · simp [tilt,hj,timeVector,EuclideanSpace.single,Ne.symm hj]

private theorem tilt_space (δ : ℝ) (i j : Fin 4) (hi : i ≠ 0) :
    tilt δ j i = if i = j then δ else 0 := by
  by_cases hj : j = 0
  · simp [tilt,hj,hi,timeVector,EuclideanSpace.single]
  · simp [tilt,hj,hi,timeVector,EuclideanSpace.single]

private theorem tilt_zero (j : Fin 4) : tilt 0 j = timeVector 1 := by
  by_cases hj : j = 0 <;> simp [tilt,hj]

private theorem tilt_continuous (j : Fin 4) : Continuous fun δ : ℝ => tilt δ j := by
  by_cases hj : j = 0
  · simpa only [tilt,ite_eq_left hj] using continuous_const (y := timeVector 1+(0:Euclidean4))
  · simp only [tilt,ite_eq_right hj]
    fun_prop

private theorem tilt_independent {δ : ℝ} (hd : δ ≠ 0) :
    LinearIndependent ℝ (tilt δ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hz (j : Fin 4) (hj : j ≠ 0) : c j = 0 := by
    have he := congrArg (PiLp.proj 2 (fun _ : Fin 4 => ℝ) j : Euclidean4 →L[ℝ] ℝ) hc
    simp only [map_sum,map_smul,smul_eq_mul, PiLp.proj_apply,tilt_space δ j _ hj] at he
    have he' : c j * δ = 0 := by
      simp only [mul_ite,mul_zero,PiLp.zero_apply] at he
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [Ne.symm hi]) (by simp)] at he
      simpa using he
    exact (mul_eq_zero.mp he').resolve_right hd
  by_cases hi : i = 0
  · subst i
    have he := congrArg (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 : Euclidean4 →L[ℝ] ℝ) hc
    simp only [map_sum,map_smul,smul_eq_mul,PiLp.proj_apply,tilt_time,mul_one,PiLp.zero_apply] at he
    rwa [Finset.sum_eq_single 0 (fun j _ hj => hz j hj) (by simp)] at he
  · exact hz i hi

private theorem inner_timeVector (x : Euclidean4) : inner ℝ (timeVector 1) x = x 0 := by
  simp [timeVector,EuclideanSpace.inner_single_left]

private theorem one_common_tilt {n : ℕ} (X : Tuples n) (hX : strictChronological X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Fin 4, StrictMono (fun i => inner ℝ (tilt δ j) (X i)) := by
  let U := ⋂ j : Fin 4, ⋂ r : Fin n, ⋂ t : Fin n,
    {δ : ℝ | r < t → inner ℝ (tilt δ j) (X r) < inner ℝ (tilt δ j) (X t)}
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro r
    apply isOpen_iInter_of_finite
    intro t
    by_cases h : r < t
    · simpa only [h,true_implies] using isOpen_lt
        ((tilt_continuous j).inner continuous_const (𝕜 := ℝ) (g := fun _ => X r))
        ((tilt_continuous j).inner continuous_const (𝕜 := ℝ) (g := fun _ => X t))
    · simp [h]
  have h0 : (0:ℝ) ∈ U := by
    simp only [U,mem_iInter,mem_ofPred_eq,tilt_zero,inner_timeVector]
    exact fun _ _ _ h => hX h
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hU 0 h0
  have hh : r/2 ∈ U := hb (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
    linarith)
  refine ⟨r/2,by positivity,?_⟩
  simpa only [U,mem_iInter,mem_ofPred_eq,StrictMono] using hh

private theorem direction_eq_norm_smul {R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4} {v : Euclidean4}
    (hR : ∀ x : Euclidean4, R x 0 = ‖v‖⁻¹*inner ℝ v x) :
    R.symm (timeVector 1) = ‖v‖⁻¹ • v := by
  have he (x : Euclidean4) :
      inner ℝ (R.symm (timeVector 1)) x = inner ℝ (‖v‖⁻¹ • v) x := by
    calc
      _ = inner ℝ (timeVector 1) (R x) := by rw [← R.inner_map_map, R.apply_symm_apply]
      _ = R x 0 := inner_timeVector _
      _ = _ := by rw [hR,real_inner_smul_left]
  let q := R.symm (timeVector 1) - ‖v‖⁻¹ • v
  have hq : inner ℝ q q = 0 := by dsimp only [q] at ⊢; rw [inner_sub_left, he, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hq)

/-- The same four physical SO(4) charts preserve all strict physical gaps,
and their actual rotated-back time axes form a full basis of E^4. -/
theorem exists_common_proper_charts {n : ℕ} (X : Tuples n) (hX : strictChronological X) :
    ∃ R : Fin 4 → (Euclidean4 ≃ₗᵢ[ℝ] Euclidean4),
      (∀ j, LinearMap.det (R j).toLinearEquiv.toLinearMap = 1 ∧
        strictChronological (slotRotation n (R j) X)) ∧
      LinearIndependent ℝ (fun j => (R j).symm (timeVector 1)) := by
  obtain ⟨δ,hδ,hδX⟩ := one_common_tilt X hX
  have hv (j : Fin 4) : 0 < tilt δ j 0 := by rw [tilt_time]; norm_num
  choose R hR hP using fun j => time_rotation_from_positive_direction _ (hv j)
  have hn (j : Fin 4) : 0 < ‖tilt δ j‖ := by
    apply norm_pos_iff.2
    intro h
    have he := congrArg (fun x : Euclidean4 => x 0) h
    rw [tilt_time] at he
    simp at he
  refine ⟨R,fun j => ⟨hR j,?_⟩,?_⟩
  · intro i k hik
    simp only [slotRotation_apply,hP]
    exact mul_lt_mul_of_pos_left (hδX j hik) (inv_pos.2 (hn j))
  · let u := fun j => Units.mk0 (‖tilt δ j‖⁻¹) (inv_ne_zero (hn j).ne')
    have he : (fun j => (R j).symm (timeVector 1)) = u • tilt δ := by
      funext j
      exact direction_eq_norm_smul (hP j)
    rw [he]
    exact (tilt_independent hδ.ne').units_smul u

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas

open Set Filter LineDeriv Module
open scoped ContDiff Topology BigOperators RealInnerProductSpace SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.TestedDirectionTranslation

/-- All columns are for actual suffix translations. The column with
slot threshold zero is an ordinary simultaneous translation. -/
def suffixColumns {n : ℕ} (u : Fin 4 → Euclidean4) (i : Fin n × Fin 4) :
    Tuples n := fun j => if i.1 ≤ j then u i.2 else 0

theorem suffixColumns_independent {n : ℕ} (u : Fin 4 → Euclidean4)
    (hu : LinearIndependent ℝ u) :
    LinearIndependent ℝ (suffixColumns (n := n) u) := by
  classical
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro c hc i
  let r := fun j : Fin n => ∑ a : Fin 4, c (j,a) • u a
  have hr (j : Fin n) : ∑ k ∈ Finset.Iic j, r k = 0 := by
    have he := congrArg (LinearMap.proj j : (Fin n → Euclidean4) →ₗ[ℝ] Euclidean4) hc
    simp only [map_sum,map_smul,LinearMap.proj_apply,Pi.zero_apply,suffixColumns,
      Fintype.sum_prod_type,smul_ite,smul_zero,Finset.sum_ite_irrel] at he
    have hf : (Finset.univ.filter (fun k : Fin n => k ≤ j)) = Finset.Iic j := by
      ext k; simp
    simpa only [Finset.sum_const_zero, ← Finset.sum_filter, hf, r] using he
  have hz (j : Fin n) : r j = 0 := by
    refine (wellFounded_lt : WellFounded ((· < ·) : Fin n → Fin n → Prop)).induction (C := fun j => r j = 0) j ?_
    intro j ih
    have he := hr j
    rw [Finset.sum_eq_single j
      (fun k hk hkj => ih k (lt_of_le_of_ne (Finset.mem_Iic.1 hk) hkj))
      (fun h => False.elim (h (Finset.mem_Iic.2 le_rfl)))] at he
    exact he
  exact hu (fun j => c (i.1,j)) (hz i.1) i.2

/-- These are a coordinate basis of the original absolute tensor test space. -/
def suffixBasis {n : ℕ} (u : Fin 4 → Euclidean4) (hu : LinearIndependent ℝ u) :
    Basis (Fin n × Fin 4) ℝ (Tuples n) :=
  basisOfLinearIndependentOfCardEqFinrank' _ (suffixColumns_independent u hu) (by
    simp [Module.finrank_pi_fintype])

@[simp] theorem suffixBasis_apply {n : ℕ} (u : Fin 4 → Euclidean4) (hu : LinearIndependent ℝ u)
    (i : Fin n × Fin 4) : suffixBasis u hu i = suffixColumns u i := by
  simp [suffixBasis]

/-- The suffix associated with the nonzero block threshold is the rotated
back OS semigroup shift, exactly (including its normalization). -/
theorem suffixColumns_eq_actual_shift {m n : ℕ} (R : Fin 4 → (Euclidean4 ≃ₗᵢ[ℝ] Euclidean4))
    (j : Fin ((m+1)+(n+1))) (hj : j.val = m+1) (a : Fin 4) :
    suffixColumns (fun i => (R i).symm (timeVector 1)) (j,a) =
      slotRotation _ (R a).symm (shiftSecondBlock (m+1) (n+1) 1) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · have hk : ¬ j ≤ Fin.castAdd (n+1) k := by
      rw [Fin.le_def,Fin.val_castAdd,hj]
      omega
    simp [suffixColumns,hk,slotRotation_apply,shiftSecondBlock,Fin.append_left]
  · have hk : j ≤ Fin.natAdd (m+1) k := by
      rw [Fin.le_def,Fin.val_natAdd,hj]
      omega
    simp [suffixColumns,hk,slotRotation_apply,shiftSecondBlock,Fin.append_right]


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas
open Set Filter LineDeriv Module
open scoped ContDiff Topology BigOperators RealInnerProductSpace SchwartzMap FourierTransform NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.TestedDirectionTranslation

private theorem continuous_physical_cost {n : ℕ}
    (B : Test n →L[ℂ] 𝓢(Eucl (n*4),ℂ)) (p : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ P : Seminorm ℂ (Test n), Continuous P ∧ ∀ φ, P φ = C * weightedTorusCost (B φ) p := by
  let S : Test n →L[ℂ] 𝓢(Eucl (n*4),ℂ) := (FourierTransform.fourierCLM ℂ (𝓢(Eucl (n*4),ℂ))).comp B
  let b : ℝ≥0 := ⟨C*(2:ℝ)^(p+2*(n*4)), by positivity⟩
  let P₁ := (SchwartzMap.seminorm ℂ 0 0).comp S.toLinearMap
  let P₂ := (SchwartzMap.seminorm ℂ (p+2*(n*4)) 0).comp S.toLinearMap
  refine ⟨b • (P₁+P₂),?_,fun φ => ?_⟩
  · have h1 : Continuous P₁ := ((schwartz_withSeminorms ℂ (Eucl (n*4)) ℂ).continuous_seminorm (0,0)).comp S.continuous
    have h2 : Continuous P₂ :=
      ((schwartz_withSeminorms ℂ (Eucl (n*4)) ℂ).continuous_seminorm (p+2*(n*4),0)).comp S.continuous
    exact (h1.add h2).const_mul (b : ℝ)
  · change (C*(2:ℝ)^(p+2*(n*4)))*_ = C*_
    unfold weightedTorusCost
    rw [mul_assoc]
    rfl

private theorem one_physical_suffix_cauchy {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {n : ℕ} (X : Tuples n) (hX : strictChronological X)
    (R : Fin 4 → (Euclidean4 ≃ₗᵢ[ℝ] Euclidean4))
    (hR : ∀ a, LinearMap.det (R a).toLinearEquiv.toLinearMap = 1 ∧
      strictChronological (slotRotation n (R a) X))
    (i : Fin n × Fin 4) :
    let v := suffixColumns (fun j => (R j).symm (timeVector 1)) i
    ∃ (K : Set (Tuples n)) (r : ℝ) (P : Seminorm ℂ (Test n)),
      IsCompact K ∧ X ∈ interior K ∧ 0 < r ∧ Continuous P ∧
      ∀ (φ : Test n) (q : ℕ), tsupport (φ : Tuples n → ℂ) ⊆ K →
        ‖F n (fun _ => PUnit.unit) (((fun f : Test n => ∂_{v} f)^[q]) φ)‖ ≤
          (q.factorial : ℝ) * P φ / r^q := by
  intro v
  obtain ⟨j,a⟩ := i
  by_cases hj : j.val = 0
  · let T := F n (fun _ => PUnit.unit)
    let P := (normSeminorm ℂ ℂ).comp T.toLinearMap
    obtain ⟨ε,hε,hεX⟩ := Metric.isOpen_iff.mp (strictChronological_open n) X hX
    let K := Metric.closedBall X (ε/2)
    have hK : K ⊆ {x | strictChronological x} :=
      (Metric.closedBall_subset_ball (by linarith)).trans hεX
    have hXK : X ∈ interior K :=
      (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)
        (Metric.mem_ball_self (by positivity))
    refine ⟨K,1,P,isCompact_closedBall _ _,hXK,zero_lt_one,continuous_norm.comp T.continuous,
      fun φ q hφ => ?_⟩
    by_cases hq : q = 0
    · subst q
      simp only [Function.iterate_zero,id_eq,Nat.factorial_zero,Nat.cast_one,one_mul,pow_zero,div_one]
      exact le_rfl
    · have hp := collisionFlat_of_chronological_support φ (hφ.trans hK)
      have hv : v = fun _ : Fin n => (R a).symm (timeVector 1) := by
        funext k
        change (if j ≤ k then (R a).symm (timeVector 1) else 0) = _
        exact ite_eq_left (by simp [Fin.le_def,hj])
      rw [hv, corrected_tested_global_direction_zero h φ hp (fun _ => PUnit.unit)
        ((R a).symm (timeVector 1)) (Nat.pos_of_ne_zero hq), norm_zero]
      positivity
  · obtain ⟨m,k,hn,hj'⟩ : ∃ m k : ℕ, n = (m+1)+(k+1) ∧ j.val = m+1 := by
      refine ⟨j.val-1,n-j.val-1,?_ ,?_⟩ <;> omega
    subst n
    obtain ⟨K,r,p,C,hK,hXK,hr,hC,B,hB⟩ := corrected_rotated_suffix_cauchy h X hX
      (R a) (hR a).1 (hR a).2
    obtain ⟨P,hP,hφP⟩ := continuous_physical_cost B p C hC
    refine ⟨K,r,P,hK,hXK,hr,hP,fun φ q hφ => ?_⟩
    simpa only [v,suffixColumns_eq_actual_shift R j hj' a,hφP] using hB φ q hφ

/-- One common neighbourhood, one continuous seminorm and one exponential
base control every pure derivative in an actual basis of absolute slots.
Neither the cut nor the derivative order changes the allowed test. -/
theorem corrected_all_suffix_Cauchy {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {n : ℕ} (X : Tuples n) (hX : strictChronological X) :
    ∃ (b : Basis (Fin n × Fin 4) ℝ (Tuples n))
      (K : Set (Tuples n)) (A : ℝ) (P : Seminorm ℂ (Test n)),
      IsCompact K ∧ X ∈ interior K ∧ 1 ≤ A ∧ Continuous P ∧
      ∀ (i : Fin n × Fin 4) (φ : Test n) (q : ℕ), tsupport (φ : Tuples n → ℂ) ⊆ K →
        ‖F n (fun _ => PUnit.unit) (((fun f : Test n => ∂_{b i} f)^[q]) φ)‖ ≤
          (q.factorial : ℝ) * P φ * A^q := by
  classical
  obtain ⟨R,hR,hI⟩ := exists_common_proper_charts X hX
  let b : Basis (Fin n × Fin 4) ℝ (Tuples n) :=
    suffixBasis (fun j => (R j).symm (timeVector 1)) hI
  choose K r P hK hXK hr hP hbound using fun i => one_physical_suffix_cauchy h X hX R hR i
  let J := Metric.closedBall X 1 ∩ ⋂ i, K i
  have hJ : IsCompact J :=
    (isCompact_closedBall X 1).inter_right (isClosed_iInter fun i => (hK i).isClosed)
  have hXJ : X ∈ interior J := by
    apply (interior_maximal (t := Metric.ball X 1 ∩ ⋂ i, interior (K i)) ?_
      (Metric.isOpen_ball.inter (isOpen_iInter_of_finite fun i => isOpen_interior)))
    · exact ⟨Metric.mem_ball_self zero_lt_one,mem_iInter.2 hXK⟩
    · intro x hx
      simp only [J,mem_inter_iff,mem_iInter] at hx ⊢
      exact ⟨Metric.ball_subset_closedBall hx.1, fun i => interior_subset (hx.2 i)⟩
  let Q := ∑ i, P i
  have hsum (I : Finset (Fin n × Fin 4)) (φ : Test n) :
      (∑ i ∈ I, P i) φ = ∑ i ∈ I, P i φ := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih => simp [Finset.sum_insert,hi,ih]
  let A := 1 + ∑ i, (r i)⁻¹
  have hA : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hr i).le)
  refine ⟨b,J,A,Q,hJ,hXJ,hA,?_ ,fun i φ q hφ => ?_⟩
  · have he : (Q : Test n → ℝ) = fun φ => ∑ i, P i φ := funext (hsum Finset.univ)
    rw [he]
    exact continuous_finsetSum _ (fun i _ => hP i)
  · have hv : b i = suffixColumns (fun j => (R j).symm (timeVector 1)) i := by simp [b]
    have hφ' : tsupport (φ : Tuples n → ℂ) ⊆ K i :=
      fun x hx => mem_iInter.1 (hφ hx).2 i
    rw [hv]
    refine (hbound i φ q hφ').trans ?_
    rw [div_eq_mul_inv,← inv_pow]
    have hp : P i φ ≤ Q φ := by
      change P i φ ≤ (∑ j, P j) φ
      rw [hsum]
      exact Finset.single_le_sum (fun j _ => apply_nonneg (P j) φ) (Finset.mem_univ i)
    have hrA : (r i)⁻¹ ≤ A := by
      apply (Finset.single_le_sum (fun j _ => inv_nonneg.mpr (hr j).le) (Finset.mem_univ i)).trans
      exact le_add_of_nonneg_left zero_le_one
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity))
      (pow_le_pow_left₀ (inv_nonneg.mpr (hr i).le) hrA _)
      (pow_nonneg (inv_nonneg.mpr (hr i).le) q)
      (mul_nonneg (by positivity) (apply_nonneg Q φ))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas
