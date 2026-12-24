module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealDensity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Uniform chronological gap translation and recovery in the Schwartz topology. -/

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

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalExhaustion

/-- The physical uniform positive advance is the negative of the
existing signed-gap lift applied to the constant gap vector. -/
def timeRamp (k : ℕ) (e : ℝ) : Tuples (k+1) :=
  -absoluteTimeLift k (fun _ => e)

def pushTest {k : ℕ} (e : ℝ) (f : Test (k+1)) : Test (k+1) :=
  f.compSubConstCLM ℂ (timeRamp k e)

private theorem timeRamp_continuous (k : ℕ) : Continuous (timeRamp k) :=
  ((absoluteTimeLift k).continuous.comp (continuous_pi fun _ => continuous_id)).neg

theorem timeRamp_zero (k : ℕ) : timeRamp k 0 = 0 := by
  unfold timeRamp
  rw [show (fun _ : Fin k => (0:ℝ)) = 0 from rfl,map_zero,neg_zero]

private theorem timeRamp_read (k : ℕ) (e : ℝ) :
    absoluteRead k (timeRamp k e) = (fun _ => -e,0) := by
  rw [timeRamp,map_neg,absolute_read_lift]
  simp
  rfl

theorem pushTest_tendsto {k : ℕ} (f : Test (k+1)) :
    Tendsto (fun e : ℝ => pushTest e f) (𝓝 0) (𝓝 f) := by
  have ht := (timeRamp_continuous k).tendsto (0:ℝ)
  rw [timeRamp_zero] at ht
  exact (translation_parameter_at_zero f).comp ht

theorem timeGaps_ramp {k : ℕ} (x : Tuples (k+1)) (e : ℝ) (i : Fin k) :
    timeGaps (x+timeRamp k e) i = timeGaps x i+(e:ℂ) := by
  have h := congrArg (fun z : RelativeVariables k => z.1 i)
    (show absoluteRead k (x+timeRamp k e) = absoluteRead k x + (fun _ => -e,0) by
      rw [map_add,timeRamp_read])
  change -((x+timeRamp k e) i.succ 0-(x+timeRamp k e) i.castSucc 0) =
    -(x i.succ 0-x i.castSucc 0)+ -e at h
  change (((x+timeRamp k e) i.succ 0-(x+timeRamp k e) i.castSucc 0:ℝ):ℂ) =
    ((x i.succ 0-x i.castSucc 0:ℝ):ℂ)+(e:ℂ)
  exact_mod_cast (by linarith : (x+timeRamp k e) i.succ 0-(x+timeRamp k e) i.castSucc 0 =
    x i.succ 0-x i.castSucc 0+e)

theorem spaceGaps_ramp {k : ℕ} (x : Tuples (k+1)) (e : ℝ) :
    spaceGaps (x+timeRamp k e) = spaceGaps x := by
  have h := congrArg (fun z : RelativeVariables k => z.2)
    (show absoluteRead k (x+timeRamp k e) = absoluteRead k x + (fun _ => -e,0) by
      rw [map_add,timeRamp_read])
  change spaceGaps (x+timeRamp k e) = spaceGaps x + 0 at h
  simpa only [add_zero] using h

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
  have hp : p x = x+timeRamp k (-e) := by
    change x+-timeRamp k e=x+timeRamp k (-e)
    congr 1
    unfold timeRamp
    rw [show (fun _ : Fin k => -e) = -(fun _ : Fin k => e) from rfl,map_neg,neg_neg]
  rw [hp] at hh
  have hg := congrArg Complex.re (timeGaps_ramp x (-e) i)
  simp only [timeGaps,Complex.ofReal_re,Complex.add_re] at hg
  linarith

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalExhaustion


namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalExhaustion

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
  have hRamp0 : timeRamp k 0=0 := timeRamp_zero k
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

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ChronologicalExhaustion
