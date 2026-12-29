module
public import TruthMines.Results.MyersPerryRigidity.CurrentPowers
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.Ring
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

/-! A signed smooth cubic factor gives a C¹ extension from the positive side.
The time-zero closure is compact. Support may meet the null face. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open UnadaptedReslicing MeasureTheory
namespace Multiplier

variable {m : Sym2Field5} {V U : Set Vec5} {s u : Scalar} {J : Current}

/-- Equal to t³ on the positive side and zero otherwise. -/
private def cutCube (t : ℝ) := (t^3 + ‖t‖^3) / 2

private theorem smooth_cube : ContDiff ℝ 1 cutCube := by
  have hc : ContDiff ℝ 1 (fun t : ℝ => ‖t‖^3) := by
    simpa using (contDiff_norm_rpow (E := ℝ) (p := (3:ℕ)) (by norm_num))
  exact ((contDiff_id.pow 3).add hc).div_const 2

private theorem cube_eq {t : ℝ} (ht : 0 < t) : cutCube t = t^3 := by
  simp only [cutCube,Real.norm_eq_abs,abs_of_pos ht]
  ring

private theorem cube_zero {t : ℝ} (ht : t ≤ 0) : cutCube t = 0 := by
  simp only [cutCube,Real.norm_eq_abs,abs_of_nonpos ht]
  ring

/-- At each point of the closed spatial section, U either coincides
locally with the entire positive side or the cutoff has already
made u zero on a neighborhood. -/
def cutoffBoundary (U : Set Vec5) (s u : Scalar) : Prop :=
  ∀ X ∈ closure (embed04CLM ⁻¹' U),
    (∀ᶠ x in 𝓝 (embed04CLM X), 0 < s x → x ∈ U) ∨
    (∀ᶠ x in 𝓝 (embed04CLM X), u x = 0)

theorem compact_extension (hk : IsCompact (closure (embed04CLM ⁻¹' U))) (J : Current) :
    HasCompactSupport (extension U J) := by
  refine HasCompactSupport.intro hk fun X hx => ?_
  exact indicator_of_notMem (fun h => hx (subset_closure h)) _

private theorem slot (U : Set Vec5) (J : Current) (i : Fin 4) (Y : Vec4) :
    extension U J Y i =
      (embed04CLM ⁻¹' U).indicator (fun Z => J (embed04CLM Z) i.succ) Y := by
  by_cases he : Y ∈ embed04CLM ⁻¹' U
  · rw [extension,indicator_of_mem he,indicator_of_mem he]
    rfl
  · rw [extension,indicator_of_notMem he,indicator_of_notMem he]
    rfl

theorem smooth_extension (h : Side m V U s)
    (hi : closure (embed04CLM ⁻¹' U) ⊆ embed04CLM ⁻¹' V)
    (ho : ∀ i, HasPower V U s 3 (fun x => J x i))
    (hb : ∀ i, cutoffBoundary U s (fun x => J x i)) :
    ContDiff ℝ 1 (extension U J) := by
  apply (contDiff_piLp 2).mpr
  intro i
  rw [contDiff_iff_contDiffAt]
  intro X
  by_cases hx : X ∈ closure (embed04CLM ⁻¹' U)
  · have hx' : embed04CLM X ∈ V := hi hx
    have hn := h.metric.ho.mem_nhds hx'
    rcases hb i.succ X hx with hside|hzero
    · obtain ⟨p,hp,he⟩ := ho i.succ
      have hc : ContDiffAt ℝ 1 (fun y => cutCube (s y) * p y) (embed04CLM X) :=
        (smooth_cube.contDiffAt.comp _ ((h.smooth.contDiffAt hn).of_le (by simp))).mul
          ((hp.contDiffAt hn).of_le (by simp))
      refine (hc.comp X embed04CLM.contDiff.contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [embed04CLM.continuous.continuousAt.eventually hside] with Y hy
      change extension U J Y i = cutCube (s (embed04CLM Y)) * p (embed04CLM Y)
      rw [slot]
      by_cases hY : Y ∈ embed04CLM ⁻¹' U
      · rw [indicator_of_mem hY,cube_eq (h.pos _ hY)]
        simpa using he hY
      · rw [indicator_of_notMem hY,cube_zero (le_of_not_gt (fun h => hY (hy h))),zero_mul]
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [embed04CLM.continuous.continuousAt.eventually hzero] with Y hy
      change extension U J Y i = 0
      rw [slot]
      by_cases hY : Y ∈ embed04CLM ⁻¹' U
      · rw [indicator_of_mem hY]
        exact hy
      · rw [indicator_of_notMem hY]
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with Y hy
    change extension U J Y i = 0
    rw [slot,indicator_of_notMem (show Y ∉ embed04CLM ⁻¹' U from
      fun h => hy (subset_closure h))]

theorem integrable_density (h : Side m V U s)
    (hk : IsCompact (closure (embed04CLM ⁻¹' U)))
    (hi : closure (embed04CLM ⁻¹' U) ⊆ embed04CLM ⁻¹' V) (hu : HasPower V U s 0 u) :
    IntegrableOn (density m u) (embed04CLM ⁻¹' U) := by
  obtain ⟨q,hq,he⟩ := hu
  have hc : ContinuousOn (density m q) (closure (embed04CLM ⁻¹' U)) :=
    ((nativeMetricDensity_smooth5 h.metric.hg h.metric.hd).continuousOn.mul hq.continuousOn).comp
      embed04CLM.continuous.continuousOn (fun _ hx => hi hx)
  have hi' : IntegrableOn (density m q) (closure (embed04CLM ⁻¹' U)) :=
    hc.integrableOn_compact hk
  apply (hi'.mono_set subset_closure).congr_fun _ (h.openSet.preimage embed04CLM.continuous).measurableSet
  intro X hx
  simp [density,he hx]

theorem cutoffBoundary.product (hb : cutoffBoundary U s u) (w : Scalar) :
    cutoffBoundary U s (fun x => w x * u x) := by
  intro X hx
  refine (hb X hx).imp_right ?_
  intro he
  filter_upwards [he] with y hy
  exact mul_eq_zero_of_right _ hy

theorem cutoffBoundary.wave (hb : cutoffBoundary U s u) (m : Sym2Field5) (R σ ψ M : Scalar)
    (i : I) : cutoffBoundary U s (fun y => current m R σ ψ M u y i) := by
  intro X hx
  refine (hb X hx).imp_right ?_
  intro he
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  have hd (j : I) : pderiv5 j u y = 0 := by
    have hp : pderiv5 j u y = pderiv5 j (fun _ => 0) y := Coordinate.partialAlong_congr_nhds basisVec5 hy j
    simpa [pderiv5,Coordinate.partialAlong] using hp
  simp [current,weighted,normalCoeff,momentum,pair,hy.self_of_nhds,hd]

theorem cutoffBoundary.transport (hb : cutoffBoundary U s u) (m : Sym2Field5)
    (L : VecField5) (R σ : Scalar) (i : I) :
    cutoffBoundary U s (fun y => transportCurrent m L R σ u y i) := by
  intro X hx
  refine (hb X hx).imp_right ?_
  intro he
  filter_upwards [he] with y hy
  simp [transportCurrent,hy]

theorem testData_of_powers (h : Side m V U s)
    (hk : IsCompact (closure (embed04CLM ⁻¹' U)))
    (hi : closure (embed04CLM ⁻¹' U) ⊆ embed04CLM ⁻¹' V)
    (ho : ∀ i, HasPower V U s 3 (fun x => J x i))
    (hb : ∀ i, cutoffBoundary U s (fun x => J x i))
    (hu : HasPower V U s 0 u) : testData m U J u :=
  ⟨smooth_extension h hi ho hb,compact_extension hk _,integrable_density h hk hi hu⟩

end Multiplier

end TruthMines.Results.MyersPerryRigidity
