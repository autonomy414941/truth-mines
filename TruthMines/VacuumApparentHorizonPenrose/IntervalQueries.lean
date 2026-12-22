module

public import TruthMines.VacuumApparentHorizonPenrose.GraphBounds
public import TruthMines.VacuumApparentHorizonPenrose.PolynomialEnclosure

/-!
# The precise local queries discharged by the verifier

All spatial values in these tests are free box variables. In the graph collar
the field S simplifies to an affine function of B. Consequently the radial
slope is obtained by applying a derivative in the five state variables to the
explicit right hand side. No query needs to evaluate the true trajectory.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces


namespace Enclosure

structure CoreQueries (ρ : ℝ) (y : AxVec5) : Prop where
  outer_r : ρ = (7 / 2) → 9 / 2 < y 0
  outer_v : ρ = (7 / 2) → 9 / 10 < y 1 ∧ y 1 < 1
  outer_b : ρ = (7 / 2) → -59 / 20 < y 4 ∧ y 4 < -9 / 4
  outer_d : ρ = (7 / 2) → ((y 0) ^ 4 * y 2) ^ 2 < (1 / 1000 : ℝ) ^ 2
  outer_q : ρ = (7 / 2) → ((y 0) ^ 3 * y 3) ^ 2 < (11 : ℝ) ^ 2
  outer_M : ρ = (7 / 2) → 2 * axHawkingMass (y 0) (y 1) (y 2) (y 3) +
    (1 / 10000) / y 0 < 38551 / 100000
  inner_r : ρ = (-3) → 23 / 10 < y 0
  inner_v : ρ = (-3) → 9 / 10 < -y 1 ∧ -y 1 < 1
  inner_b : ρ = (-3) → -59 / 20 < -y 4 ∧ -y 4 < -9 / 4
  inner_d : ρ = (-3) → ((y 0) ^ 4 * y 2) ^ 2 < (1 / 1000 : ℝ) ^ 2
  inner_q : ρ = (-3) → ((y 0) ^ 3 * y 3) ^ 2 < (1 : ℝ) ^ 2
  inner_M : ρ = (-3) → 2 * axHawkingMass (y 0) (y 1) (y 2) (y 3) +
    (1 / 10000) / y 0 < 2 / 5
  round_sphere_core : ρ ∈ Icc (-2 / 5 : ℝ) (7 / 2) →
    1 / 50 ≤ 2 * y 1 / y 0 + y 3 + min 0 (y 2)
  horizon_band_r : ρ ∈ Icc (-40962 / 100000 : ℝ) (-4082 / 10000) → 39655 / 100000 ≤ y 0

def localS (y : AxVec5) : ℝ := 36 / 25 - 14 / 5 * y 4

def localTilt (y : AxVec5) (u v : ℝ) := (1 - u ^ 2) * v ^ 2 / (y 0) ^ 2

def localTrace (y : AxVec5) (u v : ℝ) : ℝ :=
  let z := localTilt y u v
  let a := axA0 (y 2) (y 3) (y 4) (localS y) + axA2 (y 4) (localS y) * y 2 * u ^ 2
  let c := (y 3 + localS y * y 2 + (y 2 - localS y * y 2) * u ^ 2) / 2
  y 3 + y 2 * u ^ 2 + (z * (a - c) - 2 * (1 - u ^ 2) * u * v * y 4 * y 2 / y 0) / (1 + z)

def localRhs (y : AxVec5) (u v : ℝ) : ℝ :=
  let z := localTilt y u v
  (2 + 3 * z) * y 1 * y 0 + u * v * z +
    (y 0) ^ 2 * Real.sqrt (1 + z) ^ 3 * localTrace y u v

structure GraphQueries (ρ : ℝ) (y : AxVec5) : Prop where
  control : 39 / 20 < y 4
  slope : ∀ u ∈ Icc (-9 / 8 : ℝ) (9 / 8), ∀ v ∈ slopeBand,
    0 < localTrace y u v ∧
    ∃ J : AxVec5 →L[ℝ] ℝ, HasFDerivAt (fun Z => localRhs Z u v) J y ∧
      0 < J (rhs ρ y) ∧ (ρ ∈ graphBand → |J (rhs ρ y) - 1| ≤ 3 / 20)
  tilt : ρ ∈ graphBand → ∀ u ∈ Icc (0 : ℝ) (9 / 8), ∀ v ∈ slopeBand,
    ∃ D : ℝ, HasDerivAt (localRhs y u) D v ∧ |D| ≤ 17 / 100
  residual : ∀ u ∈ Icc (0 : ℝ) (9 / 8), seedF u = ρ →
    |localRhs y u (seedV u) - seedL u| ≤ 1 / 1500000

def queries (ρ : ℝ) (y : AxVec5) : Prop :=
  CoreQueries ρ y ∧ (ρ ∈ graphCollar → GraphQueries ρ y)

def MeetsQueries : Prop :=
  ∀ ρ ∈ Icc (-3 : ℝ) (7 / 2), coreBox (axState ρ) ∧ queries ρ (axState ρ)

theorem MeetsQueries.core_bounds (h : MeetsQueries) : AxisymmetricCoreBounds where
  core_box := fun ρ hρ => (h ρ hρ).1
  outer_r := (h (7 / 2) (by norm_num)).2.1.outer_r rfl
  outer_v := (h (7 / 2) (by norm_num)).2.1.outer_v rfl
  outer_b := (h (7 / 2) (by norm_num)).2.1.outer_b rfl
  outer_d := (h (7 / 2) (by norm_num)).2.1.outer_d rfl
  outer_q := (h (7 / 2) (by norm_num)).2.1.outer_q rfl
  outer_M := (h (7 / 2) (by norm_num)).2.1.outer_M rfl
  inner_r := (h (-3) (by norm_num)).2.1.inner_r rfl
  inner_v := (h (-3) (by norm_num)).2.1.inner_v rfl
  inner_b := (h (-3) (by norm_num)).2.1.inner_b rfl
  inner_d := (h (-3) (by norm_num)).2.1.inner_d rfl
  inner_q := (h (-3) (by norm_num)).2.1.inner_q rfl
  inner_M := (h (-3) (by norm_num)).2.1.inner_M rfl
  round_sphere_core := fun ρ hρ =>
    (h ρ (by constructor <;> linarith [hρ.1,hρ.2])).2.1.round_sphere_core hρ
  horizon_band_r := fun ρ hρ =>
    (h ρ (by constructor <;> linarith [hρ.1,hρ.2])).2.1.horizon_band_r hρ

private lemma seed_bounds {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (9 / 8)) :
    seedF u ∈ Icc (-4102 / 10000) (-4078 / 10000) ∧ |seedV u| ≤ 35 / 10000 := by
  constructor
  · unfold seedF
    constructor <;> linarith only [pow_nonneg hu.1 2, pow_nonneg hu.1 4, pow_nonneg hu.1 6,
      pow_le_pow_left₀ hu.1 hu.2 2,pow_le_pow_left₀ hu.1 hu.2 4,pow_le_pow_left₀ hu.1 hu.2 6]
  · unfold seedV
    rw [abs_le]
    constructor <;> linarith only [hu.1,hu.2,pow_nonneg hu.1 3,pow_nonneg hu.1 5,
      pow_le_pow_left₀ hu.1 hu.2 3,pow_le_pow_left₀ hu.1 hu.2 5]

private lemma in_core {ρ : ℝ} (hρ : ρ ∈ graphCollar) : ρ ∈ Icc (-3 : ℝ) (7 / 2) :=
  ⟨by linarith [hρ.1], by linarith [hρ.2]⟩

private lemma in_collar {ρ : ℝ} (hρ : ρ ∈ graphBand) : ρ ∈ graphCollar :=
  ⟨hρ.1,by linarith [hρ.2]⟩

private lemma MeetsQueries.control (h : MeetsQueries) {ρ : ℝ} (hρ : ρ ∈ graphCollar) :
    ∀ᶠ t in 𝓝 ρ, axS t = localS (axState t) := by
  have hb := ((h ρ (in_core hρ)).2.2 hρ).control
  have ht : ρ < -11 / 50 := by linarith [hρ.2]
  filter_upwards [contDiff_axB.continuous.continuousAt.eventually (lt_mem_nhds hb),
    gt_mem_nhds ht] with t ht' hb'
  exact axSCtrl_eq_inner_tail hb'.le ht'.le

private lemma trace_identity {z : ℝ} (hz : 1 + z ≠ 0) (u d q s a w : ℝ) :
    (z * a - w + ((q + s * d) / 2 + (d - s * d) / 2 * u ^ 2)) / (1 + z) +
      ((q - s * d) / 2 + ((q + s * d) / 2 + (d - s * d) / 2 - (q - s * d) / 2) * u ^ 2) =
    q + d * u ^ 2 + (z * (a - (q + s * d + (d - s * d) * u ^ 2) / 2) - w) / (1 + z) := by
  field_simp
  ring

private lemma tilt_ne {ρ u v : ℝ} (hr : 1 / 10 < axR ρ)
    (hu : u ∈ Icc (-9 / 8 : ℝ) (9 / 8)) (hv : |v| < 1 / 100) :
    1 + axTilt ρ u v ≠ 0 := by
  have hw : -(1 : ℝ) ≤ 1 - u ^ 2 := by nlinarith [hu.1,hu.2]
  have hv2 := pow_le_pow_left₀ (abs_nonneg v) hv.le 2
  rw [sq_abs] at hv2
  have hrp : 0 < axR ρ := by linarith
  apply ne_of_gt
  unfold axTilt
  rw [add_comm, ← neg_lt_iff_pos_add, lt_div_iff₀ (sq_pos_of_pos hrp)]
  nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg v),
    pow_le_pow_left₀ (by norm_num) hr.le 2]

private lemma small_slope {v : ℝ} (hv : v ∈ slopeBand) : |v| < 1 / 100 :=
  abs_lt.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩

private lemma trace_eq {ρ u v : ℝ} (he : axS ρ = localS (axState ρ))
    (hz : 1 + axTilt ρ u v ≠ 0) :
    axGraphTrace ρ u v = localTrace (axState ρ) u v := by
  unfold axGraphTrace
  rw [he]
  exact trace_identity hz u (axD ρ) (axQ0 ρ) (localS (axState ρ))
    (axA0 (axD ρ) (axQ0 ρ) (axB ρ) (localS (axState ρ)) +
      axA2 (axB ρ) (localS (axState ρ)) * axD ρ * u ^ 2)
    (2 * (1 - u ^ 2) * u * v * axB ρ * axD ρ / axR ρ)

private lemma rhs_eq {ρ u v : ℝ} (he : axS ρ = localS (axState ρ))
    (hz : 1 + axTilt ρ u v ≠ 0) :
    axGraphRhs ρ u v = localRhs (axState ρ) u v := by
  unfold axGraphRhs
  simp only [trace_eq he hz]
  rfl

private lemma MeetsQueries.r_lower (h : MeetsQueries) {ρ : ℝ} (ht : ρ ∈ graphCollar) :
    1 / 10 < axR ρ :=
  lt_of_lt_of_le (by norm_num : (1 : ℝ) / 10 < 7 / 50) (h ρ (in_core ht)).1.1

private lemma MeetsQueries.radial (h : MeetsQueries) {ρ u v : ℝ}
    (hρ : ρ ∈ graphCollar) (hu : u ∈ Icc (-9 / 8 : ℝ) (9 / 8)) (hv : v ∈ slopeBand) :
    0 < axGraphTrace ρ u v ∧ ∃ D : ℝ, HasDerivAt (fun x => axGraphRhs x u v) D ρ ∧
      0 < D ∧ (ρ ∈ graphBand → |D - 1| ≤ 3 / 20) := by
  obtain ⟨hbox,_,hg⟩ := h ρ (in_core hρ)
  obtain ⟨ht,J,hJ,hp,hr⟩ := (hg hρ).slope u hu v hv
  have he := h.control hρ
  have hr0 := h.r_lower hρ
  refine ⟨by rwa [trace_eq he.self_of_nhds (tilt_ne hr0 hu (small_slope hv))],_,?_,hp,hr⟩
  apply (hJ.comp_hasDerivAt ρ (deriv_on_box hbox)).congr_of_eventuallyEq
  filter_upwards [he,contDiff_axR.continuous.continuousAt.eventually (lt_mem_nhds hr0)]
    with t ht' hr'
  exact rhs_eq ht' (tilt_ne hr' hu (small_slope hv))

theorem MeetsQueries.graph_bounds (h : MeetsQueries) : AxisymmetricGraphBounds where
  seed := by
    intro u hu
    obtain ⟨hx,hv⟩ := seed_bounds hu
    have ht : seedF u ∈ graphCollar := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine ⟨hx,hv,?_⟩
    have hu' : u ∈ Icc (-9 / 8 : ℝ) (9 / 8) := ⟨by linarith [hu.1],hu.2⟩
    rw [rhs_eq (h.control ht).self_of_nhds (tilt_ne (h.r_lower ht) hu'
      (show |seedV u| < 1 / 100 by linarith))]
    exact ((h _ (in_core ht)).2.2 ht).residual u hu rfl
  collar := by
    intro u hu v hv ρ hρ
    obtain ⟨hp,d,hd,hr,_⟩ := h.radial hρ hu hv
    exact ⟨hp,d,hd,hr⟩
  radial := by
    intro u hu v hv ρ hρ
    have hu' : u ∈ Icc (-9 / 8 : ℝ) (9 / 8) := ⟨by linarith [hu.1],hu.2⟩
    obtain ⟨_,d,hd,_,hr⟩ := h.radial (in_collar hρ) hu' hv
    exact ⟨d,hd,hr hρ⟩
  tilt := by
    intro u hu ρ hρ v hv
    have ht := in_collar hρ
    have hu' : u ∈ Icc (-9 / 8 : ℝ) (9 / 8) := ⟨by linarith [hu.1],hu.2⟩
    obtain ⟨D,hd,hb⟩ := ((h ρ (in_core ht)).2.2 ht).tilt hρ u hu v hv
    refine ⟨D,hd.congr_of_eventuallyEq ?_,hb⟩
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (small_slope hv))] with w hw
    exact rhs_eq (h.control ht).self_of_nhds (tilt_ne (h.r_lower ht) hu' hw)

end Enclosure

/-- Two finite chains of polynomial segments passing the local tests. -/
def VacuumIntervalCertificate : Prop := Enclosure.Covered Enclosure.queries

theorem VacuumIntervalCertificate.sound (h : VacuumIntervalCertificate) :
    AxisymmetricCoreBounds ∧ AxisymmetricGraphBounds := by
  have hq : Enclosure.MeetsQueries := fun _ ht => Enclosure.Covered.sound h ht
  exact ⟨hq.core_bounds,hq.graph_bounds⟩

/-! ### Exact rational cross-check points shared with `verify.py` (`spot_check_rational_points`) -/

example :
    axRawRHS 0 (3 / 20) 0 5 15 (-1 / 2) =
      axVec5Mk 0 (215 / 24) (-50) (50 / 3) (-5) ∧
    axRawRHS 1 2 (1 / 2) 1 3 (-5 / 2) =
      axVec5Mk (1 / 2) (-484669 / 10000) (-16929 / 5000) (-837 / 125) (-27579 / 10000) ∧
    axRawRHS (-2 / 5) (2 / 5) (-1 / 2) 2 4 (5 / 2) =
      axVec5Mk (-1 / 2) (-1235349 / 50000) (16929 / 500) (27909 / 500) (-27579 / 2000) ∧
    Enclosure.localRhs (axVec5Mk (2 / 5) (-1 / 2) 2 4 (5 / 2)) (4 / 5) (1 / 2) =
      -5816851 / 2500000 ∧
    Enclosure.localTrace (axVec5Mk (2 / 5) (-1 / 2) 2 4 (5 / 2)) (4 / 5) (1 / 2) =
      -4535601 / 781250 ∧
    seedF (1 / 2) = -26149543541 / 64000000000 ∧
    seedV (1 / 2) = -21316651 / 16000000000 ∧
    seedL (1 / 2) = -20348671 / 32000000000 := by
  have hs0 : axSCtrl 0 (-1 / 2) = 0 := by
    unfold axSCtrl
    have hg : Real.smoothTransition ((-20 * (-1 / 2 : ℝ) - 22) / 7) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hti : Real.smoothTransition ((-25 * (0 : ℝ) - 7 / 2) / 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by norm_num)
    rw [hg, hti]
    ring
  have hs1 : axSCtrl 1 (-5 / 2) = -139 / 25 := by
    rw [axSCtrl_eq_outer_tail (by norm_num) (by norm_num)]; norm_num
  have hs2 : axSCtrl (-2 / 5) (5 / 2) = -139 / 25 := by
    rw [axSCtrl_eq_inner_tail (by norm_num) (by norm_num)]; norm_num
  have hsqrt : Real.sqrt (1 + Enclosure.localTilt (axVec5Mk (2 / 5) (-1 / 2) 2 4 (5 / 2))
      (4 / 5) (1 / 2)) = 5 / 4 := by
    have hz : 1 + Enclosure.localTilt (axVec5Mk (2 / 5) (-1 / 2) 2 4 (5 / 2))
        (4 / 5) (1 / 2) = (5 / 4 : ℝ) ^ 2 := by
      unfold Enclosure.localTilt axVec5Mk; norm_num
    rw [hz, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_, by unfold seedF; norm_num,
    by unfold seedV; norm_num, by unfold seedL seedA seedV; norm_num⟩
  · ext i; unfold axRawRHS; rw [hs0]; unfold axJ0 axA0 axA2 axVec5Mk; fin_cases i <;> norm_num
  · ext i; unfold axRawRHS; rw [hs1]; unfold axJ0 axA0 axA2 axVec5Mk; fin_cases i <;> norm_num
  · ext i; unfold axRawRHS; rw [hs2]; unfold axJ0 axA0 axA2 axVec5Mk; fin_cases i <;> norm_num
  · dsimp only [Enclosure.localRhs]
    rw [hsqrt]
    unfold Enclosure.localTrace Enclosure.localTilt Enclosure.localS axA0 axA2 axVec5Mk
    norm_num
  · unfold Enclosure.localTrace Enclosure.localTilt Enclosure.localS axA0 axA2 axVec5Mk
    norm_num

end TruthMines.VacuumApparentHorizonPenrose
