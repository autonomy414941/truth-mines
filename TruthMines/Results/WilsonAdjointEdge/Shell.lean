module
public import TruthMines.Results.WilsonAdjointEdge.Transitive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Volume comparisons for rotation-invariant caps in the three-dimensional fiber. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section


def cap (u v : Spin) (r : ℝ) := {U : SUN 2 | dist u (rot U v) < r}

theorem cap_meas (u v : Spin) (r : ℝ) : MeasurableSet (cap u v r) :=
  (isOpen_lt (continuous_const.dist
    (continuous_rot.comp (continuous_id.prodMk continuous_const))) continuous_const).measurableSet

theorem cap_eq {u w : Spin} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (v : Spin) (r : ℝ) :
    sunHaar 2 (cap u v r) = sunHaar 2 (cap w v r) := by
  obtain ⟨A,ha⟩ := rot_transitive hu hw
  rw [← measure_preimage_mul (sunHaar 2) A (cap u v r)]
  congr 1
  ext U
  simp only [cap, mem_preimage, mem_ofPred_eq, rot_mul, ← ha, rot_dist]

namespace Shell

def shell (r : ℝ) := ball (0 : Spin) (1+r/2) \ ball 0 (1-r/2)

theorem shell_meas (r : ℝ) : MeasurableSet (shell r) :=
  measurableSet_ball.diff measurableSet_ball

theorem shell_lt_top (r : ℝ) : volume (shell r) < ⊤ :=
  lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top

theorem mem_shell {r : ℝ} {x : Spin} :
    x ∈ shell r ↔ ‖x‖ < 1 + r/2 ∧ 1-r/2 ≤ ‖x‖ := by
  simp [shell, mem_ball]

theorem shell_dir {r : ℝ} (hr : r ≤ 1) {x : Spin} (hx : x ∈ shell r) :
    ∃ y : Spin, ‖y‖ = 1 ∧ dist x y ≤ r/2 := by
  obtain ⟨hl,hu⟩ := mem_shell.mp hx
  have hx0 : 0 < ‖x‖ := by linarith
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hx0)
  have he : x - y = (‖x‖ - 1) • y := by
    rw [sub_smul, one_smul]
    exact congrArg (· - y) (smul_inv_smul₀ hx0.ne' x).symm
  refine ⟨y,hy,?_⟩
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, hy, mul_one, abs_le]
  constructor <;> linarith

theorem shell_ball {y : Spin} (hy : ‖y‖ = 1) (r : ℝ) : ball y (r/2) ⊆ shell r := by
  intro x hx
  have h := abs_norm_sub_norm_le x y
  rw [hy, ← dist_eq_norm] at h
  obtain ⟨hl,hu⟩ := abs_lt.mp (h.trans_lt (mem_ball.mp hx))
  rw [mem_shell]
  constructor <;> linarith

theorem cap_comparison {r : ℝ} (hr : r ≤ 1) (hr0 : 0 < r) {u : Spin} (hu : ‖u‖ = 1)
    (v : Spin) {x : Spin} (hx : x ∈ shell r) :
    sunHaar 2 (cap x v (r/2)) ≤ sunHaar 2 (cap u v r) ∧
    sunHaar 2 (cap u v r) ≤ sunHaar 2 (cap x v (2*r)) := by
  obtain ⟨y,hy,hxy⟩ := shell_dir hr hx
  rw [cap_eq hu hy]
  constructor
  · apply measure_mono
    intro U h
    have ht := dist_triangle y x (rot U v)
    rw [dist_comm y x] at ht
    change dist x (rot U v) < r/2 at h
    change dist y (rot U v) < r
    linarith
  · apply measure_mono
    intro U h
    change dist y (rot U v) < r at h
    change dist x (rot U v) < 2*r
    linarith [dist_triangle x y (rot U v)]

theorem caps_fubini (v : Spin) (r t : ℝ) :
    (∫⁻ x in shell r, sunHaar 2 (cap x v t)) =
      ∫⁻ U, volume (ball (rot U v) t ∩ shell r) ∂sunHaar 2 := by
  let s := {p : Spin × SUN 2 | dist p.1 (rot p.2 v) < t}
  have hs : MeasurableSet s :=
    (isOpen_lt (continuous_fst.dist (continuous_rot.comp
      (continuous_snd.prodMk continuous_const))) continuous_const).measurableSet
  have h := (Measure.prod_apply (μ := volume.restrict (shell r)) (ν := sunHaar 2) hs
    ).symm.trans (Measure.prod_apply_symm hs)
  change (∫⁻ x in shell r, sunHaar 2 (cap x v t)) =
    ∫⁻ U, (volume.restrict (shell r)) (ball (rot U v) t) ∂sunHaar 2 at h
  simp only [Measure.restrict_apply measurableSet_ball] at h
  exact h

theorem sandwich {r : ℝ} (hr : r ≤ 1) (hr0 : 0 < r)
    {u v : Spin} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    volume (ball (0 : Spin) (r/2)) ≤ sunHaar 2 (cap u v r) * volume (shell r) ∧
    sunHaar 2 (cap u v r) * volume (shell r) ≤ volume (ball (0 : Spin) (2*r)) := by
  rw [← setLIntegral_const]
  constructor
  · apply le_trans _ (setLIntegral_mono' (shell_meas r) fun x hx =>
      (cap_comparison hr hr0 hu v hx).1)
    rw [caps_fubini]
    have he (U : SUN 2) : volume (ball (rot U v) (r/2) ∩ shell r) =
        volume (ball (0 : Spin) (r/2)) := by
      rw [inter_eq_self_of_subset_left (shell_ball (by rw [rot_norm,hv]) r),
        Measure.addHaar_ball_center]
    simp_rw [he]
    simp
  · apply (setLIntegral_mono' (shell_meas r) fun x hx =>
      (cap_comparison hr hr0 hu v hx).2).trans
    rw [caps_fubini]
    calc
      _ ≤ ∫⁻ _ : SUN 2, volume (ball (0 : Spin) (2*r)) ∂sunHaar 2 := by
        apply lintegral_mono
        intro U
        apply (measure_mono inter_subset_left).trans
        rw [Measure.addHaar_ball_center]
      _ = _ := by simp
end Shell

theorem volume_spin {t : ℝ} (ht : 0 ≤ t) :
    volume.real (ball (0 : Spin) t) =
      t^3 * volume.real (ball (0 : Spin) 1) := by
  rw [Measure.real, Measure.addHaar_ball volume _ ht, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [Spin, Measure.real]

theorem cap_bounds {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) {u v : Spin}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    r^2/32 ≤ (sunHaar 2).real (cap u v r) ∧
    (sunHaar 2).real (cap u v r) ≤ 3*r^2 := by
  obtain ⟨a,b⟩ := Shell.sandwich hr' hr hu hv
  have ha := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top (sunHaar 2) _)
    (Shell.shell_lt_top r).ne) a
  have hb := ENNReal.toReal_mono measure_ball_lt_top.ne b
  rw [ENNReal.toReal_mul] at ha hb
  let V := volume.real (ball (0 : Spin) 1)
  have hV : 0 < V :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  let P := (sunHaar 2).real (cap u v r)
  have hp : 0 ≤ P := measureReal_nonneg
  have hs : volume.real (Shell.shell r) = ((1+r/2)^3 - (1-r/2)^3)*V := by
    rw [Shell.shell, measureReal_sdiff (ball_subset_ball (by linarith)) measurableSet_ball
      measure_ball_lt_top.ne, volume_spin (show 0 ≤ 1+r/2 by linarith),
      volume_spin (show 0 ≤ 1-r/2 by linarith), sub_mul]
  change volume.real (ball (0 : Spin) (r/2)) ≤ P * volume.real (Shell.shell r) at ha
  change P * volume.real (Shell.shell r) ≤ volume.real (ball (0 : Spin) (2*r)) at hb
  rw [volume_spin (by positivity), hs, ← mul_assoc] at ha hb
  have h1 : (r/2)^3 ≤ P * ((1+r/2)^3 - (1-r/2)^3) :=
    (mul_le_mul_iff_left₀ hV).mp ha
  have h2 : P * ((1+r/2)^3 - (1-r/2)^3) ≤ (2*r)^3 :=
    (mul_le_mul_iff_left₀ hV).mp hb
  have h3 : 3*r ≤ (1+r/2)^3 - (1-r/2)^3 := by nlinarith [pow_pos hr 3]
  have h4 : (1+r/2)^3 - (1-r/2)^3 ≤ 4*r := by
    nlinarith [pow_le_pow_left₀ hr.le hr' 2, mul_nonneg hr.le
      (show 0 ≤ 1-r^2 by nlinarith)]
  change r^2/32 ≤ P ∧ P ≤ 3*r^2
  constructor
  · apply (mul_le_mul_iff_left₀ hr).mp
    nlinarith [mul_le_mul_of_nonneg_left h4 hp]
  · apply (mul_le_mul_iff_left₀ hr).mp
    nlinarith [mul_le_mul_of_nonneg_left h3 hp, pow_pos hr 3]

end
end
end TruthMines.Results.WilsonAdjointEdge
