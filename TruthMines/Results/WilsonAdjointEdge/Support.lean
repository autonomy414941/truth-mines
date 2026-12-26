module
public import TruthMines.Results.WilsonAdjointEdge.BallTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Sharp support-volume inequality from bounds on all scale averages. -/

open MeasureTheory Metric Filter
open scoped ContDiff ENNReal Topology

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

theorem ballEigenvalue_nn : 0 ≤ ballEigenvalue := by
  apply Real.sInf_nonneg
  rintro _ ⟨f, -, -, -, -, rfl⟩
  exact integral_nonneg fun _ => sq_nonneg _

theorem grad_le {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    {e : X} (he : ‖e‖ = 1) {Q : ℝ} (hq : 0 ≤ Q)
    (ha : ∀ c : ℝ, 0 < c → average f c ≤ ENNReal.ofReal Q * angular e) :
    gradEnergy f ≤ Q := by
  have hc : Continuous (fun x => ‖fderiv ℝ f x‖^2) :=
    (hf.continuous_fderiv (by simp)).norm.pow 2
  have hi : Integrable (fun x => ‖fderiv ℝ f x‖^2) :=
    hc.integrable_of_hasCompactSupport
      ((hs.fderiv ℝ).comp_left (g := fun v : X →L[ℝ] ℝ => ‖v‖^2) (by simp))
  rw [← ENNReal.ofReal_le_ofReal_iff hq, gradEnergy,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  exact dirichlet_le hf he ha

theorem support_radius {w : X → ℝ} {P K r Q : ℝ} (hr : 0 < r) (hk : 0 < K)
    (hw : Mirror.Trial w P K w) (hv : volume {x | 0 < w x} < volume (ball (0:X) r))
    {e : X} (he : ‖e‖ = 1) (hq : 0 ≤ Q)
    (ha : ∀ c : ℝ, 0 < c → average w c ≤ ENNReal.ofReal Q * angular e) :
    ballEigenvalue * sqMass w ≤ r^2 * Q := by
  let m := sqMass w + volume.real (ball (0:X) P)
  let A := fun ε : ℝ => ballEigenvalue * (sqMass w - 2*ε*m)
  let B := fun ε : ℝ => (r+3*ε)^2 * Q
  have hA : Continuous A := by unfold A; fun_prop
  have hB : Continuous B := by unfold B; fun_prop
  have h : A 0 ≤ B 0 := by
    refine le_of_tendsto_of_tendsto
      (hA.continuousWithinAt (x := 0) (s := Set.Ioi 0))
      (hB.continuousWithinAt (x := 0) (s := Set.Ioi 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    obtain ⟨g,hg,ht,hav,hm⟩ := smooth_test hr hε hk hw hv
    have hg' := grad_le hg (compact_out ht) he hq (fun c hc => (hav c hc).trans (ha c hc))
    exact (mul_le_mul_of_nonneg_left hm ballEigenvalue_nn).trans
      ((rayleigh hg (R := r+3*ε) (by positivity) (by linarith) ht).trans
      (mul_le_mul_of_nonneg_left hg' (sq_nonneg _)))
  simpa [A,B] using h

/-- The four-dimensional constant in the logarithmic counting asymptotic.
Only elementary properties of the test function and finite increments enter. -/
theorem sharp_support {w : X → ℝ} {P K Q : ℝ}
    (hn : ∀ x, 0 ≤ w x) (hk : 0 < K)
    (hl : ∀ x y, w x - w y ≤ K * dist x y)
    (hout : ∀ x, P ≤ ‖x‖ → w x = 0)
    {e : X} (he : ‖e‖ = 1) (hq : 0 < Q)
    (ha : ∀ c : ℝ, 0 < c → average w c ≤ ENNReal.ofReal Q * angular e) :
    ballConstant * sqMass w ^ 2 ≤ volume.real {x | 0 < w x} * Q^2 := by
  have hw : Mirror.Trial w P K w := ⟨hn, hl, hout, le_rfl, rfl, fun _ => le_rfl⟩
  let a := ballEigenvalue * sqMass w
  have ha0 : 0 ≤ a := mul_nonneg ballEigenvalue_nn (integral_nonneg fun _ => sq_nonneg _)
  let V := volume.real (ball (0 : X) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  have hfin : volume {x | 0 < w x} ≠ ⊤ := by
    refine (lt_of_le_of_lt (measure_mono ?_) (measure_ball_lt_top (x := (0:X)) (r := P))).ne
    intro x hx
    rw [mem_ball, dist_zero_right]
    exact lt_of_not_ge fun h => (show 0 < w x from hx).ne' (hout x h)
  change V * ballEigenvalue^2 * sqMass w^2 ≤ _
  rw [mul_assoc, ← mul_pow]
  change V * a^2 ≤ _
  rcases ha0.eq_or_lt with h|h
  · rw [← h, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg measureReal_nonneg (sq_nonneg _)
  let r := Real.sqrt (a / Q)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos h hq)
  have ht : r^2 * Q = a := by
    unfold r
    rw [Real.sq_sqrt (div_pos h hq).le, div_mul_cancel₀ _ hq.ne']
  suffices hh : volume (ball (0:X) r) ≤ volume {x | 0 < w x} by
    have hh' := ENNReal.toReal_mono hfin hh
    rw [Measure.addHaar_ball volume _ hr.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at hh'
    have hdim : Module.finrank ℝ X = 4 := by simp [X]
    rw [hdim] at hh'
    calc
      V * a^2 = r^4 * V * Q^2 := by rw [← ht]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh' (sq_nonneg Q)
  by_contra! bad
  have lim : Tendsto (fun s : ℝ => ENNReal.ofReal (s ^ Module.finrank ℝ X) *
      volume (ball (0 : X) 1)) (𝓝[<] r)
      (𝓝 (volume (ball (0:X) r))) := by
    rw [Measure.addHaar_ball volume _ hr.le]
    exact ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds
      (continuousAt_id.pow _))) (Or.inr measure_ball_lt_top.ne)
  obtain ⟨s, hs, hs0, hs1⟩ := ((lim.eventually (lt_mem_nhds bad)).and
    ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hr)).and self_mem_nhdsWithin)).exists
  change 0 < s at hs0
  change s < r at hs1
  have hv : volume {x | 0 < w x} < volume (ball (0:X) s) := by
    rw [Measure.addHaar_ball volume _ hs0.le]
    exact hs
  have hh : a ≤ s^2 * Q := support_radius hs0 hk hw hv he hq.le ha
  have ht' : s^2 < r^2 := by nlinarith
  exact (not_lt_of_ge (ht.trans_le hh)) (mul_lt_mul_of_pos_right ht' hq)

end
end
end TruthMines.Results.WilsonAdjointEdge
