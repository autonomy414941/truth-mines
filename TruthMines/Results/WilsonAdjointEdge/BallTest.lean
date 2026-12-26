module
public import TruthMines.Results.WilsonAdjointEdge.Rayleigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Approximation by a smooth ball test with controlled mass loss. -/

open MeasureTheory Metric Filter
open scoped ContDiff ENNReal Topology

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

variable {w f g : X → ℝ} {ε P K : ℝ}

def cut (ε : ℝ) (f : X → ℝ) (x : X) := max (f x - ε) 0

theorem cut_diff (x y : X) :
    |cut ε f x - cut ε f y| ≤ |f x - f y| := by
  unfold cut
  rcases abs_le.mp (le_refl |f x - f y|) with ⟨a,b⟩
  rw [abs_le]
  rcases le_total (f x - ε) 0 with u|u <;> rcases le_total (f y - ε) 0 with v|v <;>
    simp only [max_eq_right, max_eq_left, u, v] <;> constructor <;> linarith [abs_nonneg (f x - f y)]

theorem cut_average (c : ℝ) : average (cut ε f) c ≤ average f c := by
  refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (cut_diff _ _)) (sq_nonneg _)

theorem trial_average (h : Mirror.Trial w P K f) (hw : Continuous w) (hk : 0 < K)
    (c : ℝ) (hc : 0 < c) : average f c ≤ average w c := by
  rw [average_eq (h.cont hk) hc, average_eq hw hc]
  exact mul_le_mul_right (mul_le_mul_right (h.lower _) _) _

theorem sq_int (hc : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2) :=
  (show Continuous fun x => f x ^ 2 by fun_prop).integrable_of_hasCompactSupport
    (hs.comp_left (g := fun v : ℝ => v^2) (by norm_num))

theorem mass_comparison (hf : Continuous f) (hs : HasCompactSupport f)
    (hg : Continuous g) (ht : HasCompactSupport g)
    (hn : ∀ x, 0 ≤ f x) (hout : ∀ x, P ≤ ‖x‖ → f x = 0)
    (he : 0 < ε) (hd : ∀ x, f x - g x ≤ 2 * ε) :
    sqMass f - 2 * ε * (sqMass f + volume.real (ball (0:X) P)) ≤ sqMass g := by
  let A := ball (0:X) P
  let k : X → ℝ := A.indicator (fun _ => 1)
  have hi : Integrable k := (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)
  have hp : (∫ x, f x ^ 2 - 2 * ε * (f x ^ 2 + k x)) ≤ ∫ x, g x ^ 2 := by
    have i := sq_int hf hs
    apply integral_mono (i.sub ((i.add hi).const_mul _)) (sq_int hg ht)
    intro x
    change f x ^ 2 - 2 * ε * (f x ^ 2 + k x) ≤ g x ^ 2
    by_cases hx : x ∈ A
    · have hk : k x = 1 := Set.indicator_of_mem hx _
      rw [hk]
      nlinarith [sq_nonneg (f x - g x), mul_nonneg he.le (sq_nonneg (f x - 1)),
        mul_le_mul_of_nonneg_left (hd x) (hn x)]
    · have hk : k x = 0 := Set.indicator_of_notMem hx _
      have hy : P ≤ ‖x‖ := by simpa [A] using hx
      simp [hk, hout x hy, sq_nonneg]
  have hi' : (∫ x, k x) = volume.real A := by
    unfold k
    rw [integral_indicator_const 1 measurableSet_ball, smul_eq_mul, mul_one]
  have hm : Integrable (fun x => f x ^ 2 + k x) := (sq_int hf hs).add hi
  rw [integral_sub (sq_int hf hs) (hm.const_mul (2 * ε)),
    integral_const_mul, integral_add (sq_int hf hs) hi, hi'] at hp
  exact hp

theorem compact_out {R : ℝ} (hf : ∀ x, R ≤ ‖x‖ → f x = 0) :
    HasCompactSupport f := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:X) R)
  intro x hx
  apply hf
  simp only [mem_closedBall, dist_zero_right, not_le] at hx
  exact hx.le

theorem mass_preserve (hw : Mirror.Trial w P K w) (h : Mirror.Trial w P K f)
    (hk : 0 < K) : sqMass f = sqMass w := by
  have a := h.mass_eq
  rw [← ofReal_integral_eq_lintegral_ofReal (sq_int (h.cont hk) (compact_out h.outside))
      (Eventually.of_forall fun x => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (sq_int (hw.cont hk) (compact_out hw.outside))
      (Eventually.of_forall fun x => sq_nonneg _)] at a
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)).mp a

theorem smooth_test {r : ℝ} (hr : 0 < r) (he : 0 < ε)
    (hk : 0 < K) (hw : Mirror.Trial w P K w)
    (hv : volume {x | 0 < w x} < volume (ball (0:X) r)) :
    ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, r + 2 * ε ≤ ‖x‖ → g x = 0) ∧
      (∀ c : ℝ, 0 < c → average g c ≤ average w c) ∧
      sqMass w - 2 * ε * (sqMass w + volume.real (ball (0:X) P)) ≤ sqMass g := by
  obtain ⟨v, h, hout⟩ := Mirror.concentration hw hk hr he he hv
  let ρ := min ε (ε / K)
  have hrho : 0 < ρ := by unfold ρ; positivity
  have hl : K * ρ ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hk).mp (min_le_right _ _)
  have hc : Continuous (cut ε v) := ((h.cont hk).sub continuous_const).max continuous_const
  obtain ⟨g, hg, hav, happ⟩ := smooth_approx hc hrho
  have ht (x : X) (hx : r + 2 * ε ≤ ‖x‖) : g x = 0 := by
    have hz (z : X) (hz : z ∈ ball x ρ) : cut ε v z = 0 := by
      have h2 : r + ε ≤ ‖z‖ := by
        have ha := (abs_le.mp (abs_norm_sub_norm_le z x)).1
        rw [← dist_eq_norm] at ha
        linarith [mem_ball.mp hz, show ρ ≤ ε from min_le_left _ _]
      exact max_eq_right (sub_nonpos.mpr (hout z h2))
    have hx' := hz x (mem_ball_self hrho)
    have hzero := happ x 0 (by intro z hzz; simp [hz z hzz, hx'])
    exact (dist_le_zero.mp hzero).trans hx'
  refine ⟨g, hg, ht, fun c hc' => (hav c).trans
    ((cut_average c).trans (trial_average h (hw.cont hk) hk c hc')), ?_⟩
  rw [← mass_preserve hw h hk]
  apply mass_comparison (h.cont hk) (compact_out h.outside) hg.continuous
    (compact_out ht) h.nn h.outside he
  intro x
  have hdist := happ x ε (by
    intro y hy
    rw [Real.dist_eq]
    apply (cut_diff y x).trans
    have hxy := h.lip x y
    rw [dist_comm] at hxy
    have hmul := mul_le_mul_of_nonneg_left (mem_ball.mp hy).le hk.le
    have hyx := h.lip y x
    rw [abs_le]
    constructor <;> linarith)
  rw [Real.dist_eq] at hdist
  have hm : v x - ε ≤ cut ε v x := le_max_left _ _
  linarith [(abs_le.mp hdist).1]

end
end
end TruthMines.Results.WilsonAdjointEdge
