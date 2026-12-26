module

public import TruthMines.Results.WeakNullPatchEnergy.Vertical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A one-sided bound with an integrable focusing coefficient -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical Chart

variable {g : Optical} {Y : Chart} {p V : Event} {C H K G : ℝ}

lemma optical_uu_lower (hg : g.BoundedAt C H p) (hr : g.RegularAt p)
    (hl : g.NullAt p) (V : Event) (hm : 0 ≤ V.2.2) :
    -(V.2.2 ^ 2 * C + 2 * V.2.2 * (C * ‖g.screen p V‖) + H * ‖g.screen p V‖ ^ 2)
      ≤ (g.Γ p V V).2.2 := by
  rw [uu_expansion hr hl V]
  have h1 := (abs_le.mp ((abs_u _).trans hg.UU)).1
  have h2 := (abs_le.mp ((abs_u _).trans (hg.UA (g.screen p V)))).1
  have h3 := (abs_le.mp (hg.optical (g.screen p V) (g.screen p V))).1
  nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg V.2.2),
    mul_le_mul_of_nonneg_left h2 hm, h3]

lemma optical_vv_lower (hg : g.BoundedAt C H p) (hr : g.RegularAt p)
    (hl : g.NullAt p) (hc : 1 ≤ C) (V : Event) (hm : 0 ≤ V.2.2) (hn : 0 ≤ V.1) :
    -(2 * (g.a p * V.1) * (C * ‖g.screen p V‖) + g.a p * (C * ‖g.screen p V‖ ^ 2) +
      V.1 * (V.2.2 * C + C * ‖g.screen p V‖)) ≤
    g.a p * (g.Γ p V V).1 - V.1 * fderiv ℝ g.a p V := by
  rw [vv_expansion hr hl V]
  have ha := hg.apos hc
  have h1 := (abs_le.mp (hg.LA (g.screen p V))).1
  have h2 := (abs_le.mp ((abs_v _).trans (hg.AA (g.screen p V) (g.screen p V)))).1
  simp only [Prod.fst_sub, Prod.smul_fst, show U.1 = 0 from rfl, smul_zero, sub_zero] at h2
  have h3 := (abs_le.mp hg.daU).2
  have h4 := (abs_le.mp (hg.da (g.screen p V))).2
  nlinarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg ha.le hn),
    mul_le_mul_of_nonneg_left h2 ha.le, mul_le_mul_of_nonneg_left h3 (mul_nonneg hm hn),
    mul_le_mul_of_nonneg_left h4 hn]

lemma velocity_screen (hg : g.BoundedAt C H p) (hc : 1 ≤ C)
    (ht : g.metric p V V < 0) (hm : 0 ≤ V.2.2) (hn : 0 ≤ V.1) :
    ‖g.screen p V‖ ^ 2 ≤ 4 * C ^ 2 * V.2.2 * V.1 := by
  have h0 := zero_lt_one.trans_le hc
  unfold metric at ht
  have h1 : g.γ p (g.screen p V) (g.screen p V) ≤ 4 * C * V.2.2 * V.1 := by
    nlinarith only [ht, mul_le_mul_of_nonneg_right hg.upper (mul_nonneg hm hn)]
  exact (hg.coercive _).trans ((mul_le_mul_of_nonneg_left h1 h0.le).trans_eq (by ring))

def loss (C : ℝ) := C + 2*C*C + 4*C^2 + 2*C*C + C*C*(4*C^2) + C*(C + C*C)

lemma loss_pos (hc : 1 ≤ C) : 0 < loss C := by
  have := zero_lt_one.trans_le hc
  unfold loss
  positivity

private lemma compare_momenta {m n w a : ℝ} (hc : 1 ≤ C) (ha : 0 < a)
    (haC : a ≤ C) (hca : 1 ≤ C * a) (hh : 1 ≤ H) (hm : 0 < m) (hn : 0 < n)
    (hw : 0 ≤ w) (hw2 : w ^ 2 ≤ 4 * C ^ 2 * m * n) :
    (m ^ 2 * C + 2 * m * (C * w) + H * w ^ 2) +
      (2 * (a * n) * (C * w) + a * (C * w ^ 2) + n * (m * C + C * w)) ≤
    loss C * (m + H * n) * (m + a * n) := by
  have hc0 := zero_lt_one.trans_le hc
  have hh0 := zero_lt_one.trans_le hh
  let T := m + H * n
  let P := m + a * n
  have ht : 0 < T := by unfold T; positivity
  have hp : 0 < P := by unfold P; positivity
  have hmt : m ≤ T := le_add_of_nonneg_right (by positivity)
  have hnt : n ≤ T :=
    (le_mul_of_one_le_left hn.le hh).trans (le_add_of_nonneg_left hm.le)
  have hmp : m ≤ P := le_add_of_nonneg_right (by positivity)
  have hnp : a * n ≤ P := le_add_of_nonneg_left hm.le
  have hnp' : n ≤ C * P := by
    nlinarith only [mul_le_mul_of_nonneg_right hca hn.le,
      mul_le_mul_of_nonneg_left hnp hc0.le]
  have hw' : w ≤ C * T := by
    apply le_of_sq_le_sq _ (by positivity)
    refine hw2.trans ?_
    have h : m + n ≤ T := add_le_add le_rfl (le_mul_of_one_le_left hn.le hh)
    have h' : 4 * m * n ≤ T ^ 2 := by
      nlinarith only [sq_nonneg (m - n), pow_le_pow_left₀ (by positivity) h 2]
    nlinarith only [mul_le_mul_of_nonneg_left h' (sq_nonneg C)]
  have hw2' : w ^ 2 ≤ 4 * C ^ 2 * P * T := by
    refine hw2.trans ?_
    gcongr
  have hhw : H * w ^ 2 ≤ 4 * C ^ 2 * P * T := by
    refine (mul_le_mul_of_nonneg_left hw2 hh0.le).trans ?_
    rw [show H * (4 * C ^ 2 * m * n) = 4 * C ^ 2 * m * (H * n) by ring]
    have : H * n ≤ T := le_add_of_nonneg_left hm.le
    gcongr
  calc
    _ ≤ (P * T * C + 2 * P * (C * (C*T)) + 4 * C ^ 2 * P * T) +
        (2 * P * (C * (C*T)) + C * (C * (4 * C ^ 2 * P * T)) +
          (C*P) * (T * C + C * (C*T))) := by
      rw [sq m]
      gcongr
    _ = _ := by unfold loss T P; ring

/-- The sum of the null momenta obeys a one-sided Riccati inequality.
The singular coefficient h is paired with dv, rather than with du or dt. -/
lemma speed_upper (hY : Attached Y) (hp : p ∈ slab)
    (hg : g.BoundedAt C H p) (hr : g.RegularAt p) (hl : g.NullAt p)
    (hu : UniformAt g Y K p) (hc : 1 ≤ C) (hK : 1 ≤ K)
    (hh : 1 ≤ H) (hcon : ConnectionAt g Y G p) :
    fderiv ℝ (speed g Y) p (vertical Y p) ≤
      (K ^ 2 * G + loss C * ((vertical Y p).2.2 + H * (vertical Y p).1)) * speed g Y p := by
  have hm := hu.futureU
  have hn := hu.futureV
  have hl1 := optical_uu_lower hg hr hl _ hm.le
  have hl2 := optical_vv_lower hg hr hl hc _ hm.le hn.le
  have hA := momentum_accel hY hp hu hK (hg.apos hc) hcon
  have hS := compare_momenta hc (hg.apos hc) hg.upper (hg.one_le_ca hc) hh hm hn (norm_nonneg _)
    (velocity_screen hg hc hu.timelike hm.le hn.le)
  rw [speed_deriv hY hp hr]
  dsimp only
  rw [add_mul (K ^ 2 * G)]
  change _ ≤ _ + _ * ((vertical Y p).2.2 + g.a p * (vertical Y p).1)
  linarith only [hl1, hl2, hA, hS]

end TruthMines.Results.WeakNullPatchEnergy
