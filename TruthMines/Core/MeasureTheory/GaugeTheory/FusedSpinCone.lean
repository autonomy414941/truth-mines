module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Invariant caps for normalized conditional fields

We use chord distance in a real inner product space. The cone inequality
loses one unit of slack per unit of additive error, independently of the
angle. A second bound uses another dilation of the neighboring spins.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.FusedSpin

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def dir (u : E) := ‖u‖⁻¹ • u

theorem norm_dir {u : E} (hu : 0 < ‖u‖) : ‖dir u‖ = 1 := by
  rw [dir, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu), inv_mul_cancel₀ hu.ne']

theorem norm_smul_dir {u : E} (hu : 0 < ‖u‖) : ‖u‖ • dir u = u := by
  exact smul_inv_smul₀ hu.ne' _

private theorem split_chord {u v : E} (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) :
    ‖u-v‖^2 = (‖u‖-‖v‖)^2 + ‖u‖*‖v‖*‖dir u-dir v‖^2 := by
  have hi : ‖u‖ * ‖v‖ * ⟪dir u, dir v⟫_ℝ = ⟪u,v⟫_ℝ := by
    rw [mul_assoc, ← real_inner_smul_right, ← real_inner_smul_left, norm_smul_dir hu,
      norm_smul_dir hv]
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_dir hu, norm_dir hv]
  linarith only [hi]

theorem scaled_chord {u v : E} {d : ℝ} (hd : 0 < d)
    (hu : d ≤ ‖u‖) (hv : d ≤ ‖v‖) :
    d * ‖dir u - dir v‖ ≤ ‖u-v‖ := by
  have h := mul_le_mul_of_nonneg_right (mul_le_mul hu hv hd.le (norm_nonneg _))
    (sq_nonneg ‖dir u-dir v‖)
  have hs : (d * ‖dir u-dir v‖)^2 ≤ ‖u-v‖^2 := by
    rw [split_chord (hd.trans_le hu) (hd.trans_le hv)]
    linarith only [h, sq_nonneg (‖u‖-‖v‖)]
  nlinarith only [hs, norm_nonneg (u-v)]

def side (x v : E) := v - ⟪x,v⟫_ℝ • x

theorem side_sq {x : E} (hx : ‖x‖ = 1) (v : E) :
    ⟪x,v⟫_ℝ^2 + ‖side x v‖^2 = ‖v‖^2 := by
  rw [side, norm_sub_sq_real, real_inner_smul_right, real_inner_comm x v, norm_smul,
    Real.norm_eq_abs, hx, mul_one, sq_abs]
  ring

theorem side_sub (x u v : E) : side x (u-v) = side x u - side x v := by
  rw [side, side, side, inner_sub_right, sub_smul, sub_sub_sub_comm]

theorem side_smul (x v : E) (c : ℝ) : side x (c • v) = c • side x v := by
  rw [side, side, real_inner_smul_right, mul_smul, smul_sub]

private theorem cone_aux {a b r c s : ℝ}
    (hr : 0 ≤ r) (hsq : a^2+b^2=r^2) (hs : s^2+c^2=1) :
    s*a+c*b ≤ r := by
  have hl : (s*a+c*b)^2 + (c*a-s*b)^2 = r^2 := by
    calc
      _ = (s^2+c^2)*(a^2+b^2) := by ring
      _ = r^2 := by rw [hs, hsq, one_mul]
  nlinarith only [hl, sq_nonneg (c*a-s*b), hr]

theorem cone_dist {x : E} {c s : ℝ} (hx : ‖x‖=1) (hc : 0 ≤ c)
    (hs : s^2+c^2=1) (u v : E) :
    s*⟪x,u⟫_ℝ-c*‖side x u‖ ≤ s*⟪x,v⟫_ℝ-c*‖side x v‖+‖u-v‖ := by
  have h := cone_aux (norm_nonneg (u-v)) (side_sq hx (u-v)) hs
  rw [inner_sub_right, side_sub] at h
  have e : ‖side x v‖ - ‖side x u‖ ≤ ‖side x u - side x v‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le _ _
  linarith only [h, mul_le_mul_of_nonneg_left e hc]

private theorem cone_angle {x u : E} {c s : ℝ} (hx : ‖x‖ = 1)
    (hc : 0 ≤ c) (hs : s^2+c^2=1) (ha : 0 < ⟪x,u⟫_ℝ)
    (hu : c*‖side x u‖ ≤ s*⟪x,u⟫_ℝ) :
    c * ‖u‖ ≤ ⟪x,u⟫_ℝ := by
  have h₁ := pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg _)) hu 2
  have h₂ : (c*‖u‖)^2 ≤ ⟪x,u⟫_ℝ^2 := by
    linarith only [h₁, congrArg (fun a : ℝ => a*⟪x,u⟫_ℝ^2) hs,
      congrArg (fun a : ℝ => c^2*a) (side_sq hx u)]
  nlinarith only [ha, h₂]

theorem cone_dir {x u v : E} {c s t : ℝ} (hx : ‖x‖ = 1)
    (hc : 0 < c) (hs : s^2+c^2=1) (ha : 0 < ⟪x,u⟫_ℝ)
    (hslack : c*‖side x v‖+t ≤ s*⟪x,v⟫_ℝ) (herror : ‖v - c • u‖ ≤ t) :
    c ≤ ⟪x,dir u⟫_ℝ := by
  have h := cone_dist hx hc.le hs v (c • u)
  rw [real_inner_smul_right, side_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at h
  have h' : c*‖side x u‖ ≤ s*⟪x,u⟫_ℝ := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [hslack, herror, h]
  have hp : 0 < ‖u‖ := by simpa [hx] using ha.trans_le (real_inner_le_norm x u)
  rw [dir, real_inner_smul_right, inv_mul_eq_div]
  exact (le_div_iff₀ hp).mpr (cone_angle hx hc.le hs ha h')

theorem cap_error {x z : E} {c D K : ℝ} (hx : ‖x‖=1) (hz : ‖z‖=1)
    (hzx : c ≤ ⟪x,z⟫_ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hb : 1+D^2-2*D*c ≤ K^2) : ‖z-D • x‖ ≤ K := by
  have hn : ‖z-D • x‖^2 ≤ K^2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hD, hx, hz,
      real_inner_smul_right, real_inner_comm x z]
    linarith only [hb, mul_le_mul_of_nonneg_left hzx hD]
  nlinarith only [hK, hn]

end TruthMines.Core.MeasureTheory.GaugeTheory.FusedSpin
