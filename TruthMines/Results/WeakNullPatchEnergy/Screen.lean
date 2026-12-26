module

public import TruthMines.Results.WeakNullPatchEnergy.Observer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The time covector and the two-dimensional rest screen -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical Chart

variable {g : Optical} {Y : Chart} {p : Event}
  {C K H : ℝ}

/-- Components of the time covector in the adapted basis. -/
def k (Y : Chart) (p : Event) := dt Y p U
def ell (g : Optical) (Y : Chart) (p : Event) := dt Y p (g.L p)
def w (Y : Chart) (i : Plane) (p : Event) := dt Y p (ang i)
def tilt (Y : Chart) (i : Plane) (p : Event) := w Y i p / k Y p
def tangent (Y : Chart) (p : Event) (i : Plane) := ang i - tilt Y i p • U
def frac (Y : Chart) (i j : Plane) (p : Event) := w Y i p * w Y j p / k Y p

lemma k_pos (hu : UniformAt g Y K p) : 0 < k Y p := hu.timeU
lemma ell_pos (hu : UniformAt g Y K p) : 0 < ell g Y p := hu.timeL
lemma dt_add (Y : Chart) (p A B : Event) :
    dt Y p (A + B) = dt Y p A + dt Y p B := by simp [dt]
lemma dt_sub (Y : Chart) (p A B : Event) :
    dt Y p (A - B) = dt Y p A - dt Y p B := by simp [dt]
lemma dt_smul (Y : Chart) (p A : Event) (r : ℝ) :
    dt Y p (r • A) = r * dt Y p A := by simp [dt]

lemma tilt_k (hu : UniformAt g Y K p) (i : Plane) :
    tilt Y i p * k Y p = w Y i p := div_mul_cancel₀ _ (k_pos hu).ne'

lemma tangent_dt (hu : UniformAt g Y K p) (i : Plane) :
    dt Y p (tangent Y p i) = 0 := by
  rw [tangent, dt_sub, dt_smul]
  exact sub_eq_zero.mpr (tilt_k hu i).symm

lemma tangent_metric (g : Optical) (Y : Chart) (p : Event) (i j : Plane) :
    g.metric p (tangent Y p i) (tangent Y p j) = g.γ p i j := by
  simp [metric, screen, tangent, U, ang]

lemma tangent_bound (hu : UniformAt g Y K p) (hg : g.BoundedAt C H p)
    (hc : 1 ≤ C) (hk : 1 ≤ K) {i : Plane} (hi : ‖i‖ = 1) :
    ‖J Y p (tangent Y p i)‖ ≤ K * C := by
  have h0 := zero_lt_one.trans_le hc
  have h1 := zero_lt_one.trans_le hk
  have hs := hu.space _ (tangent_dt hu i)
  rw [tangent_metric] at hs
  have hu' := hg.major i
  rw [hi, one_pow, mul_one] at hu'
  have hkc : 1 ≤ K * C := one_le_mul_of_one_le_of_one_le hk hc
  apply le_of_sq_le_sq _ (by positivity)
  exact (hs.trans (mul_le_mul_of_nonneg_left hu' h1.le)).trans
    (by nlinarith only [hkc, sq_nonneg (K * C - 1)])

lemma screen_square (hu : UniformAt g Y K p) (hg : g.BoundedAt C H p)
    (hc : 1 ≤ C) (hk : 1 ≤ K) (i : Plane) :
    (w Y i p) ^ 2 ≤ C ^ 2 * ‖i‖ ^ 2 * k Y p * ell g Y p := by
  let Z := ang i - (w Y i p / (2 * k Y p)) • U -
    (w Y i p / (2 * ell g Y p)) • (g.L p)
  have hk' := k_pos hu
  have hl := ell_pos hu
  have h0 : dt Y p Z = 0 := by
    unfold Z
    rw [dt_sub, dt_smul, dt_sub, dt_smul]
    change w Y i p - _ * k Y p - _ * ell g Y p = 0
    field_simp
    ring
  have hnn : 0 ≤ g.metric p Z Z :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hu.space Z h0)) (by linarith)
  have hX : g.screen p Z = i := by
    ext <;> simp [screen, Z, ang, U, L]
  have hmet : g.metric p Z Z =
      g.γ p i i - g.a p * (w Y i p) ^ 2 / (k Y p * ell g Y p) := by
    rw [metric, hX]
    simp [Z, U, L, ang]
    field_simp
    ring
  rw [hmet, sub_nonneg, div_le_iff₀ (by positivity)] at hnn
  have hc' := zero_lt_one.trans_le hc
  have h1 := hnn.trans (mul_le_mul_of_nonneg_right (hg.major i) (by positivity))
  nlinarith only [mul_le_mul_of_nonneg_left h1 hc'.le,
    mul_le_mul_of_nonneg_right (hg.one_le_ca hc) (sq_nonneg (w Y i p))]

lemma w_unit (hu : UniformAt g Y K p) (hg : g.BoundedAt C H p)
    (hc : 1 ≤ C) (hk : 1 ≤ K) {i : Plane} (hi : ‖i‖ = 1) :
    |w Y i p| ≤ C * (k Y p + ell g Y p) := by
  have hk' := k_pos hu
  have hl' := ell_pos hu
  have hc' := zero_lt_one.trans_le hc
  have hs := screen_square hu hg hc hk i
  rw [hi, one_pow, mul_one] at hs
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  have hn : k Y p * ell g Y p ≤ (k Y p + ell g Y p) ^ 2 := by
    nlinarith [mul_pos hk' hl']
  nlinarith only [hs, mul_le_mul_of_nonneg_left hn (sq_nonneg C)]

lemma w_limit {R : ℝ} (hu : UniformAt g Y K p) (hg : g.BoundedAt C H p)
    (hc : 1 ≤ C) (hk : 1 ≤ K) {i : Plane} (hi : ‖i‖ ≤ R) :
    |w Y i p| ≤ (C * R) * (k Y p + ell g Y p) := by
  have hk' := k_pos hu
  have hl' := ell_pos hu
  have hc' := zero_lt_one.trans_le hc
  have hR := (norm_nonneg _).trans hi
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  calc
    _ ≤ _ := screen_square hu hg hc hk i
    _ ≤ C ^ 2 * R ^ 2 * k Y p * ell g Y p := by gcongr
    _ ≤ _ := by
      have hn : k Y p * ell g Y p ≤ (k Y p + ell g Y p) ^ 2 := by
        nlinarith [mul_pos hk' hl']
      nlinarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg (C * R))]


lemma tilt_bound {R : ℝ} (hu : UniformAt g Y K p) (hg : g.BoundedAt C H p)
    (hc : 1 ≤ C) (hk : 1 ≤ K) {i j : Plane} (hi : ‖i‖ = 1) (hj : ‖j‖ ≤ R) :
    |tilt Y i p * w Y j p| ≤ C ^ 2 * R * ell g Y p := by
  have hk' := k_pos hu
  have hl' := ell_pos hu
  have hR := (norm_nonneg _).trans hj
  have hs := screen_square hu hg hc hk i
  rw [hi, one_pow, mul_one] at hs
  have ht := (screen_square hu hg hc hk j).trans
    (show _ ≤ C ^ 2 * R ^ 2 * k Y p * ell g Y p by gcongr)
  rw [tilt, div_mul_eq_mul_div, abs_div, abs_of_pos hk', div_le_iff₀ hk']
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow]
  exact (mul_le_mul hs ht (sq_nonneg _) (by positivity)).trans_eq (by ring)

lemma frac_bound (hu : UniformAt g Y K p) (hg : g.BoundedAt C H p)
    (hc : 1 ≤ C) (hk : 1 ≤ K) {i j : Plane} (hi : ‖i‖ = 1) (hj : ‖j‖ = 1) :
    |frac Y i j p| ≤ C ^ 2 * ell g Y p := by
  simpa [frac, tilt, div_mul_eq_mul_div] using tilt_bound hu hg hc hk hi hj.le

lemma dt_split (g : Optical) (Y : Chart) (p T : Event) :
    dt Y p T = T.2.2 * k Y p + T.1 * ell g Y p + w Y (g.screen p T) p := by
  conv_lhs => rw [split_event g p T, dt_add, dt_add, dt_smul, dt_smul]
  rfl

lemma dt_bound (hu : UniformAt g Y K p) (hg : g.BoundedAt C H p)
    (hc : 1 ≤ C) (hk : 1 ≤ K) {Z : Event} (hz : ‖Z‖ ≤ C) :
    |dt Y p Z| ≤ (C + C * (C + C * C)) * (k Y p + ell g Y p) := by
  have hk' := k_pos hu
  have hl' := ell_pos hu
  have hn : ‖g.screen p Z‖ ≤ C + C*C := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add ((norm_x _).trans hz)
      (mul_le_mul ((abs_v _).trans hz) hg.shift (norm_nonneg _) (zero_le_one.trans hc))
  rw [dt_split g, add_mul C (C * _), mul_add C (k Y p)]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_add_le _ _).trans ?_) (w_limit hu hg hc hk hn)
  rw [abs_mul, abs_mul, abs_of_pos hk', abs_of_pos hl']
  exact add_le_add (mul_le_mul_of_nonneg_right ((abs_u _).trans hz) hk'.le)
    (mul_le_mul_of_nonneg_right ((abs_v _).trans hz) hl'.le)

lemma tilt_dt_bound (hu : UniformAt g Y K p) (hg : g.BoundedAt C H p)
    (hc : 1 ≤ C) (hk : 1 ≤ K) {i : Plane} (hi : ‖i‖ = 1)
    {Z : Event} (hz : ‖Z‖ ≤ C) (hz' : Z.1 = 0) :
    |tilt Y i p * dt Y p Z| ≤ (C*C + C^2*C) * (k Y p + ell g Y p) := by
  have hk' := k_pos hu
  have hc' := zero_lt_one.trans_le hc
  have hn : ‖g.screen p Z‖ ≤ C := by
    simpa [screen, hz'] using (norm_x Z).trans hz
  rw [dt_split g, hz', zero_mul, add_zero, mul_add,
    show tilt Y i p * (Z.2.2 * k Y p) = Z.2.2 * w Y i p by
      rw [← tilt_k hu i]; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, add_mul (C * C), mul_assoc C C]
  exact add_le_add (mul_le_mul ((abs_u _).trans hz) (w_unit hu hg hc hk hi)
      (abs_nonneg _) hc'.le)
    ((tilt_bound hu hg hc hk hi hn).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hk'.le) (by positivity)))
end TruthMines.Results.WeakNullPatchEnergy

