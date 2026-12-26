module

public import TruthMines.Results.WeakNullPatchEnergy.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Null momenta and acceleration of the pulled-back chart vertical -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical Chart

variable {g : Optical} {Y : Chart} {p : Event} {C H K G : ℝ}

/-- The sum of two positive null momenta. Using the factor a in only the
second summand removes the uncontrolled transverse lapse derivative. -/
def speed (g : Optical) (Y : Chart) (p : Event) : ℝ :=
  (vertical Y p).2.2 + g.a p * (vertical Y p).1

def accel (g : Optical) (Y : Chart) (p : Event) : Event :=
  fderiv ℝ (vertical Y) p (vertical Y p) + g.Γ p (vertical Y p) (vertical Y p)

lemma speed_smooth (hY : Attached Y) (hp : p ∈ slab) (hg : g.RegularAt p) :
    ContDiffAt ℝ ∞ (speed g Y) p :=
  (hY.vertical_smooth hp).snd.snd.add (hg.lapse.mul (hY.vertical_smooth hp).fst)

lemma speed_pos (hu : UniformAt g Y K p) (ha : 0 < g.a p) :
    0 < speed g Y p := add_pos hu.futureU (mul_pos ha hu.futureV)

lemma vertical_constant (hY : Attached Y) (hp : p ∈ slab) :
    (fun z => J Y z (vertical Y z)) =ᶠ[𝓝 p] fun _ => (1, 0, 0) := by
  have hs := ((hY.smooth _ hp).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  have hi := ((hY.inverse _ hp).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  filter_upwards [hs, (hY.smooth _ hp).continuousAt.eventually hi,
    Y.open_source.mem_nhds (hY.source hp)] with z hz hz' hzs
  have h0 : (Y ∘ Y.symm) =ᶠ[𝓝 (Y z)] id := Y.eventually_right_inverse (Y.map_source hzs)
  have h1 := h0.fderiv_eq (𝕜 := ℝ)
  have hy : DifferentiableAt ℝ Y (Y.symm (Y z)) := by
    rw [Y.left_inv hzs]
    exact hz.differentiableAt (by simp)
  rw [fderiv_comp _ hy (hz'.differentiableAt (by simp)), fderiv_id, Y.left_inv hzs] at h1
  exact DFunLike.congr_fun h1 (1, 0, 0)

lemma chart_accel (hY : Attached Y) (hp : p ∈ slab)
    (hcon : ConnectionAt g Y G p) : ‖J Y p (accel g Y p)‖ ≤ G := by
  have h := (vertical_constant hY hp).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply ((hY.J_smooth hp).differentiableAt (by simp))
    ((hY.vertical_smooth hp).differentiableAt (by simp)), fderiv_fun_const] at h
  have hv := DFunLike.congr_fun h (vertical Y p)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at hv
  have he : J Y p (accel g Y p) =
      J Y p (g.Γ p (vertical Y p) (vertical Y p)) -
        fderiv ℝ (J Y) p (vertical Y p) (vertical Y p) := by
    rw [accel, map_add, eq_neg_of_add_eq_zero_left hv, sub_eq_add_neg, add_comm]
  rw [he]
  have h1 := hcon (vertical Y p) (vertical Y p)
  simpa [hY.vertical_id hp, Prod.norm_def] using h1

lemma norm_JU (hu : UniformAt g Y K p) (ha : 0 < g.a p) :
    ‖J Y p U‖ ≤ K * (2 * g.a p * (vertical Y p).1) := by
  have h := hu.observer U (metric_UU _ _)
  simpa [abs_mul, abs_of_pos ha, abs_of_pos hu.futureV] using h

lemma norm_JL (hu : UniformAt g Y K p) (ha : 0 < g.a p) :
    ‖J Y p (g.L p)‖ ≤ K * (2 * g.a p * (vertical Y p).2.2) := by
  have h := hu.observer (g.L p) (metric_LL _ _)
  simpa [abs_mul, abs_of_pos ha, abs_of_pos hu.futureU] using h

lemma momentum_accel (hY : Attached Y) (hp : p ∈ slab)
    (hu : UniformAt g Y K p) (hK : 1 ≤ K) (ha : 0 < g.a p)
    (hcon : ConnectionAt g Y G p) :
    (accel g Y p).2.2 + g.a p * (accel g Y p).1 ≤ K ^ 2 * G * speed g Y p := by
  have hn := chart_accel hY hp hcon
  have hk : 0 < K := zero_lt_one.trans_le hK
  have f (Z : Event) (s : ℝ)
      (hz : ‖J Y p Z‖ ≤ K * (2 * g.a p * s)) :
      |g.metric p (accel g Y p) Z| ≤ 2 * g.a p * (K ^ 2 * G * s) := by
    apply (hu.metricBound _ _).trans
    calc
      _ ≤ K * G * (K * (2 * g.a p * s)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hn hk.le) hz (norm_nonneg _)
          (mul_nonneg hk.le ((norm_nonneg _).trans hn))
      _ = _ := by ring
  have hm := f _ _ (norm_JL hu ha)
  have hv := f _ _ (norm_JU hu ha)
  rw [metric_L, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos ha] at hm
  rw [metric_U, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos ha] at hv
  have hm' := (le_abs_self _).trans (le_of_mul_le_mul_left hm (by positivity))
  have hv' := (le_abs_self _).trans (le_of_mul_le_mul_left hv (by positivity))
  unfold speed
  nlinarith only [hm', mul_le_mul_of_nonneg_left hv' ha.le]

lemma speed_deriv (hY : Attached Y) (hp : p ∈ slab) (hr : g.RegularAt p) :
    fderiv ℝ (speed g Y) p (vertical Y p) =
    let V := vertical Y p
    let A := accel g Y p
    A.2.2 + g.a p * A.1 -
      ((g.Γ p V V).2.2 + (g.a p * (g.Γ p V V).1 - V.1 * fderiv ℝ g.a p V)) := by
  have h := ((hY.vertical_smooth hp).differentiableAt (by simp)).hasFDerivAt
  have he := h.snd.snd.add (((hr.lapse.differentiableAt (by simp)).hasFDerivAt).mul h.fst)
  refine (DFunLike.congr_fun he.fderiv (vertical Y p)).trans ?_
  simp [accel]
  ring


lemma uu_expansion (hr : g.RegularAt p) (hl : g.NullAt p) (V : Event) :
    (g.Γ p V V).2.2 =
      V.2.2 ^ 2 * (g.Γ p U U).2.2 +
      2 * V.2.2 * (g.Γ p U (ang (g.screen p V))).2.2 +
      g.Q p (g.screen p V) (g.screen p V) := by
  let x := g.screen p V
  let m := V.2.2
  let n := V.1
  have hs : V = m • U + n • g.L p + ang x := split_event g p V
  conv_lhs => rw [hs]
  change _ = m ^ 2 * _ + 2 * m * (g.Γ p U (ang x)).2.2 + g.Q p x x
  simp only [map_add, map_smul, add_apply, smul_apply, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, hr.torsion (g.L p) U, hr.torsion (g.L p) (ang x),
    hr.torsion (ang x) U, hl.alongL, Q]
  ring

lemma vv_expansion (hr : g.RegularAt p) (hl : g.NullAt p) (V : Event) :
    g.a p * (g.Γ p V V).1 - V.1 * fderiv ℝ g.a p V =
      2 * (g.a p * V.1) * (g.Γ p (g.L p) (ang (g.screen p V))).1 +
      g.a p * (g.Γ p (ang (g.screen p V)) (ang (g.screen p V))).1 -
      V.1 * (V.2.2 * fderiv ℝ g.a p U + fderiv ℝ g.a p (ang (g.screen p V))) := by
  let x := g.screen p V
  let m := V.2.2
  let n := V.1
  have hs : V = m • U + n • g.L p + ang x := split_event g p V
  change _ - n * _ = 2 * (g.a p * n) * (g.Γ p (g.L p) (ang x)).1 +
    g.a p * (g.Γ p (ang x) (ang x)).1 -
    n * (m * fderiv ℝ g.a p U + fderiv ℝ g.a p (ang x))
  conv_lhs => rw [hs]
  simp only [map_add, map_smul, add_apply, smul_apply, Prod.fst_add, Prod.smul_fst,
    smul_eq_mul, hr.torsion U (g.L p), hr.torsion U (ang x),
    hr.torsion (ang x) (g.L p), hl.alongU, ← hl.lapse]
  ring
end TruthMines.Results.WeakNullPatchEnergy

