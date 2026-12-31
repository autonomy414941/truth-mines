module

public import TruthMines.Results.Zolotarev.Sharpness
public import TruthMines.Results.CramerWold.Scaling

/-!
# Dilation error for a scalar test of order p
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

open TruthMines.CramerWold.Sharp

variable {p : ℕ} {s a L : ℝ} {g : ℝ → ℝ}

lemma one_lt_shape (hp : 0 < p) (hs : (p:ℝ) < s) : 1 < s :=
  lt_of_le_of_lt (by exact_mod_cast hp) hs

lemma power_int (hp : 0 < p) (hs : (p:ℝ) < s) :
    Integrable (fun r => r^p) (law s) := by
  simpa only [Real.rpow_natCast] using pareto_int (one_lt_shape hp hs) hs

lemma power_mean (hp : 0 < p) (hs : (p:ℝ) < s) :
    (∫ r, r^p ∂law s) = s/(s-p) := by
  simpa only [Real.rpow_natCast] using pareto_power (one_lt_shape hp hs) hs

lemma boundary_power (hp : 0 < p) (hs : (p:ℝ) < s) (ha : 0 ≤ a) :
    (a^p - a^s) * (s/(s-p)) ≤ 1 := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h := boundary (show 1 < s/p by rwa [one_lt_div hp']) (pow_nonneg ha p)
  rwa [← Real.rpow_natCast_mul ha,mul_div_cancel₀ _ hp'.ne',
    show s/p / (s/p - 1) = s/(s-p) by field_simp] at h

def transform (s : ℝ) (g : ℝ → ℝ) (x : ℝ) := ∫ r, g (x*r) ∂law s

structure Growth (g : ℝ → ℝ) (p : ℕ) (L : ℝ) : Prop where
  cont : Continuous g
  nn : 0 ≤ L
  bound : ∀ x, |g x| ≤ L * |x|^p

lemma growth (h : Anchored g p L) : Growth g p L := by
  refine ⟨h.regular.continuous,h.nonneg,fun x => ?_⟩
  have hL := h.nonneg
  exact (h.value x).trans ((div_le_self (by positivity)
    (by exact_mod_cast Nat.factorial_pos p)).trans_eq (by rw [Real.norm_eq_abs]))

lemma Growth.majorant (h : Growth g p L) (x : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    |g (x*r)| ≤ L * |x|^p * r^p := by
  refine (h.bound _).trans_eq ?_
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans hr),mul_pow,mul_assoc]

lemma Growth.int (h : Growth g p L) (hp : 0 < p) (hs : (p:ℝ) < s) (x : ℝ) :
    Integrable (fun r => g (x*r)) (law s) := by
  have hc := h.cont
  apply Integrable.mono' ((power_int hp hs).const_mul (L * |x|^p)) (by fun_prop)
  filter_upwards [support (one_lt_shape hp hs)] with r hr
  simpa only [Real.norm_eq_abs] using h.majorant x hr

lemma Growth.abs (h : Growth g p L) (hp : 0 < p) (hs : (p:ℝ) < s) (x : ℝ) :
    |transform s g x| ≤ L * |x|^p * (s/(s-p)) := by
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae (h.int hp hs x).abs
    ((power_int hp hs).const_mul (L * |x|^p))
    ((support (one_lt_shape hp hs)).mono (fun r hr => h.majorant x hr))).trans_eq ?_)
  rw [integral_const_mul,power_mean hp hs]

lemma Growth.continuous (h : Growth g p L) (hp : 0 < p) (hs : (p:ℝ) < s) :
    Continuous (transform s g) := by
  have hc := h.cont
  refine continuous_iff_continuousAt.mpr fun x =>
    continuousAt_of_dominated (F := fun x r => g (x*r)) (Eventually.of_forall (fun _ => by fun_prop))
      ?_ ((power_int hp hs).const_mul (L * (|x|+1)^p)) (ae_of_all _ fun _ => by fun_prop)
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds
    (show |x| < |x|+1 by linarith))] with y hy
  filter_upwards [support (one_lt_shape hp hs)] with r hr
  rw [Real.norm_eq_abs]
  have hL := h.nn
  have hr' := zero_le_one.trans hr
  exact (h.majorant y hr).trans (by gcongr)

lemma Growth.dilation (h : Growth g p L) (hp : 0 < p) (hs : (p:ℝ) < s)
    (ha : 0 < a) (hu : a ≤ 1) (x : ℝ) :
    |transform s g (x*a) - a^s * transform s g x| ≤ L * |x|^p := by
  have hi := power_int hp hs
  have hj : Integrable (fun r => L * |x|^p * (a*r)^p) (law s) := by
    simpa only [mul_pow,mul_assoc] using (hi.const_mul (a^p)).const_mul (L * |x|^p)
  have he := cutoff_error (one_lt_shape hp hs) ha hu
    (f := fun z => g (x*z)) (g := fun z => L * |x|^p * z^p)
    (by simpa only [mul_assoc] using h.int hp hs (x*a)) hj
    (fun z hz => (h.bound _).trans_eq (by rw [abs_mul,abs_of_nonneg hz,mul_pow,mul_assoc]))
  simp only [transform,mul_assoc] at he ⊢
  simp only [mul_pow,integral_const_mul,power_mean hp hs] at he
  have hL := h.nn
  refine he.trans ?_
  linarith [mul_le_mul_of_nonneg_left (boundary_power hp hs ha.le)
    (by positivity : 0 ≤ L * |x|^p)]

lemma Growth.approx (h : Growth g p L) (hp : 0 < p) (hs : (p:ℝ) < s)
    (ha : 0 ≤ a) (hu : a ≤ 1) (x : ℝ) :
    |transform s g (x*a) - a^p * transform s g x| ≤ 2 * L * |x|^p := by
  have hL := h.nn
  rcases ha.eq_or_lt with rfl|ha
  · have hh := h.abs hp hs 0
    simp only [abs_zero,zero_pow hp.ne',mul_zero,zero_mul,abs_nonpos_iff] at hh
    simp only [mul_zero,hh,zero_pow hp.ne',zero_mul,sub_zero,abs_zero]
    positivity
  have hn : 0 ≤ a^p - a^s := sub_nonneg.mpr (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ha hu hs.le)
  have he : |(a^p - a^s)*transform s g x| ≤ L * |x|^p := by
    rw [abs_mul,abs_of_nonneg hn]
    refine (mul_le_mul_of_nonneg_left (h.abs hp hs x) hn).trans ?_
    linarith [mul_le_mul_of_nonneg_left (boundary_power hp hs ha.le)
      (by positivity : 0 ≤ L * |x|^p)]
  have he' := h.dilation hp hs ha hu x
  rw [abs_le] at he he' ⊢
  constructor <;> linarith

end TruthMines.RadialProjections
