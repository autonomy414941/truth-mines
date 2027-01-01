/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeStripTraceLimit
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic

/-! # Strong mean-normalized values on a bounded strip

Subtract the true mean on a fixed measurable reference subset of positive
area. The rectangular Poincaré estimate then controls pairwise differences
by the bulk coordinate-gradient differences, even when the reference is
not the whole rectangle. Completeness of the native (L^1) space gives an
actual integrable representative of the strong limit.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeStrip

/-- The ordinary mean on the fixed reference set. -/
def referenceMean (E : Set OrbitPlane) (u : OrbitPlane → ℝ) : ℝ :=
  (∫ p in E, u p)/volume.real E

private theorem int_rect {f : OrbitPlane → ℝ} (hf : Continuous f) (a b ell : ℝ) :
    IntegrableOn f (rect a b ell) volume :=
  hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private theorem int_ref {f : OrbitPlane → ℝ} (hf : Continuous f) {E : Set OrbitPlane}
    {a b ell : ℝ} (hER : E ⊆ rect a b ell) : IntegrableOn f E volume :=
  (int_rect hf a b ell).mono_set hER

theorem volume_rect {a b ell : ℝ} (hab : a ≤ b) (hell : 0 ≤ ell) :
    volume.real (rect a b ell) = (b-a)*ell := by
  unfold rect
  rw [Measure.volume_eq_prod ℝ ℝ, measureReal_prod_prod,
    Real.volume_real_Icc_of_le hab, Real.volume_real_Icc_of_le hell, sub_zero]

private theorem abs_integral_sub_le {f : OrbitPlane → ℝ} {E : Set OrbitPlane}
    {a b ell : ℝ} (hER : E ⊆ rect a b ell) (hf : IntegrableOn f (rect a b ell) volume) :
    |∫ p in E, f p| ≤ ∫ p in rect a b ell, |f p| := by
  have H := norm_integral_le_integral_norm (μ := (volume : Measure OrbitPlane).restrict E) f
  simp only [Real.norm_eq_abs] at H
  have J := setIntegral_mono_set (f := fun p => |f p|) hf.abs
    (Eventually.of_forall fun p => abs_nonneg (f p))
    (Eventually.of_forall fun _ hp => hER hp)
  exact H.trans J

/-- The difference between the fixed-reference mean and the rectangle
mean is bounded by the actual rectangle oscillation divided by reference
area. -/
theorem referenceMean_sub_mean_le {u : OrbitPlane → ℝ} (hu : Continuous u)
    {a b ell : ℝ} {E : Set OrbitPlane} (hER : E ⊆ rect a b ell)
    (hE : 0 < volume.real E) :
    |referenceMean E u-mean a b ell u| ≤
      (∫ p in rect a b ell, |u p-mean a b ell u|)/volume.real E := by
  let c := mean a b ell u
  let V := volume.real E
  have Vpos : 0 < V := hE
  have J : (∫ p in E, u p-c) = V*(referenceMean E u-c) := by
    rw [integral_sub (int_ref hu hER) (int_ref continuous_const hER),
      setIntegral_const, smul_eq_mul]
    unfold referenceMean
    change (∫ p in E, u p)-V*c=V*((∫ p in E, u p)/V-c)
    field_simp [Vpos.ne']
  have L := abs_integral_sub_le hER (int_rect (f := fun p => u p-c) (hu.sub continuous_const) a b ell)
  change |∫ p in E, u p-c| ≤ (∫ p in rect a b ell, |u p-c|) at L
  rw [J, abs_mul, abs_of_nonneg Vpos.le] at L
  exact (le_div_iff₀ Vpos).2 (by simpa only [mul_comm] using L)

/-- Poincaré with an arbitrary fixed positive-area reference subset. -/
theorem reference_poincare {u : OrbitPlane → ℝ} (hu : ContDiff ℝ ∞ u)
    {a b ell : ℝ} (hab : a < b) (hell : 0 < ell) {E : Set OrbitPlane}
    (hER : E ⊆ rect a b ell) (hE : 0 < volume.real E) :
    (∫ p in rect a b ell, |u p-referenceMean E u|) ≤
      (1+volume.real (rect a b ell)/volume.real E)*
      ((b-a)*(∫ p in rect a b ell, |orbD 0 u p|)+
        ell*(∫ p in rect a b ell, |orbD 1 u p|)) := by
  let c := mean a b ell u
  let m := referenceMean E u
  let J := ∫ p in rect a b ell, |u p-c|
  let R := volume.real (rect a b ell)
  let V := volume.real E
  have Rnn : 0 ≤ R := measureReal_nonneg
  have Vpos : 0 < V := hE
  have hC : 0 ≤ 1+R/V := by positivity
  have K := referenceMean_sub_mean_le hu.continuous hER hE
  change |m-c| ≤ J/V at K
  rw [abs_sub_comm] at K
  have B : (∫ p in rect a b ell, |u p-m|) ≤
      (∫ p in rect a b ell, |u p-c|+|c-m|) :=
    setIntegral_mono_on
      (int_rect (hu.continuous.sub continuous_const).abs a b ell)
      (int_rect ((hu.continuous.sub continuous_const).abs.add continuous_const) a b ell)
      (measurableSet_Icc.prod measurableSet_Icc) (fun p _ => by
        rw [show u p-m = (u p-c)+(c-m) by ring]
        exact abs_add_le _ _)
  rw [integral_add (int_rect (f := fun p => |u p-c|)
      (hu.continuous.sub continuous_const).abs a b ell)
    (int_rect (f := fun _ => |c-m|) continuous_const a b ell),
    setIntegral_const, smul_eq_mul] at B
  have P := poincare hu hab hell
  change J ≤ _ at P
  calc
    (∫ p in rect a b ell, |u p-m|) ≤ J+R*|c-m| := B
    _ ≤ J+R*(J/V) := add_le_add le_rfl (mul_le_mul_of_nonneg_left K Rnn)
    _ = (1+R/V)*J := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left P hC

private theorem referenceMean_sub {f g : OrbitPlane → ℝ} (hf : Continuous f)
    (hg : Continuous g) {a b ell : ℝ} {E : Set OrbitPlane} (hER : E ⊆ rect a b ell) :
    referenceMean E (fun p => f p-g p) = referenceMean E f-referenceMean E g := by
  unfold referenceMean
  rw [integral_sub (int_ref hf hER) (int_ref hg hER), sub_div]

/-- The mean-normalized pairwise oscillation has exactly the
gradient-difference bound. -/
theorem reference_pairwise_le {f g : OrbitPlane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {a b ell : ℝ} (hab : a < b) (hell : 0 < ell) {E : Set OrbitPlane}
    (hER : E ⊆ rect a b ell) (hE : 0 < volume.real E) :
    (∫ p in rect a b ell, |(f p-referenceMean E f)-(g p-referenceMean E g)|) ≤
      (1+volume.real (rect a b ell)/volume.real E)*
      ((b-a)*(∫ p in rect a b ell, |orbD 0 f p-orbD 0 g p|)+
        ell*(∫ p in rect a b ell, |orbD 1 f p-orbD 1 g p|)) := by
  have H := reference_poincare (hf.sub hg) hab hell hER hE
  have M := referenceMean_sub hf.continuous hg.continuous hER
  simp only [orbD_sub hf hg, M] at H
  convert H using 1
  apply integral_congr_ae
  filter_upwards with p
  congr 1
  ring

private theorem dist_toL1_eq_abs {μ : Measure OrbitPlane} {f g : OrbitPlane → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    dist (hf.toL1 f) (hg.toL1 g) = ∫ p, |f p-g p| ∂μ := by
  rw [dist_eq_norm, ← Integrable.toL1_sub f g hf hg, Integrable.norm_toL1_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm (hf.sub hg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Pi.sub_apply, Real.norm_eq_abs]

/-- Actual (L^1) convergence of reference-mean-normalized values on a
fixed rectangle, using only the pairwise (L^1) Cauchy property of the two
coordinate gradients. The limit is an ordinary integrable function, not
merely a formal equivalence class. -/
theorem reference_normalized_strong_limit (u : ℕ → OrbitPlane → ℝ)
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) {a b ell : ℝ} (hab : a < b) (hell : 0 < ell)
    {E : Set OrbitPlane} (hER : E ⊆ rect a b ell) (hE : 0 < volume.real E)
    (hX : ∀ eps > (0:ℝ), ∃ N : ℕ, ∀ n m, N ≤ n → N ≤ m →
      (∫ p in rect a b ell, |orbD 0 (u n) p-orbD 0 (u m) p|) < eps)
    (hY : ∀ eps > (0:ℝ), ∃ N : ℕ, ∀ n m, N ≤ n → N ≤ m →
      (∫ p in rect a b ell, |orbD 1 (u n) p-orbD 1 (u m) p|) < eps) :
    ∃ v : OrbitPlane → ℝ, IntegrableOn v (rect a b ell) volume ∧
      (∀ n, IntegrableOn (fun p => u n p-referenceMean E (u n)) (rect a b ell) volume) ∧
      Tendsto (fun n => ∫ p in rect a b ell, |u n p-referenceMean E (u n)-v p|)
        atTop (𝓝 0) := by
  let μ : Measure OrbitPlane := volume.restrict (rect a b ell)
  let f := fun (n : ℕ) (p : OrbitPlane) => u n p-referenceMean E (u n)
  have hi (n : ℕ) : Integrable (f n) μ :=
    int_rect ((hu n).continuous.sub continuous_const) a b ell
  let F : ℕ → Lp ℝ 1 μ := fun n => (hi n).toL1 (f n)
  let C := 1+volume.real (rect a b ell)/volume.real E
  have Cpos : 0 < C := by dsimp [C]; positivity
  have hwidth : 0 < b-a := sub_pos.mpr hab
  have HC : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro eps heps
    let d := eps/(C*((b-a)+ell))
    have hd : 0 < d := by dsimp [d]; positivity
    obtain ⟨N₁,H₁⟩ := hX d hd
    obtain ⟨N₂,H₂⟩ := hY d hd
    refine ⟨max N₁ N₂, ?_⟩
    intro n hn m hm
    have A := H₁ n m ((le_max_left _ _).trans hn) ((le_max_left _ _).trans hm)
    have B := H₂ n m ((le_max_right _ _).trans hn) ((le_max_right _ _).trans hm)
    calc
      dist (F n) (F m) = ∫ p in rect a b ell, |f n p-f m p| :=
        dist_toL1_eq_abs (hi n) (hi m)
      _ ≤ C*((b-a)*(∫ p in rect a b ell, |orbD 0 (u n) p-orbD 0 (u m) p|)+
        ell*(∫ p in rect a b ell, |orbD 1 (u n) p-orbD 1 (u m) p|)) :=
        reference_pairwise_le (hu n) (hu m) hab hell hER hE
      _ < C*((b-a)*d+ell*d) := mul_lt_mul_of_pos_left (add_lt_add
        (mul_lt_mul_of_pos_left A hwidth) (mul_lt_mul_of_pos_left B hell)) Cpos
      _ = eps := by
        dsimp [d]
        field_simp [Cpos.ne', (add_pos hwidth hell).ne']
  obtain ⟨V,hV⟩ := cauchySeq_tendsto_of_complete HC
  let v : OrbitPlane → ℝ := V
  have hv : Integrable v μ := L1.integrable_coeFn V
  refine ⟨v,hv,hi,?_⟩
  have hv' : hv.toL1 v=V := Integrable.toL1_coeFn V hv
  have E (n : ℕ) : dist (F n) V = ∫ p in rect a b ell, |f n p-v p| := by
    calc
      dist (F n) V = dist (F n) (hv.toL1 v) := by rw [hv']
      _ = ∫ p in rect a b ell, |f n p-v p| := dist_toL1_eq_abs (hi n) hv
  have lim := tendsto_iff_dist_tendsto_zero.mp hV
  simp_rw [E] at lim
  exact lim

end TruthMines.Results.KerrDeSitterUniqueness.NativeStrip
