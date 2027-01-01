/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ReflectedCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! # Mean subtraction and traces on actual rectangular strips

The elementary (L^1) Poincaré inequality and the endpoint trace estimate on
a finite rectangular strip follow by integrating the fundamental theorem
of calculus along its coordinate lines. The reference mean uses the
unweighted product Lebesgue measure, not a boundary or weighted mean.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeStrip

/-- The true closed rectangle of a bounded strip. -/
def rect (a b ell : ℝ) : Set OrbitPlane := Icc a b ×ˢ Icc 0 ell

/-- The unweighted average over the closed rectangle. -/
def mean (a b ell : ℝ) (u : OrbitPlane → ℝ) : ℝ :=
  (∫ p in rect a b ell, u p) / ((b - a) * ell)

private theorem intI {f : ℝ → ℝ} (h : Continuous f) (a b : ℝ) :
    IntegrableOn f (Icc a b) volume :=
  h.continuousOn.integrableOn_compact isCompact_Icc

private theorem intR {f : OrbitPlane → ℝ} (h : Continuous f) (a b ell : ℝ) :
    IntegrableOn f (rect a b ell) volume :=
  h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private theorem constI {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    (∫ _x in Icc a b, c) = (b - a) * c := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const]
  simp

private theorem fubiniR {f : OrbitPlane → ℝ} (h : Continuous f) (a b ell : ℝ) :
    (∫ p in rect a b ell, f p) = ∫ x in Icc a b, ∫ y in Icc 0 ell, f (x,y) := by
  have J := intR h a b ell
  unfold rect at J ⊢
  rw [Measure.volume_eq_prod ℝ ℝ] at J ⊢
  exact setIntegral_prod f J

private theorem fubiniR_swap {f : OrbitPlane → ℝ} (h : Continuous f) (a b ell : ℝ) :
    (∫ p in rect a b ell, f p) = ∫ y in Icc 0 ell, ∫ x in Icc a b, f (x,y) := by
  have J : IntegrableOn (fun p : OrbitPlane => f p.swap) (Icc 0 ell ×ˢ Icc a b) volume :=
    (h.comp continuous_swap).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  unfold rect
  rw [Measure.volume_eq_prod ℝ ℝ] at J ⊢
  exact (setIntegral_prod_swap (Icc a b) (Icc 0 ell) f).symm.trans
    (setIntegral_prod _ J)

private theorem constR {a b ell : ℝ} (hab : a ≤ b) (hell : 0 ≤ ell) (c : ℝ) :
    (∫ _p in rect a b ell, c) = ((b-a)*ell)*c := by
  rw [fubiniR continuous_const]
  simp_rw [constI hell, sub_zero, constI hab]
  ring

private theorem integral_snd {f : ℝ → ℝ} (h : Continuous f)
    {a b ell : ℝ} (hab : a ≤ b) :
    (∫ p in rect a b ell, f p.2) = (b-a)*(∫ y in Icc 0 ell, f y) := by
  rw [fubiniR (f := fun p => f p.2) (h.comp continuous_snd)]
  exact constI hab (∫ y in Icc 0 ell, f y)

private theorem integral_fst {f : ℝ → ℝ} (h : Continuous f)
    {a b ell : ℝ} (hell : 0 ≤ ell) :
    (∫ p in rect a b ell, f p.1) = ell*(∫ x in Icc a b, f x) := by
  rw [fubiniR_swap (f := fun p => f p.1) (h.comp continuous_fst)]
  simpa only [sub_zero] using constI hell (∫ x in Icc a b, f x)

private theorem line_oscillation {f D : ℝ → ℝ} (hD : Continuous D)
    (hf : ∀ x, HasDerivAt f (D x) x) {a b x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ ∫ t in Icc a b, |D t| := by
  have H : ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b →
      |f t - f s| ≤ ∫ z in Icc a b, |D z| := by
    intro s t hs hst ht
    have R := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => hf z) (hD.intervalIntegrable s t)
    have B := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := D) hst
    rw [R] at B
    have C := intervalIntegral.integral_mono_interval (μ := volume) hs hst ht
      (ae_of_all _ (fun z => abs_nonneg (D z))) (hD.abs.intervalIntegrable a b)
    rw [intervalIntegral.integral_of_le (hs.trans (hst.trans ht)),
      ← integral_Icc_eq_integral_Ioc] at C
    exact B.trans C
  rcases le_total x y with h | h
  · rw [abs_sub_comm]
    exact H hx.1 h hy.2
  · exact H hy.1 h hx.2

private theorem oscR {u : OrbitPlane → ℝ} (hu : ContDiff ℝ ∞ u)
    {a b ell : ℝ} {p q : OrbitPlane} (hp : p ∈ rect a b ell)
    (hq : q ∈ rect a b ell) :
    |u p - u q| ≤
      (∫ t in Icc a b, |orbD 0 u (t,p.2)|) +
      (∫ t in Icc 0 ell, |orbD 1 u (q.1,t)|) := by
  have X := line_oscillation
    ((orbD_smooth hu 0).continuous.comp (continuous_id.prodMk continuous_const))
    (fun t => sliceX_hasDeriv hu t p.2) hp.1 hq.1
  have Y := line_oscillation
    ((orbD_smooth hu 1).continuous.comp (continuous_const.prodMk continuous_id))
    (fun t => sliceY_hasDeriv hu q.1 t) hp.2 hq.2
  have H : u p - u q = (u p - u (q.1,p.2)) + (u (q.1,p.2) - u q) := by ring
  rw [H]
  exact (abs_add_le _ _).trans (add_le_add X Y)

/-- The actual (L^1) Poincaré estimate with explicit side lengths. -/
theorem poincare {u : OrbitPlane → ℝ} (hu : ContDiff ℝ ∞ u)
    {a b ell : ℝ} (hab : a < b) (hell : 0 < ell) :
    (∫ p in rect a b ell, |u p - mean a b ell u|) ≤
      (b-a)*(∫ p in rect a b ell, |orbD 0 u p|) +
      ell*(∫ p in rect a b ell, |orbD 1 u p|) := by
  let H := fun y : ℝ => ∫ t in Icc a b, |orbD 0 u (t,y)|
  let V := fun x : ℝ => ∫ t in Icc 0 ell, |orbD 1 u (x,t)|
  have hH : Continuous H :=
    continuous_parametric_integral_of_continuous
      (f := fun y t => |orbD 0 u (t,y)|)
      ((orbD_smooth hu 0).continuous.abs.comp continuous_swap) isCompact_Icc
  have hV : Continuous V :=
    continuous_parametric_integral_of_continuous
      (f := fun x t => |orbD 1 u (x,t)|) (orbD_smooth hu 1).continuous.abs
      isCompact_Icc
  let A := (b-a)*ell
  let M := mean a b ell u
  let G := ∫ p in rect a b ell, |orbD 1 u p|
  have Apos : 0 < A := mul_pos (sub_pos.mpr hab) hell
  have hGV : G = ∫ x in Icc a b, V x :=
    fubiniR (orbD_smooth hu 1).continuous.abs a b ell
  have hHH : (∫ y in Icc 0 ell, H y) = ∫ p in rect a b ell, |orbD 0 u p| :=
    (fubiniR_swap (orbD_smooth hu 0).continuous.abs a b ell).symm
  have hpt (p : OrbitPlane) (hp : p ∈ rect a b ell) :
      |u p-M| ≤ H p.2 + G/(b-a) := by
    have hF : Continuous (fun q => u p-u q) := continuous_const.sub hu.continuous
    have hB : Continuous (fun q : OrbitPlane => H p.2+V q.1) :=
      continuous_const.add (hV.comp continuous_fst)
    have hJ : (∫ q in rect a b ell, u p-u q) = A*(u p-M) := by
      rw [integral_sub (intR continuous_const a b ell) (intR hu.continuous a b ell),
        constR hab.le hell.le]
      change A*u p - (∫ q in rect a b ell, u q) = A*(u p-M)
      dsimp [M, mean]
      change A*u p - (∫ q in rect a b ell, u q) =
        A*(u p - (∫ q in rect a b ell, u q)/A)
      field_simp [Apos.ne']
    have L := norm_integral_le_integral_norm (μ := volume.restrict (rect a b ell))
      (fun q => u p-u q)
    simp only [Real.norm_eq_abs] at L
    change |∫ q in rect a b ell, u p-u q| ≤ (∫ q in rect a b ell, |u p-u q|) at L
    rw [hJ, abs_mul, abs_of_nonneg Apos.le] at L
    have B := setIntegral_mono_on (intR hF.abs a b ell) (intR hB a b ell)
      (measurableSet_Icc.prod measurableSet_Icc)
      (fun q hq => oscR hu hp hq)
    have C : (∫ q in rect a b ell, H p.2+V q.1) = A*H p.2 + ell*G := by
      rw [integral_add (intR (f := fun _ => H p.2) continuous_const a b ell)
        (intR (f := fun q => V q.1) (hV.comp continuous_fst) a b ell),
        constR hab.le hell.le, integral_fst hV hell.le, ← hGV]
    have E := L.trans (B.trans_eq C)
    apply (le_of_mul_le_mul_left ?_ Apos)
    calc
      A*|u p-M| ≤ A*H p.2+ell*G := E
      _ = A*(H p.2+G/(b-a)) := by
        dsimp [A]
        field_simp [sub_ne_zero.mpr hab.ne']
  have L := setIntegral_mono_on
    (intR (hu.continuous.sub continuous_const).abs a b ell)
    (intR ((hH.comp continuous_snd).add continuous_const) a b ell)
    (measurableSet_Icc.prod measurableSet_Icc) hpt
  change (∫ p in rect a b ell, |u p-M|) ≤
    (∫ p in rect a b ell, H p.2+G/(b-a)) at L
  rw [integral_add (intR (f := fun p => H p.2) (hH.comp continuous_snd) a b ell)
      (intR (f := fun _ => G/(b-a)) continuous_const a b ell), integral_snd hH hab.le, hHH,
      constR hab.le hell.le] at L
  have E : (b-a)*ell*(G/(b-a)) = ell*G := by
    field_simp [sub_ne_zero.mpr hab.ne']
  rw [E] at L
  exact L

/-- Unweighted (L^1) trace inequality, valid at every horizontal slice,
including both edges. -/
theorem trace_le {u : OrbitPlane → ℝ} (hu : ContDiff ℝ ∞ u)
    {a b ell edge : ℝ} (_hab : a < b) (hell : 0 < ell) (he : edge ∈ Icc 0 ell) :
    (∫ x in Icc a b, |u (x,edge)|) ≤
      (∫ p in rect a b ell, |u p|)/ell +
      (∫ p in rect a b ell, |orbD 1 u p|) := by
  let F := fun x : ℝ => ∫ y in Icc 0 ell, |u (x,y)|
  let V := fun x : ℝ => ∫ y in Icc 0 ell, |orbD 1 u (x,y)|
  have hF : Continuous F := continuous_parametric_integral_of_continuous
    (f := fun x y => |u (x,y)|) hu.continuous.abs isCompact_Icc
  have hV : Continuous V := continuous_parametric_integral_of_continuous
    (f := fun x y => |orbD 1 u (x,y)|) (orbD_smooth hu 1).continuous.abs isCompact_Icc
  have hpt (x : ℝ) : |u (x,edge)| ≤ F x/ell+V x := by
    have K : Continuous (fun y => |u (x,y)|) :=
      hu.continuous.abs.comp (continuous_const.prodMk continuous_id)
    have J := setIntegral_mono_on
      (intI (f := fun _ => |u (x,edge)|) continuous_const 0 ell)
      (intI (f := fun y => |u (x,y)|+V x) (K.add continuous_const) 0 ell) measurableSet_Icc
      (fun y hy => by
        have R := line_oscillation
          ((orbD_smooth hu 1).continuous.comp (continuous_const.prodMk continuous_id))
          (fun t => sliceY_hasDeriv hu x t) he hy
        change |u (x,edge)-u (x,y)| ≤ V x at R
        have T := abs_add_le (u (x,edge)-u (x,y)) (u (x,y))
        rw [sub_add_cancel] at T
        change |u (x,edge)| ≤ |u (x,y)|+V x
        linarith)
    rw [constI hell.le, sub_zero, integral_add (intI K 0 ell)
      (intI (f := fun _ => V x) continuous_const 0 ell), constI hell.le, sub_zero] at J
    change ell*|u (x,edge)| ≤ F x + ell*V x at J
    apply (le_of_mul_le_mul_left ?_ hell)
    calc
      ell*|u (x,edge)| ≤ F x+ell*V x := J
      _ = ell*(F x/ell+V x) := by field_simp [hell.ne']
  have L := setIntegral_mono_on
    (intI (hu.continuous.abs.comp (continuous_id.prodMk continuous_const)) a b)
    (intI ((hF.div_const ell).add hV) a b) measurableSet_Icc
    (fun x _ => hpt x)
  change (∫ x in Icc a b, |u (x,edge)|) ≤ (∫ x in Icc a b, F x/ell+V x) at L
  have HF : (∫ p in rect a b ell, |u p|) = ∫ x in Icc a b, F x :=
    fubiniR hu.continuous.abs a b ell
  have HV : (∫ p in rect a b ell, |orbD 1 u p|) = ∫ x in Icc a b, V x :=
    fubiniR (orbD_smooth hu 1).continuous.abs a b ell
  rw [integral_add (intI (f := fun x => F x/ell) (hF.div_const ell) a b) (intI hV a b),
    integral_div, ← HF, ← HV] at L
  exact L

/-- The same trace inequality after subtraction of the true reference mean. -/
theorem trace_mean_le {u : OrbitPlane → ℝ} (hu : ContDiff ℝ ∞ u)
    {a b ell edge : ℝ} (hab : a < b) (hell : 0 < ell) (he : edge ∈ Icc 0 ell) :
    (∫ x in Icc a b, |u (x,edge)-mean a b ell u|) ≤
      (∫ p in rect a b ell, |u p-mean a b ell u|)/ell +
      (∫ p in rect a b ell, |orbD 1 u p|) := by
  let v := fun p => u p-mean a b ell u
  have hv : ContDiff ℝ ∞ v := hu.sub contDiff_const
  have E : orbD 1 v = orbD 1 u := by
    funext p
    have K := orbD_sub (H := fun _ => mean a b ell u) hu contDiff_const p 1
    change orbD 1 v p = _ at K
    rw [K]
    simp [orbD]
  have L := trace_le hv hab hell he
  rw [E] at L
  exact L

end TruthMines.Results.KerrDeSitterUniqueness.NativeStrip
