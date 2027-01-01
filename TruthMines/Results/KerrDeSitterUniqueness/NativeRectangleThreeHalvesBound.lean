/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeStripMeanClosure
import all TruthMines.Results.KerrDeSitterUniqueness.NativeStripPoincare
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-! # Three-halves rectangle moment from a controlled trace subset

The conditional estimate used in the local compactness argument: the
two ordinary coordinate derivative moments and a controlled trace on
a set of uniformly positive length bound the full bulk value moment.
The reference value is arbitrary and need not be the rectangle mean.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeStrip

private theorem threeHalves_holder {X : Type*} [MeasurableSpace X]
    (mu : Measure X) [IsFiniteMeasure mu] {f : X → ℝ}
    (hf : AEStronglyMeasurable f mu) (h0 : ∀ x, 0 ≤ f x)
    (hi : Integrable (fun x => f x ^ (3/2:ℝ)) mu) :
    (∫ x, f x ∂mu) ≤ (∫ x, f x^(3/2:ℝ) ∂mu)^(2/3:ℝ) *
      (mu.real univ)^(1/3:ℝ) := by
  have hm : MemLp f (ENNReal.ofReal (3/2:ℝ)) mu := by
    apply (integrable_norm_rpow_iff hf (by norm_num) ENNReal.ofReal_ne_top).mp
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (3/2:ℝ))]
    refine hi.congr ?_
    filter_upwards with x
    rw [abs_of_nonneg (h0 x)]
  have hp : (3/2:ℝ).HolderConjugate 3 := Real.holderConjugate_iff.mpr (by norm_num)
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=mu) hp
    (ae_of_all _ h0) (ae_of_all _ fun _ => zero_le_one) hm (memLp_const (1:ℝ))
  simpa [Real.one_rpow, integral_const, smul_eq_mul, show (1/(3/2):ℝ)=2/3 by norm_num]
    using H

private theorem continuous_threeHalves {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) : Continuous (fun x => f x^(3/2:ℝ)) :=
  hf.rpow_const (fun _ => Or.inr (by norm_num))

private theorem line_threeHalves {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ x, 0 ≤ f x) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Icc a b, f x)^(3/2:ℝ) ≤
      (∫ x in Icc a b, f x^(3/2:ℝ)) * (b-a)^(1/2:ℝ) := by
  let mu := (volume : Measure ℝ).restrict (Icc a b)
  let _ : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  have H := threeHalves_holder mu hf.aestronglyMeasurable h0
    (intI (continuous_threeHalves hf) a b)
  have hvol : mu.real univ = b-a := by
    rw [show mu = volume.restrict (Icc a b) by rfl,
      measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le hab]
  rw [hvol] at H
  have hI : 0 ≤ (∫ x in Icc a b, f x) := integral_nonneg h0
  have hJ : 0 ≤ (∫ x in Icc a b, f x^(3/2:ℝ)) :=
    integral_nonneg fun x => Real.rpow_nonneg (h0 x) _
  have L := Real.rpow_le_rpow hI H (by norm_num : 0 ≤ (3/2:ℝ))
  rw [Real.mul_rpow (Real.rpow_nonneg hJ _) (Real.rpow_nonneg (sub_nonneg.mpr hab) _),
    ← Real.rpow_mul hJ, ← Real.rpow_mul (sub_nonneg.mpr hab),
    show (2/3:ℝ)*(3/2)=1 by norm_num, Real.rpow_one,
    show (1/3:ℝ)*(3/2)=1/2 by norm_num] at L
  exact L

private theorem bulk_holder {f : OrbitPlane → ℝ} (hf : Continuous f)
    (h0 : ∀ x, 0 ≤ f x) {a b ell : ℝ} (hab : a ≤ b) (hell : 0 ≤ ell) :
    (∫ x in rect a b ell, f x) ≤
      (∫ x in rect a b ell, f x^(3/2:ℝ))^(2/3:ℝ) * ((b-a)*ell)^(1/3:ℝ) := by
  let mu := (volume : Measure OrbitPlane).restrict (rect a b ell)
  let _ : IsFiniteMeasure mu :=
    isFiniteMeasure_restrict.mpr (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have H := threeHalves_holder mu hf.aestronglyMeasurable h0
    (intR (continuous_threeHalves hf) a b ell)
  have hvol : mu.real univ = (b-a)*ell := by
    rw [show mu = volume.restrict (rect a b ell) by rfl, measureReal_restrict_apply_univ,
      volume_rect hab hell]
  rw [hvol] at H
  exact H

private theorem mean_pointwise_le {u : OrbitPlane → ℝ} (hu : ContDiff ℝ ∞ u)
    {a b ell : ℝ} (hab : a < b) (hell : 0 < ell)
    (p : OrbitPlane) (hp : p ∈ rect a b ell) :
    |u p-mean a b ell u| ≤
      (∫ t in Icc a b, |orbD 0 u (t,p.2)|) +
      (∫ q in rect a b ell, |orbD 1 u q|)/(b-a) := by
  let H := ∫ t in Icc a b, |orbD 0 u (t,p.2)|
  let V := fun x : ℝ => ∫ t in Icc 0 ell, |orbD 1 u (x,t)|
  have hV : Continuous V := continuous_parametric_integral_of_continuous
    (f := fun x t => |orbD 1 u (x,t)|) (orbD_smooth hu 1).continuous.abs isCompact_Icc
  let A := (b-a)*ell
  let M := mean a b ell u
  let G := ∫ q in rect a b ell, |orbD 1 u q|
  have hA : 0 < A := mul_pos (sub_pos.mpr hab) hell
  have hGV : G = ∫ x in Icc a b, V x :=
    fubiniR (orbD_smooth hu 1).continuous.abs a b ell
  have hF : Continuous (fun q => u p-u q) := continuous_const.sub hu.continuous
  have hB : Continuous (fun q : OrbitPlane => H+V q.1) :=
    continuous_const.add (hV.comp continuous_fst)
  have hJ : (∫ q in rect a b ell, u p-u q) = A*(u p-M) := by
    rw [integral_sub (intR continuous_const a b ell) (intR hu.continuous a b ell),
      constR hab.le hell.le]
    change A*u p - (∫ q in rect a b ell, u q) =
      A*(u p - (∫ q in rect a b ell, u q)/A)
    field_simp [hA.ne']
  have L := norm_integral_le_integral_norm (μ := volume.restrict (rect a b ell))
    (fun q => u p-u q)
  simp only [Real.norm_eq_abs] at L
  change |∫ q in rect a b ell, u p-u q| ≤ (∫ q in rect a b ell, |u p-u q|) at L
  rw [hJ, abs_mul, abs_of_nonneg hA.le] at L
  have B := setIntegral_mono_on (intR hF.abs a b ell) (intR hB a b ell)
    (measurableSet_Icc.prod measurableSet_Icc) (fun q hq => oscR hu hp hq)
  have C : (∫ q in rect a b ell, H+V q.1) = A*H + ell*G := by
    rw [integral_add (intR (f := fun _ => H) continuous_const a b ell)
      (intR (f := fun q => V q.1) (hV.comp continuous_fst) a b ell),
      constR hab.le hell.le, integral_fst hV hell.le, ← hGV]
  have E := L.trans (B.trans_eq C)
  change |u p-M| ≤ H+G/(b-a)
  apply le_of_mul_le_mul_left _ hA
  calc
    A*|u p-M| ≤ A*H+ell*G := E
    _ = A*(H+G/(b-a)) := by dsimp [A]; field_simp [sub_ne_zero.mpr hab.ne']

private theorem trace_subset_mean_bound {u : OrbitPlane → ℝ} (hu : Continuous u)
    {a b ell e m C m0 : ℝ} (_hC : 0 ≤ C) (hm0 : 0 < m0)
    (good : Set ℝ) (hg : MeasurableSet good) (hsub : good ⊆ Icc a b)
    (hsize : m0 ≤ volume.real good) (hgood : ∀ x ∈ good, |u (x,e)-m| ≤ C) :
    |mean a b ell u-m| ≤ C +
      (∫ x in Icc a b, |u (x,e)-mean a b ell u|)/m0 := by
  let M := mean a b ell u
  let V := volume.real good
  let F := fun x : ℝ => |u (x,e)-M|
  let J := ∫ x in Icc a b, F x
  have hV : 0 < V := hm0.trans_le hsize
  have hJ : 0 ≤ J := integral_nonneg fun _ => abs_nonneg _
  have hF : Continuous F :=
    ((hu.comp (continuous_id.prodMk continuous_const)).sub continuous_const).abs
  have hi : IntegrableOn F good := (intI hF a b).mono_set hsub
  have hconst (c:ℝ) : IntegrableOn (fun _ : ℝ => c) good :=
    (intI continuous_const a b).mono_set hsub
  have hp (x:ℝ) (hx:x∈good) : |M-m| ≤ C+F x := by
    have H := abs_add_le (M-u (x,e)) (u (x,e)-m)
    rw [show M-u (x,e)+(u (x,e)-m)=M-m by ring, abs_sub_comm M (u (x,e))] at H
    exact H.trans (by unfold F; linarith [hgood x hx])
  have hh := setIntegral_mono_on (hconst |M-m|) ((hconst C).add hi) hg hp
  change (∫ _x in good, |M-m|) ≤ ∫ x in good, C+F x at hh
  rw [integral_add (hconst C) hi, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul] at hh
  have hsmall : (∫ x in good, F x) ≤ J :=
    setIntegral_mono_set (intI hF a b) (ae_of_all _ fun _ => abs_nonneg _)
      (ae_of_all _ fun _ hx => hsub hx)
  change |M-m| ≤ C+J/m0
  calc
    |M-m| ≤ C+J/V := by
      apply le_of_mul_le_mul_left _ hV
      calc V*|M-m| ≤ V*C+J := hh.trans (add_le_add_right hsmall _)
        _ = V*(C+J/V) := by field_simp [hV.ne']
    _ ≤ C+J/m0 := add_le_add le_rfl (div_le_div_of_nonneg_left hJ hm0 hsize)

private theorem pow_add_bound {a b:ℝ} (ha:0≤a) (hb:0≤b) :
    (a+b)^(3/2:ℝ) ≤ (2:ℝ)^(3/2:ℝ)*(a^(3/2:ℝ)+b^(3/2:ℝ)) := by
  rcases le_total a b with h|h
  · calc _ ≤ (2*b)^(3/2:ℝ) :=
      Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) (by norm_num)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num:0≤(2:ℝ)) hb]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg ha _)) (by positivity)
  · calc _ ≤ (2*a)^(3/2:ℝ) :=
      Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) (by norm_num)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num:0≤(2:ℝ)) ha]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hb _)) (by positivity)

/-- On a fixed actual product rectangle, two bounded coordinate
three-halves moments and a trace controlled on a measurable subset of
positive length bound the value moment relative to that trace level. -/
theorem fixed_rectangle_threeHalves_bound_of_good_trace {a b ell e E C m0 : ℝ}
    (hab : a < b) (hell : 0 < ell) (he : e ∈ Icc 0 ell)
    (hE : 0 ≤ E) (hC : 0 ≤ C) (hm0 : 0 < m0) :
    ∃ K ≥ 0, ∀ u : OrbitPlane → ℝ, ContDiff ℝ ∞ u →
      (∫ p in rect a b ell, |orbD 0 u p|^(3/2:ℝ)) +
      (∫ p in rect a b ell, |orbD 1 u p|^(3/2:ℝ)) ≤ E →
      ∀ (m : ℝ) (good : Set ℝ), MeasurableSet good → good ⊆ Icc a b →
        m0 ≤ volume.real good → (∀ s ∈ good, |u (s,e)-m| ≤ C) →
        IntegrableOn (fun p => |u p-m|^(3/2:ℝ)) (rect a b ell) ∧
        (∫ p in rect a b ell, |u p-m|^(3/2:ℝ)) ≤ K := by
  let A := (b-a)*ell
  let D := E^(2/3:ℝ)*A^(1/3:ℝ)
  let B := C+(((b-a+ell)*D)/ell + D)/m0
  let Q := D/(b-a)+B
  have hA : 0 < A := mul_pos (sub_pos.mpr hab) hell
  have hD : 0 ≤ D := by positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let K := (2:ℝ)^(3/2:ℝ)*((b-a)*((b-a)^(1/2:ℝ)*E) + A*Q^(3/2:ℝ))
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro u hu hgrad m good hg hsub hsize hgood
  let G (i : Fin 2) := ∫ p in rect a b ell, |orbD i u p|^(3/2:ℝ)
  have hG0 (i:Fin 2) : 0 ≤ G i := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hG (i:Fin 2) : G i ≤ E := by
    fin_cases i
    · exact (le_add_of_nonneg_right (hG0 1)).trans hgrad
    · exact (le_add_of_nonneg_left (hG0 0)).trans hgrad
  have hL (i:Fin 2) : (∫ p in rect a b ell, |orbD i u p|) ≤ D := by
    refine (bulk_holder (orbD_smooth hu i).continuous.abs (fun _ => abs_nonneg _) hab.le hell.le).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (hG0 i) (hG i) (by norm_num)) (Real.rpow_nonneg hA.le _)
  have hmean := trace_subset_mean_bound (ell := ell) hu.continuous hC hm0 good hg hsub hsize hgood
  have htrace := trace_mean_le hu hab hell he
  have hpoin := poincare hu hab hell
  have hbulk : (∫ p in rect a b ell, |u p-mean a b ell u|) ≤ (b-a+ell)*D := by
    refine hpoin.trans ?_
    calc
      _ ≤ (b-a)*D+ell*D :=
        add_le_add (mul_le_mul_of_nonneg_left (hL 0) (sub_nonneg.mpr hab.le))
          (mul_le_mul_of_nonneg_left (hL 1) hell.le)
      _ = _ := by ring
  have hM : |mean a b ell u-m| ≤ B := by
    refine hmean.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hm0.le))
    exact htrace.trans (add_le_add (div_le_div_of_nonneg_right hbulk hell.le) (hL 1))
  let H (y:ℝ) := ∫ t in Icc a b, |orbD 0 u (t,y)|
  let J (y:ℝ) := ∫ t in Icc a b, |orbD 0 u (t,y)|^(3/2:ℝ)
  have hH : Continuous H := continuous_parametric_integral_of_continuous
    (f := fun y t => |orbD 0 u (t,y)|)
    ((orbD_smooth hu 0).continuous.abs.comp continuous_swap) isCompact_Icc
  have hJ : Continuous J := continuous_parametric_integral_of_continuous
    (f := fun y t => |orbD 0 u (t,y)|^(3/2:ℝ))
    ((continuous_threeHalves (orbD_smooth hu 0).continuous.abs).comp continuous_swap) isCompact_Icc
  have hHp : ∀ y, 0 ≤ H y := fun _ => integral_nonneg fun _ => abs_nonneg _
  have hHJ (y:ℝ) : (H y)^(3/2:ℝ) ≤ J y * (b-a)^(1/2:ℝ) :=
    line_threeHalves ((orbD_smooth hu 0).continuous.abs.comp
      (continuous_id.prodMk continuous_const)) (fun _ => abs_nonneg _) hab.le
  have hI : (∫ y in Icc 0 ell, (H y)^(3/2:ℝ)) ≤ E*(b-a)^(1/2:ℝ) := by
    have h := setIntegral_mono_on (intI (continuous_threeHalves hH) 0 ell)
      (intI (hJ.mul continuous_const) 0 ell) measurableSet_Icc (fun y _ => hHJ y)
    change (∫ y in Icc 0 ell, (H y)^(3/2:ℝ)) ≤
      ∫ y in Icc 0 ell, J y * (b-a)^(1/2:ℝ) at h
    rw [integral_mul_const] at h
    have hF := fubiniR_swap (continuous_threeHalves (orbD_smooth hu 0).continuous.abs) a b ell
    change G 0 = ∫ y in Icc 0 ell, J y at hF
    rw [← hF] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hG 0) (by positivity))
  have hpoint (p:OrbitPlane) (hp:p∈rect a b ell) :
      |u p-m|^(3/2:ℝ) ≤ (2:ℝ)^(3/2:ℝ)*((H p.2)^(3/2:ℝ)+Q^(3/2:ℝ)) := by
    have h := mean_pointwise_le hu hab hell p hp
    have h' := abs_add_le (u p-mean a b ell u) (mean a b ell u-m)
    rw [show u p-mean a b ell u+(mean a b ell u-m)=u p-m by ring] at h'
    have hbnd : |u p-m| ≤ H p.2 + Q := by
      have hL' := div_le_div_of_nonneg_right (hL 1) (sub_nonneg.mpr hab.le)
      unfold Q
      linarith
    exact (Real.rpow_le_rpow (abs_nonneg _) hbnd (by norm_num)).trans
      (pow_add_bound (hHp _) hQ)
  have hInt : IntegrableOn (fun p => |u p-m|^(3/2:ℝ)) (rect a b ell) :=
    intR (continuous_threeHalves (hu.continuous.sub continuous_const).abs) a b ell
  refine ⟨hInt, ?_⟩
  have hF : Continuous (fun p:OrbitPlane => (H p.2)^(3/2:ℝ)) :=
    (continuous_threeHalves hH).comp continuous_snd
  have h := setIntegral_mono_on hInt
    (intR (continuous_const.mul (hF.add continuous_const)) a b ell)
    (measurableSet_Icc.prod measurableSet_Icc) hpoint
  change (∫ p in rect a b ell, |u p-m|^(3/2:ℝ)) ≤
    ∫ p in rect a b ell, (2:ℝ)^(3/2:ℝ)*((H p.2)^(3/2:ℝ)+Q^(3/2:ℝ)) at h
  rw [integral_const_mul, integral_add (intR hF a b ell) (intR continuous_const a b ell),
    integral_snd (continuous_threeHalves hH) hab.le, constR hab.le hell.le] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity))
  rw [mul_comm ((b-a)^(1/2:ℝ)) E]
  exact mul_le_mul_of_nonneg_left hI (sub_nonneg.mpr hab.le)

end TruthMines.Results.KerrDeSitterUniqueness.NativeStrip
