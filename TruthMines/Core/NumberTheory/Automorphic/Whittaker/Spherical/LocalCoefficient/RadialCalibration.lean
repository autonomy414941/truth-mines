/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.RootIntegration
public import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas

/-! # Common radial inversion and its scalar calibration

One inversion identity treats every cutoff. The comparison with the ordinary simple intertwining kernel is the closed-unit cutoff case.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

open Arith Intertwining

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "μ" => unitAdditiveHaar v
local notation "q" => (v.asIdeal.absNorm : ℂ)

section RawWeight

open Set Metric MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal Classical

open Arith Intertwining


def simpleRawWeight (r : ℂ) : Fv → ℂ :=
  Function.extend (Units.val : Fvˣ → Fv)
    (fun a => q^v.ord a * r^(-v.ord a)) (fun _ => 0)

theorem simpleRawWeight_unit (r : ℂ) (a : Fvˣ) :
    simpleRawWeight v r (a:Fv) = q^v.ord a * r^(-v.ord a) :=
  (Place.fin v).measurableEmbedding_val.injective.extend_apply _ _ a

theorem simpleRawWeight_zero (r : ℂ) : simpleRawWeight v r 0 = 0 := by
  unfold simpleRawWeight
  rw [Function.extend_apply']
  rintro ⟨a,ha⟩
  exact a.ne_zero ha

theorem simpleRawWeight_measurable (r : ℂ) : Measurable (simpleRawWeight v r) := by
  have h : Measurable (fun k : ℤ => q^k*r^(-k)) := measurable_of_countable _
  exact (Place.fin v).measurableEmbedding_val.measurable_extend (h.comp v.continuous_ord.measurable)
    measurable_const

theorem additiveHaar_inv_weighted_integrable (f : Fv → ℂ) :
    Integrable (fun x : Fv => ((Place.fin v).moduleCharacter x)⁻¹ • f x⁻¹) μ ↔
      Integrable (fun x : Fv => ((Place.fin v).moduleCharacter x)⁻¹ • f x) μ := by
  simp only [unitAdditiveHaar,
    integrable_inv_smul_measure (finitePlace_dx_integers_ne_zero v)
      (finitePlace_dx_integers_ne_top v)]
  rw [← ((Place.fin v).densityDmul_transfer_comp (fun x => f x⁻¹)).1,
    ← ((Place.fin v).densityDmul_transfer_comp f).1]
  simpa only [Function.comp_def,Units.val_inv_eq_inv_val] using
    (Measure.measurePreserving_inv (Place.fin v).densityDmul).integrable_comp_emb
      (Homeomorph.inv Fvˣ).measurableEmbedding (g := fun a : Fvˣ => f a.val)

theorem simpleRawWeight_cutoff_integrable {n : ℕ} {i j : Fin n} (α : Fin n → ℂˣ)
    (h : IsSimpleRoot i j) (hr : ‖(α i : ℂ)/α j‖<1) (m : ℕ) :
    Integrable (fun x : Fv =>
      if x⁻¹ ∈ rootCutoff v m then simpleRawWeight v ((α i : ℂ)/α j) x else 0) μ := by
  let r : ℂ := (α i : ℂ)/α j
  let k := simpleRawWeight v r
  let f := simpleIntertwiningKernel v α h 1
  let C := max (v.asIdeal.absNorm : ℝ) (max 1 ‖r⁻¹‖)
  let D := C^m*C^m
  have hC : 1≤C := (le_max_left _ _).trans (le_max_right _ _)
  have hD : 0≤D := by positivity
  have hDint : Integrable ((closedBall (0:Fv) 1).indicator (fun _ => D)) μ := by
    apply IntegrableOn.integrable_indicator _ measurableSet_closedBall
    exact (continuous_const : Continuous (fun _x : Fv => D)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hint := simpleIntertwiningKernel_integrable_one v α h hr
  apply (hDint.add hint.norm).mono'
  · have hset : MeasurableSet {x : Fv | x⁻¹ ∈ rootCutoff v m} :=
      measurable_inv (rootCutoff_measurable v m)
    exact ((simpleRawWeight_measurable v r).ite hset measurable_const).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    change ‖(if x⁻¹∈rootCutoff v m then k x else 0 : ℂ)‖ ≤
      (closedBall (0:Fv) 1).indicator (fun _ => D) x + ‖f x‖
    have hnon : 0≤(closedBall (0:Fv) 1).indicator (fun _ => D) x := by
      by_cases hx : x∈closedBall (0:Fv) 1 <;> simp [hx,hD]
    by_cases hwin : x⁻¹∈rootCutoff v m
    · rw [ite_eq_left hwin]
      by_cases hx : x=0
      · subst x
        simp [k,simpleRawWeight_zero]
        exact add_nonneg hD (norm_nonneg _)
      let a : Fvˣ := Units.mk0 x hx
      have hka : k x = q^v.ord a * r^(-v.ord a) := simpleRawWeight_unit v r a
      by_cases hO : x∈closedBall (0:Fv) 1
      · have hxnorm : ‖x‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hO
        have hinv : ‖x⁻¹‖ = v.step^v.ord a := by
          change ‖(a : Fv)⁻¹‖ = _
          simpa only [Units.val_inv_eq_inv_val,v.ord_inv,neg_neg] using v.norm_eq a⁻¹
        have hlow : 0 ≤ v.ord a := (v.ord_nonneg_iff a).mpr hxnorm
        have hhigh : v.ord a ≤ (m:ℤ) := by
          change ‖x⁻¹‖ ≤ v.step^m at hwin
          apply (zpow_right_strictMono₀ v.one_lt_step).le_iff_le.mp
          simpa only [← hinv,zpow_natCast] using hwin
        let t := (v.ord a).toNat
        have ht : (t:ℤ) = v.ord a := Int.toNat_of_nonneg hlow
        have htt : t≤m := by omega
        rw [Set.indicator_of_mem hO]
        have hn : ‖k x‖ = (v.asIdeal.absNorm : ℝ)^t * ‖r⁻¹‖^t := by
          rw [hka,← ht,_root_.zpow_neg,zpow_natCast,zpow_natCast,← inv_pow,norm_mul,norm_pow,norm_pow]
          simp
        have hq : (v.asIdeal.absNorm : ℝ) ^ t ≤ C ^ m :=
          (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _).trans
            ((pow_right_mono₀ hC) htt)
        have hrb : ‖r⁻¹‖^t ≤ C^m :=
          (pow_le_pow_left₀ (norm_nonneg _) ((le_max_right _ _).trans (le_max_right _ _)) _).trans
            ((pow_right_mono₀ hC) htt)
        exact (hn.le.trans (mul_le_mul hq hrb (by positivity) (by positivity))).trans (le_add_of_nonneg_right (norm_nonneg (f x)))
      · rw [Set.indicator_of_notMem hO,zero_add,hka]
        have hgt : 1<‖(a:Fv)‖ := by
          change 1<‖x‖
          exact lt_of_not_ge (fun hh => hO (by simpa only [mem_closedBall,dist_zero_right] using hh))
        exact (congrArg norm (simpleIntertwiningKernel_nonintegral v α h a hgt).symm).le
    · rw [ite_eq_right hwin,norm_zero]
      exact add_nonneg hnon (norm_nonneg _)

end RawWeight

section CutoffInversion

open Matrix Set Metric Topology MeasureTheory MeasureTheory.Measure
open scoped Classical

open Arith Intertwining

variable (α : Fin n → ℂˣ) {i j : Fin n}
local notation "r" => ((α i : ℂ)/(α j : ℂ))
local notation "B" => (fun m : ℕ => (rootCutoff v m : Set Fv))

private def radialCutoffTest (r₀ : ℂ) (χ : Multiplicative Fv →* ℂˣ) (m : ℕ) : Fv → ℂ :=
  (B m).indicator (fun y =>
    if hy : y=0 then 0 else r₀ ^ v.ord (Units.mk0 y hy)*charVal v χ y)

private theorem radialCutoffTest_apply (r₀ : ℂ) (χ : Multiplicative Fv →* ℂˣ) (m : ℕ) (y : Fv) :
    ((Place.fin v).moduleCharacter y)⁻¹ • radialCutoffTest v r₀ χ m y =
      (B m).indicator (radialWeight v r₀ χ) y := by
  by_cases hy : y∈B m
  · rw [radialCutoffTest,Set.indicator_of_mem hy,Set.indicator_of_mem hy,radialWeight]
    split <;> simp [*]
  · rw [radialCutoffTest,Set.indicator_of_notMem hy,Set.indicator_of_notMem hy,smul_zero]

private theorem radialCutoffTest_inv_apply (r₀ : ℂ) (χ : Multiplicative Fv →* ℂˣ) (m : ℕ) (x : Fv) :
    ((Place.fin v).moduleCharacter x)⁻¹ • radialCutoffTest v r₀ χ m x⁻¹ =
      simpleRawWeight v r₀ x * (B m).indicator (charVal v χ) x⁻¹ := by
  by_cases hx : x=0
  · subst x
    simp [simpleRawWeight_zero]
  let a : Fvˣ := Units.mk0 x hx
  have ha : a⁻¹ = Units.mk0 x⁻¹ (inv_ne_zero hx) := Units.ext rfl
  have hw : simpleRawWeight v r₀ x = q^v.ord a*r₀^(-v.ord a) := simpleRawWeight_unit v r₀ a
  by_cases hwInside : x⁻¹∈B m
  · rw [radialCutoffTest,Set.indicator_of_mem hwInside,Set.indicator_of_mem hwInside,
      dite_eq_right (inv_ne_zero hx),← ha,v.ord_inv,hw]
    change ((Place.fin v).moduleCharacter (a:Fv))⁻¹ • (r₀^(-v.ord a)*charVal v χ x⁻¹) = _
    rw [finitePlace_moduleCharacter_eq_zpow v a,← _root_.zpow_neg,neg_neg,Complex.real_smul,
      Complex.ofReal_zpow,Complex.ofReal_natCast,mul_assoc]
  · rw [radialCutoffTest,Set.indicator_of_notMem hwInside,Set.indicator_of_notMem hwInside,smul_zero,mul_zero]

theorem integral_invCutoff_eq_radial (r₀ : ℂ) (χ : Multiplicative Fv →* ℂˣ) (m : ℕ) :
    (∫ x, simpleRawWeight v r₀ x * (B m).indicator (charVal v χ) x⁻¹ ∂μ) =
      ∫ y in B m, radialWeight v r₀ χ y ∂μ := by
  simp_rw [← radialCutoffTest_inv_apply v r₀ χ m]
  rw [additiveHaar_inv_module_inv v (radialCutoffTest v r₀ χ m)]
  simp_rw [radialCutoffTest_apply v r₀ χ m]
  rw [integral_indicator (rootCutoff_measurable v m)]

theorem integrable_radial_cutoff (h : IsSimpleRoot i j) (hr : ‖r‖<1)
    (χ : Multiplicative Fv →* ℂˣ) (hc : Continuous (charVal v χ)) (m : ℕ) :
    IntegrableOn (radialWeight v r χ) (B m) μ := by
  have hCmp : IsCompact (B m) := rootCutoff_compact v m
  have hMeas := hCmp.measurableSet
  have htMeas := (hc.measurable.indicator hMeas).comp measurable_inv
  let k := simpleRawWeight v r
  let kt (y : Fv) : ℂ := if y⁻¹∈B m then k y else 0
  have hki : Integrable kt μ := simpleRawWeight_cutoff_integrable v α h hr m
  obtain ⟨C,hC⟩ := (hCmp.image hc.norm).bddAbove
  let C₀ := max C 0
  have h0 : 0≤C₀ := le_max_right _ _
  have hI :
      Integrable (fun x => simpleRawWeight v r x * (B m).indicator (charVal v χ) x⁻¹) μ := by
    apply (hki.norm.const_mul C₀).mono'
    · exact ((simpleRawWeight_measurable v r).mul htMeas).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro x
      change ‖k x * (B m).indicator (charVal v χ) x⁻¹‖ ≤ C₀ * ‖kt x‖
      by_cases hx : x⁻¹ ∈ B m
      · rw [Set.indicator_of_mem hx, norm_mul, mul_comm]
        change ‖charVal v χ x⁻¹‖*‖k x‖ ≤ C₀*‖if x⁻¹∈B m then k x else 0‖
        rw [ite_eq_left hx]
        exact mul_le_mul_of_nonneg_right ((hC (mem_image_of_mem _ hx)).trans (le_max_left _ _))
          (norm_nonneg _)
      · rw [Set.indicator_of_notMem hx,mul_zero,norm_zero]
        exact mul_nonneg h0 (norm_nonneg _)
  simp_rw [← radialCutoffTest_inv_apply v r χ m] at hI
  have hI' := (additiveHaar_inv_weighted_integrable v (radialCutoffTest v r χ m)).mp hI
  simp_rw [radialCutoffTest_apply v r χ m] at hI'
  exact (integrable_indicator_iff hMeas).mp hI'

end CutoffInversion

section IntegralUnitBall

open Matrix Metric Set MeasureTheory MeasureTheory.Measure

open Arith Intertwining

variable (α : Fin n → ℂˣ) {i j : Fin n}
local notation "r" => ((α i : ℂ)/(α j : ℂ))

private theorem cutoff_zero_eq_kernel (h : IsSimpleRoot i j)
    (χ : Multiplicative Fv →* ℂˣ)
    (hO : ∀ y : Fv, ‖y‖ ≤ 1 → χ (Multiplicative.ofAdd y) = 1) (x : Fv) :
    simpleRawWeight v r x *
      (rootCutoff v 0 : Set Fv).indicator (charVal v χ) x⁻¹ =
        ((ball (0 : Fv) 1)ᶜ).indicator (simpleIntertwiningKernel v α h 1) x := by
  classical
  by_cases hx : x = 0
  · subst x
    simp [simpleRawWeight_zero, Set.indicator_of_notMem]
  let a : Fvˣ := Units.mk0 x hx
  have hO' : x⁻¹ ∈ (rootCutoff v 0 : Set Fv) ↔ 1 ≤ ‖x‖ := by
    rw [rootCutoff_eq_ball, pow_zero, mem_closedBall, dist_zero_right, norm_inv,
      inv_le_one₀ (norm_pos_iff.mpr hx)]
  have hb : x ∈ (ball (0 : Fv) 1)ᶜ ↔ 1 ≤ ‖x‖ := by
    simp [mem_ball, dist_zero_right, not_lt]
  by_cases he : 1 ≤ ‖x‖
  · have hχ : charVal v χ x⁻¹ = 1 := by
      have hn : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, inv_le_one₀ (norm_pos_iff.mpr hx)]; exact he
      simp [charVal, hO x⁻¹ hn]
    rw [Set.indicator_of_mem (hO'.mpr he), Set.indicator_of_mem (hb.mpr he), hχ, mul_one]
    change simpleRawWeight v r (a : Fv) = simpleIntertwiningKernel v α h 1 (a : Fv)
    rw [simpleRawWeight_unit v r a]
    by_cases hs : 1 < ‖x‖
    · exact (simpleIntertwiningKernel_nonintegral v α h a hs).symm
    · have h1 : ‖x‖ = 1 := he.antisymm' (le_of_not_gt hs)
      have ha : ‖(a : Fv)‖ = 1 := h1
      rw [simpleIntertwiningKernel_integral v α h (a : Fv) ha.le, (v.ord_eq_zero_iff a).mpr ha]
      simp
  · rw [Set.indicator_of_notMem (fun hx => he (hO'.mp hx)),
      Set.indicator_of_notMem (fun hx => he (hb.mp hx)), mul_zero]

theorem integral_radialWeight_integers (h : IsSimpleRoot i j) (hr : ‖r‖<1)
    (χ : Multiplicative Fv →* ℂˣ)
    (hO : ∀ x : Fv, ‖x‖≤1 → χ (Multiplicative.ofAdd x) = 1) :
    (∫ x in closedBall (0 : Fv) 1, radialWeight v r χ x ∂μ) = (1 - q⁻¹)/(1-r) := by
  classical
  let f := simpleIntertwiningKernel v α h 1
  let B := ball (0 : Fv) 1
  have hB : MeasurableSet B := measurableSet_ball
  have hIf : Integrable f μ := simpleIntertwiningKernel_integrable_one v α h hr
  have hi : (∫ x in closedBall (0 : Fv) 1, radialWeight v r χ x ∂μ) =
      ∫ x in Bᶜ, f x ∂μ := by
    have H := integral_invCutoff_eq_radial v r χ 0
    change (∫ x, simpleRawWeight v r x *
        (rootCutoff v 0 : Set Fv).indicator (charVal v χ) x⁻¹ ∂μ) =
      (∫ y in (rootCutoff v 0 : Set Fv), radialWeight v r χ y ∂μ) at H
    have hC : (rootCutoff v 0 : Set Fv) = closedBall (0 : Fv) 1 := by
      rw [rootCutoff_eq_ball, pow_zero]
    rw [← hC, ← H, ← integral_indicator hB.compl]
    exact integral_congr_ae (Filter.Eventually.of_forall (cutoff_zero_eq_kernel v α h χ hO))
  have hk : (∫ x in B, f x ∂μ) = q⁻¹ := by
    calc
      _ = ∫ _x : Fv in B, (1:ℂ) ∂μ := by
        apply setIntegral_congr_fun hB
        intro x hx
        change simpleIntertwiningKernel v α h 1 x = 1
        apply simpleIntertwiningKernel_integral v α h x
        exact (by simpa [B,mem_ball,dist_zero_right] using hx : ‖x‖ < 1).le
      _ = _ := by
        simp [integral_const,B,measureReal_def,unitAdditiveHaar_openBall_one]
  have hC : (∫ x in Bᶜ, f x ∂μ) =
      gindikinKarpelevichFactor v r - q⁻¹ := by
    rw [setIntegral_compl hB hIf,hk]
    exact congrArg (·-q⁻¹) (simpleIntertwiningKernel_integral_one v α h hr)
  rw [hi,hC,gindikinKarpelevichFactor]
  have hr1 : r ≠ 1 := fun h1 => by rw [h1,norm_one] at hr; exact (lt_irrefl _ hr).elim
  have hden : 1-r ≠ 0 := sub_ne_zero.mpr hr1.symm
  change (1-q⁻¹*r)/(1-r)-q⁻¹ = (1-q⁻¹)/(1-r)
  apply (eq_div_iff hden).mpr
  rw [sub_mul,div_mul_cancel₀ _ hden]
  ring

end IntegralUnitBall

section RadialCalibration

open Matrix Set Metric Topology MeasureTheory MeasureTheory.Measure
open scoped Classical

open Arith Intertwining

variable (α : Fin n → ℂˣ) {i j : Fin n}
local notation "r" => ((α i : ℂ)/(α j : ℂ))
local notation "B" => (fun m : ℕ => (rootCutoff v m : Set Fv))

theorem integral_radial_cutoff (h : IsSimpleRoot i j) (hr : ‖r‖<1)
    (χ : Multiplicative Fv →* ℂˣ) (hc : Continuous (charVal v χ))
    (hO : ∀ x : Fv, ‖x‖≤1 → χ (Multiplicative.ofAdd x) = 1)
    {a : Fv} (ha : ‖a‖≤v.step) (hχ : χ (Multiplicative.ofAdd a) ≠ 1) (m : ℕ) :
    (∫ x in B m, radialWeight v r χ x ∂μ) =
      if m=0 then (1-q⁻¹)/(1-r) else (1-q⁻¹*r⁻¹)/(1-r) := by
  have hr₀ : r ≠ 0 := div_ne_zero (α i).ne_zero (α j).ne_zero
  have hr₁ : r ≠ 1 := fun he => by rw [he,norm_one] at hr; exact (lt_irrefl _ hr).elim
  have hn : (1-q⁻¹)/(1-r) - q⁻¹*r⁻¹ = (1-q⁻¹*r⁻¹)/(1-r) := by
    have hd : 1-r≠0 := sub_ne_zero.mpr hr₁.symm
    apply (eq_div_iff hd).mpr
    rw [sub_mul,div_mul_cancel₀ _ hd]
    let z : ℂ := r
    change (1-q⁻¹) - q⁻¹*z⁻¹*(1-z) = 1-q⁻¹*z⁻¹
    calc
      _ = 1-q⁻¹-q⁻¹*z⁻¹+q⁻¹*(z⁻¹*z) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (show z ≠ 0 from hr₀),mul_one]; ring
  induction m with
  | zero =>
    change (∫ y in (rootCutoff v 0 : Set Fv), radialWeight v r χ y ∂μ) = _
    rw [rootCutoff_eq_ball,pow_zero,ite_eq_left rfl]
    exact integral_radialWeight_integers v α h hr χ hO
  | succ m ih =>
    have hM : MeasurableSet (B m) := rootCutoff_measurable v m
    have hSub : B m ⊆ B (m+1) := rootCutoff_mono v (Nat.le_succ m)
    have hs := setIntegral_sdiff hM (integrable_radial_cutoff v α h hr χ hc (m+1)) hSub
    rw [rootCutoff_sdiff_eq_cell v m,integral_radialWeight_shell v r χ hc hO ha hχ,ih] at hs
    rw [ite_eq_right (Nat.succ_ne_zero m)]
    by_cases hm : m=0
    · rw [ite_eq_left hm,ite_eq_left hm] at hs
      rw [← hn]
      linear_combination -hs
    · rw [ite_eq_right hm,ite_eq_right hm] at hs
      linear_combination -hs

end RadialCalibration

end TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
