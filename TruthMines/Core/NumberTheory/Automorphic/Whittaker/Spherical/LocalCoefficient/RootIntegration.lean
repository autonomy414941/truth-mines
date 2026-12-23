/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Group.Integral
public import TruthMines.Core.NumberTheory.Arith.Thesis.LocalHaar
public import TruthMines.Core.NumberTheory.Arith.Thesis.LocalUnitHaar
public import TruthMines.Core.NumberTheory.Arith.Place.Approx
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.ShellVolumes
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.SimpleIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas

/-! # Normalized root integration and radial calibration

The root shells and translated windows use the existing normalized additive Haar, and radial inversion compares them with the ordinary simple intertwining kernel.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

section RootIntegrationPart

open Arith Intertwining

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)

section RootHaar

open Set MeasurableSpace MeasureTheory MeasureTheory.Measure
open scoped ENNReal

open Arith Arith.Thesis


theorem additiveHaar_inv_module_inv (f : Fv → ℂ) :
    (∫ x : Fv, ((Place.fin v).moduleCharacter x)⁻¹ • f x⁻¹ ∂unitAdditiveHaar v) =
      ∫ x : Fv, ((Place.fin v).moduleCharacter x)⁻¹ • f x ∂unitAdditiveHaar v := by
  rw [unitAdditiveHaar,integral_smul_measure,integral_smul_measure,
    ← ((Place.fin v).densityDmul_transfer_comp (fun x => f x⁻¹)).2,
    ← ((Place.fin v).densityDmul_transfer_comp f).2]
  congr 1
  simpa only [Units.val_inv_eq_inv_val] using
    (integral_inv_eq_self (fun x : Fvˣ => f x.val) (Place.fin v).densityDmul)

private theorem character_translate_indicator (χ : Multiplicative Fv →* ℂˣ)
    (S : AddSubgroup Fv) {a : Fv} (ha : a ∈ S) (x : Fv) :
    (S : Set Fv).indicator (fun y => ((χ (Multiplicative.ofAdd y) : ℂˣ) : ℂ)) (a+x) =
    (χ (Multiplicative.ofAdd a) : ℂ) *
      (S : Set Fv).indicator (fun y => ((χ (Multiplicative.ofAdd y) : ℂˣ) : ℂ)) x := by
  have he : a + x ∈ S ↔ x ∈ S := S.add_mem_cancel_left ha
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem (he.mpr hx),Set.indicator_of_mem hx]
    change (χ (Multiplicative.ofAdd a * Multiplicative.ofAdd x) : ℂ) = _
    rw [map_mul,Units.val_mul]
  · rw [Set.indicator_of_notMem (fun h => hx (he.mp h)),Set.indicator_of_notMem hx,mul_zero]

theorem additiveHaar_character_integral_eq_zero (χ : Multiplicative Fv →* ℂˣ)
    (S : AddSubgroup Fv) (hS : MeasurableSet (S : Set Fv))
    {a : Fv} (ha : a ∈ S) (hχ : χ (Multiplicative.ofAdd a) ≠ 1) :
    (∫ x in (S : Set Fv), (χ (Multiplicative.ofAdd x) : ℂ) ∂unitAdditiveHaar v) = 0 := by
  let g : Fv → ℂ := (S : Set Fv).indicator (fun y => (χ (Multiplicative.ofAdd y) : ℂ))
  let r : ℂ := (χ (Multiplicative.ofAdd a) : ℂ)
  have hI : (∫ x, g x ∂unitAdditiveHaar v) = r * ∫ x, g x ∂unitAdditiveHaar v := calc
    _ = ∫ x, g (a+x) ∂unitAdditiveHaar v := (integral_add_left_eq_self g a).symm
    _ = ∫ x, r * g x ∂unitAdditiveHaar v := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (character_translate_indicator v χ S ha)
    _ = _ := integral_const_mul _ _
  have hz : (∫ x, g x ∂unitAdditiveHaar v) = 0 := by
    by_contra hn
    apply hχ
    apply Units.ext
    change r = 1
    exact mul_right_cancel₀ hn (by simpa only [one_mul] using hI.symm)
  rw [← integral_indicator hS]
  exact hz

end RootHaar

section RootShell

open Metric Set MeasureTheory MeasureTheory.Measure

open Arith Intertwining

local notation "μ" => unitAdditiveHaar v

def rootCutoff (m : ℕ) : AddSubgroup Fv where
  carrier := {x | ‖x‖ ≤ v.step^m}
  zero_mem' := by simpa using pow_nonneg v.step_pos.le m
  neg_mem' := fun {x} hx => by simpa only [Set.mem_ofPred_eq,norm_neg] using hx
  add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem rootCutoff_eq_ball (m : ℕ) :
    (rootCutoff v m : Set Fv) = closedBall 0 (v.step^m) := by
  ext x
  simp only [mem_closedBall,dist_zero_right]
  rfl

theorem rootCutoff_measurable (m : ℕ) : MeasurableSet (rootCutoff v m : Set Fv) := by
  rw [rootCutoff_eq_ball]
  exact measurableSet_closedBall

theorem rootCutoff_compact (m : ℕ) : IsCompact (rootCutoff v m : Set Fv) := by
  rw [rootCutoff_eq_ball]
  exact isCompact_closedBall _ _

theorem rootCutoff_mono : Monotone (rootCutoff v) := by
  intro i j hij x hx
  change ‖x‖ ≤ v.step^i at hx
  exact hx.trans ((pow_right_strictMono₀ v.one_lt_step).monotone hij)

theorem rootCutoff_sdiff_eq_cell (m : ℕ) :
    (rootCutoff v (m+1) : Set Fv) \ (rootCutoff v m : Set Fv) = simpleRootCell v (m+1) := by
  have H : StrictMono (fun i : ℕ => v.step^i) := pow_right_strictMono₀ v.one_lt_step
  ext x
  change (‖x‖ ≤ v.step^(m+1) ∧ ¬ ‖x‖ ≤ v.step^m) ↔ _
  rw [simpleRootCell,mem_sphere,dist_zero_right]
  refine ⟨?_,fun h => ⟨h.le,h ▸ (H (Nat.lt_succ_self m)).not_ge⟩⟩
  rintro ⟨hx,hx'⟩
  have hxU : x ∈ ⋃ k, simpleRootCell v k := by rw [simpleRootCell_iUnion]; trivial
  obtain ⟨k,hk⟩ := mem_iUnion.mp hxU
  cases k with
  | zero =>
    have h0 : ‖x‖ ≤ 1 := by simpa only [simpleRootCell,mem_closedBall,dist_zero_right] using hk
    exact (hx' (h0.trans (by simpa only [pow_zero] using H.monotone (Nat.zero_le m)))).elim
  | succ k =>
    simp only [simpleRootCell,mem_sphere,dist_zero_right] at hk
    have hge : m < k+1 := H.lt_iff_lt.mp (by simpa only [hk] using lt_of_not_ge hx')
    have hle : k+1 ≤ m+1 := H.le_iff_le.mp (by simpa only [hk] using hx)
    rw [hk,show k+1=m+1 by omega]

def charVal (χ : Multiplicative Fv →* ℂˣ) (x : Fv) : ℂ := (χ (Multiplicative.ofAdd x) : ℂ)

private theorem integral_rootCutoff_zero (χ : Multiplicative (Place.Completion (Place.fin v)) →* ℂˣ)
    (hO : ∀ x : Fv, ‖x‖ ≤ 1 → χ (Multiplicative.ofAdd x) = 1) :
    (∫ x in (rootCutoff v 0 : Set Fv), charVal v χ x ∂μ) = 1 := by
  have hmeas := rootCutoff_measurable v 0
  calc
    _ = (∫ _x : Fv in (rootCutoff v 0 : Set Fv), (1 : ℂ) ∂unitAdditiveHaar v) := by
      apply setIntegral_congr_fun hmeas
      intro x hx
      change ‖x‖ ≤ v.step^0 at hx
      rw [pow_zero] at hx
      simp [charVal,hO x hx]
    _ = 1 := by
      rw [rootCutoff_eq_ball,pow_zero]
      simp [integral_const,measureReal_def]

private theorem integral_rootCutoff_positive (χ : Multiplicative (Place.Completion (Place.fin v)) →* ℂˣ) {a : Fv} (ha : ‖a‖ ≤ v.step)
    (hχ : χ (Multiplicative.ofAdd a) ≠ 1) (m : ℕ) (hm : 1 ≤ m) :
    (∫ x in (rootCutoff v m : Set Fv), charVal v χ x ∂μ) = 0 := by
  have ham : a ∈ rootCutoff v m := rootCutoff_mono v hm (by change ‖a‖≤v.step^1; simpa using ha)
  exact additiveHaar_character_integral_eq_zero v χ (rootCutoff v m)
    (rootCutoff_measurable v m) ham hχ

/-- Conductor-zero character mass on the nonintegral shells. -/
theorem integral_simpleRootCell_character (χ : Multiplicative (Place.Completion (Place.fin v)) →* ℂˣ) (hc : Continuous (charVal v χ))
    (hO : ∀ x : Fv, ‖x‖ ≤ 1 → χ (Multiplicative.ofAdd x) = 1)
    {a : Fv} (ha : ‖a‖ ≤ v.step) (hχ : χ (Multiplicative.ofAdd a) ≠ 1) (m : ℕ) :
    (∫ x in simpleRootCell v (m+1), charVal v χ x ∂μ) = if m = 0 then -1 else 0 := by
  have hmeas := rootCutoff_measurable v m
  have him : IntegrableOn (charVal v χ) (rootCutoff v (m+1) : Set Fv) μ :=
    hc.continuousOn.integrableOn_compact (rootCutoff_compact v (m+1))
  have hsub : (rootCutoff v m : Set Fv) ⊆ (rootCutoff v (m+1) : Set Fv) :=
    rootCutoff_mono v (Nat.le_succ m)
  rw [← rootCutoff_sdiff_eq_cell v m,setIntegral_sdiff hmeas him hsub,
    integral_rootCutoff_positive v χ ha hχ (m+1) (by omega)]
  by_cases h : m = 0
  · subst m
    rw [integral_rootCutoff_zero v χ hO]
    simp
  · rw [integral_rootCutoff_positive v χ ha hχ m (by omega)]
    simp [h]

end RootShell

section RootWeight

open Matrix Metric Set MeasureTheory MeasureTheory.Measure

open Arith Intertwining

local notation "μ" => unitAdditiveHaar v
local notation "q" => (v.asIdeal.absNorm : ℂ)

open scoped Classical in
def radialWeight (r : ℂ) (χ : Multiplicative Fv →* ℂˣ) (x : Fv) : ℂ :=
  if hx : x = 0 then 0 else
    ((Place.fin v).moduleCharacter x)⁻¹ • (r ^ v.ord (Units.mk0 x hx) * charVal v χ x)

private theorem ord_eq_of_norm_shell {m : ℕ} {x : Fv} (hx : x ∈ simpleRootCell v (m+1))
    (hx0 : x ≠ 0) : v.ord (Units.mk0 x hx0) = -(m+1 : ℤ) := by
  have hm : ‖x‖ = v.step^(m+1) := by
    simpa only [simpleRootCell,Metric.mem_sphere,dist_zero_right] using hx
  apply (v.ord_eq_iff (Units.mk0 x hx0) _).mpr
  change ‖x‖ = v.step ^ (↑(m+1 : ℕ) : ℤ)
  rw [zpow_natCast]
  exact hm

private theorem radialWeight_shell (r : ℂ) (χ : Multiplicative Fv →* ℂˣ)
    (m : ℕ) {x : Fv} (hx : x ∈ simpleRootCell v (m+1)) :
    radialWeight v r χ x =
      (q ^ (-(m+1 : ℤ))*r ^ (-(m+1 : ℤ))) * charVal v χ x := by
  classical
  have hx0 : x ≠ 0 := by
    intro h
    subst x
    have hp : 0 ≠ v.step^(m+1) := (pow_pos v.step_pos _).ne
    exact hp (by simpa only [simpleRootCell,mem_sphere,dist_self] using hx)
  rw [radialWeight,dite_eq_right hx0]
  let y : Fvˣ := Units.mk0 x hx0
  have hy : v.ord y = -(m+1 : ℤ) := ord_eq_of_norm_shell v hx hx0
  change ((Place.fin v).moduleCharacter (y : Fv))⁻¹ • (r^v.ord y * charVal v χ x) = _
  rw [finitePlace_moduleCharacter_eq_zpow v y, ← _root_.zpow_neg,neg_neg,hy,Complex.real_smul,
    Complex.ofReal_zpow,Complex.ofReal_natCast,mul_assoc]

theorem integral_radialWeight_shell (r : ℂ) (χ : Multiplicative Fv →* ℂˣ)
    (hc : Continuous (charVal v χ))
    (hO : ∀ x : Fv, ‖x‖ ≤ 1 → χ (Multiplicative.ofAdd x) = 1)
    {a : Fv} (ha : ‖a‖ ≤ v.step) (hχ : χ (Multiplicative.ofAdd a) ≠ 1) (m : ℕ) :
    (∫ x in simpleRootCell v (m+1), radialWeight v r χ x ∂μ) =
      if m = 0 then - (q⁻¹ * r⁻¹) else 0 := by
  have hv :
      (∫ x in simpleRootCell v (m+1), radialWeight v r χ x ∂μ) =
       ∫ x in simpleRootCell v (m+1),
        (q ^ (-(m+1 : ℤ))*r ^ (-(m+1 : ℤ))) * charVal v χ x ∂μ :=
    setIntegral_congr_fun (simpleRootCell_measurable v (m+1)) (fun x hx =>
      radialWeight_shell v r χ m hx)
  rw [hv,integral_const_mul,integral_simpleRootCell_character v χ hc hO ha hχ]
  by_cases h : m = 0
  · subst m; simp
  · simp [h]

end RootWeight

section RootWindow

open Metric Set MeasureTheory MeasureTheory.Measure
open scoped Classical

open Arith

local notation "μ" => unitAdditiveHaar v
local notation "B" => (fun m : ℕ => (rootCutoff v m : Set Fv))

def rootWindow (y t : Fv) : ℂ := (B 0).indicator (fun _ => (1 : ℂ)) (t-y)

theorem character_integral_window (χ : Multiplicative Fv →* ℂˣ)
    (hO : ∀ x : Fv, ‖x‖≤1 → χ (Multiplicative.ofAdd x) = 1)
    (m : ℕ) (y : Fv) :
    (∫ t in B m, charVal v χ t * rootWindow v y t ∂μ) =
      (B m).indicator (charVal v χ) y := by
  let f := (B m).indicator (fun t => charVal v χ t * rootWindow v y t)
  have hshift (t : Fv) : f (y+t) = (B 0).indicator (fun _ => (B m).indicator (charVal v χ) y) t := by
    have he : y+t-y = t := by abel
    by_cases ht : t ∈ B 0
    · have htm := rootCutoff_mono v (Nat.zero_le m) ht
      have hm : y+t ∈ B m ↔ y ∈ B m := by
        refine ⟨fun h => ?_, fun h => (rootCutoff v m).add_mem h htm⟩
        change y ∈ rootCutoff v m
        simpa only [add_sub_cancel_right] using (rootCutoff v m).sub_mem h htm
      by_cases hy : y ∈ B m
      · have ht1 : ‖t‖ ≤ 1 := by
          simpa [rootCutoff_eq_ball v 0,mem_closedBall,dist_zero_right] using ht
        simp only [f,rootWindow,he,indicator_of_mem (hm.mpr hy),indicator_of_mem ht,
          indicator_of_mem hy,mul_one]
        change (χ (Multiplicative.ofAdd y * Multiplicative.ofAdd t) : ℂ) = _
        rw [map_mul,hO t ht1,mul_one]
        rfl
      · simp only [f, indicator_of_notMem (hy ∘ hm.mp), indicator_of_mem ht, indicator_of_notMem hy]
    · simp [f,rootWindow,he,ht]
  rw [← integral_indicator (rootCutoff_measurable v m)]
  change (∫ t, f t ∂μ) = _
  rw [← MeasureTheory.integral_add_left_eq_self f y]
  simp_rw [hshift]
  rw [integral_indicator (rootCutoff_measurable v 0),rootCutoff_eq_ball,pow_zero]
  simp [integral_const,measureReal_def]

theorem character_window_fubini (χ : Multiplicative Fv →* ℂˣ)
    (hc : Continuous (charVal v χ))
    (hO : ∀ x : Fv, ‖x‖≤1 → χ (Multiplicative.ofAdd x) = 1)
    (m : ℕ) (k : Fv → ℂ) (y : Fv → Fv)
    (hk : Measurable k) (hy : Measurable y)
    (hki : Integrable (fun x => if y x ∈ B m then k x else 0) μ) :
    (∫ t in B m, charVal v χ t * (∫ x, k x * rootWindow v (y x) t ∂μ) ∂μ) =
      ∫ x, k x * (B m).indicator (charVal v χ) (y x) ∂μ := by
  let f (t x : Fv) : ℂ := (B m).indicator (charVal v χ) t * (k x * rootWindow v (y x) t)
  let kt (x : Fv) : ℂ := if y x ∈ B m then k x else 0
  obtain ⟨C,hC⟩ := ((rootCutoff_compact v m).image hc.norm).bddAbove
  let C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hBd (t : Fv) (ht : t∈B m) : ‖charVal v χ t‖ ≤ C₀ :=
    (hC (mem_image_of_mem _ ht)).trans (le_max_left _ _)
  have hCint : Integrable ((B m).indicator (fun _ => C₀)) μ := by
    apply IntegrableOn.integrable_indicator _ (rootCutoff_measurable v m)
    exact (continuous_const : Continuous (fun _x : Fv => C₀)).continuousOn.integrableOn_compact
      (rootCutoff_compact v m)
  have hW : Measurable (fun p : Fv × Fv => rootWindow v (y p.2) p.1) :=
    (measurable_const.indicator (rootCutoff_measurable v 0)).comp (measurable_fst.sub (hy.comp measurable_snd))
  have hF : Integrable (Function.uncurry f) (Measure.prod μ μ) := by
    apply (hCint.mul_prod hki.norm).mono'
    · exact (((hc.measurable.indicator (rootCutoff_measurable v m)).comp measurable_fst).mul
        ((hk.comp measurable_snd).mul hW)).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      rintro ⟨t,a⟩
      change ‖(B m).indicator (charVal v χ) t * (k a * rootWindow v (y a) t)‖ ≤
        (B m).indicator (fun _ => C₀) t * ‖kt a‖
      by_cases ht : t ∈ B m
      · rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht]
        by_cases hw : t-y a ∈ B 0
        · have hs := (rootCutoff v m).sub_mem ht (rootCutoff_mono v (Nat.zero_le m) hw)
          have hya : y a ∈ B m := (show t-(t-y a)=y a by abel) ▸ hs
          simp only [rootWindow,Set.indicator_of_mem hw,mul_one,kt,ite_eq_left hya,norm_mul]
          exact mul_le_mul_of_nonneg_right (hBd t ht) (norm_nonneg _)
        · simp [rootWindow,Set.indicator_of_notMem hw,mul_nonneg hC₀ (norm_nonneg (kt a))]
      · simp [ht]
  rw [← integral_indicator (rootCutoff_measurable v m)]
  calc
    _ = ∫ t, ∫ a, f t a ∂μ ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      by_cases ht : t∈B m
      · rw [Set.indicator_of_mem ht]
        simp only [f,Set.indicator_of_mem ht,integral_const_mul]
      · simp [f,ht]
    _ = ∫ a, ∫ t, f t a ∂μ ∂μ := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro a
      have hpoint (t : Fv) : f t a = k a *
          (B m).indicator (fun t => charVal v χ t * rootWindow v (y a) t) t := by
        by_cases ht : t∈B m
        · simp only [f,Set.indicator_of_mem ht]; ring
        · simp [f,ht]
      simp only [hpoint,integral_const_mul,integral_indicator (rootCutoff_measurable v m)]
      rw [character_integral_window v χ hO]

end RootWindow

end RootIntegrationPart

section RadialCalibrationPart

open Arith Intertwining

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "μ" => unitAdditiveHaar v
local notation "q" => (v.asIdeal.absNorm : ℂ)

section RawWeight

open Set Metric MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal NNReal Classical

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
  let Dnn : ℝ≥0 := (Finset.Icc (0 : ℤ) m).sup (fun z => ‖q^z * r^(-z)‖₊)
  let D : ℝ := Dnn
  have hD : 0 ≤ D := by positivity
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
        rw [Set.indicator_of_mem hO, hka]
        have hb : ‖q^v.ord a * r^(-v.ord a)‖₊ ≤ Dnn :=
          Finset.le_sup (f := fun z => ‖q^z * r^(-z)‖₊) (Finset.mem_Icc.mpr ⟨hlow, hhigh⟩)
        exact (show ‖q^v.ord a * r^(-v.ord a)‖ ≤ D from hb).trans
          (le_add_of_nonneg_right (norm_nonneg (f x)))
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

end RadialCalibrationPart

end Spherical
