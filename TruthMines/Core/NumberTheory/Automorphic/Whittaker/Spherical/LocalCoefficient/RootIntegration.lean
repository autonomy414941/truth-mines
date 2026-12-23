/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Group.Integral
public import TruthMines.Core.NumberTheory.Arith.Thesis.LocalHaar
public import TruthMines.Core.NumberTheory.Arith.Thesis.LocalUnitHaar
public import TruthMines.Core.NumberTheory.Arith.Place.Approx
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.ShellVolumes
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.SimpleIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Additive root shells and translated cutoffs

The scalar character test uses the existing normalized local additive Haar, shell balls, and their translated indicators.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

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
  by_cases hy : y ∈ B m
  · rw [Set.indicator_of_mem hy,← integral_indicator (rootCutoff_measurable v m)]
    let f : Fv → ℂ := (B m).indicator (fun t => charVal v χ t * rootWindow v y t)
    change (∫ t, f t ∂μ) = _
    calc
      _ = ∫ t, f (y+t) ∂μ := (MeasureTheory.integral_add_left_eq_self f y).symm
      _ = ∫ t, (B 0).indicator (fun _ => charVal v χ y) t ∂μ := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro t
        change f (y+t) = (B 0).indicator (fun _ => charVal v χ y) t
        have he : y+t-y = t := by abel
        by_cases ht : t ∈ B 0
        · have hyt : y+t ∈ B m := (rootCutoff v m).add_mem hy (rootCutoff_mono v (Nat.zero_le m) ht)
          have ht1 : ‖t‖≤1 := by simpa [rootCutoff_eq_ball v 0,mem_closedBall,dist_zero_right] using ht
          rw [show f (y+t) = (B m).indicator
            (fun x => charVal v χ x * rootWindow v y x) (y+t) from rfl,
            Set.indicator_of_mem hyt,rootWindow,he,Set.indicator_of_mem ht,Set.indicator_of_mem ht,mul_one]
          unfold charVal
          change (χ (Multiplicative.ofAdd y * Multiplicative.ofAdd t) : ℂ) = _
          rw [map_mul,hO t ht1,mul_one]
        · simp [f,rootWindow,he,ht]
      _ = _ := by
        rw [integral_indicator (rootCutoff_measurable v 0)]
        change (∫ _ in (rootCutoff v 0 : Set Fv), charVal v χ y ∂μ) = _
        rw [rootCutoff_eq_ball,pow_zero]
        simp [integral_const,measureReal_def]
  · rw [Set.indicator_of_notMem hy]
    have hW (t : Fv) (ht : t ∈ B m) : rootWindow v y t = 0 := by
      apply Set.indicator_of_notMem
      intro hw
      have hsub : t-y ∈ rootCutoff v m := rootCutoff_mono v (Nat.zero_le m) hw
      have hEq : t-(t-y)=y := by abel
      exact hy (hEq ▸ (rootCutoff v m).sub_mem ht hsub)
    calc
      _ = ∫ t in B m, (0 : ℂ) ∂μ := setIntegral_congr_fun (rootCutoff_measurable v m)
        (fun t ht => by simp only [hW t ht, mul_zero])
      _ = _ := integral_zero _ _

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

end TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
