module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.RawWeight

/-!
# Exact weighted radial Haar integral with the conductor-zero character
-/

@[expose] public section

open Matrix Set Metric Topology MeasureTheory MeasureTheory.Measure
open scoped Classical

set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

open Arith Intertwining

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K) (α : Fin n → ℂˣ) {i j : Fin n}
local notation "Fv" => Place.Completion (Place.fin v)
local notation "μ" => unitAdditiveHaar v
local notation "q" => (v.asIdeal.absNorm : ℂ)
local notation "r" => ((α i : ℂ)/(α j : ℂ))
local notation "B" => (fun m : ℕ => (rootCutoff v m : Set Fv))

private theorem cutoff_set (m : ℕ) : B m = closedBall 0 (v.step^m) := by
  ext x
  simp only [mem_closedBall,dist_zero_right]
  rfl

def radialCutoffTest (r₀ : ℂ) (χ : Multiplicative Fv →* ℂˣ) (m : ℕ) : Fv → ℂ :=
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
  have hm : MeasurableSet (B m) := by
    change MeasurableSet {y : Fv | ‖y‖≤v.step^m}
    exact (isClosed_le continuous_norm continuous_const).measurableSet
  rw [integral_indicator hm]

theorem integrable_radial_cutoff (h : IsSimpleRoot i j) (hr : ‖r‖<1)
    (χ : Multiplicative Fv →* ℂˣ) (hc : Continuous (charVal v χ)) (m : ℕ) :
    IntegrableOn (radialWeight v r χ) (B m) μ := by
  have hCmp : IsCompact (B m) := (cutoff_set v m).symm ▸ isCompact_closedBall _ _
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
    rw [cutoff_set v 0,pow_zero,ite_eq_left rfl]
    exact integral_radialWeight_integers v α h hr χ hO
  | succ m ih =>
    have hM : MeasurableSet (B m) := (cutoff_set v m).symm ▸ measurableSet_closedBall
    have hSub : B m ⊆ B (m+1) := by
      rw [cutoff_set v m,cutoff_set v (m+1)]
      exact closedBall_subset_closedBall ((pow_right_strictMono₀ v.one_lt_step).monotone (Nat.le_succ m))
    have hs := setIntegral_sdiff hM (integrable_radial_cutoff v α h hr χ hc (m+1)) hSub
    rw [rootCutoff_sdiff_eq_cell v m,integral_radialWeight_shell v r χ hc hO ha hχ,ih] at hs
    rw [ite_eq_right (Nat.succ_ne_zero m)]
    by_cases hm : m=0
    · rw [ite_eq_left hm,ite_eq_left hm] at hs
      rw [← hn]
      linear_combination -hs
    · rw [ite_eq_right hm,ite_eq_right hm] at hs
      linear_combination -hs

end Spherical
