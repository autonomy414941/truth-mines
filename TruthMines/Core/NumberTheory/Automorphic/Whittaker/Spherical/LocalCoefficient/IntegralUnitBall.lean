module

public import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.RootWeight

/-!
# The oscillatory radial integral on the integer ball
-/

@[expose] public section

open Matrix Metric Set MeasureTheory MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Intertwining

set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K) (α : Fin n → ℂˣ) {i j : Fin n}
local notation "Fv" => Place.Completion (Place.fin v)
local notation "μ" => unitAdditiveHaar v
local notation "q" => (v.asIdeal.absNorm : ℂ)
local notation "r" => ((α i : ℂ)/(α j : ℂ))

open scoped Classical in
def integerPowerTest (r₀ : ℂ) (y : Fv) : ℂ :=
  (closedBall (0 : Fv) 1).indicator (fun x =>
    if hx : x=0 then 0 else r₀^(v.ord (Units.mk0 x hx))) y

private theorem weighted_test_inv_eq_kernel (h : IsSimpleRoot i j) (x : Fv) :
    ((Place.fin v).moduleCharacter x)⁻¹ • integerPowerTest v r x⁻¹ =
      ((ball (0 : Fv) 1)ᶜ).indicator (simpleIntertwiningKernel v α h 1) x := by
  classical
  by_cases hx : x=0
  · subst x
    simp [integerPowerTest,Set.indicator_of_mem,Set.indicator_of_notMem]
  let a : Fvˣ := Units.mk0 x hx
  have hai : a⁻¹ = Units.mk0 x⁻¹ (inv_ne_zero hx) := Units.ext rfl
  have hO : x⁻¹ ∈ closedBall (0 : Fv) 1 ↔ 1≤‖x‖ := by
    rw [mem_closedBall,dist_zero_right,norm_inv,inv_le_one₀ (norm_pos_iff.mpr hx)]
  have hb : x ∈ (ball (0 : Fv) 1)ᶜ ↔ 1≤‖x‖ := by
    simp [mem_ball,dist_zero_right,not_lt]
  by_cases he : 1≤‖x‖
  · rw [integerPowerTest,Set.indicator_of_mem (hO.mpr he),Set.indicator_of_mem (hb.mpr he),
      dite_eq_right (inv_ne_zero hx),← hai,v.ord_inv]
    change ((Place.fin v).moduleCharacter (a:Fv))⁻¹ • (r^(-v.ord a)) =
      simpleIntertwiningKernel v α h 1 (a:Fv)
    rw [finitePlace_moduleCharacter_eq_zpow v a,← _root_.zpow_neg,neg_neg,Complex.real_smul,
      Complex.ofReal_zpow,Complex.ofReal_natCast]
    by_cases hs : 1 < ‖x‖
    · exact (simpleIntertwiningKernel_nonintegral v α h a hs).symm
    · have h1 : ‖x‖ = 1 := he.antisymm' (le_of_not_gt hs)
      have hv := v.norm_eq a
      change ‖x‖ = v.step^(-v.ord a) at hv
      rw [h1,← _root_.zpow_zero v.step] at hv
      have h0 : v.ord a = 0 := by
        have hh := (zpow_right_strictMono₀ v.one_lt_step).injective hv
        omega
      have hK : simpleIntertwiningKernel v α h 1 (a : Fv) = 1 :=
        simpleIntertwiningKernel_integral v α h x h1.le
      rw [hK,h0]
      simp
  · rw [integerPowerTest,Set.indicator_of_notMem (fun hx => he (hO.mp hx)),
      Set.indicator_of_notMem (fun hx => he (hb.mp hx)),smul_zero]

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
      ∫ x : Fv, ((Place.fin v).moduleCharacter x)⁻¹ • integerPowerTest v r x ∂μ := by
    rw [← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    change (closedBall (0 : Fv) 1).indicator (radialWeight v r χ) x =
      ((Place.fin v).moduleCharacter x)⁻¹ • integerPowerTest v r x
    by_cases hx : x ∈ closedBall (0:Fv) 1
    · have hn : ‖x‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using hx
      have ht : integerPowerTest v r x = (if h : x=0 then 0 else r^v.ord (Units.mk0 x h)) := by
        delta integerPowerTest
        rw [Set.indicator_of_mem hx]
      rw [Set.indicator_of_mem hx,ht,radialWeight]
      by_cases h0 : x=0
      · simp [h0]
      · rw [dite_eq_right h0,dite_eq_right h0]
        simp [charVal,hO x hn]
    · have ht : integerPowerTest v r x = 0 := by
        delta integerPowerTest
        rw [Set.indicator_of_notMem hx]
      rw [Set.indicator_of_notMem hx,ht,smul_zero]
  have hj : (∫ x : Fv, ((Place.fin v).moduleCharacter x)⁻¹ • integerPowerTest v r x⁻¹ ∂μ) =
      ∫ x in Bᶜ, f x ∂μ := by
    rw [← integral_indicator hB.compl]
    exact integral_congr_ae (Filter.Eventually.of_forall (weighted_test_inv_eq_kernel v α h))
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
  rw [hi,← additiveHaar_inv_module_inv v (integerPowerTest v r),hj,hC,gindikinKarpelevichFactor]
  have hr1 : r ≠ 1 := fun h1 => by rw [h1,norm_one] at hr; exact (lt_irrefl _ hr).elim
  have hden : 1-r ≠ 0 := sub_ne_zero.mpr hr1.symm
  change (1-q⁻¹*r)/(1-r)-q⁻¹ = (1-q⁻¹)/(1-r)
  apply (eq_div_iff hden).mpr
  rw [sub_mul,div_mul_cancel₀ _ hden]
  ring

end TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
