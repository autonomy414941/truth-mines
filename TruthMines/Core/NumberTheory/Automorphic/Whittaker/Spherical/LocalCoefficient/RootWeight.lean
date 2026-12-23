module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.SimpleIntegral
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.RootShell

/-!
# The radial weights on nonintegral root shells
-/

@[expose] public section

open Matrix Metric Set MeasureTheory MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Intertwining

set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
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
  have he := v.norm_eq (Units.mk0 x hx0)
  change ‖x‖ = v.step ^ (-v.ord (Units.mk0 x hx0)) at he
  have he' : v.step^(-v.ord (Units.mk0 x hx0)) = v.step^(↑(m+1 : ℕ) : ℤ) := by
    rw [← he,zpow_natCast,hm]
  have hii := (zpow_right_strictMono₀ v.one_lt_step).injective he'
  omega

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

end TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
