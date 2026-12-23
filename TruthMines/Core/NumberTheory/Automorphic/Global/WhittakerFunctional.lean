/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.WhittakerInjectivity
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicStandardTest

/-!
# Genuine global Whittaker functionals on cuspidal realizations

The functional is the integral already defined on actual continuous
adelic cusp functions. A nonzero subrepresentation therefore has a
nonzero functional, and its finite-place character is the existing
standard character used by the compact mirabolic test theorem.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Global

open MeasureTheory NumberField
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

variable {n : ℕ} {K : Type*} [Field K] [NumberField K]

theorem integrableOn_globalWhittakerIntegrand {φ : AdelicGL n K → ℂ}
    (hφ : Continuous φ) (g : AdelicGL n K) :
    IntegrableOn (fun u : Gn.N n (Adele K) =>
      φ (u.val * g) * ((globalGenericChar n K u)⁻¹ : ℂˣ).val)
      (PatternUnipotent.fundamentalDomain (Pattern.full n) K)
      (PatternUnipotent.adelicHaar (Pattern.full n) K) := by
  obtain ⟨C, hC, hDC⟩ := PatternSplit.exists_compact_fundamentalDomain_superset
    (K := K) (Pattern.full n)
  have hF : Continuous (fun u : Gn.N n (Adele K) =>
      φ (u.val * g) * ((globalGenericChar n K u)⁻¹ : ℂˣ).val) :=
    (hφ.comp (continuous_subtype_val.mul continuous_const)).mul
      (Units.continuous_val.comp (continuous_globalGenericChar n K).inv)
  exact (hF.continuousOn.integrableOn_compact hC).mono_set hDC

/-- Evaluation at the identity of the genuine global Whittaker integral. -/
def globalWhittakerLinear (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    cuspidalFunctionSubmodule n K →ₗ[ℂ] ℂ where
  toFun φ := globalWhittakerCoeff φ.val 1
  map_add' φ ξ := by
    change globalWhittakerCoeff (φ.val + ξ.val) 1 =
      globalWhittakerCoeff φ.val 1 + globalWhittakerCoeff ξ.val 1
    unfold globalWhittakerCoeff
    simp only [Pi.add_apply, add_mul]
    exact integral_add (integrableOn_globalWhittakerIntegrand φ.property.continuous 1)
      (integrableOn_globalWhittakerIntegrand ξ.property.continuous 1)
  map_smul' c φ := by
    change globalWhittakerCoeff (c • φ.val) 1 = c * globalWhittakerCoeff φ.val 1
    unfold globalWhittakerCoeff
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem globalWhittakerLinear_translate (φ : cuspidalFunctionSubmodule n K) (g : AdelicGL n K) :
    globalWhittakerLinear n K (cuspidalRightAction n K g φ) = globalWhittakerCoeff φ.val g := by
  change globalWhittakerCoeff (fun x => φ.val (x * g)) 1 = _
  rw [globalWhittakerCoeff_mulRight, one_mul]

theorem globalWhittakerLinear_covariant (φ : cuspidalFunctionSubmodule n K) (u : Gn.N n (Adele K)) :
    globalWhittakerLinear n K (cuspidalRightAction n K u.val φ) =
      (globalGenericChar n K u : ℂ) * globalWhittakerLinear n K φ := by
  rw [globalWhittakerLinear_translate]
  change globalWhittakerCoeff φ.val u.val = (globalGenericChar n K u : ℂ) * globalWhittakerCoeff φ.val 1
  simpa only [mul_one] using globalWhittakerCoeff_unipotent_mul
    (fun γ => φ.property.left_invariant γ.val) u 1

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- In any nonzero actual cuspidal realization the Whittaker functional is
nonzero. No representation tensor product has been added to the type. -/
theorem globalWhittakerLinear_comp_ne_zero (hn : 0 < n) [Nontrivial V]
    (ρ : Representation ℂ (AdelicGL n K) V) (ι : V →ₗ[ℂ] cuspidalFunctionSubmodule n K)
    (hι : Function.Injective ι)
    (hcov : ∀ g w, ι (ρ g w) = cuspidalRightAction n K g (ι w)) :
    (globalWhittakerLinear n K).comp ι ≠ 0 := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply hv
  apply hι
  rw [map_zero]
  apply Subtype.ext
  have hz (g : AdelicGL n K) : globalWhittakerCoeff (ι v).val g = 0 := by
    have he := LinearMap.congr_fun h (ρ g v)
    change globalWhittakerLinear n K (ι (ρ g v)) = 0 at he
    rwa [hcov, globalWhittakerLinear_translate] at he
  exact (ι v).property.eq_zero_of_globalWhittakerCoeff_zero hn hz

/-- Its restriction to each finite local group has the same character as
the adopted finite-place Whittaker tests. -/
theorem globalWhittakerLinear_finite_covariant (v : FinPlace K)
    (ρ : Representation ℂ (AdelicGL n K) V) (ι : V →ₗ[ℂ] cuspidalFunctionSubmodule n K)
    (hcov : ∀ g w, ι (ρ g w) = cuspidalRightAction n K g (ι w))
    (u : Gn.N n (Place.fin v).Completion) (w : V) :
    ((globalWhittakerLinear n K).comp ι) (ρ (placeGLEmbed n (Place.fin v) u.val) w) =
      (Whittaker.upperUnipotentWhittakerCharacter v n u).val *
        ((globalWhittakerLinear n K).comp ι) w := by
  change globalWhittakerLinear n K (ι (ρ (placeGLEmbed n (Place.fin v) u.val) w)) = _
  rw [hcov]
  change globalWhittakerLinear n K
    (cuspidalRightAction n K (placeUnipotentEmbed n (Place.fin v) u).val (ι w)) =
      (Whittaker.upperUnipotentWhittakerCharacter v n u).val * globalWhittakerLinear n K (ι w)
  rw [globalWhittakerLinear_covariant]
  have he := DFunLike.congr_fun (globalGenericChar_comp_placeUnipotentEmbed n v) u
  change globalGenericChar n K (placeUnipotentEmbed n (Place.fin v) u) =
    Whittaker.upperUnipotentWhittakerCharacter v n u at he
  rw [he]

/-- Use the adopted local compact-test theorem on two actual cuspidal
realizations. At the specified finite place their chosen global
Whittaker functions have a common normalized mirabolic restriction.
The hypothesis of smoothness is on each actual local restriction. -/
theorem exists_shared_finite_whittaker_test_of_cuspidal_realizations
    (m : ℕ) (v : FinPlace K) {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Nontrivial V] [Nontrivial W]
    (ρ : Representation ℂ (AdelicGL (m + 1) K) V)
    (τ : Representation ℂ (AdelicGL (m + 1) K) W)
    (ι : V →ₗ[ℂ] cuspidalFunctionSubmodule (m + 1) K)
    (κ : W →ₗ[ℂ] cuspidalFunctionSubmodule (m + 1) K)
    (hι : Function.Injective ι) (hκ : Function.Injective κ)
    (hcι : ∀ g w, ι (ρ g w) = cuspidalRightAction (m + 1) K g (ι w))
    (hcκ : ∀ g w, κ (τ g w) = cuspidalRightAction (m + 1) K g (κ w))
    (hρ : IsSmooth (ρ.comp (placeGLEmbed (m + 1) (Place.fin v))))
    (hτ : IsSmooth (τ.comp (placeGLEmbed (m + 1) (Place.fin v)))) :
    ∃ f : Gn m (Place.fin v).Completion → ℂ, Whittaker.IsMirabolicCompactTest v f ∧ f 1 = 1 ∧
      ∃ w z,
        (∀ A : Gn m (Place.fin v).Completion,
          globalWhittakerCoeff (ι w).val
            (placeGLEmbed (m + 1) (Place.fin v) (Whittaker.mirabolicLevi m _ A).val) = f A ∧
          globalWhittakerCoeff (κ z).val
            (placeGLEmbed (m + 1) (Place.fin v) (Whittaker.mirabolicLevi m _ A).val) = f A) ∧
        (∀ p : mirabolicSubgroup (m + 1) (Place.fin v).Completion,
          globalWhittakerCoeff (ι w).val (placeGLEmbed (m + 1) (Place.fin v) p.val) =
          globalWhittakerCoeff (κ z).val (placeGLEmbed (m + 1) (Place.fin v) p.val)) := by
  let l := (globalWhittakerLinear (m + 1) K).comp ι
  let k := (globalWhittakerLinear (m + 1) K).comp κ
  have hl : l ≠ 0 := globalWhittakerLinear_comp_ne_zero (Nat.succ_pos m) ρ ι hι hcι
  have hk : k ≠ 0 := globalWhittakerLinear_comp_ne_zero (Nat.succ_pos m) τ κ hκ hcκ
  obtain ⟨f, hf, hf1, w, z, hlevi, hp⟩ := Whittaker.exists_shared_compact_whittaker_test (n := m) v
    (ρ.comp (placeGLEmbed (m + 1) (Place.fin v))) hρ
    (τ.comp (placeGLEmbed (m + 1) (Place.fin v))) hτ
    l hl k hk (globalWhittakerLinear_finite_covariant v ρ ι hcι)
    (globalWhittakerLinear_finite_covariant v τ κ hcκ)
  have hleft (g : FinitePlaceGL (m + 1) v) :
      l (ρ (placeGLEmbed (m + 1) (Place.fin v) g) w) =
        globalWhittakerCoeff (ι w).val (placeGLEmbed (m + 1) (Place.fin v) g) := by
    change globalWhittakerLinear (m + 1) K (ι (ρ _ w)) = _
    rw [hcι, globalWhittakerLinear_translate]
  have hright (g : FinitePlaceGL (m + 1) v) :
      k (τ (placeGLEmbed (m + 1) (Place.fin v) g) z) =
        globalWhittakerCoeff (κ z).val (placeGLEmbed (m + 1) (Place.fin v) g) := by
    change globalWhittakerLinear (m + 1) K (κ (τ _ z)) = _
    rw [hcκ, globalWhittakerLinear_translate]
  refine ⟨f, hf, hf1, w, z, fun A => ?_, fun p => ?_⟩
  · exact ⟨(hleft _).symm.trans (hlevi A).1, (hright _).symm.trans (hlevi A).2⟩
  · exact (hleft p.val).symm.trans ((hp p).trans (hright p.val))

end TruthMines.Core.NumberTheory.Automorphic.Global
