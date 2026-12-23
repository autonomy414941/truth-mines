/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.WhittakerInjectivity
public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicFiniteSupport
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicStandardTest

import TruthMines.Core.NumberTheory.Arith.Adele.Ray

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

open scoped BigOperators

namespace TruthMines.Core.NumberTheory.Automorphic.Global

open MeasureTheory NumberField Filter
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

/-- The genuine Whittaker integral for a continuous adelic function is
continuous in the adelic matrix, at every rank. -/
theorem continuous_globalWhittakerCoeff {φ : AdelicGL n K → ℂ}
    (hφ : Continuous φ) : Continuous (globalWhittakerCoeff φ) := by
  let p := Pattern.full n
  obtain ⟨C, hC, hDC⟩ := PatternSplit.exists_compact_fundamentalDomain_superset (K := K) p
  have hV := PatternUnipotent.adelicHaar_fundamentalDomain_eq_one p
    (PatternUnipotent.isFundamentalDomain_fundamentalDomain p K)
  have hR : (PatternUnipotent.adelicHaar p K).real
      (PatternUnipotent.fundamentalDomain p K) = 1 := by
    rw [measureReal_def, hV, ENNReal.toReal_one]
  exact continuous_setIntegral_of_compact_superset
    (PatternUnipotent.measurableSet_fundamentalDomain p K)
    (hV.trans_lt ENNReal.one_lt_top) hR hC hDC
    ((hφ.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)).mul
      ((Units.continuous_val.comp (continuous_globalGenericChar n K).inv).comp continuous_fst))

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

/-- Comparison of true cuspidal realizations from a common Whittaker function
on the adelic mirabolic and the same central transformation law. -/
theorem cuspidalFunction_eq_of_mirabolic_whittaker_eq (m : ℕ)
    (φ ξ : cuspidalFunctionSubmodule (m + 1) K) (ω : (Adele K)ˣ →* ℂˣ)
    (hφ : ∀ (g : AdelicGL (m + 1) K) (z : (Adele K)ˣ),
      φ.val (g * Gn.scalar (m + 1) z) = (ω z : ℂ) * φ.val g)
    (hξ : ∀ (g : AdelicGL (m + 1) K) (z : (Adele K)ˣ),
      ξ.val (g * Gn.scalar (m + 1) z) = (ω z : ℂ) * ξ.val g)
    (hW : ∀ p ∈ mirabolicSubgroup (m + 1) (Adele K),
      globalWhittakerCoeff φ.val p = globalWhittakerCoeff ξ.val p) : φ = ξ := by
  let d : cuspidalFunctionSubmodule (m + 1) K := φ - ξ
  have hω (g : AdelicGL (m + 1) K) (z : (Adele K)ˣ) :
      d.val (g * Gn.scalar (m + 1) z) = (ω z : ℂ) * d.val g := by
    change φ.val (g * Gn.scalar (m + 1) z) - ξ.val (g * Gn.scalar (m + 1) z) =
      (ω z : ℂ) * (φ.val g - ξ.val g)
    rw [hφ, hξ, mul_sub]
  have hD (p : AdelicGL (m + 1) K) (hp : p ∈ mirabolicSubgroup (m + 1) (Adele K)) :
      globalWhittakerCoeff d.val p = 0 := by
    rw [← globalWhittakerLinear_translate (φ := d) p]
    change (globalWhittakerLinear (m + 1) K) (cuspidalRightAction (m + 1) K p (φ - ξ)) = 0
    rw [map_sub, map_sub, globalWhittakerLinear_translate, globalWhittakerLinear_translate, sub_eq_zero]
    exact hW p hp
  apply Subtype.ext
  exact sub_eq_zero.mp (d.property.eq_zero_of_mirabolic_whittaker_zero m ω hω hD)

/-- A nonzero rationally invariant cuspidal function has central character
trivial on principal ideles. -/
theorem centralCharacter_apply_principal (φ : cuspidalFunctionSubmodule n K) (hφ : φ ≠ 0)
    (ω : (Adele K)ˣ →* ℂˣ)
    (hω : ∀ (g : AdelicGL n K) z, φ.val (g * Gn.scalar n z) = (ω z : ℂ) * φ.val g)
    (z : Kˣ) : ω (Idele.unitsEquiv (Idele.diag z)) = 1 := by
  obtain ⟨g, hg⟩ : ∃ g, φ.val g ≠ 0 := by
    by_contra! hz
    exact hφ (Subtype.ext (funext hz))
  let zA := Idele.unitsEquiv (Idele.diag z)
  have he : rationalGL n K (Gn.scalar n z) = Gn.scalar n zA := by
    change Gn.map (algebraMap K (Adele K)) (Gn.scalar n z) = Gn.scalar n zA
    rw [Gn.map_scalar]
    exact congrArg (Gn.scalar n)
      ((Idele.unitsEquiv (K := K)).apply_symm_apply _).symm
  have hφg : φ.val (g * Gn.scalar n zA) = φ.val g := by
    rw [← Matrix.GeneralLinearGroup.scalar_commute zA g, ← he]
    exact φ.property.left_invariant (Gn.scalar n z) g
  apply Units.ext
  change (ω zA : ℂ) = 1
  apply mul_right_cancel₀ hg
  rw [one_mul, ← hω g zA, hφg]

/-- The cofinite unramified data (units and uniformizer) determines an
arbitrary continuous central character, not just a finite-order one.
Use the closed idelic kernel, rather than an open finite-order kernel. -/
private theorem centralCharacter_eq_of_cofinite_finitePlaces
    (ω ω' : (Adele K)ˣ →* ℂˣ) (hω : Continuous ω) (hω' : Continuous ω')
    (hd : ∀ z : Kˣ, ω (Idele.unitsEquiv (Idele.diag z)) =
      ω' (Idele.unitsEquiv (Idele.diag z)))
    (hv : ∀ᶠ v : FinPlace K in cofinite,
      (∀ u ∈ (Place.fin v).subgroup, ω (Idele.unitsEquiv (Idele.single (.fin v) u)) =
          ω' (Idele.unitsEquiv (Idele.single (.fin v) u))) ∧
      ω (Idele.unitsEquiv (Idele.single (.fin v) v.uniformizer)) =
        ω' (Idele.unitsEquiv (Idele.single (.fin v) v.uniformizer))) :
    ω = ω' := by
  let f := ω.comp (Idele.unitsEquiv (K := K)).toMonoidHom
  let f' := ω'.comp (Idele.unitsEquiv (K := K)).toMonoidHom
  let r : Idele K →* ℂˣ := f / f'
  have hc : Continuous r :=
    (hω.comp Idele.continuous_unitsEquiv).div' (hω'.comp Idele.continuous_unitsEquiv)
  have hclosed : IsClosed (r.ker : Set (Idele K)) := isClosed_eq hc continuous_const
  have hdker : (Idele.diag (K := K)).range ≤ r.ker := by
    rintro _ ⟨z, rfl⟩
    exact div_eq_one.mpr (hd z)
  have hcof : ∀ᶠ v : Place K in cofinite, (Idele.single v).range ≤ r.ker := by
    rw [Place.eventually_iff_fin]
    filter_upwards [hv] with v h
    have hunit : (Place.fin v).subgroup ≤ r.ker.comap (Idele.single (.fin v)) := by
      intro u hu
      exact div_eq_one.mpr (h.1 u hu)
    exact Idele.single_range_le_of_ord hunit v.ord_uniformizer (div_eq_one.mpr h.2)
  have ht := Idele.eq_top hclosed hdker hcof
  apply MonoidHom.ext
  intro z
  have hmem : Idele.unitsEquiv.symm z ∈ r.ker := by
    rw [ht]
    exact Subgroup.mem_top _
  have hq := div_eq_one.mp (show f (Idele.unitsEquiv.symm z) /
    f' (Idele.unitsEquiv.symm z) = 1 from hmem)
  change ω (Idele.unitsEquiv (Idele.unitsEquiv.symm z)) =
    ω' (Idele.unitsEquiv (Idele.unitsEquiv.symm z)) at hq
  rwa [MulEquiv.apply_symm_apply] at hq

/-- Matching on the genuine finite-support adelic mirabolic elements suffices
for matching on the full adelic mirabolic. -/
theorem globalWhittakerCoeff_eq_on_mirabolic_of_finset {φ ξ : AdelicGL n K → ℂ}
    (hφ : Continuous φ) (hξ : Continuous ξ)
    (hfin : ∀ (p : AdelicGL n K), p ∈ mirabolicSubgroup n (Adele K) →
      ∀ s : Finset (Place K), globalWhittakerCoeff φ (adelicGLOnFinset p s) =
        globalWhittakerCoeff ξ (adelicGLOnFinset p s)) :
    ∀ p ∈ mirabolicSubgroup n (Adele K), globalWhittakerCoeff φ p =
      globalWhittakerCoeff ξ p := by
  intro p hp
  have hf := ((continuous_globalWhittakerCoeff hφ).tendsto p).comp (tendsto_adelicGLOnFinset p)
  have hg := ((continuous_globalWhittakerCoeff hξ).tendsto p).comp (tendsto_adelicGLOnFinset p)
  have he : ((globalWhittakerCoeff φ) ∘ adelicGLOnFinset p) =
      ((globalWhittakerCoeff ξ) ∘ adelicGLOnFinset p) := funext (hfin p hp)
  rw [he] at hf
  exact tendsto_nhds_unique hf hg

open Classical in
/-- A placewise multiplier on the actual mirabolic, valid after arbitrary
translations at the other places, gives a product on genuine finite-support
adeles. This does not assume a tensor factorization of the representation. -/
theorem globalWhittakerCoeff_onFinset_eq_prod (φ : AdelicGL n K → ℂ)
    (B : (v : Place K) → mirabolicSubgroup n v.Completion → ℂ)
    (hB : ∀ (v : Place K) (q : mirabolicSubgroup n v.Completion)
      (p : AdelicGL n K), p ∈ mirabolicSubgroup n (Adele K) →
      adelicGLEval n v p = 1 →
      globalWhittakerCoeff φ (placeGLEmbed n v q.val * p) =
        B v q * globalWhittakerCoeff φ p)
    {p : AdelicGL n K} (hp : p ∈ mirabolicSubgroup n (Adele K)) (s : Finset (Place K)) :
    globalWhittakerCoeff φ (adelicGLOnFinset p s) =
      (∏ v ∈ s, B v ⟨adelicGLEval n v p, mem_mirabolicSubgroup_iff_local.mp hp v⟩) *
        globalWhittakerCoeff φ 1 := by
  induction s using Finset.induction_on with
  | empty => simp only [adelicGLOnFinset_empty, Finset.prod_empty, one_mul]
  | @insert v s hv ih =>
    have he : adelicGLEval n v (adelicGLOnFinset p s) = 1 := by
      rw [adelicGLEval_onFinset, ite_eq_right hv]
    rw [adelicGLOnFinset_insert p s v hv, Finset.prod_insert hv]
    rw [hB v ⟨adelicGLEval n v p, mem_mirabolicSubgroup_iff_local.mp hp v⟩
      (adelicGLOnFinset p s) (adelicGLOnFinset_mem_mirabolic hp s) he, ih, mul_assoc]

/-- Matching placewise multipliers and the value at the identity gives
equality of the genuine global Whittaker functions on the adelic mirabolic. -/
theorem globalWhittakerCoeff_eq_on_mirabolic_of_placewise {φ ξ : AdelicGL n K → ℂ}
    (hφ : Continuous φ) (hξ : Continuous ξ)
    (h1 : globalWhittakerCoeff φ 1 = globalWhittakerCoeff ξ 1)
    (B : (v : Place K) → mirabolicSubgroup n v.Completion → ℂ)
    (hB : ∀ (v : Place K) (q : mirabolicSubgroup n v.Completion)
      (p : AdelicGL n K), p ∈ mirabolicSubgroup n (Adele K) →
      adelicGLEval n v p = 1 →
      globalWhittakerCoeff φ (placeGLEmbed n v q.val * p) =
          B v q * globalWhittakerCoeff φ p ∧
        globalWhittakerCoeff ξ (placeGLEmbed n v q.val * p) =
          B v q * globalWhittakerCoeff ξ p) :
    ∀ p ∈ mirabolicSubgroup n (Adele K), globalWhittakerCoeff φ p = globalWhittakerCoeff ξ p := by
  refine globalWhittakerCoeff_eq_on_mirabolic_of_finset hφ hξ fun p hp s => ?_
  rw [globalWhittakerCoeff_onFinset_eq_prod φ B (fun v q p h hp' => (hB v q p h hp').1) hp s,
    globalWhittakerCoeff_onFinset_eq_prod ξ B (fun v q p h hp' => (hB v q p h hp').2) hp s, h1]

/-- Cofinite central agreement suffices in the true mirabolic comparison.
No identification of the central characters at the exceptional places,
including the archimedean places, is assumed. -/
theorem cuspidalFunction_eq_of_finiteSupport_whittaker_eq_and_cofinite_center (m : ℕ)
    (φ ξ : cuspidalFunctionSubmodule (m + 1) K) (hφ0 : φ ≠ 0) (hξ0 : ξ ≠ 0)
    (ω ω' : (Adele K)ˣ →* ℂˣ) (hc : Continuous ω) (hc' : Continuous ω')
    (hφ : ∀ (g : AdelicGL (m + 1) K) z,
      φ.val (g * Gn.scalar (m + 1) z) = (ω z : ℂ) * φ.val g)
    (hξ : ∀ (g : AdelicGL (m + 1) K) z,
      ξ.val (g * Gn.scalar (m + 1) z) = (ω' z : ℂ) * ξ.val g)
    (hv : ∀ᶠ v : FinPlace K in cofinite,
      (∀ u ∈ (Place.fin v).subgroup, ω (Idele.unitsEquiv (Idele.single (.fin v) u)) =
          ω' (Idele.unitsEquiv (Idele.single (.fin v) u))) ∧
      ω (Idele.unitsEquiv (Idele.single (.fin v) v.uniformizer)) =
        ω' (Idele.unitsEquiv (Idele.single (.fin v) v.uniformizer)))
    (hfin : ∀ (p : AdelicGL (m + 1) K), p ∈ mirabolicSubgroup (m + 1) (Adele K) →
      ∀ s : Finset (Place K), globalWhittakerCoeff φ.val (adelicGLOnFinset p s) =
        globalWhittakerCoeff ξ.val (adelicGLOnFinset p s)) :
    φ = ξ := by
  have hd (z : Kˣ) : ω (Idele.unitsEquiv (Idele.diag z)) =
      ω' (Idele.unitsEquiv (Idele.diag z)) :=
    (centralCharacter_apply_principal φ hφ0 ω hφ z).trans
      (centralCharacter_apply_principal ξ hξ0 ω' hξ z).symm
  have he := centralCharacter_eq_of_cofinite_finitePlaces ω ω' hc hc' hd hv
  subst ω'
  exact cuspidalFunction_eq_of_mirabolic_whittaker_eq m φ ξ ω hφ hξ
    (globalWhittakerCoeff_eq_on_mirabolic_of_finset φ.property.continuous
      ξ.property.continuous hfin)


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
