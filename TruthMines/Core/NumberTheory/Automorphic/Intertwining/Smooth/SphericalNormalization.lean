/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.Words

/-! # The spherical line is preserved by the continued smooth intertwiner -/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth

open Matrix MeasureTheory Polynomial
open TruthMines.Core.NumberTheory.Arith

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K) {i j : Fin n}
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "q" => v.asIdeal.absNorm

private def sphericalCompact : compactPictureSpace (n := n) v :=
  ⟨fun _ => 1, ⟨IsLocallyConstant.const 1,fun _ _ _ => rfl⟩⟩

private theorem sphericalValueAt_compact (α : Fin n → ℂˣ) (g : Kv) :
    (normalizedSphericalVector v α).valueAt v α g.val = 1 := by
  simpa using normalizedSphericalVector_apply v α (1 : upperBorel (F := Fv) n) g

private theorem compactPictureEquiv_spherical (α : Fin n → ℂˣ) :
    compactPictureEquiv v α (normalizedSphericalVector v α).val = sphericalCompact v := by
  apply Subtype.ext
  funext k
  exact sphericalValueAt_compact v α k

private theorem compactExtend_spherical (α : Fin n → ℂˣ) :
    compactExtend v α (sphericalCompact v) = (normalizedSphericalVector v α).val :=
  (compactPictureEquiv v α).symm_apply_eq.mpr (compactPictureEquiv_spherical v α).symm

private theorem rootCompactLinear_spherical (h : IsSimpleRoot i j) (z : ℂ)
    (hd : 1-(q : ℂ)⁻¹*z ≠ 0) :
    rootCompactLinear v h z (sphericalCompact v) = sphericalCompact v := by
  let ψ := sphericalCompact (n := n) v
  let U := compactStabilizer v ψ
  let f := compactStabilizerElement v ψ
  obtain ⟨L,hL⟩ := existsStableCompactLevel v h U
  have he := rootCompactFn_from_level v h z U L hL f
  change rootCompactLinear v h z ψ = _ at he
  rw [he]
  apply Subtype.ext
  funext k
  have hpoly : rootNumerator v h ψ k L = 1-C ((q : ℂ)⁻¹) * X := by
    apply polyUnique_of_small_normalized v
    intro t ht₀ ht
    let β := oneRootParameter i t ht₀
    have hβ : ‖(β i : ℂ)/β j‖ < 1 := by
      simpa only [β,oneRootParameter_ratio h t ht₀] using ht
    change rootNormalizedAt v h ψ k L t = _
    rw [rootNormalizedAt_oneRoot v h U L hL ψ f.property k t ht₀ ht,compactExtend_spherical]
    change (∫ x, simpleIntertwiningKernel v β h k.val x ∂unitAdditiveHaar v) /
      gindikinKarpelevichFactor v t = _
    rw [(simpleIntertwiningKernel_integral_at v β h hβ k.val).2,
      sphericalValueAt_compact v _ k,mul_one,show (β i : ℂ)/β j = t from oneRootParameter_ratio h t ht₀]
    have ht₁ : 1-t ≠ 0 := by
      intro h
      have he : t = 1 := (sub_eq_zero.mp h).symm
      simp [he] at ht
    have hc : gindikinKarpelevichFactor v t ≠ 0 :=
      div_ne_zero (simplePoleDen_ne_zero_of_norm_lt v t ht) ht₁
    rw [div_self hc,eval_sub,eval_mul,eval_C,eval_one,eval_X,
      div_self (simplePoleDen_ne_zero_of_norm_lt v t ht)]
  change rootNormalizedAt v h ψ k L z = 1
  rw [rootNormalizedAt,hpoly,eval_sub,eval_mul,eval_C,eval_one,eval_X,div_self hd]

private theorem genuineNormalizedSimple_spherical (h : IsSimpleRoot i j) (α : Fin n → ℂˣ)
    (hα : GenericParameter v α) :
    genuineNormalizedSimple v h α hα (normalizedSphericalVector v α).val =
      (normalizedSphericalVector v (weylTwist (Equiv.swap i j) α)).val := by
  apply (compactPictureEquiv v (weylTwist (Equiv.swap i j) α)).injective
  rw [genuineNormalizedSimple_compact,compactPictureEquiv_spherical,compactPictureEquiv_spherical]
  exact rootCompactLinear_spherical v h _ (rootDenominator_generic v hα h)

private theorem normalizedWordMap_spherical (α : Fin n → ℂˣ)
    (hα : GenericParameter v α) {w : Equiv.Perm (Fin n)} (W : ReducedSimpleWord w) :
    normalizedWordMap v α hα W (normalizedSphericalVector v α).val =
      (normalizedSphericalVector v (weylTwist w α)).val := by
  induction W with
  | one => rfl
  | @step w i j h ha P ih =>
    change genuineNormalizedSimple v h (weylTwist w α) (genericParameter_weylTwist v hα w)
      (normalizedWordMap v α hα P (normalizedSphericalVector v α).val) = _
    rw [ih]
    exact genuineNormalizedSimple_spherical v h (weylTwist w α) (genericParameter_weylTwist v hα w)

/-- The normalized operator sends the actual unit-normalized hyperspecial
vector to the corresponding vector for the twisted parameter, even outside
its original convergence chamber. -/
theorem normalizedWeylMap_spherical (α : Fin n → ℂˣ) (hα : GenericParameter v α)
    (w : Equiv.Perm (Fin n)) :
    normalizedWeylMap v α hα w (normalizedSphericalVector v α).val =
      (normalizedSphericalVector v (weylTwist w α)).val :=
  normalizedWordMap_spherical v α hα (chosenReducedWord w)

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth
