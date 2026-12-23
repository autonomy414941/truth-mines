/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.RankTwoRestriction

/-! # Genuine normalized Weyl equivalences and their cocycle -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth

noncomputable section

section

open Matrix MeasureTheory Filter Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining


variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K) {i j : Fin n}
local notation "s" => Equiv.swap i j

theorem normalizedWeylCompact_one (α : Fin n → ℂˣ) (hα : GenericParameter v α) :
    normalizedWeylCompact v α hα (1 : Equiv.Perm (Fin n)) = LinearMap.id := by
  apply LinearMap.ext
  intro f
  change compactPictureEquiv v α
    (normalizedWeylMap v α hα 1 ((compactPictureEquiv v α).symm f)) = f
  rw [normalizedWeylMap_one]
  change compactPictureEquiv v α ((compactPictureEquiv v α).symm f) = f
  simp

private theorem normalize_arbitrary_left_step
    (α : Fin n → ℂˣ) (hα : GenericParameter v α) (w : Equiv.Perm (Fin n)) (h : IsSimpleRoot i j) :
    normalizedWeylCompact v α hα (s*w) =
      (rootCompactLinear v h ((weylTwist w α i : ℂ)/weylTwist w α j)).comp
        (normalizedWeylCompact v α hα w) := by
  by_cases ha : w.symm i < w.symm j
  · exact normalizedWeylCompact_step v α hα w h ha
  · let u := s*w
    have hu : s*u = w := by
      have hs : s*s = 1 := Equiv.ext fun k => Equiv.swap_apply_self i j k
      rw [show u = s*w by rfl,← mul_assoc,hs,one_mul]
    have hl : w.symm j < w.symm i :=
      lt_of_le_of_ne (le_of_not_gt ha) (w.symm.injective.ne h.lt.ne')
    have huinc : u.symm i < u.symm j := by
      change w.symm (s i) < w.symm (s j)
      simpa only [Equiv.swap_apply_left,Equiv.swap_apply_right] using hl
    have hstep := normalizedWeylCompact_step v α hα u h huinc
    rw [hu] at hstep
    have hβ : weylTwist w α = weylTwist s (weylTwist u α) := by
      change weylTwist w α = weylTwist (s*u) α
      rw [hu]
    have hr : (weylTwist w α i : ℂ)/weylTwist w α j =
        (weylTwist u α j : ℂ)/weylTwist u α i := by
      rw [hβ]
      simp only [weylTwist,Function.comp_apply,Equiv.symm_swap,Equiv.swap_apply_left,Equiv.swap_apply_right]
    change normalizedWeylCompact v α hα u = _
    rw [hstep,hr,← LinearMap.comp_assoc,simpleRootInverse v (weylTwist u α) (genericParameter_weylTwist v hα u) h,
      LinearMap.id_comp]

/-- The remaining Weyl composition laws follow from length-increasing steps
and simple inversion alone; no second Coxeter word system is used. -/
theorem normalizedWeylCompact_mul
    (α : Fin n → ℂˣ) (hα : GenericParameter v α) (u w : Equiv.Perm (Fin n)) :
    normalizedWeylCompact v α hα (u*w) =
      (normalizedWeylCompact v (weylTwist w α) (genericParameter_weylTwist v hα w) u).comp
        (normalizedWeylCompact v α hα w) := by
  obtain ⟨W⟩ := reducedSimpleWord_exists u
  induction W with
  | one => rw [normalizedWeylCompact_one,one_mul,LinearMap.id_comp]
  | @step u i j h ha P ih =>
    rw [mul_assoc,normalize_arbitrary_left_step v α hα (u*w) h,ih,
      normalizedWeylCompact_step v (weylTwist w α) (genericParameter_weylTwist v hα w) u h ha]
    rw [LinearMap.comp_assoc]
    rfl

end

section

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining


variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K)

/-- All Weyl products, not just reduced concatenations, act by the exact
normalized cocycle in the actual smooth principal-series family. -/
theorem normalizedWeylMap_mul (α : Fin n → ℂˣ) (hα : GenericParameter v α)
    (u w : Equiv.Perm (Fin n)) :
    normalizedWeylMap v α hα (u*w) =
      (normalizedWeylMap v (weylTwist w α) (genericParameter_weylTwist v hα w) u).comp
        (normalizedWeylMap v α hα w) := by
  apply DFunLike.ext _ _
  intro f
  apply (compactPictureEquiv v (weylTwist (u*w) α)).injective
  have he := DFunLike.congr_fun
    (normalizedWeylCompact_mul v α hα u w)
      (compactPictureEquiv v α f)
  change compactPictureEquiv v (weylTwist (u*w) α) (normalizedWeylMap v α hα (u*w) f) =
    compactPictureEquiv v (weylTwist u (weylTwist w α))
      (normalizedWeylMap v (weylTwist w α) (genericParameter_weylTwist v hα w) u
        (normalizedWeylMap v α hα w f))
  simpa only [normalizedWeylCompact,normalizedWeylCompactOn,normalizedWeylMap,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.comp_apply] using he

theorem weylTwist_inv_cancel (w : Equiv.Perm (Fin n)) (α : Fin n → ℂˣ) :
    weylTwist w⁻¹ (weylTwist w α) = α := by
  change weylTwist (w⁻¹*w) α = α
  rw [inv_mul_cancel]
  rfl

def normalizedWeylCompactEquiv (α : Fin n → ℂˣ) (hα : GenericParameter v α)
    (w : Equiv.Perm (Fin n)) : compactPictureSpace (n := n) v ≃ₗ[ℂ] compactPictureSpace (n := n) v := by
  let β := weylTwist w α
  let hβ := genericParameter_weylTwist v hα w
  let R := normalizedWeylCompact v α hα w
  let S := normalizedWeylCompact v β hβ w⁻¹
  have hL := normalizedWeylCompact_mul v α hα w⁻¹ w
  have hL' : LinearMap.id = S.comp R := by
    simpa only [inv_mul_cancel,normalizedWeylCompact_one] using hL
  have hR := normalizedWeylCompact_mul v β hβ w w⁻¹
  have hα' : weylTwist w⁻¹ β = α := weylTwist_inv_cancel w α
  have hR' : LinearMap.id = R.comp S := by
    simpa only [mul_inv_cancel,normalizedWeylCompact_one,hα'] using hR
  exact { R with
    invFun := S
    left_inv := fun f => (DFunLike.congr_fun hL' f).symm
    right_inv := fun f => (DFunLike.congr_fun hR' f).symm }

/-- The normalized equivalence of genuine smooth representations. Its inverse
comes from the inverse Weyl element at the twisted parameter. -/
def normalizedWeylEquiv (α : Fin n → ℂˣ) (hα : GenericParameter v α)
    (w : Equiv.Perm (Fin n)) :
    (unramifiedPrincipalSeries v α).Equiv (unramifiedPrincipalSeries v (weylTwist w α)) := by
  let e := ((compactPictureEquiv v α).trans (normalizedWeylCompactEquiv v α hα w)).trans
    (compactPictureEquiv v (weylTwist w α)).symm
  have he (f : UnramifiedPrincipalSeriesSpace v α) :
      e f = normalizedWeylMap v α hα w f := by
    change (compactPictureEquiv v (weylTwist w α)).symm
      (normalizedWeylCompact v α hα w (compactPictureEquiv v α f)) = _
    simp only [normalizedWeylCompact,normalizedWeylCompactOn,normalizedWeylMap,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply,Representation.IntertwiningMap.toLinearMap_apply]
  refine Representation.Equiv.mk e ?_
  intro g
  apply LinearMap.ext
  intro f
  change e (unramifiedPrincipalSeries v α g f) =
    unramifiedPrincipalSeries v (weylTwist w α) g (e f)
  rw [he,he]
  exact Representation.IntertwiningMap.isIntertwining _ _ (normalizedWeylMap v α hα w) g f

@[simp] theorem normalizedWeylEquiv_apply (α : Fin n → ℂˣ) (hα : GenericParameter v α)
    (w : Equiv.Perm (Fin n)) (f : UnramifiedPrincipalSeriesSpace v α) :
    normalizedWeylEquiv v α hα w f = normalizedWeylMap v α hα w f := by
  change (compactPictureEquiv v (weylTwist w α)).symm
    (normalizedWeylCompact v α hα w (compactPictureEquiv v α f)) = _
  simp only [normalizedWeylCompact,normalizedWeylCompactOn,normalizedWeylMap,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,Representation.IntertwiningMap.toLinearMap_apply]

end

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth
