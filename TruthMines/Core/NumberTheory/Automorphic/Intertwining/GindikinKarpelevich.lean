/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.AbsoluteParameters
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.InversionHaarProduct
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.SimpleCovariantIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spherical Gindikin–Karpelevich for unramified GL(n)

The actual inversion-group integral is absolutely convergent on its chamber
and equals the split root product times the Weyl-twisted normalized spherical
vector. This is the convergence-domain spherical formula of Casselman (1980),
Theorem 3.1 and Remark 3.3. Our subgroup is the standard representative of the
unipotent quotient, with its integer points of volume one. No continuation
outside the convergence domain is used.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining

open Matrix MeasureTheory MeasureTheory.Measure
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

noncomputable section

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
variable {n : ℕ} {i j : Fin n}

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "s" => Equiv.swap i j

theorem inversionRatio_step_inl (w : Equiv.Perm (Fin n)) (h : IsSimpleRoot i j)
    (ha : w.symm i < w.symm j) (α : Fin n → ℂˣ) (p : WeylInversion w) :
    inversionRootRatio (s*w) α (simpleMulInversionEquiv w h ha (Sum.inl p)) =
      inversionRootRatio w α p := by
  change (α (w.symm (s (s p.val.2))) : ℂ) / (α (w.symm (s (s p.val.1))) : ℂ) = _
  simp only [Equiv.swap_apply_self, inversionRootRatio]

theorem inversionRatio_step_inr (w : Equiv.Perm (Fin n)) (h : IsSimpleRoot i j)
    (ha : w.symm i < w.symm j) (α : Fin n → ℂˣ) (x : Unit) :
    inversionRootRatio (s*w) α (simpleMulInversionEquiv w h ha (Sum.inr x)) =
      (weylTwist w α i : ℂ) / (weylTwist w α j : ℂ) := by
  cases x
  change (α (w.symm (s j)) : ℂ) / (α (w.symm (s i)) : ℂ) = _
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, weylTwist, Function.comp_apply]

/-- A length-increasing simple reflection appends exactly one factor. -/
theorem inversionRatio_product_step {R : Type*} [CommMonoid R]
    (w : Equiv.Perm (Fin n)) (h : IsSimpleRoot i j)
    (ha : w.symm i < w.symm j) (α : Fin n → ℂˣ) (f : ℂ → R) :
    (∏ p : WeylInversion (s*w), f (inversionRootRatio (s*w) α p)) =
      (∏ p : WeylInversion w, f (inversionRootRatio w α p)) *
        f ((weylTwist w α i : ℂ) / (weylTwist w α j : ℂ)) := by
  let e := simpleMulInversionEquiv w h ha
  have he := Fintype.prod_equiv e
    (fun (p : WeylInversion w ⊕ Unit) => f (inversionRootRatio (s*w) α (e p)))
    (fun (p : WeylInversion (s*w)) => f (inversionRootRatio (s*w) α p))
    (fun _ => rfl)
  rw [← he,Fintype.prod_sum_type]
  simp [e,inversionRatio_step_inl,inversionRatio_step_inr]

private theorem factor_product_step (w : Equiv.Perm (Fin n)) (h : IsSimpleRoot i j)
    (ha : w.symm i < w.symm j) (α : Fin n → ℂˣ) :
    (∏ p : WeylInversion (s*w), gindikinKarpelevichFactor v (inversionRootRatio (s*w) α p)) =
      (∏ p : WeylInversion w, gindikinKarpelevichFactor v (inversionRootRatio w α p)) *
        gindikinKarpelevichFactor v ((weylTwist w α i : ℂ) / (weylTwist w α j : ℂ)) :=
  inversionRatio_product_step w h ha α (gindikinKarpelevichFactor v)

private theorem weylTwist_mul (w₁ w₂ : Equiv.Perm (Fin n)) (α : Fin n → ℂˣ) :
    weylTwist (w₁*w₂) α = weylTwist w₁ (weylTwist w₂ α) :=
  rfl

private theorem sphericalIntertwiningKernel_continuous (w : Equiv.Perm (Fin n)) (α : Fin n → ℂˣ)
    (g : Gv) : Continuous (sphericalIntertwiningKernel v w α g) :=
  (UnramifiedSphericalSpace.continuous_valueAt v α (normalizedSphericalVector v α)).comp
    ((continuous_const.mul continuous_subtype_val).mul_const g)

theorem inversionUnipotent_one_subsingleton (n : ℕ) :
    Subsingleton (inversionUnipotent Fv (1 : Equiv.Perm (Fin n))) := by
  let H := inversionUnipotent Fv (1 : Equiv.Perm (Fin n))
  refine ⟨fun (u u' : H) => ?_⟩
  suffices hh : ∀ z : H, z.val = 1 by exact Subtype.ext ((hh u).trans (hh u').symm)
  intro z
  obtain ⟨hU,hD,hL⟩ := (mem_inversionUnipotent_iff (1 : Equiv.Perm (Fin n)) z.val).mp z.property
  apply Units.ext
  ext a b
  change z.val.val a b = (1 : Matrix (Fin n) (Fin n) Fv) a b
  by_cases hab : a = b
  · subst b
    rw [Matrix.one_apply_eq]
    exact hD a
  · rw [Matrix.one_apply_ne hab]
    rcases lt_or_gt_of_ne hab with h | h
    · exact hL a b h
    · exact hU a b h

theorem inversionUnipotentHaar_one_isProbability (n : ℕ) :
    IsProbabilityMeasure (inversionUnipotentHaar v (1 : Equiv.Perm (Fin n))) := by
  let H := inversionUnipotent Fv (1 : Equiv.Perm (Fin n))
  let _ := inversionUnipotent_one_subsingleton v n
  have hI : (inversionUnipotentIntegers v (1 : Equiv.Perm (Fin n)) : Set H) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    rw [show z = 1 from Subsingleton.elim _ _]
    exact (inversionUnipotentIntegers v (1 : Equiv.Perm (Fin n))).one_mem
  exact ⟨by rw [← hI,inversionUnipotentHaar_integers]⟩

private theorem gindikinKarpelevich_one (α : Fin n → ℂˣ) :
    GindikinKarpelevichStatement v 1 α := by
  intro _ g
  have := weylInversion_one_isEmpty n
  let H := inversionUnipotent Fv (1 : Equiv.Perm (Fin n))
  let _ := inversionUnipotent_one_subsingleton v n
  let _ := inversionUnipotentHaar_one_isProbability v n
  have hk : sphericalIntertwiningKernel v (1 : Equiv.Perm (Fin n)) α g =
      (fun _ : H => (normalizedSphericalVector v α).valueAt v α g) := by
    funext u
    rw [show u = 1 from Subsingleton.elim _ _]
    simp [sphericalIntertwiningKernel]
  rw [hk]
  refine ⟨integrable_const _,?_⟩
  rw [show weylTwist (1 : Equiv.Perm (Fin n)) α = α by rfl]
  simp

private def simpleStepArgument (w : Equiv.Perm (Fin n)) (h : IsSimpleRoot i j)
    (ha : w.symm i < w.symm j) (g : Gv) (x : Fv) : Gv :=
  Gn.perm Fv s * (inversionSimpleSection h w ha (Multiplicative.ofAdd x)).val * g

private theorem sphericalKernel_simpleStep (w : Equiv.Perm (Fin n)) (h : IsSimpleRoot i j)
    (ha : w.symm i < w.symm j) (α : Fin n → ℂˣ) (g : Gv) (x : Fv)
    (u : inversionUnipotent Fv w) :
    sphericalIntertwiningKernel v (s*w) α g (inversionSimpleSplitHomeomorph h w ha (x,u)) =
      sphericalIntertwiningKernel v w α (simpleStepArgument v w h ha g x) u := by
  let P := Gn.perm Fv s
  let N := (inversionSimpleSection h w ha (Multiplicative.ofAdd x)).val
  have hp : P⁻¹ = P := by rw [← map_inv]; rfl
  change (normalizedSphericalVector v α).valueAt v α
    ((Gn.perm Fv (s*w))⁻¹ * ((P * u.val * P⁻¹) * N) * g) =
      (normalizedSphericalVector v α).valueAt v α
        ((Gn.perm Fv w)⁻¹ * u.val * (P * N * g))
  apply congrArg ((normalizedSphericalVector v α).valueAt v α)
  rw [map_mul,_root_.mul_inv_rev]
  change (Gn.perm Fv w)⁻¹ * P⁻¹ * (P * u.val * P⁻¹ * N) * g = _
  calc
    _ = (Gn.perm Fv w)⁻¹ * u.val * (P⁻¹ * N * g) := by group
    _ = _ := by rw [hp]

/-- The convergence chamber splits at a length-increasing simple reflection. -/
theorem sphericalIntertwiningChamber_step (α : Fin n → ℂˣ) (w : Equiv.Perm (Fin n)) (h : IsSimpleRoot i j)
    (ha : w.symm i < w.symm j) (hc : SphericalIntertwiningChamber (s*w) α) :
    SphericalIntertwiningChamber w α ∧ ‖(weylTwist w α i : ℂ) / (weylTwist w α j : ℂ)‖ < 1 := by
  constructor
  · intro p
    simpa only [inversionRatio_step_inl w h ha α p] using
      hc (simpleMulInversionEquiv w h ha (Sum.inl p))
  · simpa only [inversionRatio_step_inr w h ha α ()] using
      hc (simpleMulInversionEquiv w h ha (Sum.inr ()))

private theorem gindikinKarpelevich_step (w : Equiv.Perm (Fin n)) (h : IsSimpleRoot i j)
    (ha : w.symm i < w.symm j) (ih : ∀ β, GindikinKarpelevichStatement v w β)
    (α : Fin n → ℂˣ) : GindikinKarpelevichStatement v (s*w) α := by
  intro hc g
  let μ := unitAdditiveHaar v
  let ν := inversionUnipotentHaar v w
  let e := inversionSimpleSplitHomeomorph (F := Fv) h w ha
  let D (β : Fin n → ℂˣ) := ∏ p : WeylInversion w,
    gindikinKarpelevichFactor v (inversionRootRatio w β p)
  let β := absoluteParameters α
  have hcβ : SphericalIntertwiningChamber (s*w) β := by
    intro p
    simpa only [β,inversionRootRatio_absolute_norm] using hc p
  have hi x := ih α (sphericalIntertwiningChamber_step α w h ha hc).1 (simpleStepArgument v w h ha g x)
  have hiβ x := ih β (sphericalIntertwiningChamber_step β w h ha hcβ).1 (simpleStepArgument v w h ha g x)
  have hs := simpleIntertwiningKernel_integral_at v (weylTwist w α) h (sphericalIntertwiningChamber_step α w h ha hc).2 g
  have hsβ := simpleIntertwiningKernel_integral_at v (weylTwist w β) h (sphericalIntertwiningChamber_step β w h ha hcβ).2 g
  let f := sphericalIntertwiningKernel v (s*w) α g
  have hstep (x : Fv) (u : inversionUnipotent Fv w) :
      f (e (x,u)) = sphericalIntertwiningKernel v w α (simpleStepArgument v w h ha g x) u :=
    sphericalKernel_simpleStep v w h ha α g x u
  have hn (x : Fv) :
      (∫ u, ‖f (e (x,u))‖ ∂ν) =
        (D β * simpleIntertwiningKernel v (weylTwist w β) h g x).re := by
    have hr :
        (∫ u, sphericalIntertwiningKernel v w β (simpleStepArgument v w h ha g x) u ∂ν).re =
          ∫ u, (sphericalIntertwiningKernel v w β (simpleStepArgument v w h ha g x) u).re ∂ν :=
      (integral_re (hiβ x).1).symm
    rw [show D β * simpleIntertwiningKernel v (weylTwist w β) h g x =
      ∫ u, sphericalIntertwiningKernel v w β (simpleStepArgument v w h ha g x) u ∂ν
      from (hiβ x).2.symm, hr]
    apply integral_congr_ae
    apply ae_of_all
    intro u
    change ‖f (e (x,u))‖ =
      (sphericalIntertwiningKernel v w β (simpleStepArgument v w h ha g x) u).re
    rw [hstep]
    change ‖(normalizedSphericalVector v α).valueAt v α _‖ =
        ((normalizedSphericalVector v β).valueAt v β _).re
    rw [show β = absoluteParameters α by rfl, normalizedSphericalVector_absoluteParameters]
    rfl
  have hf : Integrable (f ∘ e) (μ.prod ν) := by
    have hm : AEStronglyMeasurable (f ∘ e) (μ.prod ν) :=
      ((sphericalIntertwiningKernel_continuous v (s*w) α g).comp e.continuous_toFun).aestronglyMeasurable
    refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ fun x => ?_,?_⟩
    · change Integrable (fun u => f (e (x,u))) ν
      simp_rw [hstep]
      exact (hi x).1
    · change Integrable (fun x => ∫ u, ‖f (e (x,u))‖ ∂ν) μ
      simp_rw [hn]
      exact (hsβ.1.const_mul (D β)).re
  have hmap : Measure.map e (μ.prod ν) = inversionUnipotentHaar v (s*w) :=
    (inversionSimpleSplit_measurePreserving v h w ha).map_eq
  have hme : MeasurableEmbedding (fun p => e p) := e.toMeasurableEquiv.measurableEmbedding
  refine ⟨?_,?_⟩
  · rw [← hmap]
    exact hme.integrable_map_iff.mpr hf
  · change (∫ u, f u ∂inversionUnipotentHaar v (s*w)) = _
    rw [← hmap]
    have hmapi : (∫ u, f u ∂Measure.map e (μ.prod ν)) =
        ∫ p, (f ∘ e) p ∂μ.prod ν := hme.integral_map f
    rw [hmapi, integral_prod _ hf]
    have hn' (x : Fv) :
        (∫ u, (f ∘ e) (x,u) ∂ν) =
          D α * simpleIntertwiningKernel v (weylTwist w α) h g x := by
      change (∫ u, f (e (x,u)) ∂ν) = _
      simp_rw [hstep]
      exact (hi x).2
    simp only [hn']
    rw [integral_const_mul, hs.2, factor_product_step v w h ha α, weylTwist_mul]
    change D α * (_ * _) = (D α * _) * _
    rw [mul_assoc]

/-- The complete genuine spherical Gindikin–Karpelevich integral, for every finite
place, rank and Weyl permutation in the convergence chamber. -/
theorem gindikinKarpelevich (w : Equiv.Perm (Fin n)) (α : Fin n → ℂˣ) :
    GindikinKarpelevichStatement v w α := by
  obtain ⟨W⟩ := reducedSimpleWord_exists w
  induction W generalizing α with
  | one => exact gindikinKarpelevich_one v α
  | @step w i j h ha P ih => exact gindikinKarpelevich_step v w h ha ih α

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining
