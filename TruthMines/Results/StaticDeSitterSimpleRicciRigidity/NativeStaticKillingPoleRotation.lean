/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticKillingFlowVariation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module

/-! # Actual flow differential at a smooth critical pole

At a zero of an actual vector field, the genuine spatial variation of
the complete flow is the linearized ordinary differential equation on
the fixed tangent fibre. When the derivative is a multiple of a complex
structure, this yields the rotation law without assuming a circle action.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Jacobi
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Core.Geometry.Lorentzian.ManifoldFlow
open TruthMines.Results.StaticDeSitterSimpleRicciRigidity.ParallelFlow

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.BoundaryKillingFlow

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace E N]
  [T2Space N] [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₀ N

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space N] [IsManifold 𝓘(ℝ,E) ∞ N] in
/-- A zero of the genuine vector field is fixed for every time, by
native uniqueness of integral curves (the constant curve exists globally). -/
theorem maximalFlow_fixed_of_zero (X : Fld) (F : NativeMaximalFlow X)
    (p : N) (hp : X p = 0) (t : ℝ) : F.flow t p = p := by
  have hcurve : IsMIntegralCurveOn (fun _ : ℝ => p) X univ := by
    intro r hr
    change HasMFDerivWithinAt 𝓘(ℝ,ℝ) I₀ (fun _ : ℝ => p) univ r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X p))
    simpa [hp] using (hasMFDerivWithinAt_const (I := 𝓘(ℝ,ℝ)) (I' := I₀)
      p (univ : Set ℝ) r)
  exact (F.maximal (p := p) (J := univ) (γ := fun _ : ℝ => p)
    isOpen_univ ordConnected_univ (mem_univ 0) rfl hcurve).2 (mem_univ t)

omit [T2Space N] in
/-- The genuine spatial differential of the actual flow at a fixed
point solves the linear covariant equation on that fixed tangent space. -/
theorem fixedFlow_differential_rate
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : N → Type _))
    (htor : D.torsion = 0) (X : Fld)
    (hX : ContMDiff I₀ (I₀).tangent ∞ (T% X))
    (F : NativeMaximalFlow X) (hdom : F.domain = univ)
    (p : N) (hp : X p = 0) (v : E) (t : ℝ) :
    HasDerivAt (fun r => (mfderiv I₀ I₀ (F.flow r) p v : E))
      ((D X p) (mfderiv I₀ I₀ (F.flow t) p v)) t := by
  obtain ⟨U,α,hU,hα,hODE,hcenter,hvar⟩ := flow_variation X F p v
  have hadm (r : ℝ) : (r,p) ∈ F.domain := by rw [hdom]; exact mem_univ _
  have hconst : centerCurve α = fun _ : ℝ => p :=
    hcenter.trans (funext fun r => maximalFlow_fixed_of_zero X F p hp r)
  let w : ℝ → E := fun r => variationField (E:=E) α r
  have hw : w = fun r => (mfderiv I₀ I₀ (F.flow r) p v : E) :=
    funext fun r => (hvar r (hadm r)).2
  have hαt := (hα (t,0) (hvar t (hadm t)).1).contMDiffAt
    (hU.mem_nhds (hvar t (hadm t)).1)
  have hW := variationField_smoothAt α t hαt
  have hrate := variation_covariant D htor X hX hU α hα hODE t (hvar t (hadm t)).1
  rw [hconst] at hW hrate
  change SmoothAt (fun _ : ℝ => p) w t at hW
  change alongRate D (fun _ : ℝ => p) w t = D X p (w t) at hrate
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ N := IsManifold.chart_mem_maximalAtlas _
  have hpc : p ∈ c.source := mem_chart_source _ _
  let L : E →L[ℝ] E := mvfderiv I₀ c p
  have hL : L.IsInvertible := AtlasConnection.mvfderiv_chart_isInvertible c hc hpc
  have hγ : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ (fun _ : ℝ => p) t := contMDiffAt_const
  have hsm := chartField_smoothAt c hc hpc hW
  have he := alongRate_chart D c hc hpc hγ hW
  change L (alongRate D (fun _ : ℝ => p) w t) =
    deriv (chartField c (fun _ : ℝ => p) w) t +
      AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D p
        (chartField c (fun _ : ℝ => p) w t) (chartVelocity c (fun _ : ℝ => p) t) at he
  rw [hrate] at he
  have hz : chartVelocity c (fun _ : ℝ => p) t = 0 := by
    simp [chartVelocity,curveVelocity,mfderiv_const]
  rw [hz,map_zero,add_zero] at he
  change L (D X p (w t)) = deriv (fun r => L (w r)) t at he
  have hd : HasDerivAt (fun r => L (w r)) (L (D X p (w t))) t := by
    change ContDiffAt ℝ ∞ (fun r => L (w r)) t at hsm
    rw [he]
    exact (hsm.differentiableAt (by simp)).hasDerivAt
  have hh := L.inverse.hasFDerivAt.comp_hasDerivAt t hd
  change HasDerivAt (fun r => L.inverse (L (w r))) (L.inverse (L (D X p (w t)))) t at hh
  have heq : (fun r => L.inverse (L (w r))) = w :=
    funext fun r => hL.inverse_apply_self (w r)
  rw [heq,hL.inverse_apply_self,hw] at hh
  exact hh

omit [T2Space N] in
/-- The exact rotation law at any genuine zero. No global circle
action is assumed; the differential is of the actual maximal flow. -/
theorem fixedFlow_differential_rotation
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : N → Type _))
    (htor : D.torsion = 0) (X : Fld)
    (hX : ContMDiff I₀ (I₀).tangent ∞ (T% X))
    (F : NativeMaximalFlow X) (hdom : F.domain = univ)
    (p : N) (hp : X p = 0) (J : E →L[ℝ] E)
    (hJ : ∀ v : E, J (J v) = -v) (a : ℝ)
    (ha : ∀ v : E, D X p v = a • J v)
    (v : E) (t : ℝ) :
    (mfderiv I₀ I₀ (F.flow t) p v : E) =
      Real.cos (a*t) • (v : E) + Real.sin (a*t) • J (v : E) := by
  let W : ℝ → E := fun r => mfderiv I₀ I₀ (F.flow r) p v
  have hW (r : ℝ) : HasDerivAt W (a • J (W r)) r := by
    have h := fixedFlow_differential_rate D htor X hX F hdom p hp v r
    change HasDerivAt W (D X p (W r)) r at h
    rwa [ha] at h
  have hW0 : W 0 = v := by
    change mfderiv I₀ I₀ (F.flow 0) p v = v
    rw [show F.flow 0 = id from funext F.initial,mfderiv_id]
    rfl
  let G : ℝ → E := fun r => Real.cos (a*r) • W r - Real.sin (a*r) • J (W r)
  have hG (r : ℝ) : HasDerivAt G 0 r := by
    have hlin : HasDerivAt (fun s : ℝ => a*s) a r := by
      simpa only [mul_one,id_eq] using (hasDerivAt_id r).const_mul a
    have hc := (Real.hasDerivAt_cos (a*r)).comp r hlin
    have hs := (Real.hasDerivAt_sin (a*r)).comp r hlin
    change HasDerivAt (fun s : ℝ => Real.cos (a*s)) (-Real.sin (a*r)*a) r at hc
    change HasDerivAt (fun s : ℝ => Real.sin (a*s)) (Real.cos (a*r)*a) r at hs
    have hJW := J.hasFDerivAt.comp_hasDerivAt r (hW r)
    change HasDerivAt (fun s => J (W s)) (J (a • J (W r))) r at hJW
    rw [map_smul,hJ] at hJW
    have h := (hc.smul (hW r)).sub (hs.smul hJW)
    change HasDerivAt G _ r at h
    convert h using 1
    simp only [smul_smul, smul_neg]
    module
  have hconst := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun r _ => (hG r).differentiableAt.differentiableWithinAt)
    (fun r _ => (hG r).deriv) (mem_univ t) (mem_univ (0:ℝ))
  have hG0 : G 0 = v := by simp [G,hW0]
  rw [hG0] at hconst
  have hrecover : Real.cos (a*t) • G t + Real.sin (a*t) • J (G t) = W t := by
    calc
      _ = (Real.cos (a*t)^2 + Real.sin (a*t)^2) • W t := by
        simp only [G,map_sub,map_smul,hJ,smul_sub,smul_smul,smul_neg,pow_two]
        module
      _ = W t := by rw [add_comm,Real.sin_sq_add_cos_sq,one_smul]
  rw [hconst] at hrecover
  exact hrecover.symm

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.BoundaryKillingFlow
