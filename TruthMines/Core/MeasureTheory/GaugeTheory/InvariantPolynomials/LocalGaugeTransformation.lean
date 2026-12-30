module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.GaugeJetKernel
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Module

/-! # The connection transformation derived from a local gauge map

For a real normed associative algebra (in particular the matrix
algebra with a submultiplicative norm), let g be an actual C²
invertible-valued gauge near a point and h its local inverse. The
connection expression is g A g⁻¹ - dg g⁻¹. Differentiating it at the
point where g = 1 yields precisely the inhomogeneous logarithmic
two-jet action. The genuine second derivative and the derivative
of the inverse supply the half-bracket term; no prescribed
curvature transformation is assumed.

This is the local-trivialization calculation underlying
Kolár--Michor--Slovák, *Natural Operations in Differential Geometry*,
§52.1--52.2.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

open Filter Topology
open scoped ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

/-- Actual first Taylor jet of connection coefficients in chosen
coordinate directions. -/
def localConnectionFirstJet (directions : I → E) (a : I → E → A) (x : E) :
    ConnectionFirstJet I A where
  A j := a j x
  D i j := fderiv ℝ (a j) x (directions i)

/-- Genuine gauge transformation of connection coefficients in a
local trivialization. The inverse-valued function is explicit so
that this applies to gauges defined on any neighborhood. -/
def localGaugeTransform (directions : I → E) (g h : E → A) (a : I → E → A)
    (j : I) (y : E) : A :=
  g y * a j y * h y - (fderiv ℝ g y (directions j)) * h y

/-- The logarithmic Taylor coefficients at a point of a C² gauge
normalized by g(x) = 1. The expression is defined for any C² map,
but identifies the logarithmic identity-valued jet only under this
normalization, as imposed by the transformation and product theorems.
The second coefficient subtracts the symmetrized quadratic first
derivative product from the actual second derivative. -/
def localIdentityGaugeJet (directions : I → E) (g : E → A) (x : E)
    (hg : ContDiffAt ℝ 2 g x) : IdentityGaugeSecondJet I A where
  first i := fderiv ℝ g x (directions i)
  second i j := fderiv ℝ (fderiv ℝ g) x (directions i) (directions j) -
    (1/2 : ℝ) • (fderiv ℝ g x (directions i) * fderiv ℝ g x (directions j) +
      fderiv ℝ g x (directions j) * fderiv ℝ g x (directions i))
  symmetric i j := by
    have hs := hg.isSymmSndFDerivAt (by simp)
    rw [hs (directions i) (directions j), add_comm]

private theorem derivative_product_apply (f g : E → A) (x v : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f y * g y) x v =
      f x * fderiv ℝ g x v + fderiv ℝ f x v * g x := by
  rw [fderiv_fun_mul' hf hg]
  rfl

private theorem derivative_directional_apply (g : E → A) (x v w : E)
    (hg : DifferentiableAt ℝ (fderiv ℝ g) x) :
    fderiv ℝ (fun y => fderiv ℝ g y w) x v =
      fderiv ℝ (fderiv ℝ g) x v w := by
  rw [fderiv_clm_apply hg (differentiableAt_const w)]
  simp

private theorem second_product_apply (g h : E → A) (x v w : E)
    (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x)
    (hg₀ : g x = 1) (hh₀ : h x = 1) :
    fderiv ℝ (fderiv ℝ (fun y => g y * h y)) x v w =
      fderiv ℝ (fderiv ℝ g) x v w + fderiv ℝ (fderiv ℝ h) x v w +
        fderiv ℝ g x v * fderiv ℝ h x w + fderiv ℝ g x w * fderiv ℝ h x v := by
  have hg' : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hh' : DifferentiableAt ℝ h x := hh.differentiableAt (by norm_num)
  have hg'' : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hh'' : DifferentiableAt ℝ (fderiv ℝ h) x :=
    (hh.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hgh'' : DifferentiableAt ℝ (fderiv ℝ (fun y => g y * h y)) x :=
    ((hg.mul hh).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have he : (fun y => fderiv ℝ (fun z => g z * h z) y w) =ᶠ[𝓝 x]
      (fun y => g y * fderiv ℝ h y w + fderiv ℝ g y w * h y) := by
    filter_upwards [hg.eventually (by norm_num),hh.eventually (by norm_num)] with y hg_y hh_y
    exact derivative_product_apply _ _ _ _ (hg_y.differentiableAt (by norm_num))
      (hh_y.differentiableAt (by norm_num))
  have hd := congrArg (fun F : E →L[ℝ] A => F v) (he.fderiv_eq (𝕜:=ℝ))
  have hgw : DifferentiableAt ℝ (fun y => fderiv ℝ g y w) x :=
    hg''.clm_apply (differentiableAt_const w)
  have hhw : DifferentiableAt ℝ (fun y => fderiv ℝ h y w) x :=
    hh''.clm_apply (differentiableAt_const w)
  have h₁ : DifferentiableAt ℝ (fun y => g y * fderiv ℝ h y w) x := hg'.mul hhw
  have h₂ : DifferentiableAt ℝ (fun y => fderiv ℝ g y w * h y) x := hgw.mul hh'
  rw [derivative_directional_apply _ _ _ _ hgh'',fderiv_fun_add h₁ h₂] at hd
  change _ = fderiv ℝ (fun y => g y * fderiv ℝ h y w) x v +
    fderiv ℝ (fun y => fderiv ℝ g y w * h y) x v at hd
  rw [derivative_product_apply g (fun y => fderiv ℝ h y w) x v hg' hhw,
    derivative_product_apply (fun y => fderiv ℝ g y w) h x v hgw hh',
    derivative_directional_apply _ _ _ _ hh'',
    derivative_directional_apply _ _ _ _ hg'',hg₀,hh₀,one_mul,mul_one] at hd
  rw [hd]
  abel

/-- Multiplication of actual C² identity-valued local gauge maps
induces exactly the BCH product on their logarithmic two-jets. -/
theorem localIdentityGaugeJet_product (directions : I → E) (g h : E → A) (x : E)
    (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x)
    (hg₀ : g x = 1) (hh₀ : h x = 1) :
    localIdentityGaugeJet directions (fun y => g y * h y) x (hg.mul hh) =
      localIdentityGaugeJet directions g x hg * localIdentityGaugeJet directions h x hh := by
  have hg' : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hh' : DifferentiableAt ℝ h x := hh.differentiableAt (by norm_num)
  have hfirst (v : E) : fderiv ℝ (fun y => g y * h y) x v =
      fderiv ℝ h x v + fderiv ℝ g x v := by
    rw [derivative_product_apply _ _ _ _ hg' hh',hg₀,hh₀,one_mul,mul_one]
  apply IdentityGaugeSecondJet.ext
  · funext i
    exact hfirst _
  · funext i j
    simp only [IdentityGaugeSecondJet.mul_second,localIdentityGaugeJet,hfirst,
      second_product_apply _ _ _ _ _ hg hh hg₀ hh₀,
      LieRing.of_associative_ring_bracket,add_mul,mul_add,smul_add,smul_sub]
    module

/-- The inverse derivative is forced by differentiating the actual
local product g·h = 1. -/
theorem localGaugeInverse_derivative (g h : E → A) (x v : E)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x)
    (hg₀ : g x = 1)
    (hinv : (fun y => g y * h y) =ᶠ[𝓝 x] (fun _ => (1 : A))) :
    fderiv ℝ h x v = - fderiv ℝ g x v := by
  have h₀ : h x = 1 := by simpa [hg₀] using hinv.eq_of_nhds
  have hd := congrArg (fun F : E →L[ℝ] A => F v) (hinv.fderiv_eq (𝕜:=ℝ))
  have hconst : fderiv ℝ (fun _ : E => (1 : A)) x = 0 := by simp
  rw [hconst] at hd
  change fderiv ℝ (fun y => g y * h y) x v = 0 at hd
  rw [derivative_product_apply _ _ _ _ hg hh, hg₀, h₀, one_mul, mul_one] at hd
  exact eq_neg_of_add_eq_zero_left hd

/-- Differentiating an actual smooth connection transformation yields
the formal identity-valued second-jet action. In particular the
bracket correction is a derived product rule, not a formula imposed
on gauge-invariant maps. -/
theorem localConnectionFirstJet_gaugeTransform
    (directions : I → E) (g h : E → A) (a : I → E → A) (x : E)
    (hg : ContDiffAt ℝ 2 g x) (hh : DifferentiableAt ℝ h x)
    (ha : ∀ j, DifferentiableAt ℝ (a j) x)
    (hg₀ : g x = 1)
    (hinv : (fun y => g y * h y) =ᶠ[𝓝 x] (fun _ => (1 : A))) :
    localConnectionFirstJet directions (localGaugeTransform directions g h a) x =
      gaugeFirstJetAct (localIdentityGaugeJet directions g x hg)
        (localConnectionFirstJet directions a x) := by
  have hg' : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hg'' : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have h₀ : h x = 1 := by simpa [hg₀] using hinv.eq_of_nhds
  have hd (i : I) : fderiv ℝ h x (directions i) = - fderiv ℝ g x (directions i) :=
    localGaugeInverse_derivative g h x _ hg' hh hg₀ hinv
  apply ConnectionFirstJet.ext
  · funext j
    simp [localConnectionFirstJet,localGaugeTransform,localIdentityGaugeJet,gaugeFirstJetAct,hg₀,h₀]
  · funext i j
    have hpart : DifferentiableAt ℝ (fun y => fderiv ℝ g y (directions j)) x :=
      hg''.clm_apply (differentiableAt_const (directions j))
    change fderiv ℝ (fun y => g y * a j y * h y -
        (fderiv ℝ g y (directions j)) * h y) x (directions i) = _
    have hprod : DifferentiableAt ℝ (fun y => g y * a j y * h y) x :=
      (hg'.mul (ha j)).mul hh
    have hlog : DifferentiableAt ℝ (fun y => (fderiv ℝ g y (directions j)) * h y) x :=
      hpart.mul hh
    rw [fderiv_fun_sub hprod hlog]
    change fderiv ℝ (fun y => g y * a j y * h y) x (directions i) -
      fderiv ℝ (fun y => (fderiv ℝ g y (directions j)) * h y) x (directions i) = _
    rw [derivative_product_apply (fun y => g y * a j y) h x _ (hg'.mul (ha j)) hh,
      derivative_product_apply g (a j) x _ hg' (ha j),
      derivative_product_apply (fun y => fderiv ℝ g y (directions j)) h x _ hpart hh,
      derivative_directional_apply _ _ _ _ hg'', hd i,hg₀,h₀]
    simp only [localConnectionFirstJet,gaugeFirstJetAct,localIdentityGaugeJet,
      LieRing.of_associative_ring_bracket,one_mul,mul_one,mul_neg,smul_add,smul_sub]
    module

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials
