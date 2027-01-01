module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.JetCoordinateAction
public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.LocalGaugeTransformation
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Module

/-! # Actual local realization of the formal second jets

Every invertible coordinate two-jet is the jet of a smooth local
change of coordinates. Every identity-valued gauge two-jet with
coefficients in a real complete normed algebra is the logarithmic
two-jet of an actual smooth local invertible-valued map.
Both realizations are the quadratic Taylor polynomial.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

open Filter Topology
open scoped ContDiff
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def quadraticTaylor (c : F) (L : E →L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] F)
    (y : E) : F := c + L y + (1/2 : ℝ) • B y y

private theorem quadraticTaylor_contDiff (c : F) (L : E →L[ℝ] F)
    (B : E →L[ℝ] E →L[ℝ] F) : ContDiff ℝ 2 (quadraticTaylor c L B) := by
  unfold quadraticTaylor
  fun_prop

private theorem quadraticTaylor_hasFDerivAt (c : F) (L : E →L[ℝ] F)
    (B : E →L[ℝ] E →L[ℝ] F) (hB : ∀ x y, B x y = B y x) (x : E) :
    HasFDerivAt (quadraticTaylor c L B) (L + B x) x := by
  have h : HasFDerivAt (fun y => B y y) (B x + B.flip x) x := by
    simpa using B.hasFDerivAt.clm_apply (hasFDerivAt_id x)
  have h' := ((hasFDerivAt_const c x).add L.hasFDerivAt).add (h.const_smul (1/2 : ℝ))
  have hd : L + B x = 0 + L + (1/2 : ℝ) • (B x + B.flip x) := by
    ext v
    change L v + B x v = 0 + L v + (1/2 : ℝ) • (B x v + B v x)
    rw [hB v x]
    module
  rw [hd]
  exact h'

private theorem quadraticTaylor_hessian (c : F) (L : E →L[ℝ] F)
    (B : E →L[ℝ] E →L[ℝ] F) (hB : ∀ x y, B x y = B y x) (x v w : E) :
    fderiv ℝ (fderiv ℝ (quadraticTaylor c L B)) x v w = B v w := by
  have he : fderiv ℝ (quadraticTaylor c L B) = fun y => L + B y :=
    funext fun y => (quadraticTaylor_hasFDerivAt c L B hB y).fderiv
  rw [he]
  have hd : HasFDerivAt (fun y => L + B y) (0+B) x :=
    (hasFDerivAt_const L x).add B.hasFDerivAt
  rw [hd.fderiv]
  simp

private def continuousBilinear [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] F) : E →L[ℝ] E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

@[simp] private theorem continuousBilinear_apply [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] F) (v w : E) : continuousBilinear B v w = B v w := rfl

/-- Every formal invertible coordinate two-jet is realized by a C²
local diffeomorphism with exactly its prescribed first derivative
and Hessian, and a C² local inverse. -/
theorem CoordinateSecondJet.exists_localRealization [FiniteDimensional ℝ E]
    (q : CoordinateSecondJet E) :
    ∃ f k : E → E, f 0 = 0 ∧ ContDiffAt ℝ 2 f 0 ∧ ContDiffAt ℝ 2 k 0 ∧
      (∀ᶠ x in 𝓝 (0 : E), k (f x) = x) ∧
      (∀ᶠ y in 𝓝 (0 : E), f (k y) = y) ∧
      (∀ v, fderiv ℝ f 0 v = q.linear v) ∧
      (∀ v w, fderiv ℝ (fderiv ℝ f) 0 v w = q.hessian v w) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L := q.linear.toContinuousLinearEquiv.toContinuousLinearMap
  let B := continuousBilinear q.hessian
  let f := quadraticTaylor 0 L B
  have hB (v w : E) : B v w = B w v := q.symmetric v w
  have hf₀ : f 0 = 0 := by simp [f,quadraticTaylor]
  have hf : ContDiffAt ℝ 2 f 0 := (quadraticTaylor_contDiff 0 L B).contDiffAt
  have hD : HasFDerivAt f L 0 := by
    simpa [f] using quadraticTaylor_hasFDerivAt 0 L B hB 0
  let k := hf.localInverse (f':=q.linear.toContinuousLinearEquiv) hD (by norm_num)
  have hs := hf.hasStrictFDerivAt' (f':=q.linear.toContinuousLinearEquiv) hD (by norm_num)
  refine ⟨f,k,hf₀,hf,?_,hs.eventually_left_inverse,?_,?_,?_⟩
  · rw [← hf₀]
    exact hf.to_localInverse hD (by norm_num)
  · rw [← hf₀]
    exact hs.eventually_right_inverse
  · intro v
    rw [hD.fderiv]
    rfl
  · intro v w
    exact quadraticTaylor_hessian 0 L B hB 0 v w

variable {I A : Type*} [Fintype I] [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Every abstract logarithmic identity-gauge two-jet is realized by
a genuine C² map into the open group of units near zero, with smooth
inverse. In particular the matrix unit-group specialization has no
missing formal jets. -/
theorem IdentityGaugeSecondJet.exists_localRealization (u : IdentityGaugeSecondJet I A) :
    ∃ g h : (I → ℝ) → A, ∃ hg : ContDiffAt ℝ 2 g 0,
      g 0 = 1 ∧ ContDiffAt ℝ 2 h 0 ∧
      ((fun y => g y * h y) =ᶠ[𝓝 0] (fun _ => (1 : A))) ∧
      ((fun y => h y * g y) =ᶠ[𝓝 0] (fun _ => (1 : A))) ∧
      localIdentityGaugeJet (Pi.basisFun ℝ I) g 0 hg = u := by
  let raw (i j : I) := u.second i j + (1/2 : ℝ) •
    (u.first i * u.first j + u.first j * u.first i)
  let L := LinearMap.toContinuousLinearMap (jetLinearCoefficient u.first)
  let B := continuousBilinear (jetBilinearCoefficient raw)
  have hr (i j : I) : raw i j = raw j i := by
    dsimp [raw]
    rw [u.symmetric i j,add_comm (u.first i * u.first j)]
  have hB (v w : I → ℝ) : B v w = B w v :=
    jetBilinearCoefficient_symmetric raw hr v w
  let g := quadraticTaylor 1 L B
  let h := Ring.inverse ∘ g
  have hg : ContDiffAt ℝ 2 g 0 := (quadraticTaylor_contDiff 1 L B).contDiffAt
  have hg₀ : g 0 = 1 := by simp [g,quadraticTaylor]
  have hu : ∀ᶠ y in 𝓝 (0 : I → ℝ), IsUnit (g y) := by
    have hc : ∀ᶠ a in 𝓝 (g 0), IsUnit a := by
      rw [hg₀]
      exact Units.isOpen.mem_nhds isUnit_one
    exact hg.continuousAt.eventually hc
  have hD : HasFDerivAt g L 0 := by
    simpa [g] using quadraticTaylor_hasFDerivAt 1 L B hB 0
  have hL (i : I) : L (Pi.basisFun ℝ I i) = u.first i :=
    Module.Basis.constr_basis _ _ _ _
  have hH (i j : I) : B (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j) = raw i j := by
    change jetBilinearCoefficient raw (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j) = raw i j
    unfold jetBilinearCoefficient jetLinearCoefficient
    rw [Module.Basis.constr_basis,Module.Basis.constr_basis]
  refine ⟨g,h,hg,hg₀,?_,?_,?_,?_⟩
  · apply ContDiffAt.comp 0 _ hg
    rw [hg₀]
    exact contDiffAt_ringInverse ℝ (1 : Aˣ)
  · filter_upwards [hu] with y hy
    exact Ring.mul_inverse_cancel _ hy
  · filter_upwards [hu] with y hy
    exact Ring.inverse_mul_cancel _ hy
  · apply IdentityGaugeSecondJet.ext
    · funext i
      change fderiv ℝ g 0 (Pi.basisFun ℝ I i) = u.first i
      rw [hD.fderiv,hL]
    · funext i j
      change fderiv ℝ (fderiv ℝ g) 0 (Pi.basisFun ℝ I i) (Pi.basisFun ℝ I j) -
        (1/2 : ℝ) • (fderiv ℝ g 0 (Pi.basisFun ℝ I i) * fderiv ℝ g 0 (Pi.basisFun ℝ I j) +
          fderiv ℝ g 0 (Pi.basisFun ℝ I j) * fderiv ℝ g 0 (Pi.basisFun ℝ I i)) = u.second i j
      rw [quadraticTaylor_hessian 1 L B hB,hD.fderiv,hL,hL,hH]
      exact add_sub_cancel_right _ _

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials
