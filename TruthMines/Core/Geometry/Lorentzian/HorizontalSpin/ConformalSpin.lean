/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.HorizontalSpin.DiracLichnerowicz
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-! # Conformal covariance of the ordinary spatial Dirac operator

The two real tangent connections are Levi-Civita for their actual
metrics. The spin trivializations are identified in their positively
rescaled orthonormal frames. In dimension three this gives the precise
weights -1 and -2 of the conformal Dirac law. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set
open scoped Manifold ContDiff Topology BigOperators RealInnerProductSpace
namespace TruthMines.Core.Geometry.Lorentzian.HorizontalSpin
open scoped TruthMines.Core.Geometry.Lorentzian.HorizontalSpin

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "SmoothSpin" f => ContMDiff I₀ 𝓘(ℝ,Spinor) ∞ f
local notation "SmoothReal" f => ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f
namespace FramedGeometry
variable (A B : FramedGeometry E M) (u : M → ℝ) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u)

variable (hm : ∀ p v w, B.g.form p v w = Real.exp (2*u p) * A.g.form p v w)
include hu hm

private theorem conformal_metricRate (X Y Z : Field)
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (p : M) :
    B.g.metricRate X Y Z p = Real.exp (2*u p) *
      (A.g.metricRate X Y Z p + 2 * dir X u p * A.g.form p (Y p) (Z p)) := by
  have hf : B.g.pairField Y Z = fun q => Real.exp (2*u q) * A.g.pairField Y Z q := by
    funext q
    exact hm q (Y q) (Z q)
  change dir X (B.g.pairField Y Z) p = _
  rw [hf]
  have h2 : SmoothReal (fun q => 2*u q) := by
    change SmoothReal ((fun _ : M => (2:ℝ)) * u)
    exact contMDiff_const.mul hu
  have h : SmoothReal (fun q => Real.exp (2*u q)) := Real.contDiff_exp.contMDiff.comp h2
  rw [show (fun q => Real.exp (2*u q) * A.g.pairField Y Z q) =
    (fun q => Real.exp (2*u q) • A.g.pairField Y Z q) by rfl,
    dir_smul X _ _ h (A.pairField_smooth Y Z hY hZ),dir_exp X _ h2 p]
  have he : (fun q => 2 * u q) = fun q => (2:ℝ) • u q := rfl
  rw [he,dir_smul X _ _ contMDiff_const hu,dir_const]
  have hRate : dir X (A.g.pairField Y Z) p = A.g.metricRate X Y Z p := rfl
  rw [hRate]
  simp only [smul_eq_mul,zero_mul,add_zero,PseudoRiemannianMetric.pairField]
  ring

/-- The difference of the two genuine Levi-Civita connections, derived
from Koszul's identity for each metric. -/
theorem conformal_covariant_pair (X Y Z : Field)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (p : M) :
    A.g.form p (B.cov Y p (X p)) (Z p) =
      A.g.form p (A.cov Y p (X p)) (Z p) +
      dir X u p * A.g.form p (Y p) (Z p) +
      dir Y u p * A.g.form p (X p) (Z p) -
      dir Z u p * A.g.form p (X p) (Y p) := by
  have dx := (hX p).mdifferentiableAt (by simp)
  have dy := (hY p).mdifferentiableAt (by simp)
  have dz := (hZ p).mdifferentiableAt (by simp)
  have hA := A.g.koszul A.cov A.compatible A.torsionFree p X Y Z dx dy dz
  have hB := B.g.koszul B.cov B.compatible B.torsionFree p X Y Z dx dy dz
  rw [A.conformal_metricRate B u hu hm X Y Z hY hZ,
      A.conformal_metricRate B u hu hm Y Z X hZ hX,
      A.conformal_metricRate B u hu hm Z X Y hX hY] at hB
  simp only [hm] at hB
  rw [A.g.symmetric p (Z p) (X p)] at hB
  have ht : Real.exp (2*u p) ≠ 0 := Real.exp_ne_zero _
  apply mul_left_cancel₀ ht
  linear_combination (1/2:ℝ) * hB - (Real.exp (2*u p) / 2) * hA

variable (hframe : ∀ i p, B.frame i p = Real.exp (-u p) • A.frame i p)
include hframe

private theorem conformal_gamma (X : Field) (hX : CMDiff ∞ (T% X))
    (p : M) (i j : Fin 3) :
    B.gamma p (X p) i j = A.gamma p (X p) i j +
      dir (A.frame j) u p * A.component p (X p) i -
      dir (A.frame i) u p * A.component p (X p) j := by
  let r := fun q => Real.exp (-u q)
  have hne : SmoothReal (fun q => -u q) := by
    change SmoothReal (-u)
    exact hu.neg
  have hr : SmoothReal r := Real.contDiff_exp.contMDiff.comp hne
  have hf : B.frame j = fun q => r q • A.frame j q := funext fun q => hframe j q
  have hneg : dir X (fun q => -u q) p = -dir X u p := by
    change dir X (-u) p = _
    simp [dir,mvfderiv_neg]
  have hd : dir X r p = -r p * dir X u p := by
    rw [show r = fun q => Real.exp (-u q) by rfl,dir_exp X _ hne p,hneg]
    simp
  have hj : MDiffAt (T% (A.frame j)) p := (A.frame_smooth j p).mdifferentiableAt (by simp)
  have hleib := B.cov.isCovariantDerivativeOnUniv.leibniz hj ((hr p).mdifferentiableAt (by simp))
  have hder : B.cov (B.frame j) p (X p) =
      r p • B.cov (A.frame j) p (X p) + dir X r p • A.frame j p := by
    rw [hf]
    have h := congrArg (fun L : TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p => L (X p)) hleib
    change B.cov (fun q => r q • A.frame j q) p (X p) =
      r p • B.cov (A.frame j) p (X p) + dir X r p • A.frame j p at h
    exact h
  have hc := A.conformal_covariant_pair B u hu hm X (A.frame j) (A.frame i)
      hX (A.frame_smooth j) (A.frame_smooth i) p
  unfold gamma component
  rw [hder,hframe i p,hm]
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul]
  rw [hd,hc]
  have hscale : Real.exp (2*u p) * (r p * r p) = 1 := by
    unfold r
    rw [← Real.exp_add,← Real.exp_add]
    simp [show 2*u p + (-u p + -u p) = 0 by ring]
  linear_combination (A.g.form p (A.cov (A.frame j) p (X p)) (A.frame i p) +
      dir (A.frame j) u p * A.g.form p (X p) (A.frame i p) -
      dir (A.frame i) u p * A.g.form p (X p) (A.frame j p)) * hscale

def conformalGradientComponents (p : M) : Triple := fun i => dir (A.frame i) u p

/-- Difference of the actual spin generators under the unitary
identification of the two framed spinor modules. -/
theorem conformal_spinRate (X : Field) (hX : CMDiff ∞ (T% X)) (p : M) :
    B.spinRate X p =
      A.spinRate X p - (1/2 : ℝ) •
        (symbol (A.component p (X p)) * symbol (A.conformalGradientComponents u p) +
          ((dotProduct (A.component p (X p)) (A.conformalGradientComponents u p) : ℝ) : Spinor)) := by
  rw [symbol_mul]
  ext <;> simp [spinRate,spinLift,omega,A.conformal_gamma B u hu hm hframe X hX,
    symbol,cross_apply,dotProduct,Fin.sum_univ_three,conformalGradientComponents] <;> ring

/-- The connection change, with the usual half-Clifford correction. -/
theorem conformal_connection (X : Field) (hX : CMDiff ∞ (T% X))
    (ψ : M → Spinor) (p : M) :
    B.spinAlong X ψ p = A.spinAlong X ψ p -
      (1/2 : ℝ) • ((symbol (A.component p (X p)) * symbol (A.conformalGradientComponents u p) +
          ((dotProduct (A.component p (X p)) (A.conformalGradientComponents u p) : ℝ) : Spinor)) * ψ p) := by
  simp only [spinAlong,A.conformal_spinRate B u hu hm hframe X hX,sub_mul,smul_mul_assoc]
  abel

/-- The conformal covariance of the three-dimensional Dirac operator
under a genuine positive conformal change of metric. -/
theorem conformal_dirac (ψ : M → Spinor) (hψ : SmoothSpin ψ) (p : M) :
    B.dirac (fun q => Real.exp (-u q) • ψ q) p = Real.exp (-2*u p) • A.dirac ψ p := by
  let r := fun q => Real.exp (-u q)
  let θ := A.conformalGradientComponents u p
  have hne : SmoothReal (fun q => -u q) := by
    change SmoothReal (-u)
    exact hu.neg
  have hr : SmoothReal r := Real.contDiff_exp.contMDiff.comp hne
  have hder (i : Fin 3) : dir (A.frame i) r p = - r p * θ i := by
    have hneg : dir (A.frame i) (fun q => -u q) p = -dir (A.frame i) u p := by
      change dir (A.frame i) (-u) p = _
      simp [dir,mvfderiv_neg]
    rw [show r = fun q => Real.exp (-u q) by rfl,dir_exp (A.frame i) _ hne p,hneg]
    simp [θ,conformalGradientComponents]
  have hcomp (i : Fin 3) : A.component p (A.frame i p) = Pi.single i 1 := by
    funext j
    simp [component,frame,A.gram,Pi.single_apply,eq_comm]
  have hd (i : Fin 3) :
      B.spinAlong (B.frame i) (fun q => r q • ψ q) p =
        (r p * r p) •
          (A.spinAlong (A.frame i) ψ p - (θ i) • ψ p -
            (1/2:ℝ) • ((cliff i * symbol θ + (θ i : Spinor)) * ψ p)) := by
    rw [spinAlong_eq,hframe i p,B.spinAt_smul,← spinAlong_eq]
    have he : B.spinAlong (A.frame i) (fun q => r q • ψ q) p =
        r p • B.spinAlong (A.frame i) ψ p + dir (A.frame i) r p • ψ p := by
      rw [spinAlong,dir_smul _ _ _ hr hψ,spinAlong,mul_smul_comm,smul_add]
      abel
    rw [he,hder i,A.conformal_connection B u hu hm hframe (A.frame i) (A.frame_smooth i),hcomp i]
    have hdot : dotProduct (Pi.single i 1) θ = θ i := by fin_cases i <;> simp [dotProduct,Fin.sum_univ_three,Pi.single_apply]
    rw [hdot,← cliff]
    simp only [smul_sub,smul_add,smul_smul,neg_mul,neg_smul]
    module
  change B.dirac (fun q => r q • ψ q) p = _
  unfold dirac
  simp only [hd,mul_smul_comm,← Finset.smul_sum]
  have hs : r p*r p = Real.exp (-2*u p) := by
    unfold r
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hs]
  congr 1
  ext <;> simp [Fin.sum_univ_three,cliff_eq,symbol,θ] <;> ring

end FramedGeometry
end TruthMines.Core.Geometry.Lorentzian.HorizontalSpin
end
