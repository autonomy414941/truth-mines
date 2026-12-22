module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing

/-!
# Local Chern curvature and its gauge law

The coefficients are the genuine real Fréchet derivatives in complex
coordinates, projected to type (1,0). The local Maurer--Cartan identity
and the affine gauge law are stated for the usual matrix algebra (and
hold over any complex normed algebra).
-/

@[expose] public section

namespace TruthMines.Core.Geometry.Hodge

open Filter
open scoped Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

/-- The (1,0) differential of a real-smooth complex-valued function,
expressed without changing the real tangent space. -/
def partialFDeriv (f : E → F) (x u : E) : F :=
  (1 / 2 : ℂ) • (fderiv ℝ f x u - Complex.I • fderiv ℝ f x (Complex.I • u))

omit [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F] in
private theorem partialFDeriv_map_I (f : E → F) (x u : E) :
    partialFDeriv f x (Complex.I • u) = Complex.I • partialFDeriv f x u := by
  have h : Complex.I • (Complex.I • u) = -u := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  unfold partialFDeriv
  rw [h, map_neg, smul_neg, sub_neg_eq_add, smul_comm Complex.I (1 / 2 : ℂ),
    smul_sub, smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
  ac_rfl

theorem partialFDeriv_of_complexDifferentiable {f : E → F} {x : E} (hf : DifferentiableAt ℂ f x) (u : E) :
    partialFDeriv f x u = fderiv ℝ f x u := by
  have h : fderiv ℝ f x (Complex.I • u) = Complex.I • fderiv ℝ f x u := by
    rw [hf.fderiv_restrictScalars (𝕜 := ℝ)]
    exact (fderiv ℂ f x).map_smul Complex.I u
  rw [partialFDeriv, h, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  norm_num

omit [IsScalarTower ℝ ℂ E] in
private theorem partialFDeriv_mul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {f g : E → A} {x u : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialFDeriv (fun y => f y * g y) x u =
      partialFDeriv f x u * g x + f x * partialFDeriv g x u := by
  have h (v : E) : fderiv ℝ (fun y => f y * g y) x v =
      f x * fderiv ℝ g x v + fderiv ℝ f x v * g x := by
    rw [fderiv_fun_mul' hf hg]
    rfl
  simp only [partialFDeriv, h, smul_add, smul_sub, mul_sub, sub_mul,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  abel

theorem partialFDeriv_conj_of_complexDifferentiable {f : E → ℂ} {x : E} (hf : DifferentiableAt ℂ f x) (u : E) :
    partialFDeriv (fun y => starRingEnd ℂ (f y)) x u = 0 := by
  have d (v : E) : fderiv ℝ (fun y => starRingEnd ℂ (f y)) x v =
      starRingEnd ℂ (fderiv ℝ f x v) := by
    have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := f x)).comp x
      (hf.restrictScalars ℝ).hasFDerivAt
    exact congrArg (fun L : E →L[ℝ] ℂ => L v) h.fderiv
  have h : fderiv ℝ f x (Complex.I • u) = Complex.I • fderiv ℝ f x u := by
    rw [hf.fderiv_restrictScalars (𝕜 := ℝ)]
    exact (fderiv ℂ f x).map_smul Complex.I u
  simp only [partialFDeriv, d, h, smul_eq_mul, map_mul, Complex.conj_I]
  rw [← mul_assoc Complex.I, mul_neg, Complex.I_mul_I, neg_neg, one_mul, sub_self, mul_zero]

omit [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F] in
/-- Flat holomorphic directional differentiation inherits Hessian symmetry
from the existing real Fréchet derivative. -/
private theorem partialFDeriv_symmetric [SMulCommClass ℝ ℂ F] (f : E → F) {x u v : E}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x)
    (hs : ∀ u v, fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u) :
    partialFDeriv (fun y => partialFDeriv f y v) x u =
      partialFDeriv (fun y => partialFDeriv f y u) x v := by
  let L (v : E) : (E →L[ℝ] F) →L[ℝ] F :=
    (1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ F v -
      Complex.I • ContinuousLinearMap.apply ℝ F (Complex.I • v))
  have d (u v : E) :
      fderiv ℝ (fun y => partialFDeriv f y v) x u =
        (1 / 2 : ℂ) • (fderiv ℝ (fderiv ℝ f) x u v -
          Complex.I • fderiv ℝ (fderiv ℝ f) x u (Complex.I • v)) := by
    have h := ((L v).hasFDerivAt (x := fderiv ℝ f x)).comp x hf.hasFDerivAt
    exact congrArg (fun D : E →L[ℝ] F => D u) h.fderiv
  change (1 / 2 : ℂ) • (fderiv ℝ (fun y => partialFDeriv f y v) x u -
      Complex.I • fderiv ℝ (fun y => partialFDeriv f y v) x (Complex.I • u)) =
    (1 / 2 : ℂ) • (fderiv ℝ (fun y => partialFDeriv f y u) x v -
      Complex.I • fderiv ℝ (fun y => partialFDeriv f y u) x (Complex.I • v))
  rw [d u v, d (Complex.I • u) v, d v u, d (Complex.I • v) u]
  rw [hs v u, hs v (Complex.I • u), hs (Complex.I • v) u,
    hs (Complex.I • v) (Complex.I • u)]
  module

omit [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F] in
private theorem differentiableAt_partialFDeriv [SMulCommClass ℝ ℂ F] (f : E → F)
    {x : E} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (v : E) :
    DifferentiableAt ℝ (fun y => partialFDeriv f y v) x := by
  let L : (E →L[ℝ] F) →L[ℝ] F :=
    (1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ F v -
      Complex.I • ContinuousLinearMap.apply ℝ F (Complex.I • v))
  exact L.differentiableAt.comp x hf

omit [IsScalarTower ℝ ℂ E] in
private theorem partialFDeriv_inverse {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {f g : E → A} {x u : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hgf : (fun y => g y * f y) =ᶠ[𝓝 x] (fun _ => 1))
    (hfg : f x * g x = 1) :
    partialFDeriv g x u = -(g x * partialFDeriv f x u * g x) := by
  have hz : partialFDeriv (fun y => g y * f y) x u = 0 := by
    unfold partialFDeriv
    rw [hgf.fderiv_eq (𝕜 := ℝ)]
    simp
  rw [partialFDeriv_mul hg hf] at hz
  have h := congrArg (fun a => a * g x) hz
  change (partialFDeriv g x u * f x + g x * partialFDeriv f x u) * g x = 0 * g x at h
  rw [add_mul, mul_assoc (partialFDeriv g x u), hfg, mul_one, zero_mul] at h
  exact eq_neg_iff_add_eq_zero.mpr h

/-- The local Chern connection coefficient in a holomorphic frame. -/
def chernConnectionCoeff {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (H Hinv : E → A) (x u : E) : A := Hinv x * partialFDeriv H x u

omit [IsScalarTower ℝ ℂ E] in
/-- The (2,0) Maurer–Cartan equation for the Chern connection coefficient
in a holomorphic frame, after differentiability and matrix invertibility. -/
private theorem localChern_flat {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {H Hinv : E → A} {x u v : E}
    (hH : DifferentiableAt ℝ H x) (hHi : DifferentiableAt ℝ Hinv x)
    (h₂ : DifferentiableAt ℝ (fderiv ℝ H) x)
    (hs : ∀ u v, fderiv ℝ (fderiv ℝ H) x u v = fderiv ℝ (fderiv ℝ H) x v u)
    (hgf : (fun y => Hinv y * H y) =ᶠ[𝓝 x] (fun _ => 1))
    (hfg : H x * Hinv x = 1) :
    partialFDeriv (fun y => chernConnectionCoeff H Hinv y v) x u -
      partialFDeriv (fun y => chernConnectionCoeff H Hinv y u) x v +
      (chernConnectionCoeff H Hinv x u * chernConnectionCoeff H Hinv x v -
        chernConnectionCoeff H Hinv x v * chernConnectionCoeff H Hinv x u) = 0 := by
  unfold chernConnectionCoeff
  rw [partialFDeriv_mul hHi (differentiableAt_partialFDeriv H h₂ v),
    partialFDeriv_mul hHi (differentiableAt_partialFDeriv H h₂ u),
    partialFDeriv_inverse hH hHi hgf hfg, partialFDeriv_inverse hH hHi hgf hfg,
    partialFDeriv_symmetric H h₂ hs]
  noncomm_ring

omit [IsScalarTower ℝ ℂ E] in
private theorem chernConnectionCoeff_map_I {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (H Hinv : E → A) (x u : E) :
    chernConnectionCoeff H Hinv x (Complex.I • u) = Complex.I • chernConnectionCoeff H Hinv x u := by
  rw [chernConnectionCoeff, partialFDeriv_map_I, Algebra.mul_smul_comm, chernConnectionCoeff]

/-- The local curvature of the genuine Chern connection coefficient. -/
def chernLocalCurvature {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (H Hinv : E → A) (x u v : E) : A :=
  fderiv ℝ (fun y => chernConnectionCoeff H Hinv y v) x u -
    fderiv ℝ (fun y => chernConnectionCoeff H Hinv y u) x v +
      (chernConnectionCoeff H Hinv x u * chernConnectionCoeff H Hinv x v -
        chernConnectionCoeff H Hinv x v * chernConnectionCoeff H Hinv x u)

omit [IsScalarTower ℝ ℂ E] in
/-- The actual local curvature is invariant under simultaneous complex
structure rotation of its two real tangent arguments. -/
theorem chernLocalCurvature_type11 {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {H Hinv : E → A} {x u v : E}
    (hH : DifferentiableAt ℝ H x) (hHi : DifferentiableAt ℝ Hinv x)
    (h₂ : DifferentiableAt ℝ (fderiv ℝ H) x)
    (hs : ∀ u v, fderiv ℝ (fderiv ℝ H) x u v = fderiv ℝ (fderiv ℝ H) x v u)
    (hgf : (fun y => Hinv y * H y) =ᶠ[𝓝 x] (fun _ => 1))
    (hfg : H x * Hinv x = 1) :
    chernLocalCurvature H Hinv x (Complex.I • u) (Complex.I • v) = chernLocalCurvature H Hinv x u v := by
  have hD (a b : E) :
      fderiv ℝ (fun y => chernConnectionCoeff H Hinv y (Complex.I • b)) x a =
        Complex.I • fderiv ℝ (fun y => chernConnectionCoeff H Hinv y b) x a := by
    have hF : (fun y => chernConnectionCoeff H Hinv y (Complex.I • b)) =
        Complex.I • (fun y => chernConnectionCoeff H Hinv y b) :=
      funext fun y => chernConnectionCoeff_map_I H Hinv y b
    have hd : DifferentiableAt ℝ (fun y => chernConnectionCoeff H Hinv y b) x :=
      hHi.mul (differentiableAt_partialFDeriv H h₂ b)
    rw [hF, fderiv_const_smul hd]
    rfl
  have hM (a b : A) : (Complex.I • a) * (Complex.I • b) = -(a * b) := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
  apply sub_eq_zero.mp
  calc
    _ = (-2 : ℂ) • (partialFDeriv (fun y => chernConnectionCoeff H Hinv y v) x u -
      partialFDeriv (fun y => chernConnectionCoeff H Hinv y u) x v +
      (chernConnectionCoeff H Hinv x u * chernConnectionCoeff H Hinv x v -
        chernConnectionCoeff H Hinv x v * chernConnectionCoeff H Hinv x u)) := by
      unfold chernLocalCurvature partialFDeriv
      rw [hD, hD, chernConnectionCoeff_map_I, chernConnectionCoeff_map_I, hM, hM]
      module
    _ = 0 := by rw [localChern_flat hH hHi h₂ hs hgf hfg, smul_zero]

/-- Local affine gauge transformation: when the right factor change is
holomorphic and its conjugate factor has zero (1,0) differential, the
connection coefficient of the transformed Hermitian matrix has the
expected derivative of the new frame. -/
theorem chernConnectionCoeff_gauge {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {H Hi G Gi Gstar GstarInv : E → A} {x u : E}
    (hH : DifferentiableAt ℝ H x)
    (hG : DifferentiableAt ℂ G x) (hGs : DifferentiableAt ℝ Gstar x)
    (hGs₀ : partialFDeriv Gstar x u = 0)
    (hpinv : Hi x * H x = 1) (hginv : GstarInv x * Gstar x = 1) :
    chernConnectionCoeff (fun y => Gstar y * H y * G y)
      (fun y => Gi y * Hi y * GstarInv y) x u =
      Gi x * chernConnectionCoeff H Hi x u * G x + Gi x * fderiv ℝ G x u := by
  unfold chernConnectionCoeff
  rw [partialFDeriv_mul (f := fun y => Gstar y * H y) (g := G) (hGs.mul hH)
    (hG.restrictScalars ℝ) (u := u),
    partialFDeriv_mul (f := Gstar) (g := H) hGs hH (u := u), hGs₀, zero_mul, zero_add,
    partialFDeriv_of_complexDifferentiable hG]
  rw [mul_add]
  congr 1
  · calc
      _ = Gi x * Hi x * (GstarInv x * Gstar x) * partialFDeriv H x u * G x := by noncomm_ring
      _ = _ := by rw [hginv, mul_one, mul_assoc (Gi x) (Hi x)]
  · calc
      _ = Gi x * (Hi x * (GstarInv x * Gstar x) * H x) * fderiv ℝ G x u := by noncomm_ring
      _ = _ := by rw [hginv, mul_one, hpinv, mul_one]

end
end TruthMines.Core.Geometry.Hodge
