/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHarmonicL1
public import Mathlib.Analysis.Complex.Harmonic.Analytic

/-! # Smoothness of the actual planar harmonic limit

Transport the ordinary Euclidean Laplacian under the native orthonormal
complex-plane coordinate equivalence, then apply Mathlib's classical
analyticity theorem for harmonic functions on the complex plane.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Metric Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def complexPlaneCoordinates : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

theorem complexPlaneCoordinates_laplacian (u : Plane→ℝ) (z : ℂ) :
    Laplacian.laplacian (u ∘ complexPlaneCoordinates) z =
      Laplacian.laplacian u (complexPlaneCoordinates z) := by
  let e := complexPlaneCoordinates.toContinuousLinearEquiv
  have he := e.iteratedFDerivWithin_comp_right
    u (s:=univ) uniqueDiffOn_univ (mem_univ (e z)) 2
  simp only [preimage_univ,iteratedFDerivWithin_univ] at he
  change Laplacian.laplacian (u ∘ e) z = Laplacian.laplacian u (e z)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ Complex.orthonormalBasisOneI,
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  change (∑ i : Fin 2, iteratedFDeriv ℝ 2 (u ∘ e) z
    ![Complex.orthonormalBasisOneI i,Complex.orthonormalBasisOneI i]) =
    ∑ i : Fin 2, iteratedFDeriv ℝ 2 u (e z)
      ![EuclideanSpace.basisFun (Fin 2) ℝ i,EuclideanSpace.basisFun (Fin 2) ℝ i]
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  fin_cases j <;>
    change Complex.orthonormalBasisOneI.repr (Complex.orthonormalBasisOneI i) =
      EuclideanSpace.basisFun (Fin 2) ℝ i <;>
    rw [OrthonormalBasis.repr_self,EuclideanSpace.basisFun_apply]

theorem plane_harmonicAt_analyticAt {u : Plane→ℝ} {x : Plane}
    (hu : HarmonicAt u x) : AnalyticAt ℝ u x := by
  let e := complexPlaneCoordinates
  have hx : e (e.symm x)=x := e.apply_symm_apply x
  have hcd : ContDiffAt ℝ 2 (u ∘ e) (e.symm x) :=
    (hx ▸ hu.1).comp _ e.toContinuousLinearMap.contDiff.contDiffAt
  have hL : Laplacian.laplacian (u ∘ e) =ᶠ[𝓝 (e.symm x)] 0 := by
    have he : Tendsto e (𝓝 (e.symm x)) (𝓝 x) := by
      have ht : Tendsto e (𝓝 (e.symm x)) (𝓝 (e (e.symm x))) := e.continuous.continuousAt.tendsto
      rwa [hx] at ht
    filter_upwards [he.eventually hu.2] with z hz
    exact (complexPlaneCoordinates_laplacian u z).trans hz
  have han : AnalyticAt ℝ (u ∘ e) (e.symm x) := HarmonicAt.analyticAt (f:=u ∘ e) ⟨hcd,hL⟩
  have hc := han.comp (e.symm.toContinuousLinearMap.analyticAt x)
  simpa [Function.comp_def,e] using hc

theorem local_superharmonic_analytic_harmonic_limit {R M : ℝ} (hR : 0<R) (hM : 0≤M)
    (c : Plane) (q : ℕ→Plane→ℝ)
    (hq : ∀ n, ContDiffOn ℝ ∞ (q n) (ball c (3*R)))
    (hmass : ∀ n, (∫ y in ball c (2*R),|q n y|)≤M)
    (hneg : ∀ n y, y∈ball c (3*R)→Laplacian.laplacian (q n) y≤0)
    (hsource : Tendsto (fun n => ∫ y in ball c (2*R),-Laplacian.laplacian (q n) y)
      atTop (𝓝 0)) :
    ∃ ψ : ℕ→ℕ, StrictMono ψ ∧ ∃ h : Plane→ℝ,
      ContinuousOn h (closedBall c (R/2)) ∧
      AnalyticOnNhd ℝ h (ball c (R/2)) ∧
      HarmonicOnNhd h (ball c (R/2)) ∧
      Tendsto (fun n => ∫ x in ball c (R/2),|q (ψ n) x-h x|) atTop (𝓝 0) ∧
      ∀ e : Plane, ‖e‖=1 →
        Tendsto (fun n => ∫ t in Ioo (-(R/2)) (R/2), |q (ψ n) (c+t • e)-h (c+t • e)|)
          atTop (𝓝 0) := by
  obtain ⟨ψ,hψ,h,hh,hharm,ha,hl⟩ :=
    local_superharmonic_harmonic_limit hR hM c q hq hmass hneg hsource
  exact ⟨ψ,hψ,h,hh,fun x hx => plane_harmonicAt_analyticAt (hharm x hx),hharm,ha,hl⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
