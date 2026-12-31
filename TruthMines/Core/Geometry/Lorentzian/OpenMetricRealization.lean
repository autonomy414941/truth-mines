module

public import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-!
# Realization of smooth metric components on open Euclidean manifolds

The actual tangent bundle over an open subset of finite-dimensional
Euclidean space has identity chart frames and identity inverse fibre
trivializations. A smooth symmetric nondegenerate matrix field on
that open set therefore defines an intrinsic pseudo-Riemannian
metric, with exactly the supplied matrix in each preferred chart.
The total ambient matrix field need not be a metric off the open set.

This generalizes the existing open-domain realization and removes the
duplicated four-dimensional tangent-bundle proofs.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Bundle TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators
namespace TruthMines.Core.Geometry.Lorentzian.OpenMetricRealization

variable {n : ℕ}
local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "Model[" d "]" => 𝓘(ℝ,Euc[d])
variable (U : Opens Euc[n])

/-- Each preferred chart of a Euclidean open subset has the same constant frame. -/
theorem open_frame {p x : U} (u : Euc[n]) : AtlasChart.field (chartAt Euc[n] p) u x = u := by
  change (mfderiv Model[n] Model[n] (fun z : U => (z : Euc[n])) x).inverse u = u
  have id_map : mfderiv Model[n] Model[n] (fun z : U => (z : Euc[n])) x = ContinuousLinearMap.id ℝ Euc[n] :=
    mfderiv_extChartAt_self (I := Model[n]) (x := x)
  rw [id_map]
  change (ContinuousLinearMap.id ℝ Euc[n]).inverse u = u
  rw [ContinuousLinearMap.inverse_id]
  rfl

/-- The inverse fibre trivialization of the actual tangent bundle is the identity. -/
theorem open_triv_inv (p x : U) :
    (trivializationAt Euc[n] (TangentSpace Model[n]) p).symmL ℝ x = (1 : Euc[n] →L[ℝ] Euc[n]) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core
    (show x ∈ (chartAt Euc[n] p).source from mem_chart_source Euc[n] x)]
  apply ContinuousLinearMap.ext
  intro v
  exact (tangentBundleCore Model[n] U).coordChange_self (achart Euc[n] x) x (mem_chart_source Euc[n] x) v

/-- Coefficient maps define bilinear sections of the genuine tangent bundle with the same regularity. -/
theorem open_contMDiff_bilinear {m : ℕ∞ω} {A : U → Euc[n] →L[ℝ] Euc[n] →L[ℝ] ℝ}
    (h : ContMDiff Model[n] 𝓘(ℝ,Euc[n] →L[ℝ] Euc[n] →L[ℝ] ℝ) m A) :
    ContMDiff Model[n] ((𝓘(ℝ,Euc[n])).prod 𝓘(ℝ,Euc[n] →L[ℝ] Euc[n] →L[ℝ] ℝ)) m
      (fun x : U => (TotalSpace.mk' (Euc[n] →L[ℝ] Euc[n] →L[ℝ] ℝ) x (A x) :
          Bundle.TotalSpace (Euc[n] →L[ℝ] Euc[n] →L[ℝ] ℝ)
            (fun z : U => TangentSpace Model[n] z →L[ℝ] TangentSpace Model[n] z →L[ℝ] ℝ))) := by
  intro x
  rw [contMDiffAt_section]
  convert (h x) using 1
  funext y
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  simp [ContinuousLinearMap.inCoordinates, hom_trivializationAt_apply, open_triv_inv,
    Trivialization.linearMapAt_apply]
  split_ifs with hc
  · rfl
  · exact False.elim (hc ⟨mem_chart_source Euc[n] y, Set.mem_univ _⟩)

/-- Continuous coefficient maps give continuous bilinear sections on the true open manifold. -/
theorem open_continuous_bilinear {A : U → Euc[n] →L[ℝ] Euc[n] →L[ℝ] ℝ}
    (h : Continuous A) :
    Continuous (fun x : U => (TotalSpace.mk' (Euc[n] →L[ℝ] Euc[n] →L[ℝ] ℝ) x (A x) :
          Bundle.TotalSpace (Euc[n] →L[ℝ] Euc[n] →L[ℝ] ℝ)
            (fun z : U => TangentSpace Model[n] z →L[ℝ] TangentSpace Model[n] z →L[ℝ] ℝ))) :=
  (contMDiff_zero_iff (I := Model[n])
    (I' := (𝓘(ℝ,Euc[n])).prod 𝓘(ℝ,Euc[n] →L[ℝ] Euc[n] →L[ℝ] ℝ))).mp
    (open_contMDiff_bilinear U ((contMDiff_zero_iff (I := Model[n])
      (I' := 𝓘(ℝ,Euc[n] →L[ℝ] Euc[n] →L[ℝ] ℝ))).mpr h))

/-- The native Gram-matrix equivalence read as a continuous linear map to bilinear forms. -/
def matrixPair : (Fin n → Fin n → ℝ) →L[ℝ] Euc[n] →L[ℝ] Euc[n] →L[ℝ] ℝ :=
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let c : (Euc[n] →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Euc[n] →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  let d : (Euc[n] →ₗ[ℝ] Euc[n] →L[ℝ] ℝ) ≃ₗ[ℝ] (Euc[n] →L[ℝ] Euc[n] →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
  let inner : (Euc[n] →ₗ[ℝ] Euc[n] →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Euc[n] →ₗ[ℝ] Euc[n] →L[ℝ] ℝ) :=
    LinearEquiv.congrRight c
  let L : (Fin n → Fin n → ℝ) →ₗ[ℝ] (Euc[n] →L[ℝ] Euc[n] →L[ℝ] ℝ) :=
    (((Matrix.toBilin b).trans inner).trans d).toLinearMap
  (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Fin n → Fin n → ℝ)
    (F' := Euc[n] →L[ℝ] Euc[n] →L[ℝ] ℝ)) L

/-- The Gram pairing is the usual double coordinate contraction. -/
theorem matrixPair_apply (A : Matrix (Fin n) (Fin n) ℝ) (u v : Euc[n]) :
    matrixPair A u v = ∑ i : Fin n, ∑ j : Fin n, A i j * u i * v j := by
  change (Matrix.toBilin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A) u v = _
  rw [Matrix.toBilin_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change u i * A i j * v j = A i j * u i * v j
  ring

/-- The universal matrix pairing evaluates to the supplied coefficients. -/
theorem matrixPair_on_basis (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    matrixPair A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = A i j := by
  have h := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i j)
    (LinearMap.BilinForm.toMatrix_toBilin ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis) A)
  change (Matrix.toBilin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A)
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = A i j
  have hB (k : Fin n) : ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis) k = EuclideanSpace.single k 1 :=
    EuclideanSpace.basisFun_apply (Fin n) ℝ k
  simpa only [LinearMap.BilinForm.toMatrix_apply, hB] using h

/-- Realize a smooth symmetric nondegenerate matrix field on its actual open manifold.
The ambient total extension may be arbitrary off this domain. -/
def metricOfComponents (h : Euc[n] → Matrix (Fin n) (Fin n) ℝ)
    (hs : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun z => h z i j) U)
    (hSym : ∀ z ∈ U, (h z).IsSymm) (hDet : ∀ z ∈ U, (h z).det ≠ 0) :
    PseudoRiemannianMetric Model[n] U where
  form := fun x => matrixPair (h x)
  smooth_form := by
    apply open_contMDiff_bilinear U
    have hh : ContMDiff Model[n] 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (fun x : U => fun i j : Fin n => h x i j) := by
      apply contMDiff_pi_module_iff.2; intro i
      apply contMDiff_pi_module_iff.2; intro j x
      exact contMDiffAt_subtype_iff.2 (((hs i j).contDiffAt (U.isOpen.mem_nhds x.prop)).contMDiffAt)
    have hL : ContDiff ℝ ∞ (fun a : Fin n → Fin n → ℝ => matrixPair a) :=
      ContinuousLinearMap.contDiff _
    exact hL.contMDiff.comp hh
  symmetric := by
    intro x u v
    exact ((Matrix.isSymm_toBilin_iff_isSymm ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis)).2
      (hSym x x.prop)).eq u v
  nondegenerate := by
    intro x u v huv
    have hB := (Matrix.nondegenerate_of_det_ne_zero (hDet x x.prop)).toBilin
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    apply (LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hB.1))
    apply LinearMap.ext
    intro w
    exact DFunLike.congr_fun huv w

/-- Every preferred chart recovers the supplied matrix on its true open domain. -/
theorem metricOfComponents_chart (h : Euc[n] → Matrix (Fin n) (Fin n) ℝ) (hs hSym hDet)
    (x : U) {z : Euc[n]} (hz : z ∈ U) :
    (fun i j : Fin n =>
      AtlasChart.metricInChart (metricOfComponents U h hs hSym hDet) (chartAt Euc[n] x) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = h z := by
  let c := chartAt Euc[n] x
  let y : U := ⟨z,hz⟩
  have hy : y ∈ c.source := mem_chart_source Euc[n] y
  have hy' : c.symm z = y := c.left_inv hy
  funext i j
  change matrixPair (h (c.symm z)) (AtlasChart.field c (EuclideanSpace.single i 1) (c.symm z))
    (AtlasChart.field c (EuclideanSpace.single j 1) (c.symm z)) = h z i j
  rw [hy', open_frame, open_frame]
  exact matrixPair_on_basis _ _ _

end TruthMines.Core.Geometry.Lorentzian.OpenMetricRealization
