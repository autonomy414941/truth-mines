module

public import TruthMines.BlackHoleUniqueness.ManifoldConnection
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# A smooth nondegenerate metric from its coefficients on an open chart
The ambient total extension need not be a metric away from the open domain. We use Mathlib’s
actual open-subtype manifold, tangent bundle and the standard Gram-matrix equivalence.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped ContDiff Manifold Topology
open TopologicalSpace TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel
local notation "I₄" => 𝓘(ℝ,Vec4)
variable (U : Opens Vec4)

/-- Every preferred chart of an open Euclidean domain has the same constant frame. -/
theorem open_frame {p x : U} (u : Vec4) : AtlasChart.field (chartAt Vec4 p) u x = u := by
  change (mfderiv I₄ I₄ (fun z : U => (z : Vec4)) x).inverse u = u
  have id_map : mfderiv I₄ I₄ (fun z : U => (z : Vec4)) x = ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := I₄) (x := x)
  rw [id_map]
  change (ContinuousLinearMap.id ℝ Vec4).inverse u = u
  rw [ContinuousLinearMap.inverse_id]
  rfl

/-- The inverse fibre trivialization of the tangent bundle on this open domain is the identity. -/
theorem open_triv_inv (p x : U) :
    (trivializationAt Vec4 (TangentSpace I₄) p).symmL ℝ x = (1 : Vec4 →L[ℝ] Vec4) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (show x ∈ (chartAt Vec4 p).source from mem_chart_source Vec4 x)]
  apply ContinuousLinearMap.ext
  intro v
  exact (tangentBundleCore I₄ U).coordChange_self (achart Vec4 x) x (mem_chart_source Vec4 x) v

/-- Smooth coefficient maps in the Euclidean trivializations give smooth sections on the actual open manifold. -/
theorem open_smooth_bilinear {A : U → Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ}
    (h : ContMDiff I₄ 𝓘(ℝ,Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) ∞ A) :
    ContMDiff I₄ ((𝓘(ℝ,Vec4)).prod 𝓘(ℝ,Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ)) ∞
      (fun x : U => (TotalSpace.mk' (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) x (A x) :
          Bundle.TotalSpace (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ)
            (fun z : U => TangentSpace I₄ z →L[ℝ] TangentSpace I₄ z →L[ℝ] ℝ))) := by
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
  · exact False.elim (hc ⟨mem_chart_source Vec4 y, Set.mem_univ _⟩)

/-- The Mathlib Gram-matrix equivalence, interpreted as a continuous map to fibre bilinear forms. -/
def matrixPair4 : (Fin 4 → Fin 4 → ℝ) →L[ℝ] Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ :=
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let c : (Vec4 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Vec4 →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  let d : (Vec4 →ₗ[ℝ] Vec4 →L[ℝ] ℝ) ≃ₗ[ℝ] (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
  let inner : (Vec4 →ₗ[ℝ] Vec4 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Vec4 →ₗ[ℝ] Vec4 →L[ℝ] ℝ) :=
    LinearEquiv.congrRight c
  let L : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) :=
    (((Matrix.toBilin b).trans inner).trans d).toLinearMap
  (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Fin 4 → Fin 4 → ℝ)
    (F' := Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ)) L

/-- The universal matrix pairing evaluates to its original coefficients. -/
theorem matrixPair4_on_basis (A : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    matrixPair4 A (basisVec4 i) (basisVec4 j) = A i j := by
  have h := congrArg (fun B : Matrix (Fin 4) (Fin 4) ℝ => B i j)
    (LinearMap.BilinForm.toMatrix_toBilin ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis) A)
  change (Matrix.toBilin (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis A) (basisVec4 i) (basisVec4 j) = A i j
  have hB (k : Fin 4) : ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis) k = basisVec4 k :=
    EuclideanSpace.basisFun_apply (Fin 4) ℝ k
  simpa only [LinearMap.BilinForm.toMatrix_apply, hB] using h

/-- Realize a smooth nondegenerate symmetric matrix field on its actual open manifold.
The total extension on the ambient vector space can be arbitrary off this domain. -/
def metricOfComponents (h : Sym2Field4)
    (hs : ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => h z i j) U)
    (hSym : ∀ z ∈ U, (h z).IsSymm) (hDet : ∀ z ∈ U, (h z).det ≠ 0) : PseudoRiemannianMetric I₄ U where
  form := fun x => matrixPair4 (h x)
  smooth_form := by
    apply open_smooth_bilinear
    have hh : ContMDiff I₄ 𝓘(ℝ, Fin 4 → Fin 4 → ℝ) ∞ (fun x : U => fun i j : Fin 4 => h x i j) := by
      apply contMDiff_pi_module_iff.2; intro i
      apply contMDiff_pi_module_iff.2; intro j x
      exact contMDiffAt_subtype_iff.2 (((hs i j).contDiffAt (U.isOpen.mem_nhds x.prop)).contMDiffAt)
    have hL : ContDiff ℝ ∞ (fun a : Fin 4 → Fin 4 → ℝ => matrixPair4 a) :=
      ContinuousLinearMap.contDiff _
    exact hL.contMDiff.comp hh
  symmetric := by
    intro x u v
    exact ((Matrix.isSymm_toBilin_iff_isSymm ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)).2 (hSym x x.prop)).eq u v
  nondegenerate := by
    intro x u v huv
    have hB := (Matrix.nondegenerate_of_det_ne_zero (hDet x x.prop)).toBilin ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)
    apply (LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hB.1))
    apply LinearMap.ext
    intro w
    exact DFunLike.congr_fun huv w

/-- Every preferred chart recovers the supplied coefficients on its actual domain. -/
theorem metricOfComponents_chart (h : Sym2Field4) (hs hSym hDet) (x : U) {z : Vec4} (hz : z ∈ U) :
    ManifoldConnection.metricInChart4 (metricOfComponents U h hs hSym hDet) (chartAt Vec4 x) z = h z := by
  let c := chartAt Vec4 x
  let y : U := ⟨z,hz⟩
  have hy : y ∈ c.source := mem_chart_source Vec4 y
  have hy' : c.symm z = y := c.left_inv hy
  ext i j
  change matrixPair4 (h (c.symm z)) (AtlasChart.field c (basisVec4 i) (c.symm z))
    (AtlasChart.field c (basisVec4 j) (c.symm z)) = _
  rw [hy', open_frame, open_frame]
  exact matrixPair4_on_basis _ _ _

end TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel
