/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.HorizontalSpin.CliffordThree
public import TruthMines.Core.Geometry.Lorentzian.LoweredRiemann
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation

/-!
# The Levi-Civita rotation form in a spatial spin trivialization

The frame is a moving orthonormal frame of the actual tangent bundle, on
the open manifold on which a spin trivialization is being used. Its
connection is the genuine compatible torsion-free covariant derivative.
The infinitesimal spin connection is not an independently specified
matrix; its rotation form and curvature are derived from this derivative.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set FiberBundle
open scoped Manifold ContDiff Topology BigOperators
namespace TruthMines.Core.Geometry.Lorentzian.HorizontalSpin
open CurvatureOperator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M

/-- An oriented orthonormal trivialization on a spatial coordinate patch.
The positive signature follows from the basis and its Gram identity. The
three axes are ordered, and the corresponding spin module is the real
quaternion representation with this orientation. -/
structure FramedGeometry (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] where
  g : PseudoRiemannianMetric 𝓘(ℝ,E) M
  cov : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)
  smooth : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ cov.toFun U
  compatible : g.Compatible cov
  torsionFree : cov.torsion = 0
  basis : (p : M) → Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ,E) p)
  frame_smooth : ∀ i, CMDiff ∞ (T% (fun p => basis p i))
  gram : ∀ p i j, g.form p (basis p i) (basis p j) = if i = j then 1 else 0

namespace FramedGeometry
variable (A : FramedGeometry E M)

def frame (i : Fin 3) : Field := fun p => A.basis p i

def component (p : M) (v : TangentSpace I₀ p) (i : Fin 3) : ℝ :=
  A.g.form p v (A.frame i p)

theorem component_eq_coord (p : M) (v : TangentSpace I₀ p) (i : Fin 3) :
    A.component p v i = (A.basis p).coord i v := by
  let b := A.basis p
  have hv : v = ∑ j, (b.coord j v) • b j := (b.sum_repr v).symm
  calc
    A.component p v i = A.component p (∑ j, (b.coord j v) • b j) i := congrArg (fun z => A.component p z i) hv
    _ = b.coord i v := by
      simp only [component, frame, map_sum, sum_apply, map_smul, smul_apply,smul_eq_mul]
      change (∑ j, b.coord j v * A.g.form p (A.basis p j) (A.basis p i)) = b.coord i v
      rw [Finset.sum_eq_single i]
      · simp [A.gram]
      · intro j _ hj
        simp [A.gram,hj]
      · simp

theorem sum_component (p : M) (v : TangentSpace I₀ p) :
    (∑ i, A.component p v i • A.frame i p) = v := by
  simpa only [component_eq_coord,frame,Module.Basis.coord_apply] using (A.basis p).sum_repr v

theorem metric_components (p : M) (v w : TangentSpace I₀ p) :
    A.g.form p v w = ∑ i, A.component p v i * A.component p w i := by
  calc
    _ = A.g.form p (∑ i, A.component p v i • A.frame i p) w := by rw [A.sum_component]
    _ = _ := by
      simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul, smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [A.g.symmetric p (A.frame i p) w]
      rfl

/-- The frame connection evaluated on a genuine tangent vector. -/
def gamma (p : M) (v : TangentSpace I₀ p) (i j : Fin 3) : ℝ :=
  A.component p (A.cov (A.frame j) p v) i

theorem gamma_skew (p : M) (v : TangentSpace I₀ p) (i j : Fin 3) :
    A.gamma p v i j = - A.gamma p v j i := by
  have hpair : A.g.pairField (A.frame j) (A.frame i) = fun _ => if j = i then 1 else 0 := by
    funext q
    exact A.gram q j i
  have h := A.compatible p (A.frame j) (A.frame i)
    ((A.frame_smooth j p).mdifferentiableAt (by simp))
    ((A.frame_smooth i p).mdifferentiableAt (by simp)) v
  rw [hpair, mfderiv_const, ContinuousLinearMap.zero_apply] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private theorem along_mdifferentiable (X : Field) (hX : CMDiff ∞ (T% X))
    (j : Fin 3) (p : M) : MDiffAt (T% (along A.cov X (A.frame j))) p :=
  (covAction_mdifferentiable A.cov isOpen_univ (A.smooth _ isOpen_univ)
    (Set.mem_univ p) (A.frame j) ((A.frame_smooth j).contMDiffOn)).clm_bundle_apply
      ((hX p).mdifferentiableAt (by simp))

/-- Scalar coefficient of the true curvature endomorphism. -/
def curvatureCoeff (p : M) (v w : TangentSpace I₀ p) (i j : Fin 3) : ℝ :=
  A.component p (curvatureTensor A.cov A.smooth A.torsionFree p v w (A.frame j p)) i

private theorem dir_gamma (X Y : Field) (hY : CMDiff ∞ (T% Y))
    (p : M) (i j : Fin 3) :
    mvfderiv I₀ (fun q => A.gamma q (Y q) i j) p (X p) =
      A.component p (A.cov (along A.cov Y (A.frame j)) p (X p)) i -
      ∑ k, A.gamma p (X p) i k * A.gamma p (Y p) k j := by
  change mfderiv I₀ 𝓘(ℝ,ℝ) (A.g.pairField (along A.cov Y (A.frame j)) (A.frame i)) p (X p) = _
  have hf : MDiffAt (T% (A.frame i)) p :=
    (A.frame_smooth i p).mdifferentiableAt (by simp)
  have hh := A.compatible p (along A.cov Y (A.frame j)) (A.frame i)
    (A.along_mdifferentiable Y hY j p) hf (X p)
  refine hh.trans ?_
  change _ + A.g.form p (A.cov (A.frame i) p (X p)) (along A.cov Y (A.frame j) p) = _
  have hpair : A.g.form p (A.cov (A.frame i) p (X p)) (along A.cov Y (A.frame j) p) =
      ∑ k, A.gamma p (X p) k i * A.gamma p (Y p) k j :=
    A.metric_components p _ _
  have hs : (∑ k, A.gamma p (X p) k i * A.gamma p (Y p) k j) =
      - ∑ k, A.gamma p (X p) i k * A.gamma p (Y p) k j := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [A.gamma_skew p (X p) k i, neg_mul]
  rw [hpair,hs]
  simp only [component]
  ring

/-- Cartan's curvature equation in a moving frame, derived from the
metric product rule and the actual covariant curvature commutator. -/
theorem curvatureCoeff_eq (X Y : Field) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (p : M) (i j : Fin 3) :
    A.curvatureCoeff p (X p) (Y p) i j =
      mvfderiv I₀ (fun q => A.gamma q (Y q) i j) p (X p) -
      mvfderiv I₀ (fun q => A.gamma q (X q) i j) p (Y p) -
      A.gamma p (VectorField.mlieBracket I₀ X Y p) i j +
      ∑ k, (A.gamma p (X p) i k * A.gamma p (Y p) k j -
        A.gamma p (Y p) i k * A.gamma p (X p) k j) := by
  unfold curvatureCoeff
  rw [curvatureTensor_apply A.cov A.smooth A.torsionFree isOpen_univ (Set.mem_univ p)
    X Y (A.frame j) hX.contMDiffOn hY.contMDiffOn (A.frame_smooth j).contMDiffOn]
  rw [A.dir_gamma X Y hY, A.dir_gamma Y X hX, Finset.sum_sub_distrib]
  simp only [curvature, along, Pi.sub_apply, component, map_sub, sub_apply, gamma]
  ring

/-- Axial connection form with the orientation (23,31,12). -/
def omega (p : M) (v : TangentSpace I₀ p) : Triple :=
  ![A.gamma p v 2 1, A.gamma p v 0 2, A.gamma p v 1 0]

/-- Axial curvature of the true tangent connection in the same orientation. -/
def axialCurvature (p : M) (v w : TangentSpace I₀ p) : Triple :=
  ![A.curvatureCoeff p v w 2 1, A.curvatureCoeff p v w 0 2, A.curvatureCoeff p v w 1 0]

theorem curvatureCoeff_skew (p : M) (v w : TangentSpace I₀ p) (i j : Fin 3) :
    A.curvatureCoeff p v w i j = -A.curvatureCoeff p v w j i :=
  curvatureTensor_metric_skew A.g A.cov A.compatible A.smooth A.torsionFree p v w
    (A.frame j p) (A.frame i p)

/-- The rotation form acts on the actual vector components by cross product,
not by an arbitrary SO(3)-valued choice of coefficients. -/
theorem gamma_mulVec (p : M) (v : TangentSpace I₀ p) (z : Triple) (i : Fin 3) :
    (∑ j, A.gamma p v i j * z j) = crossProduct (A.omega p v) z i := by
  have g01 := A.gamma_skew p v 0 1
  have g12 := A.gamma_skew p v 1 2
  have g20 := A.gamma_skew p v 2 0
  have g00 : A.gamma p v 0 0 = 0 := by linarith [A.gamma_skew p v 0 0]
  have g11 : A.gamma p v 1 1 = 0 := by linarith [A.gamma_skew p v 1 1]
  have g22 : A.gamma p v 2 2 = 0 := by linarith [A.gamma_skew p v 2 2]
  fin_cases i <;> simp [Fin.sum_univ_three, omega, cross_apply, g01, g12, g20, g00, g11, g22] <;> ring

/-- Cartan's equation in axial-vector form: dω + ω ∧ ω, with the
actual manifold Lie bracket in its exterior derivative. -/
theorem axialCurvature_eq (X Y : Field) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (p : M) (i : Fin 3) :
    A.axialCurvature p (X p) (Y p) i =
      mvfderiv I₀ (fun q => A.omega q (Y q) i) p (X p) -
      mvfderiv I₀ (fun q => A.omega q (X q) i) p (Y p) -
      A.omega p (VectorField.mlieBracket I₀ X Y p) i +
      crossProduct (A.omega p (X p)) (A.omega p (Y p)) i := by
  have s (v : TangentSpace I₀ p) :
      A.gamma p v 0 1 = -A.gamma p v 1 0 ∧
      A.gamma p v 1 2 = -A.gamma p v 2 1 ∧
      A.gamma p v 2 0 = -A.gamma p v 0 2 ∧
      A.gamma p v 0 0 = 0 ∧ A.gamma p v 1 1 = 0 ∧ A.gamma p v 2 2 = 0 := by
    exact ⟨A.gamma_skew p v 0 1, A.gamma_skew p v 1 2, A.gamma_skew p v 2 0,
      by linarith [A.gamma_skew p v 0 0], by linarith [A.gamma_skew p v 1 1],
      by linarith [A.gamma_skew p v 2 2]⟩
  obtain ⟨x01,x12,x20,x00,x11,x22⟩ := s (X p)
  obtain ⟨y01,y12,y20,y00,y11,y22⟩ := s (Y p)
  fin_cases i <;> simp [axialCurvature, omega, cross_apply, A.curvatureCoeff_eq X Y hX hY,
    Fin.sum_univ_three, x01,x12,x20,x00,x11,x22,y01,y12,y20,y00,y11,y22] <;> ring

/-- Curvature in the oriented bivector basis. The index order on both
sides of the curvature is (23,31,12), hence pair symmetry is exactly
matrix symmetry. -/
def curvatureMatrix (p : M) (i : Fin 3) : Triple :=
  A.axialCurvature p (A.frame (i + 1) p) (A.frame (i + 2) p)

theorem curvatureMatrix_symm (p : M) (i j : Fin 3) :
    A.curvatureMatrix p i j = A.curvatureMatrix p j i := by
  have swap (a b c d : Fin 3) :
      A.curvatureCoeff p (A.frame a p) (A.frame b p) d c =
      A.curvatureCoeff p (A.frame c p) (A.frame d p) b a :=
    loweredRiemann_exchange_pairs A.g A.cov A.smooth A.torsionFree A.compatible p
      (A.frame a p) (A.frame b p) (A.frame c p) (A.frame d p)
  fin_cases i <;> fin_cases j <;>
    simp [curvatureMatrix, axialCurvature] <;> first | rfl | apply swap

/-- Ordinary scalar curvature, the trace of the genuine Ricci form
in an orthonormal basis. -/
def scalarCurvature (p : M) : ℝ :=
  ∑ i, ricciTensor A.cov A.smooth A.torsionFree p (A.frame i p) (A.frame i p)

theorem ricci_diag (p : M) (i : Fin 3) :
    ricciTensor A.cov A.smooth A.torsionFree p (A.frame i p) (A.frame i p) =
      ∑ j, A.curvatureCoeff p (A.frame j p) (A.frame i p) j i := by
  let R := curvatureTensor A.cov A.smooth A.torsionFree p
  let L : TangentSpace I₀ p →ₗ[ℝ] TangentSpace I₀ p :=
    ((R.flip (A.frame i p)).flip (A.frame i p)).toLinearMap
  change LinearMap.trace ℝ _ L = _
  rw [LinearMap.trace_eq_matrix_trace ℝ (A.basis p)]
  change (∑ j, LinearMap.toMatrix (A.basis p) (A.basis p) L j j) = _
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.toMatrix_apply]
  change (A.basis p).coord j (L (A.basis p j)) = _
  rw [← A.component_eq_coord]
  rfl

theorem scalarCurvature_axial (p : M) :
    A.scalarCurvature p = -2 * (A.curvatureMatrix p 0 0 + A.curvatureMatrix p 1 1 +
      A.curvatureMatrix p 2 2) := by
  have diag (v w : TangentSpace I₀ p) (i : Fin 3) : A.curvatureCoeff p v w i i = 0 := by
    linarith [A.curvatureCoeff_skew p v w i i]
  have anti (v w : TangentSpace I₀ p) (i j : Fin 3) :
      A.curvatureCoeff p v w i j = -A.curvatureCoeff p w v i j := by
    unfold curvatureCoeff
    have h : curvatureTensor A.cov A.smooth A.torsionFree p v w (A.frame j p) =
        -curvatureTensor A.cov A.smooth A.torsionFree p w v (A.frame j p) :=
      curvature_skew A.cov _ _ _ p
    rw [h]
    simp [component]
  simp only [scalarCurvature, A.ricci_diag, Fin.sum_univ_three, curvatureMatrix, axialCurvature,
    diag, add_zero, zero_add]
  -- Each unoriented two-plane occurs twice in the scalar trace, with the
  -- opposite sign to the axial curvature component.
  have h01 := A.curvatureCoeff_skew p (A.frame 0 p) (A.frame 1 p) 0 1
  have h12 := A.curvatureCoeff_skew p (A.frame 1 p) (A.frame 2 p) 1 2
  have h20 := A.curvatureCoeff_skew p (A.frame 2 p) (A.frame 0 p) 2 0
  have h10 := anti (A.frame 1 p) (A.frame 0 p) 1 0
  have h21 := anti (A.frame 2 p) (A.frame 1 p) 2 1
  have h02 := anti (A.frame 0 p) (A.frame 2 p) 0 2
  simp at h10 h21 h02 ⊢
  linarith

/-- The Lichnerowicz curvature term is one quarter of the actual scalar
curvature. No curvature tensor or compatibility identity is assumed
independently of the metric and its connection. -/
theorem spin_curvature_contraction (p : M) (ψ : Spinor) :
    ((⟨0,1,0,0⟩ : Spinor) * spinLift (A.curvatureMatrix p 0) +
     (⟨0,0,1,0⟩ : Spinor) * spinLift (A.curvatureMatrix p 1) +
     (⟨0,0,0,1⟩ : Spinor) * spinLift (A.curvatureMatrix p 2)) * ψ =
       (A.scalarCurvature p / 4) • ψ := by
  rw [A.scalarCurvature_axial]
  exact contract_spin_curvature _ (A.curvatureMatrix_symm p) ψ

end FramedGeometry
end TruthMines.Core.Geometry.Lorentzian.HorizontalSpin
end
