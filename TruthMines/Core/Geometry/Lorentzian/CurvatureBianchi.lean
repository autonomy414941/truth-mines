module

public import TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Tactic.Abel

/-!
# Algebraic first Bianchi identity on smooth field germs

The torsion identity, locality of covariant differentiation, and the Lie-bracket Jacobi identity yield the cyclic identity. Together with antisymmetry and first-slot tensoriality this proves pointwise dependence in every slot.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable (D : CovariantDerivative I E (TangentSpace I : M → Type _))

private theorem bracket_derivative_pair {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U) (ht : D.torsion = 0)
    (X Y Z : PseudoRiemannianMetric.TangentField I M) (hX : MDiffAt (T% X) p)
    (hY : ∀ q ∈ U, MDiffAt (T% Y) q) (hZ : ∀ q ∈ U, MDiffAt (T% Z) q)
    (hb : MDiffAt (T% (VectorField.mlieBracket I Y Z)) p)
    (hA : MDiffAt (T% (along D Y Z)) p) (hB : MDiffAt (T% (along D Z Y)) p) :
    along D X (along D Y Z) p - along D X (along D Z Y) p - along D (VectorField.mlieBracket I Y Z) X p =
      VectorField.mlieBracket I X (VectorField.mlieBracket I Y Z) p := by
  let B := VectorField.mlieBracket I Y Z
  have hh : along D Y Z =ᶠ[𝓝 p] B + along D Z Y := by
    filter_upwards [hU.mem_nhds hp] with q hq
    have h := D.torsion_eq_zero_iff.mp ht (hY q hq) (hZ q hq)
    exact sub_eq_iff_eq_add.mp h
  have Eq : D (along D Y Z) p = D (B + along D Z Y) p :=
    D.isCovariantDerivativeOn.congr_of_eventuallyEq hA (mdifferentiableAt_add_section hb hB) Filter.univ_mem hh
  change D (along D Y Z) p (X p) - D (along D Z Y) p (X p) - D X p (B p) = _
  rw [Eq,D.isCovariantDerivativeOnUniv.add hb hB,add_apply]
  rw [add_sub_cancel_right]
  exact D.torsion_eq_zero_iff.mp ht hX hb

theorem curvature_skew (X Y Z : PseudoRiemannianMetric.TangentField I M) (p : M) :
    curvature D X Y Z p = -curvature D Y X Z p := by
  change along D X (along D Y Z) p - along D Y (along D X Z) p - D Z p (VectorField.mlieBracket I X Y p) =
    -(along D Y (along D X Z) p - along D X (along D Y Z) p - D Z p (VectorField.mlieBracket I Y X p))
  rw [VectorField.mlieBracket_swap_apply (V := X) (W := Y),map_neg]
  abel

/-- The cyclic Jacobi identity for the actual local fields. -/
private theorem bracket_cyclic_smooth (X Y Z : PseudoRiemannianMetric.TangentField I M) {p : M}
    (hX : CMDiffAt ∞ (T% X) p) (hY : CMDiffAt ∞ (T% Y) p) (hZ : CMDiffAt ∞ (T% Z) p) :
    VectorField.mlieBracket I X (VectorField.mlieBracket I Y Z) p +
      VectorField.mlieBracket I Y (VectorField.mlieBracket I Z X) p +
      VectorField.mlieBracket I Z (VectorField.mlieBracket I X Y) p = 0 := by
  let : IsManifold I ((⊤ : ℕ∞) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let : IsManifold I (minSmoothness ℝ 3) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 3 M)
  have jac := VectorField.leibniz_identity_mlieBracket_apply (I := I)
    (hX.of_le (by simp)) (hY.of_le (by simp)) (hZ.of_le (by simp))
  have hz' : MDiffAt (T% (VectorField.mlieBracket I X Z)) p :=
    ((hX.mlieBracket_vectorField (m := 1) hZ (by simp))).mdifferentiableAt one_ne_zero
  have sw : VectorField.mlieBracket I Z X = -VectorField.mlieBracket I X Z :=
    funext fun q => VectorField.mlieBracket_swap_apply
  have neq : VectorField.mlieBracket I Y (-VectorField.mlieBracket I X Z) p =
      -VectorField.mlieBracket I Y (VectorField.mlieBracket I X Z) p := by
    simpa only [neg_one_smul] using VectorField.mlieBracket_const_smul_right (V := Y) (c := (-1:ℝ)) hz'
  rw [jac,sw,neq,VectorField.mlieBracket_swap_apply (V := Z) (W := VectorField.mlieBracket I X Y)]
  abel

/-- Algebraic first Bianchi for a torsion-free connection with the ordinary
local differentiability of its action on smooth fields; the regularity is
derived for the four-dimensional Levi–Civita connection below. -/
theorem first_bianchi_local (ht : D.torsion = 0) {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (X Y Z : PseudoRiemannianMetric.TangentField I M)
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z))
    (hreg : ∀ A B : PseudoRiemannianMetric.TangentField I M, CMDiff[U] ∞ (T% A) → CMDiff[U] ∞ (T% B) →
      MDiffAt (T% (along D A B)) p) :
    curvature D X Y Z p + curvature D Y Z X p + curvature D Z X Y p = 0 := by
  let : IsManifold I ((⊤ : ℕ∞) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let : IsManifold I (minSmoothness ℝ 2) M := by simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  have step (A B C : PseudoRiemannianMetric.TangentField I M)
      (ha : CMDiff[U] ∞ (T% A)) (hb : CMDiff[U] ∞ (T% B)) (hc : CMDiff[U] ∞ (T% C)) :=
    bracket_derivative_pair D hU hp ht A B C ((ha.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
      (fun q hq => (hb.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp))
      (fun q hq => (hc.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp))
      (((hb.contMDiffAt (hU.mem_nhds hp)).mlieBracket_vectorField (m := 1) (hc.contMDiffAt (hU.mem_nhds hp)) (by simp)).mdifferentiableAt one_ne_zero)
      (hreg B C hb hc) (hreg C B hc hb)
  let br : PseudoRiemannianMetric.TangentField I M → PseudoRiemannianMetric.TangentField I M → PseudoRiemannianMetric.TangentField I M := VectorField.mlieBracket I
  calc
    _ = (along D X (along D Y Z) p - along D X (along D Z Y) p - along D (br Y Z) X p) +
        (along D Y (along D Z X) p - along D Y (along D X Z) p - along D (br Z X) Y p) +
        (along D Z (along D X Y) p - along D Z (along D Y X) p - along D (br X Y) Z p) := by
      unfold curvature; simp only [Pi.sub_apply,br]; abel
    _ = _ := by
      rw [step X Y Z hX hY hZ, step Y Z X hY hZ hX, step Z X Y hZ hX hY]
      exact bracket_cyclic_smooth X Y Z (hX.contMDiffAt (hU.mem_nhds hp)) (hY.contMDiffAt (hU.mem_nhds hp)) (hZ.contMDiffAt (hU.mem_nhds hp))

/-- Pointwise well-definedness in all three inputs of the true curvature
commutator, on germs of smooth fields. The ordinary first-derivative
regularity of the connection on these fields is the only analytic input. -/
theorem curvature_value3 (ht : D.torsion = 0) {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (reg : ∀ S : PseudoRiemannianMetric.TangentField I M, CMDiff[U] ∞ (T% S) →
      MDifferentiableAt I (I.prod 𝓘(ℝ,E →L[ℝ] E)) (fun q => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y) q (D S q)) p)
    (X Y Z X' Y' Z' : PseudoRiemannianMetric.TangentField I M)
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z))
    (hX' : CMDiff[U] ∞ (T% X')) (hY' : CMDiff[U] ∞ (T% Y')) (hZ' : CMDiff[U] ∞ (T% Z'))
    (ex : X p = X' p) (ey : Y p = Y' p) (ez : Z p = Z' p) :
    curvature D X Y Z p = curvature D X' Y' Z' p := by
  have reg' (A B : PseudoRiemannianMetric.TangentField I M) (ha : CMDiff[U] ∞ (T% A)) (hb : CMDiff[U] ∞ (T% B)) :
      MDiffAt (T% (along D A B)) p := (reg B hb).clm_bundle_apply ((ha.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
  have first (A A' B C : PseudoRiemannianMetric.TangentField I M)
      (ha : CMDiff[U] ∞ (T% A)) (ha' : CMDiff[U] ∞ (T% A')) (hc : CMDiff[U] ∞ (T% C)) (he : A p = A' p) :
      curvature D A B C p = curvature D A' B C p :=
    (first_tensorial D p B C (reg C hc)).pointwise ((ha.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
      ((ha'.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)) he
  have second (A B B' C : PseudoRiemannianMetric.TangentField I M)
      (hb : CMDiff[U] ∞ (T% B)) (hb' : CMDiff[U] ∞ (T% B')) (hc : CMDiff[U] ∞ (T% C)) (he : B p = B' p) :
      curvature D A B C p = curvature D A B' C p := by
    calc
      _ = -curvature D B A C p := curvature_skew D A B C p
      _ = -curvature D B' A C p := congrArg Neg.neg (first B B' A C hb hb' hc he)
      _ = _ := (curvature_skew D A B' C p).symm
  calc
    _ = curvature D X' Y Z p := first X X' Y Z hX hX' hZ ex
    _ = curvature D X' Y' Z p := second X' Y Y' Z hY hY' hZ ey
    _ = _ := by
      have h1 := first_bianchi_local D ht hU hp X' Y' Z hX' hY' hZ reg'
      have h2 := first_bianchi_local D ht hU hp X' Y' Z' hX' hY' hZ' reg'
      rw [second Y' Z Z' X' hZ hZ' hX' ez, first Z Z' X' Y' hZ hZ' hY' ez] at h1
      exact add_right_cancel (add_right_cancel (h1.trans h2.symm))

end TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
