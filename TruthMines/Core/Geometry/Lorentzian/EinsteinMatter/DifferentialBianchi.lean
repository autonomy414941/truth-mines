/- SPDX-License-Identifier: MIT -/
module

import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

public import TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
import Mathlib.Tactic.Abel

/-! # The intrinsic second Bianchi identity in arbitrary dimension

This is the cyclic identity for the actual covariant derivative of the
Riemann tensor on smooth vector-field germs. The proof expands the
covariant commutators, cancels the ordinary operator Jacobi terms, uses
torsion-freeness for the input corrections, and applies the genuine Lie
bracket Jacobi identity. There is no choice of a chart or frame, no
Einstein hypothesis, and no restriction to dimension four.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology

namespace TruthMines.Core.Geometry.Lorentzian.CurvatureHessian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
open CurvatureOperator

variable (D : CovariantDerivative I E (TangentSpace I : M → Type _))
variable (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
variable (ht : D.torsion = 0)
local notation "Fld" => PseudoRiemannianMetric.TangentField I M
local notation "A" => along D
local notation "R" => riemannOnFields D hs ht
local notation "br" => VectorField.mlieBracket I

private theorem riemann_commutator {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U)
    (X Y W : Fld) (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y))
    (hW : CMDiff[U] ∞ (T% W)) :
    R X Y W p = A X (A Y W) p - A Y (A X W) p - A (br X Y) W p :=
  curvatureTensor_apply D hs ht o hp X Y W hX hY hW

private theorem along_riemann_commutator {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U)
    (X Y Z W : Fld) (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z))
    (hW : CMDiff[U] ∞ (T% W)) :
    A X (R Y Z W) p =
      A X (A Y (A Z W)) p - A X (A Z (A Y W)) p - A X (A (br Y Z) W) p := by
  let F := A Y (A Z W)
  let G := A Z (A Y W)
  let B := A (br Y Z) W
  have hF : CMDiff[U] ∞ (T% F) :=
    along_contMDiffOn D hs o Y _ hY (along_contMDiffOn D hs o Z W hZ hW)
  have hG : CMDiff[U] ∞ (T% G) :=
    along_contMDiffOn D hs o Z _ hZ (along_contMDiffOn D hs o Y W hY hW)
  have hB : CMDiff[U] ∞ (T% B) :=
    along_contMDiffOn D hs o _ W (mlieBracket_contMDiffOn o Y Z hY hZ) hW
  have hR := riemannOnFields_contMDiffOn D hs ht o Y Z W hY hZ hW
  have he : R Y Z W =ᶠ[𝓝 p] F - G - B := by
    filter_upwards [o.mem_nhds hp] with q hq
    exact riemann_commutator D hs ht o hq Y Z W hY hZ hW
  have heq : D (R Y Z W) p = D (F-G-B) p :=
    D.isCovariantDerivativeOn.congr_of_eventuallyEq
      (((hR p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp))
      (((((hF.sub_section hG).sub_section hB) p hp).contMDiffAt
        (o.mem_nhds hp)).mdifferentiableAt (by simp)) Filter.univ_mem he
  calc
    _ = A X (F-G-B) p :=
      congrArg (fun L : TangentSpace I p →L[ℝ] TangentSpace I p => L (X p)) heq
    _ = _ := by
      rw [along_sub_at D o hp X _ _ (hF.sub_section hG) hB,
        along_sub_at D o hp X F G hF hG]

private theorem cyclic_commutator {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U)
    (X Y Z W : Fld) (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y))
    (hZ : CMDiff[U] ∞ (T% Z)) (hW : CMDiff[U] ∞ (T% W)) :
    (A X (R Y Z W) p - R Y Z (A X W) p) +
      (A Y (R Z X W) p - R Z X (A Y W) p) +
      (A Z (R X Y W) p - R X Y (A Z W) p) =
        -(R X (br Y Z) W p + R Y (br Z X) W p + R Z (br X Y) W p) := by
  have hc (S T V : Fld) (hS : CMDiff[U] ∞ (T% S)) (hT : CMDiff[U] ∞ (T% T))
      (hV : CMDiff[U] ∞ (T% V)) :=
    riemann_commutator D hs ht o hp T V (A S W) hT hV
      (along_contMDiffOn D hs o S W hS hW)
  have hbr (S T V : Fld) (hS : CMDiff[U] ∞ (T% S)) (hT : CMDiff[U] ∞ (T% T))
      (hV : CMDiff[U] ∞ (T% V)) :=
    riemann_commutator D hs ht o hp S (br T V) W hS
      (mlieBracket_contMDiffOn o T V hT hV) hW
  have hz : A (br X (br Y Z)) W p + A (br Y (br Z X)) W p +
      A (br Z (br X Y)) W p = 0 := by
    -- Apply Mathlib's actual Lie-bracket Jacobi identity directly under the
    -- connection's linear action on its direction. No separate cyclic
    -- wrapper (and no modification of the first Bianchi module) is needed.
    letI : IsManifold I ((⊤ : ℕ∞) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    letI : IsManifold I (minSmoothness ℝ 3) M := by
      simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 3 M)
    have dx := (hX p hp).contMDiffAt (o.mem_nhds hp)
    have dy := (hY p hp).contMDiffAt (o.mem_nhds hp)
    have dz := (hZ p hp).contMDiffAt (o.mem_nhds hp)
    have jac := VectorField.leibniz_identity_mlieBracket_apply (I := I)
      (dx.of_le (by simp)) (dy.of_le (by simp)) (dz.of_le (by simp))
    have hbrXZ : MDiffAt (T% (br X Z)) p :=
      (dx.mlieBracket_vectorField (m := 1) dz (by simp)).mdifferentiableAt one_ne_zero
    have swapXZ : br Z X = -br X Z := funext fun q => VectorField.mlieBracket_swap_apply
    have negate : br Y (-br X Z) p = -br Y (br X Z) p := by
      simpa only [neg_one_smul] using VectorField.mlieBracket_const_smul_right (V := Y) (c := (-1:ℝ)) hbrXZ
    change D W p (br X (br Y Z) p) + D W p (br Y (br Z X) p) +
      D W p (br Z (br X Y) p) = 0
    rw [jac,swapXZ,negate,VectorField.mlieBracket_swap_apply (V := Z) (W := br X Y)]
    simp only [map_add,map_neg]
    abel
  calc
    _ = -(R X (br Y Z) W p + R Y (br Z X) W p + R Z (br X Y) W p) -
        (A (br X (br Y Z)) W p + A (br Y (br Z X)) W p + A (br Z (br X Y)) W p) := by
      rw [along_riemann_commutator D hs ht o hp X Y Z W hY hZ hW,
        along_riemann_commutator D hs ht o hp Y Z X W hZ hX hW,
        along_riemann_commutator D hs ht o hp Z X Y W hX hY hW,
        hc X Y Z hX hY hZ,hc Y Z X hY hZ hX,hc Z X Y hZ hX hY,
        hbr X Y Z hX hY hZ,hbr Y Z X hY hZ hX,hbr Z X Y hZ hX hY]
      abel
    _ = _ := by rw [hz,sub_zero]

private theorem riemann_swap (p : M) (X Y W : Fld) :
    R X Y W p = -R Y X W p :=
  curvature_skew D (extend E (X p)) (extend E (Y p)) (extend E (W p)) p

private theorem torsion_pair {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U)
    (X Y Z W : Fld) (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) :
    R (A X Y) Z W p + R Z (A Y X) W p = R (br X Y) Z W p := by
  have htor := D.torsion_eq_zero_iff.mp ht
    (((hX p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp))
    (((hY p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp))
  change A X Y p - A Y X p = br X Y p at htor
  rw [riemann_swap D hs ht p Z (A Y X) W]
  change curvatureTensor D hs ht p (A X Y p) (Z p) (W p) +
    -curvatureTensor D hs ht p (A Y X p) (Z p) (W p) =
    curvatureTensor D hs ht p (br X Y p) (Z p) (W p)
  rw [← htor,map_sub,sub_apply,sub_apply]
  abel

private theorem cyclic_torsion_corrections {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U)
    (X Y Z W : Fld) (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y))
    (hZ : CMDiff[U] ∞ (T% Z)) :
    (R (A X Y) Z W p + R Y (A X Z) W p) +
      (R (A Y Z) X W p + R Z (A Y X) W p) +
      (R (A Z X) Y W p + R X (A Z Y) W p) =
        -(R X (br Y Z) W p + R Y (br Z X) W p + R Z (br X Y) W p) := by
  calc
    _ = (R (A X Y) Z W p + R Z (A Y X) W p) +
      (R (A Y Z) X W p + R X (A Z Y) W p) +
      (R (A Z X) Y W p + R Y (A X Z) W p) := by abel
    _ = _ := by
      rw [torsion_pair D hs ht o hp X Y Z W hX hY,
        torsion_pair D hs ht o hp Y Z X W hY hZ,
        torsion_pair D hs ht o hp Z X Y W hZ hX,
        riemann_swap D hs ht p (br X Y) Z W,
        riemann_swap D hs ht p (br Y Z) X W,
        riemann_swap D hs ht p (br Z X) Y W]
      abel

/-- The covariant differential Bianchi identity on true smooth vector
fields in any finite-dimensional model. This is the actual cyclic
identity ∇_X R(Y,Z) + ∇_Y R(Z,X) + ∇_Z R(X,Y) = 0 evaluated on W. -/
theorem second_bianchi_on_fields {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U)
    (X Y Z W : Fld) (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y))
    (hZ : CMDiff[U] ∞ (T% Z)) (hW : CMDiff[U] ∞ (T% W)) :
    firstOnFields D hs ht X Y Z W p + firstOnFields D hs ht Y Z X W p +
      firstOnFields D hs ht Z X Y W p = 0 := by
  simp only [firstOnFields_eq,Pi.sub_apply]
  calc
    _ = ((A X (R Y Z W) p - R Y Z (A X W) p) +
        (A Y (R Z X W) p - R Z X (A Y W) p) +
        (A Z (R X Y W) p - R X Y (A Z W) p)) -
      ((R (A X Y) Z W p + R Y (A X Z) W p) +
        (R (A Y Z) X W p + R Z (A Y X) W p) +
        (R (A Z X) Y W p + R X (A Z Y) W p)) := by abel
    _ = 0 := by rw [cyclic_commutator D hs ht o hp X Y Z W hX hY hZ hW,
      cyclic_torsion_corrections D hs ht o hp X Y Z W hX hY hZ,sub_self]

end TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
