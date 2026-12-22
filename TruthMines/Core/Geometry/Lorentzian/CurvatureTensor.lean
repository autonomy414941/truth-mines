module

public import TruthMines.Core.Geometry.Lorentzian.CurvatureBianchi
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Tactic.Abel

/-!
# The Riemann and Ricci tensors on actual tangent spaces

For a locally smooth torsion-free connection, the commutator defines a continuous trilinear map in each finite-dimensional tangent fibre. Ricci uses the application convention `Ric(z,y) = tr (x ↦ R(x,y)z)`. The proof uses canonical local extensions; it does not assume a global smooth frame or the coordinate formulas.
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

/-- Inside an open set, Mathlib's local smooth-connection class sends a
smooth germ to a differentiable section of tangent endomorphisms. -/
theorem covAction_mdifferentiable {U : Set M} (hU : IsOpen U)
    (hs : ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {p : M} (hp : p ∈ U) (S : PseudoRiemannianMetric.TangentField I M) (hS : CMDiff[U] ∞ (T% S)) :
    MDifferentiableAt I (I.prod 𝓘(ℝ,E →L[ℝ] E)) (fun q => TotalSpace.mk' (E →L[ℝ] E)
      (E := fun r : M => TangentSpace I r →L[ℝ] TangentSpace I r) q (D S q)) p := by
  have H := hs.contMDiff (σ := S) hS
  exact ((H p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)

private theorem extend_eventually_smooth {p : M} (u : TangentSpace I p) :
    ∀ᶠ q in 𝓝 p, ContMDiffAt I I.tangent ∞ (fun z => TotalSpace.mk' E z (extend E u z)) q := by
  obtain ⟨s,hs,hσ⟩ := exists_contMDiffOn_extend (k := ∞) I E u
  have hp : p ∈ interior s := mem_interior_iff_mem_nhds.mpr hs
  filter_upwards [isOpen_interior.mem_nhds hp] with q hq
  exact (hσ q (interior_subset hq)).contMDiffAt (mem_interior_iff_mem_nhds.mp hq)

private theorem smooth_extensions {p : M} (u v w : TangentSpace I p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ CMDiff[U] ∞ (T% (extend E u)) ∧
      CMDiff[U] ∞ (T% (extend E v)) ∧ CMDiff[U] ∞ (T% (extend E w)) := by
  have ev := (extend_eventually_smooth u).and ((extend_eventually_smooth v).and (extend_eventually_smooth w))
  obtain ⟨U,sub,op,hp⟩ := mem_nhds_iff.mp ev
  exact ⟨U,op,hp,fun _ hq => (sub hq).1.contMDiffWithinAt,
    fun _ hq => (sub hq).2.1.contMDiffWithinAt,fun _ hq => (sub hq).2.2.contMDiffWithinAt⟩

/-- The curvature commutator on Mathlib's canonical smooth extensions
of three tangent vectors. Tensoriality makes the extension immaterial. -/
def pointCurvature (p : M) (u v w : TangentSpace I p) : TangentSpace I p :=
  curvature D (extend E u) (extend E v) (extend E w) p

variable (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
include hs

private theorem pointCurvature_of_fields (ht : D.torsion = 0) {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (X Y Z : PseudoRiemannianMetric.TangentField I M)
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    pointCurvature D p (X p) (Y p) (Z p) = curvature D X Y Z p := by
  obtain ⟨A,ao,ap,eX,eY,eZ⟩ := smooth_extensions (X p) (Y p) (Z p)
  let V := A ∩ U
  have op : IsOpen V := ao.inter hU
  have hv : p ∈ V := ⟨ap,hp⟩
  apply curvature_value3 D ht op hv (covAction_mdifferentiable D op (hs V op) hv)
  · exact eX.mono inter_subset_left
  · exact eY.mono inter_subset_left
  · exact eZ.mono inter_subset_left
  · exact hX.mono inter_subset_right
  · exact hY.mono inter_subset_right
  · exact hZ.mono inter_subset_right
  all_goals simp

theorem pointCurvature_linear_first (p : M) (v w : TangentSpace I p) :
    ∃ L : TangentSpace I p →L[ℝ] TangentSpace I p, ∀ u, L u = pointCurvature D p u v w := by
  obtain ⟨U,op,hp,_,_,hw⟩ := smooth_extensions v v w
  have had := covAction_mdifferentiable D op (hs U op) hp (extend E w) hw
  refine ⟨firstEndomorphism D p (extend E v) (extend E w) had, ?_⟩
  intro u
  have eq := firstEndomorphism_apply D p (extend E u) (extend E v) (extend E w) had
    (mdifferentiableAt_extend I E u)
  simpa only [pointCurvature, extend_apply_self] using eq

theorem pointCurvature_cyclic (ht : D.torsion = 0) (p : M) (u v w : TangentSpace I p) :
    pointCurvature D p u v w + pointCurvature D p v w u + pointCurvature D p w u v = 0 := by
  obtain ⟨U,op,hp,hu,hv,hw⟩ := smooth_extensions u v w
  exact first_bianchi_local D ht op hp _ _ _ hu hv hw (fun A B hA hB =>
    (covAction_mdifferentiable D op (hs U op) hp B hB).clm_bundle_apply ((hA.contMDiffAt (op.mem_nhds hp)).mdifferentiableAt (by simp)))

omit hs

/-- Riemann curvature on tangent vectors, trilinear and continuous in the genuine
tangent fibre. The first Bianchi identity and antisymmetry recover linearity
in the third slot from first-slot tensoriality. -/
def curvatureTensor (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U) (ht : D.torsion = 0)
    (p : M) : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] TangentSpace I p := by
  let T := TangentSpace I p
  let f := pointCurvature D p
  have a1 (u u' v w : T) : f (u+u') v w = f u v w + f u' v w := by
    obtain ⟨L,hL⟩ := pointCurvature_linear_first D hs p v w
    exact (hL _).symm.trans ((map_add L u u').trans (congrArg₂ (·+·) (hL u) (hL u')))
  have s1 (r : ℝ) (u v w : T) : f (r • u) v w = r • f u v w := by
    obtain ⟨L,hL⟩ := pointCurvature_linear_first D hs p v w
    exact (hL _).symm.trans ((map_smul L r u).trans (congrArg (r • ·) (hL u)))
  have skew (u v w : T) : f u v w = -f v u w :=
    curvature_skew D (extend E u) (extend E v) (extend E w) p
  have rot (u v w : T) : f u v w = -f v w u - f w u v := by
    calc
      _ = (f u v w + f v w u + f w u v) - f v w u - f w u v := by abel
      _ = _ := by rw [pointCurvature_cyclic D hs ht p u v w]; abel
  have a2 (u v v' w : T) : f u (v+v') w = f u v w + f u v' w := by
    calc
      _ = -f (v+v') u w := skew _ _ _
      _ = -f v u w + -f v' u w := by rw [a1]; abel
      _ = _ := by rw [←skew u v w,←skew u v' w]
  have s2 (r : ℝ) (u v w : T) : f u (r • v) w = r • f u v w := by
    calc
      _ = -f (r • v) u w := skew _ _ _
      _ = r • (-f v u w) := by rw [s1,smul_neg]
      _ = _ := by rw [←skew u v w]
  have a3 (u v w w' : T) : f u v (w+w') = f u v w + f u v w' := by
    calc
      _ = -f v (w+w') u - f (w+w') u v := rot _ _ _
      _ = (-f v w u - f w u v) + (-f v w' u - f w' u v) := by rw [a2,a1]; abel
      _ = _ := by rw [←rot u v w,←rot u v w']
  have s3 (r : ℝ) (u v w : T) : f u v (r • w) = r • f u v w := by
    calc
      _ = -f v (r • w) u - f (r • w) u v := rot _ _ _
      _ = r • (-f v w u - f w u v) := by rw [s2,s1,smul_sub,smul_neg]
      _ = _ := by rw [←rot u v w]
  let B (u : T) : T →L[ℝ] T →L[ℝ] T :=
    (LinearMap.mk₂ ℝ (f u) (a2 u) (fun r => s2 r u) (a3 u) (fun r => s3 r u)).toContinuousBilinearMap
  exact LinearMap.toContinuousLinearMap {
    toFun := B
    map_add' := fun u u' => ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => a1 u u' v w
    map_smul' := fun r u => ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => s1 r u v w }

/-- Evaluating the fibrewise Riemann tensor on any smooth germs gives their
actual commutator. In particular the definition is independent of the extensions. -/
theorem curvatureTensor_apply (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U) (ht : D.torsion = 0)
    {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (X Y Z : PseudoRiemannianMetric.TangentField I M)
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    curvatureTensor D hs ht p (X p) (Y p) (Z p) = curvature D X Y Z p :=
  pointCurvature_of_fields D hs ht hU hp X Y Z hX hY hZ

/-- The algebraic first Bianchi identity for the genuine fibrewise trilinear tensor. -/
theorem curvatureTensor_bianchi (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) (p : M) (u v w : TangentSpace I p) :
    curvatureTensor D hreg ht p u v w + curvatureTensor D hreg ht p v w u +
      curvatureTensor D hreg ht p w u v = 0 :=
  pointCurvature_cyclic D hreg ht p u v w

/-- The bilinear Ricci tensor on actual tangent vectors, by the ordinary
basis-independent trace over `w ↦ R(w,v)u`. -/
def ricciTensor (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U) (ht : D.torsion = 0)
    (p : M) : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ := by
  let T := TangentSpace I p
  let R := curvatureTensor D hs ht p
  let op (a b : T) : T →ₗ[ℝ] T := ((R.flip b).flip a).toLinearMap
  let tr := LinearMap.trace ℝ T
  have a1 (u u' v : T) : op (u+u') v = op u v + op u' v :=
    LinearMap.ext fun x => map_add (R x v) u u'
  have s1 (r : ℝ) (u v : T) : op (r • u) v = r • op u v :=
    LinearMap.ext fun x => map_smul (R x v) r u
  have a2 (u v v' : T) : op u (v+v') = op u v + op u v' := by
    apply LinearMap.ext
    intro x
    change (R x (v+v')) u = (R x v) u + (R x v') u
    rw [map_add,add_apply]
  have s2 (r : ℝ) (u v : T) : op u (r • v) = r • op u v := by
    apply LinearMap.ext
    intro x
    change (R x (r • v)) u = r • ((R x v) u)
    rw [map_smul,smul_apply]
  exact (LinearMap.mk₂ ℝ (fun u v => tr (op u v))
    (fun x y z => by rw [a1,map_add])
    (fun r u v => by rw [s1,map_smul])
    (fun x y z => by rw [a2,map_add])
    (fun r u v => by rw [s2,map_smul])).toContinuousBilinearMap

theorem ricciTensor_on_fields (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U) (ht : D.torsion = 0)
    {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U) (Z Y : PseudoRiemannianMetric.TangentField I M)
    (hZ : CMDiff[U] ∞ (T% Z)) (hY : CMDiff[U] ∞ (T% Y)) :
    ricciTensor D hs ht p (Z p) (Y p) = ricciTrace D p Z Y (covAction_mdifferentiable D hU (hs U hU) hp Z hZ) := by
  let R := curvatureTensor D hs ht p
  let had := covAction_mdifferentiable D hU (hs U hU) hp Z hZ
  change LinearMap.trace ℝ (TangentSpace I p) ((R.flip (Y p)).flip (Z p)).toLinearMap =
    LinearMap.trace ℝ (TangentSpace I p) (firstEndomorphism D p Y Z had).toLinearMap
  apply congrArg (LinearMap.trace ℝ (TangentSpace I p))
  apply LinearMap.ext
  intro u
  obtain ⟨A,ao,ap,hu,_,_⟩ := smooth_extensions u u u
  let V := A ∩ U
  have hv : p ∈ V := ⟨ap,hp⟩
  have hvop : IsOpen V := ao.inter hU
  have he := curvatureTensor_apply D hs ht hvop hv (extend E u) Y Z
    (hu.mono inter_subset_left) (hY.mono inter_subset_right) (hZ.mono inter_subset_right)
  have e := firstEndomorphism_apply D p (extend E u) Y Z had (mdifferentiableAt_extend I E u)
  rw [extend_apply_self] at he e
  exact he.trans e.symm

end TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
