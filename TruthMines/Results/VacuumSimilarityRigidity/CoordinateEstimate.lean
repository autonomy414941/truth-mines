module

public import TruthMines.Results.VacuumSimilarityRigidity.FrameCurvature
public import TruthMines.Results.VacuumSimilarityRigidity.ZoomEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Four-dimensional scale cancellation in physical coordinates -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)
/-- The constant in the square estimate is independent of the pointwise scale. -/
def factor (C : ℝ) : ℝ := 8 * (256*C ^ 4)^2

private theorem scale_bound {x C l d e : ℝ} (hl : 0 < l) (hd : l^4 ≤ d) (he : 0 ≤ e)
    (hx : |x| ≤ 4 * (4*(C*l)*(4*(C*l)*(4*(C*l)*Real.sqrt (8*e)))) * (C/l)) :
    x ^ 2 ≤ factor C * (d * e) := by
  have h : |x| ≤ 256*C ^ 4 * l^2 * Real.sqrt (8*e) := by
    refine hx.trans_eq ?_
    field_simp
    ring
  calc
    _ ≤ (256*C ^ 4 * l^2 * Real.sqrt (8*e))^2 := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
    _ = factor C * (l^4 * e) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      unfold factor
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd he)
      (by unfold factor; positivity)

variable {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0)

/-- The component of the Riemann operator acting on three coordinate
fields. The last projection is taken *after* evaluating the operator. -/
def component (e : OpenPartialHomeomorph M V) (a b i j : Fin 4) (y : V) : ℝ :=
  let p := e.symm y
  mvfderiv I₄ e p (curvatureTensor D hs ht p
    (chartFrame e i p) (chartFrame e j p) (chartFrame e b p)) a

variable {g : LorentzianMetric I₄ M}
variable (hc : g.toPseudoRiemannianMetric.Compatible D) (hr : ∀ p, ricciTensor D hs ht p = 0)

include hc hr in
theorem component_bound (T : Fld) (e : OpenPartialHomeomorph M V) {C : ℝ} {y : V}
    (unit : g.form (e.symm y) (T (e.symm y)) (T (e.symm y)) = -1)
    (reg : RegularScale g T e C y) (a b i j : Fin 4) :
    component hs ht e a b i j y ^ 2 ≤ factor C *
      (chartVolumeDensity g.toPseudoRiemannianMetric e y * energy g D hs ht T (e.symm y)) := by
  let p := e.symm y
  let t := T p
  let W := loweredRiemann g.toPseudoRiemannianMetric D hs ht p
  let R := curvatureTensor D hs ht p
  let F (k : Fin 4) := chartFrame e k p
  let A := Real.sqrt (8 * belRobinson g W t t t t)
  obtain ⟨l,hl,hd,B,hB,inward,outward⟩ := reg
  have hw := loweredRiemann_isWeylAt g D hs ht hc p (hr p)
  have hb (k : Fin 4) : |B.coord k (R (F i) (F j) (F b))| ≤
      4*(C*l)*(4*(C*l)*(4*(C*l)*A)) := by
    rw [frame_coord_abs B hB]
    exact three_bound B W (F i) (F j) (F b) (B k)
      (fun u v w => frame_bound unit B hB W hw u v w k)
      (fun u => inward u i) (fun u => inward u j) (fun u => inward u b)
  let L := (axes.coord a).comp (mvfderiv I₄ e p).toLinearMap
  have hL (k : Fin 4) : |L (B k)| ≤ C/l := outward a k
  exact scale_bound hl hd (BelRobinson.observer_energy g dimension_four W t hw unit).2.1
    (linear_bound B L _ hL hb)

include hc hr in
theorem curvature_vanishes [T2Space M] (r : Region g D) (z : Zooms r) (a b i j : Fin 4) :
    Tendsto (fun n => ∫ y in patch, component hs ht (z.e n) a b i j y ^ 2) atTop (𝓝 0) := by
  have bound (n : ℕ) : (∫ y in patch, component hs ht (z.e n) a b i j y ^ 2) ≤
      factor z.C * ∫ y in patch, zoomDensity hs ht r z n y := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      ((zoomDensity_integrable hs ht r z n).const_mul _)
    filter_upwards [ae_restrict_mem measurable_patch] with y hy
    exact component_bound hs ht hc hr _ _ (r.unit _ (z.location n y hy).1)
      (z.regular n y hy) a b i j
  refine squeeze_zero (fun n => integral_nonneg fun y => sq_nonneg _) bound ?_
  simpa only [mul_zero] using
    (zoomDensity_vanishes hs ht hc hr r z).const_mul (factor z.C)

end TruthMines.Results.VacuumSimilarityRigidity
