module

public import TruthMines.Results.VacuumSimilarityRigidity.RaisedChart
public import TruthMines.Core.Geometry.Lorentzian.CurvatureDivergence
public import Mathlib.Geometry.Manifold.Algebra.Structures

/-! # The physical Bel–Robinson tensor has smooth evaluations -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)
open TruthMines.BlackHoleUniqueness.ManifoldNormalFrame
variable (g : LorentzianMetric I₄ M)
  (D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _))
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0)
local notation "W" => loweredRiemann g.toPseudoRiemannianMetric D hs ht

def belField (X Y Z L : Fld) (p : M) : ℝ :=
  belRobinson g (W p) (X p) (Y p) (Z p) (L p)

private theorem curvature_smooth {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (X Y Z L : Fld) (dx : ContMDiffOn I₄ (I₄).tangent ∞ (T% X) U) (dy : ContMDiffOn I₄ (I₄).tangent ∞ (T% Y) U)
    (dz : ContMDiffOn I₄ (I₄).tangent ∞ (T% Z) U) (dl : ContMDiffOn I₄ (I₄).tangent ∞ (T% L) U) :
    ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞
      (fun q => (W q).eval (X q) (Y q) (Z q) (L q)) p := by
  have hR := riemannOnFields_contMDiffOn D hs ht hU X Y Z dx dy dz
  exact smooth_pair g.toPseudoRiemannianMetric (riemannOnFields D hs ht X Y Z) L
    ((hR p hp).contMDiffAt (hU.mem_nhds hp)) ((dl p hp).contMDiffAt (hU.mem_nhds hp))

omit [IsManifold I₄ ∞ M] in
private theorem smooth_sum {p : M} {f : Fin 4 → M → ℝ}
    (df : ∀ i, ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞ (f i) p) :
    ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞ (∑ i, f i) p := by
  have he : (∑ i, f i) = fun q => ∑ i, f i q := by ext; simp
  rw [he]
  exact ContMDiffAt.sum (f := f) (fun i _ => df i)

theorem belField_smooth {e : OpenPartialHomeomorph M V}
    (he : e ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ e.source)
    (X Y Z L : Fld) (dx : ContMDiffOn I₄ (I₄).tangent ∞ (T% X) e.source) (dy : ContMDiffOn I₄ (I₄).tangent ∞ (T% Y) e.source)
    (dz : ContMDiffOn I₄ (I₄).tangent ∞ (T% Z) e.source) (dl : ContMDiffOn I₄ (I₄).tangent ∞ (T% L) e.source) :
    ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞ (belField g D hs ht X Y Z L) p := by
  let F := chartFrame e
  let R := raisedFields g.toPseudoRiemannianMetric F
  let w (A B C K : Fld) (q : M) := (W q).eval (A q) (B q) (C q) (K q)
  let m := g.toPseudoRiemannianMetric.pairField
  let A := m X Y * Function.const M (1/2 : ℝ)
  let C := m Z L * Function.const M (1/2 : ℝ)
  let B := m X Y * m Z L * Function.const M (1/8 : ℝ)
  let P (f _ : M → ℝ) := ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞ f p
  let T (H _ : Fld) := ContMDiffOn I₄ (I₄).tangent ∞ (T% H) e.source
  have f (i : Fin 4) : T (F i) (F i) :=
    fun _ h => (chartFrame_smooth he i h).contMDiffWithinAt
  have r (i : Fin 4) : T (R i) (R i) :=
    fun _ h => (raised_smooth g.toPseudoRiemannianMetric he i h).contMDiffWithinAt
  have nh := e.open_source.mem_nhds hp
  have ab := smooth_pair g.toPseudoRiemannianMetric X Y
    ((dx p hp).contMDiffAt nh) ((dy p hp).contMDiffAt nh)
  have cd := smooth_pair g.toPseudoRiemannianMetric Z L
    ((dz p hp).contMDiffAt nh) ((dl p hp).contMDiffAt nh)
  have cc (k : ℝ) : ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞ (Function.const M k : M → ℝ) p :=
    contMDiffAt_const
  have reg : P (BelRobinson.FrameAlgebra.polynomial w F R X Y Z L A C B)
      (BelRobinson.FrameAlgebra.polynomial w F R X Y Z L A C B) :=
    BelRobinson.FrameAlgebra.relation (a' := X) (b' := Y) (c' := Z) (d' := L)
      (gab' := A) (gcd' := C) (both' := B) P T (fun a b => a.add b) (fun a b => a.sub b)
      (fun a b => a.mul b) (fun a => smooth_sum a) w w
      (fun da db dc dd => curvature_smooth g D hs ht e.open_source hp _ _ _ _ da db dc dd)
      F R F R f r dx dy dz dl (ab.mul (cc _)) (cd.mul (cc _)) ((ab.mul cd).mul (cc _))
  apply ContMDiffAt.congr_of_eventuallyEq reg
  filter_upwards [nh] with q hq
  obtain ⟨b,hb,-⟩ := AtlasChart.tangentBasis_of_chart axes e he hq
  have dr : (fun i => (g.toPseudoRiemannianMetric.musical q).symm (b.coord i)) =
      fun i => R i q := funext fun i =>
    (raisedFields_in_basis g.toPseudoRiemannianMetric F b hb i).symm
  have dp : (⇑b : Fin 4 → TangentSpace I₄ q) = fun i => F i q := funext hb
  unfold belField
  rw [BelRobinson.eq_inFrame g (W q) b, dr, dp]
  simp only [BelRobinson.inFrame, BelRobinson.FrameAlgebra.polynomial, w,
    A, C, B, m, Function.const_apply, PseudoRiemannianMetric.pairField,
    Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, div_eq_mul_inv, one_mul]

end TruthMines.Results.VacuumSimilarityRigidity
