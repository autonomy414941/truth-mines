module

public import TruthMines.Results.BlackHoleUniqueness.PhysicalSuperenergyRegularity
public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonPolarizedDerivative
/-! # Conservation of actual vacuum superenergy in an arbitrary signed normal frame -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldNormalFrame
open TruthMines.BlackHoleUniqueness.ManifoldCurvature
open TruthMines.BlackHoleUniqueness.ManifoldCurvatureDerivative
open TruthMines.BlackHoleUniqueness.NormalCurvature
namespace TruthMines.BlackHoleUniqueness.ManifoldVacuumSuperenergy
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
variable (g : LorentzianMetric I₄ M)
  (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
  (hg : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
variable {p : M}
local notation "W" => loweredRiemann g.toPseudoRiemannianMetric D (leviCivita_contMDiffOn g.toPseudoRiemannianMetric D hg ht) ht
theorem frozen_eq_weighted (N : SignedPointFrame g D p) (a b c d : Fin 4) :
    frozenFrame g D hg ht N a b c d = fun q => PolarizedMaxwell.weightedSuper BelRobinson.weight
      (fun i j k l => curvatureScalar g D hg ht (N.field i) (N.field j) (N.field k) (N.field l) q) a b c d := by
  funext q
  have em (i j : Fin 4) : g.form p (N.field i p) (N.field j p) = PolarizedMaxwell.gramEntry BelRobinson.weight i j := by
    rw [N.value,N.value,N.signed]; rfl
  have h := PolarizedMaxwell.signed_polynomial (W q) BelRobinson.weight (fun i => N.field i q) a b c d
  simpa only [frozenFrame,BelRobinson.FrameAlgebra.polynomial,curvatureScalar,Finset.sum_apply,Pi.add_apply,Pi.sub_apply,
    Pi.mul_apply,Function.const_apply,PseudoRiemannianMetric.pairField,em,div_eq_mul_inv,one_mul] using h

/-- On the actual smooth Lorentzian vacuum the signed trace of the true
quadratic scalar derivative vanishes for all normal-frame test arguments. -/
theorem normal_scalar_conservation (N : SignedPointFrame g D p)
    (hR : ∀ q, ricciTensor D (leviCivita_contMDiffOn g.toPseudoRiemannianMetric D hg ht) ht q = 0)
    (b c d : Fin 4) :
    ∑ a : Fin 4, BelRobinson.weight a * mvfderiv I₄
      (physicalScalar g D hg ht (N.field a) (N.field b) (N.field c) (N.field d)) p (N.basis a) = 0 := by
  let f := N.field
  let reg := leviCivita_contMDiffOn g.toPseudoRiemannianMetric D hg ht
  let T (i j k l : Fin 4) := curvatureScalar g D hg ht (f i) (f j) (f k) (f l)
  have diff (i j k l : Fin 4) : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) (T i j k l) p :=
    component_differentiable g.toPseudoRiemannianMetric D hg ht _ _ _ _ (N.diff i) (N.diff j) (N.diff k) (N.diff l)
  have eq (i j k l : Fin 4) : T i j k l = -(T j i k l) := by
    funext q
    exact (loweredRiemann_isWeylAt g D reg ht hg q (hR q)).alternating_first _ _ _ _
  have alt (i j k l : Fin 4) : T i j k l p = -T j i k l p := congrFun (eq i j k l) p
  have dalt (t i j k l : Fin 4) : mvfderiv I₄ (T i j k l) p (N.basis t) = -mvfderiv I₄ (T j i k l) p (N.basis t) := by
    rw [eq i j k l,mvfderiv_neg]; rfl
  let C := chartAt Vec4 p
  have hc : C ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ C.source := mem_chart_source Vec4 p
  have cyc (t i j k l : Fin 4) : mvfderiv I₄ (T i j k l) p (N.basis t) +
      mvfderiv I₄ (T j t k l) p (N.basis i) + mvfderiv I₄ (T t i k l) p (N.basis j) = 0 := by
    have e := curvature_closed g.toPseudoRiemannianMetric D hg ht C hc hp f N.diff N.normal t i j k l
    have cv (a b c d : Fin 4) : T a b c d = fun q => (W q).eval (N.field a q) (N.field b q) (N.field c q) (N.field d q) := rfl
    simpa only [cv,f,N.value] using e
  have src (i k l : Fin 4) : ∑ t : Fin 4, BelRobinson.weight t * mvfderiv I₄ (T t i k l) p (N.basis t) = 0 :=
    curvature_co_closed g D hg ht hR C.open_source hp N.basis N.signed f N.smooth N.value N.normal i k l
  have ee (i : Fin 4) : BelRobinson.weight i * BelRobinson.weight i = 1 := by
    by_cases e : i = 0 <;> simp [BelRobinson.weight,e]
  have sol := PolarizedMaxwell.weighted_source_free BelRobinson.weight ee T diff N.basis alt dalt cyc src b c d
  have component (a : Fin 4) :
      mvfderiv I₄ (physicalScalar g D hg ht (f a) (f b) (f c) (f d)) p (N.basis a) =
      mvfderiv I₄ (fun q => PolarizedMaxwell.weightedSuper BelRobinson.weight (fun i j k l => T i j k l q) a b c d) p (N.basis a) := by
    have h := (physicalScalar_same_frozen g D hg ht N a b c d).derivative (N.basis a)
    rw [frozen_eq_weighted] at h
    exact h
  change (∑ a : Fin 4, BelRobinson.weight a * mvfderiv I₄ (physicalScalar g D hg ht (f a) (f b) (f c) (f d)) p (N.basis a)) = 0
  simpa only [component] using (show (∑ a : Fin 4, BelRobinson.weight a * mvfderiv I₄ (fun q =>
    PolarizedMaxwell.weightedSuper BelRobinson.weight (fun i j k l => T i j k l q) a b c d) p (N.basis a)) = 0 from sol)
end TruthMines.BlackHoleUniqueness.ManifoldVacuumSuperenergy
