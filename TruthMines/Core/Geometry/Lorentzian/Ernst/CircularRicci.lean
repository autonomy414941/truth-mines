module

public import TruthMines.Core.Geometry.Lorentzian.CurvatureTensor
public import TruthMines.Core.Geometry.Lorentzian.ChartFrame
public import TruthMines.Core.Geometry.Lorentzian.KillingEquation
public import TruthMines.Core.Geometry.Lorentzian.ConnectionRegularity
public import TruthMines.Core.Geometry.Lorentzian.ChartIndex
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The genuine cyclic Ricci tensor in an adapted circular chart

This is part of the local Weyl reduction for stationary-axisymmetric vacuum metrics.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Bundle Set
open scoped Manifold ContDiff Matrix BigOperators

namespace TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

noncomputable section

abbrev OrbitSlot := Fin 2
abbrev CircularSlot := OrbitSlot ⊕ OrbitSlot
/-- The standard four-dimensional model used by the spacetime chart API. -/
abbrev SpacetimeModel := EuclideanSpace ℝ (Fin 4)

/-- Circular slots in the standard order (stationary, orbit₀, orbit₁, axial).
The sum index is just an indexing of block matrices, not a manifold model. -/
def chartIndex : CircularSlot ≃ Fin 4 :=
  finSumFinEquiv.trans ((Equiv.swap 0 1).trans ((Equiv.swap 0 2).trans (Equiv.swap 0 3)))
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

/-- The four standard basis vectors in circular block order. -/
def chartDirection (i : CircularSlot) : SpacetimeModel := EuclideanSpace.single (chartIndex i) (1 : ℝ)

abbrev chartModelBasis : Module.Basis CircularSlot ℝ SpacetimeModel :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.reindex chartIndex.symm

theorem chartModelBasis_apply (a : CircularSlot) : chartModelBasis a = chartDirection a := by
  rw [Module.Basis.reindex_apply]
  exact EuclideanSpace.basisFun_apply (Fin 4) ℝ (chartIndex a)

theorem chartModelBasis_repr (v : SpacetimeModel) (a : CircularSlot) : chartModelBasis.repr v a = v (chartIndex a) := by
  rw [Module.Basis.repr_reindex_apply,OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr]
  rfl

abbrev coordinateField (c : OpenPartialHomeomorph X SpacetimeModel) (i : CircularSlot) :=
  AtlasChart.field c (chartDirection i)

def blockSymbol (iq ig : Matrix OrbitSlot OrbitSlot ℝ) (dQ dG : OrbitSlot → Matrix OrbitSlot OrbitSlot ℝ) : CircularSlot → CircularSlot → CircularSlot → ℝ
  | .inl a, .inl b, .inl c =>
      (1/2:ℝ) * ∑ j, iq a j * (dQ b c j + dQ c b j - dQ j b c)
  | .inl a, .inr i, .inr j => -(1/2:ℝ) * ∑ b, iq a b * dG b i j
  | .inr i, .inl a, .inr j => (1/2:ℝ) * ∑ k, ig i k * dG a j k
  | .inr i, .inr j, .inl a => (1/2:ℝ) * ∑ k, ig i k * dG a j k
  | _, _, _ => 0

private def blockFirst (dQ dG : OrbitSlot → Matrix OrbitSlot OrbitSlot ℝ) : CircularSlot → Matrix CircularSlot CircularSlot ℝ
  | .inl a => Matrix.fromBlocks (dQ a) 0 0 (dG a)
  | .inr _ => 0

private theorem inverse_blocks (Q G : Matrix OrbitSlot OrbitSlot ℝ) (hQ : IsUnit Q.det) (hG : IsUnit G.det) :
    (Matrix.fromBlocks Q 0 0 G)⁻¹ = Matrix.fromBlocks Q⁻¹ 0 0 G⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.fromBlocks_multiply, Matrix.nonsing_inv_mul _ hQ, Matrix.nonsing_inv_mul _ hG]
  simp

theorem native_chart_basis (c : OpenPartialHomeomorph X SpacetimeModel)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X) {p : X} (hp : p ∈ c.source) :
    ∃ b : Module.Basis CircularSlot ℝ (TangentSpace I₀ p),
      (∀ a, b a = coordinateField c a p) ∧
      ∀ v a, b.equivFun v a = (mvfderiv I₀ c p v) (chartIndex a) := by
  obtain ⟨e,he⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc hp
  let b := chartModelBasis.map e.symm.toLinearEquiv
  have hb (a : CircularSlot) : b a = coordinateField c a p := by
    apply e.injective
    have right : e (coordinateField c a p) = chartDirection a := by
      change e.toContinuousLinearMap (coordinateField c a p) = _
      rw [he]
      exact AtlasChart.push_field c hc _ hp
    rw [right]
    change e (e.symm (chartModelBasis a)) = _
    rw [e.apply_symm_apply, chartModelBasis_apply]
  have hrepr (v : TangentSpace I₀ p) (a : CircularSlot) : b.equivFun v a = (mvfderiv I₀ c p v) (chartIndex a) := by
    rw [Module.Basis.equivFun_apply]
    change chartModelBasis.repr (e v) a = _
    rw [chartModelBasis_repr]
    exact congrArg (fun E : SpacetimeModel => E (chartIndex a)) (DFunLike.congr_fun he v)
  exact ⟨b,hb,hrepr⟩

/-- In an actual atlas chart, the first jets of a circular block metric
determine the covariant action on its coordinate frame. The construction
only uses native Koszul and the existing index-raising operation. -/
private theorem coordinate_block_action (c : OpenPartialHomeomorph X SpacetimeModel)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X) {p : X} (hp : p ∈ c.source)
    (g : PseudoRiemannianMetric I₀ X)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _))
    (hgm : g.Compatible D) (ht : D.torsion = 0)
    (Q G : Matrix OrbitSlot OrbitSlot ℝ) (hQ : IsUnit Q.det) (hG : IsUnit G.det)
    (dQ dG : OrbitSlot → Matrix OrbitSlot OrbitSlot ℝ)
    (hval : ∀ i j, g.form p (coordinateField c i p) (coordinateField c j p) =
      Matrix.fromBlocks Q 0 0 G i j)
    (hfirst : ∀ a i j, g.metricRate (coordinateField c a) (coordinateField c i) (coordinateField c j) p =
      blockFirst dQ dG a i j)
    (σ μ ν : CircularSlot) :
    (mvfderiv I₀ c p (D (coordinateField c ν) p (coordinateField c μ p))) (chartIndex σ) =
      blockSymbol Q⁻¹ G⁻¹ dQ dG σ μ ν := by
  obtain ⟨b,hb,hrepr⟩ := native_chart_basis c hc hp
  have hA : ChartMetricGram.gram g p b = Matrix.fromBlocks Q 0 0 G := by
    ext i j
    change g.form p (b i) (b j) = _
    rw [hb i,hb j,hval]
  let v := D (coordinateField c ν) p (coordinateField c μ p)
  have heq (a : CircularSlot) : g.form p v (b a) =
      (1/2:ℝ)*(blockFirst dQ dG μ ν a + blockFirst dQ dG ν μ a - blockFirst dQ dG a μ ν) := by
    have h := AtlasChart.koszul c hc g D hgm ht hp (chartDirection μ)
      (chartDirection ν) (chartDirection a)
    change 2*g.form p v (coordinateField c a p) =
      g.metricRate (coordinateField c μ) (coordinateField c ν) (coordinateField c a) p +
      g.metricRate (coordinateField c ν) (coordinateField c a) (coordinateField c μ) p -
      g.metricRate (coordinateField c a) (coordinateField c μ) (coordinateField c ν) p at h
    have hsRate : g.metricRate (coordinateField c ν) (coordinateField c a) (coordinateField c μ) p =
        g.metricRate (coordinateField c ν) (coordinateField c μ) (coordinateField c a) p := by
      unfold PseudoRiemannianMetric.metricRate PseudoRiemannianMetric.pairField
      congr 2
      funext x
      exact g.symmetric x _ _
    rw [hsRate,hfirst,hfirst,hfirst] at h
    rw [hb a]
    linarith only [h]
  change (mvfderiv I₀ c p v) (chartIndex σ) = _
  rw [← hrepr]
  have raise := congrFun (ChartMetricGram.raise_components g p b v) σ
  rw [← raise,hA,inverse_blocks Q G hQ hG]
  simp only [Matrix.mulVec,dotProduct,heq]
  cases σ <;> cases μ <;> cases ν <;>
    simp [Fintype.sum_sum_type,blockFirst,blockSymbol] <;> ring


open Filter
open scoped Topology

abbrev OrbitPlane := ℝ × ℝ

/-- Split the standard four coordinates into the orbit and cyclic pairs. -/
def chartProduct : SpacetimeModel ≃L[ℝ] OrbitPlane × OrbitPlane :=
  ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).trans
    ((LinearEquiv.funCongrLeft ℝ ℝ chartIndex).trans
      ((LinearEquiv.sumArrowLequivProdArrow OrbitSlot OrbitSlot ℝ ℝ).trans
        ((LinearEquiv.finTwoArrow ℝ ℝ).prodCongr (LinearEquiv.finTwoArrow ℝ ℝ))))).toContinuousLinearEquiv



/-- Fix the two cyclic coordinates and vary only the orbit-plane coordinates. -/
def sample (a b : ℝ) (y : OrbitPlane) : SpacetimeModel := chartProduct.symm (y,(a,b))

def proj : SpacetimeModel →L[ℝ] OrbitPlane := (EuclideanSpace.proj (chartIndex (Sum.inl (0:OrbitSlot)))).prod (EuclideanSpace.proj (chartIndex (Sum.inl (1:OrbitSlot))))

def planarBasis (a : OrbitSlot) : OrbitPlane := ![(1,0),(0,1)] a

private theorem proj_single_base (a : OrbitSlot) :
    proj (chartDirection (Sum.inl a)) = planarBasis a := by
  fin_cases a <;> apply Prod.ext <;> simp [proj,planarBasis,chartDirection,chartIndex]

private theorem proj_single_cyclic (a : OrbitSlot) :
    proj (chartDirection (Sum.inr a)) = 0 := by
  apply Prod.ext <;> simp [proj,chartDirection,chartIndex]

def firstBlock (K : OrbitPlane → Matrix OrbitSlot OrbitSlot ℝ) (x : OrbitPlane) (a : OrbitSlot) : Matrix OrbitSlot OrbitSlot ℝ :=
  Matrix.of (fun i j => fderiv ℝ (fun y => K y i j) x (planarBasis a))

private theorem lift_derivative (f : OrbitPlane → ℝ) (x : SpacetimeModel) (hf : DifferentiableAt ℝ f (proj x)) (a : CircularSlot) :
    (fderiv ℝ (fun y => f (proj y)) x) (chartDirection a) =
      match a with
      | .inl b => (fderiv ℝ f (proj x)) (planarBasis b)
      | .inr _ => 0 := by
  have h : HasFDerivAt (fun y => f (proj y)) ((fderiv ℝ f (proj x)).comp proj) x :=
    hf.hasFDerivAt.comp x proj.hasFDerivAt
  rw [h.fderiv,ContinuousLinearMap.comp_apply]
  cases a <;> simp [proj_single_base,proj_single_cyclic]

private theorem block_rep_derivative (Q G : OrbitPlane → Matrix OrbitSlot OrbitSlot ℝ) (x : SpacetimeModel)
    (hQ : ∀ i j, DifferentiableAt ℝ (fun y => Q y i j) (proj x))
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) (proj x)) (a i j : CircularSlot) :
    (fderiv ℝ (fun y => Matrix.fromBlocks (Q (proj y)) 0 0 (G (proj y)) i j) x)
      (chartDirection a) = blockFirst (firstBlock Q (proj x)) (firstBlock G (proj x)) a i j := by
  cases i <;> cases j <;>
    first
    | rw [show (fun y => Matrix.fromBlocks (Q (proj y)) 0 0 (G (proj y)) _ _) =
        (fun y => Q (proj y) _ _) by rfl,lift_derivative _ x (hQ _ _)]
      cases a <;> rfl
    | rw [show (fun y => Matrix.fromBlocks (Q (proj y)) 0 0 (G (proj y)) _ _) =
        (fun y => G (proj y) _ _) by rfl,lift_derivative _ x (hG _ _)]
      cases a <;> rfl
    | cases a <;> simp [blockFirst]

private theorem coordinate_block_action_from_germ (c : OpenPartialHomeomorph X SpacetimeModel)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X) {p : X} (hp : p ∈ c.source)
    (g : PseudoRiemannianMetric I₀ X) (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _))
    (hgm : g.Compatible D) (ht : D.torsion = 0)
    (Q G : OrbitPlane → Matrix OrbitSlot OrbitSlot ℝ)
    (hQ : IsUnit (Q (proj (c p))).det) (hG : IsUnit (G (proj (c p))).det)
    (hQd : ∀ i j, DifferentiableAt ℝ (fun y => Q y i j) (proj (c p)))
    (hGd : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) (proj (c p)))
    (hrep : (fun y => Matrix.of (fun i j => g.form (c.symm y) (coordinateField c i (c.symm y))
        (coordinateField c j (c.symm y)))) =ᶠ[𝓝 (c p)]
      fun y => Matrix.fromBlocks (Q (proj y)) 0 0 (G (proj y))) (σ μ ν : CircularSlot) :
    (mvfderiv I₀ c p (D (coordinateField c ν) p (coordinateField c μ p))) (chartIndex σ) =
      blockSymbol (Q (proj (c p)))⁻¹ (G (proj (c p)))⁻¹ (firstBlock Q (proj (c p)))
        (firstBlock G (proj (c p))) σ μ ν := by
  refine coordinate_block_action c hc hp g D hgm ht _ _ hQ hG _ _ ?_ ?_ σ μ ν
  · intro i j
    have he := congrArg (fun A : Matrix CircularSlot CircularSlot ℝ => A i j) hrep.self_of_nhds
    change g.form (c.symm (c p)) (coordinateField c i (c.symm (c p))) (coordinateField c j (c.symm (c p))) = _ at he
    rwa [c.left_inv hp] at he
  · intro a i j
    have he : (fun y => g.form (c.symm y) (coordinateField c i (c.symm y)) (coordinateField c j (c.symm y))) =ᶠ[𝓝 (c p)]
        fun y => Matrix.fromBlocks (Q (proj y)) 0 0 (G (proj y)) i j := by
      filter_upwards [hrep] with y hy
      exact congrArg (fun A : Matrix CircularSlot CircularSlot ℝ => A i j) hy
    unfold PseudoRiemannianMetric.metricRate PseudoRiemannianMetric.pairField
    rw [AtlasChart.rate c hc hp]
    change (fderiv ℝ _ (c p)) (chartDirection a) = _
    rw [he.fderiv_eq]
    exact block_rep_derivative Q G (c p) hQd hGd a i j




/-- The existing linear basis constructor assembles the projected actual
connection action. This is not a second definition of a connection. -/
private def nativeSymbol (c : OpenPartialHomeomorph X SpacetimeModel)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _)) (p : X) : SpacetimeModel →L[ℝ] SpacetimeModel →L[ℝ] SpacetimeModel :=
  (chartModelBasis.constr ℝ (fun j => (chartModelBasis.constr ℝ (fun i =>
    mvfderiv I₀ c p (D (coordinateField c j) p (coordinateField c i p)))).toContinuousLinearMap)).toContinuousLinearMap

private theorem nativeSymbol_frame (c : OpenPartialHomeomorph X SpacetimeModel)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _)) (p : X) (i j : CircularSlot) :
    nativeSymbol c D p (chartDirection j) (chartDirection i) =
      mvfderiv I₀ c p (D (coordinateField c j) p (coordinateField c i p)) := by
  have hb (k : CircularSlot) : chartModelBasis k = chartDirection k := chartModelBasis_apply k
  rw [← hb j,← hb i]
  let coeff (j : CircularSlot) : SpacetimeModel →L[ℝ] SpacetimeModel :=
    (chartModelBasis.constr ℝ (fun i =>
      mvfderiv I₀ c p (D (coordinateField c j) p (coordinateField c i p)))).toContinuousLinearMap
  change (chartModelBasis.constr ℝ coeff) (chartModelBasis j) (chartModelBasis i) = _
  rw [Module.Basis.constr_basis]
  change (chartModelBasis.constr ℝ (fun k =>
    mvfderiv I₀ c p (D (coordinateField c j) p (coordinateField c k p)))) (chartModelBasis i) = _
  rw [Module.Basis.constr_basis]

private theorem native_connection_eq (c : OpenPartialHomeomorph X SpacetimeModel)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _))
    {p : X} (hp : p ∈ c.source)
    (Y : PseudoRiemannianMetric.TangentField I₀ X) (hy : MDifferentiableAt I₀ (𝓘(ℝ,SpacetimeModel)).tangent (fun q => TotalSpace.mk' SpacetimeModel q (Y q)) p) :
    D Y p = AtlasConnection.connectionFromCoefficients c (nativeSymbol c D) Y p := by
  obtain ⟨b,hb,_⟩ := native_chart_basis c hc hp
  refine AtlasConnection.operation_eq_of_frame hp D _ D.isCovariantDerivativeOn
    (AtlasConnection.connectionFromCoefficients_isCovariant c _ hc) b (coordinateField c) hb
    (fun i => AtlasChart.field_mdifferentiable c hc _ hp) ?_ Y hy
  intro i j
  obtain ⟨e,he⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc hp
  apply e.injective
  change e.toContinuousLinearMap _ = e.toContinuousLinearMap _
  rw [he,AtlasConnection.chartAction_frame c hc _ p hp]
  exact (nativeSymbol_frame c D p i j).symm

private theorem projected_covariant_action (c : OpenPartialHomeomorph X SpacetimeModel)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _))
    {p : X} (hp : p ∈ c.source)
    (Y : PseudoRiemannianMetric.TangentField I₀ X) (hy : MDifferentiableAt I₀ (𝓘(ℝ,SpacetimeModel)).tangent (fun q => TotalSpace.mk' SpacetimeModel q (Y q)) p) (i : CircularSlot) :
    mvfderiv I₀ c p (D Y p (coordinateField c i p)) =
      mvfderiv I₀ (AtlasConnection.coordinateVelocity c Y) p (coordinateField c i p) +
        nativeSymbol c D p (AtlasConnection.coordinateVelocity c Y p) (chartDirection i) := by
  rw [native_connection_eq c hc D hp Y hy]
  unfold AtlasConnection.connectionFromCoefficients
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply]
  rw [(AtlasConnection.mvfderiv_chart_isInvertible c hc hp).self_apply_inverse]
  rw [show mvfderiv I₀ c p (coordinateField c i p) = chartDirection i
      from AtlasChart.push_field c hc _ hp]



private theorem coordinate_rate_component (c : OpenPartialHomeomorph X SpacetimeModel)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X)
    {p : X} (hp : p ∈ c.source) (Y : PseudoRiemannianMetric.TangentField I₀ X)
    (hy : MDifferentiableAt I₀ (𝓘(ℝ,SpacetimeModel)).tangent
      (fun q => TotalSpace.mk' SpacetimeModel q (Y q)) p) (i σ : CircularSlot) :
    (mvfderiv I₀ (AtlasConnection.coordinateVelocity c Y) p (coordinateField c i p)) (chartIndex σ) =
      fderiv ℝ (fun y => AtlasConnection.coordinateVelocity c Y (c.symm y) (chartIndex σ)) (c p)
        (chartDirection i) := by
  let pr : SpacetimeModel →L[ℝ] ℝ := EuclideanSpace.proj (chartIndex σ)
  let H := AtlasConnection.coordinateVelocity c Y
  have hdH : MDifferentiableAt I₀ I₀ H p :=
    AtlasConnection.coordinateVelocity_mdifferentiable c hc hp Y hy
  have hpr : MDifferentiableAt I₀ 𝓘(ℝ,ℝ) pr (H p) := pr.differentiableAt.mdifferentiableAt
  have h := congrArg (fun L : TangentSpace I₀ p →L[ℝ] ℝ => L (coordinateField c i p))
    (mvfderiv_comp p hpr hdH)
  change (mvfderiv I₀ (pr ∘ H) p (coordinateField c i p)) =
    (mvfderiv I₀ pr (H p)).comp (mvfderiv I₀ H p) (coordinateField c i p) at h
  have he : mvfderiv I₀ pr (H p) = pr := by
    rw [mvfderiv_eq_fderiv,pr.fderiv]
    rfl
  rw [ContinuousLinearMap.comp_apply,he] at h
  exact h.symm.trans (AtlasChart.rate c hc hp (pr ∘ H) _)

private theorem nativeSymbol_component (c : OpenPartialHomeomorph X SpacetimeModel)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _)) (p : X) (v : SpacetimeModel) (i σ : CircularSlot) :
    nativeSymbol c D p v (chartDirection i) (chartIndex σ) =
      ∑ k : CircularSlot, v (chartIndex k) * (mvfderiv I₀ c p (D (coordinateField c k) p (coordinateField c i p))) (chartIndex σ) := by
  have hf : v = ∑ k : CircularSlot, v (chartIndex k) • chartDirection k := by
    calc
      v = ∑ k : CircularSlot, chartModelBasis.repr v k • chartModelBasis k := (chartModelBasis.sum_repr v).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [chartModelBasis_repr,chartModelBasis_apply]
  calc
    nativeSymbol c D p v (chartDirection i) (chartIndex σ) =
        nativeSymbol c D p (∑ k : CircularSlot, v (chartIndex k) • chartDirection k)
          (chartDirection i) (chartIndex σ) := by
      exact congrArg (fun x => nativeSymbol c D p x (chartDirection i) (chartIndex σ)) hf
    _ = _ := by
      simp [map_smul,nativeSymbol_frame]

private def actualCoefficient (c : OpenPartialHomeomorph X SpacetimeModel)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _))
    (p : X) (σ i j : CircularSlot) : ℝ :=
  AtlasConnection.coordinateVelocity c (CurvatureOperator.along D (coordinateField c i)
    (coordinateField c j)) p (chartIndex σ)

/-- A second native covariant derivative in the coordinate frame; the
derivative term is the ordinary chart derivative of a genuine connection
coefficient, not an independently specified jet. -/
private theorem projected_double_covariant_action (c : OpenPartialHomeomorph X SpacetimeModel)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _))
    (hreg : ∀ U : Set X, IsOpen U → ContMDiffCovariantDerivativeOn SpacetimeModel ∞ D.toFun U)
    {p : X} (hp : p ∈ c.source) (σ i j k : CircularSlot) :
    (mvfderiv I₀ c p (CurvatureOperator.along D (coordinateField c i)
      (CurvatureOperator.along D (coordinateField c j) (coordinateField c k)) p)) (chartIndex σ) =
    fderiv ℝ (fun y => actualCoefficient c D (c.symm y) σ j k) (c p)
        (chartDirection i) +
      ∑ m : CircularSlot, actualCoefficient c D p m j k * actualCoefficient c D p σ i m := by
  let Y := CurvatureOperator.along D (coordinateField c j) (coordinateField c k)
  have hk : ContMDiffOn I₀ (𝓘(ℝ,SpacetimeModel)).tangent ∞
      (fun q => TotalSpace.mk' SpacetimeModel q (coordinateField c k q)) c.source :=
    fun q hq => (AtlasChart.field_smooth c hc _ hq).contMDiffWithinAt
  have hdY : MDifferentiableAt I₀ (𝓘(ℝ,SpacetimeModel)).tangent
      (fun q => TotalSpace.mk' SpacetimeModel q (Y q)) p :=
    (CurvatureOperator.covAction_mdifferentiable D c.open_source
      (hreg c.source c.open_source) hp _ hk).clm_bundle_apply (AtlasChart.field_mdifferentiable c hc _ hp)
  have h := congrArg (fun v : SpacetimeModel => v (chartIndex σ)) (projected_covariant_action c hc D hp Y hdY i)
  change (mvfderiv I₀ c p (D Y p (coordinateField c i p))) (chartIndex σ) =
    (mvfderiv I₀ (AtlasConnection.coordinateVelocity c Y) p (coordinateField c i p)) (chartIndex σ) +
      nativeSymbol c D p (AtlasConnection.coordinateVelocity c Y p)
        (chartDirection i) (chartIndex σ) at h
  rw [coordinate_rate_component c hc hp Y hdY i σ,nativeSymbol_component] at h
  exact h



private def actualCoefficientRate (c : OpenPartialHomeomorph X SpacetimeModel)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _))
    (p : X) (a σ i j : CircularSlot) : ℝ :=
  fderiv ℝ (fun y => actualCoefficient c D (c.symm y) σ i j) (c p)
    (chartDirection a)

private theorem native_ricci_frame (c : OpenPartialHomeomorph X SpacetimeModel)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _))
    (hreg : ∀ U : Set X, IsOpen U → ContMDiffCovariantDerivativeOn SpacetimeModel ∞ D.toFun U)
    (ht : D.torsion = 0) {p : X} (hp : p ∈ c.source) (i j : CircularSlot) :
    CurvatureOperator.ricciTensor D hreg ht p (coordinateField c j p) (coordinateField c i p) =
      ∑ a : CircularSlot, (actualCoefficientRate c D p a a i j - actualCoefficientRate c D p i a a j +
        ∑ b : CircularSlot, (actualCoefficient c D p b i j * actualCoefficient c D p a a b -
          actualCoefficient c D p b a j * actualCoefficient c D p a i b)) := by
  classical
  obtain ⟨b,hb,hrepr⟩ := native_chart_basis c hc hp
  let R := CurvatureOperator.curvatureTensor D hreg ht p
  let op := ((R.flip (coordinateField c i p)).flip (coordinateField c j p)).toLinearMap
  change LinearMap.trace ℝ (TangentSpace I₀ p) op = _
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  change (∑ a : CircularSlot, LinearMap.toMatrix b b op a a) = _
  apply Finset.sum_congr rfl
  intro a _
  rw [LinearMap.toMatrix_apply,← Module.Basis.equivFun_apply,hrepr,hb a]
  change (mvfderiv I₀ c p
    (R (coordinateField c a p) (coordinateField c i p) (coordinateField c j p))) (chartIndex a) = _
  have hsm (t : CircularSlot) : ContMDiffOn I₀ (𝓘(ℝ,SpacetimeModel)).tangent ∞
      (fun q => TotalSpace.mk' SpacetimeModel q (coordinateField c t q)) c.source :=
    fun q hq => (AtlasChart.field_smooth c hc _ hq).contMDiffWithinAt
  rw [CurvatureOperator.curvatureTensor_apply D hreg ht c.open_source hp
    (coordinateField c a) (coordinateField c i) (coordinateField c j) (hsm a) (hsm i) (hsm j)]
  have hzero : CurvatureOperator.along D
      (VectorField.mlieBracket I₀ (coordinateField c a) (coordinateField c i))
      (coordinateField c j) p = 0 := by
    unfold CurvatureOperator.along
    rw [AtlasChart.field_bracket c hc _ _ hp,map_zero]
  simp only [CurvatureOperator.curvature,Pi.sub_apply,hzero,sub_zero,map_sub]
  change (mvfderiv I₀ c p (CurvatureOperator.along D (coordinateField c a)
        (CurvatureOperator.along D (coordinateField c i) (coordinateField c j)) p)) (chartIndex a) -
    (mvfderiv I₀ c p (CurvatureOperator.along D (coordinateField c i)
        (CurvatureOperator.along D (coordinateField c a) (coordinateField c j)) p)) (chartIndex a) = _
  rw [projected_double_covariant_action c hc D hreg hp a a i j,
    projected_double_covariant_action c hc D hreg hp a i a j,Finset.sum_sub_distrib]
  unfold actualCoefficientRate
  ring



def blockMetric (g : PseudoRiemannianMetric I₀ X) (c : OpenPartialHomeomorph X SpacetimeModel) (y : SpacetimeModel) :
    Matrix CircularSlot CircularSlot ℝ :=
  Matrix.of (fun i j => g.form (c.symm y) (coordinateField c i (c.symm y))
    (coordinateField c j (c.symm y)))

def blockRepresentative (Q G : OrbitPlane → Matrix OrbitSlot OrbitSlot ℝ) (y : SpacetimeModel) : Matrix CircularSlot CircularSlot ℝ :=
  Matrix.fromBlocks (Q (proj y)) 0 0 (G (proj y))

structure RegularBlocks (Q G : OrbitPlane → Matrix OrbitSlot OrbitSlot ℝ) (U : Set OrbitPlane) : Prop where
  isOpen : IsOpen U
  q_inv : ∀ u ∈ U, IsUnit (Q u).det
  g_inv : ∀ u ∈ U, IsUnit (G u).det
  q_diff : ∀ u ∈ U, ∀ i j : OrbitSlot, DifferentiableAt ℝ (fun y => Q y i j) u
  g_diff : ∀ u ∈ U, ∀ i j : OrbitSlot, DifferentiableAt ℝ (fun y => G y i j) u

private theorem projected_open {U : Set OrbitPlane} (hU : IsOpen U) {x : SpacetimeModel} (hx : proj x ∈ U) :
    ∀ᶠ y in 𝓝 x, proj y ∈ U :=
  (hU.preimage proj.continuous).mem_nhds hx

private theorem actualCoefficient_eq_symbol (g : PseudoRiemannianMetric I₀ X)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _))
    (hgm : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph X SpacetimeModel) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X)
    {Q G : OrbitPlane → Matrix OrbitSlot OrbitSlot ℝ} {U : Set OrbitPlane} (reg : RegularBlocks Q G U)
    {p : X} (hp : p ∈ c.source) (hy : proj (c p) ∈ U)
    (hrep : blockMetric g c =ᶠ[𝓝 (c p)] blockRepresentative Q G) (σ i j : CircularSlot) :
    actualCoefficient c D p σ i j =
      blockSymbol (Q (proj (c p)))⁻¹ (G (proj (c p)))⁻¹
        (firstBlock Q (proj (c p))) (firstBlock G (proj (c p))) σ i j :=
  coordinate_block_action_from_germ c hc hp g D hgm ht Q G (reg.q_inv _ hy) (reg.g_inv _ hy)
    (reg.q_diff _ hy) (reg.g_diff _ hy) hrep σ i j

private theorem actualCoefficient_eq_symbol_germ (g : PseudoRiemannianMetric I₀ X)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _))
    (hgm : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph X SpacetimeModel) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X)
    {Q G : OrbitPlane → Matrix OrbitSlot OrbitSlot ℝ} {U : Set OrbitPlane} (reg : RegularBlocks Q G U)
    {p : X} (hp : p ∈ c.source) (hy : proj (c p) ∈ U)
    (hrep : blockMetric g c =ᶠ[𝓝 (c p)] blockRepresentative Q G) (σ i j : CircularSlot) :
    (fun y => actualCoefficient c D (c.symm y) σ i j) =ᶠ[𝓝 (c p)]
      fun y => blockSymbol (Q (proj y))⁻¹ (G (proj y))⁻¹ (firstBlock Q (proj y)) (firstBlock G (proj y)) σ i j := by
  filter_upwards [hrep.eventuallyEq_nhds, c.open_target.mem_nhds (c.map_source hp), projected_open reg.isOpen hy]
    with y hrep' hyc hyU
  have hxy : c (c.symm y) = y := c.right_inv hyc
  have h := actualCoefficient_eq_symbol g D hgm ht c hc reg (c.map_target hyc)
    (by rwa [hxy]) (by rwa [hxy]) σ i j
  rwa [hxy] at h

abbrev OrbitMatrix := Matrix OrbitSlot OrbitSlot ℝ

section Inversion

open scoped Matrix.Norms.Operator

private theorem matrix_differentiableAt {q : OrbitPlane → OrbitMatrix} {p : OrbitPlane}
    (hd : ∀ i j : OrbitSlot, DifferentiableAt ℝ (fun y => q y i j) p) : DifferentiableAt ℝ q p := by
  have hrep : q = fun y => ∑ i : OrbitSlot, ∑ j : OrbitSlot, q y i j • Matrix.single i j (1 : ℝ) := by
    funext y
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using Matrix.matrix_eq_sum_single (q y)
  rw [hrep]
  exact (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
    ((hd i j).smul_const (Matrix.single i j (1 : ℝ))).hasFDerivAt).differentiableAt

private def entry (i j : OrbitSlot) : OrbitMatrix →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

private theorem fderiv_matrix_entry {q : OrbitPlane → OrbitMatrix} {p : OrbitPlane}
    (hd : DifferentiableAt ℝ q p) (v : OrbitPlane) (i j : OrbitSlot) :
    fderiv ℝ (fun x => q x i j) p v = (fderiv ℝ q p v) i j := by
  have h := ((entry i j).hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  exact DFunLike.congr_fun h v

private theorem inverse_entry_derivative (q : OrbitPlane → OrbitMatrix) {p : OrbitPlane}
    (hu : IsUnit (q p).det) (hd : ∀ i j : OrbitSlot, DifferentiableAt ℝ (fun y => q y i j) p)
    (a i j : OrbitSlot) :
    DifferentiableAt ℝ (fun y => (q y)⁻¹ i j) p ∧
    fderiv ℝ (fun y => (q y)⁻¹ i j) p (planarBasis a) =
      -((q p)⁻¹ * firstBlock q p a * (q p)⁻¹) i j := by
  have hq := matrix_differentiableAt hd
  obtain ⟨uq,huq⟩ := (Matrix.isUnit_iff_isUnit_det (q p)).mpr hu
  have hu_inv : (↑uq⁻¹ : OrbitMatrix) = (q p)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse,← huq,Ring.inverse_unit]
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) uq
  rw [huq,hu_inv] at hi
  have hi := hi.comp p hq.hasFDerivAt
  have hrep : (Ring.inverse ∘ q) = fun y => (q y)⁻¹ :=
    funext fun y => (Matrix.nonsing_inv_eq_ringInverse _).symm
  rw [hrep] at hi
  refine ⟨((entry i j).hasFDerivAt.comp p hi).differentiableAt,?_⟩
  rw [fderiv_matrix_entry hi.differentiableAt,hi.fderiv,ContinuousLinearMap.comp_apply,
    neg_apply,ContinuousLinearMap.mulLeftRight_apply]
  have hx : (fderiv ℝ q p) (planarBasis a) = firstBlock q p a := by
    ext m n
    exact (fderiv_matrix_entry hq (planarBasis a) m n).symm
  rw [hx,Matrix.neg_apply]

end Inversion



def secondBlock (G : OrbitPlane → OrbitMatrix) (p : OrbitPlane) (a b : OrbitSlot) : OrbitMatrix :=
  Matrix.of (fun i j => fderiv ℝ (fun y => firstBlock G y b i j) p (planarBasis a))

def cyclicCoefficientRate (iq : OrbitMatrix) (dq dG : OrbitSlot → OrbitMatrix) (ddG : OrbitSlot → OrbitSlot → OrbitMatrix)
    (i j : OrbitSlot) : CircularSlot → CircularSlot → ℝ
  | .inl a, .inl b => -(1/2:ℝ) * ∑ m, (-(iq * dq a * iq) b m * dG m i j + iq b m * ddG a m i j)
  | _, _ => 0

private theorem derivative_cyclic_coefficient (Q G : OrbitPlane → OrbitMatrix) {x : SpacetimeModel}
    (hq : IsUnit (Q (proj x)).det)
    (hqdiff : ∀ i j : OrbitSlot, DifferentiableAt ℝ (fun y => Q y i j) (proj x))
    (hGfirst : ∀ m i j : OrbitSlot, DifferentiableAt ℝ (fun y => firstBlock G y m i j) (proj x))
    (a b i j : OrbitSlot) :
    fderiv ℝ (fun y => blockSymbol (Q (proj y))⁻¹ (G (proj y))⁻¹
      (firstBlock Q (proj y)) (firstBlock G (proj y)) (.inl b) (.inr i) (.inr j)) x
      (chartDirection (.inl a : CircularSlot)) =
      cyclicCoefficientRate (Q (proj x))⁻¹ (firstBlock Q (proj x)) (firstBlock G (proj x))
        (secondBlock G (proj x)) i j (.inl a) (.inl b) := by
  let y := proj x
  let A (m : OrbitSlot) (z : OrbitPlane) := (Q z)⁻¹ b m
  let B (m : OrbitSlot) (z : OrbitPlane) := firstBlock G z m i j
  let P (m : OrbitSlot) : OrbitPlane → ℝ := fun z => A m z * B m z
  let S₀ : OrbitPlane → ℝ := fun z => ∑ m : OrbitSlot, P m z
  have hA (m : OrbitSlot) : DifferentiableAt ℝ (A m) y := (inverse_entry_derivative Q hq hqdiff a b m).1
  have hB (m : OrbitSlot) : DifferentiableAt ℝ (B m) y := hGfirst m i j
  have hP (m : OrbitSlot) : DifferentiableAt ℝ (P m) y := (hA m).mul (hB m)
  have hS : DifferentiableAt ℝ S₀ y :=
    (HasFDerivAt.fun_sum fun m _ => (hP m).hasFDerivAt).differentiableAt
  let C : OrbitPlane → ℝ := fun v => -(1/2:ℝ) * S₀ v
  have hC : DifferentiableAt ℝ C y := hS.const_mul _
  change fderiv ℝ (fun z => C (proj z)) x (chartDirection (Sum.inl a)) = _
  rw [lift_derivative C x hC (Sum.inl a)]
  change (fderiv ℝ (fun v => -(1/2:ℝ) * S₀ v) y) (planarBasis a) = _
  rw [(hS.hasFDerivAt.const_mul (-(1/2:ℝ))).fderiv]
  change -(1/2:ℝ) * (fderiv ℝ S₀ y) (planarBasis a) = _
  unfold S₀
  rw [fderiv_fun_sum (fun m _ => hP m),sum_apply]
  change -(1/2:ℝ) * (∑ m : OrbitSlot, (fderiv ℝ (P m) y) (planarBasis a)) = _
  unfold cyclicCoefficientRate
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  unfold P
  rw [fderiv_fun_mul (hA m) (hB m)]
  change A m y * (fderiv ℝ (B m) y) (planarBasis a) +
      B m y * (fderiv ℝ (A m) y) (planarBasis a) = _
  rw [(inverse_entry_derivative Q hq hqdiff a b m).2]
  change (Q y)⁻¹ b m * secondBlock G y a m i j +
    firstBlock G y m i j * -((Q y)⁻¹ * firstBlock Q y a * (Q y)⁻¹) b m = _
  ring

private theorem actualCyclicRate (g : PseudoRiemannianMetric I₀ X)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _))
    (hgm : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph X SpacetimeModel) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X)
    {Q G : OrbitPlane → OrbitMatrix} {U : Set OrbitPlane} (reg : RegularBlocks Q G U)
    {p : X} (hp : p ∈ c.source) (hy : proj (c p) ∈ U)
    (hrep : blockMetric g c =ᶠ[𝓝 (c p)] blockRepresentative Q G)
    (hGfirst : ∀ m i j : OrbitSlot, DifferentiableAt ℝ (fun y => firstBlock G y m i j) (proj (c p)))
    (a : CircularSlot) (i j : OrbitSlot) :
    actualCoefficientRate c D p a a (.inr i) (.inr j) =
      cyclicCoefficientRate (Q (proj (c p)))⁻¹ (firstBlock Q (proj (c p))) (firstBlock G (proj (c p)))
        (secondBlock G (proj (c p))) i j a a := by
  unfold actualCoefficientRate
  rw [(actualCoefficient_eq_symbol_germ g D hgm ht c hc reg hp hy hrep a (.inr i) (.inr j)).fderiv_eq]
  cases a with
  | inl a => exact derivative_cyclic_coefficient Q G (reg.q_inv _ hy) (reg.q_diff _ hy) hGfirst a a i j
  | inr a => simp [blockSymbol,cyclicCoefficientRate]

private theorem zeroCyclicRate (g : PseudoRiemannianMetric I₀ X)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _))
    (hgm : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph X SpacetimeModel) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X)
    {Q G : OrbitPlane → OrbitMatrix} {U : Set OrbitPlane} (reg : RegularBlocks Q G U)
    {p : X} (hp : p ∈ c.source) (hy : proj (c p) ∈ U)
    (hrep : blockMetric g c =ᶠ[𝓝 (c p)] blockRepresentative Q G)
    (a : CircularSlot) (i j : OrbitSlot) :
    actualCoefficientRate c D p (.inr j) a a (.inr i) = 0 := by
  unfold actualCoefficientRate
  rw [(actualCoefficient_eq_symbol_germ g D hgm ht c hc reg hp hy hrep a a (.inr i)).fderiv_eq]
  cases a <;> simp [blockSymbol]


open Matrix
def sym2 (a b c : ℝ) : OrbitMatrix := !![a,b;b,c]

/-- The orbit Levi-Civita symbol is the base block of the same circular symbol. -/
def baseΓ (iq : OrbitMatrix) (dq : OrbitSlot → OrbitMatrix) (c a b : OrbitSlot) : ℝ :=
  blockSymbol iq 0 dq 0 (.inl c) (.inl a) (.inl b)

def ricCyclic (iq ig : OrbitMatrix) (dq dG : OrbitSlot → OrbitMatrix) (ddG : OrbitSlot → OrbitSlot → OrbitMatrix) (i j : OrbitSlot) : ℝ :=
  (∑ a : CircularSlot, cyclicCoefficientRate iq dq dG ddG i j a a) +
    ∑ a : CircularSlot, ∑ b : CircularSlot,
      (blockSymbol iq ig dq dG a a b * blockSymbol iq ig dq dG b (.inr i) (.inr j) -
      blockSymbol iq ig dq dG a (.inr j) b * blockSymbol iq ig dq dG b a (.inr i))

def covHess (iq : OrbitMatrix) (dq dG : OrbitSlot → OrbitMatrix) (ddG : OrbitSlot → OrbitSlot → OrbitMatrix) (a b : OrbitSlot) : OrbitMatrix :=
  ddG a b - ∑ c, baseΓ iq dq c a b • dG c

private def reducedRicci (iq ig : OrbitMatrix) (dq dG : OrbitSlot → OrbitMatrix) (ddG : OrbitSlot → OrbitSlot → OrbitMatrix) (i j : OrbitSlot) : ℝ :=
  ∑ a, ∑ b, iq a b * (-(covHess iq dq dG ddG a b i j)/2 -
    (ig*dG a).trace*dG b i j/4 + (dG a * ig * dG b) i j/2)

private theorem cyclic_reduction_sym (q₀ q₁ q₂ g₀ g₁ g₂ : ℝ)
    (u₀ u₁ u₂ v₀ v₁ v₂ a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) (ddG : OrbitSlot → OrbitSlot → OrbitMatrix) (i j : OrbitSlot) :
    let iq := sym2 q₀ q₁ q₂
    let ig := sym2 g₀ g₁ g₂
    let dq := ![sym2 u₀ u₁ u₂,sym2 v₀ v₁ v₂]
    let dG := ![sym2 a₀ a₁ a₂,sym2 b₀ b₁ b₂]
    ricCyclic iq ig dq dG ddG i j = reducedRicci iq ig dq dG ddG i j := by
  dsimp only
  fin_cases i <;> fin_cases j <;>
    simp [ricCyclic,cyclicCoefficientRate,blockSymbol,baseΓ,reducedRicci,covHess,
      Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.mul_apply,Matrix.trace,sym2] <;> ring


def traceFormula (iq ig : OrbitMatrix) (dq dG : OrbitSlot → OrbitMatrix) (ddG : OrbitSlot → OrbitSlot → OrbitMatrix) : ℝ :=
  ∑ a, ∑ b, iq a b * (-(ig * covHess iq dq dG ddG a b).trace/2 -
    (ig*dG a).trace*(ig*dG b).trace/4 +
    (ig*dG a * ig*dG b).trace/2)

/-- Exact contraction of the block-algebra reduction by the inverse Killing
Gram matrix; no Weyl radius is a coordinate at this stage. -/
theorem cyclic_trace_reduction_sym (q₀ q₁ q₂ g₀ g₁ g₂ : ℝ)
    (u₀ u₁ u₂ v₀ v₁ v₂ a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) (ddG : OrbitSlot → OrbitSlot → OrbitMatrix) :
    let iq := sym2 q₀ q₁ q₂
    let ig := sym2 g₀ g₁ g₂
    let dq := ![sym2 u₀ u₁ u₂,sym2 v₀ v₁ v₂]
    let dG := ![sym2 a₀ a₁ a₂,sym2 b₀ b₁ b₂]
    (ig * Matrix.of (ricCyclic iq ig dq dG ddG)).trace = traceFormula iq ig dq dG ddG := by
  intro iq ig dq dG
  have hc : Matrix.of (ricCyclic iq ig dq dG ddG) =
      Matrix.of (reducedRicci iq ig dq dG ddG) := by
    ext i j
    exact cyclic_reduction_sym q₀ q₁ q₂ g₀ g₁ g₂ u₀ u₁ u₂ v₀ v₁ v₂ a₀ a₁ a₂ b₀ b₁ b₂ ddG i j
  rw [hc]
  simp [traceFormula,reducedRicci,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem blockFirst_symm {Q : OrbitPlane → OrbitMatrix} {U : Set OrbitPlane} (hU : IsOpen U)
    (hSym : ∀ y ∈ U, ∀ i j : OrbitSlot, Q y i j = Q y j i)
    {y : OrbitPlane} (hy : y ∈ U) (a i j : OrbitSlot) :
    firstBlock Q y a i j = firstBlock Q y a j i := by
  have hev : (fun z => Q z i j) =ᶠ[𝓝 y] fun z => Q z j i := by
    filter_upwards [hU.mem_nhds hy] with z hz using hSym z hz i j
  change fderiv ℝ _ y (planarBasis a) = fderiv ℝ _ y (planarBasis a)
  rw [hev.fderiv_eq]

private theorem blockSecond_symm {Q : OrbitPlane → OrbitMatrix} {U : Set OrbitPlane} (hU : IsOpen U)
    (hSym : ∀ y ∈ U, ∀ i j : OrbitSlot, Q y i j = Q y j i)
    {y : OrbitPlane} (hy : y ∈ U) (a b i j : OrbitSlot) :
    secondBlock Q y a b i j = secondBlock Q y a b j i := by
  have hev : (fun z => firstBlock Q z b i j) =ᶠ[𝓝 y] fun z => firstBlock Q z b j i := by
    filter_upwards [hU.mem_nhds hy] with z hz using blockFirst_symm hU hSym hz b i j
  change fderiv ℝ _ y (planarBasis a) = fderiv ℝ _ y (planarBasis a)
  rw [hev.fderiv_eq]

theorem native_ricci_cyclic (g : PseudoRiemannianMetric I₀ X)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _))
    (hgm : g.Compatible D) (ht : D.torsion = 0)
    (hreg : ∀ U : Set X, IsOpen U → ContMDiffCovariantDerivativeOn SpacetimeModel ∞ D.toFun U)
    (c : OpenPartialHomeomorph X SpacetimeModel) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X)
    {Q G : OrbitPlane → OrbitMatrix} {U : Set OrbitPlane} (reg : RegularBlocks Q G U)
    {p : X} (hp : p ∈ c.source) (hy : proj (c p) ∈ U)
    (hrep : blockMetric g c =ᶠ[𝓝 (c p)] blockRepresentative Q G)
    (hGsym : ∀ y ∈ U, ∀ i j : OrbitSlot, G y i j = G y j i)
    (hGfirst : ∀ m i j : OrbitSlot, DifferentiableAt ℝ (fun y => firstBlock G y m i j) (proj (c p)))
    (i j : OrbitSlot) :
    CurvatureOperator.ricciTensor D hreg ht p (coordinateField c (.inr i) p)
      (coordinateField c (.inr j) p) =
      ricCyclic (Q (proj (c p)))⁻¹ (G (proj (c p)))⁻¹
        (firstBlock Q (proj (c p))) (firstBlock G (proj (c p))) (secondBlock G (proj (c p))) i j := by
  let y := proj (c p)
  let iq := (Q y)⁻¹
  let ig := (G y)⁻¹
  let dq := firstBlock Q y
  let dG := firstBlock G y
  let ddG := secondBlock G y
  have hS (a i j : OrbitSlot) : dG a i j = dG a j i := blockFirst_symm reg.isOpen hGsym hy _ _ _
  have hS' (a b i j : OrbitSlot) : ddG a b i j = ddG a b j i := blockSecond_symm reg.isOpen hGsym hy _ _ _ _
  have hΓ (σ : CircularSlot) : blockSymbol iq ig dq dG σ (.inr j) (.inr i) =
      blockSymbol iq ig dq dG σ (.inr i) (.inr j) := by
    cases σ with
    | inr s => rfl
    | inl s =>
      change -(1/2:ℝ) * (∑ a : OrbitSlot, iq s a * dG a j i) = -(1/2:ℝ) * (∑ a : OrbitSlot, iq s a * dG a i j)
      exact congrArg (fun x : ℝ => -(1/2:ℝ)*x) (Finset.sum_congr rfl fun a _ => by rw [hS a j i])
  have hdot (a : CircularSlot) : cyclicCoefficientRate iq dq dG ddG j i a a =
      cyclicCoefficientRate iq dq dG ddG i j a a := by
    cases a with
    | inr a => rfl
    | inl a =>
      change -(1/2:ℝ) * (∑ k : OrbitSlot, (-(iq * dq a * iq) a k * dG k j i + iq a k * ddG a k j i)) =
        -(1/2:ℝ) * (∑ k : OrbitSlot, (-(iq * dq a * iq) a k * dG k i j + iq a k * ddG a k i j))
      apply congrArg (fun x : ℝ => -(1/2:ℝ)*x)
      exact Finset.sum_congr rfl fun k _ => by rw [hS k j i,hS' a k j i]
  have hC (σ μ ν : CircularSlot) : actualCoefficient c D p σ μ ν = blockSymbol iq ig dq dG σ μ ν :=
    actualCoefficient_eq_symbol g D hgm ht c hc reg hp hy hrep σ μ ν
  have hRate (a : CircularSlot) : actualCoefficientRate c D p a a (.inr j) (.inr i) =
      cyclicCoefficientRate iq dq dG ddG i j a a :=
    (actualCyclicRate g D hgm ht c hc reg hp hy hrep hGfirst a j i).trans (hdot a)
  rw [native_ricci_frame c hc D hreg ht hp]
  unfold ricCyclic
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [hRate a,zeroCyclicRate g D hgm ht c hc reg hp hy hrep a i j,sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [hC b (.inr j) (.inr i),hC a a b,hC b a (.inr i),hC a (.inr j) b,hΓ b]
  ring



/-- Circular block invariance gives actual Killing fields on the chart,
not just independence of formal coefficient functions. -/
theorem circular_coordinate_isKillingOn (g : PseudoRiemannianMetric I₀ X)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _))
    (hgm : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph X SpacetimeModel) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X)
    {Q G : OrbitPlane → OrbitMatrix} {U : Set OrbitPlane} (reg : RegularBlocks Q G U)
    {W : Set X} (hW : W ⊆ c.source) (hproj : ∀ p ∈ W, proj (c p) ∈ U)
    (hrep : ∀ p ∈ W, blockMetric g c =ᶠ[𝓝 (c p)] blockRepresentative Q G) (k : OrbitSlot) :
    g.IsIntrinsicKillingOn (coordinateField c (.inr k)) W := by
  let K := coordinateField c (.inr k)
  have hK (p : X) (hp : p ∈ W) : MDifferentiableAt I₀ (𝓘(ℝ,SpacetimeModel)).tangent
      (fun q => TotalSpace.mk' SpacetimeModel q (K q)) p :=
    AtlasChart.field_mdifferentiable c hc _ (hW hp)
  apply (g.isIntrinsicKillingOn_iff_deformation D hgm ht K W hK).mpr
  intro p hp
  obtain ⟨b,hb,_⟩ := native_chart_basis c hc (hW hp)
  have hframe (i j : CircularSlot) : g.deformation D K p (b i) (b j) = 0 := by
    rw [hb i,hb j,←g.lieMetric_eq_deformation D hgm ht K _ _ p (hK p hp)
      (AtlasChart.field_mdifferentiable c hc _ (hW hp))
      (AtlasChart.field_mdifferentiable c hc _ (hW hp))]
    unfold PseudoRiemannianMetric.lieMetric K
    rw [AtlasChart.field_bracket c hc _ _ (hW hp),AtlasChart.field_bracket c hc _ _ (hW hp)]
    simp only [map_zero,_root_.zero_apply,sub_zero]
    unfold PseudoRiemannianMetric.metricRate PseudoRiemannianMetric.pairField
    rw [AtlasChart.rate c hc (hW hp)]
    have he : (fun y => g.form (c.symm y) (coordinateField c i (c.symm y)) (coordinateField c j (c.symm y))) =ᶠ[𝓝 (c p)]
        fun y => blockRepresentative Q G y i j := by
      filter_upwards [hrep p hp] with y hy
      exact congrArg (fun A : Matrix CircularSlot CircularSlot ℝ => A i j) hy
    rw [he.fderiv_eq]
    exact block_rep_derivative Q G (c p) (reg.q_diff _ (hproj p hp)) (reg.g_diff _ (hproj p hp))
      (.inr k) i j
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro i
  apply ContinuousLinearMap.coe_injective
  exact b.ext (hframe i)

end
end TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
