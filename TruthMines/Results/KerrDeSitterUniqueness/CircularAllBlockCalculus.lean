module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.CircularRicci
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All Ricci blocks in a circular chart
The horizontal Einstein equations require the full circular-coordinate
Ricci formula rather than just the cyclic reduction. The actual native
atlas chart and metric connection are used throughout. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter
open scoped Manifold ContDiff Matrix BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.CircularAllBlock
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

def blockFirst (dQ dG : OrbitSlot → Matrix OrbitSlot OrbitSlot ℝ) : CircularSlot → Matrix CircularSlot CircularSlot ℝ
  | .inl a => Matrix.fromBlocks (dQ a) 0 0 (dG a)
  | .inr _ => 0

theorem inverse_blocks (Q G : Matrix OrbitSlot OrbitSlot ℝ) (hQ : IsUnit Q.det) (hG : IsUnit G.det) :
    (Matrix.fromBlocks Q 0 0 G)⁻¹ = Matrix.fromBlocks Q⁻¹ 0 0 G⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.fromBlocks_multiply, Matrix.nonsing_inv_mul _ hQ, Matrix.nonsing_inv_mul _ hG]
  simp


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

private theorem proj_single_base (a : OrbitSlot) :
    proj (chartDirection (Sum.inl a)) = planarBasis a := by
  fin_cases a <;> apply Prod.ext <;> simp [proj,planarBasis,chartDirection,chartIndex]

private theorem proj_single_cyclic (a : OrbitSlot) :
    proj (chartDirection (Sum.inr a)) = 0 := by
  apply Prod.ext <;> simp [proj,chartDirection,chartIndex]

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

private abbrev actualCoefficient :=
  AtlasChart.connectionCoefficient (X := X) chartModelBasis

private abbrev actualCoefficientRate :=
  AtlasChart.connectionCoefficientRate (X := X) chartModelBasis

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
        (firstBlock Q (proj (c p))) (firstBlock G (proj (c p))) σ i j := by
  simpa only [actualCoefficient,AtlasChart.connectionCoefficient,chartModelBasis_apply,
    chartModelBasis_repr,AtlasConnection.coordinateVelocity,CurvatureOperator.along] using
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

theorem inverse_entry_derivative (q : OrbitPlane → OrbitMatrix) {p : OrbitPlane}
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
def orbitBlockChristoffel (Q G : OrbitPlane → OrbitMatrix) (p : OrbitPlane)
    (a i j : CircularSlot) : ℝ :=
  blockSymbol (Q p)⁻¹ (G p)⁻¹ (firstBlock Q p) (firstBlock G p) a i j

/-- A coordinate derivative of an orbit function. Its cyclic derivatives
vanish, since the underlying representative factors through the orbit plane. -/
def orbitSlotDerivative (a : CircularSlot) (f : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  match a with
  | .inl b => fderiv ℝ f p (planarBasis b)
  | .inr _ => 0

/-- All entries of the actual spacetime Ricci tensor in a circular chart.
The derivatives are on the two-dimensional orbit plane. In particular the
horizontal entries retain the trace-free Einstein equations, which cannot
simply be inferred from the determinant and the cyclic trace. -/
theorem native_ricci_all_blocks (g : PseudoRiemannianMetric I₀ X)
    (D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X → Type _))
    (hgm : g.Compatible D) (ht : D.torsion = 0)
    (hreg : ∀ U : Set X, IsOpen U → ContMDiffCovariantDerivativeOn SpacetimeModel ∞ D.toFun U)
    (c : OpenPartialHomeomorph X SpacetimeModel) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X)
    {Q G : OrbitPlane → OrbitMatrix} {U : Set OrbitPlane} (reg : RegularBlocks Q G U)
    {p : X} (hp : p ∈ c.source) (hy : proj (c p) ∈ U)
    (hrep : blockMetric g c =ᶠ[𝓝 (c p)] blockRepresentative Q G)
    (hd : ∀ a i j, DifferentiableAt ℝ (fun y=>orbitBlockChristoffel Q G y a i j) (proj (c p)))
    (i j : CircularSlot) :
    let y:=proj (c p)
    let C:=orbitBlockChristoffel Q G
    CurvatureOperator.ricciTensor D hreg ht p (coordinateField c j p) (coordinateField c i p) =
      ∑ a, (orbitSlotDerivative a (fun x=>C x a i j) y -
        orbitSlotDerivative i (fun x=>C x a a j) y +
        ∑ b, (C y b i j*C y a a b-C y b a j*C y a i b)) := by
  dsimp only
  have hC (a b k : CircularSlot) :
      AtlasChart.connectionCoefficient chartModelBasis c D p a b k =
        orbitBlockChristoffel Q G (proj (c p)) a b k :=
    actualCoefficient_eq_symbol g D hgm ht c hc reg hp hy hrep a b k
  have dC (r a b k : CircularSlot) :
      AtlasChart.connectionCoefficientRate chartModelBasis c D p r a b k =
        orbitSlotDerivative r (fun y=>orbitBlockChristoffel Q G y a b k) (proj (c p)) := by
    unfold AtlasChart.connectionCoefficientRate
    rw [chartModelBasis_apply]
    rw [(actualCoefficient_eq_symbol_germ g D hgm ht c hc reg hp hy hrep a b k).fderiv_eq]
    exact lift_derivative (fun y=>orbitBlockChristoffel Q G y a b k) (c p) (hd a b k) r
  have hh:=AtlasChart.ricciTensor_basis chartModelBasis c hc D hreg ht hp i j
  simp only [chartModelBasis_apply] at hh
  rw [hh]
  simp only [dC,hC]


end TruthMines.Results.KerrDeSitterUniqueness.CircularAllBlock
