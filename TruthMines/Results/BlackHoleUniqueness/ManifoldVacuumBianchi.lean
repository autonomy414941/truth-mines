module

public import TruthMines.Results.BlackHoleUniqueness.IntrinsicVacuumRealization
public import TruthMines.Results.BlackHoleUniqueness.DifferentialBianchi4
public import TruthMines.Core.Geometry.Lorentzian.CurvatureDivergence
public import TruthMines.Results.BlackHoleUniqueness.ManifoldCurvatureDerivative
import TruthMines.Core.Geometry.Lorentzian.CurvatureDerivativeTensorial

/-!
# Source-free differential Bianchi equation of genuine vacuum curvature

The target traces the endomorphism made from the actual manifold connection and
three arbitrary smooth field germs. The goal is not a coordinate-only equation
or a statement about an independent Weyl field.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldCurvature
open TruthMines.BlackHoleUniqueness.ManifoldVacuum

namespace TruthMines.BlackHoleUniqueness.ManifoldVacuumBianchi
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

theorem nativeVacuumInEveryChart (g : LorentzianMetric I₄ M) (hv : g.IsVacuum)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) :
    SatisfiesEinsteinVacuum4 (metricInChart4 g.toPseudoRiemannianMetric c) c.target := by
  obtain ⟨D,hg,ht,hs,hr⟩ := hv
  refine ⟨c.open_target,?_,?_,?_⟩
  · intro i j z hz
    exact (metricInChart4_contDiffAt g.toPseudoRiemannianMetric c hc i j hz).contDiffWithinAt
  · intro z hz
    simpa only [c.right_inv hz] using chart_has_lorentzian_signature g c hc (c.map_target hz)
  · intro z hz b k
    have h := ricciTensor4_chart g.toPseudoRiemannianMetric D hg ht c hc (c.map_target hz) b k
    rw [c.right_inv hz,hr (c.symm z)] at h
    exact h.symm

/-- Source-free physical Riemann curvature for the given metric: the universal
open-set test is on one compatible torsion-free Levi–Civita connection and
uses no coordinate frame. -/
def HasSourceFreeCurvature4 (g : LorentzianMetric I₄ M) : Prop :=
  ∃ D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _),
    g.toPseudoRiemannianMetric.Compatible D ∧ ∃ ht : D.torsion = 0,
    ∃ hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U,
      (∀ p : M, ricciTensor D hs ht p = 0) ∧
      ∀ U : Set M, IsOpen U → ∀ p ∈ U,
        ∀ X Y Z : PseudoRiemannianMetric.TangentField I₄ M,
          ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (X q)) U →
          ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (Y q)) U →
          ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (Z q)) U →
          curvatureDivergence D hs ht X Y Z p = 0

/-- Every true four-dimensional vacuum metric has one compatible torsion-free
connection whose actual curvature has identically vanishing divergence, tested
against arbitrary smooth vector field germs on any open set. -/
def VacuumDifferentialBianchi4.{u} : Prop :=
  ∀ {N : Type u} [TopologicalSpace N] [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N]
    (g : LorentzianMetric I₄ N), g.IsVacuum → HasSourceFreeCurvature4 g

/-- A tensorial expression vanishes on all differentiable fields if it
vanishes on the true chart basis at the point. -/
theorem tensorial_zero_of_chart_frame {A : Type*} [AddCommGroup A] [Module ℝ A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℝ A]
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {p : M} (hp : p ∈ c.source) (Φ : PseudoRiemannianMetric.TangentField I₄ M → A)
    (hΦ : TensorialAt I₄ Vec4 Φ p)
    (hz : ∀ n : Fin 4, Φ (AtlasChart.field c (basisVec4 n)) = 0)
    (X : PseudoRiemannianMetric.TangentField I₄ M)
    (hX : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (X q)) p) : Φ X = 0 := by
  let L := TensorialAt.mkHom Φ p hΦ
  have applyX : L (X p) = Φ X := TensorialAt.mkHom_apply hΦ hX
  rw [← applyX,ManifoldCurvatureDerivative.chartFrameExpansion c hc hp (X p),map_sum]
  apply Finset.sum_eq_zero
  intro n _
  have e : L (AtlasChart.field c (basisVec4 n) p) = Φ (AtlasChart.field c (basisVec4 n)) :=
    TensorialAt.mkHom_apply hΦ (AtlasChart.field_mdifferentiable c hc (basisVec4 n) hp)
  rw [map_smul,e,hz,smul_zero]

private theorem trace_tensorial {p : M}
    (Ψ : PseudoRiemannianMetric.TangentField I₄ M → TangentSpace I₄ p →L[ℝ] TangentSpace I₄ p)
    (hΨ : TensorialAt I₄ Vec4 Ψ p) :
    TensorialAt I₄ Vec4 (fun X => LinearMap.trace ℝ (TangentSpace I₄ p) (Ψ X).toLinearMap) p := by
  constructor
  · intro f X hf hX
    rw [hΨ.smul hf hX]
    exact map_smul (LinearMap.trace ℝ (TangentSpace I₄ p)) (f p) (Ψ X).toLinearMap
  · intro X Y hX hY
    rw [hΨ.add hX hY]
    exact map_add (LinearMap.trace ℝ (TangentSpace I₄ p)) (Ψ X).toLinearMap (Ψ Y).toLinearMap

/-- Source-free curvature for the *supplied* physical connection. A caller
already carrying the Levi–Civita connection can use this result directly,
without replacing its curvature with another existential witness. -/
theorem curvatureDivergence_eq_zero_of_ricciFlat (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hg : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (hRic : ∀ q : M, ricciTensor D hs ht q = 0)
    {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U) (X Y Z : PseudoRiemannianMetric.TangentField I₄ M)
    (hX : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (X q)) U)
    (hY : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (Y q)) U)
    (hZ : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (Z q)) U) :
    curvatureDivergence D hs ht X Y Z p = 0 := by
  let reg := leviCivita_contMDiffOn g.toPseudoRiemannianMetric D hg ht
  let c := chartAt Vec4 p
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have cp : p ∈ c.source := mem_chart_source Vec4 p
  let s := fun a : Fin 4 => AtlasChart.field c (basisVec4 a)
  let DS (A : PseudoRiemannianMetric.TangentField I₄ M) :=
    MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (A q)) p
  have d (i : Fin 4) : DS (s i) := AtlasChart.field_mdifferentiable c hc _ cp
  have dx : DS X := ((hX p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp)
  have dy : DS Y := ((hY p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp)
  have dz : DS Z := ((hZ p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp)
  have vchart := nativeVacuumInEveryChart g (show g.IsVacuum from ⟨D,hg,ht,reg,hRic⟩) c hc
  have nat (i j k : Fin 4) : curvatureDivergence D reg ht (s i) (s j) (s k) p = 0 :=
    (ManifoldCurvatureDerivative.curvatureDivergence_chart_frame g.toPseudoRiemannianMetric D hg ht c hc cp k i j).trans
      (DifferentialBianchi4.vacuumDivergence vchart (c.map_source cp) k i j)
  have gr := ManifoldCurvatureDerivative.riemannOnFields_mdifferentiableAt g.toPseudoRiemannianMetric D hg ht c hc cp
  refine tensorial_zero_of_chart_frame c hc cp (fun A => curvatureDivergence D reg ht A Y Z p)
    (trace_tensorial _ (covariantCurvatureEndomorphism_tensorial_first D reg ht gr Y Z dy dz)) ?_ X dx
  intro i
  refine tensorial_zero_of_chart_frame c hc cp (fun A => curvatureDivergence D reg ht (s i) A Z p)
    (trace_tensorial _ (covariantCurvatureEndomorphism_tensorial_second D reg ht gr (s i) Z (d i) dz)) ?_ Y dy
  intro j
  refine tensorial_zero_of_chart_frame c hc cp (fun A => curvatureDivergence D reg ht (s i) (s j) A p)
    (trace_tensorial _ (covariantCurvatureEndomorphism_tensorial_third D reg ht gr (s i) (s j) (d i) (d j))) ?_ Z dz
  exact nat i j

/-- The curvature of an arbitrary genuine four-dimensional vacuum metric is
source-free. No Bianchi or divergence assumption is made on its connection. -/
theorem vacuumDifferentialBianchi4_holds.{u} : VacuumDifferentialBianchi4.{u} := by
  intro N _ _ _ g hv
  obtain ⟨D,hg,ht,hs,hRic⟩ := hv
  refine ⟨D,hg,ht,hs,hRic,?_⟩
  intro U o p hp X Y Z hX hY hZ
  exact curvatureDivergence_eq_zero_of_ricciFlat g D hg ht hs hRic o hp X Y Z hX hY hZ

end TruthMines.BlackHoleUniqueness.ManifoldVacuumBianchi
