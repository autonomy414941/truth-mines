module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.WeylOrbitChart
public import TruthMines.Core.Geometry.Lorentzian.Ernst.OrbitChartLift
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Genuine local Weyl coordinates and the conformal orbit metric

This is part of the local Weyl reduction for stationary-axisymmetric vacuum metrics.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Bundle Set
open TruthMines.Core.Geometry.Lorentzian.Ernst

open Filter


namespace TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

noncomputable section
open TruthMines.Core.Geometry.Lorentzian.Ernst.WeylAreaDerivatives TruthMines.Core.Geometry.Lorentzian.Ernst.WeylCoordinatesAux
open TruthMines.Core.Geometry.Lorentzian.Ernst
open scoped Topology ContDiff

private theorem first_sqrt_entry {f : OrbitPlane → ℝ} {p : OrbitPlane} (hf : DifferentiableAt ℝ f p)
    (hn : f p ≠ 0) (a : OrbitSlot) :
    first (fun y => √(f y)) a p = first f a p/(2*√(f p)) := by
  unfold first TruthMines.Core.Geometry.Lorentzian.Ernst.directional
  rw [(hf.hasFDerivAt.sqrt hn).fderiv]
  simp [div_eq_mul_inv,mul_comm]

private theorem first_div_entry {f g : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hn : g p ≠ 0) (a : OrbitSlot) :
    first (fun y => f y/g y) a p = (first f a p*g p-f p*first g a p)/(g p)^2 := by
  have hi : HasFDerivAt (fun y => (g y)⁻¹) ((-((g p)^2)⁻¹) • fderiv ℝ g p) p :=
    (hasDerivAt_inv hn).comp_hasFDerivAt p hg.hasFDerivAt
  have hei : first (fun y => (g y)⁻¹) a p = (-((g p)^2)⁻¹)*first g a p := by
    unfold first TruthMines.Core.Geometry.Lorentzian.Ernst.directional
    rw [hi.fderiv]
    rfl
  rw [show (fun y => f y/g y) = (fun y => f y*(g y)⁻¹) by funext y; exact div_eq_mul_inv _ _]
  simp only [first] at hei ⊢
  rw [directional_mul_real (planarBasis a) hf hi.differentiableAt,hei]
  field_simp [hn]
  ring

private theorem flux_entry_formula (q : OrbitPlane → OrbitMatrix) (ρ : OrbitPlane → ℝ) (y : OrbitPlane)
    (hs : q y 0 1 = q y 1 0) (hd : 0 < (q y).det) (a : OrbitSlot) :
    densitizedGradient q ρ y a =
      raisedFluxNumerator (q y 0 0) (q y 0 1) (q y 1 1) (fun k => first ρ k y) a / √(q y).det := by
  let α : OrbitSlot → ℝ := ![(fderiv ℝ ρ y) (1,0),(fderiv ℝ ρ y) (0,1)]
  have he := hodge_eq_flux (q y) α hs hd
  fin_cases a
  · calc
      densitizedGradient q ρ y 0 = meridionalHodge (q y) α 1 := he.2.symm
      _ = _ := by simp [raisedFluxNumerator,meridionalHodge,α,first,TruthMines.Core.Geometry.Lorentzian.Ernst.directional,
          TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative.planarBasis,hs]
  · calc
      densitizedGradient q ρ y 1 = -meridionalHodge (q y) α 0 := by rw [he.1,neg_neg]; rfl
      _ = _ := by
        simp [raisedFluxNumerator,meridionalHodge,α,first,TruthMines.Core.Geometry.Lorentzian.Ernst.directional,
          TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative.planarBasis,hs]
        ring

/-- Identify the two standard formulas for the same scalar Laplace–Beltrami
operator without assuming that the supplied orbit chart is conformal. -/
theorem covariant_laplace_eq_density (q : OrbitPlane → OrbitMatrix) (ρ : OrbitPlane → ℝ) {U : Set OrbitPlane} (ho : IsOpen U)
    (hs : ∀ p ∈ U, q p 0 1 = q p 1 0)
    (hd : ∀ p ∈ U, 0 < (q p).det)
    (hc : ∀ p ∈ U, ∀ i j : OrbitSlot, ContDiffAt ℝ 2 (fun y => q y i j) p)
    {p : OrbitPlane} (hp : p ∈ U) (hρ : ContDiffAt ℝ 2 ρ p) :
    scalarCovariantLaplace (q p)⁻¹ (firstBlock q p) (fun i => first ρ i p) (fun i j => second ρ i j p) =
      densityLaplacian q ρ p := by
  let A := fun y => q y 0 0
  let B := fun y => q y 0 1
  let C := fun y => q y 1 1
  let D := fun y => √(q y).det
  let N := fun y => raisedFluxNumerator (A y) (B y) (C y) (fun i => first ρ i y)
  have hA : DifferentiableAt ℝ A p := (hc p hp 0 0).differentiableAt (by norm_num)
  have hB : DifferentiableAt ℝ B p := (hc p hp 0 1).differentiableAt (by norm_num)
  have hC : DifferentiableAt ℝ C p := (hc p hp 1 1).differentiableAt (by norm_num)
  have hR (i : OrbitSlot) : DifferentiableAt ℝ (first ρ i) p :=
    (directional_contDiffAt (n := 1) (planarBasis i) hρ).differentiableAt (by norm_num)
  have hdet (y : OrbitPlane) (hy : y ∈ U) : (q y).det = A y*C y-B y*B y := by
    rw [Matrix.det_fin_two,← hs y hy]
  have hev : (fun y => (q y).det) =ᶠ[𝓝 p] fun y => A y*C y-B y*B y := by
    filter_upwards [ho.mem_nhds hp] with y hy using hdet y hy
  have hDt : DifferentiableAt ℝ (fun y => (q y).det) p :=
    ((hA.mul hC).sub (hB.mul hB)).congr_of_eventuallyEq hev
  have hD : DifferentiableAt ℝ D p := (hDt.hasFDerivAt.sqrt (hd p hp).ne').differentiableAt
  have hDnz : D p ≠ 0 := (Real.sqrt_pos.mpr (hd p hp)).ne'
  have hN (i : OrbitSlot) : DifferentiableAt ℝ (fun y => N y i) p := by
    fin_cases i
    · exact (hC.mul (hR 0)).sub (hB.mul (hR 1))
    · exact (hA.mul (hR 1)).sub (hB.mul (hR 0))
  have hFlux (i : OrbitSlot) : first (fun y => densitizedGradient q ρ y i) i p =
      (first (fun y => N y i) i p * D p - N p i * first D i p)/(D p)^2 := by
    have heq : (fun y => densitizedGradient q ρ y i) =ᶠ[𝓝 p] fun y => N y i/D y := by
      filter_upwards [ho.mem_nhds hp] with y hy using flux_entry_formula q ρ y (hs y hy) (hd y hy) i
    exact (directional_congr (planarBasis i) heq).trans (first_div_entry (hN i) hD hDnz i)
  have hD₁ (i : OrbitSlot) :
      first D i p = determinantFirst (A p) (B p) (C p) (fun k => first A k p) (fun k => first B k p)
        (fun k => first C k p) i / (2*D p) := by
    change first (fun y => √(q y).det) i p = _
    rw [first_sqrt_entry hDt (hd p hp).ne']
    simp only [first]
    rw [directional_congr (planarBasis i) hev,
      directional_sub_real (planarBasis i) (a := fun y => A y*C y) (b := fun y => B y*B y) (hA.mul hC) (hB.mul hB),
      directional_mul_real (planarBasis i) hA hC,directional_mul_real (planarBasis i) hB hB]
    simp only [determinantFirst,D]
    ring
  have hN₀ : first (fun y => N y 0) 0 p =
      first C 0 p*first ρ 0 p+C p*second ρ 0 0 p-first B 0 p*first ρ 1 p-B p*second ρ 0 1 p := by
    change directional (planarBasis 0) (fun y => C y*first ρ 0 y-B y*first ρ 1 y) p = _
    rw [directional_sub_real (planarBasis 0) (a := fun y => C y*first ρ 0 y)
      (b := fun y => B y*first ρ 1 y) (hC.mul (hR 0)) (hB.mul (hR 1)),
      directional_mul_real (planarBasis 0) hC (hR 0),directional_mul_real (planarBasis 0) hB (hR 1)]
    simp only [second,first]
    ring
  have hN₁ : first (fun y => N y 1) 1 p =
      first A 1 p*first ρ 1 p+A p*second ρ 1 1 p-first B 1 p*first ρ 0 p-B p*second ρ 1 0 p := by
    change directional (planarBasis 1) (fun y => A y*first ρ 1 y-B y*first ρ 0 y) p = _
    rw [directional_sub_real (planarBasis 1) (a := fun y => A y*first ρ 1 y)
      (b := fun y => B y*first ρ 0 y) (hA.mul (hR 1)) (hB.mul (hR 0)),
      directional_mul_real (planarBasis 1) hA (hR 1),directional_mul_real (planarBasis 1) hB (hR 0)]
    simp only [second,first]
    ring
  have hdx : A p*C p-(B p)^2 = (D p)^2 := by
    unfold D
    rw [Real.sq_sqrt (hd p hp).le,hdet p hp,pow_two]
  have he := laplace_divergence_jet (A p) (B p) (C p) (by rw [hdx]; exact pow_ne_zero _ hDnz)
    (fun k => first A k p) (fun k => first B k p) (fun k => first C k p)
    (fun k => first ρ k p) (fun k l => second ρ k l p)
  have hs' : (fun k => sym2 (first A k p) (first B k p) (first C k p)) = firstBlock q p := by
    funext k
    exact repr_sym2 (firstBlock q p k) (firstBlock_offdiag ho hp hs k)
  dsimp only at he
  rw [repr_sym2 (q p) (hs p hp),hs'] at he
  rw [he]
  change _ = (first (fun y => densitizedGradient q ρ y 0) 0 p +
    first (fun y => densitizedGradient q ρ y 1) 1 p)/D p
  rw [hFlux 0,hFlux 1,hD₁ 0,hD₁ 1,hN₀,hN₁,hdx]
  unfold raisedFluxNumeratorDivergence N
  field_simp [hDnz]
  ring


end
end TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

namespace TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

noncomputable section

open TruthMines.Core.Geometry.Lorentzian.Ernst.WeylAreaDerivatives TruthMines.Core.Geometry.Lorentzian.Ernst.WeylCoordinatesAux
open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.Ernst
open scoped Topology Manifold ContDiff

/-- The base radius identifies the genuine Killing orbit Gram, not an
independent scalar supplied to the field equations. -/
theorem native_killing_area_eq {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X]
    [IsManifold 𝓘(ℝ,SpacetimeModel) ∞ X] (g : PseudoRiemannianMetric 𝓘(ℝ,SpacetimeModel) X)
    (c : OpenPartialHomeomorph X SpacetimeModel) {p : X} (hp : p ∈ c.source) (q G : OrbitPlane → OrbitMatrix)
    (hrep : blockMetric g c =ᶠ[𝓝 (c p)] blockRepresentative q G) :
    radius G (proj (c p)) = killingAreaRadius g p
      (coordinateField c (.inr 0) p) (coordinateField c (.inr 1) p) := by
  have he (i j : OrbitSlot) :
      g.form p (coordinateField c (.inr i) p) (coordinateField c (.inr j) p) = G (proj (c p)) i j := by
    have hh := congrArg (fun A : Matrix CircularSlot CircularSlot ℝ => A (.inr i) (.inr j)) hrep.self_of_nhds
    change g.form (c.symm (c p)) (coordinateField c (.inr i) (c.symm (c p)))
      (coordinateField c (.inr j) (c.symm (c p))) = _ at hh
    rwa [c.left_inv hp] at hh
  have hGram : G (proj (c p)) = killingGram g p (coordinateField c (.inr 0) p) (coordinateField c (.inr 1) p) := by
    ext i j
    fin_cases i <;> fin_cases j <;> exact (he _ _).symm
  exact congrArg (fun A : OrbitMatrix => √(-A.det)) hGram

private theorem proj_sample (a b : ℝ) (y : OrbitPlane) : proj (sample a b y) = y := by
  change (chartProduct (chartProduct.symm (y,(a,b)))).1 = y
  rw [chartProduct.apply_symm_apply]


/-- In a supplied circular vacuum chart, a convex regular orbit patch has
a genuine local Weyl conjugate. Vacuum supplies harmonicity; no potential
or stationary Weyl coordinates are assumed. Global orbit charts and the
absence of critical points are outside this statement. -/
theorem vacuum_circle_chart_has_weyl_conjugate {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X]
    [IsManifold 𝓘(ℝ,SpacetimeModel) ∞ X] (g : PseudoRiemannianMetric 𝓘(ℝ,SpacetimeModel) X)
    (D : CovariantDerivative 𝓘(ℝ,SpacetimeModel) SpacetimeModel (TangentSpace 𝓘(ℝ,SpacetimeModel) : X → Type _))
    (hg : g.Compatible D) (ht : D.torsion = 0)
    (hreg : ∀ U : Set X, IsOpen U → ContMDiffCovariantDerivativeOn SpacetimeModel ∞ D.toFun U)
    (c : OpenPartialHomeomorph X SpacetimeModel) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,SpacetimeModel) ∞ X)
    (q G : OrbitPlane → OrbitMatrix) {U : Set OrbitPlane} (ho : IsOpen U) (hconv : Convex ℝ U) (t φ : ℝ)
    (hqs : ∀ y ∈ U, q y 0 1 = q y 1 0)
    (hGs : ∀ y ∈ U, ∀ i j : OrbitSlot, G y i j = G y j i)
    (hqd : ∀ y ∈ U, 0 < (q y).det) (hGd : ∀ y ∈ U, (G y).det < 0)
    (hqc : ∀ y ∈ U, ∀ i j : OrbitSlot, ContDiffAt ℝ ∞ (fun z => q z i j) y)
    (hGc : ∀ y ∈ U, ∀ i j : OrbitSlot, ContDiffAt ℝ ∞ (fun z => G z i j) y)
    (hY : ∀ y ∈ U, sample t φ y ∈ c.target)
    (hrep : ∀ y ∈ U, blockMetric g c =ᶠ[𝓝 (sample t φ y)] blockRepresentative q G)
    (hVac : ∀ y ∈ U, ricciTensor D (hreg) ht
      (c.symm (sample t φ y)) = 0) :
    ∃ z : OrbitPlane → ℝ, ∀ y ∈ U, HasFDerivAt z (conjugacyForm q (radius G) y) y := by
  have hρ (y) (hy : y ∈ U) : ContDiffAt ℝ ∞ (radius G) y :=
    radius_contDiffAt ho hy (fun p hp => hGs p hp 0 1) (hGd y hy) (hGc y hy)
  have hdiff : DifferentiableOn ℝ (conjugacyForm q (radius G)) U := by
    intro y hy
    exact ((conjugacy_smooth q (radius G) (hqd y hy) (hqc y hy) (hρ y hy)).differentiableAt
      (by simp)).differentiableWithinAt
  have hQ₂ (y) (hy : y ∈ U) (i j : OrbitSlot) : ContDiffAt ℝ 2 (fun z => q z i j) y :=
    (hqc y hy i j).of_le (by simp)
  have hG₂ (y) (hy : y ∈ U) (i j : OrbitSlot) : ContDiffAt ℝ 2 (fun z => G z i j) y :=
    (hGc y hy i j).of_le (by simp)
  have hh (y) (hy : y ∈ U) : densityLaplacian q (radius G) y = 0 := by
    let x := c.symm (sample t φ y)
    have hx : x ∈ c.source := c.map_target (hY y hy)
    have hright : c x = sample t φ y := c.right_inv (hY y hy)
    have hyx : proj (c x) = y := hright ▸ proj_sample t φ y
    have hRep : blockMetric g c =ᶠ[𝓝 (c x)] blockRepresentative q G := by
      rw [hright]
      exact hrep y hy
    have hVac' := hVac y hy
    have hA := intrinsic_vacuum_area_covariant_harmonic g D hg ht hreg c hc hx q G ho
      (hyx ▸ hy) hqs hGs hqd hGd hQ₂ hG₂ hRep hVac'
    dsimp only at hA
    rw [hyx,covariant_laplace_eq_density q (radius G) ho hqs hqd hQ₂ hy ((hρ y hy).of_le (by simp))] at hA
    exact hA
  have hC := closure_of_harmonic q (radius G) ho hqs hqd hdiff hh
  exact hconv.exists_forall_hasFDerivAt_of_fderiv_symmetric ho hdiff
    (fun p hp u v => bilinear_symmetric_of_cross _ (hC p hp) u v)


end
end TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

namespace TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

noncomputable section

open TruthMines.Core.Geometry.Lorentzian.Ernst.WeylAreaDerivatives TruthMines.Core.Geometry.Lorentzian.Ernst.WeylCoordinatesAux
open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open scoped Topology ContDiff Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold 𝓘(ℝ,SpacetimeModel) ∞ X]

private theorem sample_smooth (a b : ℝ) : ContDiff ℝ ∞ (sample a b) :=
  chartProduct.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)

private theorem actual_gram_smooth (g : PseudoRiemannianMetric 𝓘(ℝ,SpacetimeModel) X)
    (c : OpenPartialHomeomorph X SpacetimeModel) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,SpacetimeModel) ∞ X)
    {x : SpacetimeModel} (hx : x ∈ c.target) (i j : CircularSlot) :
    ContDiffAt ℝ ∞ (fun y => blockMetric g c y i j) x := by
  let p := c.symm x
  have hp : p ∈ c.source := c.map_target hx
  have hpair : ContMDiffAt 𝓘(ℝ,SpacetimeModel) 𝓘(ℝ,ℝ) ∞ (g.pairField (coordinateField c i) (coordinateField c j)) p := by
    have hsec : ContMDiffAt 𝓘(ℝ,SpacetimeModel) ((𝓘(ℝ,SpacetimeModel)).prod 𝓘(ℝ,ℝ)) ∞
        (fun q => TotalSpace.mk' ℝ (E := Bundle.Trivial X ℝ) q
          (g.form q (coordinateField c i q) (coordinateField c j q))) p :=
      (g.smooth_form p).clm_bundle_apply₂ (AtlasChart.field_smooth c hc _ hp) (AtlasChart.field_smooth c hc _ hp)
    exact (Bundle.contMDiffAt_section p).mp hsec
  exact (hpair.comp x (contMDiffAt_symm_of_mem_maximalAtlas hc hx)).contDiffAt

private theorem true_blocks_smooth_symmetric (g : PseudoRiemannianMetric 𝓘(ℝ,SpacetimeModel) X) (c : OpenPartialHomeomorph X SpacetimeModel)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,SpacetimeModel) ∞ X) (a b : ℝ) (q G : OrbitPlane → OrbitMatrix)
    {y : OrbitPlane} (hy : sample a b y ∈ c.target)
    (hrep : blockMetric g c =ᶠ[𝓝 (sample a b y)] blockRepresentative q G) :
    (∀ i j : OrbitSlot, q y i j = q y j i) ∧ (∀ i j : OrbitSlot, G y i j = G y j i) ∧
    (∀ i j : OrbitSlot, ContDiffAt ℝ ∞ (fun z => q z i j) y) ∧
    (∀ i j : OrbitSlot, ContDiffAt ℝ ∞ (fun z => G z i j) y) := by
  have hpt := hrep.self_of_nhds
  have hv (i j : CircularSlot) :
      blockMetric g c (sample a b y) i j =
        Matrix.fromBlocks (q y) 0 0 (G y) i j := by
    have hh := congrArg (fun A : Matrix CircularSlot CircularSlot ℝ => A i j) hpt
    simpa only [blockRepresentative, proj_sample] using hh
  have hsym (i j : CircularSlot) : blockMetric g c (sample a b y) i j = blockMetric g c (sample a b y) j i :=
    g.symmetric _ _ _
  have hgerm (i j : CircularSlot) :
      (fun z => blockMetric g c (sample a b z) i j) =ᶠ[𝓝 y]
        fun z => Matrix.fromBlocks (q z) 0 0 (G z) i j := by
    filter_upwards [hrep.comp_tendsto (sample_smooth a b).continuous.continuousAt] with z hz
    have hh := congrArg (fun A : Matrix CircularSlot CircularSlot ℝ => A i j) hz
    simpa only [Function.comp_apply,blockRepresentative,proj_sample] using hh
  have hcd (i j : CircularSlot) : ContDiffAt ℝ ∞ (fun z => Matrix.fromBlocks (q z) 0 0 (G z) i j) y :=
    ((actual_gram_smooth g c hc hy i j).comp y (sample_smooth a b).contDiffAt).congr_of_eventuallyEq (hgerm i j).symm
  refine ⟨fun i j => ?_,fun i j => ?_,fun i j => hcd (.inl i) (.inl j),fun i j => hcd (.inr i) (.inr j)⟩
  · exact (hv (.inl i) (.inl j)).symm.trans ((hsym (.inl i) (.inl j)).trans (hv (.inl j) (.inl i)))
  · exact (hv (.inr i) (.inr j)).symm.trans ((hsym (.inr i) (.inr j)).trans (hv (.inr j) (.inr i)))


/-- Smooth local Weyl coordinates and smooth conformal orbit factor at a
noncritical point of a genuine circular vacuum chart. The cyclic fields
and the area function are identified on the actual chart slice. The
transformed metric is identified on full spacetime neighborhoods of it. -/
theorem vacuum_circle_chart_has_local_weyl_coordinates {X : Type*}
    [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold 𝓘(ℝ,SpacetimeModel) ∞ X]
    (g : PseudoRiemannianMetric 𝓘(ℝ,SpacetimeModel) X)
    (D : CovariantDerivative 𝓘(ℝ,SpacetimeModel) SpacetimeModel (TangentSpace 𝓘(ℝ,SpacetimeModel) : X → Type _))
    (hg : g.Compatible D) (ht : D.torsion = 0)
    (hreg : ∀ U : Set X, IsOpen U → ContMDiffCovariantDerivativeOn SpacetimeModel ∞ D.toFun U)
    (c : OpenPartialHomeomorph X SpacetimeModel) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,SpacetimeModel) ∞ X)
    (q G : OrbitPlane → OrbitMatrix) {U : Set OrbitPlane} (ho : IsOpen U) (hconv : Convex ℝ U) (a b : ℝ)
    (hqd : ∀ y ∈ U, 0 < (q y).det) (hGd : ∀ y ∈ U, (G y).det < 0)
    (hY : ∀ y ∈ U, sample a b y ∈ c.target)
    (hrep : ∀ y ∈ U, blockMetric g c =ᶠ[𝓝 (sample a b y)] blockRepresentative q G)
    (hVac : ∀ y ∈ U, ricciTensor D hreg ht (c.symm (sample a b y)) = 0)
    {p : OrbitPlane} (hp : p ∈ U) (hmetric : ∀ y ∈ U, 0 < q y 0 0)
    (hgrad : (fderiv ℝ (radius G) p) (1,0) ≠ 0 ∨ (fderiv ℝ (radius G) p) (0,1) ≠ 0) :
    (∀ k : OrbitSlot, g.IsIntrinsicKillingOn (coordinateField c (.inr k)) ((c.symm ∘ sample a b) '' U)) ∧
    (∀ y ∈ U, let x := c.symm (sample a b y)
      radius G y = killingAreaRadius g x (coordinateField c (.inr 0) x) (coordinateField c (.inr 1) x)) ∧
    ∃ (z : OrbitPlane → ℝ) (e : OpenPartialHomeomorph OrbitPlane OrbitPlane), p ∈ e.source ∧
      (e : OrbitPlane → OrbitPlane) = (fun y => (radius G y,z y)) ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ z U ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      c.trans (liftOrbitChart e) ∈ IsManifold.maximalAtlas 𝓘(ℝ,SpacetimeModel) ∞ X ∧
      ContDiffOn ℝ ∞ (weylFactor q (radius G)) e.source ∧
      (∀ y ∈ U, HasFDerivAt z (conjugacyForm q (radius G) y) y) ∧
      (∀ y ∈ e.source, 0 < weylFactor q (radius G) y ∧ q y = weylFactor q (radius G) y •
        (Matrix.vecMulVec (fun k => first (radius G) k y) (fun k => first (radius G) k y) +
          Matrix.vecMulVec (fun k => first z k y) (fun k => first z k y))) ∧
      ∀ y ∈ e.source, blockMetric g (c.trans (liftOrbitChart e)) =ᶠ[𝓝 (sample a b (e y))]
        fun v => Matrix.fromBlocks (weylFactor q (radius G) (e.symm (proj v)) • (1 : OrbitMatrix))
          0 0 (G (e.symm (proj v))) := by
  have hB (y) (hy : y ∈ U) := true_blocks_smooth_symmetric g c hc a b q G (hY y hy) (hrep y hy)
  have hqs (y) (hy : y ∈ U) := (hB y hy).1 0 1
  have hGs (y) (hy : y ∈ U) := (hB y hy).2.1
  have hQc (y) (hy : y ∈ U) := (hB y hy).2.2.1
  have hGc (y) (hy : y ∈ U) := (hB y hy).2.2.2
  let W := (c.symm ∘ sample a b) '' U
  have hReg : RegularBlocks q G U := ⟨ho,
    fun y hy => isUnit_iff_ne_zero.mpr (hqd y hy).ne',
    fun y hy => isUnit_iff_ne_zero.mpr (hGd y hy).ne,
    fun y hy i j => (hQc y hy i j).differentiableAt (by simp),
    fun y hy i j => (hGc y hy i j).differentiableAt (by simp)⟩
  have hSource : W ⊆ c.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact c.map_target (hY y hy)
  have hProj : ∀ x ∈ W, proj (c x) ∈ U := by
    rintro _ ⟨y,hy,rfl⟩
    simpa only [Function.comp_apply,c.right_inv (hY y hy),proj_sample] using hy
  have hSheet : ∀ x ∈ W, blockMetric g c =ᶠ[𝓝 (c x)] blockRepresentative q G := by
    rintro _ ⟨y,hy,rfl⟩
    simpa only [Function.comp_apply,c.right_inv (hY y hy)] using hrep y hy
  refine ⟨fun k => circular_coordinate_isKillingOn g D hg ht c hc hReg hSource hProj hSheet k,?_,?_⟩
  · intro y hy x
    have hx : x ∈ c.source := c.map_target (hY y hy)
    have hright : c x = sample a b y := c.right_inv (hY y hy)
    have hR := native_killing_area_eq g c hx q G (by simpa only [hright] using hrep y hy)
    rwa [hright,proj_sample] at hR
  obtain ⟨z,hz⟩ := vacuum_circle_chart_has_weyl_conjugate g D hg ht hreg c hc q G ho hconv a b
    hqs hGs hqd hGd hQc hGc hY hrep hVac
  have hR (y) (hy : y ∈ U) : ContDiffAt ℝ ∞ (radius G) y :=
    radius_contDiffAt ho hy (fun x hx => hGs x hx 0 1) (hGd y hy) (hGc y hy)
  have hZ (y) (hy : y ∈ U) : ContDiffAt ℝ ∞ z y :=
    primitive_smooth q (radius G) z ho hy (conjugacy_smooth q (radius G) (hqd y hy) (hQc y hy) (hR y hy)) hz
  obtain ⟨e,he,heq,hU,heSmooth,hiSmooth,hFactor,hconf⟩ :=
    local_conformal_weyl_chart_of_conjugacy q (radius G) z ho hp hqs hqd hmetric hQc hR hz hgrad

  have hLiftAt {v : SpacetimeModel} (hv : v ∈ c.target) (hy : proj v ∈ e.source)
      (hOld : blockMetric g c v = blockRepresentative q G v) :
      blockMetric g (c.trans (liftOrbitChart e)) (liftOrbitChart e v) =
        Matrix.fromBlocks (weylFactor q (radius G) (proj v) • (1 : OrbitMatrix)) 0 0 (G (proj v)) := by
    let y := proj v
    have hyU : y ∈ U := hU hy
    let x := c.symm v
    have hx : x ∈ c.source := c.map_target hv
    have hright : c x = v := c.right_inv hv
    have hxOrbit : (chartProduct (c x)).1 = y := by
      change proj (c x) = proj v
      rw [hright]
    let L := (fderiv ℝ (radius G) y).prod (conjugacyForm q (radius G) y)
    have hL : HasFDerivAt e L (chartProduct (c x)).1 := by
      rw [hxOrbit,heq]
      exact ((hR y hyU).differentiableAt (by simp)).hasFDerivAt.prodMk (hz y hyU)
    have hm : blockMetric g c (c x) = Matrix.fromBlocks (q y) 0 0 (G y) := by
      simpa only [hright,blockRepresentative] using hOld
    have hQ (i j : OrbitSlot) : q y i j = weylFactor q (radius G) y *
        ((L (planarBasis i)).1*(L (planarBasis j)).1 + (L (planarBasis i)).2*(L (planarBasis j)).2) := by
      have hSub (k : OrbitSlot) : first z k y = conjugacyForm q (radius G) y (planarBasis k) := by
        change (fderiv ℝ z y) (planarBasis k) = _
        rw [(hz y hyU).fderiv]
      have hEntry := congrArg (fun A : OrbitMatrix => A i j) (hconf y hy).2
      change q y i j = weylFactor q (radius G) y *
        (first (radius G) i y * first (radius G) j y + first z i y * first z j y) at hEntry
      rw [hSub i,hSub j] at hEntry
      exact hEntry
    have hNew := blockMetric_liftOrbitChart g c hc hx e heSmooth hiSmooth (hxOrbit.symm ▸ hy) hL
      (weylFactor q (radius G) y) (q y) (G y) hm hQ
    have hec : (c.trans (liftOrbitChart e)) x = liftOrbitChart e v := congrArg (liftOrbitChart e) hright
    simpa only [hec] using hNew

  have hLiftBlock (y : OrbitPlane) (hy : y ∈ e.source) :
      blockMetric g (c.trans (liftOrbitChart e)) =ᶠ[𝓝 (sample a b (e y))]
        fun v => Matrix.fromBlocks (weylFactor q (radius G) (e.symm (proj v)) • (1 : OrbitMatrix))
          0 0 (G (e.symm (proj v))) := by
    have hSrc : sample a b y ∈ (liftOrbitChart e).source := by
      exact (liftOrbitChart_source e _).mpr (by rwa [proj_sample])
    rw [← liftOrbitChart_sample e a b y,← (liftOrbitChart e).map_nhds_eq hSrc,Filter.EventuallyEq,Filter.eventually_map]
    filter_upwards [(liftOrbitChart e).open_source.mem_nhds hSrc,c.open_target.mem_nhds (hY y (hU hy)),
      hrep y (hU hy)] with v hve hvc hOld
    have hv := (liftOrbitChart_source e v).mp hve
    simp only [liftOrbitChart_proj,e.left_inv hv]
    exact hLiftAt hvc hv hOld

  exact ⟨z,e,he,heq,hU,fun y hy => (hZ y hy).contDiffWithinAt,heSmooth,hiSmooth,
    liftOrbitChart_mem_maximalAtlas c hc e heSmooth hiSmooth,hFactor,hz,hconf,hLiftBlock⟩


end
end TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
