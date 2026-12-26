/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.Basic
public import TruthMines.Core.Geometry.Lorentzian.ConnectionRegularity
public import TruthMines.Core.Geometry.Lorentzian.CauchySurface
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reference 4D Kerr–Schild exterior Lorentzian manifold

Defines the 4D Cartesian model spaces, open collar/exterior domains, and the
horizon-regular Cartesian Kerr–Schild exterior Lorentzian manifold
`(KerrExterior4 M a, kerrMetric4 hM a, kerrTimeOrientation4 hM a)` natively as a
`TruthMines.Core.Geometry.Lorentzian.LorentzianMetric` for `0 < M` and `0 ≤ a ≤ M`
(covering Schwarzschild `a = 0`, sub-extremal rotating Kerr `0 < a < M`, and
extremal rotating Kerr `a = M` smoothly across the symmetry axis without
coordinate singularities).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle TopologicalSpace ContinuousLinearMap
open scoped ContDiff Manifold Topology InnerProductSpace BigOperators

namespace TruthMines.Results.SmoothConnectedKerrUniqueness

open TruthMines.Core.Geometry.Lorentzian

/-- Standard 4D Cartesian coordinate space `(x₀, x₁, x₂, x₃)`. -/
abbrev SpacetimeModel := EuclideanSpace ℝ (Fin 4)

/-- Standard 3D spatial Cartesian coordinate space `(q₀, q₁, q₂)`. -/
abbrev SpaceModel := EuclideanSpace ℝ (Fin 3)

/-- Stationary coordinate basis vector `∂_{x₀} = (1, 0, 0, 0)`. -/
def e0_4 : SpacetimeModel := EuclideanSpace.single 0 (1 : ℝ)

/-- Continuous linear projection `(x₀, x₁, x₂, x₃) ↦ (x₁, x₂, x₃)`. -/
def spatialProj : SpacetimeModel →L[ℝ] SpaceModel :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 =>
      EuclideanSpace.proj (𝕜 := ℝ) i.succ)

/-- Continuous linear spatial embedding `(q₀, q₁, q₂) ↦ (0, q₀, q₁, q₂)`. -/
def embedSpace4 : SpaceModel →L[ℝ] SpacetimeModel :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k : Fin 4 =>
      Fin.cases (0 : SpaceModel →L[ℝ] ℝ)
        (fun i : Fin 3 => EuclideanSpace.proj (𝕜 := ℝ) i) k)

/-- Open 4D ambient spacetime domain `ℝ × {q ∈ ℝ³ | 1 - δ < ‖q‖}` containing
the open exterior `{1 < ‖q‖}` and an interior collar across the horizon `{‖q‖ = 1}`. -/
def Ambient4 (δ : ℝ) : Opens SpacetimeModel :=
  ⟨{x : SpacetimeModel | 1 - δ < ‖spatialProj x‖},
    isOpen_lt continuous_const (continuous_norm.comp spatialProj.continuous)⟩

/-- Open 4D stationary black hole exterior domain `ℝ × {q ∈ ℝ³ | 1 < ‖q‖}`. -/
def Exterior4 : Opens SpacetimeModel :=
  ⟨{x : SpacetimeModel | 1 < ‖spatialProj x‖},
    isOpen_lt continuous_const (continuous_norm.comp spatialProj.continuous)⟩

local notation "I₀" => 𝓘(ℝ, SpacetimeModel)

/-- On any `U : Opens SpacetimeModel`, the preferred tangent trivialization is the identity. -/
private theorem opens_triv_clm_eq {U : Opens SpacetimeModel} (p q : U)
    (hq : q ∈ (chartAt SpacetimeModel p).source) (w : TangentSpace I₀ q) :
    (trivializationAt SpacetimeModel (TangentSpace I₀) p).continuousLinearMapAt ℝ q w = w := by
  have hbq : q ∈ (trivializationAt SpacetimeModel (TangentSpace I₀) p).baseSet := by
    simp [TangentBundle.trivializationAt_baseSet, hq]
  let t := trivializationAt SpacetimeModel (TangentSpace I₀) p
  let e := t.continuousLinearEquivAt ℝ q hbq
  have hclm : t.continuousLinearMapAt ℝ q = e.toContinuousLinearMap :=
    (t.coe_continuousLinearEquivAt_eq' hbq).symm
  have hj : mvfderiv I₀ (chartAt SpacetimeModel p) q = e.toContinuousLinearMap :=
    (AtlasConnection.mvfderiv_chart_trivialization p q hq).trans hclm
  rw [hclm, ← hj]
  have hmd : MDifferentiableAt I₀ I₀ (chartAt SpacetimeModel p : U → SpacetimeModel) q :=
    (contMDiff_subtype_val (U := U) (n := ∞)).mdifferentiable (by simp) q
  have hev : ((chartAt SpacetimeModel p : U → SpacetimeModel) ∘
      (chartAt SpacetimeModel q).symm) =ᶠ[𝓝 ((chartAt SpacetimeModel q) q)] id := by
    filter_upwards [(chartAt SpacetimeModel q).open_target.mem_nhds
      ((chartAt SpacetimeModel q).map_source (mem_chart_source _ q))] with y hy
    change ((chartAt SpacetimeModel q).symm y).1 = y
    exact (chartAt SpacetimeModel q).right_inv hy
  rw [mvfderiv, mfderiv, ite_eq_left hmd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    chartAt_self_eq, Function.id_comp, Function.comp_id, range_id, fderivWithin_univ]
  rw [show (↑(OpenPartialHomeomorph.refl SpacetimeModel) : SpacetimeModel → SpacetimeModel) = id from rfl,
    Function.id_comp, hev.fderiv_eq, fderiv_id]
  rfl

/-- On any `U : Opens SpacetimeModel`, `inCoordinates` of a bilinear form is the identity. -/
private theorem opens_inCoordinates_eq {U : Opens SpacetimeModel} (p q : U)
    (hq : q ∈ (chartAt SpacetimeModel p).source)
    (B : SpacetimeModel →L[ℝ] SpacetimeModel →L[ℝ] ℝ) :
    ContinuousLinearMap.inCoordinates SpacetimeModel (TangentSpace I₀)
      (SpacetimeModel →L[ℝ] ℝ) (fun x : U => TangentSpace I₀ x →L[ℝ] ℝ) p q p q B = B := by
  ext u v
  have hbq : q ∈ (trivializationAt SpacetimeModel (TangentSpace I₀) p).baseSet := by
    simp [TangentBundle.trivializationAt_baseSet, hq]
  have hbase : q ∈ (trivializationAt (SpacetimeModel →L[ℝ] ℝ)
      (fun x : U => TangentSpace I₀ x →L[ℝ] ℝ) p).baseSet := ⟨hbq, mem_univ _⟩
  let t := trivializationAt SpacetimeModel (TangentSpace I₀) p
  let e := t.continuousLinearEquivAt ℝ q hbq
  have hsymm (w : SpacetimeModel) : t.symmL ℝ q w = w := by
    have hv : t.symmL ℝ q = e.symm.toContinuousLinearMap :=
      (t.symm_continuousLinearEquivAt_eq' hbq).symm
    rw [hv]
    have h1 : e (e.symm w) = w := e.apply_symm_apply w
    have h2 : e (e.symm w) = e.symm w := by
      have hclm : (e : TangentSpace I₀ q →L[ℝ] SpacetimeModel) = t.continuousLinearMapAt ℝ q :=
        t.coe_continuousLinearEquivAt_eq' hbq
      change (e : TangentSpace I₀ q →L[ℝ] SpacetimeModel) (e.symm w) = e.symm w
      rw [hclm]
      exact opens_triv_clm_eq p q hq (e.symm w)
    rwa [h2] at h1
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
    hbase, hom_trivializationAt_apply, ite_true]
  simp only [show trivializationAt SpacetimeModel (TangentSpace I₀) p = t from rfl, hsymm]
  simp; rfl

/-- Restrict a smooth Lorentzian metric from `Ambient4 δ` (`0 < δ`) to `Exterior4`. -/
def restrictExteriorMetric4 {δ : ℝ} (hδ : 0 < δ)
    (G : LorentzianMetric I₀ (Ambient4 δ)) : LorentzianMetric I₀ Exterior4 :=
  let incl : Exterior4 → Ambient4 δ := fun x => ⟨x.1, by
    change 1 - δ < ‖spatialProj x.1‖
    have hx : 1 < ‖spatialProj x.1‖ := x.2
    linarith⟩
  have hincl_cont : Continuous incl := Continuous.subtype_mk continuous_subtype_val _
  have hincl : ContMDiff I₀ I₀ ∞ incl := by
    intro p
    rw [contMDiffAt_iff]
    refine ⟨hincl_cont.continuousAt, ?_⟩
    have hmem_t : extChartAt I₀ p p ∈ (extChartAt I₀ p).target := mem_extChartAt_target p
    refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds ((isOpen_extChartAt_target p).mem_nhds hmem_t)] with q hq
      have hq' : q ∈ (chartAt SpacetimeModel p).target := by simpa [extChartAt] using hq
      change ((chartAt SpacetimeModel (incl p)) (incl ((chartAt SpacetimeModel p).symm q))) = q
      change (((chartAt SpacetimeModel p).symm q).1 : SpacetimeModel) = q
      exact (chartAt SpacetimeModel p).right_inv hq'
    · change ((chartAt SpacetimeModel (incl p)) (incl ((chartAt SpacetimeModel p).symm ((chartAt SpacetimeModel p) p)))) =
        (chartAt SpacetimeModel p) p
      rw [(chartAt SpacetimeModel p).left_inv (mem_chart_source _ p)]
      rfl
  { form := fun x => G.form (incl x)
    smooth_form := by
      intro p
      rw [contMDiffAt_section p]
      have hG := (contMDiffAt_section (incl p)).mp (G.smooth_form (incl p))
      have hcomp := hG.comp p hincl.contMDiffAt
      refine hcomp.congr_of_eventuallyEq ?_
      have hsrc₁ := (chartAt SpacetimeModel p).open_source.mem_nhds (mem_chart_source _ p)
      have hsrc₂ := hincl.continuous.continuousAt.preimage_mem_nhds
        ((chartAt SpacetimeModel (incl p)).open_source.mem_nhds (mem_chart_source _ (incl p)))
      filter_upwards [hsrc₁, hsrc₂] with q hq₁ hq₂
      change ContinuousLinearMap.inCoordinates SpacetimeModel (TangentSpace I₀)
          (SpacetimeModel →L[ℝ] ℝ) (fun z : Exterior4 => TangentSpace I₀ z →L[ℝ] ℝ)
          p q p q (G.form (incl q)) =
        ContinuousLinearMap.inCoordinates SpacetimeModel (TangentSpace I₀)
          (SpacetimeModel →L[ℝ] ℝ) (fun z : Ambient4 δ => TangentSpace I₀ z →L[ℝ] ℝ)
          (incl p) (incl q) (incl p) (incl q) (G.form (incl q))
      rw [opens_inCoordinates_eq p q hq₁, opens_inCoordinates_eq (incl p) (incl q) hq₂]
    symmetric := fun x u v => G.symmetric (incl x) u v
    nondegenerate := fun x => G.nondegenerate (incl x)
    index_one := fun x => G.index_one (incl x) }

/-- Restrict a time orientation from `Ambient4 δ` (`0 < δ`) to `Exterior4`. -/
def restrictExteriorOrientation4 {δ : ℝ} (hδ : 0 < δ)
    {G : LorentzianMetric I₀ (Ambient4 δ)} (O : TimeOrientation G) :
    TimeOrientation (restrictExteriorMetric4 hδ G) :=
  let incl : Exterior4 → Ambient4 δ := fun x => ⟨x.1, by
    change 1 - δ < ‖spatialProj x.1‖
    have hx : 1 < ‖spatialProj x.1‖ := x.2
    linarith⟩
  have hincl_cont : Continuous incl := Continuous.subtype_mk continuous_subtype_val _
  { field := fun x => O.field (incl x)
    continuous := by
      rw [continuous_iff_continuousAt]
      intro p
      let tE := trivializationAt SpacetimeModel (TangentSpace I₀) p
      let tA := trivializationAt SpacetimeModel (TangentSpace I₀) (incl p)
      have hmemA : TotalSpace.mk' SpacetimeModel (incl p) (O.field (incl p)) ∈ tA.source := by
        rw [tA.mem_source]
        simp [tA, TangentBundle.trivializationAt_baseSet, mem_chart_source]
      have hOA : ContinuousAt (fun y : Ambient4 δ => (tA (TotalSpace.mk' SpacetimeModel y (O.field y))).2) (incl p) := by
        have hsecA : ContinuousAt (fun y : Ambient4 δ => TotalSpace.mk' SpacetimeModel y (O.field y)) (incl p) :=
          O.continuous.continuousAt
        have htrivA : ContinuousAt tA (TotalSpace.mk' SpacetimeModel (incl p) (O.field (incl p))) :=
          tA.continuousOn_toFun.continuousAt (tA.open_source.mem_nhds hmemA)
        exact ContinuousAt.comp (g := Prod.snd) continuous_snd.continuousAt (ContinuousAt.comp htrivA hsecA)
      have hcomp : ContinuousAt (fun q : Exterior4 =>
          (tA (TotalSpace.mk' SpacetimeModel (incl q) (O.field (incl q)))).2) p :=
        ContinuousAt.comp (g := fun y : Ambient4 δ => (tA (TotalSpace.mk' SpacetimeModel y (O.field y))).2)
          hOA hincl_cont.continuousAt
      have hsrc₁ := (chartAt SpacetimeModel p).open_source.mem_nhds (mem_chart_source _ p)
      have hsrc₂ := hincl_cont.continuousAt.preimage_mem_nhds
        ((chartAt SpacetimeModel (incl p)).open_source.mem_nhds (mem_chart_source _ (incl p)))
      have hvec : ContinuousAt (fun q : Exterior4 => (O.field (incl q) : SpacetimeModel)) p := by
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [hsrc₂] with q hq₂
        have hbA : incl q ∈ tA.baseSet := by
          simp [tA, TangentBundle.trivializationAt_baseSet]; exact hq₂
        have hlin : (tA (TotalSpace.mk' SpacetimeModel (incl q) (O.field (incl q)))).2 =
            tA.continuousLinearMapAt ℝ (incl q) (O.field (incl q)) := by
          simp [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, hbA]
        exact (opens_triv_clm_eq (incl p) (incl q) hq₂ (O.field (incl q))).symm.trans hlin.symm
      have hpair : ContinuousAt (fun q : Exterior4 =>
          (q, (tE.continuousLinearMapAt ℝ q (O.field (incl q)) : SpacetimeModel))) p := by
        refine (continuousAt_id.prodMk hvec).congr_of_eventuallyEq ?_
        filter_upwards [hsrc₁] with q hq₁
        congr 1
        exact opens_triv_clm_eq p q hq₁ (O.field (incl q))
      have hmem_t : (p, (tE.continuousLinearMapAt ℝ p (O.field (incl p)) : SpacetimeModel)) ∈ tE.target := by
        rw [tE.mem_target]
        simp [tE, TangentBundle.trivializationAt_baseSet, mem_chart_source]
      have hsymmAt : ContinuousAt tE.toOpenPartialHomeomorph.symm
          (p, (tE.continuousLinearMapAt ℝ p (O.field (incl p)) : SpacetimeModel)) :=
        tE.toOpenPartialHomeomorph.continuousOn_symm.continuousAt (tE.open_target.mem_nhds hmem_t)
      have hres : ContinuousAt (fun q : Exterior4 =>
          tE.toOpenPartialHomeomorph.symm (q, (tE.continuousLinearMapAt ℝ q (O.field (incl q)) : SpacetimeModel))) p :=
        ContinuousAt.comp hsymmAt hpair
      refine hres.congr_of_eventuallyEq ?_
      filter_upwards [hsrc₁] with q hq₁
      have hbE : q ∈ tE.baseSet := by
        simp [tE, TangentBundle.trivializationAt_baseSet, hq₁]
      have hmem_s : TotalSpace.mk' SpacetimeModel q (O.field (incl q)) ∈ tE.source := by
        rwa [tE.mem_source]
      have hlinE : (q, (tE.continuousLinearMapAt ℝ q (O.field (incl q)) : SpacetimeModel)) =
          tE (TotalSpace.mk' SpacetimeModel q (O.field (incl q))) := by
        apply Prod.ext
        · exact (tE.coe_fst hmem_s).symm
        · simp [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, hbE]
      change TotalSpace.mk' SpacetimeModel q (O.field (incl q)) =
        tE.toOpenPartialHomeomorph.symm (q, (tE.continuousLinearMapAt ℝ q (O.field (incl q)) : SpacetimeModel))
      rw [hlinE]
      exact (tE.toOpenPartialHomeomorph.left_inv hmem_s).symm
    timelike := fun x => O.timelike (incl x) }

/-! ### Global Cartesian Kerr–Schild exterior Lorentzian manifold -/

/-- Outer Kerr horizon radius `r_+ = M + √(M² - a²)`. -/
def kerrOuterRadius (M a : ℝ) : ℝ :=
  M + Real.sqrt (M ^ 2 - a ^ 2)

/-- Open 4D Cartesian Kerr–Schild exterior domain
`{x ∈ ℝ⁴ | 1 < (x₁² + x₂²)/(r_+² + a²) + x₃²/r_+²}`. -/
def KerrExterior4 (M a : ℝ) : Opens SpacetimeModel :=
  let rPlus := kerrOuterRadius M a
  ⟨{x : SpacetimeModel |
      1 < ((x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2) / (rPlus ^ 2 + a ^ 2) +
          (x.ofLp 3) ^ 2 / rPlus ^ 2},
    isOpen_lt continuous_const (by fun_prop)⟩

/-- Shifted spatial radius-squared `x₁² + x₂² + x₃² - a²`. -/
def kerrShiftedSq (a : ℝ) (x : SpacetimeModel) : ℝ :=
  (x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2 + (x.ofLp 3) ^ 2 - a ^ 2

/-- Discriminant `(x₁² + x₂² + x₃² - a²)² + 4 a² x₃²` of the oblate spheroidal
radius equation. -/
def kerrDiscriminant (a : ℝ) (x : SpacetimeModel) : ℝ :=
  (kerrShiftedSq a x) ^ 2 + 4 * a ^ 2 * (x.ofLp 3) ^ 2

/-- Oblate spheroidal Kerr–Schild radius-squared
`r² = ((x₁² + x₂² + x₃² - a²) + √((x₁² + x₂² + x₃² - a²)² + 4 a² x₃²)) / 2`. -/
def kerrRadiusSq (a : ℝ) (x : SpacetimeModel) : ℝ :=
  (kerrShiftedSq a x + Real.sqrt (kerrDiscriminant a x)) / 2

/-- Oblate spheroidal Kerr–Schild radius `r > r_+ ≥ M > 0` on `KerrExterior4 M a`. -/
def kerrRadius (a : ℝ) (x : SpacetimeModel) : ℝ :=
  Real.sqrt (kerrRadiusSq a x)

/-- Scalar Kerr–Schild potential `H = 2 M r³ / (r⁴ + a² x₃²)`. -/
def kerrPotentialH (M a : ℝ) (x : SpacetimeModel) : ℝ :=
  let r := kerrRadius a x
  2 * M * r ^ 3 / (r ^ 4 + a ^ 2 * (x.ofLp 3) ^ 2)

/-- Unit spatial part `e_rad = (0, (r x₁ + a x₂)/(r² + a²), (r x₂ - a x₁)/(r² + a²), x₃ / r)`
of the Kerr–Schild principal null vector. -/
def kerrSpatialNull (a : ℝ) (x : SpacetimeModel) : SpacetimeModel :=
  let u := kerrRadiusSq a x
  let r := kerrRadius a x
  WithLp.toLp 2 fun i : Fin 4 =>
    if i = 0 then 0
    else if i = 1 then (r * x.ofLp 1 + a * x.ofLp 2) / (u + a ^ 2)
    else if i = 2 then (r * x.ofLp 2 - a * x.ofLp 1) / (u + a ^ 2)
    else x.ofLp 3 / r

/-- Principal Kerr–Schild null vector `ℓ = e₀ + e_rad`. -/
def kerrNullVec (a : ℝ) (x : SpacetimeModel) : SpacetimeModel :=
  e0_4 + kerrSpatialNull a x

/-- Continuous bilinear Kerr–Schild metric form
`g(u, v) = -u₀ v₀ + u₁ v₁ + u₂ v₂ + u₃ v₃ + H(x) (∑ᵢ ℓᵢ uᵢ)(∑ⱼ ℓⱼ vⱼ)` on `SpacetimeModel`. -/
def kerrModelForm (M a : ℝ) (x : SpacetimeModel) :
    SpacetimeModel →L[ℝ] SpacetimeModel →L[ℝ] ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    ((if i = j then (if i = 0 then (-1 : ℝ) else 1) else 0) +
      kerrPotentialH M a x * (kerrNullVec a x).ofLp i * (kerrNullVec a x).ofLp j) •
      (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) j)

private theorem kerrModelForm_apply (M a : ℝ) (x u v : SpacetimeModel) :
    kerrModelForm M a x u v =
      -(u.ofLp 0 * v.ofLp 0) + u.ofLp 1 * v.ofLp 1 + u.ofLp 2 * v.ofLp 2 + u.ofLp 3 * v.ofLp 3 +
      kerrPotentialH M a x *
        ((∑ i : Fin 4, (kerrNullVec a x).ofLp i * u.ofLp i) *
         (∑ j : Fin 4, (kerrNullVec a x).ofLp j * v.ofLp j)) := by
  unfold kerrModelForm
  simp only [Fin.sum_univ_four]
  norm_num
  ring

/-- Strict positivity of `kerrDiscriminant` and `r² > r_+² ≥ M² > 0` on `KerrExterior4 M a`. -/
private theorem kerr_bounds_of_mem {M a : ℝ} (hM : 0 < M) {x : SpacetimeModel}
    (hx : x ∈ KerrExterior4 M a) :
    0 < kerrDiscriminant a x ∧ (kerrOuterRadius M a) ^ 2 < kerrRadiusSq a x ∧
      0 < kerrRadius a x ∧ 0 ≤ kerrPotentialH M a x := by
  have hrp : M ≤ kerrOuterRadius M a := by
    unfold kerrOuterRadius
    linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]
  have hrp_pos : 0 < kerrOuterRadius M a := lt_of_lt_of_le hM hrp
  have hrp2_pos : 0 < (kerrOuterRadius M a) ^ 2 := sq_pos_of_pos hrp_pos
  have hra2_pos : 0 < (kerrOuterRadius M a) ^ 2 + a ^ 2 := by positivity
  change 1 < ((x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2) / ((kerrOuterRadius M a) ^ 2 + a ^ 2) +
      (x.ofLp 3) ^ 2 / (kerrOuterRadius M a) ^ 2 at hx
  have hclear : (kerrOuterRadius M a) ^ 2 * ((kerrOuterRadius M a) ^ 2 + a ^ 2) <
      ((x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2) * (kerrOuterRadius M a) ^ 2 +
      (x.ofLp 3) ^ 2 * ((kerrOuterRadius M a) ^ 2 + a ^ 2) := by
    have hmul := mul_lt_mul_of_pos_right hx (mul_pos hrp2_pos hra2_pos)
    have hId : (((x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2) / ((kerrOuterRadius M a) ^ 2 + a ^ 2) +
        (x.ofLp 3) ^ 2 / (kerrOuterRadius M a) ^ 2) *
        ((kerrOuterRadius M a) ^ 2 * ((kerrOuterRadius M a) ^ 2 + a ^ 2)) =
        ((x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2) * (kerrOuterRadius M a) ^ 2 +
        (x.ofLp 3) ^ 2 * ((kerrOuterRadius M a) ^ 2 + a ^ 2) := by
      field_simp [hrp2_pos.ne', hra2_pos.ne']
    linarith
  have hdisc_gt : (2 * (kerrOuterRadius M a) ^ 2 - kerrShiftedSq a x) ^ 2 < kerrDiscriminant a x := by
    unfold kerrDiscriminant kerrShiftedSq
    nlinarith
  have hdisc_pos : 0 < kerrDiscriminant a x :=
    lt_of_le_of_lt (sq_nonneg _) hdisc_gt
  have hsqrt_gt : 2 * (kerrOuterRadius M a) ^ 2 - kerrShiftedSq a x <
      Real.sqrt (kerrDiscriminant a x) := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hdisc_gt
    rw [Real.sqrt_sq_eq_abs] at h1
    exact lt_of_le_of_lt (le_abs_self _) h1
  have hu_gt : (kerrOuterRadius M a) ^ 2 < kerrRadiusSq a x := by
    unfold kerrRadiusSq
    linarith
  have hr_pos : 0 < kerrRadius a x :=
    Real.sqrt_pos.mpr (lt_trans hrp2_pos hu_gt)
  have hH_nonneg : 0 ≤ kerrPotentialH M a x := by
    unfold kerrPotentialH
    positivity
  exact ⟨hdisc_pos, hu_gt, hr_pos, hH_nonneg⟩

/-- Unit spatial norm `(e_rad)₁² + (e_rad)₂² + (e_rad)₃² = 1` on `KerrExterior4 M a`. -/
private theorem kerrSpatialNull_sq_sum {M a : ℝ} (hM : 0 < M) {x : SpacetimeModel}
    (hx : x ∈ KerrExterior4 M a) :
    ((kerrSpatialNull a x).ofLp 1) ^ 2 + ((kerrSpatialNull a x).ofLp 2) ^ 2 +
      ((kerrSpatialNull a x).ofLp 3) ^ 2 = 1 ∧ (kerrSpatialNull a x).ofLp 0 = 0 := by
  obtain ⟨hdisc_pos, hu_gt, hr_pos, _⟩ := kerr_bounds_of_mem hM hx
  have hrp : M ≤ kerrOuterRadius M a := by
    unfold kerrOuterRadius
    linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]
  have hu_pos : 0 < kerrRadiusSq a x :=
    lt_trans (sq_pos_of_pos (lt_of_lt_of_le hM hrp)) hu_gt
  have hua_pos : 0 < kerrRadiusSq a x + a ^ 2 := by positivity
  have hr_sq : (kerrRadius a x) ^ 2 = kerrRadiusSq a x :=
    Real.sq_sqrt hu_pos.le
  have hu_eq : kerrRadiusSq a x * (kerrRadiusSq a x - kerrShiftedSq a x) =
      a ^ 2 * (x.ofLp 3) ^ 2 := by
    have hsq : (2 * kerrRadiusSq a x - kerrShiftedSq a x) ^ 2 = kerrDiscriminant a x := by
      have h2 : 2 * kerrRadiusSq a x - kerrShiftedSq a x = Real.sqrt (kerrDiscriminant a x) := by
        unfold kerrRadiusSq; ring
      rw [h2, Real.sq_sqrt hdisc_pos.le]
    unfold kerrDiscriminant at hsq
    linarith
  constructor
  · simp only [kerrSpatialNull, WithLp.ofLp_toLp]
    norm_num
    field_simp [hua_pos.ne', hr_pos.ne']
    rw [hr_sq]
    have hexp : (kerrRadius a x * x.ofLp 1 + a * x.ofLp 2) ^ 2 +
        (kerrRadius a x * x.ofLp 2 - x.ofLp 1 * a) ^ 2 =
        (kerrRadiusSq a x + a ^ 2) * ((x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2) := by
      calc (kerrRadius a x * x.ofLp 1 + a * x.ofLp 2) ^ 2 +
            (kerrRadius a x * x.ofLp 2 - x.ofLp 1 * a) ^ 2
          = ((kerrRadius a x) ^ 2 + a ^ 2) * ((x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2) := by ring
        _ = (kerrRadiusSq a x + a ^ 2) * ((x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2) := by rw [hr_sq]
    rw [hexp]
    unfold kerrShiftedSq at hu_eq
    nlinarith
  · simp [kerrSpatialNull]

/-- Smooth unit future-directed timelike observer field
`t_obs = √(1 + H) e₀ - (H / √(1 + H)) e_rad` satisfying `g(t_obs, w) = -w₀ / √(1 + H)`
and `g(t_obs, t_obs) = -1` everywhere on `KerrExterior4 M a`. -/
def kerrUnitObserver (M a : ℝ) (x : SpacetimeModel) : SpacetimeModel :=
  let H := kerrPotentialH M a x
  Real.sqrt (1 + H) • e0_4 - (H / Real.sqrt (1 + H)) • kerrSpatialNull a x

private theorem kerrModelForm_observer {M a : ℝ} (hM : 0 < M) {x : SpacetimeModel}
    (hx : x ∈ KerrExterior4 M a) (w : SpacetimeModel) :
    kerrModelForm M a x (kerrUnitObserver M a x) w =
      -w.ofLp 0 / Real.sqrt (1 + kerrPotentialH M a x) := by
  obtain ⟨_, _, _, hH⟩ := kerr_bounds_of_mem hM hx
  obtain ⟨hrad_norm, hrad0⟩ := kerrSpatialNull_sq_sum hM hx
  have h1H : 0 < 1 + kerrPotentialH M a x := by linarith
  have hs_pos : 0 < Real.sqrt (1 + kerrPotentialH M a x) := Real.sqrt_pos.mpr h1H
  have hs_sq : (Real.sqrt (1 + kerrPotentialH M a x)) ^ 2 = 1 + kerrPotentialH M a x :=
    Real.sq_sqrt h1H.le
  rw [kerrModelForm_apply]
  have he0_0 : e0_4.ofLp 0 = 1 := by simp [e0_4, PiLp.single_eq_same]
  have he0_1 : e0_4.ofLp 1 = 0 := by simp [e0_4]
  have he0_2 : e0_4.ofLp 2 = 0 := by simp [e0_4]
  have he0_3 : e0_4.ofLp 3 = 0 := by simp [e0_4]
  simp only [kerrUnitObserver, kerrNullVec, Fin.sum_univ_four, WithLp.ofLp_add,
    WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, he0_0, he0_1, he0_2, he0_3, hrad0]
  field_simp [hs_pos.ne']
  rw [hs_sq]
  apply eq_of_sub_eq_zero
  calc _ = -(kerrPotentialH M a x) ^ 2 *
          (w.ofLp 0 + w.ofLp 1 * (kerrSpatialNull a x).ofLp 1 +
            w.ofLp 2 * (kerrSpatialNull a x).ofLp 2 + w.ofLp 3 * (kerrSpatialNull a x).ofLp 3) *
          (((kerrSpatialNull a x).ofLp 1) ^ 2 + ((kerrSpatialNull a x).ofLp 2) ^ 2 +
            ((kerrSpatialNull a x).ofLp 3) ^ 2 - 1) := by ring
    _ = 0 := by rw [hrad_norm, sub_self, mul_zero]

/-- Smoothness of the components of `kerrPotentialH` and `kerrNullVec` on `KerrExterior4 M a`. -/
private theorem kerr_components_contDiffOn {M a : ℝ} (hM : 0 < M) :
    ContDiffOn ℝ ∞ (kerrPotentialH M a) (KerrExterior4 M a) ∧
    ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun z => (kerrNullVec a z).ofLp i) (KerrExterior4 M a) := by
  have hrp : M ≤ kerrOuterRadius M a := by
    unfold kerrOuterRadius; linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]
  have hrp_pos : 0 < kerrOuterRadius M a := lt_of_lt_of_le hM hrp
  have hp (i : Fin 4) : ContDiff ℝ ∞ (fun z : SpacetimeModel => z.ofLp i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hS : ContDiff ℝ ∞ (kerrShiftedSq a) := by
    unfold kerrShiftedSq
    exact (((hp 1).pow 2 |>.add ((hp 2).pow 2)).add ((hp 3).pow 2)).sub contDiff_const
  have hDisc : ContDiff ℝ ∞ (kerrDiscriminant a) := by
    unfold kerrDiscriminant
    exact (hS.pow 2).add (contDiff_const.mul ((hp 3).pow 2))
  have hu : ContDiffOn ℝ ∞ (kerrRadiusSq a) (KerrExterior4 M a) := by
    intro x hx
    obtain ⟨hdisc_pos, _, _, _⟩ := kerr_bounds_of_mem hM hx
    unfold kerrRadiusSq
    exact (((hS.contDiffAt.add (hDisc.contDiffAt.sqrt hdisc_pos.ne')).div_const 2)).contDiffWithinAt
  have hr : ContDiffOn ℝ ∞ (kerrRadius a) (KerrExterior4 M a) := by
    intro x hx
    obtain ⟨_, hu_gt, _, _⟩ := kerr_bounds_of_mem hM hx
    have hu_pos : 0 < kerrRadiusSq a x := lt_trans (sq_pos_of_pos hrp_pos) hu_gt
    unfold kerrRadius
    exact ((hu x hx).contDiffAt ((KerrExterior4 M a).isOpen.mem_nhds hx) |>.sqrt hu_pos.ne').contDiffWithinAt
  have hH : ContDiffOn ℝ ∞ (kerrPotentialH M a) (KerrExterior4 M a) := by
    intro x hx
    obtain ⟨_, _, hr_pos, _⟩ := kerr_bounds_of_mem hM hx
    have hden : 0 < (kerrRadius a x) ^ 4 + a ^ 2 * (x.ofLp 3) ^ 2 := by positivity
    have hrx := (hr x hx).contDiffAt ((KerrExterior4 M a).isOpen.mem_nhds hx)
    unfold kerrPotentialH
    exact ((contDiffAt_const.mul (hrx.pow 3)).div
      ((hrx.pow 4).add (contDiffAt_const.mul ((hp 3).contDiffAt.pow 2))) hden.ne').contDiffWithinAt
  refine ⟨hH, ?_⟩
  intro i x hx
  obtain ⟨_, hu_gt, hr_pos, _⟩ := kerr_bounds_of_mem hM hx
  have hu_pos : 0 < kerrRadiusSq a x := lt_trans (sq_pos_of_pos hrp_pos) hu_gt
  have hua_pos : 0 < kerrRadiusSq a x + a ^ 2 := by positivity
  have hux := (hu x hx).contDiffAt ((KerrExterior4 M a).isOpen.mem_nhds hx)
  have hrx := (hr x hx).contDiffAt ((KerrExterior4 M a).isOpen.mem_nhds hx)
  fin_cases i
  · exact (contDiffWithinAt_const (c := (1 : ℝ))).congr
      (fun z _ => by simp [kerrNullVec, kerrSpatialNull, e0_4, PiLp.single_eq_same])
      (by simp [kerrNullVec, kerrSpatialNull, e0_4, PiLp.single_eq_same])
  · exact (((hrx.mul (hp 1).contDiffAt).add
      ((contDiffAt_const (c := a)).mul (hp 2).contDiffAt)).div
      (hux.add (contDiffAt_const (c := a ^ 2))) hua_pos.ne').contDiffWithinAt.congr
      (fun z _ => by simp [kerrNullVec, kerrSpatialNull, e0_4])
      (by simp [kerrNullVec, kerrSpatialNull, e0_4])
  · exact (((hrx.mul (hp 2).contDiffAt).sub
      ((contDiffAt_const (c := a)).mul (hp 1).contDiffAt)).div
      (hux.add (contDiffAt_const (c := a ^ 2))) hua_pos.ne').contDiffWithinAt.congr
      (fun z _ => by simp [kerrNullVec, kerrSpatialNull, e0_4])
      (by simp [kerrNullVec, kerrSpatialNull, e0_4])
  · exact ((hp 3).contDiffAt.div hrx hr_pos.ne').contDiffWithinAt.congr
      (fun z _ => by simp [kerrNullVec, kerrSpatialNull, e0_4])
      (by simp [kerrNullVec, kerrSpatialNull, e0_4])

/-- The smooth 4D Lorentzian Kerr–Schild metric of mass `M > 0` and spin `a`
on `KerrExterior4 M a`, in signature `(−, +, +, +)`. -/
def kerrMetric4 {M : ℝ} (hM : 0 < M) (a : ℝ) : LorentzianMetric I₀ (KerrExterior4 M a) where
  form p := kerrModelForm M a p.1
  smooth_form := by
    intro p
    rw [contMDiffAt_section p]
    obtain ⟨hH, hN⟩ := kerr_components_contDiffOn (M := M) (a := a) hM
    have hModelOn : ContDiffOn ℝ ∞ (kerrModelForm M a) (KerrExterior4 M a) := by
      apply contDiffOn_clm_apply.mpr; intro u
      apply contDiffOn_clm_apply.mpr; intro v
      unfold kerrModelForm
      simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        PiLp.proj_apply, smul_eq_mul]
      exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        ((contDiffOn_const.add ((hH.mul (hN i)).mul (hN j))).mul contDiffOn_const)
    have hModel := hModelOn.contDiffAt ((KerrExterior4 M a).isOpen.mem_nhds p.2)
    have hsub : ContMDiffAt I₀ I₀ ∞ (Subtype.val : KerrExterior4 M a → SpacetimeModel) p :=
      contMDiff_subtype_val.contMDiffAt
    refine (hModel.contMDiffAt.comp p hsub).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt SpacetimeModel p).open_source.mem_nhds (mem_chart_source _ p)] with q hq
    exact opens_inCoordinates_eq p q hq (kerrModelForm M a q.1)
  symmetric := by
    intro p u v
    change kerrModelForm M a p.1 u v = kerrModelForm M a p.1 v u
    rw [kerrModelForm_apply, kerrModelForm_apply]
    ring
  nondegenerate := by
    intro p u v huv
    let u' : SpacetimeModel := u
    let v' : SpacetimeModel := v
    let d : SpacetimeModel := u' - v'
    have hzero (w : SpacetimeModel) : kerrModelForm M a p.1 d w = 0 := by
      have he := DFunLike.congr_fun huv w
      change kerrModelForm M a p.1 u' w = kerrModelForm M a p.1 v' w at he
      have : kerrModelForm M a p.1 d w = kerrModelForm M a p.1 u' w - kerrModelForm M a p.1 v' w := by
        dsimp [d]; rw [map_sub, sub_apply]
      rw [this, sub_eq_zero.mpr he]
    obtain ⟨_, _, _, hH⟩ := kerr_bounds_of_mem hM p.2
    have h1H : 0 < 1 + kerrPotentialH M a p.1 := by linarith
    have hd0 : d.ofLp 0 = 0 := by
      have hobs := hzero (kerrUnitObserver M a p.1)
      have hsym : kerrModelForm M a p.1 d (kerrUnitObserver M a p.1) =
          kerrModelForm M a p.1 (kerrUnitObserver M a p.1) d := by
        rw [kerrModelForm_apply, kerrModelForm_apply]; ring
      rw [hsym, kerrModelForm_observer hM p.2 d] at hobs
      have hs_ne : (Real.sqrt (1 + kerrPotentialH M a p.1)) ≠ 0 := (Real.sqrt_pos.mpr h1H).ne'
      have := (div_eq_zero_iff.mp hobs).resolve_right hs_ne
      linarith
    have hdd := hzero d
    rw [kerrModelForm_apply, hd0] at hdd
    have hterm_nonneg : 0 ≤ kerrPotentialH M a p.1 *
        ((∑ i : Fin 4, (kerrNullVec a p.1).ofLp i * d.ofLp i) *
         (∑ j : Fin 4, (kerrNullVec a p.1).ofLp j * d.ofLp j)) :=
      mul_nonneg hH (mul_self_nonneg _)
    have hd1 : d.ofLp 1 = 0 := by nlinarith [sq_nonneg (d.ofLp 1), sq_nonneg (d.ofLp 2), sq_nonneg (d.ofLp 3)]
    have hd2 : d.ofLp 2 = 0 := by nlinarith [sq_nonneg (d.ofLp 1), sq_nonneg (d.ofLp 2), sq_nonneg (d.ofLp 3)]
    have hd3 : d.ofLp 3 = 0 := by nlinarith [sq_nonneg (d.ofLp 1), sq_nonneg (d.ofLp 2), sq_nonneg (d.ofLp 3)]
    change u' = v'
    apply PiLp.ext; intro k; fin_cases k
    · exact sub_eq_zero.mp hd0
    · exact sub_eq_zero.mp hd1
    · exact sub_eq_zero.mp hd2
    · exact sub_eq_zero.mp hd3
  index_one := by
    intro p
    obtain ⟨_, _, _, hH⟩ := kerr_bounds_of_mem hM p.2
    obtain ⟨_, hrad0⟩ := kerrSpatialNull_sq_sum hM p.2
    have h1H : 0 < 1 + kerrPotentialH M a p.1 := by linarith
    have hs_pos : 0 < Real.sqrt (1 + kerrPotentialH M a p.1) := Real.sqrt_pos.mpr h1H
    let T : SpacetimeModel := kerrUnitObserver M a p.1
    refine ⟨T, ?_, ?_⟩
    · change kerrModelForm M a p.1 T T = -1
      rw [kerrModelForm_observer hM p.2 T]
      have hobs0 : T.ofLp 0 = Real.sqrt (1 + kerrPotentialH M a p.1) := by
        dsimp [T, kerrUnitObserver]
        simp [e0_4, PiLp.single_eq_same, hrad0]
      rw [hobs0, neg_div, div_self hs_pos.ne']
    · intro u horth hne
      let u' : SpacetimeModel := u
      change kerrModelForm M a p.1 T u' = 0 at horth
      rw [kerrModelForm_observer hM p.2 u'] at horth
      have hu0 : u'.ofLp 0 = 0 := by
        have := (div_eq_zero_iff.mp horth).resolve_right hs_pos.ne'
        linarith
      change 0 < kerrModelForm M a p.1 u' u'
      rw [kerrModelForm_apply, hu0]
      have hterm_nonneg : 0 ≤ kerrPotentialH M a p.1 *
          ((∑ i : Fin 4, (kerrNullVec a p.1).ofLp i * u'.ofLp i) *
           (∑ j : Fin 4, (kerrNullVec a p.1).ofLp j * u'.ofLp j)) :=
        mul_nonneg hH (mul_self_nonneg _)
      have hsq_pos : 0 < (u'.ofLp 1) ^ 2 + (u'.ofLp 2) ^ 2 + (u'.ofLp 3) ^ 2 := by
        by_contra hle
        have hle' : (u'.ofLp 1) ^ 2 + (u'.ofLp 2) ^ 2 + (u'.ofLp 3) ^ 2 ≤ 0 := le_of_not_gt hle
        have h1 : u'.ofLp 1 = 0 := by nlinarith [sq_nonneg (u'.ofLp 1), sq_nonneg (u'.ofLp 2), sq_nonneg (u'.ofLp 3)]
        have h2 : u'.ofLp 2 = 0 := by nlinarith [sq_nonneg (u'.ofLp 1), sq_nonneg (u'.ofLp 2), sq_nonneg (u'.ofLp 3)]
        have h3 : u'.ofLp 3 = 0 := by nlinarith [sq_nonneg (u'.ofLp 1), sq_nonneg (u'.ofLp 2), sq_nonneg (u'.ofLp 3)]
        apply hne
        change u' = 0
        apply PiLp.ext; intro k; fin_cases k <;> simp [hu0, h1, h2, h3]
      nlinarith

/-- Standard future time orientation on `(KerrExterior4 M a, kerrMetric4 hM a)`
given by `kerrUnitObserver M a`. -/
def kerrTimeOrientation4 {M : ℝ} (hM : 0 < M) (a : ℝ) :
    TimeOrientation (kerrMetric4 hM a) where
  field p := kerrUnitObserver M a p.1
  continuous := by
    rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨hH, hN⟩ := kerr_components_contDiffOn (M := M) (a := a) hM
    have hObsOn : ContDiffOn ℝ ∞ (kerrUnitObserver M a) (KerrExterior4 M a) := by
      intro x hx
      obtain ⟨_, _, _, hHx0⟩ := kerr_bounds_of_mem hM hx
      have h1Hx : 0 < 1 + kerrPotentialH M a x := by linarith
      have hHx := (hH x hx).contDiffAt ((KerrExterior4 M a).isOpen.mem_nhds hx)
      have hsq := (contDiffAt_const.add hHx).sqrt h1Hx.ne'
      have hSp : ContDiffAt ℝ ∞ (kerrSpatialNull a) x := by
        have hNx : ContDiffAt ℝ ∞ (kerrNullVec a) x := by
          have hpi : ContDiffAt ℝ ∞ (fun z : SpacetimeModel => fun i : Fin 4 => (kerrNullVec a z).ofLp i) x :=
            contDiffAt_pi.mpr fun i => (hN i x hx).contDiffAt ((KerrExterior4 M a).isOpen.mem_nhds hx)
          exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.contDiff.contDiffAt.comp x hpi
        have hsub : kerrSpatialNull a = fun z => kerrNullVec a z - e0_4 := by
          funext z; simp [kerrNullVec]
        rw [hsub]
        exact hNx.sub contDiffAt_const
      unfold kerrUnitObserver
      exact ((hsq.smul contDiffAt_const).sub
        ((hHx.div hsq (Real.sqrt_pos.mpr h1Hx).ne').smul hSp)).contDiffWithinAt
    have hObsAt : ContMDiffAt I₀ I₀ ∞ (fun q : KerrExterior4 M a => kerrUnitObserver M a q.1) p :=
      (hObsOn.contDiffAt ((KerrExterior4 M a).isOpen.mem_nhds p.2)).contMDiffAt.comp p
        contMDiff_subtype_val.contMDiffAt
    have hsec : ContMDiffAt I₀ (𝓘(ℝ, SpacetimeModel)).tangent ∞
        (fun q : KerrExterior4 M a =>
          TotalSpace.mk' SpacetimeModel (E := TangentSpace I₀) q (kerrUnitObserver M a q.1)) p := by
      rw [contMDiffAt_section p]
      refine hObsAt.congr_of_eventuallyEq ?_
      filter_upwards [(chartAt SpacetimeModel p).open_source.mem_nhds (mem_chart_source _ p)] with q hq
      have hlin : ((trivializationAt SpacetimeModel (TangentSpace I₀) p)
          (TotalSpace.mk' SpacetimeModel (E := TangentSpace I₀) q (kerrUnitObserver M a q.1))).2 =
          (trivializationAt SpacetimeModel (TangentSpace I₀) p).continuousLinearMapAt ℝ q
            (kerrUnitObserver M a q.1) := by
        simp only [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply]
        split_ifs with hbq
        · rfl
        · exact False.elim (hbq (by simpa [TangentBundle.trivializationAt_baseSet] using hq))
      exact hlin.trans (opens_triv_clm_eq p q hq (kerrUnitObserver M a q.1))
    exact hsec.continuousAt
  timelike p :=
    (by
      obtain ⟨_, _, _, hH⟩ := kerr_bounds_of_mem hM p.2
      obtain ⟨_, hrad0⟩ := kerrSpatialNull_sq_sum hM p.2
      have h1H : 0 < 1 + kerrPotentialH M a p.1 := by linarith
      have hs_pos : 0 < Real.sqrt (1 + kerrPotentialH M a p.1) := Real.sqrt_pos.mpr h1H
      rw [kerrModelForm_observer hM p.2 (kerrUnitObserver M a p.1)]
      have hobs0 : (kerrUnitObserver M a p.1).ofLp 0 = Real.sqrt (1 + kerrPotentialH M a p.1) := by
        unfold kerrUnitObserver
        simp [e0_4, PiLp.single_eq_same, hrad0]
      rw [hobs0, neg_div, div_self hs_pos.ne']
      norm_num : kerrModelForm M a p.1 (kerrUnitObserver M a p.1) (kerrUnitObserver M a p.1) < 0)

end TruthMines.Results.SmoothConnectedKerrUniqueness
