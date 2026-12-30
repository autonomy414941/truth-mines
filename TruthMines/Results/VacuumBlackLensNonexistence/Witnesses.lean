module

public import TruthMines.Results.VacuumBlackLensNonexistence.Statement
public import TruthMines.Results.VacuumBlackLensNonexistence.LensTopology
import TruthMines.Core.Geometry.Lorentzian.ChartCurvature
import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
import TruthMines.Results.MyersPerryRigidity.ReferenceWitness
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-vacuity witnesses for `SmoothVacuumBlackHoleExterior`

Proves `Claim.nonvacuousWitnesses` by exhibiting an explicit smooth (`C^∞`) five-dimensional
asymptotically flat stationary bi-axisymmetric pure-vacuum (`Ric(g) = 0`) black hole exterior
`mpWitness a ha : SmoothVacuumBlackHoleExterior` for both `a = 0` and `a = 1`:

* **`a = 0` (5D Schwarzschild–Tangherlini):** nondegenerate future horizon (`κ = 1 > 0`,
  `Ω₁ = Ω₂ = 0`, `H ≃ₜ S³`).
* **`a = 1` (5D extremal equal-spin Myers–Perry):** degenerate future horizon (`κ = 0`,
  `Ω₁ = Ω₂ = 1 / 2`, `H ≃ₜ S³`).

Both witnesses are constructed on the open manifold `mpOpen = {x ∈ ℝ⁵ | 0 < r(x)}` from
`MyersPerryRigidity.reference a a`, inheriting pure-vacuum Ricci flatness from
`MyersPerryRigidity.reference_stationaryVacuum a a` and linking to `CohomogeneityOneTorusHorizon`
via `torusGluedSpace_homeomorph_S3`.
-/

set_option autoImplicit false

open scoped ContDiff Manifold BigOperators Topology
open Set Filter Bundle Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.MyersPerryRigidity

namespace TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

/-! ## Section 1: Open manifold `mpOpen = {x ∈ ℝ⁵ | 0 < r(x)}` and chart calculus -/

section OpenManifold

/-- `spatialRadius` agrees identically with `MyersPerryRigidity.r`. -/
theorem spatialRadius_eq_r (x : Coord5) : spatialRadius x = r x := by
  unfold spatialRadius r
  congr 1
  rw [Fin.sum_univ_four]
  rfl

/-- Open coordinate manifold `{x ∈ ℝ⁵ | 0 < r(x)}` carrying the equal-spin Myers–Perry family. -/
def mpOpen : TopologicalSpace.Opens Coord5 :=
  ⟨{x : Coord5 | 0 < spatialRadius x}, by
    simpa only [spatialRadius_eq_r] using Ref.open_domain⟩

/-- Standard coordinate basis of `Coord5 = Fin 5 → ℝ`. -/
def stdBasis5 : Module.Basis (Fin 5) ℝ Coord5 :=
  Pi.basisFun ℝ (Fin 5)

private lemma stdBasis5_apply (i : Fin 5) : stdBasis5 i = Pi.single i (1 : ℝ) := by
  ext j
  simp [stdBasis5, Pi.basisFun_apply, Pi.single_apply]

/-- Canonical point in `mpOpen` at `(0, 1, 0, 0, 0)`. -/
def mpBasepoint : mpOpen :=
  ⟨Pi.single 1 1, by
    change 0 < spatialRadius (Pi.single 1 1)
    rw [spatialRadius_eq_r]
    have : r (Pi.single 1 1) = 1 := by
      unfold r
      rw [Fin.sum_univ_four]
      simp
    rw [this]; norm_num⟩

/-- Global identity chart `mpOpen → Coord5` sending `p ↦ p.1`. -/
def mpChart : OpenPartialHomeomorph mpOpen Coord5 :=
  chartAt Coord5 mpBasepoint

private lemma mpChart_apply (p : mpOpen) : mpChart p = p.1 := rfl

private lemma mpChart_mem_source (p : mpOpen) : p ∈ mpChart.source :=
  ⟨trivial, mem_chart_source Coord5 p.1⟩

private lemma mpChart_mem_maximalAtlas :
    mpChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ mpOpen :=
  IsManifold.chart_mem_maximalAtlas mpBasepoint

private lemma mpChart_target_eq : mpChart.target = (mpOpen : Set Coord5) := by
  ext y
  constructor
  · intro hy
    have hinv := mpChart.right_inv hy
    change (mpChart.symm y).1 = y at hinv
    rw [← hinv]
    exact (mpChart.symm y).2
  · intro hy
    have hsrc : (⟨y, hy⟩ : mpOpen) ∈ mpChart.source := mpChart_mem_source ⟨y, hy⟩
    exact mpChart.map_source hsrc

private lemma mpChart_symm_val {y : Coord5} (hy : y ∈ mpChart.target) :
    (mpChart.symm y).1 = y := by
  have := mpChart.right_inv hy
  simpa [mpChart_apply] using this

private lemma mpOpen_chartAt_eq (p : mpOpen) : chartAt Coord5 p = mpChart := rfl

private lemma mfderiv_mpOpen_val_apply (p : mpOpen) (v : Coord5) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5) p v = v := by
  have hmd : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5) p :=
    (contMDiff_subtype_val (U := mpOpen) (n := ∞)).mdifferentiable (by simp) p
  have hev : ((Subtype.val : mpOpen → Coord5) ∘ (chartAt Coord5 p).symm) =ᶠ[𝓝 p.1] id := by
    filter_upwards [mpOpen.isOpen.mem_nhds p.2] with z hz
    change (mpChart.symm z).1 = z
    exact mpChart_symm_val (by rwa [mpChart_target_eq])
  simp only [mfderiv, hmd, ↓reduceIte]
  simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, chartAt_self_eq,
    Function.id_comp, Function.comp_id, range_id, fderivWithin_univ]
  rw [show (↑(OpenPartialHomeomorph.refl Coord5) : Coord5 → Coord5) = id from rfl,
    Function.id_comp, show (chartAt Coord5 p : mpOpen → Coord5) p = p.1 from rfl,
    hev.fderiv_eq, fderiv_id]
  rfl

private lemma mfderiv_mpChart_symm_apply {y : Coord5} (hy : y ∈ (mpOpen : Set Coord5)) (w : Coord5) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) mpChart.symm y w = w := by
  have hyt : y ∈ mpChart.target := by rwa [mpChart_target_eq]
  have hmd : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) mpChart.symm y :=
    (contMDiffAt_symm_of_mem_maximalAtlas mpChart_mem_maximalAtlas hyt).mdifferentiableAt (by simp)
  have hsub : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5) (mpChart.symm y) :=
    (contMDiff_subtype_val (U := mpOpen) (n := ∞)).mdifferentiable (by simp) (mpChart.symm y)
  have h1 := DFunLike.congr_fun (mfderiv_comp y hsub hmd) w
  change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ((Subtype.val : mpOpen → Coord5) ∘ mpChart.symm) y w =
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5) (mpChart.symm y)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) mpChart.symm y w) at h1
  rw [mfderiv_mpOpen_val_apply (mpChart.symm y) (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) mpChart.symm y w)] at h1
  have heq : ((Subtype.val : mpOpen → Coord5) ∘ mpChart.symm) =ᶠ[𝓝 y] id := by
    filter_upwards [mpOpen.isOpen.mem_nhds hy] with z hz
    exact mpChart_symm_val (by rwa [mpChart_target_eq])
  rw [mfderiv_eq_fderiv, heq.fderiv_eq, fderiv_id] at h1
  exact h1.symm

private lemma contMDiffAt_mpOpen_of_val {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {f : E' → mpOpen} {x : E'}
    (hf : ContDiffAt ℝ ∞ (fun y => (f y).1) x) :
    ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, Coord5) ∞ f x := by
  have hsymm : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ mpChart.symm (f x).1 :=
    contMDiffAt_symm_of_mem_maximalAtlas mpChart_mem_maximalAtlas
      (by rw [mpChart_target_eq]; exact (f x).2)
  have hcomp : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, Coord5) ∞ (mpChart.symm ∘ fun y => (f y).1) x :=
    hsymm.comp x hf.contMDiffAt
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards with y
  exact (mpChart.left_inv (mpChart_mem_source (f y))).symm

private lemma contMDiff_mpOpen_of_val_manifold {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {f : M' → mpOpen} (hf : ContMDiff I' 𝓘(ℝ, Coord5) ∞ (fun y => (f y).1)) :
    ContMDiff I' 𝓘(ℝ, Coord5) ∞ f := by
  intro x
  have hsymm : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ mpChart.symm (f x).1 :=
    contMDiffAt_symm_of_mem_maximalAtlas mpChart_mem_maximalAtlas
      (by rw [mpChart_target_eq]; exact (f x).2)
  have hcomp : ContMDiffAt I' 𝓘(ℝ, Coord5) ∞ (mpChart.symm ∘ fun y => (f y).1) x :=
    hsymm.comp x (hf x)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards with y
  exact (mpChart.left_inv (mpChart_mem_source (f y))).symm

private lemma mdifferentiableAt_mpOpen_of_val {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {f : E' → mpOpen} {x : E'}
    (hf : DifferentiableAt ℝ (fun y => (f y).1) x) :
    MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, Coord5) f x := by
  have hsymm : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) mpChart.symm (f x).1 :=
    (contMDiffAt_symm_of_mem_maximalAtlas mpChart_mem_maximalAtlas
      (by rw [mpChart_target_eq]; exact (f x).2)).mdifferentiableAt (by simp)
  have hcomp : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, Coord5) (mpChart.symm ∘ fun y => (f y).1) x :=
    hsymm.comp x hf.mdifferentiableAt
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards with y
  exact (mpChart.left_inv (mpChart_mem_source (f y))).symm

private lemma mdifferentiableAt_mpOpen_self {f : mpOpen → mpOpen} {F : Coord5 → Coord5}
    (hf : ∀ p : mpOpen, (f p).1 = F p.1) (p : mpOpen) (hF : DifferentiableAt ℝ F p.1) :
    MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p := by
  have hsymm : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) mpChart.symm ((F ∘ Subtype.val) p) := by
    have := (contMDiffAt_symm_of_mem_maximalAtlas mpChart_mem_maximalAtlas
      (by rw [mpChart_target_eq]; exact (f p).2)).mdifferentiableAt (by simp)
    simpa [hf p] using this
  have hsub : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5) p :=
    (contMDiff_subtype_val (U := mpOpen) (n := ∞)).mdifferentiable (by simp) p
  have hval : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (F ∘ Subtype.val) p :=
    hF.mdifferentiableAt.comp p hsub
  have hcomp : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (mpChart.symm ∘ (F ∘ Subtype.val)) p :=
    hsymm.comp p hval
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards with q
  change f q = mpChart.symm (F q.1)
  rw [← hf q]
  exact (mpChart.left_inv (mpChart_mem_source (f q))).symm

private lemma mfderiv_mpOpen_eq_fderiv_apply {f : mpOpen → mpOpen} {F : Coord5 → Coord5}
    (hf : ∀ p : mpOpen, (f p).1 = F p.1) (p : mpOpen)
    (hF : DifferentiableAt ℝ F p.1) (v : Coord5) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p v = fderiv ℝ F p.1 v := by
  have hmd := mdifferentiableAt_mpOpen_self hf p hF
  have hsub : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5) (f p) :=
    (contMDiff_subtype_val (U := mpOpen) (n := ∞)).mdifferentiable (by simp) (f p)
  have hsub_p : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5) p :=
    (contMDiff_subtype_val (U := mpOpen) (n := ∞)).mdifferentiable (by simp) p
  have h1 := DFunLike.congr_fun (mfderiv_comp p hsub hmd) v
  have hval : (Subtype.val ∘ f) = F ∘ Subtype.val := funext hf
  rw [hval, mfderiv_comp p hF.mdifferentiableAt hsub_p] at h1
  change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F p.1
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5) p v) =
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5) (f p)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p v) at h1
  rw [mfderiv_mpOpen_val_apply (f p) (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) f p v),
      mfderiv_mpOpen_val_apply p v, mfderiv_eq_fderiv] at h1
  exact h1.symm

private lemma mfderiv_mpOpen_real_eq_fderiv_apply {f : mpOpen → ℝ} {F : Coord5 → ℝ}
    (hf : ∀ p : mpOpen, f p = F p.1) (p : mpOpen)
    (hF : DifferentiableAt ℝ F p.1) (v : Coord5) :
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) f p v = fderiv ℝ F p.1 v := by
  have hsub_p : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5) p :=
    (contMDiff_subtype_val (U := mpOpen) (n := ∞)).mdifferentiable (by simp) p
  have hval : f = F ∘ Subtype.val := funext hf
  have h1 := DFunLike.congr_fun (hval ▸ mfderiv_comp p hF.mdifferentiableAt hsub_p) v
  change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) f p v =
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) F p.1
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5) p v) at h1
  rw [h1, mfderiv_mpOpen_val_apply p v, mfderiv_eq_fderiv]
  rfl

private lemma mfderiv_real_mpOpen_eq_deriv {γ : ℝ → mpOpen} (t : ℝ)
    (hγ : DifferentiableAt ℝ (fun s => (γ s).1) t) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ t (1 : ℝ) = deriv (fun s => (γ s).1) t := by
  have hmd := mdifferentiableAt_mpOpen_of_val hγ
  have hsub : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5) (γ t) :=
    (contMDiff_subtype_val (U := mpOpen) (n := ∞)).mdifferentiable (by simp) (γ t)
  have h1 := DFunLike.congr_fun (mfderiv_comp t hsub hmd) (1 : ℝ)
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s => (γ s).1) t (1 : ℝ) =
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5) (γ t)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ t (1 : ℝ)) at h1
  rw [mfderiv_mpOpen_val_apply (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ t (1 : ℝ))] at h1
  rw [← h1, mfderiv_eq_fderiv]
  change fderiv ℝ (fun s => (γ s).1) t (1 : ℝ) = deriv (fun s => (γ s).1) t
  exact hγ.hasFDerivAt.hasDerivAt.deriv.symm

private lemma contMDiff_mpOpen_of_contDiffOn {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {F : Coord5 → E'} (hF : ContDiffOn ℝ ∞ F (mpOpen : Set Coord5)) :
    ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, E') ∞ (fun p : mpOpen => F p.1) := by
  intro p
  exact (hF.contDiffAt (mpOpen.isOpen.mem_nhds p.2)).contMDiffAt.comp p
    contMDiff_subtype_val.contMDiffAt

private lemma mpOpen_triv_symmL (p q : mpOpen) (w : Coord5) :
    (trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p).symmL ℝ q w = w := by
  have hq : q ∈ (chartAt Coord5 p).source := mpChart_mem_source q
  have hbq : q ∈ (trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hq
  let t := trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p
  let e := t.continuousLinearEquivAt ℝ q hbq
  have hj : mvfderiv 𝓘(ℝ, Coord5) (chartAt Coord5 p) q = e.toContinuousLinearMap :=
    (AtlasConnection.mvfderiv_chart_trivialization p q hq).trans (t.coe_continuousLinearEquivAt_eq' hbq).symm
  have hid (x : TangentSpace 𝓘(ℝ, Coord5) q) : e x = x := by
    have h1 : (mvfderiv 𝓘(ℝ, Coord5) (chartAt Coord5 p) q) x = e x := DFunLike.congr_fun hj x
    rw [← h1]
    exact mfderiv_mpOpen_val_apply q x
  have hv : t.symmL ℝ q = e.symm.toContinuousLinearMap :=
    (t.symm_continuousLinearEquivAt_eq' hbq).symm
  change t.symmL ℝ q w = w
  rw [hv]
  have h1 : e (e.symm w) = w := e.apply_symm_apply w
  rwa [hid (e.symm w)] at h1

private lemma mpOpen_triv_apply (p q : mpOpen) (w : TangentSpace 𝓘(ℝ, Coord5) q) :
    (trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p ⟨q, w⟩).2 = w := by
  have hq : q ∈ (chartAt Coord5 p).source := mpChart_mem_source q
  have hbq : q ∈ (trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hq
  let t := trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p
  let e := t.continuousLinearEquivAt ℝ q hbq
  have hj : mvfderiv 𝓘(ℝ, Coord5) (chartAt Coord5 p) q = e.toContinuousLinearMap :=
    (AtlasConnection.mvfderiv_chart_trivialization p q hq).trans (t.coe_continuousLinearEquivAt_eq' hbq).symm
  have h1 : (t ⟨q, w⟩).2 = e w := by
    change (t ⟨q, w⟩).2 = t.continuousLinearEquivAt ℝ q hbq w
    simp [Trivialization.continuousLinearEquivAt_apply]
  rw [show trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p = t from rfl, h1]
  have h2 : (mvfderiv 𝓘(ℝ, Coord5) (chartAt Coord5 p) q) w = e w := DFunLike.congr_fun hj w
  rw [← h2]
  exact mfderiv_mpOpen_val_apply q w

private lemma contMDiff_mpOpen_tangentField
    {X : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Coord5) mpOpen} {F : Coord5 → Coord5}
    (hX : ∀ p : mpOpen, X p = F p.1)
    (hF : ContDiffOn ℝ ∞ F (mpOpen : Set Coord5)) :
    ContMDiff 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent ∞
      (fun p : mpOpen => TotalSpace.mk' Coord5 p (X p)) := by
  intro p
  rw [contMDiffAt_section p]
  refine ((contMDiff_mpOpen_of_contDiffOn hF) p).congr_of_eventuallyEq ?_
  filter_upwards with q
  change (trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p ⟨q, X q⟩).2 = F q.1
  rw [mpOpen_triv_apply p q (X q)]
  exact hX q

end OpenManifold

/-! ## Section 2: Equal-spin Myers–Perry Lorentzian metric and time orientation -/

section MetricAndTimeOrientation

/-- Continuous bilinear form on `Coord5` associated to a `5 × 5` matrix. -/
def matCLM (A : Matrix (Fin 5) (Fin 5) ℝ) : Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => LinearMap.toContinuousLinearMap
        { toFun := fun v => u ⬝ᵥ A *ᵥ v
          map_add' := fun v₁ v₂ => by simp [Matrix.mulVec_add, dotProduct_add]
          map_smul' := fun c v => by simp [Matrix.mulVec_smul, dotProduct_smul] }
      map_add' := fun u₁ u₂ => by
        ext v; simp [add_dotProduct]
      map_smul' := fun c u => by
        ext v; simp [smul_dotProduct] }

private lemma matCLM_apply (A : Matrix (Fin 5) (Fin 5) ℝ) (u v : Coord5) :
    matCLM A u v = form A u v := by
  rw [Ref.form_dot]
  rfl

private lemma omega_equal (a : ℝ) {x : Coord5} (hx : 0 < r x) :
    Ref.omega a a x = r x ^ 2 + a ^ 2 := by
  unfold Ref.omega
  linear_combination a ^ 2 * (Ref.unit hx)

/-- Future-directed timelike vector field `V_a(x) = (1 + m/σ) e₀ - (m/σ) n(x)`,
which satisfies the exact identity `g(V_a(x), u) = -u 0` for every `u ∈ ℝ⁵`. -/
def mpTimeVec (a : ℝ) (x : Coord5) : Coord5 :=
  (1 + Ref.mass a a / Ref.omega a a x) • Pi.single 0 1 -
    (Ref.mass a a / Ref.omega a a x) • Ref.n x

private lemma mpTimeVec_dot_n (a : ℝ) {x : Coord5} (hx : 0 < r x) :
    Ref.n x ⬝ᵥ mpTimeVec a x = -(Ref.mass a a / Ref.omega a a x) := by
  simp only [mpTimeVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have h0 : Ref.n x ⬝ᵥ Pi.single 0 (1 : ℝ) = 0 := by
    simp [dotProduct, Pi.single_apply, Ref.n_time]
  have h1 : Ref.n x ⬝ᵥ Ref.n x = 1 := by
    simp only [dotProduct, Fin.sum_univ_five, Ref.n_time, zero_mul, zero_add]
    have hu := Ref.unit hx
    linarith [sq (Ref.n x 1), sq (Ref.n x 2), sq (Ref.n x 3), sq (Ref.n x 4)]
  rw [h0, h1]; ring

private lemma mpTimeVec_dot_dv (a : ℝ) {x : Coord5} (hx : 0 < r x) :
    Ref.dv x ⬝ᵥ mpTimeVec a x = 1 := by
  rw [Ref.dv_apply, mpTimeVec_dot_n a hx]
  simp [mpTimeVec, Ref.n_time]

private lemma mpTimeVec_dot_dn (a : ℝ) {x : Coord5} (hx : 0 < r x)
    (k : Fin 5) (hk : k ≠ 0) :
    Ref.dn x k ⬝ᵥ mpTimeVec a x = 0 := by
  rw [Ref.dn_apply, mpTimeVec_dot_n a hx]
  simp only [mpTimeVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hk, mul_zero,
    zero_sub]
  rw [div_eq_zero_iff]
  left; ring

private lemma mpTimeVec_dot_spin (a : ℝ) {x : Coord5} (hx : 0 < r x) :
    Ref.spin a a x ⬝ᵥ mpTimeVec a x = 0 := by
  rw [Ref.spin_apply,
    mpTimeVec_dot_dn a hx 1 (by decide), mpTimeVec_dot_dn a hx 2 (by decide),
    mpTimeVec_dot_dn a hx 3 (by decide), mpTimeVec_dot_dn a hx 4 (by decide)]
  ring

/-- Key identity: `g(V_a(x), u) = -u 0` for all `u ∈ ℝ⁵` and all `x` with `r(x) > 0`. -/
theorem form_mpTimeVec (a : ℝ) {x : Coord5} (hx : 0 < r x) (u : Coord5) :
    form (reference a a x) (mpTimeVec a x) u = -u 0 := by
  rw [Ref.evaluate,
    mpTimeVec_dot_n a hx, mpTimeVec_dot_dv a hx, mpTimeVec_dot_spin a hx,
    mpTimeVec_dot_dn a hx 1 (by decide), mpTimeVec_dot_dn a hx 2 (by decide),
    mpTimeVec_dot_dn a hx 3 (by decide), mpTimeVec_dot_dn a hx 4 (by decide),
    Ref.dv_apply]
  ring

theorem form_mpTimeVec_self (a : ℝ) {x : Coord5} (hx : 0 < r x) :
    form (reference a a x) (mpTimeVec a x) (mpTimeVec a x) =
      -(1 + Ref.mass a a / Ref.omega a a x) := by
  rw [form_mpTimeVec a hx]
  simp [mpTimeVec, Ref.n_time]

/-- Smooth Lorentzian metric on `mpOpen` given by `MyersPerryRigidity.reference a a`. -/
def mpMetric (a : ℝ) : LorentzianMetric 𝓘(ℝ, Coord5) mpOpen where
  form p := (matCLM (reference a a p.1) :
    TangentSpace 𝓘(ℝ, Coord5) p →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) p →L[ℝ] ℝ)
  smooth_form := by
    intro p
    let s : ∀ x : mpOpen, TangentSpace 𝓘(ℝ, Coord5) x →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) x →L[ℝ] ℝ :=
      fun x => matCLM (reference a a x.1)
    change ContMDiffAt 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5).prod 𝓘(ℝ, Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ) x (s x)) p
    rw [contMDiffAt_section p]
    have hcd : ContDiffOn ℝ ∞ (fun x : Coord5 => matCLM (reference a a x)) (mpOpen : Set Coord5) := by
      apply contDiffOn_clm_apply.mpr
      intro u
      apply contDiffOn_clm_apply.mpr
      intro v
      have h : (fun x : Coord5 => matCLM (reference a a x) u v) =
          fun x => ∑ i : Fin 5, ∑ j : Fin 5, u i * (reference a a x i j * v j) := by
        ext x
        simp [matCLM, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [h]
      refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
      have hsm := Ref.smooth a a i j
      have hdom : (mpOpen : Set Coord5) = {x : Coord5 | 0 < r x} := by
        ext x; change 0 < spatialRadius x ↔ 0 < r x; rw [spatialRadius_eq_r]
      rw [hdom]
      exact contDiffOn_const.mul (hsm.mul contDiffOn_const)
    refine ((contMDiff_mpOpen_of_contDiffOn hcd) p).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt Coord5 p).open_source.mem_nhds (mem_chart_source _ p)] with q hq
    ext u v
    have hbq : q ∈ (trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet] using hq
    have hbase : q ∈ (trivializationAt (Coord5 →L[ℝ] ℝ)
        (fun x : mpOpen => TangentSpace 𝓘(ℝ, Coord5) x →L[ℝ] ℝ) p).baseSet := ⟨hbq, mem_univ _⟩
    change (ContinuousLinearMap.inCoordinates Coord5 (TangentSpace 𝓘(ℝ, Coord5))
        (Coord5 →L[ℝ] ℝ) (fun x : mpOpen => TangentSpace 𝓘(ℝ, Coord5) x →L[ℝ] ℝ) p q p q
        (matCLM (reference a a q.1))) u v =
      matCLM (reference a a q.1) u v
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
      hbase, hom_trivializationAt_apply, ite_true, mpOpen_triv_symmL]
    simp
    change (matCLM (reference a a q.1)
        ((trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p).symmL ℝ q u)) v =
      matCLM (reference a a q.1) u v
    rw [mpOpen_triv_symmL]
  symmetric p u v := by
    let u' : Coord5 := u
    let v' : Coord5 := v
    change matCLM (reference a a p.1) u' v' = matCLM (reference a a p.1) v' u'
    simp only [matCLM_apply, Ref.form_dot]
    have hsym := Ref.symmetric a a p.1
    calc u' ⬝ᵥ (reference a a p.1) *ᵥ v'
        = (reference a a p.1)ᵀ *ᵥ u' ⬝ᵥ v' := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = (reference a a p.1) *ᵥ u' ⬝ᵥ v' := by rw [hsym]
      _ = v' ⬝ᵥ (reference a a p.1) *ᵥ u' := dotProduct_comm _ _
  nondegenerate p := by
    intro u₁ u₂ h
    let v₁ : Coord5 := u₁
    let v₂ : Coord5 := u₂
    have hx : 0 < r p.1 := (spatialRadius_eq_r p.1) ▸ p.2
    have hdet : (reference a a p.1).det ≠ 0 := (Ref.det_neg a a hx).ne
    have hmul : (reference a a p.1) *ᵥ (v₁ - v₂) = 0 := by
      ext j
      have hj : matCLM (reference a a p.1) v₁ (Pi.single j 1) =
          matCLM (reference a a p.1) v₂ (Pi.single j 1) :=
        DFunLike.congr_fun h (Pi.single j 1)
      simp only [matCLM_apply, Ref.form_dot] at hj
      have hsym := Ref.symmetric a a p.1
      have h1 : (reference a a p.1) *ᵥ v₁ ⬝ᵥ Pi.single j 1 = v₁ ⬝ᵥ (reference a a p.1) *ᵥ Pi.single j 1 := by
        rw [← Matrix.vecMul_transpose, hsym, Matrix.dotProduct_mulVec]
      have h2 : (reference a a p.1) *ᵥ v₂ ⬝ᵥ Pi.single j 1 = v₂ ⬝ᵥ (reference a a p.1) *ᵥ Pi.single j 1 := by
        rw [← Matrix.vecMul_transpose, hsym, Matrix.dotProduct_mulVec]
      have h3 : ((reference a a p.1) *ᵥ (v₁ - v₂)) j =
          ((reference a a p.1) *ᵥ v₁) j - ((reference a a p.1) *ᵥ v₂) j := by
        simp [Matrix.mulVec_sub]
      have hj1 : ((reference a a p.1) *ᵥ v₁) j = (reference a a p.1) *ᵥ v₁ ⬝ᵥ Pi.single j 1 := by
        simp [dotProduct, Pi.single_apply]
      have hj2 : ((reference a a p.1) *ᵥ v₂) j = (reference a a p.1) *ᵥ v₂ ⬝ᵥ Pi.single j 1 := by
        simp [dotProduct, Pi.single_apply]
      rw [h3, hj1, hj2, h1, h2, hj, sub_self]
      rfl
    have hunit : IsUnit (reference a a p.1).det := isUnit_iff_ne_zero.mpr hdet
    have hzero : v₁ - v₂ = 0 := by
      have := congrArg ((reference a a p.1)⁻¹ *ᵥ ·) hmul
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
    exact sub_eq_zero.mp hzero
  index_one p := by
    have hx : 0 < r p.1 := (spatialRadius_eq_r p.1) ▸ p.2
    have hm : 0 < Ref.mass a a := by unfold Ref.mass; positivity
    have hω : 0 < Ref.omega a a p.1 := Ref.omega_pos hx a a
    let c : ℝ := 1 + Ref.mass a a / Ref.omega a a p.1
    have hc : 0 < c := by positivity
    let t : Coord5 := (Real.sqrt c)⁻¹ • mpTimeVec a p.1
    refine ⟨t, ?_, ?_⟩
    · change matCLM (reference a a p.1) t t = -1
      rw [matCLM_apply]
      simp only [t, Ref.form_dot, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [← Ref.form_dot, form_mpTimeVec_self a hx]
      have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
      have hne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
      calc (Real.sqrt c)⁻¹ * ((Real.sqrt c)⁻¹ * -(1 + Ref.mass a a / Ref.omega a a p.1))
          = -(c / Real.sqrt c ^ 2) := by dsimp [c]; field_simp [hne]
        _ = -1 := by rw [hsq, div_self hc.ne']
    · intro u horth hne
      let u' : Coord5 := u
      have hu0 : u' 0 = 0 := by
        have h0 : (Real.sqrt c)⁻¹ * form (reference a a p.1) (mpTimeVec a p.1) u' = 0 := by
          have : form (reference a a p.1) t u' = 0 := by
            rw [← matCLM_apply]; exact horth
          simpa only [t, Ref.form_dot, smul_dotProduct, smul_eq_mul] using this
        rw [form_mpTimeVec a hx] at h0
        have hinv : (Real.sqrt c)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hc).ne'
        rcases mul_eq_zero.mp h0 with h1 | h2
        · exact (hinv h1).elim
        · linarith
      change 0 < matCLM (reference a a p.1) u' u'
      rw [matCLM_apply]
      exact Ref.spatial a a hx u' hu0 hne

/-- Global continuous time orientation on `mpOpen` given by `mpTimeVec a`. -/
def mpTimeOrient (a : ℝ) : TimeOrientation (mpMetric a) where
  field p := mpTimeVec a p.1
  continuous := by
    have hdom : (mpOpen : Set Coord5) = {x : Coord5 | 0 < r x} := by
      ext x; change 0 < spatialRadius x ↔ 0 < r x; rw [spatialRadius_eq_r]
    have hcd : ContDiffOn ℝ ∞ (mpTimeVec a) (mpOpen : Set Coord5) := by
      rw [hdom]
      have hsm_n : ContDiffOn ℝ ∞ Ref.n {x : Coord5 | 0 < r x} := by
        refine contDiffOn_pi.mpr fun i => ?_
        by_cases hi : i = 0
        · simp [Ref.n, hi]; exact contDiffOn_const
        · simp only [Ref.n, ite_eq_right hi]
          exact ((ContinuousLinearMap.proj (R := ℝ) i).contDiff.contDiffOn).div Ref.smooth_r
            fun x hx => hx.ne'
      have hsm_ω : ContDiffOn ℝ ∞ (Ref.omega a a) {x : Coord5 | 0 < r x} := by
        have heq : EqOn (Ref.omega a a) (fun x => r x ^ 2 + a ^ 2) {x : Coord5 | 0 < r x} :=
          fun x hx => omega_equal a hx
        exact ((Ref.smooth_r.pow 2).add contDiffOn_const).congr heq
      have hω_ne : ∀ x ∈ {x : Coord5 | 0 < r x}, Ref.omega a a x ≠ 0 := fun x hx =>
        (Ref.omega_pos hx a a).ne'
      unfold mpTimeVec
      exact ((contDiffOn_const.add (contDiffOn_const.div hsm_ω hω_ne)).smul contDiffOn_const).sub
        ((contDiffOn_const.div hsm_ω hω_ne).smul hsm_n)
    exact (contMDiff_mpOpen_tangentField (X := fun p => mpTimeVec a p.1) (fun _ => rfl) hcd).continuous
  timelike p := by
    have hx : 0 < r p.1 := (spatialRadius_eq_r p.1) ▸ p.2
    have hm : 0 < Ref.mass a a := by unfold Ref.mass; positivity
    have hω : 0 < Ref.omega a a p.1 := Ref.omega_pos hx a a
    change matCLM (reference a a p.1) (mpTimeVec a p.1) (mpTimeVec a p.1) < 0
    rw [matCLM_apply, form_mpTimeVec_self a hx]
    have : 0 < Ref.mass a a / Ref.omega a a p.1 := div_pos hm hω
    linarith

/-- Every nonzero future-causal vector in `(mpOpen, mpMetric a, mpTimeOrient a)` has strictly
positive `x₀`-component (`0 < u 0`). -/
theorem futureCausal_time_pos (a : ℝ) {p : mpOpen} {u : Coord5}
    (hc : (mpMetric a).FutureCausalAt ((mpTimeOrient a).field p) u) (hne : u ≠ 0) :
    0 < u 0 := by
  have hx : 0 < r p.1 := (spatialRadius_eq_r p.1) ▸ p.2
  have hle : form (reference a a p.1) u u ≤ 0 := by
    rw [← matCLM_apply]; exact hc.1
  have hor : form (reference a a p.1) (mpTimeVec a p.1) u ≤ 0 := by
    rw [← matCLM_apply]; exact hc.2
  rw [form_mpTimeVec a hx] at hor
  have hnn : 0 ≤ u 0 := by linarith
  rcases hnn.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hpos := Ref.spatial a a hx u heq.symm hne
    linarith

/-- Along any future-causal relation `Causal p q`, either `p = q` or `p.1 0 < q.1 0`. -/
theorem causal_time_lt_or_eq (a : ℝ) {p q : mpOpen}
    (h : (mpTimeOrient a).Causal p q) : p = q ∨ p.1 0 < q.1 0 := by
  have hstep : ∀ {x y : mpOpen}, (mpTimeOrient a).CausalPiece x y → x.1 0 < y.1 0 := by
    rintro x y ⟨c, hc⟩
    have hf : ∀ t ∈ Icc c.start c.finish,
        HasDerivAt (fun s => (c.curve s).1 0) ((curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve t) 0) t := by
      intro t ht
      have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) c.curve t :=
        (c.smooth t ht).mdifferentiableAt (by simp)
      have hval : DifferentiableAt ℝ (fun s => (c.curve s).1) t := by
        have hcomp := ((contMDiff_subtype_val (U := mpOpen) (n := ∞)).mdifferentiable (by simp)
          (c.curve t)).comp t hmd
        exact hcomp.differentiableAt
      have hvel : curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve t = deriv (fun s => (c.curve s).1) t :=
        mfderiv_real_mpOpen_eq_deriv t hval
      rw [hvel]
      exact (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 5)).hasFDerivAt.comp_hasDerivAt t hval.hasDerivAt
    have hmono : StrictMonoOn (fun s => (c.curve s).1 0) (Icc c.start c.finish) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc c.start c.finish) ?_ ?_
      · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
      · intro t ht
        have hmem : t ∈ Icc c.start c.finish := interior_subset ht
        rw [(hf t hmem).deriv]
        exact futureCausal_time_pos a (hc t hmem).1 (hc t hmem).2
    have hlt := hmono (left_mem_Icc.mpr c.ordered.le) (right_mem_Icc.mpr c.ordered.le) c.ordered
    dsimp only at hlt
    rwa [c.start_eq, c.finish_eq] at hlt
  induction h with
  | refl => exact Or.inl rfl
  | tail hab hbc ih =>
    right
    rcases ih with rfl | hlt
    · exact hstep hbc
    · exact hlt.trans (hstep hbc)

end MetricAndTimeOrientation

/-! ## Section 3: Intrinsic pure-vacuum proof `Ric(g) = 0` on `mpOpen` -/

section IntrinsicVacuum

private lemma mpChart_field_eq (p : mpOpen) (v : Coord5) :
    AtlasChart.field mpChart v p = v := by
  unfold AtlasChart.field VectorField.mpullback
  have h1 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (mpChart : mpOpen → Coord5) p =
      (ContinuousLinearEquiv.refl ℝ Coord5).toContinuousLinearMap := by
    ext w
    exact mfderiv_mpOpen_val_apply p w
  have h2 : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (mpChart : mpOpen → Coord5) p).inverse =
      ContinuousLinearMap.id ℝ Coord5 := by
    rw [h1]
    exact ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.refl ℝ Coord5)
  change (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (mpChart : mpOpen → Coord5) p).inverse v = v
  rw [h2]; rfl

private lemma mpChart_mvfderiv_eq (p : mpOpen) (v : Coord5) :
    mvfderiv 𝓘(ℝ, Coord5) mpChart p v = v :=
  mfderiv_mpOpen_val_apply p v

private lemma mpMetric_connectionCoefficient_eq (a : ℝ)
    (D : CovariantDerivative 𝓘(ℝ, Coord5) Coord5 (TangentSpace 𝓘(ℝ, Coord5) : mpOpen → Type _))
    (hmet : (mpMetric a).toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0) (p : mpOpen) (σ i j : Fin 5) :
    AtlasChart.connectionCoefficient stdBasis5 mpChart D p σ i j =
      Coordinate.christoffel (fun k f x => fderiv ℝ f x (Pi.single k 1)) (reference a a) p.1 σ i j := by
  have hc := mpChart_mem_maximalAtlas
  have hp : p ∈ mpChart.source := mpChart_mem_source p
  have hx : 0 < r p.1 := (spatialRadius_eq_r p.1) ▸ p.2
  have hdet : (reference a a p.1).det ≠ 0 := (Ref.det_neg a a hx).ne
  have hsym := Ref.symmetric a a p.1
  let Γ_int : Fin 5 → ℝ := fun τ => AtlasChart.connectionCoefficient stdBasis5 mpChart D p τ i j
  let Γ_coord : Fin 5 → ℝ := fun τ =>
    Coordinate.christoffel (fun k f x => fderiv ℝ f x (Pi.single k 1)) (reference a a) p.1 τ i j
  have hvec_eq : ∀ k : Fin 5,
      ((reference a a p.1) *ᵥ Γ_int) k = ((reference a a p.1) *ᵥ Γ_coord) k := by
    intro k
    have hkos := (mpMetric a).toPseudoRiemannianMetric.koszul D hmet htor p
      (AtlasChart.field mpChart (stdBasis5 i))
      (AtlasChart.field mpChart (stdBasis5 j))
      (AtlasChart.field mpChart (stdBasis5 k))
      (AtlasChart.field_mdifferentiable mpChart hc _ hp)
      (AtlasChart.field_mdifferentiable mpChart hc _ hp)
      (AtlasChart.field_mdifferentiable mpChart hc _ hp)
    rw [AtlasChart.field_bracket mpChart hc _ _ hp,
        AtlasChart.field_bracket mpChart hc _ _ hp,
        AtlasChart.field_bracket mpChart hc _ _ hp] at hkos
    simp only [map_zero, _root_.zero_apply, sub_zero, add_zero] at hkos
    have hrate : ∀ l m n : Fin 5,
        (mpMetric a).toPseudoRiemannianMetric.metricRate
          (AtlasChart.field mpChart (stdBasis5 l))
          (AtlasChart.field mpChart (stdBasis5 m))
          (AtlasChart.field mpChart (stdBasis5 n)) p =
        fderiv ℝ (fun x => reference a a x m n) p.1 (Pi.single l 1) := by
      intro l m n
      unfold PseudoRiemannianMetric.metricRate
      have harg : AtlasChart.field mpChart (stdBasis5 l) p = Pi.single l 1 := by
        rw [mpChart_field_eq, stdBasis5_apply]
      rw [harg]
      have hpair : ∀ q : mpOpen,
          (mpMetric a).toPseudoRiemannianMetric.pairField
            (AtlasChart.field mpChart (stdBasis5 m))
            (AtlasChart.field mpChart (stdBasis5 n)) q = reference a a q.1 m n := by
        intro q
        unfold PseudoRiemannianMetric.pairField
        rw [mpChart_field_eq, mpChart_field_eq, stdBasis5_apply, stdBasis5_apply]
        change matCLM (reference a a q.1) (Pi.single m 1) (Pi.single n 1) = reference a a q.1 m n
        rw [matCLM_apply, Ref.form_dot]
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have hdiff : DifferentiableAt ℝ (fun x => reference a a x m n) p.1 :=
        ((Ref.smooth a a m n).contDiffAt (Ref.open_domain.mem_nhds hx)).differentiableAt (by simp)
      exact mfderiv_mpOpen_real_eq_fderiv_apply hpair p hdiff (Pi.single l 1)
    rw [hrate i j k, hrate j k i, hrate k i j] at hkos
    have hlhs : (mpMetric a).toPseudoRiemannianMetric.form p
        (D (AtlasChart.field mpChart (stdBasis5 j)) p (AtlasChart.field mpChart (stdBasis5 i) p))
        (AtlasChart.field mpChart (stdBasis5 k) p) =
        ((reference a a p.1) *ᵥ Γ_int) k := by
      let w : Coord5 := D (AtlasChart.field mpChart (stdBasis5 j)) p (AtlasChart.field mpChart (stdBasis5 i) p)
      have hw : ∀ τ : Fin 5, w τ = Γ_int τ := by
        intro τ
        unfold Γ_int AtlasChart.connectionCoefficient AtlasConnection.coordinateVelocity
        change w τ = stdBasis5.repr (mvfderiv 𝓘(ℝ, Coord5) mpChart p w) τ
        rw [mpChart_mvfderiv_eq]
        rfl
      change matCLM (reference a a p.1) w (AtlasChart.field mpChart (stdBasis5 k) p) = _
      rw [mpChart_field_eq, stdBasis5_apply, matCLM_apply, Ref.form_dot]
      have h1 : w ⬝ᵥ (reference a a p.1) *ᵥ Pi.single k 1 =
          ∑ τ : Fin 5, w τ * reference a a p.1 τ k := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [h1]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [hw τ]
      have hs : reference a a p.1 k τ = reference a a p.1 τ k := by
        have := congrFun (congrFun hsym τ) k
        simpa [Matrix.transpose_apply] using this
      rw [hs]; ring
    rw [hlhs] at hkos
    have hcoord : ((reference a a p.1) *ᵥ Γ_coord) k =
        (1 / 2 : ℝ) * (fderiv ℝ (fun x => reference a a x j k) p.1 (Pi.single i 1) +
          fderiv ℝ (fun x => reference a a x k i) p.1 (Pi.single j 1) -
          fderiv ℝ (fun x => reference a a x i j) p.1 (Pi.single k 1)) := by
      have hinv : (reference a a p.1) * (reference a a p.1)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
      simp only [Matrix.mulVec, dotProduct, Γ_coord, Coordinate.christoffel]
      have hsym_f : ∀ m n : Fin 5,
          fderiv ℝ (fun x => reference a a x m n) p.1 = fderiv ℝ (fun x => reference a a x n m) p.1 := by
        intro m n
        congr 1; ext x
        have := congrFun (congrFun (Ref.symmetric a a x) n) m
        simpa [Matrix.transpose_apply] using this
      calc ∑ τ : Fin 5, reference a a p.1 k τ *
              ((1 / 2 : ℝ) * ∑ l : Fin 5, (reference a a p.1)⁻¹ τ l *
                (fderiv ℝ (fun x => reference a a x j l) p.1 (Pi.single i 1) +
                 fderiv ℝ (fun x => reference a a x i l) p.1 (Pi.single j 1) -
                 fderiv ℝ (fun x => reference a a x i j) p.1 (Pi.single l 1)))
          = (1 / 2 : ℝ) * ∑ l : Fin 5, (∑ τ : Fin 5, reference a a p.1 k τ * (reference a a p.1)⁻¹ τ l) *
              (fderiv ℝ (fun x => reference a a x j l) p.1 (Pi.single i 1) +
               fderiv ℝ (fun x => reference a a x i l) p.1 (Pi.single j 1) -
               fderiv ℝ (fun x => reference a a x i j) p.1 (Pi.single l 1)) := by
            simp_rw [mul_left_comm (reference a a p.1 k _) (1 / 2 : ℝ), ← Finset.mul_sum]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun τ _ => by ring
        _ = (1 / 2 : ℝ) * ∑ l : Fin 5, (if k = l then (1 : ℝ) else 0) *
              (fderiv ℝ (fun x => reference a a x j l) p.1 (Pi.single i 1) +
               fderiv ℝ (fun x => reference a a x i l) p.1 (Pi.single j 1) -
               fderiv ℝ (fun x => reference a a x i j) p.1 (Pi.single l 1)) := by
            congr 1; refine Finset.sum_congr rfl fun l _ => ?_
            have hkl : ∑ τ : Fin 5, reference a a p.1 k τ * (reference a a p.1)⁻¹ τ l =
                if k = l then (1 : ℝ) else 0 := by
              have := congrFun (congrFun hinv k) l
              simpa [Matrix.mul_apply, Matrix.one_apply] using this
            rw [hkl]
        _ = (1 / 2 : ℝ) * (fderiv ℝ (fun x => reference a a x j k) p.1 (Pi.single i 1) +
              fderiv ℝ (fun x => reference a a x i k) p.1 (Pi.single j 1) -
              fderiv ℝ (fun x => reference a a x i j) p.1 (Pi.single k 1)) := by
            simp
        _ = _ := by rw [hsym_f i k]
    linarith
  have hmul : (reference a a p.1) *ᵥ (Γ_int - Γ_coord) = 0 := by
    ext k; simp [Matrix.mulVec_sub, hvec_eq k]
  have hzero : Γ_int - Γ_coord = 0 := by
    have := congrArg ((reference a a p.1)⁻¹ *ᵥ ·) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at this
  exact sub_eq_zero.mp (congrFun hzero σ)

/-- Intrinsic pure-vacuum Einstein equation `Ric(g) = 0` for `mpMetric a` on `mpOpen`. -/
theorem mpMetric_isVacuum (a : ℝ) : (mpMetric a).IsVacuum := by
  obtain ⟨D, hmet, htor⟩ :=
    AtlasConnection.existsCompatibleTorsionFree (mpMetric a).toPseudoRiemannianMetric
  have hs := (mpMetric a).toPseudoRiemannianMetric.compatible_torsionFree_smooth D hmet htor
  refine ⟨D, hmet, htor, hs, fun p => ?_⟩
  have hc := mpChart_mem_maximalAtlas
  have hp : p ∈ mpChart.source := mpChart_mem_source p
  have hx : 0 < r p.1 := (spatialRadius_eq_r p.1) ▸ p.2
  obtain ⟨bt, hbt_eq, _⟩ := AtlasChart.tangentBasis_of_chart stdBasis5 mpChart hc hp
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change (CurvatureOperator.ricciTensor D hs htor p u) v = 0
  rw [← bt.sum_repr v, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  refine mul_eq_zero_of_right _ ?_
  have h_u : (CurvatureOperator.ricciTensor D hs htor p u) (bt i) =
      ∑ j : Fin 5, (bt.repr u) j * (CurvatureOperator.ricciTensor D hs htor p (bt j)) (bt i) := by
    conv_lhs => rw [← bt.sum_repr u]
    rw [map_sum (CurvatureOperator.ricciTensor D hs htor p)]
    simp only [FunLike.coe_sum, Finset.sum_apply, map_smul,
      _root_.smul_apply, smul_eq_mul]
  rw [h_u]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hbt_eq j, hbt_eq i]
  refine mul_eq_zero_of_right _ ?_
  rw [AtlasChart.ricciTensor_basis stdBasis5 mpChart hc D hs htor hp i j]
  have hrate_eq : ∀ α σ m n : Fin 5,
      AtlasChart.connectionCoefficientRate stdBasis5 mpChart D p α σ m n =
      fderiv ℝ (fun x => Coordinate.christoffel (fun l f y => fderiv ℝ f y (Pi.single l 1))
        (reference a a) x σ m n) p.1 (Pi.single α 1) := by
    intro α σ m n
    unfold AtlasChart.connectionCoefficientRate
    rw [mpChart_apply, stdBasis5_apply]
    have hev : (fun y : Coord5 => AtlasChart.connectionCoefficient stdBasis5 mpChart D (mpChart.symm y) σ m n) =ᶠ[𝓝 p.1]
        fun y : Coord5 => Coordinate.christoffel (fun l f z => fderiv ℝ f z (Pi.single l 1))
          (reference a a) y σ m n := by
      filter_upwards [mpOpen.isOpen.mem_nhds p.2] with y hy
      have hyt : y ∈ mpChart.target := by rwa [mpChart_target_eq]
      rw [mpMetric_connectionCoefficient_eq a D hmet htor (mpChart.symm y) σ m n,
          mpChart_symm_val hyt]
    rw [hev.fderiv_eq]
  have hvac := (MyersPerryRigidity.reference_stationaryVacuum a a).vacuum p.1 hx j i
  have hmatch :
      ∑ α : Fin 5, (AtlasChart.connectionCoefficientRate stdBasis5 mpChart D p α α i j -
        AtlasChart.connectionCoefficientRate stdBasis5 mpChart D p i α α j +
        ∑ k : Fin 5, (AtlasChart.connectionCoefficient stdBasis5 mpChart D p k i j *
            AtlasChart.connectionCoefficient stdBasis5 mpChart D p α α k -
          AtlasChart.connectionCoefficient stdBasis5 mpChart D p k α j *
            AtlasChart.connectionCoefficient stdBasis5 mpChart D p α i k)) =
      Coordinate.ricci (Coordinate.riemann (fun l f y => fderiv ℝ f y (Pi.single l 1))
        (Coordinate.christoffel (fun l f y => fderiv ℝ f y (Pi.single l 1)) (reference a a))) p.1 j i := by
    unfold Coordinate.ricci Coordinate.riemann
    refine Finset.sum_congr rfl fun α _ => ?_
    have hsum_k :
        ∑ k : Fin 5, (AtlasChart.connectionCoefficient stdBasis5 mpChart D p k i j *
            AtlasChart.connectionCoefficient stdBasis5 mpChart D p α α k -
          AtlasChart.connectionCoefficient stdBasis5 mpChart D p k α j *
            AtlasChart.connectionCoefficient stdBasis5 mpChart D p α i k) =
        ∑ k : Fin 5,
          (Coordinate.christoffel (fun l f y => fderiv ℝ f y (Pi.single l 1)) (reference a a) p.1 α α k *
            Coordinate.christoffel (fun l f y => fderiv ℝ f y (Pi.single l 1)) (reference a a) p.1 k i j -
          Coordinate.christoffel (fun l f y => fderiv ℝ f y (Pi.single l 1)) (reference a a) p.1 α i k *
            Coordinate.christoffel (fun l f y => fderiv ℝ f y (Pi.single l 1)) (reference a a) p.1 k α j) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mpMetric_connectionCoefficient_eq a D hmet htor p k i j,
          mpMetric_connectionCoefficient_eq a D hmet htor p α α k,
          mpMetric_connectionCoefficient_eq a D hmet htor p k α j,
          mpMetric_connectionCoefficient_eq a D hmet htor p α i k]
      ring
    rw [hrate_eq α α i j, hrate_eq i α α j, hsum_k]
  rw [hmatch]
  have hD : MyersPerryRigidity.D = fun l f y => fderiv ℝ f y (Pi.single l 1) := rfl
  rwa [← hD]

end IntrinsicVacuum

/-! ## Section 4: Stationary and bi-axial flows, isometries, and Killing fields -/

section SymmetryAndKilling

private lemma spatialRadius_timeShift5 (s : ℝ) (x : Coord5) :
    spatialRadius (timeShift5 s x) = spatialRadius x := by
  simp [spatialRadius, timeShift5]

private lemma r_timeShift5 (s : ℝ) (x : Coord5) :
    r (timeShift5 s x) = r x := by
  rw [← spatialRadius_eq_r, ← spatialRadius_eq_r, spatialRadius_timeShift5]

private lemma spatialRadius_axialRot5 (θ₁ θ₂ : ℝ) (x : Coord5) :
    spatialRadius (axialRot5 θ₁ θ₂ x) = spatialRadius x := by
  unfold spatialRadius axialRot5
  congr 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
  have h1 := Real.sin_sq_add_cos_sq θ₁
  have h2 := Real.sin_sq_add_cos_sq θ₂
  linear_combination (x 1 ^ 2 + x 2 ^ 2) * h1 + (x 3 ^ 2 + x 4 ^ 2) * h2

/-- Stationary time-translation flow on `mpOpen`. -/
def mpStationFlow (s : ℝ) (p : mpOpen) : mpOpen :=
  ⟨timeShift5 s p.1, by change 0 < spatialRadius _; rw [spatialRadius_timeShift5]; exact p.2⟩

/-- Bi-axial `U(1)²` rotation flow on `mpOpen`. -/
def mpAxialFlow (θ₁ θ₂ : ℝ) (p : mpOpen) : mpOpen :=
  ⟨axialRot5 θ₁ θ₂ p.1, by change 0 < spatialRadius _; rw [spatialRadius_axialRot5]; exact p.2⟩

/-- Stationary Killing vector field `T = ∂_{x₀}` on `mpOpen`. -/
def mpT : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Coord5) mpOpen :=
  fun _ => Pi.single 0 1

/-- First axial Killing vector field `Φ₁ = -x₂ ∂_{x₁} + x₁ ∂_{x₂}` on `mpOpen`. -/
def mpΦ₁ : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Coord5) mpOpen :=
  fun p => ![0, -p.1 2, p.1 1, 0, 0]

/-- Second axial Killing vector field `Φ₂ = -x₄ ∂_{x₃} + x₃ ∂_{x₄}` on `mpOpen`. -/
def mpΦ₂ : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Coord5) mpOpen :=
  fun p => ![0, 0, 0, -p.1 4, p.1 3]

/-- Linear map implementing `axialRot5 θ₁ θ₂`. -/
def axialRotCLM (θ₁ θ₂ : ℝ) : Coord5 →L[ℝ] Coord5 :=
  LinearMap.toContinuousLinearMap
    { toFun := axialRot5 θ₁ θ₂
      map_add' := fun x y => by ext i; fin_cases i <;> simp [axialRot5] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [axialRot5] <;> ring }

private lemma axialRot5_dot (θ₁ θ₂ : ℝ) (u v : Coord5) :
    axialRot5 θ₁ θ₂ u ⬝ᵥ axialRot5 θ₁ θ₂ v = u ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_five, axialRot5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have h1 := Real.sin_sq_add_cos_sq θ₁
  have h2 := Real.sin_sq_add_cos_sq θ₂
  linear_combination (u 1 * v 1 + u 2 * v 2) * h1 + (u 3 * v 3 + u 4 * v 4) * h2

private lemma axialRot5_n (θ₁ θ₂ : ℝ) (x : Coord5) :
    Ref.n (axialRot5 θ₁ θ₂ x) = axialRot5 θ₁ θ₂ (Ref.n x) := by
  have hr : r (axialRot5 θ₁ θ₂ x) = r x := by
    rw [← spatialRadius_eq_r, ← spatialRadius_eq_r, spatialRadius_axialRot5]
  ext i
  simp only [Ref.n, hr]
  fin_cases i <;> simp [axialRot5, Ref.n] <;> ring

private lemma form_axialRot5 (a θ₁ θ₂ : ℝ) {x : Coord5} (hx : 0 < r x) (u v : Coord5) :
    form (reference a a (axialRot5 θ₁ θ₂ x)) (axialRot5 θ₁ θ₂ u) (axialRot5 θ₁ θ₂ v) =
      form (reference a a x) u v := by
  have hr : r (axialRot5 θ₁ θ₂ x) = r x := by
    rw [← spatialRadius_eq_r, ← spatialRadius_eq_r, spatialRadius_axialRot5]
  have hrx : 0 < r (axialRot5 θ₁ θ₂ x) := hr ▸ hx
  have hω : Ref.omega a a (axialRot5 θ₁ θ₂ x) = Ref.omega a a x := by
    rw [omega_equal a hrx, omega_equal a hx, hr]
  have hn_dot : ∀ w : Coord5,
      Ref.n (axialRot5 θ₁ θ₂ x) ⬝ᵥ axialRot5 θ₁ θ₂ w = Ref.n x ⬝ᵥ w := fun w => by
    rw [axialRot5_n, axialRot5_dot]
  have hdv_dot : ∀ w : Coord5,
      Ref.dv (axialRot5 θ₁ θ₂ x) ⬝ᵥ axialRot5 θ₁ θ₂ w = Ref.dv x ⬝ᵥ w := fun w => by
    rw [Ref.dv_apply, Ref.dv_apply, hn_dot]
    simp [axialRot5]
  have hdn_rot1 : ∀ w : Coord5,
      Ref.dn (axialRot5 θ₁ θ₂ x) 1 ⬝ᵥ axialRot5 θ₁ θ₂ w =
        Real.cos θ₁ * (Ref.dn x 1 ⬝ᵥ w) - Real.sin θ₁ * (Ref.dn x 2 ⬝ᵥ w) ∧
      Ref.dn (axialRot5 θ₁ θ₂ x) 2 ⬝ᵥ axialRot5 θ₁ θ₂ w =
        Real.sin θ₁ * (Ref.dn x 1 ⬝ᵥ w) + Real.cos θ₁ * (Ref.dn x 2 ⬝ᵥ w) := by
    intro w
    constructor
    · rw [Ref.dn_apply, Ref.dn_apply, Ref.dn_apply, hn_dot, hr, axialRot5_n]
      simp only [axialRot5, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [hx.ne']; ring
    · rw [Ref.dn_apply, Ref.dn_apply, Ref.dn_apply, hn_dot, hr, axialRot5_n]
      simp only [axialRot5, Matrix.cons_val]
      field_simp [hx.ne']; ring
  have hdn_rot2 : ∀ w : Coord5,
      Ref.dn (axialRot5 θ₁ θ₂ x) 3 ⬝ᵥ axialRot5 θ₁ θ₂ w =
        Real.cos θ₂ * (Ref.dn x 3 ⬝ᵥ w) - Real.sin θ₂ * (Ref.dn x 4 ⬝ᵥ w) ∧
      Ref.dn (axialRot5 θ₁ θ₂ x) 4 ⬝ᵥ axialRot5 θ₁ θ₂ w =
        Real.sin θ₂ * (Ref.dn x 3 ⬝ᵥ w) + Real.cos θ₂ * (Ref.dn x 4 ⬝ᵥ w) := by
    intro w
    constructor
    · rw [Ref.dn_apply, Ref.dn_apply, Ref.dn_apply, hn_dot, hr, axialRot5_n]
      simp only [axialRot5, Matrix.cons_val]
      field_simp [hx.ne']; ring
    · rw [Ref.dn_apply, Ref.dn_apply, Ref.dn_apply, hn_dot, hr, axialRot5_n]
      simp only [axialRot5, Matrix.cons_val]
      field_simp [hx.ne']; ring
  have hspin_dot : ∀ w : Coord5,
      Ref.spin a a (axialRot5 θ₁ θ₂ x) ⬝ᵥ axialRot5 θ₁ θ₂ w = Ref.spin a a x ⬝ᵥ w := by
    intro w
    rw [Ref.spin_apply, Ref.spin_apply, (hdn_rot1 w).1, (hdn_rot1 w).2,
      (hdn_rot2 w).1, (hdn_rot2 w).2, axialRot5_n]
    simp only [axialRot5, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
    have h1 := Real.sin_sq_add_cos_sq θ₁
    have h2 := Real.sin_sq_add_cos_sq θ₂
    linear_combination
      a * (Ref.n x 1 * (Ref.dn x 2 ⬝ᵥ w) - Ref.n x 2 * (Ref.dn x 1 ⬝ᵥ w)) * h1 +
      a * (Ref.n x 3 * (Ref.dn x 4 ⬝ᵥ w) - Ref.n x 4 * (Ref.dn x 3 ⬝ᵥ w)) * h2
  rw [Ref.evaluate, Ref.evaluate, hr, hω, hn_dot u, hn_dot v, hdv_dot u, hdv_dot v,
    hspin_dot u, hspin_dot v,
    (hdn_rot1 u).1, (hdn_rot1 u).2, (hdn_rot1 v).1, (hdn_rot1 v).2,
    (hdn_rot2 u).1, (hdn_rot2 u).2, (hdn_rot2 v).1, (hdn_rot2 v).2]
  have h1 := Real.sin_sq_add_cos_sq θ₁
  have h2 := Real.sin_sq_add_cos_sq θ₂
  linear_combination
    (r x ^ 2 + a ^ 2) * ((Ref.dn x 1 ⬝ᵥ u) * (Ref.dn x 1 ⬝ᵥ v) +
      (Ref.dn x 2 ⬝ᵥ u) * (Ref.dn x 2 ⬝ᵥ v)) * h1 +
    (r x ^ 2 + a ^ 2) * ((Ref.dn x 3 ⬝ᵥ u) * (Ref.dn x 3 ⬝ᵥ v) +
      (Ref.dn x 4 ⬝ᵥ u) * (Ref.dn x 4 ⬝ᵥ v)) * h2

/-- Unified Killing-field proof on `mpOpen`: any smooth vector field `K` satisfying the
coordinate Killing equation `D_K (g_{ij}) + g(∂_i K, e_j) + g(e_i, ∂_j K) = 0` at every point
is intrinsically Killing on `Set.univ`. -/
private theorem isIntrinsicKilling_of_coord_eq (a : ℝ)
    (K : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Coord5) mpOpen)
    (K_fun : Coord5 → Coord5) (hK_eq : ∀ p : mpOpen, K p = K_fun p.1)
    (hK_smooth : ContDiff ℝ ∞ K_fun)
    (hcoord : ∀ (p : mpOpen) (i j : Fin 5),
      fderiv ℝ (fun x => reference a a x i j) p.1 (K_fun p.1) +
        form (reference a a p.1) (fderiv ℝ K_fun p.1 (Pi.single i 1)) (Pi.single j 1) +
        form (reference a a p.1) (Pi.single i 1) (fderiv ℝ K_fun p.1 (Pi.single j 1)) = 0) :
    (mpMetric a).toPseudoRiemannianMetric.IsIntrinsicKillingOn K Set.univ := by
  obtain ⟨D, hmet, htor⟩ :=
    AtlasConnection.existsCompatibleTorsionFree (mpMetric a).toPseudoRiemannianMetric
  have hK_mdiff : ∀ p : mpOpen,
      MDifferentiableAt 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent
        (fun q : mpOpen => TotalSpace.mk' Coord5 q (K q)) p := by
    intro p
    exact ((contMDiff_mpOpen_tangentField hK_eq hK_smooth.contDiffOn) p).mdifferentiableAt (by simp)
  rw [(mpMetric a).toPseudoRiemannianMetric.isIntrinsicKillingOn_iff_deformation D hmet htor K Set.univ
    (fun p _ => hK_mdiff p)]
  intro p _
  have hc := mpChart_mem_maximalAtlas
  have hp : p ∈ mpChart.source := mpChart_mem_source p
  have hx : 0 < r p.1 := (spatialRadius_eq_r p.1) ▸ p.2
  have hbasis : ∀ i j : Fin 5,
      (mpMetric a).toPseudoRiemannianMetric.deformation D K p
        (Pi.single i 1) (Pi.single j 1) = 0 := by
    intro i j
    let Xi := AtlasChart.field mpChart (stdBasis5 i)
    let Xj := AtlasChart.field mpChart (stdBasis5 j)
    have hXi_val : ∀ q, Xi q = Pi.single i 1 := fun q => by
      dsimp only [Xi]; rw [mpChart_field_eq, stdBasis5_apply]
    have hXj_val : ∀ q, Xj q = Pi.single j 1 := fun q => by
      dsimp only [Xj]; rw [mpChart_field_eq, stdBasis5_apply]
    have hdef := ((mpMetric a).toPseudoRiemannianMetric.lieMetric_eq_deformation D hmet htor
      K Xi Xj p (hK_mdiff p)
      (AtlasChart.field_mdifferentiable mpChart hc _ hp)
      (AtlasChart.field_mdifferentiable mpChart hc _ hp)).symm
    rw [hXi_val p, hXj_val p] at hdef
    rw [hdef]
    unfold PseudoRiemannianMetric.lieMetric PseudoRiemannianMetric.metricRate
    have hpair : ∀ q : mpOpen,
        (mpMetric a).toPseudoRiemannianMetric.pairField Xi Xj q = reference a a q.1 i j := by
      intro q
      unfold PseudoRiemannianMetric.pairField
      rw [hXi_val q, hXj_val q]
      change matCLM (reference a a q.1) (Pi.single i 1) (Pi.single j 1) = reference a a q.1 i j
      rw [matCLM_apply, Ref.form_dot]; simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hdiff_g : DifferentiableAt ℝ (fun x => reference a a x i j) p.1 :=
      ((Ref.smooth a a i j).contDiffAt (Ref.open_domain.mem_nhds hx)).differentiableAt (by simp)
    rw [mfderiv_mpOpen_real_eq_fderiv_apply hpair p hdiff_g (K p), hK_eq p]
    have hbr : ∀ k : Fin 5,
        VectorField.mlieBracket 𝓘(ℝ, Coord5) K (AtlasChart.field mpChart (stdBasis5 k)) p =
          -(fderiv ℝ K_fun p.1 (Pi.single k 1)) := by
      intro k
      have hK_pull : K = VectorField.mpullback 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) mpChart K_fun := by
        funext q
        have hmf : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) mpChart q = ContinuousLinearMap.id ℝ Coord5 := by
          ext w; exact mfderiv_mpOpen_val_apply q w
        change K q = (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) mpChart q).inverse (K_fun q.1)
        rw [hmf]
        change K q = (ContinuousLinearMap.id ℝ Coord5).inverse (K_fun q.1)
        simp only [ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply, hK_eq q]
        rfl
      have hK_md : MDifferentiableAt 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent
          (fun x : Coord5 => TotalSpace.mk' Coord5 (E := TangentSpace 𝓘(ℝ, Coord5)) x (K_fun x)) p.1 :=
        (contMDiffAt_vectorSpace_iff_contDiffAt.mpr (hK_smooth.contDiffAt.of_le (by simp))).mdifferentiableAt one_ne_zero
      let : IsManifold 𝓘(ℝ, Coord5) (minSmoothness ℝ 2) mpOpen := by
        simpa only [minSmoothness_of_isRCLikeNormedField] using
          (inferInstance : IsManifold 𝓘(ℝ, Coord5) 2 mpOpen)
      have hnat := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord5))
        (f := mpChart) (V := K_fun) (W := Function.const Coord5 (stdBasis5 k))
        hK_md (ChartFrame.constVector_mdifferentiable (stdBasis5 k) _)
        (contMDiffAt_of_mem_maximalAtlas hc hp) (by simp)
      have hmf_p : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) mpChart p = ContinuousLinearMap.id ℝ Coord5 := by
        ext w; exact mfderiv_mpOpen_val_apply p w
      have hflat : VectorField.mlieBracket 𝓘(ℝ, Coord5) K_fun (Function.const Coord5 (stdBasis5 k)) p.1 =
          -(fderiv ℝ K_fun p.1 (Pi.single k 1)) := by
        have hfun := congrFun
          ((VectorField.mlieBracketWithin_univ (I := 𝓘(ℝ, Coord5))
            (V := K_fun) (W := Function.const Coord5 (stdBasis5 k))).symm.trans
            (VectorField.mlieBracketWithin_eq_lieBracketWithin
              (V := K_fun) (W := Function.const Coord5 (stdBasis5 k)))) p.1
        rw [hfun]
        change fderivWithin ℝ (fun _ : Coord5 => stdBasis5 k) Set.univ p.1 (K_fun p.1) -
            fderivWithin ℝ K_fun Set.univ p.1 (stdBasis5 k) = -(fderiv ℝ K_fun p.1 (Pi.single k 1))
        rw [fderivWithin_univ, fderivWithin_univ, fderiv_const_apply,
          _root_.zero_apply, zero_sub, stdBasis5_apply]
      have hrew : VectorField.mlieBracket 𝓘(ℝ, Coord5) K (AtlasChart.field mpChart (stdBasis5 k)) p =
          VectorField.mpullback 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) mpChart
            (VectorField.mlieBracket 𝓘(ℝ, Coord5) K_fun (Function.const Coord5 (stdBasis5 k))) p := by
        unfold AtlasChart.field
        conv_lhs => rw [hK_pull]
        exact hnat.symm
      rw [hrew]
      change (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) mpChart p).inverse
        (VectorField.mlieBracket 𝓘(ℝ, Coord5) K_fun (Function.const Coord5 (stdBasis5 k)) p.1) = _
      rw [hmf_p, hflat]
      change (ContinuousLinearMap.id ℝ Coord5).inverse _ = _
      simp only [ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply]
    have hbr_i : VectorField.mlieBracket 𝓘(ℝ, Coord5) K Xi p = -(fderiv ℝ K_fun p.1 (Pi.single i 1)) := hbr i
    have hbr_j : VectorField.mlieBracket 𝓘(ℝ, Coord5) K Xj p = -(fderiv ℝ K_fun p.1 (Pi.single j 1)) := hbr j
    rw [hbr_i, hbr_j, hXi_val p, hXj_val p]
    change fderiv ℝ (fun x => reference a a x i j) p.1 (K_fun p.1) -
      matCLM (reference a a p.1) (-(fderiv ℝ K_fun p.1 (Pi.single i 1))) (Pi.single j 1) -
      matCLM (reference a a p.1) (Pi.single i 1) (-(fderiv ℝ K_fun p.1 (Pi.single j 1))) = 0
    simp only [map_neg, _root_.neg_apply, sub_neg_eq_add, matCLM_apply]
    exact hcoord p i j
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  let u' : Coord5 := u
  let v' : Coord5 := v
  have hu : u' = ∑ i : Fin 5, u' i • Pi.single i (1 : ℝ) := by
    simpa [stdBasis5, stdBasis5_apply, Pi.basisFun_repr] using (stdBasis5.sum_repr u').symm
  have hv : v' = ∑ j : Fin 5, v' j • Pi.single j (1 : ℝ) := by
    simpa [stdBasis5, stdBasis5_apply, Pi.basisFun_repr] using (stdBasis5.sum_repr v').symm
  let B : Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ := (mpMetric a).toPseudoRiemannianMetric.deformation D K p
  change B u' v' = 0
  rw [hu, hv, map_sum B]
  simp only [FunLike.coe_sum, Finset.sum_apply, map_smul,
    _root_.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  refine mul_eq_zero_of_right _ ?_
  rw [map_sum (B (Pi.single i 1))]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  exact mul_eq_zero_of_right _ (hbasis i j)

private theorem mpT_killing (a : ℝ) :
    (mpMetric a).toPseudoRiemannianMetric.IsIntrinsicKillingOn mpT Set.univ := by
  refine isIntrinsicKilling_of_coord_eq a mpT (fun _ => Pi.single 0 1) (fun _ => rfl) contDiff_const ?_
  intro p i j
  rw [fderiv_const_apply, _root_.zero_apply, _root_.zero_apply]
  have h1 : fderiv ℝ (fun x => reference a a x i j) p.1 (Pi.single 0 1) = 0 := by
    have hconst : (fun s : ℝ => reference a a (timeShift5 s p.1) i j) = fun _ => reference a a p.1 i j := by
      ext s; exact congrFun (congrFun (Ref.stationary a a s p.1) i) j
    have hx : 0 < r p.1 := (spatialRadius_eq_r p.1) ▸ p.2
    have hdiff : DifferentiableAt ℝ (fun x => reference a a x i j) p.1 :=
      ((Ref.smooth a a i j).contDiffAt (Ref.open_domain.mem_nhds hx)).differentiableAt (by simp)
    have hline : HasDerivAt (fun s : ℝ => timeShift5 s p.1) (Pi.single 0 1) 0 := by
      have : (fun s : ℝ => timeShift5 s p.1) = fun s => p.1 + s • Pi.single 0 1 := rfl
      rw [this]
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (0 : Fin 5) (1 : ℝ)) |>.const_add p.1
    have h0 : timeShift5 0 p.1 = p.1 := by simp [timeShift5]
    have hdiff' : HasFDerivAt (fun x => reference a a x i j)
        (fderiv ℝ (fun x => reference a a x i j) p.1) (timeShift5 0 p.1) := by
      rw [h0]; exact hdiff.hasFDerivAt
    have hc := hdiff'.comp_hasDerivAt 0 hline
    change HasDerivAt (fun s : ℝ => reference a a (timeShift5 s p.1) i j) _ 0 at hc
    rw [hconst] at hc
    have := (hasDerivAt_const (0 : ℝ) (reference a a p.1 i j)).unique hc
    exact this.symm
  simp [h1, Ref.form_dot]

/-- Helper: differentiate a smooth 1-parameter linear isometry `t ↦ A t` with `A 0 = id` at `t = 0`. -/
private theorem coord_killing_of_rot_isom (a : ℝ)
    (R : ℝ → Coord5 →L[ℝ] Coord5) (K_clm : Coord5 →L[ℝ] Coord5)
    (hR0 : R 0 = ContinuousLinearMap.id ℝ Coord5)
    (hR_deriv : ∀ u : Coord5, HasDerivAt (fun t => R t u) (K_clm u) 0)
    (hR_isom : ∀ (t : ℝ) (p : mpOpen) (u v : Coord5),
      form (reference a a (R t p.1)) (R t u) (R t v) = form (reference a a p.1) u v)
    (p : mpOpen) (i j : Fin 5) :
    fderiv ℝ (fun x => reference a a x i j) p.1 (K_clm p.1) +
      form (reference a a p.1) (K_clm (Pi.single i 1)) (Pi.single j 1) +
      form (reference a a p.1) (Pi.single i 1) (K_clm (Pi.single j 1)) = 0 := by
  have hx : 0 < r p.1 := (spatialRadius_eq_r p.1) ▸ p.2
  let u : Coord5 := Pi.single i 1
  let v : Coord5 := Pi.single j 1
  have hconst : (fun t : ℝ => form (reference a a (R t p.1)) (R t u) (R t v)) =
      fun _ => form (reference a a p.1) u v := by
    ext t; exact hR_isom t p u v
  have hterm : ∀ k l : Fin 5,
      HasDerivAt (fun t => R t u k * (reference a a (R t p.1) k l * R t v l))
        (K_clm u k * (reference a a p.1 k l * v l) +
          u k * (fderiv ℝ (fun x => reference a a x k l) p.1 (K_clm p.1) * v l +
            reference a a p.1 k l * K_clm v l)) 0 := by
    intro k l
    have hdu : HasDerivAt (fun t => R t u k) (K_clm u k) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k).hasFDerivAt.comp_hasDerivAt 0 (hR_deriv u)
    have hdv : HasDerivAt (fun t => R t v l) (K_clm v l) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) l).hasFDerivAt.comp_hasDerivAt 0 (hR_deriv v)
    have hdg : HasDerivAt (fun t => reference a a (R t p.1) k l)
        (fderiv ℝ (fun x => reference a a x k l) p.1 (K_clm p.1)) 0 := by
      have hdiff : DifferentiableAt ℝ (fun x => reference a a x k l) p.1 :=
        ((Ref.smooth a a k l).contDiffAt (Ref.open_domain.mem_nhds hx)).differentiableAt (by simp)
      have hdiff' : HasFDerivAt (fun x => reference a a x k l)
          (fderiv ℝ (fun x => reference a a x k l) p.1) (R 0 p.1) := by
        simpa [hR0] using hdiff.hasFDerivAt
      exact hdiff'.comp_hasDerivAt 0 (hR_deriv p.1)
    have hprod := hdu.fun_mul (hdg.fun_mul hdv)
    simpa [hR0] using hprod
  have hsum : HasDerivAt (fun t => form (reference a a (R t p.1)) (R t u) (R t v))
      (∑ k : Fin 5, ∑ l : Fin 5,
        (K_clm u k * (reference a a p.1 k l * v l) +
          u k * (fderiv ℝ (fun x => reference a a x k l) p.1 (K_clm p.1) * v l +
            reference a a p.1 k l * K_clm v l))) 0 := by
    have heq : (fun t => form (reference a a (R t p.1)) (R t u) (R t v)) =
        fun t => ∑ k : Fin 5, ∑ l : Fin 5, R t u k * (reference a a (R t p.1) k l * R t v l) := by
      ext t; simp [Ref.form_dot, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [heq]
    exact HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ => hterm k l
  rw [hconst] at hsum
  have h0 := (hasDerivAt_const (0 : ℝ) (form (reference a a p.1) u v)).unique hsum
  have hsimpl : (∑ k : Fin 5, ∑ l : Fin 5,
      (K_clm u k * (reference a a p.1 k l * v l) +
        u k * (fderiv ℝ (fun x => reference a a x k l) p.1 (K_clm p.1) * v l +
          reference a a p.1 k l * K_clm v l))) =
      fderiv ℝ (fun x => reference a a x i j) p.1 (K_clm p.1) +
        form (reference a a p.1) (K_clm u) v +
        form (reference a a p.1) u (K_clm v) := by
    simp only [Ref.form_dot, dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hA : ∑ k : Fin 5, ∑ l : Fin 5, u k * (fderiv ℝ (fun x => reference a a x k l) p.1 (K_clm p.1) * v l) =
        fderiv ℝ (fun x => reference a a x i j) p.1 (K_clm p.1) := by
      simp [u, v, Pi.single_apply]
    calc ∑ k : Fin 5, ∑ l : Fin 5,
            (K_clm u k * (reference a a p.1 k l * v l) +
              u k * (fderiv ℝ (fun x => reference a a x k l) p.1 (K_clm p.1) * v l +
                reference a a p.1 k l * K_clm v l))
        = (∑ k : Fin 5, ∑ l : Fin 5, u k * (fderiv ℝ (fun x => reference a a x k l) p.1 (K_clm p.1) * v l)) +
          (∑ k : Fin 5, ∑ l : Fin 5, K_clm u k * (reference a a p.1 k l * v l)) +
          (∑ k : Fin 5, ∑ l : Fin 5, u k * (reference a a p.1 k l * K_clm v l)) := by
            simp only [mul_add, Finset.sum_add_distrib]; ring
      _ = _ := by rw [hA]
  linarith

private def mpΦ₁CLM : Coord5 →L[ℝ] Coord5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ![0, -x 2, x 1, 0, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

private def mpΦ₂CLM : Coord5 →L[ℝ] Coord5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ![0, 0, 0, -x 4, x 3]
      map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

private theorem mpΦ₁_killing (a : ℝ) :
    (mpMetric a).toPseudoRiemannianMetric.IsIntrinsicKillingOn mpΦ₁ Set.univ := by
  refine isIntrinsicKilling_of_coord_eq a mpΦ₁ mpΦ₁CLM (fun _ => rfl) mpΦ₁CLM.contDiff ?_
  intro p i j
  rw [mpΦ₁CLM.fderiv]
  refine coord_killing_of_rot_isom a (fun t => axialRotCLM t 0) mpΦ₁CLM ?_ ?_ ?_ p i j
  · ext u k; fin_cases k <;> simp [axialRotCLM, axialRot5]
  · intro u
    rw [hasDerivAt_pi]
    intro k
    fin_cases k
    · simpa [axialRotCLM, axialRot5, mpΦ₁CLM] using hasDerivAt_const (0 : ℝ) (u 0)
    · have h := ((Real.hasDerivAt_cos 0).mul_const (u 1)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (u 2))
      simpa [axialRotCLM, axialRot5, mpΦ₁CLM] using h
    · have h := ((Real.hasDerivAt_sin 0).mul_const (u 1)).fun_add ((Real.hasDerivAt_cos 0).mul_const (u 2))
      simpa [axialRotCLM, axialRot5, mpΦ₁CLM] using h
    · simpa [axialRotCLM, axialRot5, mpΦ₁CLM] using hasDerivAt_const (0 : ℝ) (u 3)
    · simpa [axialRotCLM, axialRot5, mpΦ₁CLM] using hasDerivAt_const (0 : ℝ) (u 4)
  · intro t q u v
    exact form_axialRot5 a t 0 ((spatialRadius_eq_r q.1) ▸ q.2) u v

private theorem mpΦ₂_killing (a : ℝ) :
    (mpMetric a).toPseudoRiemannianMetric.IsIntrinsicKillingOn mpΦ₂ Set.univ := by
  refine isIntrinsicKilling_of_coord_eq a mpΦ₂ mpΦ₂CLM (fun _ => rfl) mpΦ₂CLM.contDiff ?_
  intro p i j
  rw [mpΦ₂CLM.fderiv]
  refine coord_killing_of_rot_isom a (fun t => axialRotCLM 0 t) mpΦ₂CLM ?_ ?_ ?_ p i j
  · ext u k; fin_cases k <;> simp [axialRotCLM, axialRot5]
  · intro u
    rw [hasDerivAt_pi]
    intro k
    fin_cases k
    · simpa [axialRotCLM, axialRot5, mpΦ₂CLM] using hasDerivAt_const (0 : ℝ) (u 0)
    · simpa [axialRotCLM, axialRot5, mpΦ₂CLM] using hasDerivAt_const (0 : ℝ) (u 1)
    · simpa [axialRotCLM, axialRot5, mpΦ₂CLM] using hasDerivAt_const (0 : ℝ) (u 2)
    · have h := ((Real.hasDerivAt_cos 0).mul_const (u 3)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (u 4))
      simpa [axialRotCLM, axialRot5, mpΦ₂CLM] using h
    · have h := ((Real.hasDerivAt_sin 0).mul_const (u 3)).fun_add ((Real.hasDerivAt_cos 0).mul_const (u 4))
      simpa [axialRotCLM, axialRot5, mpΦ₂CLM] using h
  · intro t q u v
    exact form_axialRot5 a 0 t ((spatialRadius_eq_r q.1) ▸ q.2) u v

end SymmetryAndKilling

/-! ## Section 5: Differentiated asymptotic flatness `O_∞(r⁻¹)` for `reference a a - η` -/

section AsymptoticDecay

private lemma isOpen_endDomain (R : ℝ) : IsOpen (endDomain R) := by
  have : endDomain R = {x : Coord5 | R < r x} := by
    ext x; simp [endDomain, spatialRadius_eq_r]
  rw [this]
  exact isOpen_lt continuous_const Ref.continuous_r

private lemma smoothAsymptoticDecay_add {α R : ℝ} {f g : Coord5 → ℝ}
    (hf : SmoothAsymptoticDecay α R f) (hg : SmoothAsymptoticDecay α R g)
    (hf_sm : ContDiffOn ℝ ∞ f (endDomain R)) (hg_sm : ContDiffOn ℝ ∞ g (endDomain R)) :
    SmoothAsymptoticDecay α R (fun x => f x + g x) := by
  intro k
  obtain ⟨Cf, hCf⟩ := hf k
  obtain ⟨Cg, hCg⟩ := hg k
  refine ⟨Cf + Cg, fun x hx => ?_⟩
  have hmem := (isOpen_endDomain R).mem_nhds hx
  have hfa : ContDiffAt ℝ k f x := (hf_sm.contDiffAt hmem).of_le (by simp)
  have hga : ContDiffAt ℝ k g x := (hg_sm.contDiffAt hmem).of_le (by simp)
  change ‖iteratedFDeriv ℝ k (f + g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply hfa hga]
  calc ‖iteratedFDeriv ℝ k f x + iteratedFDeriv ℝ k g x‖
      ≤ ‖iteratedFDeriv ℝ k f x‖ + ‖iteratedFDeriv ℝ k g x‖ := norm_add_le _ _
    _ ≤ Cf * spatialRadius x ^ (-α - (k : ℝ)) + Cg * spatialRadius x ^ (-α - (k : ℝ)) :=
        add_le_add (hCf x hx) (hCg x hx)
    _ = (Cf + Cg) * spatialRadius x ^ (-α - (k : ℝ)) := by ring

private lemma smoothAsymptoticDecay_const_mul {α R : ℝ} (c : ℝ) {f : Coord5 → ℝ}
    (hf : SmoothAsymptoticDecay α R f) (hf_sm : ContDiffOn ℝ ∞ f (endDomain R)) :
    SmoothAsymptoticDecay α R (fun x => c * f x) := by
  intro k
  obtain ⟨C, hC⟩ := hf k
  refine ⟨|c| * max C 0, fun x hx => ?_⟩
  have hmem := (isOpen_endDomain R).mem_nhds hx
  have hfa : ContDiffAt ℝ k f x := (hf_sm.contDiffAt hmem).of_le (by simp)
  have hsmul : iteratedFDeriv ℝ k (fun y => c * f y) x = c • iteratedFDeriv ℝ k f x := by
    change iteratedFDeriv ℝ k (c • f) x = c • iteratedFDeriv ℝ k f x
    exact iteratedFDeriv_const_smul_apply hfa
  rw [hsmul, norm_smul, Real.norm_eq_abs]
  have hC0 : ‖iteratedFDeriv ℝ k f x‖ ≤ max C 0 * spatialRadius x ^ (-α - (k : ℝ)) := by
    have hnn : 0 ≤ spatialRadius x ^ (-α - (k : ℝ)) := by
      apply Real.rpow_nonneg
      unfold spatialRadius; exact Real.sqrt_nonneg _
    exact (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hnn)
  calc |c| * ‖iteratedFDeriv ℝ k f x‖
      ≤ |c| * (max C 0 * spatialRadius x ^ (-α - (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hC0 (abs_nonneg c)
    _ = |c| * max C 0 * spatialRadius x ^ (-α - (k : ℝ)) := by ring

private lemma smoothAsymptoticDecay_mono {α₁ α₂ R : ℝ} (hα : α₁ ≤ α₂) (hR : 1 ≤ R)
    {f : Coord5 → ℝ} (hf : SmoothAsymptoticDecay α₂ R f) :
    SmoothAsymptoticDecay α₁ R f := by
  intro k
  obtain ⟨C, hC⟩ := hf k
  refine ⟨max C 0, fun x hx => ?_⟩
  have hr1 : 1 ≤ spatialRadius x := le_trans hR (le_of_lt hx)
  have hr_pow : spatialRadius x ^ (-α₂ - (k : ℝ)) ≤ spatialRadius x ^ (-α₁ - (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have hnn : 0 ≤ spatialRadius x ^ (-α₂ - (k : ℝ)) := Real.rpow_nonneg (by linarith) _
  calc ‖iteratedFDeriv ℝ k f x‖
      ≤ C * spatialRadius x ^ (-α₂ - (k : ℝ)) := hC x hx
    _ ≤ max C 0 * spatialRadius x ^ (-α₂ - (k : ℝ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
    _ ≤ max C 0 * spatialRadius x ^ (-α₁ - (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hr_pow (le_max_right _ _)

private lemma smoothAsymptoticDecay_mul {α β R : ℝ} (hR : 0 ≤ R) {f g : Coord5 → ℝ}
    (hf : SmoothAsymptoticDecay α R f) (hg : SmoothAsymptoticDecay β R g)
    (hf_sm : ContDiffOn ℝ ∞ f (endDomain R)) (hg_sm : ContDiffOn ℝ ∞ g (endDomain R)) :
    SmoothAsymptoticDecay (α + β) R (fun x => f x * g x) := by
  intro k
  have hCf : ∀ i, ∃ C ≥ 0, ∀ x, R < spatialRadius x →
      ‖iteratedFDeriv ℝ i f x‖ ≤ C * spatialRadius x ^ (-α - (i : ℝ)) := by
    intro i; obtain ⟨C, hC⟩ := hf i
    exact ⟨max C 0, le_max_right _ _, fun x hx =>
      (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith) _))⟩
  have hCg : ∀ i, ∃ C ≥ 0, ∀ x, R < spatialRadius x →
      ‖iteratedFDeriv ℝ i g x‖ ≤ C * spatialRadius x ^ (-β - (i : ℝ)) := by
    intro i; obtain ⟨C, hC⟩ := hg i
    exact ⟨max C 0, le_max_right _ _, fun x hx =>
      (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith) _))⟩
  choose Cf hCf_nn hCf_bd using hCf
  choose Cg hCg_nn hCg_bd using hCg
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cf i * Cg (k - i), fun x hx => ?_⟩
  have hopen := isOpen_endDomain R
  have huniq : UniqueDiffOn ℝ (endDomain R) := hopen.uniqueDiffOn
  have hle := norm_iteratedFDerivWithin_mul_le hf_sm hg_sm huniq hx (n := k) (by simp)
  rw [iteratedFDerivWithin_of_isOpen k hopen hx] at hle
  refine hle.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [iteratedFDerivWithin_of_isOpen i hopen hx, iteratedFDerivWithin_of_isOpen (k - i) hopen hx]
  have hr_pos : 0 < spatialRadius x := lt_of_le_of_lt hR hx
  have hexp : spatialRadius x ^ (-α - (i : ℝ)) * spatialRadius x ^ (-β - ((k - i : ℕ) : ℝ)) =
      spatialRadius x ^ (-(α + β) - (k : ℝ)) := by
    rw [← Real.rpow_add hr_pos]
    congr 1
    have hki : ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) := Nat.cast_sub hi_le
    linarith
  have h1 := hCf_bd i x hx
  have h2 := hCg_bd (k - i) x hx
  have h3 : ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖ ≤
      (Cf i * Cg (k - i)) * spatialRadius x ^ (-(α + β) - (k : ℝ)) := by
    calc ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖
        ≤ (Cf i * spatialRadius x ^ (-α - (i : ℝ))) *
          (Cg (k - i) * spatialRadius x ^ (-β - ((k - i : ℕ) : ℝ))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (hCf_nn i) (Real.rpow_nonneg hr_pos.le _))
      _ = (Cf i * Cg (k - i)) * (spatialRadius x ^ (-α - (i : ℝ)) *
          spatialRadius x ^ (-β - ((k - i : ℕ) : ℝ))) := by ring
      _ = (Cf i * Cg (k - i)) * spatialRadius x ^ (-(α + β) - (k : ℝ)) := by rw [hexp]
  have hch : (0 : ℝ) ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖
      = (k.choose i : ℝ) * (‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖) := by ring
    _ ≤ (k.choose i : ℝ) * ((Cf i * Cg (k - i)) * spatialRadius x ^ (-(α + β) - (k : ℝ))) :=
        mul_le_mul_of_nonneg_left h3 hch
    _ = (k.choose i : ℝ) * Cf i * Cg (k - i) * spatialRadius x ^ (-(α + β) - (k : ℝ)) := by ring

/-- Any smooth function on `{r > 0}` that is invariant under `x₀`-translation and homogeneous
of degree `-α` under radial scaling `x ↦ t • x` (`t > 0`) obeys `SmoothAsymptoticDecay α R`. -/
private lemma smoothAsymptoticDecay_of_homog {α R : ℝ} (hR : 0 < R) {f : Coord5 → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f {x : Coord5 | 0 < r x})
    (hf_stat : ∀ s x, f (timeShift5 s x) = f x)
    (hf_hom : ∀ (t : ℝ) (x : Coord5), 0 < t → 0 < r x → f (t • x) = t ^ (-α) * f x) :
    SmoothAsymptoticDecay α R f := by
  have hopen : IsOpen {x : Coord5 | 0 < r x} := Ref.open_domain
  let K : Set Coord5 := {u : Coord5 | u 0 = 0 ∧ r u = 1}
  have hK_compact : IsCompact K := by
    have hclosed : IsClosed K :=
      (isClosed_eq (continuous_apply 0) continuous_const).inter
        (isClosed_eq Ref.continuous_r continuous_const)
    have hbdd : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun u hu => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hsq := Ref.r_sq u
      rw [hu.2, one_pow] at hsq
      fin_cases i
      · simp [hu.1]
      · change |u 1| ≤ 1; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      · change |u 2| ≤ 1; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      · change |u 3| ≤ 1; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      · change |u 4| ≤ 1; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hK_sub : K ⊆ {x : Coord5 | 0 < r x} := fun u hu => by show 0 < r u; rw [hu.2]; norm_num
  intro k
  have hcont : ContinuousOn (fun u => ‖iteratedFDeriv ℝ k f u‖) K := by
    have hcont_d := (hf_sm.continuousOn_iteratedFDerivWithin (m := k) (by simp)
      hopen.uniqueDiffOn).mono hK_sub
    refine (continuous_norm.comp_continuousOn hcont_d).congr fun u hu => ?_
    change ‖iteratedFDeriv ℝ k f u‖ = ‖iteratedFDerivWithin ℝ k f {x | 0 < r x} u‖
    rw [iteratedFDerivWithin_of_isOpen k hopen (hK_sub hu)]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ u ∈ K, ‖iteratedFDeriv ℝ k f u‖ ≤ C := by
    by_cases hne : K.Nonempty
    · obtain ⟨u₀, _, hu₀⟩ := hK_compact.exists_isMaxOn hne hcont
      exact ⟨‖iteratedFDeriv ℝ k f u₀‖, fun u hu => hu₀ hu⟩
    · exact ⟨0, fun u hu => (hne ⟨u, hu⟩).elim⟩
  refine ⟨C, fun x hx => ?_⟩
  have hrx : 0 < r x := by rw [← spatialRadius_eq_r]; linarith
  let t : ℝ := r x
  let y : Coord5 := timeShift5 (-x 0) x
  let u : Coord5 := t⁻¹ • y
  have hy_r : r y = t := by simp [y, t, r_timeShift5]
  have hy0 : y 0 = 0 := by simp [y, timeShift5]
  have hu_mem : u ∈ K := by
    refine ⟨by simp [u, hy0], ?_⟩
    unfold r
    have hsum : ∑ j : Fin 4, (u j.succ) ^ 2 = (t⁻¹) ^ 2 * ∑ j : Fin 4, (y j.succ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp [u]; ring
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hrx.le)]
    change t⁻¹ * r y = 1
    rw [hy_r, inv_mul_cancel₀ hrx.ne']
  have hshift_eq : iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k f y := by
    have heq : (fun z => f (timeShift5 (x 0) z)) = f := by ext z; exact hf_stat _ z
    have h1 : iteratedFDeriv ℝ k (fun z => f (z + x 0 • Pi.single 0 1)) y =
        iteratedFDeriv ℝ k f (y + x 0 • Pi.single 0 1) :=
      iteratedFDeriv_comp_add_right k (x 0 • Pi.single 0 1) y
    have hyx : y + x 0 • Pi.single 0 1 = x := by
      ext i; fin_cases i <;> simp [y, timeShift5]
    rw [hyx] at h1
    have h2 : (fun z => f (z + x 0 • Pi.single 0 1)) = f := heq
    rw [h2] at h1
    exact h1.symm
  have hscale_eq : ∀ z, 0 < r z → f (t • z) = t ^ (-α) * f z := fun z hz => hf_hom t z hrx hz
  have hscale_deriv : ‖iteratedFDeriv ℝ k f y‖ = t ^ (-α - (k : ℝ)) * ‖iteratedFDeriv ℝ k f u‖ := by
    have hty : t • u = y := by
      change t • (t⁻¹ • y) = y
      rw [smul_smul, mul_inv_cancel₀ hrx.ne', one_smul]
    have hev : (fun z => f (t • z)) =ᶠ[𝓝 u] fun z => t ^ (-α) * f z := by
      filter_upwards [hopen.mem_nhds (hK_sub hu_mem)] with z hz
      exact hscale_eq z hz
    have hfa : ContDiffAt ℝ k f u := (hf_sm.contDiffAt (hopen.mem_nhds (hK_sub hu_mem))).of_le (by simp)
    have hL : iteratedFDeriv ℝ k (fun z => f (t • z)) u =
        t ^ k • iteratedFDeriv ℝ k f (t • u) := by
      let g : Coord5 ≃L[ℝ] Coord5 :=
        (LinearEquiv.smulOfNeZero ℝ Coord5 t hrx.ne').toContinuousLinearEquiv
      have hgu : g u ∈ {z : Coord5 | 0 < r z} := by
        change 0 < r (t • u); rw [hty, hy_r]; exact hrx
      have hpre_open : IsOpen (g ⁻¹' {z : Coord5 | 0 < r z}) := hopen.preimage g.continuous
      have hsc := g.iteratedFDerivWithin_comp_right f hopen.uniqueDiffOn hgu k
      rw [iteratedFDerivWithin_of_isOpen k hpre_open hgu,
          iteratedFDerivWithin_of_isOpen k hopen hgu] at hsc
      have hfg : f ∘ (g : Coord5 → Coord5) = fun z => f (t • z) := rfl
      rw [hfg] at hsc
      ext v
      have hv := congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin k => Coord5) ℝ => L v) hsc
      simpa [g, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin] using hv
    have hR_eq : iteratedFDeriv ℝ k (fun z => t ^ (-α) * f z) u =
        t ^ (-α) • iteratedFDeriv ℝ k f u := by
      change iteratedFDeriv ℝ k (t ^ (-α) • f) u = t ^ (-α) • iteratedFDeriv ℝ k f u
      exact iteratedFDeriv_const_smul_apply hfa
    have hEq : t ^ k • iteratedFDeriv ℝ k f y = t ^ (-α) • iteratedFDeriv ℝ k f u := by
      rw [← hty, ← hL, (hev.iteratedFDeriv ℝ k).eq_of_nhds, hR_eq]
    have hnorm := congrArg norm hEq
    simp only [norm_smul, Real.norm_eq_abs] at hnorm
    rw [abs_of_pos (pow_pos hrx k), abs_of_pos (Real.rpow_pos_of_pos hrx (-α))] at hnorm
    have htk_ne : t ^ k ≠ 0 := (pow_pos hrx k).ne'
    have hpow : t ^ (-α) / t ^ k = t ^ (-α - (k : ℝ)) := by
      rw [Real.rpow_sub hrx, Real.rpow_natCast]
    calc ‖iteratedFDeriv ℝ k f y‖
        = t ^ (-α) * ‖iteratedFDeriv ℝ k f u‖ / t ^ k := by
          field_simp [htk_ne]; linarith
      _ = (t ^ (-α) / t ^ k) * ‖iteratedFDeriv ℝ k f u‖ := by ring
      _ = t ^ (-α - (k : ℝ)) * ‖iteratedFDeriv ℝ k f u‖ := by rw [hpow]
  rw [hshift_eq, hscale_deriv, spatialRadius_eq_r]
  calc t ^ (-α - (k : ℝ)) * ‖iteratedFDeriv ℝ k f u‖
      ≤ t ^ (-α - (k : ℝ)) * C :=
        mul_le_mul_of_nonneg_left (hC u hu_mem) (Real.rpow_nonneg hrx.le _)
    _ = C * t ^ (-α - (k : ℝ)) := mul_comm _ _

/-- Differentiated decay of `(1 + a² / r²)⁻¹` via `norm_iteratedFDerivWithin_comp_le`. -/
private lemma smoothAsymptoticDecay_inv_one_add_sq (a : ℝ) (ha : a = 0 ∨ a = 1) :
    SmoothAsymptoticDecay 0 2 (fun x : Coord5 => (1 + a ^ 2 / r x ^ 2)⁻¹) := by
  let h : Coord5 → ℝ := fun x => 1 + a ^ 2 / r x ^ 2
  have hh_sm : ContDiffOn ℝ ∞ h (endDomain 2) := by
    have hsub : endDomain 2 ⊆ {x : Coord5 | 0 < r x} := fun x hx => by
      change 0 < r x; rw [← spatialRadius_eq_r]; linarith [show 2 < spatialRadius x from hx]
    have hr := Ref.smooth_r.mono hsub
    exact contDiffOn_const.add (contDiffOn_const.div (hr.pow 2) fun x hx =>
      (pow_pos (hsub hx) 2).ne')
  have hdec_h2 : SmoothAsymptoticDecay 2 2 (fun x => a ^ 2 / r x ^ 2) := by
    refine smoothAsymptoticDecay_of_homog (by norm_num) ?_ ?_ ?_
    · exact contDiffOn_const.div (Ref.smooth_r.pow 2) fun x hx => (pow_pos hx 2).ne'
    · intro s x; simp [r_timeShift5]
    · intro t x ht hx
      have hrt : r (t • x) = t * r x := by
        unfold r
        have hsum : ∑ j : Fin 4, ((t • x) j.succ) ^ 2 = t ^ 2 * ∑ j : Fin 4, (x j.succ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp; ring
        rw [hsum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
      rw [hrt, Real.rpow_neg ht.le, Real.rpow_two]
      field_simp [ht.ne', hx.ne']
  have hinv_sm : ContDiffOn ℝ ∞ (Inv.inv : ℝ → ℝ) (Ioo (1 / 2 : ℝ) 3) :=
    contDiffOn_id.inv fun u hu => by simp only [id_eq]; linarith [hu.1]
  have hmaps : MapsTo h (endDomain 2) (Ioo (1 / 2 : ℝ) 3) := by
    intro x hx
    have hrx : 2 < r x := by rw [← spatialRadius_eq_r]; exact hx
    have ha2 : a ^ 2 ≤ 1 := by rcases ha with rfl | rfl <;> norm_num
    have hdiv_nn : 0 ≤ a ^ 2 / r x ^ 2 := by positivity
    have hdiv_le : a ^ 2 / r x ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    exact ⟨by linarith, by linarith⟩
  intro n
  have hK_sub : Icc (1 : ℝ) 2 ⊆ Ioo (1 / 2 : ℝ) 3 := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hC_inv : ∃ C ≥ 0, ∀ i ≤ n, ∀ u ∈ Icc (1 : ℝ) 2,
      ‖iteratedFDerivWithin ℝ i (Inv.inv : ℝ → ℝ) (Ioo (1 / 2 : ℝ) 3) u‖ ≤ C := by
    have h_each : ∀ i : ℕ, ∃ Ci ≥ 0, ∀ u ∈ Icc (1 : ℝ) 2,
        ‖iteratedFDerivWithin ℝ i (Inv.inv : ℝ → ℝ) (Ioo (1 / 2 : ℝ) 3) u‖ ≤ Ci := by
      intro i
      have hcont := (hinv_sm.continuousOn_iteratedFDerivWithin (m := i) (by simp)
        isOpen_Ioo.uniqueDiffOn).mono hK_sub
      obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn ⟨1, by norm_num, by norm_num⟩
        (continuous_norm.comp_continuousOn hcont)
      exact ⟨max ‖iteratedFDerivWithin ℝ i (Inv.inv : ℝ → ℝ) (Ioo (1 / 2 : ℝ) 3) u₀‖ 0,
        le_max_right _ _, fun u hu => (hu₀ hu).trans (le_max_left _ _)⟩
    choose Ci hCi_nn hCi_bd using h_each
    refine ⟨∑ i ∈ Finset.range (n + 1), Ci i, Finset.sum_nonneg fun i _ => hCi_nn i,
      fun i hi u hu => (hCi_bd i u hu).trans ?_⟩
    exact Finset.single_le_sum (fun j _ => hCi_nn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  obtain ⟨C_inv, hC_inv_nn, hC_inv_bd⟩ := hC_inv
  have hM_h : ∃ M ≥ 1, ∀ i, 1 ≤ i → i ≤ n → ∀ x, 2 < spatialRadius x →
      ‖iteratedFDerivWithin ℝ i h (endDomain 2) x‖ ≤ (M * (spatialRadius x)⁻¹) ^ i := by
    have h_each : ∀ i : ℕ, ∃ Ci ≥ 1, ∀ x, 2 < spatialRadius x →
        ‖iteratedFDeriv ℝ i (fun y => a ^ 2 / r y ^ 2) x‖ ≤ Ci * spatialRadius x ^ (-2 - (i : ℝ)) := by
      intro i
      obtain ⟨C, hC⟩ := hdec_h2 i
      exact ⟨max C 1, le_max_right _ _, fun x hx =>
        (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (by linarith) _))⟩
    choose Ci hCi_ge hCi_bd using h_each
    let M : ℝ := 1 + ∑ i ∈ Finset.range (n + 1), Ci i
    have hM_ge : 1 ≤ M := by
      have : 0 ≤ ∑ i ∈ Finset.range (n + 1), Ci i :=
        Finset.sum_nonneg fun i _ => by linarith [hCi_ge i]
      linarith
    refine ⟨M, hM_ge, fun i hi1 hin x hx => ?_⟩
    have hopen := isOpen_endDomain 2
    rw [iteratedFDerivWithin_of_isOpen i hopen hx]
    have hderiv_add : iteratedFDeriv ℝ i h x =
        iteratedFDeriv ℝ i (fun y => a ^ 2 / r y ^ 2) x := by
      have hsm1 : ContDiffAt ℝ i (fun _ : Coord5 => (1 : ℝ)) x := contDiffAt_const
      have hsm2 : ContDiffAt ℝ i (fun y => a ^ 2 / r y ^ 2) x := by
        have hsub : endDomain 2 ⊆ {y : Coord5 | 0 < r y} := fun y hy => by
          change 0 < r y; rw [← spatialRadius_eq_r]; linarith [show 2 < spatialRadius y from hy]
        exact (((contDiffOn_const.div (Ref.smooth_r.pow 2) fun y hy =>
          (pow_pos hy 2).ne').mono hsub).contDiffAt (hopen.mem_nhds hx)).of_le (by simp)
      change iteratedFDeriv ℝ i ((fun _ : Coord5 => (1 : ℝ)) + fun y => a ^ 2 / r y ^ 2) x = _
      rw [iteratedFDeriv_add_apply hsm1 hsm2,
          iteratedFDeriv_const_of_ne (by omega : i ≠ 0), Pi.zero_apply, zero_add]
    rw [hderiv_add]
    have hCi_le_M : Ci i ≤ M := by
      have := Finset.single_le_sum (fun j _ => by linarith [hCi_ge j] : ∀ j ∈ Finset.range (n + 1), 0 ≤ Ci j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))
      linarith
    have hCi_le_Mi : Ci i ≤ M ^ i := hCi_le_M.trans (le_self_pow₀ hM_ge (by omega))
    have hr_gt1 : 1 ≤ spatialRadius x := by linarith
    have hr_pos : 0 < spatialRadius x := by linarith
    have hpow_le : spatialRadius x ^ (-2 - (i : ℝ)) ≤ ((spatialRadius x)⁻¹) ^ i := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hr_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hr_gt1 (by linarith)
    calc ‖iteratedFDeriv ℝ i (fun y => a ^ 2 / r y ^ 2) x‖
        ≤ Ci i * spatialRadius x ^ (-2 - (i : ℝ)) := hCi_bd i x hx
      _ ≤ M ^ i * ((spatialRadius x)⁻¹) ^ i :=
          mul_le_mul hCi_le_Mi hpow_le (Real.rpow_nonneg hr_pos.le _) (by positivity)
      _ = (M * (spatialRadius x)⁻¹) ^ i := (mul_pow M _ i).symm
  obtain ⟨M, _, hM_bd⟩ := hM_h
  refine ⟨(Nat.factorial n : ℝ) * C_inv * M ^ n, fun x hx => ?_⟩
  have hopen := isOpen_endDomain 2
  have hx_mem : x ∈ endDomain 2 := hx
  have hcomp := norm_iteratedFDerivWithin_comp_le hinv_sm hh_sm (n := n) (by simp)
    isOpen_Ioo.uniqueDiffOn hopen.uniqueDiffOn hmaps hx_mem
    (C := C_inv) (D := M * (spatialRadius x)⁻¹)
    (fun i hi => by
      have hrx : 2 < r x := by rw [← spatialRadius_eq_r]; exact hx
      have ha2 : a ^ 2 ≤ 1 := by rcases ha with rfl | rfl <;> norm_num
      have hdiv_le : a ^ 2 / r x ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      exact hC_inv_bd i hi (h x) ⟨by linarith [div_nonneg (sq_nonneg a) (sq_nonneg (r x))], by linarith⟩)
    (fun i hi1 hin => hM_bd i hi1 hin x hx)
  rw [iteratedFDerivWithin_of_isOpen n hopen hx_mem] at hcomp
  have hr_pos : 0 < spatialRadius x := by linarith
  have hpow : (M * (spatialRadius x)⁻¹) ^ n = M ^ n * spatialRadius x ^ (-0 - (n : ℝ)) := by
    rw [mul_pow, inv_pow, neg_zero, zero_sub, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
  calc ‖iteratedFDeriv ℝ n (fun y => (1 + a ^ 2 / r y ^ 2)⁻¹) x‖
      ≤ (Nat.factorial n : ℝ) * C_inv * (M * (spatialRadius x)⁻¹) ^ n := hcomp
    _ = (Nat.factorial n : ℝ) * C_inv * M ^ n * spatialRadius x ^ (-0 - (n : ℝ)) := by rw [hpow]; ring

/-- Differentiated `O_∞(r⁻¹)` asymptotic flatness for `reference a a - minkowski5` on `{r > 2}`. -/
theorem reference_asymptoticDecay (a : ℝ) (ha : a = 0 ∨ a = 1) (i j : Fin 5) :
    SmoothAsymptoticDecay 1 2 (fun x : Coord5 => reference a a x i j - minkowski5 i j) := by
  have hsub_dom : endDomain 2 ⊆ {x : Coord5 | 0 < r x} := fun x hx => by
    change 0 < r x; rw [← spatialRadius_eq_r]; linarith [show 2 < spatialRadius x from hx]
  have hrt_scale : ∀ (t : ℝ) (x : Coord5), 0 < t → r (t • x) = t * r x := by
    intro t x ht
    unfold r
    have hsum : ∑ k : Fin 4, ((t • x) k.succ) ^ 2 = t ^ 2 * ∑ k : Fin 4, (x k.succ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp; ring
    rw [hsum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  have hn_scale : ∀ (t : ℝ) (x : Coord5), 0 < t → 0 < r x → Ref.n (t • x) = Ref.n x := by
    intro t x ht hx
    ext k
    by_cases hk : k = 0
    · simp [Ref.n, hk]
    · simp only [Ref.n, ite_eq_right hk, Pi.smul_apply, smul_eq_mul, hrt_scale t x ht]
      field_simp [ht.ne', hx.ne']
  have hdn_scale : ∀ (t : ℝ) (x : Coord5) (k : Fin 5), 0 < t → 0 < r x →
      Ref.dn (t • x) k = t⁻¹ • Ref.dn x k := by
    intro t x k ht hx
    ext l
    simp only [Ref.dn, hn_scale t x ht hx, hrt_scale t x ht, Pi.smul_apply, smul_eq_mul]
    field_simp [ht.ne', hx.ne']
  have hspin_scale : ∀ (t : ℝ) (x : Coord5), 0 < t → 0 < r x →
      Ref.spin a a (t • x) = t⁻¹ • Ref.spin a a x := by
    intro t x ht hx
    ext l
    simp only [Ref.spin, hn_scale t x ht hx, hdn_scale t x _ ht hx, Pi.smul_apply, smul_eq_mul]
    ring
  have hsm_n : ∀ k : Fin 5, ContDiffOn ℝ ∞ (fun x => Ref.n x k) {x : Coord5 | 0 < r x} := by
    intro k
    by_cases hk : k = 0
    · simp [Ref.n, hk]; exact contDiffOn_const
    · simp only [Ref.n, ite_eq_right hk]
      exact ((ContinuousLinearMap.proj (R := ℝ) k).contDiff.contDiffOn).div Ref.smooth_r
        fun x hx => hx.ne'
  have hsm_dn : ∀ k l : Fin 5, ContDiffOn ℝ ∞ (fun x => Ref.dn x k l) {x : Coord5 | 0 < r x} := by
    intro k l
    unfold Ref.dn
    exact (contDiffOn_const.sub ((hsm_n k).mul (hsm_n l))).div Ref.smooth_r fun x hx => hx.ne'
  have hsm_spin : ∀ l : Fin 5, ContDiffOn ℝ ∞ (fun x => Ref.spin a a x l) {x : Coord5 | 0 < r x} := by
    intro l
    unfold Ref.spin
    exact (contDiffOn_const.mul (((hsm_n 1).mul (hsm_dn 2 l)).sub ((hsm_n 2).mul (hsm_dn 1 l)))).add
      (contDiffOn_const.mul (((hsm_n 3).mul (hsm_dn 4 l)).sub ((hsm_n 4).mul (hsm_dn 3 l))))
  have hsm_dv : ∀ l : Fin 5, ContDiffOn ℝ ∞ (fun x => Ref.dv x l) {x : Coord5 | 0 < r x} := by
    intro l; exact contDiffOn_const.add (hsm_n l)
  let P1 : Coord5 → ℝ := fun x => -(Ref.n x i * Ref.spin a a x j + Ref.spin a a x i * Ref.n x j)
  let P2 : Coord5 → ℝ := fun x => a ^ 2 * (Ref.dn x 1 i * Ref.dn x 1 j + Ref.dn x 2 i * Ref.dn x 2 j +
    Ref.dn x 3 i * Ref.dn x 3 j + Ref.dn x 4 i * Ref.dn x 4 j)
  let Q3 : Coord5 → ℝ := fun x => (Ref.mass a a / r x ^ 2) *
    ((Ref.dv x i - Ref.spin a a x i) * (Ref.dv x j - Ref.spin a a x j))
  let W3 : Coord5 → ℝ := fun x => (1 + a ^ 2 / r x ^ 2)⁻¹
  have hdecomp : ∀ x : Coord5, 0 < r x →
      reference a a x i j - minkowski5 i j = P1 x + P2 x + (Q3 x * W3 x) := by
    intro x hx
    have hd := congrFun (congrFun (Ref.decomposition a a x) i) j
    rw [omega_equal a hx] at hd
    have hflat : (-1 : ℝ) * (Ref.dv x i * Ref.dv x j) +
        (Ref.n x i * Ref.dv x j + Ref.dv x i * Ref.n x j) +
        r x ^ 2 * (Ref.dn x 1 i * Ref.dn x 1 j + Ref.dn x 2 i * Ref.dn x 2 j +
          Ref.dn x 3 i * Ref.dn x 3 j + Ref.dn x 4 i * Ref.dn x 4 j) = minkowski5 i j := by
      have hu := Ref.unit hx
      have hdn_prod (a1 a2 a3 a4 b1 b2 b3 b4 : ℝ) :
          r x ^ 2 * ((a1 / r x) * (b1 / r x) + (a2 / r x) * (b2 / r x) +
            (a3 / r x) * (b3 / r x) + (a4 / r x) * (b4 / r x)) =
          a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4 := by
        field_simp [hx.ne']
      suffices (-1 : ℝ) * (Ref.dv x i * Ref.dv x j) +
          (Ref.n x i * Ref.dv x j + Ref.dv x i * Ref.n x j) +
          r x ^ 2 * (Ref.dn x 1 i * Ref.dn x 1 j + Ref.dn x 2 i * Ref.dn x 2 j +
            Ref.dn x 3 i * Ref.dn x 3 j + Ref.dn x 4 i * Ref.dn x 4 j) -
          (Ref.n x i * Ref.n x j) *
            (Ref.n x 1 ^ 2 + Ref.n x 2 ^ 2 + Ref.n x 3 ^ 2 + Ref.n x 4 ^ 2 - 1) =
          minkowski5 i j by
        linear_combination this + (Ref.n x i * Ref.n x j) * hu
      simp only [Ref.dv, Ref.dn, e, hdn_prod]
      fin_cases i <;> fin_cases j <;>
        simp [Ref.n_time, minkowski5] <;> ring
    have hfrac : Ref.mass a a / (r x ^ 2 + a ^ 2) = (Ref.mass a a / r x ^ 2) * W3 x := by
      unfold W3
      have hpos : 0 < r x ^ 2 + a ^ 2 := by positivity
      field_simp [hx.ne', hpos.ne']
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Pi.sub_apply] at hd
    rw [hd, hfrac]
    dsimp only [P1, P2, Q3]
    linear_combination hflat
  have hP1_sm : ContDiffOn ℝ ∞ P1 {x : Coord5 | 0 < r x} :=
    (((hsm_n i).mul (hsm_spin j)).add ((hsm_spin i).mul (hsm_n j))).neg
  have hP2_sm : ContDiffOn ℝ ∞ P2 {x : Coord5 | 0 < r x} :=
    contDiffOn_const.mul (((((hsm_dn 1 i).mul (hsm_dn 1 j)).add ((hsm_dn 2 i).mul (hsm_dn 2 j))).add
      ((hsm_dn 3 i).mul (hsm_dn 3 j))).add ((hsm_dn 4 i).mul (hsm_dn 4 j)))
  have hn_shift : ∀ s x, Ref.n (timeShift5 s x) = Ref.n x := fun s x => by
    ext k
    by_cases hk : k = 0
    · simp [Ref.n, hk]
    · simp only [Ref.n, ite_eq_right hk, r_timeShift5]
      simp [timeShift5, hk]
  have hdn_shift : ∀ s x k, Ref.dn (timeShift5 s x) k = Ref.dn x k := fun s x k => by
    ext l; simp [Ref.dn, hn_shift, r_timeShift5]
  have hsp_shift : ∀ s x, Ref.spin a a (timeShift5 s x) = Ref.spin a a x := fun s x => by
    ext l; simp [Ref.spin, hn_shift, hdn_shift]
  have hP1_dec : SmoothAsymptoticDecay 1 2 P1 := by
    refine smoothAsymptoticDecay_of_homog (by norm_num) hP1_sm ?_ ?_
    · intro s x; simp [P1, hn_shift, hsp_shift]
    · intro t x ht hx
      simp only [P1, hn_scale t x ht hx, hspin_scale t x ht hx, Pi.smul_apply, smul_eq_mul,
        Real.rpow_neg_one]
      ring
  have hP2_dec : SmoothAsymptoticDecay 2 2 P2 := by
    refine smoothAsymptoticDecay_of_homog (by norm_num) hP2_sm ?_ ?_
    · intro s x; simp [P2, hdn_shift]
    · intro t x ht hx
      simp only [P2, hdn_scale t x _ ht hx, Pi.smul_apply, smul_eq_mul,
        Real.rpow_neg ht.le, Real.rpow_two]
      field_simp [ht.ne']
  have hdv_dec : ∀ l : Fin 5, SmoothAsymptoticDecay 0 2 (fun x => Ref.dv x l) := by
    intro l
    refine smoothAsymptoticDecay_of_homog (by norm_num) (hsm_dv l) ?_ ?_
    · intro s x; simp [Ref.dv, hn_shift]
    · intro t x ht hx
      simp [Ref.dv, hn_scale t x ht hx]
  have hspin_dec : ∀ l : Fin 5, SmoothAsymptoticDecay 1 2 (fun x => Ref.spin a a x l) := by
    intro l
    refine smoothAsymptoticDecay_of_homog (by norm_num) (hsm_spin l) ?_ ?_
    · intro s x; simp [hsp_shift]
    · intro t x ht hx
      simp [hspin_scale t x ht hx, Real.rpow_neg_one]
  have hfac_dec : ∀ l : Fin 5, SmoothAsymptoticDecay 0 2 (fun x => Ref.dv x l - Ref.spin a a x l) := by
    intro l
    have hneg : SmoothAsymptoticDecay 0 2 (fun x => (-1 : ℝ) * Ref.spin a a x l) :=
      smoothAsymptoticDecay_const_mul (-1)
        (smoothAsymptoticDecay_mono (by norm_num) (by norm_num) (hspin_dec l))
        ((hsm_spin l).mono hsub_dom)
    have hadd := smoothAsymptoticDecay_add (hdv_dec l) hneg
      ((hsm_dv l).mono hsub_dom) (contDiffOn_const.mul ((hsm_spin l).mono hsub_dom))
    convert hadd using 1; ext x; ring
  have hmr_dec : SmoothAsymptoticDecay 2 2 (fun x => Ref.mass a a / r x ^ 2) := by
    refine smoothAsymptoticDecay_of_homog (by norm_num)
      (contDiffOn_const.div (Ref.smooth_r.pow 2) fun x hx => (pow_pos hx 2).ne') ?_ ?_
    · intro s x; simp [r_timeShift5]
    · intro t x ht hx
      rw [hrt_scale t x ht, Real.rpow_neg ht.le, Real.rpow_two]
      field_simp [ht.ne', hx.ne']
  have hQ3_sm : ContDiffOn ℝ ∞ Q3 (endDomain 2) :=
    (contDiffOn_const.div ((Ref.smooth_r.mono hsub_dom).pow 2) fun x hx =>
      (pow_pos (hsub_dom hx) 2).ne').mul
      ((((hsm_dv i).mono hsub_dom).sub ((hsm_spin i).mono hsub_dom)).mul
        (((hsm_dv j).mono hsub_dom).sub ((hsm_spin j).mono hsub_dom)))
  have hW3_sm : ContDiffOn ℝ ∞ W3 (endDomain 2) := by
    refine (contDiffOn_const.add (contDiffOn_const.div ((Ref.smooth_r.mono hsub_dom).pow 2)
      fun x hx => (pow_pos (hsub_dom hx) 2).ne')).inv ?_
    intro x hx
    have hpos : 0 < 1 + a ^ 2 / r x ^ 2 := by positivity
    exact hpos.ne'
  have hQ3_dec : SmoothAsymptoticDecay 2 2 Q3 := by
    have hprod := smoothAsymptoticDecay_mul (by norm_num) (hfac_dec i) (hfac_dec j)
      (((hsm_dv i).mono hsub_dom).sub ((hsm_spin i).mono hsub_dom))
      (((hsm_dv j).mono hsub_dom).sub ((hsm_spin j).mono hsub_dom))
    have hprod2 := smoothAsymptoticDecay_mul (by norm_num) hmr_dec hprod
      (contDiffOn_const.div ((Ref.smooth_r.mono hsub_dom).pow 2) fun x hx =>
        (pow_pos (hsub_dom hx) 2).ne')
      ((((hsm_dv i).mono hsub_dom).sub ((hsm_spin i).mono hsub_dom)).mul
        (((hsm_dv j).mono hsub_dom).sub ((hsm_spin j).mono hsub_dom)))
    simpa [Q3, add_zero] using hprod2
  have hQW_dec : SmoothAsymptoticDecay 2 2 (fun x => Q3 x * W3 x) := by
    have h := smoothAsymptoticDecay_mul (by norm_num) hQ3_dec
      (smoothAsymptoticDecay_inv_one_add_sq a ha) hQ3_sm hW3_sm
    simpa [add_zero] using h
  have hsum_dec : SmoothAsymptoticDecay 1 2 (fun x => P1 x + P2 x + Q3 x * W3 x) :=
    smoothAsymptoticDecay_add
      (smoothAsymptoticDecay_add hP1_dec
        (smoothAsymptoticDecay_mono (by norm_num) (by norm_num) hP2_dec)
        (hP1_sm.mono hsub_dom) (hP2_sm.mono hsub_dom))
      (smoothAsymptoticDecay_mono (by norm_num) (by norm_num) hQW_dec)
      ((hP1_sm.mono hsub_dom).add (hP2_sm.mono hsub_dom))
      (hQ3_sm.mul hW3_sm)
  intro k
  obtain ⟨C, hC⟩ := hsum_dec k
  refine ⟨C, fun x hx => ?_⟩
  have hev : (fun y : Coord5 => reference a a y i j - minkowski5 i j) =ᶠ[𝓝 x]
      fun y => P1 y + P2 y + Q3 y * W3 y := by
    filter_upwards [(isOpen_endDomain 2).mem_nhds hx] with y hy
    exact hdecomp y (hsub_dom hy)
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  exact hC x hx

end AsymptoticDecay

/-! ## Section 6: Exact causal domains `I⁺(ℳ_ext)`, `I⁻(ℳ_ext)`, `ℰ`, and `ℋ⁺` -/

section CausalDomains

private lemma n_component {x : Coord5} (hx : 0 < r x) (k : Fin 5) (hk : k ≠ 0) :
    x k = r x * Ref.n x k := by
  simp [Ref.n, hk, mul_div_cancel₀ _ hx.ne']

/-- The asymptotically flat end chart on `endDomain 2`. -/
def mpEndChart (x : Coord5) : mpOpen :=
  if hx : 0 < spatialRadius x then ⟨x, hx⟩ else mpBasepoint

private lemma mpEndChart_of_mem {x : Coord5} (hx : x ∈ endDomain 2) :
    mpEndChart x = ⟨x, by change 0 < spatialRadius x; linarith [show 2 < spatialRadius x from hx]⟩ := by
  unfold mpEndChart
  split_ifs with h
  · rfl
  · exact (h (by linarith [show 2 < spatialRadius x from hx])).elim

private lemma mpEndRegion_eq :
    mpEndChart '' endDomain 2 = {p : mpOpen | 2 < r p.1} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mpEndChart_of_mem hx]
    change 2 < r x
    rw [← spatialRadius_eq_r]; exact hx
  · intro hp
    refine ⟨p.1, ?_, ?_⟩
    · change 2 < spatialRadius p.1; rw [spatialRadius_eq_r]; exact hp
    · rw [mpEndChart_of_mem (by change 2 < spatialRadius p.1; rw [spatialRadius_eq_r]; exact hp)]

/-- Every point of `mpOpen` lies in the chronological future of `ℳ_ext = {r > 2}` via an
explicit straight-line ingoing future-timelike curve. -/
theorem mpChronologicalFuture_endRegion (a : ℝ) :
    (mpTimeOrient a).chronologicalFuture (mpEndChart '' endDomain 2) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro q
  have hq : 0 < r q.1 := (spatialRadius_eq_r q.1) ▸ q.2
  let R₀ : ℝ := max 3 (r q.1 + 1)
  have hR₀_gt2 : 2 < R₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hL : 0 < R₀ - r q.1 := by linarith [le_max_right (3 : ℝ) (r q.1 + 1)]
  let L : ℝ := R₀ - r q.1
  let m : ℝ := Ref.mass a a
  have hm : 0 < m := by unfold m Ref.mass; positivity
  let ε : ℝ := 1 / (1 + m / r q.1 ^ 2)
  have hε_pos : 0 < ε := by positivity
  let γ_val : ℝ → Coord5 := fun t =>
    ![q.1 0 - (1 + ε) * (L - t),
      (R₀ - t) * Ref.n q.1 1, (R₀ - t) * Ref.n q.1 2,
      (R₀ - t) * Ref.n q.1 3, (R₀ - t) * Ref.n q.1 4]
  have hγ_r : ∀ t ∈ Icc (0 : ℝ) L, r (γ_val t) = R₀ - t := by
    intro t ht
    have hpos : 0 ≤ R₀ - t := by linarith [ht.2, hq]
    unfold r
    have hsum : ∑ j : Fin 4, (γ_val t j.succ) ^ 2 = (R₀ - t) ^ 2 := by
      simp only [Fin.sum_univ_four, γ_val]
      change ((R₀ - t) * Ref.n q.1 1) ^ 2 + ((R₀ - t) * Ref.n q.1 2) ^ 2 +
        ((R₀ - t) * Ref.n q.1 3) ^ 2 + ((R₀ - t) * Ref.n q.1 4) ^ 2 = (R₀ - t) ^ 2
      linear_combination (R₀ - t) ^ 2 * (Ref.unit hq)
    rw [hsum, Real.sqrt_sq hpos]
  have hγ_pos : ∀ t ∈ Icc (0 : ℝ) L, 0 < spatialRadius (γ_val t) := fun t ht => by
    rw [spatialRadius_eq_r, hγ_r t ht]; linarith [ht.2, hq]
  let γ : ℝ → mpOpen := fun t =>
    if h : 0 < spatialRadius (γ_val t) then ⟨γ_val t, h⟩ else mpBasepoint
  have hγ_eq : ∀ t ∈ Icc (0 : ℝ) L, (γ t).1 = γ_val t := fun t ht => by
    simp [γ, hγ_pos t ht]
  let p₀ : mpOpen := γ 0
  have hp₀_mem : p₀ ∈ mpEndChart '' endDomain 2 := by
    rw [mpEndRegion_eq]
    change 2 < r (γ 0).1
    rw [hγ_eq 0 ⟨le_rfl, hL.le⟩, hγ_r 0 ⟨le_rfl, hL.le⟩]
    linarith
  have hγ_L : γ L = q := by
    apply Subtype.ext
    rw [hγ_eq L ⟨hL.le, le_rfl⟩]
    ext i
    have hRL : R₀ - L = r q.1 := by simp [L]
    fin_cases i
    · simp [γ_val]
    · simp [γ_val, hRL, (n_component hq 1 (by decide)).symm]
    · simp [γ_val, hRL, (n_component hq 2 (by decide)).symm]
    · simp [γ_val, hRL, (n_component hq 3 (by decide)).symm]
    · simp [γ_val, hRL, (n_component hq 4 (by decide)).symm]
  let u : Coord5 := (1 + ε) • Pi.single 0 1 - Ref.n q.1
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ_val u t := by
    intro t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have := ((hasDerivAt_id t).const_sub L).const_mul (1 + ε) |>.const_sub (q.1 0)
      simpa [γ_val, u, Ref.n_time, Pi.single_apply] using this
    · have := ((hasDerivAt_id t).const_sub R₀).mul_const (Ref.n q.1 1)
      simpa [γ_val, u, Pi.single_apply] using this
    · have := ((hasDerivAt_id t).const_sub R₀).mul_const (Ref.n q.1 2)
      simpa [γ_val, u, Pi.single_apply] using this
    · have := ((hasDerivAt_id t).const_sub R₀).mul_const (Ref.n q.1 3)
      simpa [γ_val, u, Pi.single_apply] using this
    · have := ((hasDerivAt_id t).const_sub R₀).mul_const (Ref.n q.1 4)
      simpa [γ_val, u, Pi.single_apply] using this
  have hγ_open : ∀ t ∈ Icc (0 : ℝ) L, (fun s => (γ s).1) =ᶠ[𝓝 t] γ_val := by
    intro t ht
    have hcont : Continuous γ_val := by
      refine continuous_pi fun i => ?_
      fin_cases i <;> dsimp [γ_val] <;> fun_prop
    have hopen_pre : IsOpen {s : ℝ | 0 < spatialRadius (γ_val s)} := by
      have hset : {s : ℝ | 0 < spatialRadius (γ_val s)} = γ_val ⁻¹' {x | 0 < r x} := by
        ext s; simp [spatialRadius_eq_r]
      rw [hset]
      exact Ref.open_domain.preimage hcont
    filter_upwards [hopen_pre.mem_nhds (hγ_pos t ht)] with s hs
    simp [γ, hs]
  have hγ_smooth : ∀ t ∈ Icc (0 : ℝ) L, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γ t := by
    intro t ht
    refine contMDiffAt_mpOpen_of_val ?_
    have hcd : ContDiff ℝ ∞ γ_val := by
      rw [contDiff_pi]; intro i; fin_cases i <;> dsimp [γ_val] <;> fun_prop
    exact hcd.contDiffAt.congr_of_eventuallyEq (hγ_open t ht)
  refine ⟨p₀, hp₀_mem, Relation.TransGen.single ⟨{
    start := 0
    finish := L
    ordered := hL
    curve := γ
    start_eq := rfl
    finish_eq := hγ_L
    smooth := hγ_smooth
  }, ?_, ?_⟩⟩
  · intro t ht; exact (hγ_smooth t ht).contMDiffWithinAt
  · intro t ht
    have hdiff : DifferentiableAt ℝ (fun s => (γ s).1) t :=
      (hγ_deriv t).differentiableAt.congr_of_eventuallyEq (hγ_open t ht)
    have hvel : curveVelocity (I := 𝓘(ℝ, Coord5)) γ t = u := by
      rw [curveVelocity, mfderiv_real_mpOpen_eq_deriv t hdiff,
          (hγ_open t ht).deriv_eq, (hγ_deriv t).deriv]
    rw [hvel]
    have hrt : r (γ t).1 = R₀ - t := by rw [hγ_eq t ht, hγ_r t ht]
    have hrt_pos : 0 < r (γ t).1 := by rw [hrt]; linarith [ht.2, hq]
    have hnt : Ref.n (γ t).1 = Ref.n q.1 := by
      ext i
      rw [hγ_eq t ht]
      by_cases hi : i = 0
      · simp [Ref.n, hi]
      · simp only [Ref.n, ite_eq_right hi, hγ_r t ht]
        have hpos : R₀ - t ≠ 0 := by linarith [ht.2, hq]
        fin_cases i
        · exact (hi rfl).elim
        · change (R₀ - t) * Ref.n q.1 1 / (R₀ - t) = Ref.n q.1 1; exact mul_div_cancel_left₀ _ hpos
        · change (R₀ - t) * Ref.n q.1 2 / (R₀ - t) = Ref.n q.1 2; exact mul_div_cancel_left₀ _ hpos
        · change (R₀ - t) * Ref.n q.1 3 / (R₀ - t) = Ref.n q.1 3; exact mul_div_cancel_left₀ _ hpos
        · change (R₀ - t) * Ref.n q.1 4 / (R₀ - t) = Ref.n q.1 4; exact mul_div_cancel_left₀ _ hpos
    constructor
    · change matCLM (reference a a (γ t).1) u u < 0
      rw [matCLM_apply]
      have hu_n : Ref.n (γ t).1 ⬝ᵥ u = -1 := by
        rw [hnt]
        simp only [u, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        have h0 : Ref.n q.1 ⬝ᵥ Pi.single 0 (1 : ℝ) = 0 := by
          simp [dotProduct, Pi.single_apply, Ref.n_time]
        have h1 : Ref.n q.1 ⬝ᵥ Ref.n q.1 = 1 := by
          simp only [dotProduct, Fin.sum_univ_five, Ref.n_time, zero_mul, zero_add]
          linarith [Ref.unit hq, sq (Ref.n q.1 1), sq (Ref.n q.1 2), sq (Ref.n q.1 3), sq (Ref.n q.1 4)]
        rw [h0, h1]; ring
      have hu_dv : Ref.dv (γ t).1 ⬝ᵥ u = ε := by
        rw [Ref.dv_apply, hu_n]; simp [u, Ref.n_time]
      have hu_dn : ∀ k : Fin 5, k ≠ 0 → Ref.dn (γ t).1 k ⬝ᵥ u = 0 := fun k hk => by
        rw [Ref.dn_apply, hu_n, hnt]; simp [u, hk]
      have hu_spin : Ref.spin a a (γ t).1 ⬝ᵥ u = 0 := by
        rw [Ref.spin_apply, hu_dn 1 (by decide), hu_dn 2 (by decide),
          hu_dn 3 (by decide), hu_dn 4 (by decide)]; ring
      rw [Ref.evaluate, hu_n, hu_dv, hu_spin,
        hu_dn 1 (by decide), hu_dn 2 (by decide), hu_dn 3 (by decide), hu_dn 4 (by decide)]
      have hω_ge : r q.1 ^ 2 ≤ Ref.omega a a (γ t).1 := by
        rw [omega_equal a hrt_pos, hrt]
        have : r q.1 ≤ R₀ - t := by linarith [ht.2]
        nlinarith [sq_nonneg a]
      have hfrac_le : Ref.mass a a / Ref.omega a a (γ t).1 ≤ m / r q.1 ^ 2 :=
        div_le_div_of_nonneg_left hm.le (by positivity) hω_ge
      have hε_bound : (Ref.mass a a / Ref.omega a a (γ t).1) * ε < 1 := by
        calc (Ref.mass a a / Ref.omega a a (γ t).1) * ε
            ≤ (m / r q.1 ^ 2) * ε := mul_le_mul_of_nonneg_right hfrac_le hε_pos.le
          _ = (m / r q.1 ^ 2) / (1 + m / r q.1 ^ 2) := by simp [ε, div_eq_mul_inv]
          _ < 1 := by rw [div_lt_one (by positivity)]; linarith
      nlinarith
    · change matCLM (reference a a (γ t).1) (mpTimeVec a (γ t).1) u < 0
      rw [matCLM_apply, form_mpTimeVec a hrt_pos]
      simp [u, Ref.n_time]
      linarith

/-- Horizon barrier: at `r(x) = 1`, every future-timelike vector points strictly inward
(`n(x) ⬝ᵥ u < 0`). -/
private lemma horizon_timelike_inward (a : ℝ) {x : Coord5} (hr1 : r x = 1) {u : Coord5}
    (htim : form (reference a a x) u u < 0)
    (hfut : form (reference a a x) (mpTimeVec a x) u < 0) :
    Ref.n x ⬝ᵥ u < 0 := by
  have hx : 0 < r x := by rw [hr1]; norm_num
  have hu0 : 0 < u 0 := by rw [form_mpTimeVec a hx] at hfut; linarith
  let Ω : ℝ := a / (1 + a ^ 2)
  let W : Coord5 := ![1, -(Ω * x 2), Ω * x 1, -(Ω * x 4), Ω * x 3]
  have h1a : 0 < 1 + a ^ 2 := by positivity
  have hW_n : Ref.n x ⬝ᵥ W = 0 := by
    simp only [dotProduct, Fin.sum_univ_five, Ref.n_time, zero_mul, zero_add]
    change Ref.n x 1 * -(Ω * x 2) + Ref.n x 2 * (Ω * x 1) +
      Ref.n x 3 * -(Ω * x 4) + Ref.n x 4 * (Ω * x 3) = 0
    rw [n_component hx 1 (by decide), n_component hx 2 (by decide),
      n_component hx 3 (by decide), n_component hx 4 (by decide)]
    ring
  have hW_dv : Ref.dv x ⬝ᵥ W = 1 := by
    rw [Ref.dv_apply, hW_n]; change 1 + 0 = 1; ring
  have hW_dn1 : Ref.dn x 1 ⬝ᵥ W = -(Ω * Ref.n x 2) := by
    rw [Ref.dn_apply, hW_n, hr1]; change (-(Ω * x 2) - Ref.n x 1 * 0) / 1 = -(Ω * Ref.n x 2)
    rw [n_component hx 2 (by decide), hr1]; ring
  have hW_dn2 : Ref.dn x 2 ⬝ᵥ W = Ω * Ref.n x 1 := by
    rw [Ref.dn_apply, hW_n, hr1]; change (Ω * x 1 - Ref.n x 2 * 0) / 1 = Ω * Ref.n x 1
    rw [n_component hx 1 (by decide), hr1]; ring
  have hW_dn3 : Ref.dn x 3 ⬝ᵥ W = -(Ω * Ref.n x 4) := by
    rw [Ref.dn_apply, hW_n, hr1]; change (-(Ω * x 4) - Ref.n x 3 * 0) / 1 = -(Ω * Ref.n x 4)
    rw [n_component hx 4 (by decide), hr1]; ring
  have hW_dn4 : Ref.dn x 4 ⬝ᵥ W = Ω * Ref.n x 3 := by
    rw [Ref.dn_apply, hW_n, hr1]; change (Ω * x 3 - Ref.n x 4 * 0) / 1 = Ω * Ref.n x 3
    rw [n_component hx 3 (by decide), hr1]; ring
  have hW_spin : Ref.spin a a x ⬝ᵥ W = a * Ω := by
    rw [Ref.spin_apply, hW_dn1, hW_dn2, hW_dn3, hW_dn4]
    linear_combination a * Ω * (Ref.unit hx)
  have hW_dual : ∀ w : Coord5, form (reference a a x) W w = (1 / (1 + a ^ 2)) * (Ref.n x ⬝ᵥ w) := by
    intro w
    rw [Ref.evaluate, omega_equal a hx, hr1, hW_n, hW_dv, hW_spin, hW_dn1, hW_dn2, hW_dn3, hW_dn4,
      Ref.spin_apply]
    unfold Ref.mass
    dsimp only [Ω]
    field_simp [h1a.ne']
    ring
  have hW_null : form (reference a a x) W W = 0 := by
    rw [hW_dual W, hW_n, mul_zero]
  have hW0 : W 0 = 1 := rfl
  let lam : ℝ := -(u 0)
  have hlam_neg : lam < 0 := by linarith
  let v : Coord5 := u + lam • W
  have hv0 : v 0 = 0 := by simp [v, hW0, lam]
  have hv_ne : v ≠ 0 := by
    intro h0
    have huW : u = (-lam) • W := by
      ext i
      have hi := congrFun h0 i
      simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linarith
    have hgu : form (reference a a x) u u = 0 := by
      rw [huW, Ref.form_dot, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, ← Ref.form_dot, hW_null]
      ring
    linarith
  have hv_pos : 0 < form (reference a a x) v v := Ref.spatial a a hx v hv0 hv_ne
  have hsym := Ref.symmetric a a x
  have hW_sym : form (reference a a x) W u = form (reference a a x) u W := by
    simp only [Ref.form_dot]
    rw [← Matrix.vecMul_transpose, hsym, Matrix.dotProduct_mulVec, dotProduct_comm]
  have hexp : form (reference a a x) v v =
      form (reference a a x) u u + 2 * lam * form (reference a a x) W u := by
    simp only [v, Ref.form_dot, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have h1 : W ⬝ᵥ (reference a a x) *ᵥ u = u ⬝ᵥ (reference a a x) *ᵥ W := by
      simpa [Ref.form_dot] using hW_sym
    have h2 : W ⬝ᵥ (reference a a x) *ᵥ W = 0 := by simpa [Ref.form_dot] using hW_null
    rw [h1, h2]; ring
  have hguW : form (reference a a x) W u < 0 := by nlinarith
  rw [hW_dual u] at hguW
  have hinv_pos : 0 < 1 / (1 + a ^ 2) := by positivity
  nlinarith

/-- No future-directed timelike curve can escape from `{r ≤ 1}` to `{r > 1}`. -/
private lemma chronological_trapped (a : ℝ) {p q : mpOpen}
    (h : (mpTimeOrient a).Chronological p q) (hp : r p.1 ≤ 1) : r q.1 ≤ 1 := by
  have hstep : ∀ {x y : mpOpen}, (mpTimeOrient a).TimelikePiece x y → r x.1 ≤ 1 → r y.1 ≤ 1 := by
    rintro x y ⟨c, hc⟩ hx1
    by_contra hgt
    have hgt' : 1 < r y.1 := lt_of_not_ge hgt
    let S : Set ℝ := {t ∈ Icc c.start c.finish | r (c.curve t).1 ≤ 1}
    have hS_ne : S.Nonempty := ⟨c.start, left_mem_Icc.mpr c.ordered.le, by rw [c.start_eq]; exact hx1⟩
    have hS_bdd : BddAbove S := ⟨c.finish, fun t ht => ht.1.2⟩
    let t₀ : ℝ := sSup S
    have hcont_r : ContinuousOn (fun t => r (c.curve t).1) (Icc c.start c.finish) :=
      (Ref.continuous_r.comp continuous_subtype_val).comp_continuousOn hc.1.continuousOn
    have hS_closed : IsClosed S :=
      hcont_r.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₀_lt : t₀ < c.finish := lt_of_le_of_ne ht₀_mem.1.2 (fun h => by
      have := ht₀_mem.2; rw [h, c.finish_eq] at this; linarith)
    have ht₀_r1 : r (c.curve t₀).1 = 1 := by
      rcases ht₀_mem.2.lt_or_eq with hlt | heq
      · exfalso
        have hnhds : ∀ᶠ t in 𝓝[Icc c.start c.finish] t₀, r (c.curve t).1 < 1 :=
          (hcont_r t₀ ht₀_mem.1).eventually (Iio_mem_nhds hlt)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
        obtain ⟨δ, hδ, hball⟩ := hnhds
        let t₁ := min c.finish (t₀ + δ / 2)
        have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt (by linarith)
        have ht₁_Icc : t₁ ∈ Icc c.start c.finish := ⟨ht₀_mem.1.1.trans ht₁_gt.le, min_le_left _ _⟩
        have ht₁_ball : dist t₁ t₀ < δ := by
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          have : t₁ ≤ t₀ + δ / 2 := min_le_right _ _
          linarith
        have ht₁_S : t₁ ∈ S := ⟨ht₁_Icc, (hball ht₁_ball ht₁_Icc).le⟩
        have := le_csSup hS_bdd ht₁_S
        linarith
      · exact heq
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) c.curve t₀ :=
      (c.smooth t₀ ht₀_mem.1).mdifferentiableAt (by simp)
    have hval_diff : DifferentiableAt ℝ (fun s => (c.curve s).1) t₀ :=
      (((contMDiff_subtype_val (U := mpOpen) (n := ∞)).mdifferentiable (by simp) (c.curve t₀)).comp
        t₀ hmd).differentiableAt
    have hvel : curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve t₀ = deriv (fun s => (c.curve s).1) t₀ :=
      mfderiv_real_mpOpen_eq_deriv t₀ hval_diff
    have hr_deriv : HasDerivAt (fun s => r (c.curve s).1)
        (Ref.n (c.curve t₀).1 ⬝ᵥ curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve t₀) t₀ := by
      have hr_pos : 0 < r (c.curve t₀).1 := by rw [ht₀_r1]; norm_num
      have hfr : HasFDerivAt r (LinearMap.toContinuousLinearMap
          { toFun := fun v : Coord5 => Ref.n (c.curve t₀).1 ⬝ᵥ v
            map_add' := fun v w => dotProduct_add _ _ _
            map_smul' := fun (s : ℝ) (v : Coord5) => by simp [dotProduct_smul] }) (c.curve t₀).1 := by
        have hdiff_r : DifferentiableAt ℝ r (c.curve t₀).1 :=
          (Ref.smooth_r.contDiffAt (Ref.open_domain.mem_nhds hr_pos)).differentiableAt (by simp)
        convert hdiff_r.hasFDerivAt using 1
        apply ContinuousLinearMap.ext; intro v
        have hv : v = ∑ k : Fin 5, v k • Pi.single k (1 : ℝ) := by
          simpa [stdBasis5, stdBasis5_apply, Pi.basisFun_repr] using (stdBasis5.sum_repr v).symm
        conv_rhs => rw [hv]
        rw [map_sum]
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          map_smul, smul_eq_mul, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hD := Ref.D_r hr_pos k
        unfold D Coordinate.partialAlong e at hD
        rw [hD]; ring
      rw [hvel]
      exact hfr.comp_hasDerivAt t₀ hval_diff.hasDerivAt
    have hneg : Ref.n (c.curve t₀).1 ⬝ᵥ curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve t₀ < 0 := by
      let v0 : Coord5 := curveVelocity (I := 𝓘(ℝ, Coord5)) c.curve t₀
      have ht1 : form (reference a a (c.curve t₀).1) v0 v0 < 0 := by
        have h1 := (hc.2 t₀ ht₀_mem.1).1
        change matCLM (reference a a (c.curve t₀).1) v0 v0 < 0 at h1
        rwa [matCLM_apply] at h1
      have ht2 : form (reference a a (c.curve t₀).1) (mpTimeVec a (c.curve t₀).1) v0 < 0 := by
        have h2 := (hc.2 t₀ ht₀_mem.1).2
        change matCLM (reference a a (c.curve t₀).1) (mpTimeVec a (c.curve t₀).1) v0 < 0 at h2
        rwa [matCLM_apply] at h2
      exact horizon_timelike_inward a ht₀_r1 ht1 ht2
    have hslope := hasDerivAt_iff_tendsto_slope.mp hr_deriv
    have hlt_slope : ∀ᶠ t in 𝓝[≠] t₀, slope (fun s => r (c.curve s).1) t₀ t < 0 :=
      hslope.eventually (Iio_mem_nhds hneg)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlt_slope
    obtain ⟨δ, hδ, hball⟩ := hlt_slope
    let t₁ := min c.finish (t₀ + δ / 2)
    have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt (by linarith)
    have ht₁_Icc : t₁ ∈ Icc c.start c.finish := ⟨ht₀_mem.1.1.trans ht₁_gt.le, min_le_left _ _⟩
    have ht₁_ball : dist t₁ t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have : t₁ ≤ t₀ + δ / 2 := min_le_right _ _
      linarith
    have hsl : slope (fun s => r (c.curve s).1) t₀ t₁ < 0 := hball ht₁_ball ht₁_gt.ne'
    rw [slope_def_field] at hsl
    have hr_lt1 : r (c.curve t₁).1 < 1 := by
      have : r (c.curve t₁).1 - r (c.curve t₀).1 < 0 :=
        (div_neg_iff.mp hsl).resolve_left (by intro h; linarith [h.2]) |>.1
      linarith
    have := le_csSup hS_bdd ⟨ht₁_Icc, hr_lt1.le⟩
    linarith
  induction h with
  | single hs => exact hstep hs hp
  | tail _ hs ih => exact hstep hs ih

/-- Pure real algebraic inequality certifying that the outgoing corotating curve is strictly
timelike on `r₀ ≤ R ≤ 3`. -/
private lemma mp_outgoing_neg {a r₀ R δ : ℝ} (ha : a = 0 ∨ a = 1)
    (hr₀ : 1 < r₀) (hR_ge : r₀ ≤ R) (hR_le : R ≤ 3)
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1) (hδ_bd : δ ≤ (r₀ ^ 2 - 1) ^ 2 / 20000) :
    -(R ^ 2 * (R ^ 2 - 1) * (R ^ 2 - a ^ 4)) / (R ^ 2 + a ^ 2) ^ 3 +
      δ * (2 * R ^ 2 * (1 + a ^ 2) ^ 2 / (R ^ 2 + a ^ 2) ^ 2 -
        2 * a ^ 2 / (R ^ 2 + a ^ 2)) +
      δ ^ 2 * (1 + (1 + a ^ 2) ^ 2 / (R ^ 2 + a ^ 2)) < 0 := by
  have hRa_pos : 0 < R ^ 2 + a ^ 2 := by nlinarith
  have hRa_le10 : R ^ 2 + a ^ 2 ≤ 10 := by rcases ha with rfl | rfl <;> nlinarith
  have hRa_ge1 : 1 ≤ R ^ 2 + a ^ 2 := by nlinarith
  have hpos_r : 0 < r₀ ^ 2 - 1 := by nlinarith
  have hr₀_pos2 : 0 < (r₀ ^ 2 - 1) ^ 2 := sq_pos_of_pos hpos_r
  have hmain : (r₀ ^ 2 - 1) ^ 2 / 1000 ≤ R ^ 2 * (R ^ 2 - 1) * (R ^ 2 - a ^ 4) / (R ^ 2 + a ^ 2) ^ 3 := by
    have hnum : (r₀ ^ 2 - 1) ^ 2 ≤ R ^ 2 * (R ^ 2 - 1) * (R ^ 2 - a ^ 4) := by
      have h1 : r₀ ^ 2 - 1 ≤ R ^ 2 - 1 := by nlinarith
      have h2 : r₀ ^ 2 - 1 ≤ R ^ 2 - a ^ 4 := by rcases ha with rfl | rfl <;> nlinarith
      have h3 : (r₀ ^ 2 - 1) ^ 2 ≤ (R ^ 2 - 1) * (R ^ 2 - a ^ 4) := by nlinarith [h1, h2, hpos_r]
      have h4 : 1 ≤ R ^ 2 := by nlinarith
      nlinarith
    have hden : (R ^ 2 + a ^ 2) ^ 3 ≤ 1000 := by
      calc (R ^ 2 + a ^ 2) ^ 3 ≤ 10 ^ 3 := pow_le_pow_left₀ hRa_pos.le hRa_le10 3
        _ = 1000 := by norm_num
    have hpos1 : (0 : ℝ) < (R ^ 2 + a ^ 2) ^ 3 := pow_pos hRa_pos 3
    rw [div_le_div_iff₀ (by norm_num) hpos1]
    nlinarith
  have hc1 : 2 * R ^ 2 * (1 + a ^ 2) ^ 2 / (R ^ 2 + a ^ 2) ^ 2 -
      2 * a ^ 2 / (R ^ 2 + a ^ 2) ≤ 10 := by
    have h1 : 2 * R ^ 2 * (1 + a ^ 2) ^ 2 / (R ^ 2 + a ^ 2) ^ 2 ≤ 10 := by
      rw [div_le_iff₀ (pow_pos hRa_pos 2)]
      rcases ha with rfl | rfl <;> nlinarith
    have h2 : 0 ≤ 2 * a ^ 2 / (R ^ 2 + a ^ 2) := by positivity
    linarith
  have hc2 : 1 + (1 + a ^ 2) ^ 2 / (R ^ 2 + a ^ 2) ≤ 5 := by
    have h1 : (1 + a ^ 2) ^ 2 / (R ^ 2 + a ^ 2) ≤ 4 := by
      rw [div_le_iff₀ hRa_pos]
      rcases ha with rfl | rfl <;> nlinarith
    linarith
  have hδ_sq : δ ^ 2 ≤ δ := by nlinarith
  have hneg_main : -(R ^ 2 * (R ^ 2 - 1) * (R ^ 2 - a ^ 4)) / (R ^ 2 + a ^ 2) ^ 3 ≤
      -((r₀ ^ 2 - 1) ^ 2 / 1000) := by
    rw [neg_div]; linarith
  have ht1 : δ * (2 * R ^ 2 * (1 + a ^ 2) ^ 2 / (R ^ 2 + a ^ 2) ^ 2 -
      2 * a ^ 2 / (R ^ 2 + a ^ 2)) ≤ 10 * δ := by nlinarith
  have ht2 : δ ^ 2 * (1 + (1 + a ^ 2) ^ 2 / (R ^ 2 + a ^ 2)) ≤ 5 * δ := by nlinarith
  linarith

/-- Every point `p` with `1 < r(p)` lies in the chronological past of `ℳ_ext = {r > 2}`,
via an explicit corotating outgoing future-timelike curve. -/
theorem mpChronologicalPast_endRegion (a : ℝ) (ha : a = 0 ∨ a = 1) :
    (mpTimeOrient a).chronologicalPast (mpEndChart '' endDomain 2) = {p : mpOpen | 1 < r p.1} := by
  ext p
  constructor
  · rintro ⟨q, hq_mem, hpq⟩
    rw [mpEndRegion_eq] at hq_mem
    by_contra hle
    have hle' : r p.1 ≤ 1 := le_of_not_gt hle
    have := chronological_trapped a hpq hle'
    linarith [show 2 < r q.1 from hq_mem]
  · intro hp_gt1
    change 1 < r p.1 at hp_gt1
    by_cases hp_gt2 : 2 < r p.1
    · let γ : ℝ → mpOpen := fun t => mpStationFlow t p
      have hγ_smooth : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γ t := by
        intro t _
        refine contMDiffAt_mpOpen_of_val ?_
        have hcd : ContDiff ℝ ∞ (fun s : ℝ => timeShift5 s p.1) := by
          unfold timeShift5; fun_prop
        exact hcd.contDiffAt
      refine ⟨γ 1, ?_, Relation.TransGen.single ⟨{
        start := 0
        finish := 1
        ordered := zero_lt_one
        curve := γ
        start_eq := by apply Subtype.ext; simp [γ, mpStationFlow, timeShift5]
        finish_eq := rfl
        smooth := hγ_smooth
      }, ?_, ?_⟩⟩
      · rw [mpEndRegion_eq]; change 2 < r (timeShift5 1 p.1); rwa [r_timeShift5]
      · intro t ht; exact (hγ_smooth t ht).contMDiffWithinAt
      · intro t _
        have hderiv : HasDerivAt (fun s => (γ s).1) (Pi.single 0 1) t := by
          change HasDerivAt (fun s => p.1 + s • Pi.single 0 1) (Pi.single 0 1) t
          simpa using ((hasDerivAt_id t).smul_const (Pi.single (0 : Fin 5) (1 : ℝ))).const_add p.1
        have hvel : curveVelocity (I := 𝓘(ℝ, Coord5)) γ t = Pi.single 0 1 := by
          rw [curveVelocity, mfderiv_real_mpOpen_eq_deriv t hderiv.differentiableAt, hderiv.deriv]
        rw [hvel]
        have hrt : r (γ t).1 = r p.1 := r_timeShift5 t p.1
        have hrt_pos : 0 < r (γ t).1 := by rw [hrt]; linarith
        constructor
        · change matCLM (reference a a (γ t).1) (Pi.single 0 1) (Pi.single 0 1) < 0
          rw [matCLM_apply]
          have h00 : form (reference a a (γ t).1) (Pi.single 0 1) (Pi.single 0 1) =
              Ref.mass a a / Ref.omega a a (γ t).1 - 1 := by
            rw [Ref.evaluate]
            have h1 : Ref.n (γ t).1 ⬝ᵥ Pi.single 0 1 = 0 := by
              simp [dotProduct, Pi.single_apply, Ref.n_time]
            have h2 : Ref.dv (γ t).1 ⬝ᵥ Pi.single 0 1 = 1 := by
              rw [Ref.dv_apply, h1]; simp
            have h3 : ∀ k : Fin 5, k ≠ 0 → Ref.dn (γ t).1 k ⬝ᵥ Pi.single 0 1 = 0 := fun k hk => by
              rw [Ref.dn_apply, h1]; simp [hk]
            have h4 : Ref.spin a a (γ t).1 ⬝ᵥ Pi.single 0 1 = 0 := by
              rw [Ref.spin_apply, h3 1 (by decide), h3 2 (by decide), h3 3 (by decide), h3 4 (by decide)]; ring
            rw [h1, h2, h4, h3 1 (by decide), h3 2 (by decide), h3 3 (by decide), h3 4 (by decide)]; ring
          rw [h00, omega_equal a hrt_pos, hrt]
          unfold Ref.mass
          rcases ha with rfl | rfl
          · rw [sub_neg, div_lt_one (by positivity)]; nlinarith
          · rw [sub_neg, div_lt_one (by positivity)]; nlinarith
        · change matCLM (reference a a (γ t).1) (mpTimeVec a (γ t).1) (Pi.single 0 1) < 0
          rw [matCLM_apply, form_mpTimeVec a hrt_pos]; simp
    · have hp_le2 : r p.1 ≤ 2 := le_of_not_gt hp_gt2
      let r₀ : ℝ := r p.1
      have hr₀_pos : 0 < r₀ := by linarith
      let δ : ℝ := min 1 ((r₀ ^ 2 - 1) ^ 2 / 20000)
      have hδ_pos : 0 < δ := by
        have hpos_r : 0 < r₀ ^ 2 - 1 := by nlinarith
        exact lt_min zero_lt_one (by positivity)
      have hδ_le1 : δ ≤ 1 := min_le_left _ _
      have hδ_bd : δ ≤ (r₀ ^ 2 - 1) ^ 2 / 20000 := min_le_right _ _
      let T_end : ℝ := (3 - r₀) / δ
      have hT_pos : 0 < T_end := div_pos (by linarith) hδ_pos
      let rad : ℝ → ℝ := fun t => r₀ + δ * t
      let θ : ℝ → ℝ := fun t =>
        if a = 0 then 0 else (1 / δ) * (Real.arctan (rad t) - Real.arctan r₀)
      have hθ_deriv : ∀ t : ℝ, HasDerivAt θ (a / (rad t ^ 2 + a ^ 2)) t := by
        intro t
        rcases ha with rfl | rfl
        · simp [θ]; exact hasDerivAt_const t 0
        · simp only [θ, one_ne_zero, ↓reduceIte]
          have hrad : HasDerivAt rad δ t := by
            simpa [rad, mul_one] using (hasDerivAt_const t r₀).fun_add ((hasDerivAt_id t).const_mul δ)
          have harctan : HasDerivAt (fun s => Real.arctan (rad s)) (1 / (1 + rad t ^ 2) * δ) t :=
            (Real.hasDerivAt_arctan (rad t)).comp t hrad
          have hsub := harctan.sub_const (Real.arctan r₀)
          have hmul := hsub.const_mul (1 / δ)
          convert hmul using 1
          field_simp [hδ_pos.ne']
          ring
      let γ_val : ℝ → Coord5 := fun t =>
        ![p.1 0 + t,
          rad t * (Real.cos (θ t) * Ref.n p.1 1 - Real.sin (θ t) * Ref.n p.1 2),
          rad t * (Real.sin (θ t) * Ref.n p.1 1 + Real.cos (θ t) * Ref.n p.1 2),
          rad t * (Real.cos (θ t) * Ref.n p.1 3 - Real.sin (θ t) * Ref.n p.1 4),
          rad t * (Real.sin (θ t) * Ref.n p.1 3 + Real.cos (θ t) * Ref.n p.1 4)]
      have hγ_r : ∀ t ∈ Icc (0 : ℝ) T_end, r (γ_val t) = rad t := by
        intro t ht
        have hrad_nn : 0 ≤ rad t := by dsimp [rad]; nlinarith [ht.1]
        unfold r
        have hsum : ∑ j : Fin 4, (γ_val t j.succ) ^ 2 = rad t ^ 2 := by
          simp only [Fin.sum_univ_four]
          change (rad t * (Real.cos (θ t) * Ref.n p.1 1 - Real.sin (θ t) * Ref.n p.1 2)) ^ 2 +
            (rad t * (Real.sin (θ t) * Ref.n p.1 1 + Real.cos (θ t) * Ref.n p.1 2)) ^ 2 +
            (rad t * (Real.cos (θ t) * Ref.n p.1 3 - Real.sin (θ t) * Ref.n p.1 4)) ^ 2 +
            (rad t * (Real.sin (θ t) * Ref.n p.1 3 + Real.cos (θ t) * Ref.n p.1 4)) ^ 2 = rad t ^ 2
          have htrig := Real.sin_sq_add_cos_sq (θ t)
          have hu := Ref.unit hr₀_pos
          linear_combination rad t ^ 2 * (Ref.n p.1 1 ^ 2 + Ref.n p.1 2 ^ 2 +
            Ref.n p.1 3 ^ 2 + Ref.n p.1 4 ^ 2) * htrig + rad t ^ 2 * hu
        rw [hsum, Real.sqrt_sq hrad_nn]
      have hγ_pos : ∀ t ∈ Icc (0 : ℝ) T_end, 0 < spatialRadius (γ_val t) := fun t ht => by
        rw [spatialRadius_eq_r, hγ_r t ht]; dsimp [rad]; nlinarith [ht.1]
      let γ : ℝ → mpOpen := fun t =>
        if h : 0 < spatialRadius (γ_val t) then ⟨γ_val t, h⟩ else mpBasepoint
      have hγ_eq : ∀ t ∈ Icc (0 : ℝ) T_end, (γ t).1 = γ_val t := fun t ht => by
        simp [γ, hγ_pos t ht]
      have hγ_0 : γ 0 = p := by
        apply Subtype.ext
        rw [hγ_eq 0 ⟨le_rfl, hT_pos.le⟩]
        have hθ0 : θ 0 = 0 := by rcases ha with rfl | rfl <;> simp [θ, rad]
        ext i
        fin_cases i
        · simp [γ_val]
        · simp [γ_val, hθ0, rad, r₀, (n_component hr₀_pos 1 (by decide)).symm]
        · simp [γ_val, hθ0, rad, r₀, (n_component hr₀_pos 2 (by decide)).symm]
        · simp [γ_val, hθ0, rad, r₀, (n_component hr₀_pos 3 (by decide)).symm]
        · simp [γ_val, hθ0, rad, r₀, (n_component hr₀_pos 4 (by decide)).symm]
      have hγ_end : γ T_end ∈ mpEndChart '' endDomain 2 := by
        rw [mpEndRegion_eq]
        change 2 < r (γ T_end).1
        rw [hγ_eq T_end ⟨hT_pos.le, le_rfl⟩, hγ_r T_end ⟨hT_pos.le, le_rfl⟩]
        have : rad T_end = 3 := by dsimp [rad, T_end]; field_simp [hδ_pos.ne']; ring
        linarith
      have hθ_smooth : ContDiff ℝ ∞ θ := by
        rcases ha with rfl | rfl
        · simp [θ]; exact contDiff_const
        · simp only [θ, one_ne_zero, ↓reduceIte]
          have hrad_sm : ContDiff ℝ ∞ rad := by unfold rad; fun_prop
          exact contDiff_const.mul ((Real.contDiff_arctan.comp hrad_sm).sub contDiff_const)
      have hγ_val_smooth : ContDiff ℝ ∞ γ_val := by
        have hrad_sm : ContDiff ℝ ∞ rad := by unfold rad; fun_prop
        rw [contDiff_pi]; intro i
        fin_cases i
        · dsimp [γ_val]; fun_prop
        · exact hrad_sm.mul (((Real.contDiff_cos.comp hθ_smooth).mul contDiff_const).sub
            ((Real.contDiff_sin.comp hθ_smooth).mul contDiff_const))
        · exact hrad_sm.mul (((Real.contDiff_sin.comp hθ_smooth).mul contDiff_const).add
            ((Real.contDiff_cos.comp hθ_smooth).mul contDiff_const))
        · exact hrad_sm.mul (((Real.contDiff_cos.comp hθ_smooth).mul contDiff_const).sub
            ((Real.contDiff_sin.comp hθ_smooth).mul contDiff_const))
        · exact hrad_sm.mul (((Real.contDiff_sin.comp hθ_smooth).mul contDiff_const).add
            ((Real.contDiff_cos.comp hθ_smooth).mul contDiff_const))
      have hγ_open : ∀ t ∈ Icc (0 : ℝ) T_end, (fun s => (γ s).1) =ᶠ[𝓝 t] γ_val := by
        intro t ht
        have hopen_pre : IsOpen {s : ℝ | 0 < spatialRadius (γ_val s)} := by
          have hset : {s : ℝ | 0 < spatialRadius (γ_val s)} = γ_val ⁻¹' {x | 0 < r x} := by
            ext s; simp [spatialRadius_eq_r]
          rw [hset]
          exact Ref.open_domain.preimage hγ_val_smooth.continuous
        filter_upwards [hopen_pre.mem_nhds (hγ_pos t ht)] with s hs
        simp [γ, hs]
      have hγ_smooth : ∀ t ∈ Icc (0 : ℝ) T_end, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γ t := by
        intro t ht
        exact contMDiffAt_mpOpen_of_val (hγ_val_smooth.contDiffAt.congr_of_eventuallyEq (hγ_open t ht))
      refine ⟨γ T_end, hγ_end, Relation.TransGen.single ⟨{
        start := 0
        finish := T_end
        ordered := hT_pos
        curve := γ
        start_eq := hγ_0
        finish_eq := rfl
        smooth := hγ_smooth
      }, ?_, ?_⟩⟩
      · intro t ht; exact (hγ_smooth t ht).contMDiffWithinAt
      · intro t ht
        let R := rad t
        have hR_ge : r₀ ≤ R := by dsimp [R, rad]; nlinarith [ht.1]
        have hR_le : R ≤ 3 := by
          dsimp [R, rad]
          have : δ * t ≤ δ * T_end := mul_le_mul_of_nonneg_left ht.2 hδ_pos.le
          have hT : δ * T_end = 3 - r₀ := mul_div_cancel₀ _ hδ_pos.ne'
          linarith
        have hR_pos : 0 < R := by linarith
        have hrt : r (γ t).1 = R := by rw [hγ_eq t ht, hγ_r t ht]
        let n1 := Real.cos (θ t) * Ref.n p.1 1 - Real.sin (θ t) * Ref.n p.1 2
        let n2 := Real.sin (θ t) * Ref.n p.1 1 + Real.cos (θ t) * Ref.n p.1 2
        let n3 := Real.cos (θ t) * Ref.n p.1 3 - Real.sin (θ t) * Ref.n p.1 4
        let n4 := Real.sin (θ t) * Ref.n p.1 3 + Real.cos (θ t) * Ref.n p.1 4
        let Ωt : ℝ := a / (R ^ 2 + a ^ 2)
        let u : Coord5 := ![1, δ * n1 - R * Ωt * n2, δ * n2 + R * Ωt * n1,
          δ * n3 - R * Ωt * n4, δ * n4 + R * Ωt * n3]
        have hγ_deriv : HasDerivAt γ_val u t := by
          have hrad_d : HasDerivAt rad δ t := by
            simpa [rad, mul_one] using (hasDerivAt_const t r₀).fun_add ((hasDerivAt_id t).const_mul δ)
          have hθ_d : HasDerivAt θ Ωt t := hθ_deriv t
          have hcos_d : HasDerivAt (fun s => Real.cos (θ s)) (-Real.sin (θ t) * Ωt) t :=
            (Real.hasDerivAt_cos (θ t)).comp t hθ_d
          have hsin_d : HasDerivAt (fun s => Real.sin (θ s)) (Real.cos (θ t) * Ωt) t :=
            (Real.hasDerivAt_sin (θ t)).comp t hθ_d
          rw [hasDerivAt_pi]; intro i
          fin_cases i
          · simpa [γ_val, u] using (hasDerivAt_id t).const_add (p.1 0)
          · have h1 := hrad_d.fun_mul ((hcos_d.mul_const (Ref.n p.1 1)).fun_sub (hsin_d.mul_const (Ref.n p.1 2)))
            exact h1.congr_deriv (by change _ = δ * n1 - R * Ωt * n2; dsimp [R, n1, n2]; ring)
          · have h2 := hrad_d.fun_mul ((hsin_d.mul_const (Ref.n p.1 1)).fun_add (hcos_d.mul_const (Ref.n p.1 2)))
            exact h2.congr_deriv (by change _ = δ * n2 + R * Ωt * n1; dsimp [R, n1, n2]; ring)
          · have h3 := hrad_d.fun_mul ((hcos_d.mul_const (Ref.n p.1 3)).fun_sub (hsin_d.mul_const (Ref.n p.1 4)))
            exact h3.congr_deriv (by change _ = δ * n3 - R * Ωt * n4; dsimp [R, n3, n4]; ring)
          · have h4 := hrad_d.fun_mul ((hsin_d.mul_const (Ref.n p.1 3)).fun_add (hcos_d.mul_const (Ref.n p.1 4)))
            exact h4.congr_deriv (by change _ = δ * n4 + R * Ωt * n3; dsimp [R, n3, n4]; ring)
        have hdiff : DifferentiableAt ℝ (fun s => (γ s).1) t :=
          hγ_deriv.differentiableAt.congr_of_eventuallyEq (hγ_open t ht)
        have hvel : curveVelocity (I := 𝓘(ℝ, Coord5)) γ t = u := by
          rw [curveVelocity, mfderiv_real_mpOpen_eq_deriv t hdiff,
              (hγ_open t ht).deriv_eq, hγ_deriv.deriv]
        rw [hvel]
        have hn_eval : Ref.n (γ t).1 0 = 0 ∧ Ref.n (γ t).1 1 = n1 ∧ Ref.n (γ t).1 2 = n2 ∧
            Ref.n (γ t).1 3 = n3 ∧ Ref.n (γ t).1 4 = n4 := by
          refine ⟨Ref.n_time _, ?_, ?_, ?_, ?_⟩
          · rw [hγ_eq t ht]; simp only [Ref.n, show (1 : Fin 5) ≠ 0 by decide, ↓reduceIte, hγ_r t ht]
            change R * n1 / R = n1; exact mul_div_cancel_left₀ _ hR_pos.ne'
          · rw [hγ_eq t ht]; simp only [Ref.n, show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte, hγ_r t ht]
            change R * n2 / R = n2; exact mul_div_cancel_left₀ _ hR_pos.ne'
          · rw [hγ_eq t ht]; simp only [Ref.n, show (3 : Fin 5) ≠ 0 by decide, ↓reduceIte, hγ_r t ht]
            change R * n3 / R = n3; exact mul_div_cancel_left₀ _ hR_pos.ne'
          · rw [hγ_eq t ht]; simp only [Ref.n, show (4 : Fin 5) ≠ 0 by decide, ↓reduceIte, hγ_r t ht]
            change R * n4 / R = n4; exact mul_div_cancel_left₀ _ hR_pos.ne'
        have hnsq : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 + n4 ^ 2 = 1 := by
          have := Ref.unit (by rw [hrt]; exact hR_pos)
          rwa [hn_eval.2.1, hn_eval.2.2.1, hn_eval.2.2.2.1, hn_eval.2.2.2.2] at this
        constructor
        · change matCLM (reference a a (γ t).1) u u < 0
          rw [matCLM_apply]
          have hu_n : Ref.n (γ t).1 ⬝ᵥ u = δ := by
            simp only [dotProduct, Fin.sum_univ_five, hn_eval.1, hn_eval.2.1, hn_eval.2.2.1,
              hn_eval.2.2.2.1, hn_eval.2.2.2.2, u, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, zero_mul, zero_add]
            linear_combination δ * hnsq
          have hu_dv : Ref.dv (γ t).1 ⬝ᵥ u = 1 + δ := by
            rw [Ref.dv_apply, hu_n]; simp [u]
          have hu_dn1 : Ref.dn (γ t).1 1 ⬝ᵥ u = -Ωt * n2 := by
            rw [Ref.dn_apply, hu_n, hrt, hn_eval.2.1]; simp [u]; field_simp [hR_pos.ne']; ring
          have hu_dn2 : Ref.dn (γ t).1 2 ⬝ᵥ u = Ωt * n1 := by
            rw [Ref.dn_apply, hu_n, hrt, hn_eval.2.2.1]; simp [u]; field_simp [hR_pos.ne']; ring
          have hu_dn3 : Ref.dn (γ t).1 3 ⬝ᵥ u = -Ωt * n4 := by
            rw [Ref.dn_apply, hu_n, hrt, hn_eval.2.2.2.1]; simp [u]; field_simp [hR_pos.ne']; ring
          have hu_dn4 : Ref.dn (γ t).1 4 ⬝ᵥ u = Ωt * n3 := by
            rw [Ref.dn_apply, hu_n, hrt, hn_eval.2.2.2.2]; simp [u]; field_simp [hR_pos.ne']; ring
          have hu_spin : Ref.spin a a (γ t).1 ⬝ᵥ u = a * Ωt := by
            rw [Ref.spin_apply, hu_dn1, hu_dn2, hu_dn3, hu_dn4,
              hn_eval.2.1, hn_eval.2.2.1, hn_eval.2.2.2.1, hn_eval.2.2.2.2]
            linear_combination a * Ωt * hnsq
          rw [Ref.evaluate, omega_equal a (by rw [hrt]; exact hR_pos), hrt,
            hu_n, hu_dv, hu_spin, hu_dn1, hu_dn2, hu_dn3, hu_dn4]
          have hRa_pos : 0 < R ^ 2 + a ^ 2 := by positivity
          have hexact : -(1 + δ) * (1 + δ) + δ * (1 + δ - a * Ωt) + (1 + δ - a * Ωt) * δ +
              (R ^ 2 + a ^ 2) * ((-Ωt * n2) * (-Ωt * n2) + (Ωt * n1) * (Ωt * n1)) +
              (R ^ 2 + a ^ 2) * ((-Ωt * n4) * (-Ωt * n4) + (Ωt * n3) * (Ωt * n3)) +
              Ref.mass a a / (R ^ 2 + a ^ 2) * ((1 + δ - a * Ωt) * (1 + δ - a * Ωt)) =
              -(R ^ 2 * (R ^ 2 - 1) * (R ^ 2 - a ^ 4)) / (R ^ 2 + a ^ 2) ^ 3 +
              δ * (2 * R ^ 2 * (1 + a ^ 2) ^ 2 / (R ^ 2 + a ^ 2) ^ 2 -
                2 * a ^ 2 / (R ^ 2 + a ^ 2)) +
              δ ^ 2 * (1 + (1 + a ^ 2) ^ 2 / (R ^ 2 + a ^ 2)) := by
            have hnsq' : (-Ωt * n2) * (-Ωt * n2) + (Ωt * n1) * (Ωt * n1) +
                ((-Ωt * n4) * (-Ωt * n4) + (Ωt * n3) * (Ωt * n3)) = Ωt ^ 2 := by
              linear_combination Ωt ^ 2 * hnsq
            have hsplit : (R ^ 2 + a ^ 2) * ((-Ωt * n2) * (-Ωt * n2) + (Ωt * n1) * (Ωt * n1)) +
                (R ^ 2 + a ^ 2) * ((-Ωt * n4) * (-Ωt * n4) + (Ωt * n3) * (Ωt * n3)) =
                (R ^ 2 + a ^ 2) * Ωt ^ 2 := by linear_combination (R ^ 2 + a ^ 2) * hnsq'
            rw [add_assoc _ ((R ^ 2 + a ^ 2) * _) ((R ^ 2 + a ^ 2) * _), hsplit]
            unfold Ωt Ref.mass
            field_simp [hRa_pos.ne']
            ring
          rw [hexact]
          exact mp_outgoing_neg ha hp_gt1 hR_ge hR_le hδ_pos hδ_le1 hδ_bd
        · change matCLM (reference a a (γ t).1) (mpTimeVec a (γ t).1) u < 0
          rw [matCLM_apply, form_mpTimeVec a (by rw [hrt]; exact hR_pos)]
          change -(1 : ℝ) < 0; norm_num

/-- Exact future horizon `∂ℰ ∩ I⁺(ℳ_ext) = {p : mpOpen | r p.1 = 1}`. -/
theorem mpFutureHorizon_eq (a : ℝ) (ha : a = 0 ∨ a = 1) :
    frontier ((mpTimeOrient a).chronologicalPast (mpEndChart '' endDomain 2) ∩
      (mpTimeOrient a).chronologicalFuture (mpEndChart '' endDomain 2)) ∩
      (mpTimeOrient a).chronologicalFuture (mpEndChart '' endDomain 2) =
    {p : mpOpen | r p.1 = 1} := by
  rw [mpChronologicalFuture_endRegion a, mpChronologicalPast_endRegion a ha,
    Set.inter_univ, Set.inter_univ]
  have hopen : IsOpen {p : mpOpen | 1 < r p.1} :=
    isOpen_lt continuous_const (Ref.continuous_r.comp continuous_subtype_val)
  have hclos : closure {p : mpOpen | 1 < r p.1} = {p : mpOpen | 1 ≤ r p.1} := by
    apply Set.Subset.antisymm
    · refine closure_minimal (fun p hp => le_of_lt (show 1 < r p.1 from hp)) ?_
      exact isClosed_le continuous_const (Ref.continuous_r.comp continuous_subtype_val)
    · intro p hp
      rcases (show 1 ≤ r p.1 from hp).lt_or_eq with hlt | heq
      · exact subset_closure hlt
      · rw [Metric.mem_closure_iff]
        intro ε hε
        let δ : ℝ := ε / (2 * (‖p.1‖ + 1))
        have hδ_pos : 0 < δ := by positivity
        let x' : Coord5 := ![p.1 0, (1 + δ) * p.1 1, (1 + δ) * p.1 2,
          (1 + δ) * p.1 3, (1 + δ) * p.1 4]
        have hrx' : r x' = 1 + δ := by
          unfold r
          have hsum : ∑ j : Fin 4, (x' j.succ) ^ 2 = (1 + δ) ^ 2 := by
            simp only [Fin.sum_univ_four]
            change ((1 + δ) * p.1 1) ^ 2 + ((1 + δ) * p.1 2) ^ 2 +
              ((1 + δ) * p.1 3) ^ 2 + ((1 + δ) * p.1 4) ^ 2 = (1 + δ) ^ 2
            have hsq : p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 + p.1 4 ^ 2 = 1 := by
              have h1 := Ref.r_sq p.1
              have h2 : r p.1 ^ 2 = 1 := by rw [← heq]; norm_num
              linarith
            linear_combination (1 + δ) ^ 2 * hsq
          rw [hsum, Real.sqrt_sq (by linarith)]
        let q : mpOpen := ⟨x', by change 0 < spatialRadius x'; rw [spatialRadius_eq_r, hrx']; linarith⟩
        refine ⟨q, by change 1 < r x'; rw [hrx']; linarith, ?_⟩
        rw [Subtype.dist_eq, dist_eq_norm]
        have hnorm_le : ‖p.1 - x'‖ ≤ δ * ‖p.1‖ := by
          rw [pi_norm_le_iff_of_nonneg (mul_nonneg hδ_pos.le (norm_nonneg _))]
          intro i
          have hi : |p.1 i| ≤ ‖p.1‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm p.1 i
          fin_cases i
          · simp [x']; exact mul_nonneg hδ_pos.le (norm_nonneg _)
          · rw [Pi.sub_apply, Real.norm_eq_abs]
            change |p.1 1 - (1 + δ) * p.1 1| ≤ _
            have : |p.1 1 - (1 + δ) * p.1 1| = δ * |p.1 1| := by
              rw [show p.1 1 - (1 + δ) * p.1 1 = -(δ * p.1 1) by ring, abs_neg, abs_mul,
                abs_of_pos hδ_pos]
            rw [this]; exact mul_le_mul_of_nonneg_left hi hδ_pos.le
          · rw [Pi.sub_apply, Real.norm_eq_abs]
            change |p.1 2 - (1 + δ) * p.1 2| ≤ _
            have : |p.1 2 - (1 + δ) * p.1 2| = δ * |p.1 2| := by
              rw [show p.1 2 - (1 + δ) * p.1 2 = -(δ * p.1 2) by ring, abs_neg, abs_mul,
                abs_of_pos hδ_pos]
            rw [this]; exact mul_le_mul_of_nonneg_left hi hδ_pos.le
          · rw [Pi.sub_apply, Real.norm_eq_abs]
            change |p.1 3 - (1 + δ) * p.1 3| ≤ _
            have : |p.1 3 - (1 + δ) * p.1 3| = δ * |p.1 3| := by
              rw [show p.1 3 - (1 + δ) * p.1 3 = -(δ * p.1 3) by ring, abs_neg, abs_mul,
                abs_of_pos hδ_pos]
            rw [this]; exact mul_le_mul_of_nonneg_left hi hδ_pos.le
          · rw [Pi.sub_apply, Real.norm_eq_abs]
            change |p.1 4 - (1 + δ) * p.1 4| ≤ _
            have : |p.1 4 - (1 + δ) * p.1 4| = δ * |p.1 4| := by
              rw [show p.1 4 - (1 + δ) * p.1 4 = -(δ * p.1 4) by ring, abs_neg, abs_mul,
                abs_of_pos hδ_pos]
            rw [this]; exact mul_le_mul_of_nonneg_left hi hδ_pos.le
        have hlt : δ * ‖p.1‖ < ε := by
          dsimp [δ]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg p.1]
        exact lt_of_le_of_lt hnorm_le hlt
  rw [frontier, hclos, hopen.interior_eq]
  ext p
  change (1 ≤ r p.1 ∧ ¬ 1 < r p.1) ↔ r p.1 = 1
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm (not_lt.mp h2) h1, fun h => ⟨h.ge, not_lt.mpr h.le⟩⟩

end CausalDomains

/-! ## Section 7: Slice, horizon cross-section, surface gravity, and Gram signature -/

section SliceHorizonGram

/-- `U(1)²`-invariant acausal partial Cauchy slice `Σ = {x₀ = 0, r ≥ 1}`. -/
def mpSlice : Set mpOpen :=
  {p : mpOpen | p.1 0 = 0 ∧ 1 ≤ r p.1}

/-- Topological embedding of `S³` as the horizon cross-section `Σ ∩ ℋ⁺`. -/
def mpHorizonEmb (y : S3) : mpOpen :=
  ⟨![0, y.1 0, y.1 1, y.1 2, y.1 3], by
    change 0 < spatialRadius _
    have hy : ‖y.1‖ = 1 := by simp
    have hsq : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq y.1
      rw [hy, one_pow] at h1
      simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four] using h1.symm
    unfold spatialRadius
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
    rw [hsq, Real.sqrt_one]; norm_num⟩

private lemma mpHorizonEmb_r (y : S3) : r (mpHorizonEmb y).1 = 1 := by
  have hy : ‖y.1‖ = 1 := by simp
  have hsq : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq y.1
    rw [hy, one_pow] at h1
    simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four] using h1.symm
  unfold r
  simp only [Fin.sum_univ_four]
  change Real.sqrt (y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2) = 1
  rw [hsq, Real.sqrt_one]

/-- Exact norm squared of the horizon Killing generator `K_H = T + Ω(Φ₁ + Φ₂)` with
`Ω = a / (1 + a²)`: `g(K_H, K_H) = -1 + (r² + a²) Ω² + 1 / (r² + a²)`. -/
private lemma mpHorizonGenerator_norm (a : ℝ) {x : Coord5} (hx : 0 < r x) :
    let Ω : ℝ := a / (1 + a ^ 2)
    let K : Coord5 := Pi.single 0 1 + Ω • ![0, -x 2, x 1, 0, 0] + Ω • ![0, 0, 0, -x 4, x 3]
    form (reference a a x) K K = -1 + (r x ^ 2 + a ^ 2) * Ω ^ 2 + 1 / (r x ^ 2 + a ^ 2) := by
  intro Ω K
  let Kv : Coord5 := ![1, -(Ω * x 2), Ω * x 1, -(Ω * x 4), Ω * x 3]
  have hKeq : K = Kv := by
    have hsingle : (Pi.single (0 : Fin 5) (1 : ℝ) : Coord5) = ![1, 0, 0, 0, 0] := by
      ext i; fin_cases i <;> simp
    ext i
    simp only [K, hsingle, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [Kv]
  rw [hKeq]
  have hKn : Ref.n x ⬝ᵥ Kv = 0 := by
    simp only [dotProduct, Fin.sum_univ_five, Ref.n_time, zero_mul, zero_add]
    change Ref.n x 1 * -(Ω * x 2) + Ref.n x 2 * (Ω * x 1) +
      Ref.n x 3 * -(Ω * x 4) + Ref.n x 4 * (Ω * x 3) = 0
    rw [n_component hx 1 (by decide), n_component hx 2 (by decide),
      n_component hx 3 (by decide), n_component hx 4 (by decide)]
    ring
  have hKdv : Ref.dv x ⬝ᵥ Kv = 1 := by
    rw [Ref.dv_apply, hKn]; change 1 + 0 = 1; ring
  have hKdn1 : Ref.dn x 1 ⬝ᵥ Kv = -(Ω * Ref.n x 2) := by
    rw [Ref.dn_apply, hKn]
    change (-(Ω * x 2) - Ref.n x 1 * 0) / r x = -(Ω * Ref.n x 2)
    rw [n_component hx 2 (by decide)]; field_simp [hx.ne']; ring
  have hKdn2 : Ref.dn x 2 ⬝ᵥ Kv = Ω * Ref.n x 1 := by
    rw [Ref.dn_apply, hKn]
    change (Ω * x 1 - Ref.n x 2 * 0) / r x = Ω * Ref.n x 1
    rw [n_component hx 1 (by decide)]; field_simp [hx.ne']; ring
  have hKdn3 : Ref.dn x 3 ⬝ᵥ Kv = -(Ω * Ref.n x 4) := by
    rw [Ref.dn_apply, hKn]
    change (-(Ω * x 4) - Ref.n x 3 * 0) / r x = -(Ω * Ref.n x 4)
    rw [n_component hx 4 (by decide)]; field_simp [hx.ne']; ring
  have hKdn4 : Ref.dn x 4 ⬝ᵥ Kv = Ω * Ref.n x 3 := by
    rw [Ref.dn_apply, hKn]
    change (Ω * x 3 - Ref.n x 4 * 0) / r x = Ω * Ref.n x 3
    rw [n_component hx 3 (by decide)]; field_simp [hx.ne']; ring
  have hKspin : Ref.spin a a x ⬝ᵥ Kv = a * Ω := by
    rw [Ref.spin_apply, hKdn1, hKdn2, hKdn3, hKdn4]
    linear_combination a * Ω * (Ref.unit hx)
  rw [Ref.evaluate, omega_equal a hx, hKn, hKdv, hKspin, hKdn1, hKdn2, hKdn3, hKdn4]
  have h1a : 0 < 1 + a ^ 2 := by positivity
  have hRa : 0 < r x ^ 2 + a ^ 2 := by positivity
  have hsum : (-(Ω * Ref.n x 2)) * (-(Ω * Ref.n x 2)) + (Ω * Ref.n x 1) * (Ω * Ref.n x 1) +
      ((-(Ω * Ref.n x 4)) * (-(Ω * Ref.n x 4)) + (Ω * Ref.n x 3) * (Ω * Ref.n x 3)) = Ω ^ 2 := by
    linear_combination Ω ^ 2 * (Ref.unit hx)
  have hsplit : (r x ^ 2 + a ^ 2) * ((-(Ω * Ref.n x 2)) * (-(Ω * Ref.n x 2)) + (Ω * Ref.n x 1) * (Ω * Ref.n x 1)) +
      (r x ^ 2 + a ^ 2) * ((-(Ω * Ref.n x 4)) * (-(Ω * Ref.n x 4)) + (Ω * Ref.n x 3) * (Ω * Ref.n x 3)) =
      (r x ^ 2 + a ^ 2) * Ω ^ 2 := by linear_combination (r x ^ 2 + a ^ 2) * hsum
  rw [add_assoc _ ((r x ^ 2 + a ^ 2) * _) ((r x ^ 2 + a ^ 2) * _), hsplit]
  unfold Ω Ref.mass
  field_simp [h1a.ne', hRa.ne']
  ring

/-- Pure real algebra for the negative `3 × 3` Killing Gram determinant outside the horizon. -/
private lemma mp_gram_det_neg {a R z₁ z₂ w : ℝ} (ha : a = 0 ∨ a = 1)
    (hR : 1 < R) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hz_sum : z₁ + z₂ = 1)
    (hw : w = (1 + a ^ 2) ^ 2 / (R ^ 2 + a ^ 2)) :
    (w - 1) * ((R ^ 2 + a ^ 2) * z₁ + w * a ^ 2 * z₁ ^ 2) * ((R ^ 2 + a ^ 2) * z₂ + w * a ^ 2 * z₂ ^ 2) -
      (w - 1) * (w * a ^ 2 * z₁ * z₂) * (w * a ^ 2 * z₁ * z₂) -
      -w * a * z₁ * (-w * a * z₁) * ((R ^ 2 + a ^ 2) * z₂ + w * a ^ 2 * z₂ ^ 2) +
      -w * a * z₁ * (w * a ^ 2 * z₁ * z₂) * (-w * a * z₂) +
      -w * a * z₂ * (-w * a * z₁) * (w * a ^ 2 * z₁ * z₂) -
      -w * a * z₂ * ((R ^ 2 + a ^ 2) * z₁ + w * a ^ 2 * z₁ ^ 2) * (-w * a * z₂) < 0 := by
  have hRa_pos : 0 < R ^ 2 + a ^ 2 := by positivity
  have hfactor :
      (w - 1) * ((R ^ 2 + a ^ 2) * z₁ + w * a ^ 2 * z₁ ^ 2) * ((R ^ 2 + a ^ 2) * z₂ + w * a ^ 2 * z₂ ^ 2) -
        (w - 1) * (w * a ^ 2 * z₁ * z₂) * (w * a ^ 2 * z₁ * z₂) -
        -w * a * z₁ * (-w * a * z₁) * ((R ^ 2 + a ^ 2) * z₂ + w * a ^ 2 * z₂ ^ 2) +
        -w * a * z₁ * (w * a ^ 2 * z₁ * z₂) * (-w * a * z₂) +
        -w * a * z₂ * (-w * a * z₁) * (w * a ^ 2 * z₁ * z₂) -
        -w * a * z₂ * ((R ^ 2 + a ^ 2) * z₁ + w * a ^ 2 * z₁ ^ 2) * (-w * a * z₂) =
      z₁ * z₂ * (R ^ 2 + a ^ 2) * ((w - 1) * (R ^ 2 + a ^ 2) - w * a ^ 2 * (z₁ + z₂)) := by ring
  have hdet_eq :
      z₁ * z₂ * (R ^ 2 + a ^ 2) * ((w - 1) * (R ^ 2 + a ^ 2) - w * a ^ 2 * (z₁ + z₂)) =
      -(z₁ * z₂ * (R ^ 2 - 1) * (R ^ 2 - a ^ 4)) := by
    rw [hz_sum, hw]
    field_simp [hRa_pos.ne']
    ring
  rw [hfactor, hdet_eq]
  have h1 : 0 < R ^ 2 - 1 := by nlinarith
  have h2 : 0 < R ^ 2 - a ^ 4 := by rcases ha with rfl | rfl <;> nlinarith
  exact neg_lt_zero.mpr (by positivity)

/-- Regular-orbit Gram signature for `a ∈ {0, 1}` and `1 < r(p)`. -/
private lemma mpRegularOrbitGram (a : ℝ) (ha : a = 0 ∨ a = 1) (p : mpOpen) (hp : 1 < r p.1)
    (hind : ∀ c : Fin 2 → ℝ, c 0 • mpΦ₁ p + c 1 • mpΦ₂ p = 0 → c = 0) :
    (∀ c : Fin 2 → ℝ, c ≠ 0 →
      0 < (mpMetric a).form p (c 0 • mpΦ₁ p + c 1 • mpΦ₂ p) (c 0 • mpΦ₁ p + c 1 • mpΦ₂ p)) ∧
    (Matrix.of fun i j : Fin 3 =>
      let K : Fin 3 → Coord5 := ![mpT p, mpΦ₁ p, mpΦ₂ p]
      (mpMetric a).form p (K i) (K j)).det < 0 := by
  have hx : 0 < r p.1 := by linarith
  let z₁ : ℝ := Ref.n p.1 1 ^ 2 + Ref.n p.1 2 ^ 2
  let z₂ : ℝ := Ref.n p.1 3 ^ 2 + Ref.n p.1 4 ^ 2
  have hz_sum : z₁ + z₂ = 1 := by
    dsimp [z₁, z₂]; have := Ref.unit hx; linarith
  have hz₁_pos : 0 < z₁ := by
    have hnn : 0 ≤ z₁ := by dsimp [z₁]; positivity
    rcases hnn.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hn1 : Ref.n p.1 1 = 0 := by nlinarith [sq_nonneg (Ref.n p.1 1), sq_nonneg (Ref.n p.1 2)]
      have hn2 : Ref.n p.1 2 = 0 := by nlinarith [sq_nonneg (Ref.n p.1 1), sq_nonneg (Ref.n p.1 2)]
      have hx1 : p.1 1 = 0 := by rw [n_component hx 1 (by decide), hn1, mul_zero]
      have hx2 : p.1 2 = 0 := by rw [n_component hx 2 (by decide), hn2, mul_zero]
      have hc : (![1, 0] : Fin 2 → ℝ) = 0 := hind ![1, 0] (by
        change (1 : ℝ) • ![0, -p.1 2, p.1 1, 0, 0] + (0 : ℝ) • ![0, 0, 0, -p.1 4, p.1 3] = 0
        rw [one_smul, zero_smul, add_zero]
        ext i; fin_cases i <;> simp [hx1, hx2])
      have := congrFun hc 0
      norm_num at this
  have hz₂_pos : 0 < z₂ := by
    have hnn : 0 ≤ z₂ := by dsimp [z₂]; positivity
    rcases hnn.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hn3 : Ref.n p.1 3 = 0 := by nlinarith [sq_nonneg (Ref.n p.1 3), sq_nonneg (Ref.n p.1 4)]
      have hn4 : Ref.n p.1 4 = 0 := by nlinarith [sq_nonneg (Ref.n p.1 3), sq_nonneg (Ref.n p.1 4)]
      have hx3 : p.1 3 = 0 := by rw [n_component hx 3 (by decide), hn3, mul_zero]
      have hx4 : p.1 4 = 0 := by rw [n_component hx 4 (by decide), hn4, mul_zero]
      have hc : (![0, 1] : Fin 2 → ℝ) = 0 := hind ![0, 1] (by
        change (0 : ℝ) • ![0, -p.1 2, p.1 1, 0, 0] + (1 : ℝ) • ![0, 0, 0, -p.1 4, p.1 3] = 0
        rw [zero_smul, one_smul, zero_add]
        ext i; fin_cases i <;> simp [hx3, hx4])
      have := congrFun hc 1
      norm_num at this
  let vT : Coord5 := mpT p
  let v1 : Coord5 := mpΦ₁ p
  let v2 : Coord5 := mpΦ₂ p
  have hT_n : Ref.n p.1 ⬝ᵥ vT = 0 := by
    simp [vT, mpT, dotProduct, Pi.single_apply, Ref.n_time]
  have hT_dv : Ref.dv p.1 ⬝ᵥ vT = 1 := by
    rw [Ref.dv_apply, hT_n]; simp [vT, mpT]
  have hT_dn : ∀ k : Fin 5, k ≠ 0 → Ref.dn p.1 k ⬝ᵥ vT = 0 := fun k hk => by
    rw [Ref.dn_apply, hT_n]; simp [vT, mpT, hk]
  have hT_spin : Ref.spin a a p.1 ⬝ᵥ vT = 0 := by
    rw [Ref.spin_apply, hT_dn 1 (by decide), hT_dn 2 (by decide),
      hT_dn 3 (by decide), hT_dn 4 (by decide)]; ring
  have h1_n : Ref.n p.1 ⬝ᵥ v1 = 0 := by
    simp only [dotProduct, Fin.sum_univ_five, Ref.n_time, zero_mul, zero_add]
    change Ref.n p.1 1 * -p.1 2 + Ref.n p.1 2 * p.1 1 + Ref.n p.1 3 * 0 + Ref.n p.1 4 * 0 = 0
    rw [n_component hx 1 (by decide), n_component hx 2 (by decide)]; ring
  have h1_dv : Ref.dv p.1 ⬝ᵥ v1 = 0 := by rw [Ref.dv_apply, h1_n]; change 0 + 0 = 0; ring
  have h1_dn : Ref.dn p.1 1 ⬝ᵥ v1 = -Ref.n p.1 2 ∧ Ref.dn p.1 2 ⬝ᵥ v1 = Ref.n p.1 1 ∧
      Ref.dn p.1 3 ⬝ᵥ v1 = 0 ∧ Ref.dn p.1 4 ⬝ᵥ v1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Ref.dn_apply, h1_n]; change (-p.1 2 - Ref.n p.1 1 * 0) / r p.1 = -Ref.n p.1 2
      rw [n_component hx 2 (by decide)]; field_simp [hx.ne']; ring
    · rw [Ref.dn_apply, h1_n]; change (p.1 1 - Ref.n p.1 2 * 0) / r p.1 = Ref.n p.1 1
      rw [n_component hx 1 (by decide)]; field_simp [hx.ne']; ring
    · rw [Ref.dn_apply, h1_n]; change (0 - Ref.n p.1 3 * 0) / r p.1 = 0; ring
    · rw [Ref.dn_apply, h1_n]; change (0 - Ref.n p.1 4 * 0) / r p.1 = 0; ring
  have h1_spin : Ref.spin a a p.1 ⬝ᵥ v1 = a * z₁ := by
    rw [Ref.spin_apply, h1_dn.1, h1_dn.2.1, h1_dn.2.2.1, h1_dn.2.2.2]; dsimp [z₁]; ring
  have h2_n : Ref.n p.1 ⬝ᵥ v2 = 0 := by
    simp only [dotProduct, Fin.sum_univ_five, Ref.n_time, zero_mul, zero_add]
    change Ref.n p.1 1 * 0 + Ref.n p.1 2 * 0 + Ref.n p.1 3 * -p.1 4 + Ref.n p.1 4 * p.1 3 = 0
    rw [n_component hx 3 (by decide), n_component hx 4 (by decide)]; ring
  have h2_dv : Ref.dv p.1 ⬝ᵥ v2 = 0 := by rw [Ref.dv_apply, h2_n]; change 0 + 0 = 0; ring
  have h2_dn : Ref.dn p.1 1 ⬝ᵥ v2 = 0 ∧ Ref.dn p.1 2 ⬝ᵥ v2 = 0 ∧
      Ref.dn p.1 3 ⬝ᵥ v2 = -Ref.n p.1 4 ∧ Ref.dn p.1 4 ⬝ᵥ v2 = Ref.n p.1 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Ref.dn_apply, h2_n]; change (0 - Ref.n p.1 1 * 0) / r p.1 = 0; ring
    · rw [Ref.dn_apply, h2_n]; change (0 - Ref.n p.1 2 * 0) / r p.1 = 0; ring
    · rw [Ref.dn_apply, h2_n]; change (-p.1 4 - Ref.n p.1 3 * 0) / r p.1 = -Ref.n p.1 4
      rw [n_component hx 4 (by decide)]; field_simp [hx.ne']; ring
    · rw [Ref.dn_apply, h2_n]; change (p.1 3 - Ref.n p.1 4 * 0) / r p.1 = Ref.n p.1 3
      rw [n_component hx 3 (by decide)]; field_simp [hx.ne']; ring
  have h2_spin : Ref.spin a a p.1 ⬝ᵥ v2 = a * z₂ := by
    rw [Ref.spin_apply, h2_dn.1, h2_dn.2.1, h2_dn.2.2.1, h2_dn.2.2.2]; dsimp [z₂]; ring
  let w : ℝ := Ref.mass a a / (r p.1 ^ 2 + a ^ 2)
  have hTT : form (reference a a p.1) vT vT = w - 1 := by
    rw [Ref.evaluate, omega_equal a hx, hT_n, hT_dv, hT_spin,
      hT_dn 1 (by decide), hT_dn 2 (by decide), hT_dn 3 (by decide), hT_dn 4 (by decide)]
    dsimp [w]; ring
  have hT1 : form (reference a a p.1) vT v1 = -w * a * z₁ := by
    rw [Ref.evaluate, omega_equal a hx, hT_n, hT_dv, hT_spin,
      hT_dn 1 (by decide), hT_dn 2 (by decide), hT_dn 3 (by decide), hT_dn 4 (by decide),
      h1_n, h1_dv, h1_spin]
    dsimp [w]; ring
  have hT2 : form (reference a a p.1) vT v2 = -w * a * z₂ := by
    rw [Ref.evaluate, omega_equal a hx, hT_n, hT_dv, hT_spin,
      hT_dn 1 (by decide), hT_dn 2 (by decide), hT_dn 3 (by decide), hT_dn 4 (by decide),
      h2_n, h2_dv, h2_spin]
    dsimp [w]; ring
  have h11 : form (reference a a p.1) v1 v1 = (r p.1 ^ 2 + a ^ 2) * z₁ + w * a ^ 2 * z₁ ^ 2 := by
    rw [Ref.evaluate, omega_equal a hx, h1_n, h1_dv, h1_spin,
      h1_dn.1, h1_dn.2.1, h1_dn.2.2.1, h1_dn.2.2.2]
    dsimp [w, z₁]; ring
  have h22 : form (reference a a p.1) v2 v2 = (r p.1 ^ 2 + a ^ 2) * z₂ + w * a ^ 2 * z₂ ^ 2 := by
    rw [Ref.evaluate, omega_equal a hx, h2_n, h2_dv, h2_spin,
      h2_dn.1, h2_dn.2.1, h2_dn.2.2.1, h2_dn.2.2.2]
    dsimp [w, z₂]; ring
  have h12 : form (reference a a p.1) v1 v2 = w * a ^ 2 * z₁ * z₂ := by
    rw [Ref.evaluate, omega_equal a hx, h1_n, h1_dv, h1_spin, h2_n, h2_dv, h2_spin,
      h1_dn.1, h1_dn.2.1, h1_dn.2.2.1, h1_dn.2.2.2,
      h2_dn.1, h2_dn.2.1, h2_dn.2.2.1, h2_dn.2.2.2]
    dsimp [w]; ring
  have hsym_form : ∀ u₁ u₂ : Coord5, form (reference a a p.1) u₂ u₁ = form (reference a a p.1) u₁ u₂ := by
    intro u₁ u₂
    simp only [Ref.form_dot]
    rw [← Matrix.vecMul_transpose, Ref.symmetric, Matrix.dotProduct_mulVec, dotProduct_comm]
  constructor
  · intro c hc
    have hbil : (mpMetric a).form p (c 0 • mpΦ₁ p + c 1 • mpΦ₂ p) (c 0 • mpΦ₁ p + c 1 • mpΦ₂ p) =
        c 0 ^ 2 * ((r p.1 ^ 2 + a ^ 2) * z₁ + w * a ^ 2 * z₁ ^ 2) +
        2 * c 0 * c 1 * (w * a ^ 2 * z₁ * z₂) +
        c 1 ^ 2 * ((r p.1 ^ 2 + a ^ 2) * z₂ + w * a ^ 2 * z₂ ^ 2) := by
      change matCLM (reference a a p.1) (c 0 • v1 + c 1 • v2) (c 0 • v1 + c 1 • v2) = _
      rw [matCLM_apply, Ref.form_dot]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, ← Ref.form_dot, hsym_form v1 v2, h11, h12, h22]
      ring
    rw [hbil]
    have hrewrite : c 0 ^ 2 * ((r p.1 ^ 2 + a ^ 2) * z₁ + w * a ^ 2 * z₁ ^ 2) +
        2 * c 0 * c 1 * (w * a ^ 2 * z₁ * z₂) +
        c 1 ^ 2 * ((r p.1 ^ 2 + a ^ 2) * z₂ + w * a ^ 2 * z₂ ^ 2) =
        (r p.1 ^ 2 + a ^ 2) * (c 0 ^ 2 * z₁ + c 1 ^ 2 * z₂) + w * a ^ 2 * (c 0 * z₁ + c 1 * z₂) ^ 2 := by
      ring
    rw [hrewrite]
    have hw_nn : 0 ≤ w := by dsimp [w, Ref.mass]; positivity
    have hne : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra hboth
      have h0 : c 0 = 0 := not_ne_iff.mp fun h => hboth (Or.inl h)
      have h1 : c 1 = 0 := not_ne_iff.mp fun h => hboth (Or.inr h)
      exact hc (by ext i; fin_cases i <;> simp [h0, h1])
    have hpos1 : 0 < c 0 ^ 2 * z₁ + c 1 ^ 2 * z₂ := by
      rcases hne with h0 | h1
      · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero h0) hz₁_pos) (by positivity)
      · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (sq_pos_of_ne_zero h1) hz₂_pos)
    have hRa : 0 < r p.1 ^ 2 + a ^ 2 := by positivity
    exact add_pos_of_pos_of_nonneg (mul_pos hRa hpos1) (by positivity)
  · rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply]
    have hm_eq : ∀ u v : Coord5, (mpMetric a).form p u v = form (reference a a p.1) u v :=
      fun u v => matCLM_apply _ u v
    have h00 : (mpMetric a).form p vT vT = w - 1 := by rw [hm_eq, hTT]
    have h01 : (mpMetric a).form p vT v1 = -w * a * z₁ := by rw [hm_eq, hT1]
    have h02 : (mpMetric a).form p vT v2 = -w * a * z₂ := by rw [hm_eq, hT2]
    have h10 : (mpMetric a).form p v1 vT = -w * a * z₁ := by rw [hm_eq, hsym_form, hT1]
    have h20 : (mpMetric a).form p v2 vT = -w * a * z₂ := by rw [hm_eq, hsym_form, hT2]
    have h11' : (mpMetric a).form p v1 v1 = (r p.1 ^ 2 + a ^ 2) * z₁ + w * a ^ 2 * z₁ ^ 2 := by
      rw [hm_eq, h11]
    have h22' : (mpMetric a).form p v2 v2 = (r p.1 ^ 2 + a ^ 2) * z₂ + w * a ^ 2 * z₂ ^ 2 := by
      rw [hm_eq, h22]
    have h12' : (mpMetric a).form p v1 v2 = w * a ^ 2 * z₁ * z₂ := by rw [hm_eq, h12]
    have h21' : (mpMetric a).form p v2 v1 = w * a ^ 2 * z₁ * z₂ := by rw [hm_eq, hsym_form, h12]
    change (mpMetric a).form p vT vT * (mpMetric a).form p v1 v1 * (mpMetric a).form p v2 v2 -
        (mpMetric a).form p vT vT * (mpMetric a).form p v1 v2 * (mpMetric a).form p v2 v1 -
        (mpMetric a).form p vT v1 * (mpMetric a).form p v1 vT * (mpMetric a).form p v2 v2 +
        (mpMetric a).form p vT v1 * (mpMetric a).form p v1 v2 * (mpMetric a).form p v2 vT +
        (mpMetric a).form p vT v2 * (mpMetric a).form p v1 vT * (mpMetric a).form p v2 v1 -
        (mpMetric a).form p vT v2 * (mpMetric a).form p v1 v1 * (mpMetric a).form p v2 vT < 0
    rw [h00, h01, h02, h10, h20, h11', h22', h12', h21']
    exact mp_gram_det_neg ha hp hz₁_pos hz₂_pos hz_sum (by dsimp only [w, Ref.mass]; ring)

end SliceHorizonGram

/-! ## Section 8: Assembling `mpWitness` and `Claim.nonvacuousWitnesses` -/

section FlagshipWitnesses

private lemma connectedSpace_S3 : ConnectedSpace S3 := by
  have hrank : (1 : Cardinal) < Module.rank ℝ Vec4 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact isConnected_iff_connectedSpace.mp (isConnected_sphere hrank (0 : Vec4) zero_le_one)

attribute [local instance] connectedSpace_S3

/-- Explicit smooth 5D pure-vacuum black hole exterior witness for `a = 0`
(5D Schwarzschild–Tangherlini, `κ = 1 > 0`) and `a = 1` (5D extremal equal-spin Myers–Perry,
`κ = 0`). -/
def mpWitness (a : ℝ) (ha : a = 0 ∨ a = 1) : SmoothVacuumBlackHoleExterior where
  M := mpOpen
  g := mpMetric a
  vacuum := mpMetric_isVacuum a
  timeOrient := mpTimeOrient a
  stationFlow := mpStationFlow
  axialFlow := mpAxialFlow
  station_smooth := by
    refine contMDiff_mpOpen_of_val_manifold ?_
    exact ((contMDiff_subtype_val (U := mpOpen) (n := ∞)).comp contMDiff_snd).add
      (contMDiff_fst.smul contMDiff_const)
  axial_smooth := by
    refine contMDiff_mpOpen_of_val_manifold ?_
    have hθ₁ : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞
        (fun p : (ℝ × ℝ) × mpOpen => p.1.1) := contMDiff_fst.comp contMDiff_fst
    have hθ₂ : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞
        (fun p : (ℝ × ℝ) × mpOpen => p.1.2) := contMDiff_snd.comp contMDiff_fst
    have hx (k : Fin 5) : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞
        (fun p : (ℝ × ℝ) × mpOpen => p.2.1 k) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k).contDiff.contMDiff.comp
        ((contMDiff_subtype_val (U := mpOpen) (n := ∞)).comp contMDiff_snd)
    have hmul (f g : (ℝ × ℝ) × mpOpen → ℝ)
        (hf : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ f)
        (hg : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ g) :
        ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ (fun p => f p * g p) := by
      intro p
      exact (hf.smul hg p).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by simp [smul_eq_mul])
    have hneg1 : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞
        (fun _ : (ℝ × ℝ) × mpOpen => (-1 : ℝ)) := contMDiff_const
    have hsub (f g : (ℝ × ℝ) × mpOpen → ℝ)
        (hf : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ f)
        (hg : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ g) :
        ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, ℝ) ∞ (fun p => f p - g p) := by
      intro p
      exact ((hf p).add ((hneg1 p).smul (hg p))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => by simp [sub_eq_add_neg])
    rw [contMDiff_pi_module_iff]
    intro i
    fin_cases i
    · exact hx 0
    · exact hsub _ _ (hmul _ _ (Real.contDiff_cos.contMDiff.comp hθ₁) (hx 1))
        (hmul _ _ (Real.contDiff_sin.contMDiff.comp hθ₁) (hx 2))
    · exact ContMDiff.add (hmul _ _ (Real.contDiff_sin.contMDiff.comp hθ₁) (hx 1))
        (hmul _ _ (Real.contDiff_cos.contMDiff.comp hθ₁) (hx 2))
    · exact hsub _ _ (hmul _ _ (Real.contDiff_cos.contMDiff.comp hθ₂) (hx 3))
        (hmul _ _ (Real.contDiff_sin.contMDiff.comp hθ₂) (hx 4))
    · exact ContMDiff.add (hmul _ _ (Real.contDiff_sin.contMDiff.comp hθ₂) (hx 3))
        (hmul _ _ (Real.contDiff_cos.contMDiff.comp hθ₂) (hx 4))
  station_zero p := by apply Subtype.ext; simp [mpStationFlow, timeShift5]
  station_add s t p := by
    apply Subtype.ext; ext i; simp only [mpStationFlow, timeShift5, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply]
    by_cases hi : i = 0
    · simp [hi]; ring
    · simp [hi]
  axial_zero p := by apply Subtype.ext; ext i; fin_cases i <;> simp [mpAxialFlow, axialRot5]
  axial_add a₁ a₂ b₁ b₂ p := by
    apply Subtype.ext; ext i
    fin_cases i <;> simp [mpAxialFlow, axialRot5, Real.cos_add, Real.sin_add] <;> ring
  axial_period₁ θ₁ θ₂ p := by
    apply Subtype.ext; ext i
    fin_cases i <;> simp [mpAxialFlow, axialRot5, Real.cos_add_two_pi, Real.sin_add_two_pi]
  axial_period₂ θ₁ θ₂ p := by
    apply Subtype.ext; ext i
    fin_cases i <;> simp [mpAxialFlow, axialRot5, Real.cos_add_two_pi, Real.sin_add_two_pi]
  flow_comm s θ₁ θ₂ p := by
    have hsingle : (s • Pi.single (0 : Fin 5) (1 : ℝ) : Coord5) = ![s, 0, 0, 0, 0] := by
      ext i; fin_cases i <;> simp
    apply Subtype.ext; ext i
    simp only [mpStationFlow, mpAxialFlow, timeShift5, hsingle]
    fin_cases i <;> simp [axialRot5]
  station_isom s p u v := by
    let u' : Coord5 := u
    let v' : Coord5 := v
    have hmf (w : Coord5) : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (mpStationFlow s) p w = w := by
      rw [mfderiv_mpOpen_eq_fderiv_apply (F := timeShift5 s) (fun _ => rfl) p
        (by unfold timeShift5; fun_prop)]
      unfold timeShift5
      rw [fderiv_add_const, fderiv_fun_id]; rfl
    change matCLM (reference a a (timeShift5 s p.1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (mpStationFlow s) p u')
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (mpStationFlow s) p v') =
      matCLM (reference a a p.1) u' v'
    rw [hmf u', hmf v', matCLM_apply, matCLM_apply]
    have hst : reference a a (timeShift5 s p.1) = reference a a p.1 := Ref.stationary a a s p.1
    rw [hst]
  axial_isom θ₁ θ₂ p u v := by
    let u' : Coord5 := u
    let v' : Coord5 := v
    have hmf (w : Coord5) : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (mpAxialFlow θ₁ θ₂) p w = axialRot5 θ₁ θ₂ w := by
      rw [mfderiv_mpOpen_eq_fderiv_apply (F := axialRotCLM θ₁ θ₂) (fun _ => rfl) p
        (axialRotCLM θ₁ θ₂).differentiableAt, (axialRotCLM θ₁ θ₂).fderiv]; rfl
    change matCLM (reference a a (axialRot5 θ₁ θ₂ p.1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (mpAxialFlow θ₁ θ₂) p u')
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (mpAxialFlow θ₁ θ₂) p v') =
      matCLM (reference a a p.1) u' v'
    rw [hmf u', hmf v', matCLM_apply, matCLM_apply]
    exact form_axialRot5 a θ₁ θ₂ ((spatialRadius_eq_r p.1) ▸ p.2) u' v'
  T := mpT
  Φ₁ := mpΦ₁
  Φ₂ := mpΦ₂
  T_gen p := by
    have hd : HasDerivAt (fun s => (mpStationFlow s p).1) (Pi.single 0 1) 0 := by
      change HasDerivAt (fun s => p.1 + s • Pi.single 0 1) (Pi.single 0 1) 0
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (0 : Fin 5) (1 : ℝ))).const_add p.1
    rw [mfderiv_real_mpOpen_eq_deriv 0 hd.differentiableAt, hd.deriv]; rfl
  Φ₁_gen p := by
    let v1 : Coord5 := mpΦ₁ p
    have hd : HasDerivAt (fun θ => (mpAxialFlow θ 0 p).1) v1 0 := by
      rw [hasDerivAt_pi]; intro i
      fin_cases i
      · simpa [mpAxialFlow, axialRot5, v1, mpΦ₁] using hasDerivAt_const (0 : ℝ) (p.1 0)
      · simpa [mpAxialFlow, axialRot5, v1, mpΦ₁] using
          ((Real.hasDerivAt_cos 0).mul_const (p.1 1)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (p.1 2))
      · simpa [mpAxialFlow, axialRot5, v1, mpΦ₁] using
          ((Real.hasDerivAt_sin 0).mul_const (p.1 1)).fun_add ((Real.hasDerivAt_cos 0).mul_const (p.1 2))
      · simpa [mpAxialFlow, axialRot5, v1, mpΦ₁] using hasDerivAt_const (0 : ℝ) (p.1 3)
      · simpa [mpAxialFlow, axialRot5, v1, mpΦ₁] using hasDerivAt_const (0 : ℝ) (p.1 4)
    rw [mfderiv_real_mpOpen_eq_deriv 0 hd.differentiableAt, hd.deriv]
  Φ₂_gen p := by
    let v2 : Coord5 := mpΦ₂ p
    have hd : HasDerivAt (fun θ => (mpAxialFlow 0 θ p).1) v2 0 := by
      rw [hasDerivAt_pi]; intro i
      fin_cases i
      · simpa [mpAxialFlow, axialRot5, v2, mpΦ₂] using hasDerivAt_const (0 : ℝ) (p.1 0)
      · simpa [mpAxialFlow, axialRot5, v2, mpΦ₂] using hasDerivAt_const (0 : ℝ) (p.1 1)
      · simpa [mpAxialFlow, axialRot5, v2, mpΦ₂] using hasDerivAt_const (0 : ℝ) (p.1 2)
      · simpa [mpAxialFlow, axialRot5, v2, mpΦ₂] using
          ((Real.hasDerivAt_cos 0).mul_const (p.1 3)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (p.1 4))
      · simpa [mpAxialFlow, axialRot5, v2, mpΦ₂] using
          ((Real.hasDerivAt_sin 0).mul_const (p.1 3)).fun_add ((Real.hasDerivAt_cos 0).mul_const (p.1 4))
    rw [mfderiv_real_mpOpen_eq_deriv 0 hd.differentiableAt, hd.deriv]
  T_killing := mpT_killing a
  Φ₁_killing := mpΦ₁_killing a
  Φ₂_killing := mpΦ₂_killing a
  R_end := 2
  R_end_pos := by norm_num
  α_decay := 1
  α_decay_pos := by norm_num
  endChart := mpEndChart
  endChart_smooth := by
    intro x hx
    have hAt : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ mpEndChart x := by
      refine contMDiffAt_mpOpen_of_val ?_
      have hev : (fun y : Coord5 => (mpEndChart y).1) =ᶠ[𝓝 x] id := by
        filter_upwards [(isOpen_endDomain 2).mem_nhds hx] with y hy
        rw [mpEndChart_of_mem hy]; rfl
      exact contDiffAt_id.congr_of_eventuallyEq hev
    exact hAt.contMDiffWithinAt
  endChart_inj := by
    intro x hx y hy hxy
    have := congrArg Subtype.val hxy
    rwa [mpEndChart_of_mem hx, mpEndChart_of_mem hy] at this
  endChart_open := by
    rw [mpEndRegion_eq]
    exact isOpen_lt continuous_const (Ref.continuous_r.comp continuous_subtype_val)
  endChart_station s x hx := by
    have hsx : x ∈ endDomain 2 := hx
    have hst : timeShift5 s x ∈ endDomain 2 := by
      change 2 < spatialRadius (timeShift5 s x); rwa [spatialRadius_timeShift5]
    apply Subtype.ext
    rw [mpEndChart_of_mem hst, mpEndChart_of_mem hsx]
    rfl
  endChart_axial θ₁ θ₂ x hx := by
    have hsx : x ∈ endDomain 2 := hx
    have hrt : axialRot5 θ₁ θ₂ x ∈ endDomain 2 := by
      change 2 < spatialRadius (axialRot5 θ₁ θ₂ x); rwa [spatialRadius_axialRot5]
    apply Subtype.ext
    rw [mpEndChart_of_mem hrt, mpEndChart_of_mem hsx]
    rfl
  endChart_decay i j := by
    intro k
    obtain ⟨C, hC⟩ := reference_asymptoticDecay a ha i j k
    refine ⟨C, fun x hx => ?_⟩
    have hev : (fun y : Coord5 =>
        (mpMetric a).form (mpEndChart y)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) mpEndChart y (Pi.single i 1))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) mpEndChart y (Pi.single j 1)) - minkowski5 i j) =ᶠ[𝓝 x]
        fun y : Coord5 => reference a a y i j - minkowski5 i j := by
      filter_upwards [(isOpen_endDomain 2).mem_nhds hx] with y hy
      have hmf (w : Coord5) : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) mpEndChart y w = w := by
        have he : (fun z => (mpEndChart z).1) =ᶠ[𝓝 y] id := by
          filter_upwards [(isOpen_endDomain 2).mem_nhds hy] with z hz
          rw [mpEndChart_of_mem hz]; rfl
        have hval_d : DifferentiableAt ℝ (fun z => (mpEndChart z).1) y :=
          differentiableAt_id.congr_of_eventuallyEq he
        have hmd := mdifferentiableAt_mpOpen_of_val hval_d
        have hsub : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5) (mpEndChart y) :=
          (contMDiff_subtype_val (U := mpOpen) (n := ∞)).mdifferentiable (by simp) (mpEndChart y)
        have h1 := DFunLike.congr_fun (mfderiv_comp y hsub hmd) w
        change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (fun z => (mpEndChart z).1) y w =
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Subtype.val : mpOpen → Coord5) (mpEndChart y)
            (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) mpEndChart y w) at h1
        rw [mfderiv_mpOpen_val_apply (mpEndChart y) (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) mpEndChart y w)] at h1
        rw [← h1, mfderiv_eq_fderiv, he.fderiv_eq, fderiv_id]; rfl
      change matCLM (reference a a (mpEndChart y).1)
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) mpEndChart y (Pi.single i 1))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) mpEndChart y (Pi.single j 1)) - minkowski5 i j = _
      rw [hmf, hmf, mpEndChart_of_mem hy, matCLM_apply, Ref.form_dot]
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
    exact hC x hx
  end_T_futureTimelike p hp := by
    rw [mpEndRegion_eq] at hp
    have hgt2 : 2 < r p.1 := hp
    have hx : 0 < r p.1 := by linarith
    let vT : Coord5 := mpT p
    constructor
    · change matCLM (reference a a p.1) vT vT < 0
      rw [matCLM_apply]
      have h00 : form (reference a a p.1) vT vT =
          Ref.mass a a / Ref.omega a a p.1 - 1 := by
        rw [Ref.evaluate]
        have h1 : Ref.n p.1 ⬝ᵥ vT = 0 := by
          simp [vT, mpT, dotProduct, Pi.single_apply, Ref.n_time]
        have h2 : Ref.dv p.1 ⬝ᵥ vT = 1 := by rw [Ref.dv_apply, h1]; simp [vT, mpT]
        have h3 : ∀ k : Fin 5, k ≠ 0 → Ref.dn p.1 k ⬝ᵥ vT = 0 := fun k hk => by
          rw [Ref.dn_apply, h1]; simp [vT, mpT, hk]
        have h4 : Ref.spin a a p.1 ⬝ᵥ vT = 0 := by
          rw [Ref.spin_apply, h3 1 (by decide), h3 2 (by decide), h3 3 (by decide), h3 4 (by decide)]; ring
        rw [h1, h2, h4, h3 1 (by decide), h3 2 (by decide), h3 3 (by decide), h3 4 (by decide)]; ring
      rw [h00, omega_equal a hx]
      unfold Ref.mass
      rcases ha with rfl | rfl
      · rw [sub_neg, div_lt_one (by positivity)]; nlinarith
      · rw [sub_neg, div_lt_one (by positivity)]; nlinarith
    · change matCLM (reference a a p.1) (mpTimeVec a p.1) vT < 0
      rw [matCLM_apply, form_mpTimeVec a hx]; simp [vT, mpT]
  slice := mpSlice
  slice_axial θ₁ θ₂ p hp := by
    refine ⟨?_, ?_⟩
    · change axialRot5 θ₁ θ₂ p.1 0 = 0; simp [axialRot5, hp.1]
    · change 1 ≤ r (axialRot5 θ₁ θ₂ p.1)
      rw [← spatialRadius_eq_r, spatialRadius_axialRot5, spatialRadius_eq_r]; exact hp.2
  slice_acausal p hp q hq hc := by
    rcases causal_time_lt_or_eq a hc with heq | hlt
    · exact heq
    · linarith [hp.1, hq.1]
  slice_compact_core := by
    have hdiff : mpSlice \ (mpEndChart '' endDomain 2) = {p : mpOpen | p.1 0 = 0 ∧ 1 ≤ r p.1 ∧ r p.1 ≤ 2} := by
      rw [mpEndRegion_eq]; ext p
      change ((p.1 0 = 0 ∧ 1 ≤ r p.1) ∧ ¬ 2 < r p.1) ↔ p.1 0 = 0 ∧ 1 ≤ r p.1 ∧ r p.1 ≤ 2
      rw [not_lt]; tauto
    rw [hdiff]
    have hclosed : IsClosed {p : mpOpen | p.1 0 = 0 ∧ 1 ≤ r p.1 ∧ r p.1 ≤ 2} :=
      (isClosed_eq ((continuous_apply 0).comp continuous_subtype_val) continuous_const).inter
        ((isClosed_le continuous_const (Ref.continuous_r.comp continuous_subtype_val)).inter
          (isClosed_le (Ref.continuous_r.comp continuous_subtype_val) continuous_const))
    rw [hclosed.closure_eq]
    let K : Set Coord5 := {x : Coord5 | x 0 = 0 ∧ 1 ≤ r x ∧ r x ≤ 2}
    have hK_compact : IsCompact K := by
      have hKc : IsClosed K :=
        (isClosed_eq (continuous_apply 0) continuous_const).inter
          ((isClosed_le continuous_const Ref.continuous_r).inter
            (isClosed_le Ref.continuous_r continuous_const))
      have hKb : Bornology.IsBounded K := by
        rw [Metric.isBounded_iff_subset_closedBall 0]
        refine ⟨2, fun x hx => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i
        have hsq := Ref.r_sq x
        have h4 : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 ≤ 4 := by
          have hr1 : 0 ≤ r x := by linarith [hx.2.1]
          nlinarith [hx.2.2, hsq]
        fin_cases i
        · simp [hx.1]
        · change |x 1| ≤ 2; exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4)], by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4)]⟩
        · change |x 2| ≤ 2; exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)], by nlinarith [sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)]⟩
        · change |x 3| ≤ 2; exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 4)], by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 4)]⟩
        · change |x 4| ≤ 2; exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)], by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]⟩
      exact Metric.isCompact_of_isClosed_isBounded hKc hKb
    have hK_eq : (Subtype.val ⁻¹' K : Set mpOpen) = {p : mpOpen | p.1 0 = 0 ∧ 1 ≤ r p.1 ∧ r p.1 ≤ 2} := rfl
    rw [← hK_eq]
    let lift : K → mpOpen := fun x => ⟨x.1, by change 0 < spatialRadius x.1; rw [spatialRadius_eq_r]; linarith [x.2.2.1]⟩
    have hlift_cont : Continuous lift := Continuous.subtype_mk continuous_subtype_val _
    have himg : Set.range lift = Subtype.val ⁻¹' K := by
      ext p; constructor
      · rintro ⟨x, rfl⟩; exact x.2
      · intro hp; exact ⟨⟨p.1, hp⟩, rfl⟩
    rw [← himg]
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
    exact isCompact_range hlift_cont
  slice_meets_orbits p hp := by
    rw [mpChronologicalFuture_endRegion a, mpChronologicalPast_endRegion a ha, Set.inter_univ] at hp
    refine ⟨-p.1 0, ⟨by simp [mpStationFlow, timeShift5], ?_⟩, ?_⟩
    · change 1 ≤ r (timeShift5 (-p.1 0) p.1); rw [r_timeShift5]; exact le_of_lt hp
    · intro s hs
      have h0 : p.1 0 + s = 0 := by simpa [mpStationFlow, timeShift5] using hs.1
      linarith
  H := S3
  horizonEmb := mpHorizonEmb
  horizonEmb_inducing := by
    have hcont : Continuous mpHorizonEmb := by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      fin_cases i
      · exact continuous_const
      · exact (continuous_apply 0).comp ((EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp continuous_subtype_val)
      · exact (continuous_apply 1).comp ((EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp continuous_subtype_val)
      · exact (continuous_apply 2).comp ((EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp continuous_subtype_val)
      · exact (continuous_apply 3).comp ((EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp continuous_subtype_val)
    have hinj : Function.Injective mpHorizonEmb := by
      intro y₁ y₂ h
      apply Subtype.ext; ext i
      have hval := congrArg Subtype.val h
      fin_cases i
      · exact congrFun hval 1
      · exact congrFun hval 2
      · exact congrFun hval 3
      · exact congrFun hval 4
    exact (hcont.isClosedEmbedding hinj).isInducing
  horizonEmb_inj := by
    intro y₁ y₂ h
    apply Subtype.ext; ext i
    have hval := congrArg Subtype.val h
    fin_cases i
    · exact congrFun hval 1
    · exact congrFun hval 2
    · exact congrFun hval 3
    · exact congrFun hval 4
  horizonEmb_range := by
    rw [mpFutureHorizon_eq a ha]
    ext p
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟨rfl, (mpHorizonEmb_r y).ge⟩, mpHorizonEmb_r y⟩
    · rintro ⟨⟨hp0, _⟩, hpr1⟩
      let v : Vec4 := WithLp.toLp 2 ![p.1 1, p.1 2, p.1 3, p.1 4]
      have hv : ‖v‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have hsq := Ref.r_sq p.1
        rw [hpr1, one_pow] at hsq
        simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
        change Real.sqrt (p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 + p.1 4 ^ 2) = 1
        rw [← hsq, Real.sqrt_one]
      refine ⟨⟨v, by simp [hv]⟩, ?_⟩
      apply Subtype.ext; ext i
      fin_cases i <;> simp [mpHorizonEmb, v, hp0]
  Ω₁ := a / (1 + a ^ 2)
  Ω₂ := a / (1 + a ^ 2)
  κ := if a = 0 then 1 else 0
  κ_nonneg := by split_ifs <;> norm_num
  horizon_null q := by
    have hr1 := mpHorizonEmb_r q
    have hx : 0 < r (mpHorizonEmb q).1 := by rw [hr1]; norm_num
    let Ω : ℝ := a / (1 + a ^ 2)
    let K : Coord5 := Pi.single 0 1 + Ω • ![0, -(mpHorizonEmb q).1 2, (mpHorizonEmb q).1 1, 0, 0] +
      Ω • ![0, 0, 0, -(mpHorizonEmb q).1 4, (mpHorizonEmb q).1 3]
    constructor
    · intro h0
      have h0' : K = 0 := h0
      have h00 := congrFun h0' 0
      change (Pi.single (0 : Fin 5) (1 : ℝ) : Coord5) 0 + Ω * 0 + Ω * 0 = 0 at h00
      simp at h00
    · change matCLM (reference a a (mpHorizonEmb q).1) K K = 0
      rw [matCLM_apply, mpHorizonGenerator_norm a hx, hr1]
      have h1a : 0 < 1 + a ^ 2 := by positivity
      field_simp [h1a.ne']
      ring
  horizon_surfaceGravity q v := by
    have hr1 := mpHorizonEmb_r q
    have hx : 0 < r (mpHorizonEmb q).1 := by rw [hr1]; norm_num
    let Ω : ℝ := a / (1 + a ^ 2)
    let F : Coord5 → ℝ := fun x => -1 + (r x ^ 2 + a ^ 2) * Ω ^ 2 + 1 / (r x ^ 2 + a ^ 2)
    have hF_eq : ∀ p : mpOpen,
        (mpMetric a).form p (mpT p + Ω • mpΦ₁ p + Ω • mpΦ₂ p) (mpT p + Ω • mpΦ₁ p + Ω • mpΦ₂ p) = F p.1 := by
      intro p
      let Kp : Coord5 := Pi.single 0 1 + Ω • ![0, -p.1 2, p.1 1, 0, 0] + Ω • ![0, 0, 0, -p.1 4, p.1 3]
      change matCLM (reference a a p.1) Kp Kp = F p.1
      rw [matCLM_apply]
      exact mpHorizonGenerator_norm a ((spatialRadius_eq_r p.1) ▸ p.2)
    have hF_deriv : HasFDerivAt F (LinearMap.toContinuousLinearMap
        { toFun := fun w : Coord5 => (2 * (a ^ 2 - 1) / (1 + a ^ 2) ^ 2) * (Ref.n (mpHorizonEmb q).1 ⬝ᵥ w)
          map_add' := fun w₁ w₂ => by rw [dotProduct_add]; ring
          map_smul' := fun (c : ℝ) (w : Coord5) => by simp [dotProduct_smul]; ring }) (mpHorizonEmb q).1 := by
      have hrr : HasFDerivAt (fun x : Coord5 => r x ^ 2) (LinearMap.toContinuousLinearMap
          { toFun := fun w : Coord5 => 2 * (Ref.n (mpHorizonEmb q).1 ⬝ᵥ w)
            map_add' := fun w₁ w₂ => by rw [dotProduct_add]; ring
            map_smul' := fun (c : ℝ) (w : Coord5) => by simp [dotProduct_smul]; ring }) (mpHorizonEmb q).1 := by
        have hsq_eq : (fun x : Coord5 => r x ^ 2) = fun x => x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
          ext x; exact Ref.r_sq x
        rw [hsq_eq]
        have hp (k : Fin 5) : HasFDerivAt (fun x : Coord5 => x k ^ 2)
            ((2 * (mpHorizonEmb q).1 k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k)
            (mpHorizonEmb q).1 := by
          simpa using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k).hasFDerivAt.pow 2)
        have hsum := (((hp 1).add (hp 2)).add (hp 3)).add (hp 4)
        convert hsum using 1
        apply ContinuousLinearMap.ext; intro w
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          _root_.add_apply, _root_.smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct, Fin.sum_univ_five, Ref.n_time,
          zero_mul, zero_add]
        rw [n_component hx 1 (by decide), n_component hx 2 (by decide),
          n_component hx 3 (by decide), n_component hx 4 (by decide), hr1]
        ring
      have hadd : HasFDerivAt (fun x : Coord5 => r x ^ 2 + a ^ 2) _ (mpHorizonEmb q).1 :=
        hrr.add_const (a ^ 2)
      have h1a : 0 < 1 + a ^ 2 := by positivity
      have hterm1 := (hadd.mul_const (Ω ^ 2)).const_add (-1 : ℝ)
      have hterm2 := (hasDerivAt_inv (by rw [hr1, one_pow]; exact h1a.ne')).comp_hasFDerivAt (mpHorizonEmb q).1 hadd
      have hF_rw : F = (fun x => -1 + (r x ^ 2 + a ^ 2) * Ω ^ 2) +
          (fun y => y⁻¹) ∘ (fun x => r x ^ 2 + a ^ 2) := by
        ext x; simp [F, one_div]
      rw [hF_rw]
      convert hterm1.add hterm2 using 1
      apply ContinuousLinearMap.ext; intro w
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        _root_.add_apply, _root_.smul_apply, smul_eq_mul, hr1, Ω]
      field_simp [h1a.ne']
      ring
    let vC : Coord5 := v
    rw [mfderiv_mpOpen_real_eq_fderiv_apply hF_eq (mpHorizonEmb q) hF_deriv.differentiableAt vC,
      hF_deriv.fderiv]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rcases ha with rfl | rfl
    · simp only [↓reduceIte, sq, mul_zero, add_zero, zero_sub, mul_neg, mul_one, zero_smul, div_one]
      let vT : Coord5 := mpT (mpHorizonEmb q)
      have hform : (mpMetric 0).form (mpHorizonEmb q) (mpT (mpHorizonEmb q)) v =
          Ref.n (mpHorizonEmb q).1 ⬝ᵥ vC := by
        change matCLM (reference 0 0 (mpHorizonEmb q).1) vT vC = _
        rw [matCLM_apply, Ref.evaluate, omega_equal 0 hx, hr1]
        have h1 : Ref.n (mpHorizonEmb q).1 ⬝ᵥ vT = 0 := by
          simp [vT, mpT, dotProduct, Pi.single_apply, Ref.n_time]
        have h2 : Ref.dv (mpHorizonEmb q).1 ⬝ᵥ vT = 1 := by
          rw [Ref.dv_apply, h1]; simp [vT, mpT]
        have h3 : ∀ k : Fin 5, k ≠ 0 → Ref.dn (mpHorizonEmb q).1 k ⬝ᵥ vT = 0 :=
          fun k hk => by rw [Ref.dn_apply, h1]; simp [vT, mpT, hk]
        have h4 : Ref.spin 0 0 (mpHorizonEmb q).1 ⬝ᵥ vT = 0 := by
          simp [Ref.spin_apply]
        have h5 : Ref.spin 0 0 (mpHorizonEmb q).1 ⬝ᵥ vC = 0 := by simp [Ref.spin_apply]
        rw [h1, h2, h4, h5, h3 1 (by decide), h3 2 (by decide), h3 3 (by decide), h3 4 (by decide)]
        unfold Ref.mass; ring
      rw [hform]
    · simp only [one_ne_zero, ↓reduceIte, one_pow, sub_self, mul_zero, zero_div, zero_mul]; rfl
  v_L := (0, 1)
  v_R := (1, 0)
  horizon_torus := by
    refine ⟨by simp [PrimitiveLatticeVec], by simp [PrimitiveLatticeVec], ?_⟩
    obtain ⟨e⟩ := torusGluedSpace_homeomorph_S3 (v_L := (0, 1)) (v_R := (1, 0))
      (by simp [latticeDet])
    exact ⟨e.symm⟩
  regular_orbit_gram p hp hind := by
    rw [mpChronologicalFuture_endRegion a, mpChronologicalPast_endRegion a ha, Set.inter_univ] at hp
    exact mpRegularOrbitGram a ha p hp hind

/-- Proof of `Claim.nonvacuousWitnesses`: `SmoothVacuumBlackHoleExterior` is inhabited in both
the nondegenerate (`κ = 1 > 0`, 5D Schwarzschild–Tangherlini) and degenerate (`κ = 0`, 5D
extremal equal-spin Myers–Perry) regimes, both with `S³` horizon cross-section. -/
public theorem nonvacuousWitnesses_proof : Claim.nonvacuousWitnesses := by
  refine ⟨⟨mpWitness 0 (Or.inl rfl), ?_, ⟨Homeomorph.refl S3⟩⟩,
          ⟨mpWitness 1 (Or.inr rfl), ?_, ⟨Homeomorph.refl S3⟩⟩⟩
  · change (0 : ℝ) < if (0 : ℝ) = 0 then 1 else 0; norm_num
  · change (if (1 : ℝ) = 0 then (1 : ℝ) else 0) = 0; norm_num

end FlagshipWitnesses

end

end TruthMines.Results.VacuumBlackLensNonexistence
