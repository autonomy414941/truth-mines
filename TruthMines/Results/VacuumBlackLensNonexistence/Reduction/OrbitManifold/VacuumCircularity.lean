module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.ExteriorBasics
public import TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace.Circularity
public import TruthMines.Results.VacuumBlackLensNonexistence.Bridges.FrobeniusCircularity
public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.NormalFrame
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intrinsic 5D Vacuum Circularity and Local Block-Diagonal Splitting (Seam C1)

Derives intrinsic 5D vacuum circularity unconditionally from `S : SmoothVacuumBlackHoleExterior`:
1. Model-space transport `M5 S` (`Coord5 ≃L[ℝ] OrbitSpace.Model5`) preserving smoothness,
   Lorentzian metric, Levi-Civita connection, Ricci flatness (`Ric = 0`), and the three
   commuting intrinsic Killing fields `(T, Φ₁, Φ₂)`.
2. Basis-independent squared twist scalar `twistSq S i p = (ω_i(p)(B))² / (-det G_B)` for any
   tangent basis `B`, evaluated in point-normal extensions `NormalFrame.exists_normal_extension`
   to prove `mfderiv (twistSq S i) p = 0` via `OrbitSpace.vacuum_circularity_twist_deriv_zero`.
3. Vanishing at the asymptotic axis point `S.endChart ![0, 0, 0, S.R_end + 1, 0] ∈ S.exterior`,
   yielding global 5-form vanishing `exterior_circularity_fiveForm_zero` on all of `S.exterior`.
4. Pullback of `S.g` along any local regular 2D slice `σ : Plane → S.M` to `twistedMetric q G conn`
   with positive-definite `q`, flatness of `conn` (`flat_connection_of_circularity_involutivity`),
   and local smooth block-diagonal splitting (`local_circular_splitting`) via
   `Bridges.circularity_to_blockMetric_splitting`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Bundle Filter Matrix Set Topology
open scoped Classical ContDiff Manifold BigOperators Matrix

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace
open TruthMines.Results.VacuumBlackLensNonexistence.Bridges
open TruthMines.Results.VacuumBlackLensNonexistence.WeylMap
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-! ## Section 1: Model-Space Transport `M5 S` (`Coord5 ≃L[ℝ] Model5`) -/

/-- The canonical continuous linear equivalence `Coord5 ≃L[ℝ] OrbitSpace.Model5`. -/
def coord5ToModel5 : Coord5 ≃L[ℝ] OrbitSpace.Model5 :=
  (EuclideanSpace.equiv (Fin 5) ℝ).symm

/-- Copy of `S.M` carrying the `OrbitSpace.Model5`-modeled smooth manifold structure obtained
by post-composing every chart with `coord5ToModel5`. -/
structure M5 (S : SmoothVacuumBlackHoleExterior) : Type where
  val : S.M

namespace M5

variable (S : SmoothVacuumBlackHoleExterior)

instance : TopologicalSpace (M5 S) :=
  TopologicalSpace.induced M5.val S.topM

def equivHomeo : M5 S ≃ₜ S.M where
  toFun := M5.val
  invFun := M5.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : T2Space (M5 S) :=
  (equivHomeo S).isEmbedding.t2Space

/-- Transport a chart on `S.M` to a `Model5`-chart on `M5 S`. -/
def transportChart (c : OpenPartialHomeomorph S.M Coord5) :
    OpenPartialHomeomorph (M5 S) OrbitSpace.Model5 :=
  ((equivHomeo S).toOpenPartialHomeomorph.trans c).trans
    coord5ToModel5.toHomeomorph.toOpenPartialHomeomorph

instance : ChartedSpace OrbitSpace.Model5 (M5 S) where
  atlas := transportChart S '' atlas Coord5 S.M
  chartAt p := transportChart S (chartAt Coord5 p.val)
  mem_chart_source p := by
    simp [transportChart, equivHomeo, mem_chart_source]
  chart_mem_atlas p := ⟨chartAt Coord5 p.val, chart_mem_atlas Coord5 p.val, rfl⟩

instance : IsManifold 𝓘(ℝ, OrbitSpace.Model5) ∞ (M5 S) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, OrbitSpace.Model5) ∞ (M5 S) ?_
  intro e₁ e₂ he₁ he₂
  rcases he₁ with ⟨c₁, hc₁, rfl⟩
  rcases he₂ with ⟨c₂, hc₂, rfl⟩
  have hcompat : (c₁.symm.trans c₂) ∈ contDiffGroupoid ∞ 𝓘(ℝ, Coord5) :=
    HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, Coord5)) hc₁ hc₂
  have hdiff : ContDiffOn ℝ ∞ (c₁.symm.trans c₂) (c₁.symm.trans c₂).source := by
    simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hcompat.1
  have hcomp_eq : ((transportChart S c₁).symm.trans (transportChart S c₂) :
      OrbitSpace.Model5 → OrbitSpace.Model5) =
      coord5ToModel5 ∘ (c₁.symm.trans c₂) ∘ coord5ToModel5.symm := by
    funext x; rfl
  have hsrc : ((transportChart S c₁).symm.trans (transportChart S c₂)).source =
      coord5ToModel5.symm ⁻¹' (c₁.symm.trans c₂).source := by
    ext x
    simp [transportChart, equivHomeo]
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id_eq, id_eq, range_id, inter_univ]
  rw [hcomp_eq, hsrc]
  exact coord5ToModel5.contDiff.comp_contDiffOn
    (hdiff.comp coord5ToModel5.symm.contDiff.contDiffOn (fun x hx => hx))

theorem val_contMDiff :
    ContMDiff 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) ∞ (M5.val : M5 S → S.M) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨(equivHomeo S).continuous.continuousAt, ?_⟩
  have heq : (extChartAt 𝓘(ℝ, Coord5) p.val ∘ M5.val ∘ (extChartAt 𝓘(ℝ, OrbitSpace.Model5) p).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, OrbitSpace.Model5) p p)]
      (coord5ToModel5.symm : OrbitSpace.Model5 → Coord5) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, OrbitSpace.Model5)) p).mem_nhds
      (mem_extChartAt_target p)] with y hy
    change chartAt Coord5 p.val ((chartAt Coord5 p.val).symm (coord5ToModel5.symm y)) = coord5ToModel5.symm y
    have hy' : coord5ToModel5.symm y ∈ (chartAt Coord5 p.val).target := by
      have hy1 : y ∈ (chartAt OrbitSpace.Model5 p).target := by
        simpa [extChartAt_target] using hy
      change y ∈ (transportChart S (chartAt Coord5 p.val)).target at hy1
      simpa [transportChart, equivHomeo] using hy1
    exact (chartAt Coord5 p.val).right_inv hy'
  exact (coord5ToModel5.symm.contDiff.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq
    (heq.filter_mono nhdsWithin_le_nhds) (by
      change chartAt Coord5 p.val ((chartAt Coord5 p.val).symm (coord5ToModel5.symm (coord5ToModel5 (chartAt Coord5 p.val p.val)))) =
        coord5ToModel5.symm (coord5ToModel5 (chartAt Coord5 p.val p.val))
      rw [coord5ToModel5.symm_apply_apply, (chartAt Coord5 p.val).right_inv
        ((chartAt Coord5 p.val).map_source (mem_chart_source Coord5 p.val))])

theorem mk_contMDiff :
    ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) ∞ (M5.mk : S.M → M5 S) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨(equivHomeo S).symm.continuous.continuousAt, ?_⟩
  have heq : (extChartAt 𝓘(ℝ, OrbitSpace.Model5) (M5.mk p) ∘ M5.mk ∘ (extChartAt 𝓘(ℝ, Coord5) p).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, Coord5) p p)]
      (coord5ToModel5 : Coord5 → OrbitSpace.Model5) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, Coord5)) p).mem_nhds
      (mem_extChartAt_target p)] with y hy
    have hy' : y ∈ (chartAt Coord5 p).target := by
      simpa [extChartAt_target] using hy
    change coord5ToModel5 (chartAt Coord5 p ((chartAt Coord5 p).symm y)) = coord5ToModel5 y
    rw [(chartAt Coord5 p).right_inv hy']
  exact (coord5ToModel5.contDiff.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq
    (heq.filter_mono nhdsWithin_le_nhds) (by
      change coord5ToModel5 (chartAt Coord5 p ((chartAt Coord5 p).symm (chartAt Coord5 p p))) =
        coord5ToModel5 (chartAt Coord5 p p)
      rw [(chartAt Coord5 p).right_inv ((chartAt Coord5 p).map_source (mem_chart_source Coord5 p))])

theorem mfderiv_val_comp_mk (p : S.M) :
    (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (M5.val : M5 S → S.M) (M5.mk p)).comp
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) (M5.mk : S.M → M5 S) p) =
    ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Coord5) p) := by
  rw [← mfderiv_comp p ((val_contMDiff S).mdifferentiable (by simp) _)
    ((mk_contMDiff S).mdifferentiable (by simp) _)]
  change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) id p = _
  exact mfderiv_id

theorem mfderiv_mk_comp_val (p : M5 S) :
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) (M5.mk : S.M → M5 S) p.val).comp
      (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (M5.val : M5 S → S.M) p) =
    ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, OrbitSpace.Model5) p) := by
  rw [← mfderiv_comp p ((mk_contMDiff S).mdifferentiable (by simp) _)
    ((val_contMDiff S).mdifferentiable (by simp) _)]
  change mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5) id p = _
  exact mfderiv_id

/-- Pulled-back Lorentzian metric on `M5 S`. -/
def g5 : LorentzianMetric 𝓘(ℝ, OrbitSpace.Model5) (M5 S) where
  form p := (S.g.form p.val).bilinearComp
    (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) M5.val p)
    (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) M5.val p)
  smooth_form := by
    intro p
    rw [Bundle.contMDiffAt_section]
    let t := trivializationAt OrbitSpace.Model5 (TangentSpace 𝓘(ℝ, OrbitSpace.Model5)) p
    let u := trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p.val
    let C : M5 S → Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ := fun q =>
      ContinuousLinearMap.inCoordinates Coord5 (TangentSpace 𝓘(ℝ, Coord5))
        (Coord5 →L[ℝ] ℝ) (fun r : S.M => TangentSpace 𝓘(ℝ, Coord5) r →L[ℝ] ℝ)
        p.val q.val p.val q.val (S.g.form q.val)
    let L : M5 S → OrbitSpace.Model5 →L[ℝ] Coord5 :=
      inTangentCoordinates 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) id M5.val
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) M5.val) p
    have hC : ContMDiffAt 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ) ∞ C p :=
      (((contMDiffAt_hom_bundle _).mp (S.g.smooth_form p.val)).2).comp p (val_contMDiff S).contMDiffAt
    have hL : ContMDiffAt 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, OrbitSpace.Model5 →L[ℝ] Coord5) ∞ L p :=
      (val_contMDiff S).contMDiffAt.mfderiv_const (m := ∞) (by simp)
    let flip₁ : (OrbitSpace.Model5 →L[ℝ] Coord5 →L[ℝ] ℝ) →L[ℝ]
        (Coord5 →L[ℝ] OrbitSpace.Model5 →L[ℝ] ℝ) :=
      (ContinuousLinearMap.flipₗᵢ ℝ OrbitSpace.Model5 Coord5 ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    let flip₂ : (OrbitSpace.Model5 →L[ℝ] OrbitSpace.Model5 →L[ℝ] ℝ) →L[ℝ]
        (OrbitSpace.Model5 →L[ℝ] OrbitSpace.Model5 →L[ℝ] ℝ) :=
      (ContinuousLinearMap.flipₗᵢ ℝ OrbitSpace.Model5 OrbitSpace.Model5 ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    have hflip₁ : ∀ x, ContMDiffAt 𝓘(ℝ, OrbitSpace.Model5 →L[ℝ] Coord5 →L[ℝ] ℝ)
        𝓘(ℝ, Coord5 →L[ℝ] OrbitSpace.Model5 →L[ℝ] ℝ) ∞ flip₁ x := fun x =>
      (show ContDiff ℝ ∞ (fun y => flip₁ y) by fun_prop).contDiffAt.contMDiffAt
    have hflip₂ : ∀ x, ContMDiffAt 𝓘(ℝ, OrbitSpace.Model5 →L[ℝ] OrbitSpace.Model5 →L[ℝ] ℝ)
        𝓘(ℝ, OrbitSpace.Model5 →L[ℝ] OrbitSpace.Model5 →L[ℝ] ℝ) ∞ flip₂ x := fun x =>
      (show ContDiff ℝ ∞ (fun y => flip₂ y) by fun_prop).contDiffAt.contMDiffAt
    have hbc : ContMDiffAt 𝓘(ℝ, OrbitSpace.Model5)
        𝓘(ℝ, OrbitSpace.Model5 →L[ℝ] OrbitSpace.Model5 →L[ℝ] ℝ) ∞
        (fun q => (C q).bilinearComp (L q) (L q)) p := by
      have h1 := hC.clm_comp hL
      have h2 := (hflip₁ _).comp p h1
      have h3 := h2.clm_comp hL
      exact (hflip₂ _).comp p h3
    refine hbc.congr_of_eventuallyEq ?_
    filter_upwards [t.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt OrbitSpace.Model5 (TangentSpace 𝓘(ℝ, OrbitSpace.Model5)) p),
      (val_contMDiff S).continuous.continuousAt.eventually
        (u.open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p.val))] with q hq hu
    ext a b
    change (ContinuousLinearMap.inCoordinates OrbitSpace.Model5 (TangentSpace 𝓘(ℝ, OrbitSpace.Model5))
      (OrbitSpace.Model5 →L[ℝ] ℝ) (fun r : M5 S => TangentSpace 𝓘(ℝ, OrbitSpace.Model5) r →L[ℝ] ℝ)
      p q p q ((S.g.form q.val).bilinearComp
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) M5.val q)
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) M5.val q))) a b = _
    rw [inCoordinates_apply_eq₂ hq hq (show q ∈ (trivializationAt ℝ (fun _ : M5 S => ℝ) p).baseSet from trivial)]
    simp only [C, ContinuousLinearMap.bilinearComp_apply]
    rw [inCoordinates_apply_eq₂ hu hu
      (show q.val ∈ (trivializationAt ℝ (fun _ : S.M => ℝ) p.val).baseSet from trivial)]
    let eJ := t.continuousLinearEquivAt ℝ q hq
    let eI := u.continuousLinearEquivAt ℝ q.val hu
    have hl : ∀ v : OrbitSpace.Model5, L q v =
        eI (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) M5.val q (eJ.symm v)) := fun v => by
      unfold L inTangentCoordinates
      change (ContinuousLinearMap.inCoordinates OrbitSpace.Model5 (TangentSpace 𝓘(ℝ, OrbitSpace.Model5))
        Coord5 (TangentSpace 𝓘(ℝ, Coord5)) p q p.val q.val
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) M5.val q)) v = _
      rw [ContinuousLinearMap.inCoordinates_eq hq hu]; rfl
    rw [hl a, hl b]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
    have tj : ∀ v : OrbitSpace.Model5, t.symm q v = eJ.symm v := fun v => by
      rw [← Trivialization.symmL_apply (R := ℝ) t hq,
        ← Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) t hq]; rfl
    have ti : ∀ v : Coord5, u.symm q.val v = eI.symm v := fun v => by
      rw [← Trivialization.symmL_apply (R := ℝ) u hu,
        ← Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) u hu]; rfl
    rw [tj, tj, ti, ti, eI.symm_apply_apply, eI.symm_apply_apply]
  symmetric p u v := S.g.symmetric p.val _ _
  nondegenerate p u v h := by
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) M5.val p) :=
      Function.LeftInverse.injective (fun w => by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T w) (mfderiv_mk_comp_val S p))
    have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) M5.val p) :=
      Function.RightInverse.surjective (fun w => by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T w) (mfderiv_val_comp_mk S p.val))
    apply hinj
    apply S.g.eq_of_form_eq
    intro w
    obtain ⟨z, rfl⟩ := hsurj w
    exact congrArg (fun K : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) p →L[ℝ] ℝ => K z) h
  index_one p := by
    obtain ⟨t, ht, hpos⟩ := S.g.index_one p.val
    let t5 := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) M5.mk p.val t
    have hpush : mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) M5.val p t5 = t := by
      simpa [t5, ContinuousLinearMap.comp_apply] using congrArg (fun T => T t) (mfderiv_val_comp_mk S p.val)
    refine ⟨t5, ?_, fun u hu hunz => ?_⟩
    · change S.g.form p.val (mfderiv _ _ M5.val p t5) (mfderiv _ _ M5.val p t5) = -1
      rw [hpush]; exact ht
    · change 0 < S.g.form p.val (mfderiv _ _ M5.val p u) (mfderiv _ _ M5.val p u)
      apply hpos
      · change S.g.form p.val (mfderiv _ _ M5.val p t5) (mfderiv _ _ M5.val p u) = 0 at hu
        rwa [hpush] at hu
      · intro h0
        apply hunz
        have := congrArg (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) M5.mk p.val) h0
        rw [map_zero] at this
        simpa [ContinuousLinearMap.comp_apply] using
          (congrArg (fun T => T u) (mfderiv_mk_comp_val S p)).symm.trans this

theorem dim_eq : Module.finrank ℝ OrbitSpace.Model5 = Module.finrank ℝ Coord5 := by
  simp [OrbitSpace.Model5, Coord5]

theorem val_metric_isometry (p : M5 S) (u v : TangentSpace 𝓘(ℝ, OrbitSpace.Model5) p) :
    (g5 S).form p u v =
      S.g.form p.val
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) M5.val p u)
        (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) M5.val p v) := rfl

theorem mfderiv_val_isInvertible (p : M5 S) :
    (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) (M5.val : M5 S → S.M) p).IsInvertible :=
  (g5 S).toPseudoRiemannianMetric.mfderiv_isInvertible_of_metric_isometry
    S.g.toPseudoRiemannianMetric M5.val dim_eq (val_metric_isometry S) p

/-- Tangent isomorphism `T_p (M5 S) ≃L[ℝ] T_{p.val} S.M` given by `mfderiv M5.val`. -/
def tangentEquiv (p : M5 S) :
    TangentSpace 𝓘(ℝ, OrbitSpace.Model5) p ≃L[ℝ] TangentSpace 𝓘(ℝ, Coord5) p.val :=
  { toFun := mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) M5.val p
    invFun := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) M5.mk p.val
    map_add' := map_add _
    map_smul' := map_smul _
    left_inv := fun v => by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T v) (mfderiv_mk_comp_val S p)
    right_inv := fun v => by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T v) (mfderiv_val_comp_mk S p.val)
    continuous_toFun := (mfderiv 𝓘(ℝ, OrbitSpace.Model5) 𝓘(ℝ, Coord5) M5.val p).continuous
    continuous_invFun := (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, OrbitSpace.Model5) M5.mk p.val).continuous }

end M5

/-! ## Section 2: Levi-Civita Connection, Vacuum, and Lifted Killing Fields on `M5 S` -/

abbrev I₅ : ModelWithCorners ℝ OrbitSpace.Model5 OrbitSpace.Model5 := 𝓘(ℝ, OrbitSpace.Model5)
abbrev IC₅ : ModelWithCorners ℝ Coord5 Coord5 := 𝓘(ℝ, Coord5)

/-- The three Killing vector fields `![S.T, S.Φ₁, S.Φ₂]` on `S.M`. -/
def killingFieldM (S : SmoothVacuumBlackHoleExterior) :
    Fin 3 → PseudoRiemannianMetric.TangentField IC₅ S.M :=
  ![S.T, S.Φ₁, S.Φ₂]

theorem killingFieldM_smooth (S : SmoothVacuumBlackHoleExterior) (r : Fin 3) :
    ContMDiff IC₅ IC₅.tangent ∞ (T% (killingFieldM S r)) := by
  fin_cases r
  · exact T_smooth S
  · exact Φ₁_smooth S
  · exact Φ₂_smooth S

theorem killingFieldM_killing (S : SmoothVacuumBlackHoleExterior) (r : Fin 3) :
    S.g.toPseudoRiemannianMetric.IsIntrinsicKillingOn (killingFieldM S r) Set.univ := by
  fin_cases r
  · exact S.T_killing
  · exact S.Φ₁_killing
  · exact S.Φ₂_killing

/-- Chosen Levi-Civita connection on `(M5 S, M5.g5 S)`. -/
def D5 (S : SmoothVacuumBlackHoleExterior) :
    CovariantDerivative I₅ OrbitSpace.Model5 (TangentSpace I₅ : M5 S → Type _) :=
  Classical.choose (AtlasConnection.existsCompatibleTorsionFree (M5.g5 S).toPseudoRiemannianMetric)

theorem D5_compatible (S : SmoothVacuumBlackHoleExterior) :
    (M5.g5 S).toPseudoRiemannianMetric.Compatible (D5 S) :=
  (Classical.choose_spec
    (AtlasConnection.existsCompatibleTorsionFree (M5.g5 S).toPseudoRiemannianMetric)).1

theorem D5_torsion (S : SmoothVacuumBlackHoleExterior) :
    (D5 S).torsion = 0 :=
  (Classical.choose_spec
    (AtlasConnection.existsCompatibleTorsionFree (M5.g5 S).toPseudoRiemannianMetric)).2

theorem D5_smooth (S : SmoothVacuumBlackHoleExterior) :
    ∀ U : Set (M5 S), IsOpen U → ContMDiffCovariantDerivativeOn OrbitSpace.Model5 ∞ (D5 S).toFun U :=
  (M5.g5 S).toPseudoRiemannianMetric.compatible_torsionFree_smooth (D5 S)
    (D5_compatible S) (D5_torsion S)

/-- Pull back a vector field from `S.M` to `M5 S` along `M5.val`. -/
def pullField5 (S : SmoothVacuumBlackHoleExterior)
    (W : PseudoRiemannianMetric.TangentField IC₅ S.M) :
    PseudoRiemannianMetric.TangentField I₅ (M5 S) :=
  VectorField.mpullback I₅ IC₅ (M5.val : M5 S → S.M) W

theorem mfderiv_val_pullField5 (S : SmoothVacuumBlackHoleExterior)
    (W : PseudoRiemannianMetric.TangentField IC₅ S.M) (q : M5 S) :
    mfderiv I₅ IC₅ M5.val q (pullField5 S W q) = W q.val :=
  (M5.mfderiv_val_isInvertible S q).self_apply_inverse (W q.val)

theorem pullField5_eq_mfderiv_mk (S : SmoothVacuumBlackHoleExterior)
    (W : PseudoRiemannianMetric.TangentField IC₅ S.M) (q : M5 S) :
    pullField5 S W q = mfderiv IC₅ I₅ M5.mk q.val (W q.val) := by
  have h1 := congrArg (fun v => mfderiv IC₅ I₅ M5.mk q.val v) (mfderiv_val_pullField5 S W q)
  have h2 := congrArg (fun T => T (pullField5 S W q)) (M5.mfderiv_mk_comp_val S q)
  simpa using h2.symm.trans h1

theorem pullField5_contMDiffAt (S : SmoothVacuumBlackHoleExterior)
    {W : PseudoRiemannianMetric.TangentField IC₅ S.M} {q : M5 S}
    (hW : ContMDiffAt IC₅ IC₅.tangent ∞ (T% W) q.val) :
    ContMDiffAt I₅ I₅.tangent ∞ (T% (pullField5 S W)) q := by
  have heq : (T% (pullField5 S W)) = tangentMap IC₅ I₅ M5.mk ∘ (T% W) ∘ M5.val := by
    funext r
    exact TotalSpace.ext rfl (heq_of_eq (pullField5_eq_mfderiv_mk S W r))
  rw [heq]
  have hmk_tm : ContMDiff IC₅.tangent I₅.tangent ∞ (tangentMap IC₅ I₅ M5.mk) :=
    (M5.mk_contMDiff S).contMDiff_tangentMap (by simp)
  exact (hmk_tm _).comp q (hW.comp q (M5.val_contMDiff S q))

theorem pullField5_contMDiffOn (S : SmoothVacuumBlackHoleExterior)
    {W : PseudoRiemannianMetric.TangentField IC₅ S.M} {V : Set S.M} (hV : IsOpen V)
    (hW : ContMDiffOn IC₅ IC₅.tangent ∞ (T% W) V) :
    ContMDiffOn I₅ I₅.tangent ∞ (T% (pullField5 S W)) (M5.val ⁻¹' V) := fun _ hq =>
  (pullField5_contMDiffAt S (hW.contMDiffAt (hV.mem_nhds hq))).contMDiffWithinAt

theorem pullField5_contMDiff (S : SmoothVacuumBlackHoleExterior)
    {W : PseudoRiemannianMetric.TangentField IC₅ S.M}
    (hW : ContMDiff IC₅ IC₅.tangent ∞ (T% W)) :
    ContMDiff I₅ I₅.tangent ∞ (T% (pullField5 S W)) := fun q =>
  pullField5_contMDiffAt S (hW q.val)

theorem D5_intertwine (S : SmoothVacuumBlackHoleExterior)
    (D_M : CovariantDerivative IC₅ Coord5 (TangentSpace IC₅ : S.M → Type _))
    (hcM : S.g.toPseudoRiemannianMetric.Compatible D_M) (htM : D_M.torsion = 0)
    (W : PseudoRiemannianMetric.TangentField IC₅ S.M) {q : M5 S}
    (hW : MDifferentiableAt IC₅ IC₅.tangent (T% W) q.val) (v : TangentSpace I₅ q) :
    mfderiv I₅ IC₅ M5.val q (D5 S (pullField5 S W) q v) =
      D_M W q.val (mfderiv I₅ IC₅ M5.val q v) :=
  (M5.g5 S).toPseudoRiemannianMetric.covariantDerivative_mpullback_of_metric_isometry
    S.g.toPseudoRiemannianMetric M5.val M5.dim_eq (M5.val_metric_isometry S)
    (M5.val_contMDiff S) (D5 S) D_M (D5_compatible S) (D5_torsion S) hcM htM q W hW v

theorem D5_curvature_intertwine (S : SmoothVacuumBlackHoleExterior)
    (D_M : CovariantDerivative IC₅ Coord5 (TangentSpace IC₅ : S.M → Type _))
    (hcM : S.g.toPseudoRiemannianMetric.Compatible D_M) (htM : D_M.torsion = 0)
    (hsM : ∀ U : Set S.M, IsOpen U → ContMDiffCovariantDerivativeOn Coord5 ∞ D_M.toFun U)
    (p : M5 S) (u v w : TangentSpace I₅ p) :
    mfderiv I₅ IC₅ M5.val p (curvatureTensor (D5 S) (D5_smooth S) (D5_torsion S) p u v w) =
      curvatureTensor D_M hsM htM p.val
        (mfderiv I₅ IC₅ M5.val p u)
        (mfderiv I₅ IC₅ M5.val p v)
        (mfderiv I₅ IC₅ M5.val p w) := by
  let X := FiberBundle.extend Coord5 (mfderiv I₅ IC₅ M5.val p u)
  let Y := FiberBundle.extend Coord5 (mfderiv I₅ IC₅ M5.val p v)
  let Z := FiberBundle.extend Coord5 (mfderiv I₅ IC₅ M5.val p w)
  obtain ⟨sX, hsX, hsmX⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) IC₅ Coord5 (mfderiv I₅ IC₅ M5.val p u)
  obtain ⟨sY, hsY, hsmY⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) IC₅ Coord5 (mfderiv I₅ IC₅ M5.val p v)
  obtain ⟨sZ, hsZ, hsmZ⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) IC₅ Coord5 (mfderiv I₅ IC₅ M5.val p w)
  let V : Set S.M := interior sX ∩ interior sY ∩ interior sZ
  have hVo : IsOpen V := (isOpen_interior.inter isOpen_interior).inter isOpen_interior
  have hpV : p.val ∈ V := ⟨⟨mem_interior_iff_mem_nhds.mpr hsX, mem_interior_iff_mem_nhds.mpr hsY⟩,
    mem_interior_iff_mem_nhds.mpr hsZ⟩
  have hX : ContMDiffOn IC₅ IC₅.tangent ∞ (T% X) V :=
    hsmX.mono (fun _ h => interior_subset h.1.1)
  have hY : ContMDiffOn IC₅ IC₅.tangent ∞ (T% Y) V :=
    hsmY.mono (fun _ h => interior_subset h.1.2)
  have hZ : ContMDiffOn IC₅ IC₅.tangent ∞ (T% Z) V :=
    hsmZ.mono (fun _ h => interior_subset h.2)
  let U : Set (M5 S) := M5.val ⁻¹' V
  have hUo : IsOpen U := hVo.preimage (M5.val_contMDiff S).continuous
  have hpU : p ∈ U := hpV
  let X5 := pullField5 S X
  let Y5 := pullField5 S Y
  let Z5 := pullField5 S Z
  have hX5 : ContMDiffOn I₅ I₅.tangent ∞ (T% X5) U := pullField5_contMDiffOn S hVo hX
  have hY5 : ContMDiffOn I₅ I₅.tangent ∞ (T% Y5) U := pullField5_contMDiffOn S hVo hY
  have hZ5 : ContMDiffOn I₅ I₅.tangent ∞ (T% Z5) U := pullField5_contMDiffOn S hVo hZ
  have hX5p : X5 p = u := by
    apply (M5.mfderiv_val_isInvertible S p).injective
    rw [mfderiv_val_pullField5]; exact FiberBundle.extend_apply_self Coord5 _
  have hY5p : Y5 p = v := by
    apply (M5.mfderiv_val_isInvertible S p).injective
    rw [mfderiv_val_pullField5]; exact FiberBundle.extend_apply_self Coord5 _
  have hZ5p : Z5 p = w := by
    apply (M5.mfderiv_val_isInvertible S p).injective
    rw [mfderiv_val_pullField5]; exact FiberBundle.extend_apply_self Coord5 _
  rw [← hX5p, ← hY5p, ← hZ5p,
      curvatureTensor_apply (D5 S) (D5_smooth S) (D5_torsion S) hUo hpU X5 Y5 Z5 hX5 hY5 hZ5]
  have hXp : X p.val = mfderiv I₅ IC₅ M5.val p u := FiberBundle.extend_apply_self Coord5 _
  have hYp : Y p.val = mfderiv I₅ IC₅ M5.val p v := FiberBundle.extend_apply_self Coord5 _
  have hZp : Z p.val = mfderiv I₅ IC₅ M5.val p w := FiberBundle.extend_apply_self Coord5 _
  rw [hX5p, hY5p, hZ5p, ← hXp, ← hYp, ← hZp,
      curvatureTensor_apply D_M hsM htM hVo hpV X Y Z hX hY hZ]
  -- Compare each of the three terms in `curvature`
  have halong : ∀ (A : PseudoRiemannianMetric.TangentField IC₅ S.M),
      ContMDiffOn IC₅ IC₅.tangent ∞ (T% A) V →
      ∀ᶠ q in 𝓝 p, along (D5 S) (pullField5 S A) Z5 q = pullField5 S (along D_M A Z) q := by
    intro A _
    filter_upwards [hUo.mem_nhds hpU] with q hq
    apply (M5.mfderiv_val_isInvertible S q).injective
    rw [mfderiv_val_pullField5]
    change mfderiv I₅ IC₅ M5.val q (D5 S Z5 q (pullField5 S A q)) = D_M Z q.val (A q.val)
    rw [D5_intertwine S D_M hcM htM Z ((hZ.contMDiffAt (hVo.mem_nhds hq)).mdifferentiableAt (by simp)),
        mfderiv_val_pullField5]
  have hmd_alongM : ∀ (A : PseudoRiemannianMetric.TangentField IC₅ S.M),
      ContMDiffOn IC₅ IC₅.tangent ∞ (T% A) V →
      MDifferentiableAt IC₅ IC₅.tangent (T% (along D_M A Z)) p.val := fun A hA =>
    (covAction_mdifferentiable D_M hVo (hsM V hVo) hpV Z hZ).clm_bundle_apply
      ((hA.contMDiffAt (hVo.mem_nhds hpV)).mdifferentiableAt (by simp))
  have hmd_along5 : ∀ (A : PseudoRiemannianMetric.TangentField IC₅ S.M),
      ContMDiffOn IC₅ IC₅.tangent ∞ (T% A) V →
      MDifferentiableAt I₅ I₅.tangent (T% (along (D5 S) (pullField5 S A) Z5)) p := fun A hA =>
    (covAction_mdifferentiable (D5 S) hUo (D5_smooth S U hUo) hpU Z5 hZ5).clm_bundle_apply
      (((pullField5_contMDiffOn S hVo hA).contMDiffAt (hUo.mem_nhds hpU)).mdifferentiableAt (by simp))
  have hterm : ∀ (A B : PseudoRiemannianMetric.TangentField IC₅ S.M),
      ContMDiffOn IC₅ IC₅.tangent ∞ (T% A) V → ContMDiffOn IC₅ IC₅.tangent ∞ (T% B) V →
      mfderiv I₅ IC₅ M5.val p (D5 S (along (D5 S) (pullField5 S A) Z5) p (pullField5 S B p)) =
        D_M (along D_M A Z) p.val (B p.val) := by
    intro A B hA _
    have hmd_pb : MDifferentiableAt I₅ I₅.tangent (T% (pullField5 S (along D_M A Z))) p :=
      (hmd_alongM A hA).mpullback_vectorField (M5.val_contMDiff S p) (M5.mfderiv_val_isInvertible S p) (by simp)
    have heq_D : D5 S (along (D5 S) (pullField5 S A) Z5) p = D5 S (pullField5 S (along D_M A Z)) p :=
      (D5 S).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (hmd_along5 A hA) hmd_pb Filter.univ_mem (halong A hA)
    rw [heq_D, D5_intertwine S D_M hcM htM (along D_M A Z) (hmd_alongM A hA), mfderiv_val_pullField5]
  have hbr : mfderiv I₅ IC₅ M5.val p (D5 S Z5 p (VectorField.mlieBracket I₅ X5 Y5 p)) =
      D_M Z p.val (VectorField.mlieBracket IC₅ X Y p.val) := by
    rw [D5_intertwine S D_M hcM htM Z ((hZ.contMDiffAt (hVo.mem_nhds hpV)).mdifferentiableAt (by simp))]
    congr 1
    have : IsManifold I₅ (minSmoothness ℝ 2) (M5 S) := by
      simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I₅ 2 (M5 S))
    have : IsManifold IC₅ (minSmoothness ℝ 2) S.M := by
      simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold IC₅ 2 S.M)
    have hpb_br : pullField5 S (VectorField.mlieBracket IC₅ X Y) p =
        VectorField.mlieBracket I₅ X5 Y5 p :=
      VectorField.mpullback_mlieBracket (I := I₅) (I' := IC₅)
        ((hX.contMDiffAt (hVo.mem_nhds hpV)).mdifferentiableAt (by simp))
        ((hY.contMDiffAt (hVo.mem_nhds hpV)).mdifferentiableAt (by simp))
        (M5.val_contMDiff S p) (by simp)
    rw [← hpb_br, mfderiv_val_pullField5]
  dsimp only [curvature, along, Pi.sub_apply]
  rw [map_sub, map_sub, hterm Y X hY hX, hterm X Y hX hY, hbr]

/-- Vacuum Ricci flatness transferred to `(M5 S, D5 S)`. -/
theorem D5_ricci_zero (S : SmoothVacuumBlackHoleExterior) (p : M5 S)
    (u v : TangentSpace I₅ p) :
    ricciTensor (D5 S) (D5_smooth S) (D5_torsion S) p u v = 0 := by
  obtain ⟨D_M, hcM, htM, hsM, hVacM⟩ := S.vacuum
  let e := M5.tangentEquiv S p
  let op5 : TangentSpace I₅ p →ₗ[ℝ] TangentSpace I₅ p :=
    (((curvatureTensor (D5 S) (D5_smooth S) (D5_torsion S) p).flip v).flip u).toLinearMap
  let opM : TangentSpace IC₅ p.val →ₗ[ℝ] TangentSpace IC₅ p.val :=
    (((curvatureTensor D_M hsM htM p.val).flip (e v)).flip (e u)).toLinearMap
  have hconj : e.toLinearEquiv.conj op5 = opM := by
    apply LinearMap.ext; intro z
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [LinearEquiv.conj_apply]
    change e (curvatureTensor (D5 S) (D5_smooth S) (D5_torsion S) p (e.symm (e w)) v u) =
      curvatureTensor D_M hsM htM p.val (e w) (e v) (e u)
    rw [e.symm_apply_apply]
    exact D5_curvature_intertwine S D_M hcM htM hsM p w v u
  change LinearMap.trace ℝ (TangentSpace I₅ p) op5 = 0
  rw [← LinearMap.trace_conj' op5 e.toLinearEquiv, hconj]
  change ricciTensor D_M hsM htM p.val (e u) (e v) = 0
  rw [hVacM p.val]; rfl

/-- The three lifted commuting Killing fields `K5 S : Fin 3 → Field5` on `M5 S`. -/
def K5 (S : SmoothVacuumBlackHoleExterior) (r : Fin 3) :
    PseudoRiemannianMetric.TangentField I₅ (M5 S) :=
  pullField5 S (killingFieldM S r)

theorem K5_smooth (S : SmoothVacuumBlackHoleExterior) (r : Fin 3) :
    ContMDiff I₅ I₅.tangent ∞ (T% (K5 S r)) :=
  pullField5_contMDiff S (killingFieldM_smooth S r)

theorem K5_killing (S : SmoothVacuumBlackHoleExterior) (r : Fin 3) :
    (M5.g5 S).toPseudoRiemannianMetric.IsIntrinsicKillingOn (K5 S r) Set.univ := by
  obtain ⟨D_M, hcM, htM, _, _⟩ := S.vacuum
  have hmd5 : ∀ q ∈ (Set.univ : Set (M5 S)), MDifferentiableAt I₅ I₅.tangent (T% (K5 S r)) q :=
    fun q _ => (K5_smooth S r q).mdifferentiableAt (by simp)
  have hmdM : ∀ q ∈ (Set.univ : Set S.M), MDifferentiableAt IC₅ IC₅.tangent (T% (killingFieldM S r)) q :=
    fun q _ => (killingFieldM_smooth S r q).mdifferentiableAt (by simp)
  rw [(M5.g5 S).toPseudoRiemannianMetric.isIntrinsicKillingOn_iff_deformation (D5 S)
      (D5_compatible S) (D5_torsion S) (K5 S r) Set.univ hmd5]
  have hdefM := (S.g.toPseudoRiemannianMetric.isIntrinsicKillingOn_iff_deformation D_M hcM htM
    (killingFieldM S r) Set.univ hmdM).mp (killingFieldM_killing S r)
  intro q _
  ext u v
  change (M5.g5 S).form q (D5 S (K5 S r) q u) v + (M5.g5 S).form q (D5 S (K5 S r) q v) u = 0
  simp only [K5]
  rw [M5.val_metric_isometry, M5.val_metric_isometry,
      D5_intertwine S D_M hcM htM (killingFieldM S r) (hmdM q.val trivial) u,
      D5_intertwine S D_M hcM htM (killingFieldM S r) (hmdM q.val trivial) v]
  simpa [PseudoRiemannianMetric.deformation] using
    DFunLike.congr_fun (DFunLike.congr_fun (hdefM q.val trivial)
      (mfderiv I₅ IC₅ M5.val q u)) (mfderiv I₅ IC₅ M5.val q v)

theorem K5_comm (S : SmoothVacuumBlackHoleExterior) (r s : Fin 3) (q : M5 S) :
    D5 S (K5 S s) q (K5 S r q) = D5 S (K5 S r) q (K5 S s q) := by
  obtain ⟨D_M, hcM, htM, _, _⟩ := S.vacuum
  apply (M5.mfderiv_val_isInvertible S q).injective
  simp only [K5]
  rw [D5_intertwine S D_M hcM htM (killingFieldM S s)
        ((killingFieldM_smooth S s q.val).mdifferentiableAt (by simp)),
      D5_intertwine S D_M hcM htM (killingFieldM S r)
        ((killingFieldM_smooth S r q.val).mdifferentiableAt (by simp)),
      mfderiv_val_pullField5, mfderiv_val_pullField5]
  exact killing_comm_covariant S D_M htM r s q.val

/-! ## Section 3: Basis-Independent Twist Scalar & Global Circularity on `S.exterior` -/

/-- Existence of a Lorentzian orthonormal basis (`IsLorentzOrthonormal`) at every `p : M5 S`. -/
theorem exists_lorentzOrthonormal (S : SmoothVacuumBlackHoleExterior) (p : M5 S) :
    ∃ e : Module.Basis (Fin 5) ℝ (TangentSpace I₅ p), IsLorentzOrthonormal (M5.g5 S) p e := by
  obtain ⟨t, ht, hpos⟩ := (M5.g5 S).index_one p
  let W : Submodule ℝ (TangentSpace I₅ p) := LinearMap.ker ((M5.g5 S).form p t).toLinearMap
  have hdimW : Module.finrank ℝ W = 4 := by
    have hsurj : Function.Surjective ((M5.g5 S).form p t).toLinearMap := by
      intro r; refine ⟨(-r) • t, ?_⟩; simp [ht]
    have hkr := LinearMap.finrank_range_add_finrank_ker ((M5.g5 S).form p t).toLinearMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hkr
    have h5 : Module.finrank ℝ (TangentSpace I₅ p) = 5 := by
      change Module.finrank ℝ OrbitSpace.Model5 = 5; simp [OrbitSpace.Model5]
    rw [h5] at hkr
    change 1 + Module.finrank ℝ W = 5 at hkr; omega
  let BW : W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => (M5.g5 S).form p u.1 v.1
          map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by simp }
      map_add' := fun _ _ => by ext _; simp
      map_smul' := fun _ _ => by ext _; simp }
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_of_posDef BW
    (fun u v => (M5.g5 S).symmetric p u.1 v.1)
    (fun v hv => hpos v.1 v.2 (fun h => hv (Subtype.ext h)))
  let b4 : Module.Basis (Fin 4) ℝ W := b.reindex (finCongr hdimW)
  have hb4 : ∀ i j : Fin 4, (M5.g5 S).form p (b4 i).1 (b4 j).1 = if i = j then 1 else 0 := fun i j => by
    simpa [b4, BW] using hb ((finCongr hdimW).symm i) ((finCongr hdimW).symm j)
  let vec : Fin 5 → TangentSpace I₅ p := Fin.cases t (fun i => (b4 i).1)
  have horth : ∀ a b : Fin 5, (M5.g5 S).form p (vec a) (vec b) = if a = b then eta5 a else 0 := by
    intro a b
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · simp [vec, ht, eta5]
    · simp only [vec, Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero j).symm, ↓reduceIte]
      exact (b4 j).2
    · rw [(M5.g5 S).symmetric p]
      simp only [vec, Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte]
      exact (b4 i).2
    · simp [vec, hb4 i j, eta5]
  have hind : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have hpair : (M5.g5 S).form p (∑ k : Fin 5, c k • vec k) (vec a) = 0 := by rw [hc, map_zero]; rfl
    rw [map_sum] at hpair
    simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, _root_.smul_apply,
      smul_eq_mul, horth] at hpair
    rw [Finset.sum_eq_single a] at hpair
    · simp only [↓reduceIte] at hpair
      exact (mul_eq_zero.mp hpair).resolve_right (eta5_ne_zero a)
    · intro k _ hka; simp [hka]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hcard : Fintype.card (Fin 5) = Module.finrank ℝ (TangentSpace I₅ p) := by
    change 5 = Module.finrank ℝ OrbitSpace.Model5; simp [OrbitSpace.Model5]
  let e : Module.Basis (Fin 5) ℝ (TangentSpace I₅ p) :=
    basisOfLinearIndependentOfCardEqFinrank hind hcard
  refine ⟨e, fun a b => ?_⟩
  have hev : ∀ k, e k = vec k := fun k => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hind hcard) k
  rw [hev a, hev b]; exact horth a b

/-- `wedge5` packaged as an `AlternatingMap` in `Fin 5 → V` for linear `α₀, α₁, α₂` and bilinear `F`. -/
def wedge5Alt {V : Type*} [AddCommGroup V] [Module ℝ V]
    (α₀ α₁ α₂ : V →ₗ[ℝ] ℝ) (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    V [⋀^Fin 5]→ₗ[ℝ] ℝ where
  toFun := OrbitSpace.wedge5 α₀ α₁ α₂ (fun u w => F u w)
  map_update_add' := by
    intro _ v k x y
    unfold OrbitSpace.wedge5
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hupd : ∀ (z : V) (a : Fin 5),
        Function.update v k z (σ a) = if a = σ.symm k then z else v (σ a) := by
      intro z a
      by_cases ha : a = σ.symm k
      · subst ha; simp
      · rw [Function.update_of_ne (fun h => ha (by rw [← h, σ.symm_apply_apply]))]; simp [ha]
    simp_rw [hupd]
    generalize σ.symm k = m
    have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
      rcases m with ⟨val, hval⟩
      interval_cases val <;>
        first | (left; rfl) | (right; left; rfl) | (right; right; left; rfl) |
                (right; right; right; left; rfl) | (right; right; right; right; rfl)
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · simp only [↓reduceIte, show (1 : Fin 5) ≠ 0 by omega, show (2 : Fin 5) ≠ 0 by omega,
        show (3 : Fin 5) ≠ 0 by omega, show (4 : Fin 5) ≠ 0 by omega, map_add]; ring
    · simp only [↓reduceIte, show (0 : Fin 5) ≠ 1 by omega, show (2 : Fin 5) ≠ 1 by omega,
        show (3 : Fin 5) ≠ 1 by omega, show (4 : Fin 5) ≠ 1 by omega, map_add]; ring
    · simp only [↓reduceIte, show (0 : Fin 5) ≠ 2 by omega, show (1 : Fin 5) ≠ 2 by omega,
        show (3 : Fin 5) ≠ 2 by omega, show (4 : Fin 5) ≠ 2 by omega, map_add]; ring
    · simp only [↓reduceIte, show (0 : Fin 5) ≠ 3 by omega, show (1 : Fin 5) ≠ 3 by omega,
        show (2 : Fin 5) ≠ 3 by omega, show (4 : Fin 5) ≠ 3 by omega, map_add, LinearMap.add_apply]; ring
    · simp only [↓reduceIte, show (0 : Fin 5) ≠ 4 by omega, show (1 : Fin 5) ≠ 4 by omega,
        show (2 : Fin 5) ≠ 4 by omega, show (3 : Fin 5) ≠ 4 by omega, map_add]; ring
  map_update_smul' := by
    intro _ v k c x
    unfold OrbitSpace.wedge5
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hupd : ∀ (z : V) (a : Fin 5),
        Function.update v k z (σ a) = if a = σ.symm k then z else v (σ a) := by
      intro z a
      by_cases ha : a = σ.symm k
      · subst ha; simp
      · rw [Function.update_of_ne (fun h => ha (by rw [← h, σ.symm_apply_apply]))]; simp [ha]
    simp_rw [hupd]
    generalize σ.symm k = m
    have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
      rcases m with ⟨val, hval⟩
      interval_cases val <;>
        first | (left; rfl) | (right; left; rfl) | (right; right; left; rfl) |
                (right; right; right; left; rfl) | (right; right; right; right; rfl)
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · simp only [↓reduceIte, show (1 : Fin 5) ≠ 0 by omega, show (2 : Fin 5) ≠ 0 by omega,
        show (3 : Fin 5) ≠ 0 by omega, show (4 : Fin 5) ≠ 0 by omega, map_smul, smul_eq_mul]; ring
    · simp only [↓reduceIte, show (0 : Fin 5) ≠ 1 by omega, show (2 : Fin 5) ≠ 1 by omega,
        show (3 : Fin 5) ≠ 1 by omega, show (4 : Fin 5) ≠ 1 by omega, map_smul, smul_eq_mul]; ring
    · simp only [↓reduceIte, show (0 : Fin 5) ≠ 2 by omega, show (1 : Fin 5) ≠ 2 by omega,
        show (3 : Fin 5) ≠ 2 by omega, show (4 : Fin 5) ≠ 2 by omega, map_smul, smul_eq_mul]; ring
    · simp only [↓reduceIte, show (0 : Fin 5) ≠ 3 by omega, show (1 : Fin 5) ≠ 3 by omega,
        show (2 : Fin 5) ≠ 3 by omega, show (4 : Fin 5) ≠ 3 by omega, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    · simp only [↓reduceIte, show (0 : Fin 5) ≠ 4 by omega, show (1 : Fin 5) ≠ 4 by omega,
        show (2 : Fin 5) ≠ 4 by omega, show (3 : Fin 5) ≠ 4 by omega, map_smul, smul_eq_mul]; ring
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    have hswap : OrbitSpace.wedge5 α₀ α₁ α₂ (fun u w => F u w) v =
        - OrbitSpace.wedge5 α₀ α₁ α₂ (fun u w => F u w) v := by
      unfold OrbitSpace.wedge5
      rw [← Finset.sum_neg_distrib]
      refine (Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i j)) _).symm.trans ?_
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap hij]
      have hv_sw : ∀ a : Fin 5, v (Equiv.swap i j a) = v a := fun a => by
        by_cases hai : a = i
        · subst hai; simp [hv]
        · by_cases haj : a = j
          · subst haj; simp [hv]
          · simp [Equiv.swap_apply_of_ne_of_ne hai haj]
      simp only [hv_sw]
      push_cast; ring
    linarith

/-- Global circularity 5-form on `M5 S`. -/
def twistFiveForm (S : SmoothVacuumBlackHoleExterior) (i : Fin 3) (p : M5 S)
    (v : Fin 5 → TangentSpace I₅ p) : ℝ :=
  OrbitSpace.wedge5
    (fun u => (M5.g5 S).form p (K5 S 0 p) u)
    (fun u => (M5.g5 S).form p (K5 S 1 p) u)
    (fun u => (M5.g5 S).form p (K5 S 2 p) u)
    (fun u w => (M5.g5 S).form p (D5 S (K5 S i) p u) w) v

theorem twistFiveForm_change_basis (S : SmoothVacuumBlackHoleExterior) (i : Fin 3) (p : M5 S)
    (b : Module.Basis (Fin 5) ℝ (TangentSpace I₅ p)) (v : Fin 5 → TangentSpace I₅ p) :
    twistFiveForm S i p v =
      (Matrix.of fun a k : Fin 5 => b.repr (v k) a).det * twistFiveForm S i p b := by
  let α₀ : TangentSpace I₅ p →ₗ[ℝ] ℝ := ((M5.g5 S).form p (K5 S 0 p)).toLinearMap
  let α₁ : TangentSpace I₅ p →ₗ[ℝ] ℝ := ((M5.g5 S).form p (K5 S 1 p)).toLinearMap
  let α₂ : TangentSpace I₅ p →ₗ[ℝ] ℝ := ((M5.g5 S).form p (K5 S 2 p)).toLinearMap
  let Fb : TangentSpace I₅ p →ₗ[ℝ] TangentSpace I₅ p →ₗ[ℝ] ℝ :=
    { toFun := fun u => ((M5.g5 S).form p (D5 S (K5 S i) p u)).toLinearMap
      map_add' := fun _ _ => by ext _; simp
      map_smul' := fun _ _ => by ext _; simp }
  let altω := wedge5Alt α₀ α₁ α₂ Fb
  let M : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun a k : Fin 5 => b.repr (v k) a
  change altω v = M.det * altω b
  have hv : ∀ k : Fin 5, v k = ∑ a : Fin 5, M a k • b a := fun k => (b.sum_repr (v k)).symm
  -- Expand multilinearly as a sum over all `g : Fin 5 → Fin 5`
  have hexpand : altω v = ∑ g : Fin 5 → Fin 5, (∏ k : Fin 5, M (g k) k) * altω (b ∘ g) := by
    have hterm : ∀ σ : Equiv.Perm (Fin 5),
        (Equiv.Perm.sign σ : ℝ) * α₀ (v (σ 0)) * α₁ (v (σ 1)) * α₂ (v (σ 2)) *
          Fb (v (σ 3)) (v (σ 4)) =
        ∑ g : Fin 5 → Fin 5, (∏ k : Fin 5, M (g k) k) *
          ((Equiv.Perm.sign σ : ℝ) * α₀ (b (g (σ 0))) * α₁ (b (g (σ 1))) *
            α₂ (b (g (σ 2))) * Fb (b (g (σ 3))) (b (g (σ 4)))) := by
      intro σ
      rw [hv (σ 0), hv (σ 1), hv (σ 2), hv (σ 3), hv (σ 4)]
      simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul]
      let eσ : (Fin 5 → Fin 5) ≃ Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
        { toFun := fun g => (g (σ 4), g (σ 3), g (σ 2), g (σ 1), g (σ 0))
          invFun := fun t k => ![t.2.2.2.2, t.2.2.2.1, t.2.2.1, t.2.1, t.1] (σ.symm k)
          left_inv := fun g => by
            funext k
            dsimp only
            have hk := σ.apply_symm_apply k
            generalize σ.symm k = m at hk ⊢
            rcases m with ⟨val, hval⟩
            interval_cases val <;> exact congrArg g hk
          right_inv := fun ⟨a0, a1, a2, a3, a4⟩ => by
            simp only [σ.symm_apply_apply]; rfl }
      rw [← Equiv.sum_comp eσ.symm]
      simp only [Fintype.sum_prod_type]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ =>
        Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ =>
        Finset.sum_congr rfl fun a4 _ => ?_
      have hprod : ∏ k : Fin 5, M (eσ.symm (a0, a1, a2, a3, a4) k) k =
          M a4 (σ 0) * M a3 (σ 1) * M a2 (σ 2) * M a1 (σ 3) * M a0 (σ 4) := by
        rw [← Equiv.prod_comp σ, Fin.prod_univ_five]
        simp only [eσ, Equiv.coe_fn_symm_mk, σ.symm_apply_apply]
        rfl
      have hvals : eσ.symm (a0, a1, a2, a3, a4) (σ 0) = a4 ∧
          eσ.symm (a0, a1, a2, a3, a4) (σ 1) = a3 ∧
          eσ.symm (a0, a1, a2, a3, a4) (σ 2) = a2 ∧
          eσ.symm (a0, a1, a2, a3, a4) (σ 3) = a1 ∧
          eσ.symm (a0, a1, a2, a3, a4) (σ 4) = a0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [eσ]
      rw [hprod, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2]
      ring
    change OrbitSpace.wedge5 α₀ α₁ α₂ (fun u w => Fb u w) v =
      ∑ g : Fin 5 → Fin 5, (∏ k : Fin 5, M (g k) k) * OrbitSpace.wedge5 α₀ α₁ α₂ (fun u w => Fb u w) (b ∘ g)
    unfold OrbitSpace.wedge5
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    rfl
  rw [hexpand]
  -- Only bijective `g` contribute; for a permutation `τ`, `altω (b ∘ τ) = sign τ * altω b`
  have hperm : ∀ τ : Equiv.Perm (Fin 5), altω (b ∘ τ) = (Equiv.Perm.sign τ : ℝ) * altω b := by
    intro τ
    change OrbitSpace.wedge5 α₀ α₁ α₂ (fun u w => Fb u w) (b ∘ τ) =
      (Equiv.Perm.sign τ : ℝ) * OrbitSpace.wedge5 α₀ α₁ α₂ (fun u w => Fb u w) b
    unfold OrbitSpace.wedge5
    rw [Finset.mul_sum]
    refine (Equiv.sum_comp (Equiv.mulLeft τ⁻¹) _).symm.trans ?_
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hτ : ∀ k : Fin 5, τ (τ⁻¹ k) = k := fun k => Equiv.apply_symm_apply τ k
    simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, Equiv.Perm.sign_mul, map_inv,
      hτ, Function.comp_apply]
    have hsign_inv : ((Equiv.Perm.sign τ)⁻¹ : ℤˣ) = Equiv.Perm.sign τ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    rw [hsign_inv]
    push_cast
    ring
  let emb : Equiv.Perm (Fin 5) → (Fin 5 → Fin 5) := fun τ => (τ : Fin 5 → Fin 5)
  have hemb_inj : Function.Injective emb := fun τ₁ τ₂ h => Equiv.ext (congrFun h)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h), Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [emb]
    rw [hperm τ, Units.smul_def, zsmul_eq_mul]
    ring
  · intro g _ hg_not
    have hnot_inj : ¬ Function.Injective g := by
      intro hinj
      apply hg_not
      exact Finset.mem_image.mpr
        ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj), Finset.mem_univ _, rfl⟩
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    obtain ⟨j₁, j₂, hgj, hne⟩ := hnot_inj
    have h0 : altω (b ∘ g) = 0 := altω.map_eq_zero_of_eq (b ∘ g) (by simp [hgj]) hne
    rw [h0, mul_zero]

/-- Basis-independent squared circularity twist scalar on `M5 S`. -/
def twistSq (S : SmoothVacuumBlackHoleExterior) (i : Fin 3) (p : M5 S) : ℝ :=
  let e := Classical.choose (exists_lorentzOrthonormal S p)
  (twistFiveForm S i p e) ^ 2

theorem twistSq_eq_of_basis (S : SmoothVacuumBlackHoleExterior) (i : Fin 3) (p : M5 S)
    (B : Module.Basis (Fin 5) ℝ (TangentSpace I₅ p)) :
    let G : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun a b => (M5.g5 S).form p (B a) (B b)
    G.det < 0 ∧ twistSq S i p = (twistFiveForm S i p B) ^ 2 / (-G.det) := by
  intro G
  let e := Classical.choose (exists_lorentzOrthonormal S p)
  have he : IsLorentzOrthonormal (M5.g5 S) p e := Classical.choose_spec (exists_lorentzOrthonormal S p)
  let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun a k => e.repr (B k) a
  have hG_eq : G = Aᵀ * Matrix.diagonal eta5 * A := by
    ext j k
    simp only [G, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hBj : B j = ∑ a : Fin 5, A a j • e a := (e.sum_repr (B j)).symm
    have hBk : B k = ∑ b : Fin 5, A b k • e b := (e.sum_repr (B k)).symm
    have hG_jk : ((M5.g5 S).form p (B j)) (B k) =
        ∑ a : Fin 5, ∑ b : Fin 5, A a j * A b k * ((M5.g5 S).form p (e a)) (e b) := by
      rw [hBj, map_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hBk, map_sum]
      simp only [map_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hG_jk]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [he a a]; simp; ring
    · intro b _ hba; rw [he a b]; simp [Ne.symm hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hG_det : G.det = -(A.det ^ 2) := by
    rw [hG_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        Matrix.det_diagonal, OrbitSpace.prod_eta5]
    ring
  have hA_det_ne : A.det ≠ 0 := by
    let Ainv : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun a k => B.repr (e k) a
    have hmul : A * Ainv = 1 := by
      ext a k
      simp only [Matrix.mul_apply, A, Ainv, Matrix.of_apply, Matrix.one_apply]
      have h1 : ∑ b : Fin 5, e.repr (B b) a * B.repr (e k) b =
          e.repr (∑ b : Fin 5, B.repr (e k) b • B b) a := by
        rw [map_sum]; simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun b _ => mul_comm _ _
      rw [h1, B.sum_repr, e.repr_self, Finsupp.single_apply]
      simp [eq_comm]
    intro h0
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hdet_neg : G.det < 0 := by
    rw [hG_det]; nlinarith [sq_pos_of_ne_zero hA_det_ne]
  have hωB : twistFiveForm S i p B = A.det * twistFiveForm S i p e :=
    twistFiveForm_change_basis S i p e B
  refine ⟨hdet_neg, ?_⟩
  change (twistFiveForm S i p e) ^ 2 = (twistFiveForm S i p B) ^ 2 / (-G.det)
  rw [hωB, hG_det]
  have hsq : A.det ^ 2 ≠ 0 := pow_ne_zero 2 hA_det_ne
  field_simp [hsq]

/-- Algebraic bridge between `twistFiveForm` in a Lorentzian orthonormal frame and the
Hodge contraction `∑ a b c, Kc 0 a * Kc 1 b * Kc 2 c * η a b c`. -/
private theorem wedge5_lorentz_eq_neg_two_hodge
    (u₀ u₁ u₂ : Fin 5 → ℝ) (F : Fin 5 → Fin 5 → ℝ) :
    (∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) *
      (eta5 (σ 0) * u₀ (σ 0)) * (eta5 (σ 1) * u₁ (σ 1)) * (eta5 (σ 2) * u₂ (σ 2)) *
        F (σ 3) (σ 4)) =
    -2 * ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5,
      u₀ a * u₁ b * u₂ c *
        ((1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5,
          eps5 ![u, v, a, b, c] * eta5 u * eta5 v * F u v) := by
  -- Cyclic shift `c5 = (0,1,2,3,4) ↦ (3,4,0,1,2)` is an even permutation (`sign = 1`)
  let c5 : Equiv.Perm (Fin 5) :=
    Equiv.ofBijective ![3, 4, 0, 1, 2] (by decide)
  have hc5_sign : Equiv.Perm.sign c5 = 1 := by decide
  have h_eta_prod : ∀ σ : Equiv.Perm (Fin 5),
      eta5 (σ 0) * eta5 (σ 1) * eta5 (σ 2) = -(eta5 (σ 3) * eta5 (σ 4)) := by
    intro σ
    have hprod : ∏ k : Fin 5, eta5 (σ k) = -1 := by
      rw [Equiv.prod_comp σ eta5]; exact OrbitSpace.prod_eta5
    rw [Fin.prod_univ_five] at hprod
    have h3 : eta5 (σ 3) * eta5 (σ 3) = 1 := eta5_mul_self (σ 3)
    have h4 : eta5 (σ 4) * eta5 (σ 4) = 1 := eta5_mul_self (σ 4)
    calc eta5 (σ 0) * eta5 (σ 1) * eta5 (σ 2)
        = (eta5 (σ 0) * eta5 (σ 1) * eta5 (σ 2) * eta5 (σ 3) * eta5 (σ 4)) *
            (eta5 (σ 3) * eta5 (σ 4)) := by
          have : eta5 (σ 3) * eta5 (σ 4) * (eta5 (σ 3) * eta5 (σ 4)) = 1 := by
            calc _ = (eta5 (σ 3) * eta5 (σ 3)) * (eta5 (σ 4) * eta5 (σ 4)) := by ring
              _ = 1 * 1 := by rw [h3, h4]
              _ = 1 := one_mul 1
          calc eta5 (σ 0) * eta5 (σ 1) * eta5 (σ 2)
              = eta5 (σ 0) * eta5 (σ 1) * eta5 (σ 2) * 1 := (mul_one _).symm
            _ = eta5 (σ 0) * eta5 (σ 1) * eta5 (σ 2) *
                  (eta5 (σ 3) * eta5 (σ 4) * (eta5 (σ 3) * eta5 (σ 4))) := by rw [this]
            _ = _ := by ring
      _ = (-1) * (eta5 (σ 3) * eta5 (σ 4)) := by rw [hprod]
      _ = -(eta5 (σ 3) * eta5 (σ 4)) := by ring
  have heps_sig : ∀ σ : Equiv.Perm (Fin 5),
      eps5 ![σ 3, σ 4, σ 0, σ 1, σ 2] = (Equiv.Perm.sign σ : ℝ) := by
    intro σ
    have heq : ![σ 3, σ 4, σ 0, σ 1, σ 2] = (σ * c5 : Equiv.Perm (Fin 5)) := by
      ext k; fin_cases k <;> rfl
    rw [heq, eps5_perm, Equiv.Perm.sign_mul, hc5_sign, mul_one]
  -- Rewrite RHS as a sum over all tuples `f : Fin 5 → Fin 5`, then restrict to bijections
  have hrhs : (-2 : ℝ) * ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5,
      u₀ a * u₁ b * u₂ c *
        ((1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5,
          eps5 ![u, v, a, b, c] * eta5 u * eta5 v * F u v) =
      - ∑ f : Fin 5 → Fin 5,
        eps5 ![f 3, f 4, f 0, f 1, f 2] *
          u₀ (f 0) * u₁ (f 1) * u₂ (f 2) * eta5 (f 3) * eta5 (f 4) * F (f 3) (f 4) := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by ring, neg_mul]
    congr 1
    have hsimp : ∀ a b c : Fin 5,
        (2 : ℝ) * (u₀ a * u₁ b * u₂ c * ((1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5,
          eps5 ![u, v, a, b, c] * eta5 u * eta5 v * F u v)) =
        ∑ u : Fin 5, ∑ v : Fin 5,
          eps5 ![u, v, a, b, c] * u₀ a * u₁ b * u₂ c * eta5 u * eta5 v * F u v := by
      intro a b c
      rw [show (2 : ℝ) * (u₀ a * u₁ b * u₂ c * ((1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5,
            eps5 ![u, v, a, b, c] * eta5 u * eta5 v * F u v)) =
          (u₀ a * u₁ b * u₂ c) * ∑ u : Fin 5, ∑ v : Fin 5,
            eps5 ![u, v, a, b, c] * eta5 u * eta5 v * F u v by ring]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    have h1 : (2 : ℝ) * ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5,
        u₀ a * u₁ b * u₂ c * ((1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5,
          eps5 ![u, v, a, b, c] * eta5 u * eta5 v * F u v) =
        ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ u : Fin 5, ∑ v : Fin 5,
          eps5 ![u, v, a, b, c] * u₀ a * u₁ b * u₂ c * eta5 u * eta5 v * F u v := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => hsimp a b c
    rw [h1]
    -- Reindex `(a, b, c, u, v)` as `f : Fin 5 → Fin 5` via `![a, b, c, u, v]`
    let e5 : (Fin 5 → Fin 5) ≃ Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
      { toFun := fun f => (f 0, f 1, f 2, f 3, f 4)
        invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]
        left_inv := fun f => by ext k; fin_cases k <;> rfl
        right_inv := fun ⟨a, b, c, u, v⟩ => rfl }
    rw [← Equiv.sum_comp e5.symm]
    simp only [Fintype.sum_prod_type]
    rfl
  rw [hrhs, ← Finset.sum_neg_distrib]
  -- Only bijective `f` have `eps5 ![f 3, f 4, f 0, f 1, f 2] ≠ 0`
  let emb : Equiv.Perm (Fin 5) → (Fin 5 → Fin 5) := fun σ => (σ : Fin 5 → Fin 5)
  have hemb_inj : Function.Injective emb := fun σ₁ σ₂ h => Equiv.ext (congrFun h)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [emb]
    rw [heps_sig σ]
    have h1 := h_eta_prod σ
    calc (Equiv.Perm.sign σ : ℝ) * (eta5 (σ 0) * u₀ (σ 0)) * (eta5 (σ 1) * u₁ (σ 1)) *
            (eta5 (σ 2) * u₂ (σ 2)) * F (σ 3) (σ 4)
        = (Equiv.Perm.sign σ : ℝ) * (eta5 (σ 0) * eta5 (σ 1) * eta5 (σ 2)) *
            u₀ (σ 0) * u₁ (σ 1) * u₂ (σ 2) * F (σ 3) (σ 4) := by ring
      _ = (Equiv.Perm.sign σ : ℝ) * (-(eta5 (σ 3) * eta5 (σ 4))) *
            u₀ (σ 0) * u₁ (σ 1) * u₂ (σ 2) * F (σ 3) (σ 4) := by rw [h1]
      _ = -((Equiv.Perm.sign σ : ℝ) * u₀ (σ 0) * u₁ (σ 1) * u₂ (σ 2) *
            eta5 (σ 3) * eta5 (σ 4) * F (σ 3) (σ 4)) := by ring
  · intro f _ hf_not
    have hnb : ¬ Function.Bijective f := by
      intro hb
      apply hf_not
      exact Finset.mem_image.mpr ⟨Equiv.ofBijective f hb, Finset.mem_univ _, rfl⟩
    have hnb' : ¬ Function.Bijective ![f 3, f 4, f 0, f 1, f 2] := by
      intro hb
      apply hnb
      have heq : ![f 3, f 4, f 0, f 1, f 2] = f ∘ c5 := by
        ext k; fin_cases k <;> rfl
      rw [heq] at hb
      have hcomp := hb.comp c5.symm.bijective
      simpa [Function.comp_assoc] using hcomp
    have heps0 : eps5 ![f 3, f 4, f 0, f 1, f 2] = 0 := by
      unfold eps5; split_ifs with h; exact absurd h hnb'; rfl
    simp [heps0]

/-- At every point `p : M5 S`, `twistSq S i` has vanishing manifold derivative `mfderiv = 0`. -/
theorem twistSq_hasMFDerivAt_zero (S : SmoothVacuumBlackHoleExterior) (i : Fin 3) (p : M5 S) :
    HasMFDerivAt I₅ 𝓘(ℝ, ℝ) (twistSq S i) p 0 := by
  -- 1. Pick a Lorentzian orthonormal basis `e` at `p` and normal extensions `F` on `c.source`
  obtain ⟨e, he⟩ := exists_lorentzOrthonormal S p
  let c := chartAt OrbitSpace.Model5 p
  have hc : c ∈ IsManifold.maximalAtlas I₅ ∞ (M5 S) := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source OrbitSpace.Model5 p
  have hnorm : ∀ a : Fin 5, ∃ X : PseudoRiemannianMetric.TangentField I₅ (M5 S),
      X p = e a ∧ D5 S X p = 0 ∧ ContMDiffOn I₅ I₅.tangent ∞ (T% X) c.source :=
    fun a => NormalFrame.exists_normal_extension (D5 S) c hc hp (e a)
  choose F hFp hDFp hFsm using hnorm
  have hFmd : ∀ a : Fin 5, MDifferentiableAt I₅ I₅.tangent (T% (F a)) p := fun a =>
    ((hFsm a).contMDiffAt (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  -- 2. Moving frame metric & determinant have zero first jet at `p`
  let G : M5 S → Matrix (Fin 5) (Fin 5) ℝ := fun q a b => (M5.g5 S).form q (F a q) (F b q)
  obtain ⟨hB_ev, _⟩ := NormalFrame.moving_frame_metric (M5.g5 S).toPseudoRiemannianMetric
    (D5 S) (D5_compatible S) e F hFp hFmd hDFp
  have hG_jet : ∀ a b : Fin 5, HasMFDerivAt I₅ 𝓘(ℝ, ℝ) (fun q => G q a b) p 0 := fun a b =>
    NormalFrame.pairField_zero_firstJet (M5.g5 S).toPseudoRiemannianMetric (D5 S)
      (D5_compatible S) (F a) (F b) (hFmd a) (hFmd b) (hDFp a) (hDFp b)
  have hdet_jet : HasMFDerivAt I₅ 𝓘(ℝ, ℝ) (fun q => -(G q).det) p 0 := by
    have hmul0 : ∀ {f₁ f₂ : M5 S → ℝ},
        HasMFDerivAt I₅ 𝓘(ℝ, ℝ) f₁ p 0 → HasMFDerivAt I₅ 𝓘(ℝ, ℝ) f₂ p 0 →
        HasMFDerivAt I₅ 𝓘(ℝ, ℝ) (fun q => f₁ q * f₂ q) p 0 := fun {f₁ f₂} h₁ h₂ => by
      have heq : (fun q => f₁ q * f₂ q) = f₁ * f₂ := by ext q; rfl
      rw [heq]; simpa using h₁.mul h₂
    have hsum : HasMFDerivAt I₅ 𝓘(ℝ, ℝ)
        (fun q => ∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) * ∏ a : Fin 5, G q (σ a) a) p 0 := by
      have hterm : ∀ σ : Equiv.Perm (Fin 5),
          HasMFDerivAt I₅ 𝓘(ℝ, ℝ) (fun q => (Equiv.Perm.sign σ : ℝ) * ∏ a : Fin 5, G q (σ a) a) p 0 := by
        intro σ
        have hprod : HasMFDerivAt I₅ 𝓘(ℝ, ℝ) (fun q => ∏ a : Fin 5, G q (σ a) a) p 0 := by
          have hfin : ∀ s : Finset (Fin 5),
              HasMFDerivAt I₅ 𝓘(ℝ, ℝ) (fun q => ∏ a ∈ s, G q (σ a) a) p 0 := by
            intro s
            induction s using Finset.induction_on with
            | empty =>
              change HasMFDerivAt I₅ 𝓘(ℝ, ℝ) (fun _ => (1 : ℝ)) p 0
              exact hasMFDerivAt_const (I := I₅) (I' := 𝓘(ℝ, ℝ)) (1 : ℝ) p
            | insert a s ha ih =>
              have hfun : (fun q => ∏ x ∈ insert a s, G q (σ x) x) =
                  fun q => G q (σ a) a * ∏ x ∈ s, G q (σ x) x :=
                funext fun q => Finset.prod_insert ha
              rw [hfun]
              exact hmul0 (hG_jet (σ a) a) ih
          exact hfin Finset.univ
        exact hmul0 (hasMFDerivAt_const (I := I₅) (I' := 𝓘(ℝ, ℝ)) (Equiv.Perm.sign σ : ℝ) p) hprod
      have heq : (fun q => ∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) * ∏ a : Fin 5, G q (σ a) a) =
          ∑ σ : Equiv.Perm (Fin 5), (fun q => (Equiv.Perm.sign σ : ℝ) * ∏ a : Fin 5, G q (σ a) a) := by
        ext q
        exact (Finset.sum_apply q Finset.univ
          (fun (σ : Equiv.Perm (Fin 5)) (q : M5 S) =>
            (Equiv.Perm.sign σ : ℝ) * ∏ a : Fin 5, G q (σ a) a)).symm
      rw [heq]
      simpa using HasMFDerivAt.sum (t := Finset.univ)
        (f := fun (σ : Equiv.Perm (Fin 5)) (q : M5 S) =>
          (Equiv.Perm.sign σ : ℝ) * ∏ a : Fin 5, G q (σ a) a)
        (f' := fun _ => (0 : TangentSpace I₅ p →L[ℝ] ℝ)) (fun σ _ => hterm σ)
    have hdet_eq : (fun q => -(G q).det) =
        -(fun q => ∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) * ∏ a : Fin 5, G q (σ a) a) := by
      ext q
      change -(G q).det = -(∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) * ∏ a : Fin 5, G q (σ a) a)
      congr 1
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hdet_eq]
    simpa using hsum.neg
  have hGp_det : -(G p).det = 1 := by
    have hGp : G p = Matrix.diagonal eta5 := by
      ext a b
      simp only [G, hFp, Matrix.diagonal_apply]
      exact he a b
    rw [hGp, Matrix.det_diagonal, OrbitSpace.prod_eta5]; ring
  -- 3. Derivative of `φ(q) = twistFiveForm S i q (fun a => F a q)` vanishes at `p`
  let α : Fin 3 → Fin 5 → M5 S → ℝ := fun r a q => (M5.g5 S).form q (K5 S r q) (F a q)
  let β : Fin 5 → Fin 5 → M5 S → ℝ := fun a b q =>
    (M5.g5 S).form q (along (D5 S) (F a) (K5 S i) q) (F b q)
  have hα_deriv : ∀ (r : Fin 3) (a : Fin 5),
      HasMFDerivAt I₅ 𝓘(ℝ, ℝ) (α r a) p
        (ContinuousLinearMap.comp ((M5.g5 S).form p (e a)) (D5 S (K5 S r) p)) := by
    intro r a
    have hmdK : MDifferentiableAt I₅ I₅.tangent (T% (K5 S r)) p :=
      (K5_smooth S r p).mdifferentiableAt (by simp)
    have hmd_pair := (M5.g5 S).toPseudoRiemannianMetric.pairField_mdifferentiableAt
      (K5 S r) (F a) p hmdK (hFmd a)
    have hderiv_eq : mfderiv I₅ 𝓘(ℝ, ℝ) (α r a) p =
        ((M5.g5 S).form p (e a)).comp (D5 S (K5 S r) p) := by
      ext t
      have hcomp := D5_compatible S p (K5 S r) (F a) hmdK (hFmd a) t
      simp only [hDFp a, hFp a, _root_.zero_apply, map_zero, add_zero] at hcomp
      change (mfderiv I₅ 𝓘(ℝ, ℝ) ((M5.g5 S).toPseudoRiemannianMetric.pairField (K5 S r) (F a)) p) t =
        (M5.g5 S).form p (e a) (D5 S (K5 S r) p t)
      rw [hcomp, (M5.g5 S).symmetric p]
    rw [← hderiv_eq]
    exact hmd_pair.hasMFDerivAt
  have hβ_deriv : ∀ (a b : Fin 5),
      HasMFDerivAt I₅ 𝓘(ℝ, ℝ) (β a b) p
        (ContinuousLinearMap.comp ((M5.g5 S).form p (e b))
          (D5 S (along (D5 S) (F a) (K5 S i)) p)) := by
    intro a b
    have hmd_along : MDifferentiableAt I₅ I₅.tangent (T% (along (D5 S) (F a) (K5 S i))) p :=
      (covAction_mdifferentiable (D5 S) c.open_source (D5_smooth S c.source c.open_source)
        hp (K5 S i) (K5_smooth S i).contMDiffOn).clm_bundle_apply (hFmd a)
    have hmd_pair := (M5.g5 S).toPseudoRiemannianMetric.pairField_mdifferentiableAt
      (along (D5 S) (F a) (K5 S i)) (F b) p hmd_along (hFmd b)
    have hderiv_eq : mfderiv I₅ 𝓘(ℝ, ℝ) (β a b) p =
        ((M5.g5 S).form p (e b)).comp (D5 S (along (D5 S) (F a) (K5 S i)) p) := by
      ext t
      have hcomp := D5_compatible S p (along (D5 S) (F a) (K5 S i)) (F b) hmd_along (hFmd b) t
      simp only [hDFp b, hFp b, _root_.zero_apply, map_zero, add_zero] at hcomp
      change (mfderiv I₅ 𝓘(ℝ, ℝ)
        ((M5.g5 S).toPseudoRiemannianMetric.pairField (along (D5 S) (F a) (K5 S i)) (F b)) p) t =
        (M5.g5 S).form p (e b) (D5 S (along (D5 S) (F a) (K5 S i)) p t)
      rw [hcomp, (M5.g5 S).symmetric p]
    rw [← hderiv_eq]
    exact hmd_pair.hasMFDerivAt
  let φ : M5 S → ℝ := fun q => twistFiveForm S i q (fun a => F a q)
  have hφ_eq : φ = ∑ σ : Equiv.Perm (Fin 5),
      (fun _ => (Equiv.Perm.sign σ : ℝ)) * α 0 (σ 0) * α 1 (σ 1) * α 2 (σ 2) * β (σ 3) (σ 4) := by
    ext q; simp [φ, twistFiveForm, OrbitSpace.wedge5, α, β, along]
  let dα : Fin 3 → Fin 5 → TangentSpace I₅ p →L[ℝ] ℝ := fun r a =>
    ((M5.g5 S).form p (e a)).comp (D5 S (K5 S r) p)
  let dβ : Fin 5 → Fin 5 → TangentSpace I₅ p →L[ℝ] ℝ := fun a b =>
    ((M5.g5 S).form p (e b)).comp (D5 S (along (D5 S) (F a) (K5 S i)) p)
  have hφ_has : HasMFDerivAt I₅ 𝓘(ℝ, ℝ) φ p
      (∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) •
        ((α 1 (σ 1) p * α 2 (σ 2) p * β (σ 3) (σ 4) p) • dα 0 (σ 0) +
         (α 0 (σ 0) p * α 2 (σ 2) p * β (σ 3) (σ 4) p) • dα 1 (σ 1) +
         (α 0 (σ 0) p * α 1 (σ 1) p * β (σ 3) (σ 4) p) • dα 2 (σ 2) +
         (α 0 (σ 0) p * α 1 (σ 1) p * α 2 (σ 2) p) • dβ (σ 3) (σ 4))) := by
    rw [hφ_eq]
    refine HasMFDerivAt.sum fun σ _ => ?_
    have h0 := hα_deriv 0 (σ 0)
    have h1 := hα_deriv 1 (σ 1)
    have h2 := hα_deriv 2 (σ 2)
    have h3 := hβ_deriv (σ 3) (σ 4)
    have hm1 := (hasMFDerivAt_const (I := I₅) (I' := 𝓘(ℝ, ℝ)) (Equiv.Perm.sign σ : ℝ) p).mul h0
    have hm2 := hm1.mul h1
    have hm3 := hm2.mul h2
    have hm4 := hm3.mul h3
    convert hm4 using 1
    ext t
    simp only [_root_.add_apply, _root_.smul_apply, _root_.zero_apply, smul_eq_mul,
      Pi.mul_apply]
    ring
  -- Evaluate `dφ` on every basis vector `e m` and apply `OrbitSpace.vacuum_circularity_twist_deriv_zero`
  have hdφ_zero : (∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) •
        ((α 1 (σ 1) p * α 2 (σ 2) p * β (σ 3) (σ 4) p) • dα 0 (σ 0) +
         (α 0 (σ 0) p * α 2 (σ 2) p * β (σ 3) (σ 4) p) • dα 1 (σ 1) +
         (α 0 (σ 0) p * α 1 (σ 1) p * β (σ 3) (σ 4) p) • dα 2 (σ 2) +
         (α 0 (σ 0) p * α 1 (σ 1) p * α 2 (σ 2) p) • dβ (σ 3) (σ 4))) = 0 := by
    apply ContinuousLinearMap.ext; intro t
    rw [← e.sum_repr t, map_sum, _root_.zero_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [map_smul, smul_eq_mul]
    suffices hdir : (∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) •
        ((α 1 (σ 1) p * α 2 (σ 2) p * β (σ 3) (σ 4) p) • dα 0 (σ 0) +
         (α 0 (σ 0) p * α 2 (σ 2) p * β (σ 3) (σ 4) p) • dα 1 (σ 1) +
         (α 0 (σ 0) p * α 1 (σ 1) p * β (σ 3) (σ 4) p) • dα 2 (σ 2) +
         (α 0 (σ 0) p * α 1 (σ 1) p * α 2 (σ 2) p) • dβ (σ 3) (σ 4))) (e m) = 0 by
      rw [hdir, mul_zero]
    let Kc : Fin 3 → Fin 5 → ℝ := fun r a => e.repr (K5 S r p) a
    let dKc : Fin 3 → Fin 5 → Fin 5 → ℝ := fun r a b =>
      eta5 b * (M5.g5 S).form p (D5 S (K5 S r) p (e a)) (e b)
    let Fi : Fin 5 → Fin 5 → ℝ := fun u v => (M5.g5 S).form p (D5 S (K5 S i) p (e u)) (e v)
    let dFi : Fin 5 → Fin 5 → Fin 5 → ℝ := fun q u v =>
      (M5.g5 S).form p (KillingTransport.secondCovariant (D5 S) (K5 S i) (F q) (F u) p) (e v)
    let η : Fin 5 → Fin 5 → Fin 5 → ℝ := fun a b c =>
      (1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5, eps5 ![u, v, a, b, c] * eta5 u * eta5 v * Fi u v
    let dη : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ := fun q a b c =>
      hodge3Deriv (fun q' u v => eta5 u * eta5 v * dFi q' u v) q a b c
    have hα_val : ∀ r a, α r a p = eta5 a * Kc r a := fun r a => by
      have hr := lorentzOrthonormal_repr he (K5 S r p) a
      have h1 : eta5 a * (eta5 a * (M5.g5 S).form p (K5 S r p) (e a)) = (M5.g5 S).form p (K5 S r p) (e a) := by
        rw [← mul_assoc, eta5_mul_self, one_mul]
      simpa [α, Kc, hFp a, hr] using h1.symm
    have hdα_val : ∀ r a, dα r a (e m) = eta5 a * dKc r m a := fun r a => by
      dsimp only [dα, dKc, ContinuousLinearMap.comp_apply]
      rw [(M5.g5 S).symmetric p, ← mul_assoc, eta5_mul_self, one_mul]
    have hβ_val : ∀ a b, β a b p = Fi a b := fun a b => by
      simp [β, along, Fi, hFp]
    have hdβ_val : ∀ a b, dβ a b (e m) = dFi m a b := fun a b => by
      dsimp only [dβ, dFi, KillingTransport.secondCovariant, ContinuousLinearMap.comp_apply]
      rw [hFp m, hDFp a, _root_.zero_apply, map_zero, sub_zero, (M5.g5 S).symmetric p]
    simp only [FunLike.coe_sum, Finset.sum_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, hα_val, hdα_val, hβ_val, hdβ_val]
    have hsplit :
        (∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) *
          (eta5 (σ 1) * Kc 1 (σ 1) * (eta5 (σ 2) * Kc 2 (σ 2)) * Fi (σ 3) (σ 4) *
              (eta5 (σ 0) * dKc 0 m (σ 0)) +
           eta5 (σ 0) * Kc 0 (σ 0) * (eta5 (σ 2) * Kc 2 (σ 2)) * Fi (σ 3) (σ 4) *
              (eta5 (σ 1) * dKc 1 m (σ 1)) +
           eta5 (σ 0) * Kc 0 (σ 0) * (eta5 (σ 1) * Kc 1 (σ 1)) * Fi (σ 3) (σ 4) *
              (eta5 (σ 2) * dKc 2 m (σ 2)) +
           eta5 (σ 0) * Kc 0 (σ 0) * (eta5 (σ 1) * Kc 1 (σ 1)) * (eta5 (σ 2) * Kc 2 (σ 2)) *
              dFi m (σ 3) (σ 4))) =
        (∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) *
          (eta5 (σ 0) * dKc 0 m (σ 0)) * (eta5 (σ 1) * Kc 1 (σ 1)) * (eta5 (σ 2) * Kc 2 (σ 2)) *
            Fi (σ 3) (σ 4)) +
        (∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) *
          (eta5 (σ 0) * Kc 0 (σ 0)) * (eta5 (σ 1) * dKc 1 m (σ 1)) * (eta5 (σ 2) * Kc 2 (σ 2)) *
            Fi (σ 3) (σ 4)) +
        (∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) *
          (eta5 (σ 0) * Kc 0 (σ 0)) * (eta5 (σ 1) * Kc 1 (σ 1)) * (eta5 (σ 2) * dKc 2 m (σ 2)) *
            Fi (σ 3) (σ 4)) +
        (∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) *
          (eta5 (σ 0) * Kc 0 (σ 0)) * (eta5 (σ 1) * Kc 1 (σ 1)) * (eta5 (σ 2) * Kc 2 (σ 2)) *
            dFi m (σ 3) (σ 4)) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hsplit,
        wedge5_lorentz_eq_neg_two_hodge (dKc 0 m) (Kc 1) (Kc 2) Fi,
        wedge5_lorentz_eq_neg_two_hodge (Kc 0) (dKc 1 m) (Kc 2) Fi,
        wedge5_lorentz_eq_neg_two_hodge (Kc 0) (Kc 1) (dKc 2 m) Fi,
        wedge5_lorentz_eq_neg_two_hodge (Kc 0) (Kc 1) (Kc 2) (dFi m)]
    have hvac_zero := OrbitSpace.vacuum_circularity_twist_deriv_zero
      (M5.g5 S) (D5 S) (D5_smooth S) (D5_compatible S) (D5_torsion S)
      (K5 S) c.open_source hp
      (fun r => (K5_smooth S r).contMDiffOn)
      (fun r => ⟨fun q _ => ((K5_smooth S r) q).mdifferentiableAt (by simp),
        fun q _ X Y hX hY => (K5_killing S r).2 q trivial X Y hX hY⟩)
      (fun r s q _ => K5_comm S r s q)
      (D5_ricci_zero S p) e he F hFp hFsm i m
    have hdη_eq : ∀ a b c : Fin 5,
        (1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5,
          eps5 ![u, v, a, b, c] * eta5 u * eta5 v * dFi m u v = dη m a b c := by
      intro a b c
      dsimp only [dη, hodge3Deriv]
      congr 1; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    have hcombine :
        (-2 * ∑ a, ∑ b, ∑ c, dKc 0 m a * Kc 1 b * Kc 2 c * η a b c) +
        (-2 * ∑ a, ∑ b, ∑ c, Kc 0 a * dKc 1 m b * Kc 2 c * η a b c) +
        (-2 * ∑ a, ∑ b, ∑ c, Kc 0 a * Kc 1 b * dKc 2 m c * η a b c) +
        (-2 * ∑ a, ∑ b, ∑ c, Kc 0 a * Kc 1 b * Kc 2 c *
          ((1 / 2 : ℝ) * ∑ u, ∑ v, eps5 ![u, v, a, b, c] * eta5 u * eta5 v * dFi m u v)) =
        -2 * ((∑ a, ∑ b, ∑ c,
          (dKc 0 m a * Kc 1 b * Kc 2 c + Kc 0 a * dKc 1 m b * Kc 2 c + Kc 0 a * Kc 1 b * dKc 2 m c) *
            η a b c) +
          (∑ a, ∑ b, ∑ c, Kc 0 a * Kc 1 b * Kc 2 c * dη m a b c)) := by
      simp_rw [hdη_eq]
      rw [mul_add, ← mul_add, ← mul_add]
      congr 1
      simp only [add_mul, ← Finset.sum_add_distrib]
    rw [hcombine, hvac_zero, mul_zero]
  rw [hdφ_zero] at hφ_has
  -- 4. Combine `φ` and `-(G q).det` via quotient rule and local coincidence with `twistSq S i`
  have hsq_jet : HasMFDerivAt I₅ 𝓘(ℝ, ℝ) (fun q => (φ q) ^ 2 / (-(G q).det)) p 0 := by
    have hnum : HasMFDerivAt I₅ 𝓘(ℝ, ℝ) (φ * φ) p 0 := by
      simpa using hφ_has.mul hφ_has
    have hdiv := hnum.div hdet_jet (by rw [hGp_det]; norm_num)
    have hfun : (fun q => (φ q) ^ 2 / (-(G q).det)) = (φ * φ) / (fun q => -(G q).det) := by
      ext q; simp [sq]
    rw [hfun]
    simpa using hdiv
  have hev_eq : twistSq S i =ᶠ[𝓝 p] fun q => (φ q) ^ 2 / (-(G q).det) := by
    filter_upwards [hB_ev] with q ⟨B, hB⟩
    have h := (twistSq_eq_of_basis S i q B).2
    have hBfun : (B : Fin 5 → TangentSpace I₅ q) = fun a => F a q := funext hB
    have hG_eq : (Matrix.of fun a b => (M5.g5 S).form q (B a) (B b)) = G q := by
      ext a b; simp [G, hB]
    rw [hG_eq, hBfun] at h
    exact h
  exact hsq_jet.congr_of_eventuallyEq hev_eq

/-- `twistSq S i` is locally constant on `M5 S`. -/
theorem twistSq_locally_const (S : SmoothVacuumBlackHoleExterior) (i : Fin 3) (p : M5 S) :
    ∀ᶠ q in 𝓝 p, twistSq S i q = twistSq S i p := by
  let c := chartAt OrbitSpace.Model5 p
  have hp : p ∈ c.source := mem_chart_source OrbitSpace.Model5 p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c.open_target (c p) (c.map_source hp)
  let g : OrbitSpace.Model5 → ℝ := twistSq S i ∘ c.symm
  have hfd0 : ∀ y ∈ Metric.ball (c p) r, HasFDerivAt g (0 : OrbitSpace.Model5 →L[ℝ] ℝ) y := by
    intro y hy
    have hyt : y ∈ c.target := hball hy
    have hsym_sm : ContMDiffAt I₅ I₅ ∞ c.symm y :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hyt
    have hcomp := (twistSq_hasMFDerivAt_zero S i (c.symm y)).comp y
      (hsym_sm.mdifferentiableAt (by simp)).hasMFDerivAt
    have hzero_comp : (0 : TangentSpace I₅ (c.symm y) →L[ℝ] ℝ).comp
        (mfderiv I₅ I₅ c.symm y) = (0 : OrbitSpace.Model5 →L[ℝ] ℝ) := by
      ext v; rfl
    rw [hzero_comp] at hcomp
    exact hasMFDerivAt_iff_hasFDerivAt.mp hcomp
  have hg_const : ∀ y ∈ Metric.ball (c p) r, g y = g (c p) := fun y hy =>
    (convex_ball (c p) r).is_const_of_fderivWithin_eq_zero
      (fun z hz => (hfd0 z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hfd0 z hz).hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffOn z hz))
      hy (Metric.mem_ball_self hr)
  have hpre : c.source ∩ c ⁻¹' Metric.ball (c p) r ∈ 𝓝 p :=
    (c.continuousOn_toFun.isOpen_inter_preimage c.open_source Metric.isOpen_ball).mem_nhds
      ⟨hp, Metric.mem_ball_self hr⟩
  filter_upwards [hpre] with q ⟨hqs, hqb⟩
  have h := hg_const (c q) hqb
  simpa only [g, Function.comp_apply, c.left_inv hqs, c.left_inv hp] using h

/-- At the asymptotic axis point `x_axis = ![0, 0, 0, S.R_end + 1, 0]`, `S.Φ₁` vanishes. -/
theorem endChart_axis_Φ₁_zero (S : SmoothVacuumBlackHoleExterior) :
    let x_axis : Coord5 := ![0, 0, 0, S.R_end + 1, 0]
    S.R_end < spatialRadius x_axis ∧
    S.endChart x_axis ∈ S.exterior ∧
    S.Φ₁ (S.endChart x_axis) = 0 := by
  let x_axis : Coord5 := ![0, 0, 0, S.R_end + 1, 0]
  have hr : spatialRadius x_axis = S.R_end + 1 := by
    unfold spatialRadius
    have hsq : x_axis 1 ^ 2 + x_axis 2 ^ 2 + x_axis 3 ^ 2 + x_axis 4 ^ 2 = (S.R_end + 1) ^ 2 := by
      simp [x_axis]
    rw [hsq, Real.sqrt_sq (by linarith [S.R_end_pos])]
  have hrad : S.R_end < spatialRadius x_axis := by rw [hr]; linarith
  have hmem : S.endChart x_axis ∈ S.exterior :=
    endRegion_subset_exterior S ⟨x_axis, hrad, rfl⟩
  have hfix : ∀ θ : ℝ, S.axialFlow θ 0 (S.endChart x_axis) = S.endChart x_axis := fun θ => by
    rw [← S.endChart_axial θ 0 x_axis hrad]
    congr 1
    ext k; fin_cases k <;> simp [axialRot5, x_axis]
  have hΦ₁ : S.Φ₁ (S.endChart x_axis) = 0 := by
    rw [S.Φ₁_gen]
    have hconst : (fun θ : ℝ => S.axialFlow θ 0 (S.endChart x_axis)) = fun _ => S.endChart x_axis :=
      funext hfix
    rw [hconst, mfderiv_const]; rfl
  exact ⟨hrad, hmem, hΦ₁⟩

/-- **Global intrinsic 5D vacuum circularity on `S.exterior` (in `M5 S`):**
the circularity 5-form `twistFiveForm S i p` vanishes identically on `M5.val ⁻¹' S.exterior`. -/
theorem twistFiveForm_zero_exterior (S : SmoothVacuumBlackHoleExterior) (i : Fin 3)
    {p : M5 S} (hp : p.val ∈ S.exterior) (v : Fin 5 → TangentSpace I₅ p) :
    twistFiveForm S i p v = 0 := by
  have : SimplyConnectedSpace S.exterior := S.exterior_simplyConnected
  have hconn_ext : IsPreconnected S.exterior :=
    isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have hconn_pre : IsPreconnected (M5.val ⁻¹' S.exterior : Set (M5 S)) := by
    have heq : (M5.val ⁻¹' S.exterior : Set (M5 S)) = (M5.equivHomeo S).symm '' S.exterior := by
      ext q
      exact ⟨fun h => ⟨q.val, h, rfl⟩, fun ⟨x, hx, hxq⟩ => hxq ▸ hx⟩
    rw [heq]
    exact hconn_ext.image _ (M5.equivHomeo S).symm.continuous.continuousOn
  obtain ⟨_, hmem_axis, hΦ₁_axis⟩ := endChart_axis_Φ₁_zero S
  let p_axis : M5 S := M5.mk (S.endChart ![0, 0, 0, S.R_end + 1, 0])
  have haxis0 : twistSq S i p_axis = 0 := by
    let e := Classical.choose (exists_lorentzOrthonormal S p_axis)
    have hK1 : K5 S 1 p_axis = 0 := by
      apply (M5.mfderiv_val_isInvertible S p_axis).injective
      rw [map_zero]
      exact (mfderiv_val_pullField5 S (killingFieldM S 1) p_axis).trans hΦ₁_axis
    have hw0 : twistFiveForm S i p_axis e = 0 := by
      unfold twistFiveForm
      exact OrbitSpace.wedge5_eq_zero_of_dep _ _ _ _ e ![0, 1, 0]
        (fun h => one_ne_zero (congrFun h 1))
        (fun u => by simp [hK1])
    change (twistFiveForm S i p_axis e) ^ 2 = 0
    rw [hw0]; ring
  have hsq0 : twistSq S i p = 0 :=
    OrbitSpace.circularity_const_zero_of_axis_vanishing hconn_pre
      (fun q _ => twistSq_locally_const S i q) hmem_axis haxis0 p hp
  let e := Classical.choose (exists_lorentzOrthonormal S p)
  have hωe0 : twistFiveForm S i p e = 0 := sq_eq_zero_iff.mp hsq0
  rw [twistFiveForm_change_basis S i p e v, hωe0, mul_zero]

/-- **Global intrinsic 5D vacuum circularity on `S.exterior` (directly on `S.M`):**
for any Levi-Civita connection `D_M` of `S.g`, every `p ∈ S.exterior`, `i : Fin 3`, and
`v : Fin 5 → T_p M`, `K₀^♭ ∧ K₁^♭ ∧ K₂^♭ ∧ (∇ K_i^♭) = 0`. -/
theorem exterior_circularity_fiveForm_zero (S : SmoothVacuumBlackHoleExterior)
    (D_M : CovariantDerivative IC₅ Coord5 (TangentSpace IC₅ : S.M → Type _))
    (hcM : S.g.toPseudoRiemannianMetric.Compatible D_M) (htM : D_M.torsion = 0)
    (i : Fin 3) {p : S.M} (hp : p ∈ S.exterior) (v : Fin 5 → TangentSpace IC₅ p) :
    OrbitSpace.wedge5
      (fun u => S.g.form p (S.T p) u)
      (fun u => S.g.form p (S.Φ₁ p) u)
      (fun u => S.g.form p (S.Φ₂ p) u)
      (fun u w => S.g.form p (D_M (killingFieldM S i) p u) w) v = 0 := by
  let p5 : M5 S := M5.mk p
  let e := M5.tangentEquiv S p5
  let v5 : Fin 5 → TangentSpace I₅ p5 := fun k => e.symm (v k)
  have hev : ∀ k, mfderiv I₅ IC₅ M5.val p5 (v5 k) = v k := fun k => e.apply_symm_apply (v k)
  have h0 := twistFiveForm_zero_exterior S i (p := p5) hp v5
  have hmatch : twistFiveForm S i p5 v5 =
      OrbitSpace.wedge5
        (fun u => S.g.form p (S.T p) u)
        (fun u => S.g.form p (S.Φ₁ p) u)
        (fun u => S.g.form p (S.Φ₂ p) u)
        (fun u w => S.g.form p (D_M (killingFieldM S i) p u) w) v := by
    unfold twistFiveForm OrbitSpace.wedge5
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hK : ∀ r k, (M5.g5 S).form p5 (K5 S r p5) (v5 k) = S.g.form p (killingFieldM S r p) (v k) := fun r k => by
      simp only [K5]
      rw [M5.val_metric_isometry, mfderiv_val_pullField5, hev k]
    have hDK : ∀ a b, (M5.g5 S).form p5 (D5 S (K5 S i) p5 (v5 a)) (v5 b) =
        S.g.form p (D_M (killingFieldM S i) p (v a)) (v b) := fun a b => by
      simp only [K5]
      rw [M5.val_metric_isometry,
          D5_intertwine S D_M hcM htM (killingFieldM S i)
            ((killingFieldM_smooth S i p).mdifferentiableAt (by simp)),
          hev a, hev b]
    dsimp only
    rw [hK 0, hK 1, hK 2, hDK]; rfl
  rwa [← hmatch]

/-! ## Section 4: Invariant 5D Pullback Metric, Flat Connection & Local Block-Diagonal Splitting -/

/-- Invariant 5D map `invMap S σ : (Slot → ℝ) → S.M` generated by a 2D section `σ : Plane → S.M`
under the `ℝ × U(1)²` symmetry flows. -/
def invMap (S : SmoothVacuumBlackHoleExterior) (σ : Plane → S.M) (x : Slot → ℝ) : S.M :=
  S.stationFlow (x (.inr 0)) (S.axialFlow (x (.inr 1)) (x (.inr 2)) (σ (x (.inl 0), x (.inl 1))))

/-- Zero-fiber embedding `Plane → (Slot → ℝ)`. -/
def planeToSlot (z : Plane) : Slot → ℝ := fun s =>
  match s with
  | .inl 0 => z.1
  | .inl 1 => z.2
  | .inr _ => 0

theorem invMap_planeToSlot (S : SmoothVacuumBlackHoleExterior) (σ : Plane → S.M) (z : Plane) :
    invMap S σ (planeToSlot z) = σ z := by
  simp [invMap, planeToSlot, S.station_zero, S.axial_zero]

theorem invMap_contMDiffOn (S : SmoothVacuumBlackHoleExterior) {σ : Plane → S.M} {U : Set Plane}
    (hσ : ContMDiffOn 𝓘(ℝ, Plane) IC₅ ∞ σ U) :
    ContMDiffOn 𝓘(ℝ, Slot → ℝ) IC₅ ∞ (invMap S σ)
      {x : Slot → ℝ | (x (.inl 0), x (.inl 1)) ∈ U} := by
  intro x hx
  have hbase : ContMDiffAt 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Plane) ∞
      (fun y : Slot → ℝ => (y (.inl 0), y (.inl 1))) x :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot => ℝ) (Sum.inl 0)).contDiff.prodMk
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot => ℝ) (Sum.inl 1)).contDiff)).contDiffAt.contMDiffAt
  have hσ_comp : ContMDiffWithinAt 𝓘(ℝ, Slot → ℝ) IC₅ ∞
      (fun y : Slot → ℝ => σ (y (.inl 0), y (.inl 1)))
      {y : Slot → ℝ | (y (.inl 0), y (.inl 1)) ∈ U} x :=
    (hσ _ hx).comp x hbase.contMDiffWithinAt (fun _ hy => hy)
  have ht : ContMDiffAt 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, ℝ) ∞ (fun y : Slot → ℝ => y (.inr 0)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot => ℝ) (Sum.inr 0)).contDiff.contDiffAt.contMDiffAt
  have h1 : ContMDiffAt 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, ℝ) ∞ (fun y : Slot → ℝ => y (.inr 1)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot => ℝ) (Sum.inr 1)).contDiff.contDiffAt.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, ℝ) ∞ (fun y : Slot → ℝ => y (.inr 2)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot => ℝ) (Sum.inr 2)).contDiff.contDiffAt.contMDiffAt
  have hax : ContMDiffWithinAt 𝓘(ℝ, Slot → ℝ) IC₅ ∞
      (fun y : Slot → ℝ => S.axialFlow (y (.inr 1)) (y (.inr 2)) (σ (y (.inl 0), y (.inl 1))))
      {y : Slot → ℝ | (y (.inl 0), y (.inl 1)) ∈ U} x :=
    (S.axial_smooth _).comp_contMDiffWithinAt x
      ((h1.contMDiffWithinAt.prodMk h2.contMDiffWithinAt).prodMk hσ_comp)
  exact (S.station_smooth _).comp_contMDiffWithinAt x (ht.contMDiffWithinAt.prodMk hax)

/-- Directional derivative of `invMap S σ` along the three symmetry directions equals
`killingFieldM S r`. -/
theorem mfderiv_invMap_inr (S : SmoothVacuumBlackHoleExterior) {σ : Plane → S.M} {U : Set Plane}
    (hU : IsOpen U) (hσ : ContMDiffOn 𝓘(ℝ, Plane) IC₅ ∞ σ U)
    {x : Slot → ℝ} (hx : (x (.inl 0), x (.inl 1)) ∈ U) (r : Fin 3) :
    mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x (Bridges.slotBasis (.inr r)) =
      killingFieldM S r (invMap S σ x) := by
  have hΩo : IsOpen {y : Slot → ℝ | (y (.inl 0), y (.inl 1)) ∈ U} :=
    hU.preimage ((continuous_apply (Sum.inl 0 : Slot)).prodMk (continuous_apply (Sum.inl 1 : Slot)))
  have hF_at : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x :=
    ((invMap_contMDiffOn S hσ).contMDiffAt (hΩo.mem_nhds hx)).mdifferentiableAt (by simp)
  let γ : ℝ → (Slot → ℝ) := fun s => x + s • Bridges.slotBasis (.inr r)
  have hγ_fd : HasFDerivAt γ ((ContinuousLinearMap.id ℝ ℝ).smulRight (Bridges.slotBasis (.inr r))) 0 := by
    have h1 := (hasFDerivAt_const (𝕜 := ℝ) x (0 : ℝ)).add
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (Bridges.slotBasis (.inr r)))
    simpa [γ] using h1
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Slot → ℝ)) (I'' := IC₅)
    (g := invMap S σ) (f := γ) (0 : ℝ)
    (by simpa [γ] using hF_at) hγ_fd.differentiableAt.mdifferentiableAt (1 : ℝ)
  have hγ0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Slot → ℝ) γ (0 : ℝ) (1 : ℝ) = Bridges.slotBasis (.inr r) := by
    rw [mfderiv_eq_fderiv, hγ_fd.fderiv]
    change (1 : ℝ) • Bridges.slotBasis (.inr r) = Bridges.slotBasis (.inr r)
    exact one_smul _ _
  rw [hγ0] at hcomp
  have hγ0_pt : γ 0 = x := by simp [γ]
  have haux : ∀ {y : Slot → ℝ} (hy : y = x),
      mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y (Bridges.slotBasis (.inr r)) =
        mfderiv 𝓘(ℝ, ℝ) IC₅ (invMap S σ ∘ γ) (0 : ℝ) (1 : ℝ) →
      mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x (Bridges.slotBasis (.inr r)) =
        mfderiv 𝓘(ℝ, ℝ) IC₅ (invMap S σ ∘ γ) (0 : ℝ) (1 : ℝ) := by
    rintro _ rfl h; exact h
  rw [haux hγ0_pt hcomp.symm]
  fin_cases r
  · have hcurve : invMap S σ ∘ γ = fun s => S.stationFlow s (invMap S σ x) := by
      funext s
      simp only [Function.comp_apply, invMap, γ, Bridges.slotBasis, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply, Fin.isValue, Sum.inr.injEq, Fin.zero_eta]
      simp [add_comm, S.station_add]
    rw [hcurve, ← S.T_gen]; rfl
  · have hcurve : invMap S σ ∘ γ = fun s => S.axialFlow s 0 (invMap S σ x) := by
      funext s
      simp only [Function.comp_apply, invMap, γ, Bridges.slotBasis, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply, Fin.isValue, Sum.inr.injEq]
      simp [S.flow_comm, ← S.axial_add, add_comm]
    rw [hcurve, ← S.Φ₁_gen]; rfl
  · have hcurve : invMap S σ ∘ γ = fun s => S.axialFlow 0 s (invMap S σ x) := by
      funext s
      simp only [Function.comp_apply, invMap, γ, Bridges.slotBasis, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply, Fin.isValue, Sum.inr.injEq]
      simp [S.flow_comm, ← S.axial_add, add_comm]
    rw [hcurve, ← S.Φ₂_gen]; rfl

/-- Directional derivative of `invMap S σ` at `planeToSlot z` along base directions `Bridges.slotBasis (.inl α)`
equals `mfderiv σ z (dir α)`. -/
theorem mfderiv_invMap_inl_zero (S : SmoothVacuumBlackHoleExterior) {σ : Plane → S.M} {U : Set Plane}
    (hU : IsOpen U) (hσ : ContMDiffOn 𝓘(ℝ, Plane) IC₅ ∞ σ U)
    {z : Plane} (hz : z ∈ U) (α : Fin 2) :
    mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) (Bridges.slotBasis (.inl α)) =
      mfderiv 𝓘(ℝ, Plane) IC₅ σ z (WeylBlackLens.dir α) := by
  have hΩo : IsOpen {y : Slot → ℝ | (y (.inl 0), y (.inl 1)) ∈ U} :=
    hU.preimage ((continuous_apply (Sum.inl 0 : Slot)).prodMk (continuous_apply (Sum.inl 1 : Slot)))
  have hmem : planeToSlot z ∈ {y : Slot → ℝ | (y (.inl 0), y (.inl 1)) ∈ U} := by
    simpa [planeToSlot] using hz
  have hF_at : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) :=
    ((invMap_contMDiffOn S hσ).contMDiffAt (hΩo.mem_nhds hmem)).mdifferentiableAt (by simp)
  let L_p2s : Plane →L[ℝ] (Slot → ℝ) :=
    ({ toFun := fun w : Plane => planeToSlot w
       map_add' := fun a b => by
         funext s; rcases s with i | r
         · fin_cases i <;> rfl
         · simp [planeToSlot]
       map_smul' := fun c a => by
         funext s; rcases s with i | r
         · fin_cases i <;> rfl
         · simp [planeToSlot] } : Plane →ₗ[ℝ] (Slot → ℝ)).toContinuousLinearMap
  have hp_lin : HasFDerivAt planeToSlot L_p2s z := L_p2s.hasFDerivAt
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, Plane)) (I' := 𝓘(ℝ, Slot → ℝ)) (I'' := IC₅)
    (g := invMap S σ) (f := planeToSlot) z hF_at hp_lin.differentiableAt.mdifferentiableAt
    (WeylBlackLens.dir α)
  have hdir : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Slot → ℝ) planeToSlot z (WeylBlackLens.dir α) =
      Bridges.slotBasis (.inl α) := by
    rw [mfderiv_eq_fderiv, hp_lin.fderiv]
    change planeToSlot (WeylBlackLens.dir α) = Bridges.slotBasis (.inl α)
    funext s
    rcases s with β | r
    · fin_cases α <;> fin_cases β <;> simp [planeToSlot, WeylBlackLens.dir, Bridges.slotBasis]
    · fin_cases α <;> simp [planeToSlot, Bridges.slotBasis]
  have hfun : invMap S σ ∘ planeToSlot = σ := funext (invMap_planeToSlot S σ)
  rw [hfun, hdir] at hcomp
  exact hcomp.symm

/-- Flow equivariance of `mfderiv (invMap S σ)`: shifting the fiber coordinates `(t, θ₁, θ₂)`
pushes `mfderiv (invMap S σ)` forward by the isometry `stationFlow t ∘ axialFlow θ₁ θ₂`. -/
theorem invMap_metric_invariant (S : SmoothVacuumBlackHoleExterior) {σ : Plane → S.M} {U : Set Plane}
    (hU : IsOpen U) (hσ : ContMDiffOn 𝓘(ℝ, Plane) IC₅ ∞ σ U)
    {x : Slot → ℝ} (hx : (x (.inl 0), x (.inl 1)) ∈ U) (u v : Slot → ℝ) :
    let z : Plane := (x (.inl 0), x (.inl 1))
    S.g.form (invMap S σ x)
      (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x u)
      (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x v) =
    S.g.form (σ z)
      (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) u)
      (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) v) := by
  intro z
  let Φ : S.M → S.M := fun p => S.stationFlow (x (.inr 0)) (S.axialFlow (x (.inr 1)) (x (.inr 2)) p)
  have hΦ_sm : ContMDiff IC₅ IC₅ ∞ Φ :=
    (stationFlow_contMDiff S (x (.inr 0))).comp (axialFlow_contMDiff S (x (.inr 1)) (x (.inr 2)))
  let shift : (Slot → ℝ) → (Slot → ℝ) := fun y s =>
    match s with | .inl α => y (.inl α) | .inr r => y (.inr r) + x (.inr r)
  have hshift_fd : HasFDerivAt shift (ContinuousLinearMap.id ℝ (Slot → ℝ)) (planeToSlot z) := by
    have heq : shift = fun y => y + fun s => match s with | .inl _ => 0 | .inr r => x (.inr r) := by
      funext y s; rcases s with α | r <;> simp [shift]
    rw [heq]
    exact (hasFDerivAt_id (planeToSlot z)).add_const _
  have hshift0 : shift (planeToSlot z) = x := by
    funext s; rcases s with α | r
    · fin_cases α <;> rfl
    · simp [shift, planeToSlot]
  have hcomm : invMap S σ ∘ shift = Φ ∘ invMap S σ := by
    funext y
    simp only [Function.comp_apply, invMap, shift, Φ]
    rw [← S.flow_comm, ← S.station_add, ← S.axial_add, add_comm (y (.inr 0)),
        add_comm (y (.inr 1)), add_comm (y (.inr 2))]
  have hΩo : IsOpen {y : Slot → ℝ | (y (.inl 0), y (.inl 1)) ∈ U} :=
    hU.preimage ((continuous_apply (Sum.inl 0 : Slot)).prodMk (continuous_apply (Sum.inl 1 : Slot)))
  have hmem0 : planeToSlot z ∈ {y : Slot → ℝ | (y (.inl 0), y (.inl 1)) ∈ U} := by
    simpa [planeToSlot, z] using hx
  have hF0 : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) :=
    ((invMap_contMDiffOn S hσ).contMDiffAt (hΩo.mem_nhds hmem0)).mdifferentiableAt (by simp)
  have hFx : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x :=
    ((invMap_contMDiffOn S hσ).contMDiffAt (hΩo.mem_nhds hx)).mdifferentiableAt (by simp)
  have hpush : ∀ w : Slot → ℝ,
      mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x w =
        mfderiv IC₅ IC₅ Φ (invMap S σ (planeToSlot z))
          (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) w) := by
    intro w
    have h1 := mfderiv_comp_apply (g := invMap S σ) (f := shift) (planeToSlot z)
      (by rwa [hshift0]) hshift_fd.differentiableAt.mdifferentiableAt w
    have h2 := mfderiv_comp_apply (g := Φ) (f := invMap S σ) (planeToSlot z)
      (hΦ_sm.mdifferentiable (by simp) _) hF0 w
    have hshw : mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Slot → ℝ) shift (planeToSlot z) w = w := by
      rw [mfderiv_eq_fderiv, hshift_fd.fderiv]; rfl
    rw [hshw] at h1
    have h3 : mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ ∘ shift) (planeToSlot z) w =
        mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (Φ ∘ invMap S σ) (planeToSlot z) w := by rw [hcomm]
    rw [h1, h2] at h3
    have haux : ∀ {y : Slot → ℝ} (hy : y = x),
        mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y w =
          mfderiv IC₅ IC₅ Φ (invMap S σ (planeToSlot z))
            (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) w) →
        mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x w =
          mfderiv IC₅ IC₅ Φ (invMap S σ (planeToSlot z))
            (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) w) := by
      rintro _ rfl h; exact h
    exact haux hshift0 h3
  have hΦ_isom : ∀ (p : S.M) (a b : TangentSpace IC₅ p),
      S.g.form (Φ p) (mfderiv IC₅ IC₅ Φ p a) (mfderiv IC₅ IC₅ Φ p b) = S.g.form p a b := by
    intro p a b
    have h1 := mfderiv_comp_apply p ((stationFlow_contMDiff S (x (.inr 0))).mdifferentiable (by simp) _)
      ((axialFlow_contMDiff S (x (.inr 1)) (x (.inr 2))).mdifferentiable (by simp) _) a
    have h2 := mfderiv_comp_apply p ((stationFlow_contMDiff S (x (.inr 0))).mdifferentiable (by simp) _)
      ((axialFlow_contMDiff S (x (.inr 1)) (x (.inr 2))).mdifferentiable (by simp) _) b
    change S.g.form (S.stationFlow (x (.inr 0)) (S.axialFlow (x (.inr 1)) (x (.inr 2)) p))
      (mfderiv IC₅ IC₅ (S.stationFlow (x (.inr 0)) ∘ S.axialFlow (x (.inr 1)) (x (.inr 2))) p a)
      (mfderiv IC₅ IC₅ (S.stationFlow (x (.inr 0)) ∘ S.axialFlow (x (.inr 1)) (x (.inr 2))) p b) = _
    rw [h1, h2, S.station_isom, S.axial_isom]
  have hpt : invMap S σ x = Φ (invMap S σ (planeToSlot z)) := by
    have := congrFun hcomm (planeToSlot z)
    simpa [hshift0] using this
  have haux_pt : ∀ {p₁ p₂ : S.M} (hp : p₁ = p₂)
      (a₁ b₁ : TangentSpace IC₅ p₁) (a₂ b₂ : TangentSpace IC₅ p₂),
      HEq a₁ a₂ → HEq b₁ b₂ → S.g.form p₁ a₁ b₁ = S.g.form p₂ a₂ b₂ := by
    rintro _ _ rfl _ _ _ _ ha hb; rw [eq_of_heq ha, eq_of_heq hb]
  calc S.g.form (invMap S σ x)
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x u)
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x v)
      = S.g.form (Φ (invMap S σ (planeToSlot z)))
          (mfderiv IC₅ IC₅ Φ (invMap S σ (planeToSlot z))
            (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) u))
          (mfderiv IC₅ IC₅ Φ (invMap S σ (planeToSlot z))
            (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) v)) :=
        haux_pt hpt _ _ _ _ (by rw [hpush u]) (by rw [hpush v])
    _ = S.g.form (invMap S σ (planeToSlot z))
          (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) u)
          (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) v) := hΦ_isom _ _ _
    _ = S.g.form (σ z)
          (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) u)
          (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) v) :=
        haux_pt (invMap_planeToSlot S σ z) _ _ _ _ HEq.rfl HEq.rfl

/-- Pullback Lorentzian signature criterion: if a `5×5` block metric `twistedMetric q G conn`
is the pullback of a Lorentzian metric `S.g` by an invertible linear map and `G.det < 0` with
positive-definite `2×2` axial block, then the Schur complement `q` is strictly positive definite
(`WeylMap.IsPosDef2 q`). -/
theorem isPosDef2_of_lorentzian_twisted
    (S : SmoothVacuumBlackHoleExterior) {p : S.M} (hp : p ∈ regularExterior S)
    (L : (Slot → ℝ) →L[ℝ] TangentSpace IC₅ p) (hL_bij : Function.Bijective L)
    (q : BaseMat) (conn : Matrix (Fin 3) (Fin 2) ℝ)
    (hq_sym : qᵀ = q)
    (hpull : ∀ u v : Slot → ℝ,
      S.g.form p (L u) (L v) = twistedBilinear (fun _ => q) (fun _ => S.killingGram p) (fun _ => conn) 0 u v) :
    WeylMap.IsPosDef2 q := by
  -- 1. Extract a timelike vector `t ∈ span {L(slotBasis (.inr r))}` from `S.regular_orbit_gram`
  obtain ⟨hAxPos, hGdet⟩ := S.regular_orbit_gram p hp.1 hp.2
  let G := S.killingGram p
  have hGsym : G.IsSymm := by
    ext i j; simp only [G, Matrix.transpose_apply, SmoothVacuumBlackHoleExterior.killingGram,
      Matrix.of_apply]; exact S.g.symmetric p _ _
  have hAxDetPos : 0 < (OrbitSpace.axialBlock G).det := by
    have h1 : 0 < G 1 1 := by
      have := hAxPos ![1, 0] (fun h => one_ne_zero (congrFun h 0))
      simpa [G, SmoothVacuumBlackHoleExterior.killingGram] using this
    have hdet : (OrbitSpace.axialBlock G).det = G 1 1 * G 2 2 - G 1 2 * G 2 1 :=
      Matrix.det_fin_two _
    have h21 : G 2 1 = G 1 2 := congrFun (congrFun hGsym 1) 2
    by_contra hle; push Not at hle
    have hquad := hAxPos ![-G 1 2, G 1 1] (fun h => h1.ne' (congrFun h 1))
    have hexp : S.g.form p ((-G 1 2) • S.Φ₁ p + G 1 1 • S.Φ₂ p) ((-G 1 2) • S.Φ₁ p + G 1 1 • S.Φ₂ p) =
        G 1 1 * (OrbitSpace.axialBlock G).det := by
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hdet, h21]
      have hg11 : S.g.form p (S.Φ₁ p) (S.Φ₁ p) = G 1 1 := rfl
      have hg12 : S.g.form p (S.Φ₁ p) (S.Φ₂ p) = G 1 2 := rfl
      have hg21 : S.g.form p (S.Φ₂ p) (S.Φ₁ p) = G 1 2 := by rw [S.g.symmetric]; rfl
      have hg22 : S.g.form p (S.Φ₂ p) (S.Φ₂ p) = G 2 2 := rfl
      rw [hg11, hg12, hg21, hg22]; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hquad
    rw [hexp] at hquad
    nlinarith
  have hN_neg : OrbitSpace.orthNormSq G < 0 := by
    have hdet_eq := OrbitSpace.det_gram_eq_mul G hGsym hAxDetPos.ne'
    have : OrbitSpace.orthNormSq G * (OrbitSpace.axialBlock G).det < 0 := by
      rw [← hdet_eq]; exact hGdet
    nlinarith
  let c_tl : Fin 3 → ℝ := OrbitSpace.orthVec G
  let u_tl : Slot → ℝ := ∑ r : Fin 3, c_tl r • Bridges.slotBasis (.inr r)
  have htb_bilin : ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
      (a : ι₁ → ℝ) (x : ι₁ → Slot → ℝ) (b : ι₂ → ℝ) (y : ι₂ → Slot → ℝ),
      twistedBilinear (fun _ => q) (fun _ => G) (fun _ => conn) 0
        (∑ i : ι₁, a i • x i) (∑ j : ι₂, b j • y j) =
      ∑ i : ι₁, ∑ j : ι₂, a i * b j *
        twistedBilinear (fun _ => q) (fun _ => G) (fun _ => conn) 0 (x i) (y j) := by
    intro ι₁ ι₂ _ _ a x b y
    unfold twistedBilinear
    have h1 : ∀ s t : Slot,
        twistedMetric (fun _ => q) (fun _ => G) (fun _ => conn) 0 s t *
          (∑ i : ι₁, a i • x i) s * (∑ j : ι₂, b j • y j) t =
        ∑ i : ι₁, ∑ j : ι₂, a i * b j *
          (twistedMetric (fun _ => q) (fun _ => G) (fun _ => conn) 0 s t * x i s * y j t) := by
      intro s t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    calc ∑ s : Slot, ∑ t : Slot, ∑ i : ι₁, ∑ j : ι₂,
            a i * b j * (twistedMetric (fun _ => q) (fun _ => G) (fun _ => conn) 0 s t * x i s * y j t)
        = ∑ s : Slot, ∑ i : ι₁, ∑ t : Slot, ∑ j : ι₂,
            a i * b j * (twistedMetric (fun _ => q) (fun _ => G) (fun _ => conn) 0 s t * x i s * y j t) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : ι₁, ∑ s : Slot, ∑ t : Slot, ∑ j : ι₂,
            a i * b j * (twistedMetric (fun _ => q) (fun _ => G) (fun _ => conn) 0 s t * x i s * y j t) :=
          Finset.sum_comm
      _ = ∑ i : ι₁, ∑ s : Slot, ∑ j : ι₂, ∑ t : Slot,
            a i * b j * (twistedMetric (fun _ => q) (fun _ => G) (fun _ => conn) 0 s t * x i s * y j t) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : ι₁, ∑ j : ι₂, ∑ s : Slot, ∑ t : Slot,
            a i * b j * (twistedMetric (fun _ => q) (fun _ => G) (fun _ => conn) 0 s t * x i s * y j t) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum ..).symm
  have hu_tl_neg : S.g.form p (L u_tl) (L u_tl) < 0 := by
    rw [hpull]
    have hbasis_rr : ∀ r s : Fin 3,
        twistedBilinear (fun _ => q) (fun _ => G) (fun _ => conn) 0
          (Bridges.slotBasis (.inr r)) (Bridges.slotBasis (.inr s)) = G r s := fun r s => by
      unfold twistedBilinear
      rw [Finset.sum_eq_single (Sum.inr r)]
      · rw [Finset.sum_eq_single (Sum.inr s)]
        · simp [Bridges.slotBasis, twistedMetric]
        · intro b _ hbs; simp [Bridges.slotBasis, Pi.single_eq_of_ne hbs]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ har
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [Bridges.slotBasis, Pi.single_eq_of_ne har]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hquad : twistedBilinear (fun _ => q) (fun _ => G) (fun _ => conn) 0 u_tl u_tl =
        c_tl ⬝ᵥ (G *ᵥ c_tl) := by
      dsimp only [u_tl]
      rw [htb_bilin]
      simp_rw [hbasis_rr]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hquad, (OrbitSpace.orthVec_properties G hGsym hAxDetPos.ne').2.2]
    exact hN_neg
  -- 2. Every nonzero horizontal vector `v = ∑ α, w α • horizontalLift conn α` is orthogonal to `L u_tl`,
  --    hence has strictly positive squared norm `wᵀ q w > 0`!
  have hq_pos : ∀ w : Fin 2 → ℝ, w ≠ 0 → 0 < ∑ α : Fin 2, ∑ β : Fin 2, q α β * w α * w β := by
    intro w hw
    let v : Slot → ℝ := ∑ α : Fin 2, w α • horizontalLift (fun _ => conn) α 0
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hw; funext α
      have h := congrFun hv0 (.inl α)
      simp only [v, horizontalLift, Bridges.slotBasis, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
        Pi.zero_apply, smul_eq_mul] at h
      have hsum0 : ∀ β : Fin 2,
          ∑ r : Fin 3, conn r β * (Pi.single (Sum.inr r : Slot) (1 : ℝ) : Slot → ℝ) (.inl α) = 0 :=
        fun β => Finset.sum_eq_zero fun r _ => by rw [Pi.single_eq_of_ne (by simp), mul_zero]
      simp_rw [hsum0, sub_zero] at h
      rw [Finset.sum_eq_single α] at h
      · simpa using h
      · intro β _ hβα; simp [Sum.inl.injEq, Ne.symm hβα]
      · intro h'; exact absurd (Finset.mem_univ α) h'
    have hLv_ne : L v ≠ 0 := fun h => hv_ne (hL_bij.1 (h.trans (map_zero L).symm))
    have horth : S.g.form p (L u_tl) (L v) = 0 := by
      rw [hpull]
      dsimp only [u_tl, v]
      rw [htb_bilin]
      exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun α _ => by
        rw [twistedBilinear_killing_horizontal, mul_zero]
    have hpos_v : 0 < S.g.form p (L v) (L v) :=
      ObserverFrame.positive_perpendicular S.g hu_tl_neg hLv_ne horth
    -- Compute `S.g.form p (L v) (L v) = ∑ α β, q α β * w α * w β`
    have hv_norm : S.g.form p (L v) (L v) = ∑ α : Fin 2, ∑ β : Fin 2, q α β * w α * w β := by
      rw [hpull]
      let u : Fin 3 → ℝ := fun r => ∑ α : Fin 2, conn r α * w α
      have h_inl : ∀ α : Fin 2, v (.inl α) = w α := fun α => by
        simp only [v, horizontalLift, Bridges.slotBasis, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have h0 : ∀ β : Fin 2, ∑ r : Fin 3, conn r β * (Pi.single (.inr r : Slot) (1 : ℝ) : Slot → ℝ) (.inl α) = 0 :=
          fun _ => Finset.sum_eq_zero fun _ _ => by rw [Pi.single_eq_of_ne (by simp), mul_zero]
        simp_rw [h0, sub_zero]
        rw [Finset.sum_eq_single α]
        · simp
        · intro β _ hβα
          have hne : (Sum.inl α : Slot) ≠ Sum.inl β := fun h => hβα (Sum.inl.inj h).symm
          simp only [Pi.single_eq_of_ne hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ α) h
      have h_inr : ∀ r : Fin 3, v (.inr r) = -u r := fun r => by
        simp only [v, u, horizontalLift, Bridges.slotBasis, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        have h0 : (Pi.single (.inl α : Slot) (1 : ℝ) : Slot → ℝ) (.inr r) = 0 :=
          Pi.single_eq_of_ne (M := fun _ : Slot => ℝ) (by simp) (1 : ℝ)
        rw [h0, zero_sub, Finset.sum_eq_single r]
        · simp; ring
        · intro s _ hsr
          have hne : (Sum.inr r : Slot) ≠ Sum.inr s := fun h => hsr (Sum.inr.inj h).symm
          simp only [Pi.single_eq_of_ne hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ r) h
      let Sterm : ℝ := ∑ r : Fin 3, ∑ s : Fin 3, G r s * u r * u s
      have h11 : ∑ α : Fin 2, ∑ β : Fin 2, (q + connᵀ * G * conn) α β * w α * w β =
          (∑ α : Fin 2, ∑ β : Fin 2, q α β * w α * w β) + Sterm := by
        simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
        congr 1
        have hC : ∀ α β : Fin 2, (connᵀ * G * conn) α β * w α * w β =
            ∑ r : Fin 3, ∑ s : Fin 3, G r s * (conn r α * w α) * (conn s β * w β) := fun α β => by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
        simp_rw [hC]
        calc ∑ α : Fin 2, ∑ β : Fin 2, ∑ r : Fin 3, ∑ s : Fin 3, G r s * (conn r α * w α) * (conn s β * w β)
            = ∑ α : Fin 2, ∑ r : Fin 3, ∑ β : Fin 2, ∑ s : Fin 3, G r s * (conn r α * w α) * (conn s β * w β) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r : Fin 3, ∑ α : Fin 2, ∑ β : Fin 2, ∑ s : Fin 3, G r s * (conn r α * w α) * (conn s β * w β) :=
              Finset.sum_comm
          _ = ∑ r : Fin 3, ∑ α : Fin 2, ∑ s : Fin 3, ∑ β : Fin 2, G r s * (conn r α * w α) * (conn s β * w β) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r : Fin 3, ∑ s : Fin 3, ∑ α : Fin 2, ∑ β : Fin 2, G r s * (conn r α * w α) * (conn s β * w β) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = Sterm := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
              simp only [u, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
      have h12 : ∑ α : Fin 2, ∑ s : Fin 3, (connᵀ * G) α s * w α * (-u s) = -Sterm := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        calc ∑ α : Fin 2, ∑ s : Fin 3, ∑ r : Fin 3, conn r α * G r s * w α * (-u s)
            = ∑ α : Fin 2, ∑ r : Fin 3, ∑ s : Fin 3, conn r α * G r s * w α * (-u s) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r : Fin 3, ∑ α : Fin 2, ∑ s : Fin 3, conn r α * G r s * w α * (-u s) :=
              Finset.sum_comm
          _ = ∑ r : Fin 3, ∑ s : Fin 3, ∑ α : Fin 2, conn r α * G r s * w α * (-u s) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = -Sterm := by
              simp only [Sterm, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
              have hstep : ∑ α : Fin 2, conn r α * G r s * w α * (-u s) =
                  (∑ α : Fin 2, conn r α * w α) * -(G r s * u s) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun α _ => by ring
              rw [hstep]
              change u r * -(G r s * u s) = -(G r s * u r * u s)
              ring
      have h21 : ∑ r : Fin 3, ∑ β : Fin 2, (G * conn) r β * (-u r) * w β = -Sterm := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        calc ∑ r : Fin 3, ∑ β : Fin 2, ∑ s : Fin 3, G r s * conn s β * (-u r) * w β
            = ∑ r : Fin 3, ∑ s : Fin 3, ∑ β : Fin 2, G r s * conn s β * (-u r) * w β :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = -Sterm := by
              simp only [Sterm, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
              have hstep : ∑ β : Fin 2, G r s * conn s β * (-u r) * w β =
                  -(G r s * u r) * (∑ β : Fin 2, conn s β * w β) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun β _ => by ring
              rw [hstep]
              change -(G r s * u r) * u s = -(G r s * u r * u s)
              ring
      have h22 : ∑ r : Fin 3, ∑ s : Fin 3, G r s * (-u r) * (-u s) = Sterm :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      unfold twistedBilinear
      simp only [Fintype.sum_sum_type, twistedMetric, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        h_inl, h_inr, Finset.sum_add_distrib]
      change (∑ α : Fin 2, ∑ β : Fin 2, (q + connᵀ * G * conn) α β * w α * w β) +
          (∑ r : Fin 3, ∑ β : Fin 2, (G * conn) r β * (-u r) * w β) +
        ((∑ α : Fin 2, ∑ s : Fin 3, (connᵀ * G) α s * w α * (-u s)) +
          (∑ r : Fin 3, ∑ s : Fin 3, G r s * (-u r) * (-u s))) = _
      rw [h11, h12, h21, h22]; ring
    rwa [← hv_norm]
  refine ⟨hq_sym, ?_, ?_⟩
  · have h := hq_pos ![1, 0] (fun h => one_ne_zero (congrFun h 0))
    simpa [Fin.sum_univ_two] using h
  · have h00 : 0 < q 0 0 := by
      have h := hq_pos ![1, 0] (fun h => one_ne_zero (congrFun h 0))
      simpa [Fin.sum_univ_two] using h
    have h10 : q 1 0 = q 0 1 := congrFun (congrFun hq_sym 0) 1
    have hquad := hq_pos ![-q 0 1, q 0 0] (fun h => h00.ne' (congrFun h 1))
    have hexp : ∑ α : Fin 2, ∑ β : Fin 2, q α β * ![-q 0 1, q 0 0] α * ![-q 0 1, q 0 0] β =
        q 0 0 * q.det := by
      rw [Matrix.det_fin_two]
      simp only [Fin.sum_univ_two, h10, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hexp] at hquad
    nlinarith

/-- **Core Circularity Pullback Theorem:**
Given an open set `U ⊆ Plane` and a smooth section `σ : Plane → S.M` into `regularExterior S`
such that `invMap S σ` is a local diffeomorphism (`Bijective (mfderiv (invMap S σ) (planeToSlot z))`)
at every `z ∈ U`, let `G z = S.killingGram (σ z)`, `mix z r α = g(K_r, dσ(dir α))`,
`conn z = (G z)⁻¹ * mix z`, and `q z = h_base z - (mix z)ᵀ * (G z)⁻¹ * mix z`.
Then:
1. `q z` is smooth and strictly positive definite (`IsPosDef2 (q z)`).
2. `conn` is smooth and **flat**: `∂₀ (conn · r 1) z = ∂₁ (conn · r 0) z` on `U`!
3. Whenever `U` is simply connected, there exists a smooth fiber shift `Φ : Plane → Fin 3 → ℝ`
   such that the gauge-shifted section `sec z := S.stationFlow (Φ z 0) (S.axialFlow (Φ z 1) (Φ z 2) (σ z))`
   is smooth on `U` and satisfies exact block-diagonal circularity (`blockMetric q G`)! -/
theorem circularity_flat_connection_of_regular_section
    (S : SmoothVacuumBlackHoleExterior) {U : Set Plane} {σ : Plane → S.M}
    (hU : IsOpen U) (hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) IC₅ ∞ σ U)
    (hσ_reg : ∀ z ∈ U, σ z ∈ regularExterior S)
    (hσ_bij : ∀ z ∈ U,
      Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z))) :
    let G : Plane → Matrix (Fin 3) (Fin 3) ℝ := fun z => S.killingGram (σ z)
    let mix : Plane → Matrix (Fin 3) (Fin 2) ℝ := fun z =>
      Matrix.of fun r α => S.g.form (σ z) (killingFieldM S r (σ z))
        (mfderiv 𝓘(ℝ, Plane) IC₅ σ z (WeylBlackLens.dir α))
    let h_base : Plane → BaseMat := fun z =>
      Matrix.of fun α β => S.g.form (σ z)
        (mfderiv 𝓘(ℝ, Plane) IC₅ σ z (WeylBlackLens.dir α))
        (mfderiv 𝓘(ℝ, Plane) IC₅ σ z (WeylBlackLens.dir β))
    let conn : Plane → Matrix (Fin 3) (Fin 2) ℝ := fun z => (G z)⁻¹ * mix z
    let q : Plane → BaseMat := fun z => h_base z - (mix z)ᵀ * (G z)⁻¹ * mix z
    (∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U) ∧
    (∀ r α, ContDiffOn ℝ ∞ (fun z => conn z r α) U) ∧
    (∀ α β, ContDiffOn ℝ ∞ (fun z => q z α β) U) ∧
    (∀ z ∈ U, WeylMap.IsPosDef2 (q z)) ∧
    (∀ z ∈ U, ∀ u v : Slot → ℝ,
      S.g.form (σ z)
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) u)
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) v) =
      twistedBilinear q G conn z u v) ∧
    (∀ z ∈ U, ∀ r : Fin 3,
      partialP 0 (fun w => conn w r 1) z = partialP 1 (fun w => conn w r 0) z) := by
  intro G mix h_base conn q
  -- 1. Smoothness of `G`, `mix`, `h_base`, `conn`, `q` on `U`
  have hG_sm : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun z => G z i j) U := by
    intro i j z hz
    have hpair : ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞
        (S.g.toPseudoRiemannianMetric.pairField (killingFieldM S i) (killingFieldM S j)) (σ z) :=
      (Bundle.contMDiffAt_section (σ z)).mp
        ((S.g.smooth_form (σ z)).clm_bundle_apply₂
          (killingFieldM_smooth S i (σ z)) (killingFieldM_smooth S j (σ z)))
    have hcomp := hpair.comp z (hσ_sm.contMDiffAt (hU.mem_nhds hz))
    have heq : (fun w => G w i j) =
        S.g.toPseudoRiemannianMetric.pairField (killingFieldM S i) (killingFieldM S j) ∘ σ := by
      funext w; fin_cases i <;> fin_cases j <;> rfl
    rw [heq]
    exact (contMDiffAt_iff_contDiffAt.mp hcomp).contDiffWithinAt
  have hσ_vel_sm : ∀ α : Fin 2, ContMDiffOn 𝓘(ℝ, Plane) IC₅.tangent ∞
      (fun z => TotalSpace.mk' Coord5 (σ z) (mfderiv 𝓘(ℝ, Plane) IC₅ σ z (WeylBlackLens.dir α))) U := by
    intro α z hz
    have hAt : ContMDiffAt 𝓘(ℝ, Plane) IC₅ ∞ σ z := hσ_sm.contMDiffAt (hU.mem_nhds hz)
    have ht : ContMDiffAt (𝓘(ℝ, Plane)).tangent IC₅.tangent ∞
        (tangentMap 𝓘(ℝ, Plane) IC₅ σ) (TotalSpace.mk' Plane z (WeylBlackLens.dir α)) :=
      hAt.contMDiffAt_tangentMap (X := TotalSpace.mk' Plane z (WeylBlackLens.dir α)) (by simp)
    have hsec : ContMDiffAt 𝓘(ℝ, Plane) (𝓘(ℝ, Plane)).tangent ∞
        (fun w : Plane => (TotalSpace.mk' Plane w (WeylBlackLens.dir α : TangentSpace 𝓘(ℝ, Plane) w) :
          TangentBundle 𝓘(ℝ, Plane) Plane)) z := by
      rw [Bundle.contMDiffAt_section]
      have htriv : (fun x : Plane => (trivializationAt Plane (TangentSpace 𝓘(ℝ, Plane)) z
          (TotalSpace.mk' Plane x (WeylBlackLens.dir α : TangentSpace 𝓘(ℝ, Plane) x) :
            TangentBundle 𝓘(ℝ, Plane) Plane)).2) = fun _ => WeylBlackLens.dir α := by
        funext x; simp
      rw [htriv]; exact contMDiffAt_const
    exact (ht.comp z hsec).contMDiffWithinAt
  have hmix_sm : ∀ r α, ContDiffOn ℝ ∞ (fun z => mix z r α) U := by
    intro r α z hz
    have hK_comp : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5).tangent ∞
        (fun w => TotalSpace.mk' Coord5 (σ w) (killingFieldM S r (σ w))) z :=
      (killingFieldM_smooth S r (σ z)).comp z (hσ_sm.contMDiffAt (hU.mem_nhds hz))
    have hV_comp : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5).tangent ∞
        (fun w => TotalSpace.mk' Coord5 (σ w) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ w (WeylBlackLens.dir α))) z :=
      (hσ_vel_sm α).contMDiffAt (hU.mem_nhds hz)
    have hform_comp : ContMDiffAt 𝓘(ℝ, Plane)
        (𝓘(ℝ, Coord5).prod 𝓘(ℝ, Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ)) ∞
        (fun w => TotalSpace.mk' (Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ)
          (E := fun x : S.M => TangentSpace 𝓘(ℝ, Coord5) x →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) x →L[ℝ] ℝ)
          (σ w) (S.g.form (σ w))) z :=
      (S.g.smooth_form (σ z)).comp z (hσ_sm.contMDiffAt (hU.mem_nhds hz))
    have htot := ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : S.M => ℝ)
      hform_comp hK_comp hV_comp
    have hsc : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun w => mix w r α) z :=
      (contMDiffAt_totalSpace.mp htot).2
    exact (contMDiffAt_iff_contDiffAt.mp hsc).contDiffWithinAt
  have hbase_sm : ∀ α β, ContDiffOn ℝ ∞ (fun z => h_base z α β) U := by
    intro α β z hz
    have hV1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5).tangent ∞
        (fun w => TotalSpace.mk' Coord5 (σ w) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ w (WeylBlackLens.dir α))) z :=
      (hσ_vel_sm α).contMDiffAt (hU.mem_nhds hz)
    have hV2 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5).tangent ∞
        (fun w => TotalSpace.mk' Coord5 (σ w) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ w (WeylBlackLens.dir β))) z :=
      (hσ_vel_sm β).contMDiffAt (hU.mem_nhds hz)
    have hform_comp : ContMDiffAt 𝓘(ℝ, Plane)
        (𝓘(ℝ, Coord5).prod 𝓘(ℝ, Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ)) ∞
        (fun w => TotalSpace.mk' (Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ)
          (E := fun x : S.M => TangentSpace 𝓘(ℝ, Coord5) x →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) x →L[ℝ] ℝ)
          (σ w) (S.g.form (σ w))) z :=
      (S.g.smooth_form (σ z)).comp z (hσ_sm.contMDiffAt (hU.mem_nhds hz))
    have htot := ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : S.M => ℝ)
      hform_comp hV1 hV2
    have hsc : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun w => h_base w α β) z :=
      (contMDiffAt_totalSpace.mp htot).2
    exact (contMDiffAt_iff_contDiffAt.mp hsc).contDiffWithinAt
  have hG_det_neg : ∀ z ∈ U, (G z).det < 0 := fun z hz =>
    (S.regular_orbit_gram (σ z) (hσ_reg z hz).1 (hσ_reg z hz).2).2
  have hG_sym : ∀ z ∈ U, (G z)ᵀ = G z := fun z _ => by
    ext i j; simp only [G, Matrix.transpose_apply, SmoothVacuumBlackHoleExterior.killingGram,
      Matrix.of_apply]; exact S.g.symmetric (σ z) _ _
  have hprod_sm : ∀ {ι : Type} (s : Finset ι) (f : ι → Plane → ℝ),
      (∀ k ∈ s, ContDiffOn ℝ ∞ (f k) U) → ContDiffOn ℝ ∞ (fun z => ∏ k ∈ s, f k z) U := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => simpa using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Plane => (1 : ℝ)) U)
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))
  have hG_inv_sm : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun z => (G z)⁻¹ i j) U := by
    intro i j
    have hdet_sm : ContDiffOn ℝ ∞ (fun z => (G z).det) U := by
      have heq : (fun z => (G z).det) =
          fun z => ∑ τ : Equiv.Perm (Fin 3), (Equiv.Perm.sign τ : ℝ) * ∏ k : Fin 3, G z (τ k) k := by
        funext z
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]
      rw [heq]
      refine ContDiffOn.sum fun τ _ =>
        contDiffOn_const.mul (hprod_sm Finset.univ (fun k z => G z (τ k) k) (fun k _ => hG_sm (τ k) k))
    have hadj_sm : ContDiffOn ℝ ∞ (fun z => (G z).adjugate i j) U := by
      have heq : (fun z => (G z).adjugate i j) =
          fun z => ∑ τ : Equiv.Perm (Fin 3), (Equiv.Perm.sign τ : ℝ) *
            ∏ k : Fin 3, (Matrix.updateRow (G z) j (Pi.single i (1 : ℝ))) (τ k) k := by
        funext z
        rw [Matrix.adjugate_apply, Matrix.det_apply]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]
      rw [heq]
      refine ContDiffOn.sum fun τ _ =>
        contDiffOn_const.mul (hprod_sm Finset.univ
          (fun k z => (Matrix.updateRow (G z) j (Pi.single i (1 : ℝ))) (τ k) k) fun k _ => ?_)
      by_cases hkj : τ k = j
      · simp only [hkj, Matrix.updateRow_self]; exact contDiffOn_const
      · simp only [Matrix.updateRow_ne hkj]; exact hG_sm (τ k) k
    have heq_inv : (fun z => (G z)⁻¹ i j) = fun z => (G z).adjugate i j / (G z).det := by
      funext z
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]
    rw [heq_inv]
    exact hadj_sm.div hdet_sm (fun z hz => (hG_det_neg z hz).ne)
  have hconn_sm : ∀ r α, ContDiffOn ℝ ∞ (fun z => conn z r α) U := fun r α => by
    have heq : (fun z => conn z r α) = fun z => ∑ s : Fin 3, (G z)⁻¹ r s * mix z s α := by
      funext z; simp [conn, Matrix.mul_apply]
    rw [heq]
    exact ContDiffOn.sum fun s _ => (hG_inv_sm r s).mul (hmix_sm s α)
  have hq_sm : ∀ α β, ContDiffOn ℝ ∞ (fun z => q z α β) U := fun α β => by
    have heq : (fun z => q z α β) =
        fun z => h_base z α β - ∑ s : Fin 3, mix z s α * conn z s β := by
      funext z
      simp only [q, conn, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [heq]
    exact (hbase_sm α β).sub (ContDiffOn.sum fun s _ => (hmix_sm s α).mul (hconn_sm s β))
  have hq_sym : ∀ z ∈ U, (q z)ᵀ = q z := fun z hz => by
    have hb_sym : (h_base z)ᵀ = h_base z := by
      ext α β; simp [h_base, Matrix.transpose_apply]; exact S.g.symmetric _ _ _
    have hGinv_sym : ((G z)⁻¹)ᵀ = (G z)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hG_sym z hz]
    simp only [q, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      hb_sym, hGinv_sym, Matrix.mul_assoc]
  -- 2. Pullback bilinear identity at `planeToSlot z`
  have hpull : ∀ z ∈ U, ∀ u v : Slot → ℝ,
      S.g.form (σ z)
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) u)
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) v) =
      twistedBilinear q G conn z u v := by
    intro z hz u v
    have hG_inv_mul : G z * conn z = mix z := by
      simp only [conn, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hG_det_neg z hz).ne), Matrix.one_mul]
    have hq_add : q z + (conn z)ᵀ * G z * conn z = h_base z := by
      have h1 : (conn z)ᵀ * G z * conn z = (mix z)ᵀ * (G z)⁻¹ * mix z := by
        have hGinv_sym : ((G z)⁻¹)ᵀ = (G z)⁻¹ := by
          rw [Matrix.transpose_nonsing_inv, hG_sym z hz]
        calc (conn z)ᵀ * G z * conn z
            = (mix z)ᵀ * ((G z)⁻¹)ᵀ * (G z * conn z) := by
                simp only [conn, Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (mix z)ᵀ * (G z)⁻¹ * mix z := by rw [hGinv_sym, hG_inv_mul]
      rw [h1]; simp [q]
    have hu_exp : u = ∑ a : Slot, u a • Bridges.slotBasis a := by
      funext s; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Bridges.slotBasis]
      rw [Finset.sum_eq_single s]
      · simp
      · intro a _ has; simp [Ne.symm has]
      · intro h; exact absurd (Finset.mem_univ s) h
    have hv_exp : v = ∑ b : Slot, v b • Bridges.slotBasis b := by
      funext s; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Bridges.slotBasis]
      rw [Finset.sum_eq_single s]
      · simp
      · intro b _ hbs; simp [Ne.symm hbs]
      · intro h; exact absurd (Finset.mem_univ s) h
    have hbasis : ∀ a b : Slot,
        S.g.form (σ z)
          (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) (Bridges.slotBasis a))
          (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) (Bridges.slotBasis b)) =
        twistedMetric q G conn z a b := by
      intro a b
      have hmem0 : (planeToSlot z (.inl 0), planeToSlot z (.inl 1)) ∈ U := by
        simpa [planeToSlot] using hz
      rcases a with α | r <;> rcases b with β | s
      · rw [mfderiv_invMap_inl_zero S hU hσ_sm hz α, mfderiv_invMap_inl_zero S hU hσ_sm hz β]
        simp only [twistedMetric, Matrix.fromBlocks_apply₁₁, hq_add, h_base, Matrix.of_apply]
      · rw [mfderiv_invMap_inl_zero S hU hσ_sm hz α,
            mfderiv_invMap_inr S hU hσ_sm hmem0 s, invMap_planeToSlot, S.g.symmetric]
        have htr : ((conn z)ᵀ * G z) α s = (G z * conn z) s α := by
          have := congrFun (congrFun (show ((conn z)ᵀ * G z)ᵀ = G z * conn z by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose, hG_sym z hz]) s) α
          simpa [Matrix.transpose_apply] using this
        simp only [twistedMetric, Matrix.fromBlocks_apply₁₂, htr, hG_inv_mul, mix, Matrix.of_apply]
      · rw [mfderiv_invMap_inl_zero S hU hσ_sm hz β,
            mfderiv_invMap_inr S hU hσ_sm hmem0 r, invMap_planeToSlot]
        simp only [twistedMetric, Matrix.fromBlocks_apply₂₁, hG_inv_mul, mix, Matrix.of_apply]
      · rw [mfderiv_invMap_inr S hU hσ_sm hmem0 r, mfderiv_invMap_inr S hU hσ_sm hmem0 s,
            invMap_planeToSlot]
        fin_cases r <;> fin_cases s <;> rfl
    have hlin_u : S.g.form (σ z)
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) u)
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) v) =
        ∑ a : Slot, u a * S.g.form (σ z)
          (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) (Bridges.slotBasis a))
          (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) v) := by
      conv_lhs => rw [hu_exp]
      rw [map_sum, map_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul]
    rw [hlin_u]
    unfold twistedBilinear
    refine Finset.sum_congr rfl fun a _ => ?_
    have hlin_v : S.g.form (σ z)
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) (Bridges.slotBasis a))
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) v) =
        ∑ b : Slot, v b * twistedMetric q G conn z a b := by
      conv_lhs => rw [hv_exp]
      rw [map_sum, map_sum]
      simp only [map_smul, smul_eq_mul, hbasis a]
    rw [hlin_v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  -- 3. `IsPosDef2 (q z)` from Lorentzian signature
  have hq_pd : ∀ z ∈ U, WeylMap.IsPosDef2 (q z) := fun z hz =>
    isPosDef2_of_lorentzian_twisted S (hσ_reg z hz)
      (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z)) (hσ_bij z hz)
      (q z) (conn z) (hq_sym z hz) (hpull z hz)
  -- 4. Flatness of `conn` via `exterior_circularity_fiveForm_zero` + `flat_connection_of_circularity_involutivity`
  have hflat : ∀ z ∈ U, ∀ r : Fin 3,
      partialP 0 (fun w => conn w r 1) z = partialP 1 (fun w => conn w r 0) z := by
    obtain ⟨D_M, hcM, htM, _, _⟩ := S.vacuum
    refine flat_connection_of_circularity_involutivity hU hq_sym
      (fun i j => (hG_sm i j).of_le (by simp)) hG_sym
      (fun z hz => (hG_det_neg z hz).ne)
      (fun r α => (hconn_sm r α).of_le (by simp)) ?_
    intro z hz i
    -- Locally invert `F := invMap S σ` around `x₀ := planeToSlot z` to relate `killingExtDeriv` to `2 * g(D_M K_i u, v)`
    let x₀ : Slot → ℝ := planeToSlot z
    have hΩo : IsOpen {y : Slot → ℝ | (y (.inl 0), y (.inl 1)) ∈ U} :=
      hU.preimage ((continuous_apply (Sum.inl 0 : Slot)).prodMk (continuous_apply (Sum.inl 1 : Slot)))
    have hx₀Ω : x₀ ∈ {y : Slot → ℝ | (y (.inl 0), y (.inl 1)) ∈ U} := by
      simpa [x₀, planeToSlot] using hz
    let cM := chartAt Coord5 (σ z)
    have hcM_mem : cM ∈ IsManifold.maximalAtlas IC₅ ∞ S.M := IsManifold.chart_mem_maximalAtlas (σ z)
    have hσc : σ z ∈ cM.source := mem_chart_source Coord5 (σ z)
    let fChart : (Slot → ℝ) → Coord5 := cM ∘ invMap S σ
    have hfChart_sm : ContDiffAt ℝ ∞ fChart x₀ := by
      have h1 := (invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds hx₀Ω)
      have h2 : ContMDiffAt IC₅ IC₅ ∞ (cM : S.M → Coord5) (invMap S σ x₀) := by
        rw [invMap_planeToSlot]; exact contMDiffAt_of_mem_maximalAtlas hcM_mem hσc
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp x₀ h1)
    have hfChart_bij : Function.Bijective (fderiv ℝ fChart x₀) := by
      have h1 := ((invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds hx₀Ω)).mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt IC₅ IC₅ (cM : S.M → Coord5) (invMap S σ x₀) := by
        rw [invMap_planeToSlot]
        exact (contMDiffAt_of_mem_maximalAtlas hcM_mem hσc).mdifferentiableAt (by simp)
      have hcm := mfderiv_comp x₀ h2 h1
      have hfd_eq : (fderiv ℝ fChart x₀ : (Slot → ℝ) → Coord5) =
          mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ fChart x₀ := by
        funext w; rw [mfderiv_eq_fderiv]; rfl
      rw [hfd_eq, hcm]
      have hc_bij : Function.Bijective (mfderiv IC₅ IC₅ (cM : S.M → Coord5) (invMap S σ x₀)) := by
        rw [invMap_planeToSlot]
        obtain ⟨J, hJ⟩ := AtlasConnection.mvfderiv_chart_isInvertible cM hcM_mem hσc
        have : mfderiv IC₅ IC₅ (cM : S.M → Coord5) (σ z) = J.toContinuousLinearMap := hJ.symm
        rw [this]; exact J.bijective
      exact hc_bij.comp (hσ_bij z hz)
    let Leq : (Slot → ℝ) ≃L[ℝ] Coord5 :=
      (LinearEquiv.ofBijective (fderiv ℝ fChart x₀).toLinearMap hfChart_bij).toContinuousLinearEquiv
    have hstr := hfChart_sm.hasStrictFDerivAt (by simp)
    have hstr' : HasStrictFDerivAt fChart (Leq : (Slot → ℝ) →L[ℝ] Coord5) x₀ := hstr
    let eLoc := hstr'.toOpenPartialHomeomorph fChart
    have hx₀e : x₀ ∈ eLoc.source := hstr'.mem_toOpenPartialHomeomorph_source
    have hfx₀ : fChart x₀ = cM (σ z) := by simp [fChart, x₀, invMap_planeToSlot]
    have he_inv_sm : ContDiffAt ℝ ∞ eLoc.symm (fChart x₀) := by
      have hsym_x₀ : eLoc.symm (fChart x₀) = x₀ := eLoc.left_inv hx₀e
      exact eLoc.contDiffAt_symm (hstr'.image_mem_toOpenPartialHomeomorph_target)
        (by rw [hsym_x₀]; exact hstr'.hasFDerivAt)
        (by rw [hsym_x₀]; exact hfChart_sm)
    -- Build smooth coordinate vector fields `U_a` on `S.M` around `σ z` via `cM` and `eLoc.symm`
    let invM : S.M → (Slot → ℝ) := eLoc.symm ∘ cM
    have hinvM_at : invM (σ z) = x₀ := by
      change eLoc.symm (cM (σ z)) = x₀
      rw [← hfx₀]; exact eLoc.left_inv hx₀e
    have hinvM_sm : ContMDiffAt IC₅ 𝓘(ℝ, Slot → ℝ) ∞ invM (σ z) := by
      have hc_at : ContMDiffAt IC₅ IC₅ ∞ (cM : S.M → Coord5) (σ z) :=
        contMDiffAt_of_mem_maximalAtlas hcM_mem hσc
      have he_at : ContMDiffAt IC₅ 𝓘(ℝ, Slot → ℝ) ∞ eLoc.symm (cM (σ z)) := by
        rw [← hfx₀]; exact contMDiffAt_iff_contDiffAt.mpr he_inv_sm
      exact he_at.comp (σ z) hc_at
    have hinvM_left : (invM ∘ invMap S σ) =ᶠ[𝓝 x₀] id := by
      filter_upwards [eLoc.open_source.mem_nhds hx₀e] with y hy
      exact eLoc.left_inv hy
    have hinvM_right : (invMap S σ ∘ invM) =ᶠ[𝓝 (σ z)] id := by
      have hc_cont : ContinuousAt (cM : S.M → Coord5) (σ z) :=
        cM.continuousOn.continuousAt (cM.open_source.mem_nhds hσc)
      have hpre1 : (cM : S.M → Coord5) ⁻¹' eLoc.target ∈ 𝓝 (σ z) :=
        hc_cont.preimage_mem_nhds (eLoc.open_target.mem_nhds (by
          rw [← hfx₀]; exact hstr'.image_mem_toOpenPartialHomeomorph_target))
      have hpre2 : (invMap S σ ∘ invM) ⁻¹' cM.source ∈ 𝓝 (σ z) := by
        have h1 : ContinuousAt (invMap S σ) x₀ :=
          ((invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds hx₀Ω)).continuousAt
        have h2 : ContinuousAt invM (σ z) := hinvM_sm.continuousAt
        have hcomp_c : ContinuousAt (invMap S σ ∘ invM) (σ z) := by
          rw [← hinvM_at] at h1; exact h1.comp h2
        apply hcomp_c.preimage_mem_nhds
        change cM.source ∈ 𝓝 (invMap S σ (invM (σ z)))
        rw [hinvM_at, invMap_planeToSlot]
        exact cM.open_source.mem_nhds hσc
      filter_upwards [cM.open_source.mem_nhds hσc, hpre1, hpre2] with p hpc hpt hpin
      have hce : cM (invMap S σ (invM p)) = cM p := eLoc.right_inv hpt
      exact cM.injOn hpin hpc hce
    have hinvM_deriv_inv : (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (σ z)).IsInvertible := by
      have hF_md : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ :=
        ((invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds hx₀Ω)).mdifferentiableAt (by simp)
      have hmk_inv : ∀ (p₁ : S.M) (hp₁ : invMap S σ x₀ = p₁)
          (hL_ev : (invM ∘ invMap S σ) =ᶠ[𝓝 x₀] id)
          (hR_ev : (invMap S σ ∘ invM) =ᶠ[𝓝 p₁] id)
          (hinv_md : MDifferentiableAt IC₅ 𝓘(ℝ, Slot → ℝ) invM p₁)
          (hinv_p₁ : invM p₁ = x₀),
          (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM p₁).IsInvertible := by
        intro p₁ hp₁ hL_ev hR_ev hinv_md hinv_p₁
        subst hp₁
        have hcomp1 : (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ x₀)).comp
            (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀) =
            ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Slot → ℝ) x₀) := by
          rw [← mfderiv_comp x₀ hinv_md hF_md, Filter.EventuallyEq.mfderiv_eq hL_ev]; exact mfderiv_id
        have hcomp2 : ∀ (y₁ : Slot → ℝ) (hy₁ : invM (invMap S σ x₀) = y₁),
            (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y₁).comp
              (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ x₀)) =
              ContinuousLinearMap.id ℝ (TangentSpace IC₅ (invMap S σ x₀)) := by
          intro y₁ hy₁
          subst hy₁
          have hF_md' : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (invM (invMap S σ x₀)) := by
            rw [hinv_p₁]; exact hF_md
          rw [← mfderiv_comp (invMap S σ x₀) hF_md' hinv_md, Filter.EventuallyEq.mfderiv_eq hR_ev]
          exact mfderiv_id
        have hcomp2' := hcomp2 (invM (invMap S σ x₀)) rfl
        have hF_eq : ∀ (y₁ : Slot → ℝ) (hy₁ : invM (invMap S σ x₀) = y₁) (w : Slot → ℝ),
            mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y₁ w =
              mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (invM (invMap S σ x₀)) w := by
          rintro _ rfl _; rfl
        refine ⟨{
          toFun := mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ x₀)
          invFun := fun v => mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ v
          map_add' := map_add _
          map_smul' := map_smul _
          left_inv := fun w => by
            have h := congrArg (fun T => T w) hcomp2'
            simp only [ContinuousLinearMap.comp_apply] at h
            have h' : mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀
                (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ x₀) w) =
                mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (invM (invMap S σ x₀))
                  (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ x₀) w) :=
              hF_eq x₀ hinv_p₁ _
            exact h'.trans h
          right_inv := fun w => by
            have h := congrArg (fun T => T w) hcomp1
            exact h
          continuous_toFun := (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ x₀)).continuous
          continuous_invFun := (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀).continuous }, rfl⟩
      exact hmk_inv (σ z) (invMap_planeToSlot S σ z) hinvM_left hinvM_right
        (hinvM_sm.mdifferentiableAt (by simp)) hinvM_at
    let Uf : (Slot → ℝ) → PseudoRiemannianMetric.TangentField IC₅ S.M := fun a =>
      VectorField.mpullback IC₅ 𝓘(ℝ, Slot → ℝ) invM (fun _ => a)
    have hUf_const_sm : ∀ a : Slot → ℝ,
        ContMDiffAt 𝓘(ℝ, Slot → ℝ) (𝓘(ℝ, Slot → ℝ)).tangent ∞
          (fun y : Slot → ℝ => (TotalSpace.mk' (Slot → ℝ) y (a : TangentSpace 𝓘(ℝ, Slot → ℝ) y) :
            TangentBundle 𝓘(ℝ, Slot → ℝ) (Slot → ℝ))) (invM (σ z)) := fun a => by
      rw [Bundle.contMDiffAt_section]
      have htriv : (fun y : Slot → ℝ => (trivializationAt (Slot → ℝ) (TangentSpace 𝓘(ℝ, Slot → ℝ))
          (invM (σ z)) (TotalSpace.mk' (Slot → ℝ) y (a : TangentSpace 𝓘(ℝ, Slot → ℝ) y) :
            TangentBundle 𝓘(ℝ, Slot → ℝ) (Slot → ℝ))).2) = fun _ => a := by
        funext y; simp
      rw [htriv]; exact contMDiffAt_const
    have hUf_md : ∀ a : Slot → ℝ, MDifferentiableAt IC₅ IC₅.tangent (T% (Uf a)) (σ z) := fun a =>
      (hUf_const_sm a).mdifferentiableAt (by simp)
        |>.mpullback_vectorField hinvM_sm hinvM_deriv_inv (by simp)
    have hUf_val : ∀ a : Slot → ℝ, ∀ᶠ y in 𝓝 x₀,
        Uf a (invMap S σ y) = mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y a := by
      intro a
      have hF_cont : ContinuousAt (invMap S σ) x₀ :=
        ((invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds hx₀Ω)).continuousAt
      have hpre_open : invMap S σ ⁻¹' (cM.source ∩ (cM : S.M → Coord5) ⁻¹' eLoc.target) ∈ 𝓝 x₀ := by
        apply hF_cont.preimage_mem_nhds
        have hc_cont : ContinuousAt (cM : S.M → Coord5) (σ z) :=
          cM.continuousOn.continuousAt (cM.open_source.mem_nhds hσc)
        rw [invMap_planeToSlot]
        exact inter_mem (cM.open_source.mem_nhds hσc)
          (hc_cont.preimage_mem_nhds (eLoc.open_target.mem_nhds (hfx₀ ▸ eLoc.map_source hx₀e)))
      have he_ev : ∀ᶠ w in 𝓝 (fChart x₀), ContDiffAt ℝ 1 eLoc.symm w :=
        (he_inv_sm.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
      have hdiff_e_ev : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ eLoc.symm (cM (invMap S σ y)) :=
        (hfChart_sm.continuousAt.eventually he_ev).mono fun y hy => hy.differentiableAt one_ne_zero
      filter_upwards [hΩo.mem_nhds hx₀Ω, eLoc.open_source.mem_nhds hx₀e, hpre_open, hdiff_e_ev] with
        y hyΩ hye ⟨hyc, hyt⟩ hy_e_diff
      have hinv_eq : (invM ∘ invMap S σ) =ᶠ[𝓝 y] id := by
        filter_upwards [eLoc.open_source.mem_nhds hye] with w hw
        exact eLoc.left_inv hw
      have hinv_y : invM (invMap S σ y) = y := eLoc.left_inv hye
      have hright_eq : (invMap S σ ∘ invM) =ᶠ[𝓝 (invMap S σ y)] id := by
        have hc_cont : ContinuousAt (cM : S.M → Coord5) (invMap S σ y) :=
          cM.continuousOn.continuousAt (cM.open_source.mem_nhds hyc)
        have hF_cont_y : ContinuousAt (invMap S σ) y :=
          ((invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds hyΩ)).continuousAt
        have he_cont_y : ContinuousAt eLoc.symm (cM (invMap S σ y)) :=
          eLoc.continuousOn_invFun.continuousAt (eLoc.open_target.mem_nhds hyt)
        have hcomp_c : ContinuousAt (invMap S σ ∘ invM) (invMap S σ y) := by
          change ContinuousAt (invMap S σ ∘ (eLoc.symm ∘ cM)) (invMap S σ y)
          have h1 : ContinuousAt (eLoc.symm ∘ cM) (invMap S σ y) := he_cont_y.comp hc_cont
          rw [← hinv_y] at hF_cont_y; exact hF_cont_y.comp h1
        have hpre_cM : (invMap S σ ∘ invM) ⁻¹' cM.source ∈ 𝓝 (invMap S σ y) := by
          apply hcomp_c.preimage_mem_nhds
          change cM.source ∈ 𝓝 (invMap S σ (invM (invMap S σ y)))
          rw [hinv_y]; exact cM.open_source.mem_nhds hyc
        filter_upwards [cM.open_source.mem_nhds hyc,
          hc_cont.preimage_mem_nhds (eLoc.open_target.mem_nhds hyt), hpre_cM] with q hqc hqt hqin
        exact cM.injOn hqin hqc (eLoc.right_inv hqt)
      have hinv_md_y : MDifferentiableAt IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ y) := by
        have hce : MDifferentiableAt IC₅ IC₅ (cM : S.M → Coord5) (invMap S σ y) :=
          (contMDiffAt_of_mem_maximalAtlas hcM_mem hyc).mdifferentiableAt (by simp)
        exact hy_e_diff.mdifferentiableAt.comp (invMap S σ y) hce
      have hF_md_y : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y :=
        ((invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds hyΩ)).mdifferentiableAt (by simp)
      have hcomp1 : (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ y)).comp
          (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y) =
          ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Slot → ℝ) y) := by
        rw [← mfderiv_comp y hinv_md_y hF_md_y, Filter.EventuallyEq.mfderiv_eq hinv_eq]; exact mfderiv_id
      have hcomp2' : (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (invM (invMap S σ y))).comp
          (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ y)) =
          ContinuousLinearMap.id ℝ (TangentSpace IC₅ (invMap S σ y)) := by
        have hF_md' : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (invM (invMap S σ y)) := by
          rw [hinv_y]; exact hF_md_y
        rw [← mfderiv_comp (invMap S σ y) hF_md' hinv_md_y, Filter.EventuallyEq.mfderiv_eq hright_eq]
        exact mfderiv_id
      have hF_eq_y : ∀ (y₁ : Slot → ℝ) (hy₁ : invM (invMap S σ y) = y₁) (w : Slot → ℝ),
          mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y₁ w =
            mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (invM (invMap S σ y)) w := by
        rintro _ rfl _; rfl
      have hA_inv : (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ y)).IsInvertible :=
        ⟨{ toFun := mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ y)
           invFun := fun v => mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y v
           map_add' := map_add _
           map_smul' := map_smul _
           left_inv := fun w => by
             have h := congrArg (fun T => T w) hcomp2'
             simp only [ContinuousLinearMap.comp_apply] at h
             exact (hF_eq_y y hinv_y _).trans h
           right_inv := fun w => by
             have h := congrArg (fun T => T w) hcomp1
             simp only [ContinuousLinearMap.comp_apply] at h
             exact h
           continuous_toFun := (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ y)).continuous
           continuous_invFun := (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y).continuous }, rfl⟩
      calc Uf a (invMap S σ y)
          = (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y)
              ((mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ y)) (Uf a (invMap S σ y))) := by
              have h := congrArg (fun T => T (Uf a (invMap S σ y))) hcomp2'
              simp only [ContinuousLinearMap.comp_apply] at h
              exact ((hF_eq_y y hinv_y _).trans h).symm
        _ = mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y a := by
              congr 1; exact hA_inv.self_apply_inverse a
    -- Compare `killingExtDeriv G conn i z u v` with `2 * S.g.form (σ z) (D_M (K_i) (σ z) (dF u)) (dF v)`
    have hKext : ∀ u v : Slot → ℝ,
        killingExtDeriv G conn i z u v =
          2 * S.g.form (σ z)
            (D_M (killingFieldM S i) (σ z) (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ u))
            (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ v) := by
      intro u v
      have hUf_at : ∀ a : Slot → ℝ,
          Uf a (σ z) = mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ a := fun a => by
        have hself := (hUf_val a).self_of_nhds
        rwa [invMap_planeToSlot] at hself
      -- 1. `[Uf u, Uf v] (σ z) = 0` by pullback of constant vector fields along `invM`
      have hbr0 : VectorField.mlieBracket IC₅ (Uf u) (Uf v) (σ z) = 0 := by
        let _ : IsManifold IC₅ (minSmoothness ℝ 2) S.M := by
          simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold IC₅ 2 S.M)
        let _ : IsManifold 𝓘(ℝ, Slot → ℝ) (minSmoothness ℝ 2) (Slot → ℝ) := by
          simpa only [minSmoothness_of_isRCLikeNormedField] using
            (inferInstance : IsManifold 𝓘(ℝ, Slot → ℝ) 2 (Slot → ℝ))
        have hmd_c : ∀ a : Slot → ℝ,
            MDifferentiableAt 𝓘(ℝ, Slot → ℝ) (𝓘(ℝ, Slot → ℝ)).tangent
              (fun y : Slot → ℝ => (TotalSpace.mk' (Slot → ℝ) y (a : TangentSpace 𝓘(ℝ, Slot → ℝ) y) :
                TangentBundle 𝓘(ℝ, Slot → ℝ) (Slot → ℝ))) (invM (σ z)) := fun a =>
          (hUf_const_sm a).mdifferentiableAt (by simp)
        have hpb := VectorField.mpullback_mlieBracket (I := IC₅) (I' := 𝓘(ℝ, Slot → ℝ))
          (hmd_c u) (hmd_c v) hinvM_sm (by simp)
        have hconst_br : VectorField.mlieBracket 𝓘(ℝ, Slot → ℝ)
            (fun _ : Slot → ℝ => u) (fun _ : Slot → ℝ => v) (invM (σ z)) = 0 := by
          rw [← VectorField.mlieBracketWithin_univ,
              VectorField.mlieBracketWithin_eq_lieBracketWithin,
              VectorField.lieBracketWithin_univ]
          simp [VectorField.lieBracket]
        rw [← hpb]
        change (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (σ z)).inverse
          (VectorField.mlieBracket 𝓘(ℝ, Slot → ℝ) (fun _ : Slot → ℝ => u) (fun _ : Slot → ℝ => v) (invM (σ z))) = 0
        rw [hconst_br, map_zero]
      -- 2. Torsion-free symmetry + Killing skew-symmetry
      have hD_comm : D_M (Uf v) (σ z) (Uf u (σ z)) = D_M (Uf u) (σ z) (Uf v (σ z)) := by
        have ht := D_M.torsion_eq_zero_iff.mp htM (hUf_md u) (hUf_md v)
        rw [hbr0] at ht
        exact sub_eq_zero.mp ht
      have hK_skew :
          S.g.form (σ z) (D_M (killingFieldM S i) (σ z) (Uf v (σ z))) (Uf u (σ z)) =
            - S.g.form (σ z) (D_M (killingFieldM S i) (σ z) (Uf u (σ z))) (Uf v (σ z)) := by
        have hmdK : ∀ q ∈ (Set.univ : Set S.M),
            MDifferentiableAt IC₅ IC₅.tangent (T% (killingFieldM S i)) q := fun q _ =>
          (killingFieldM_smooth S i q).mdifferentiableAt (by simp)
        have hdef := (S.g.toPseudoRiemannianMetric.isIntrinsicKillingOn_iff_deformation D_M hcM htM
          (killingFieldM S i) Set.univ hmdK).mp (killingFieldM_killing S i) (σ z) trivial
        have h0 := DFunLike.congr_fun (DFunLike.congr_fun hdef (Uf u (σ z))) (Uf v (σ z))
        change S.g.form (σ z) (D_M (killingFieldM S i) (σ z) (Uf u (σ z))) (Uf v (σ z)) +
          S.g.form (σ z) (D_M (killingFieldM S i) (σ z) (Uf v (σ z))) (Uf u (σ z)) = 0 at h0
        linarith
      -- 3. Metric compatibility relates `2 * g(D_M K_i (dF u), dF v)` to difference of directional derivatives
      have hmdKi : MDifferentiableAt IC₅ IC₅.tangent (T% (killingFieldM S i)) (σ z) :=
        (killingFieldM_smooth S i (σ z)).mdifferentiableAt (by simp)
      let rate (a b : Slot → ℝ) : ℝ :=
        mfderiv IC₅ 𝓘(ℝ, ℝ) (S.g.toPseudoRiemannianMetric.pairField (killingFieldM S i) (Uf b)) (σ z) (Uf a (σ z))
      have hc1 : rate u v =
          S.g.form (σ z) (D_M (killingFieldM S i) (σ z) (Uf u (σ z))) (Uf v (σ z)) +
          S.g.form (σ z) (D_M (Uf v) (σ z) (Uf u (σ z))) (killingFieldM S i (σ z)) :=
        hcM (σ z) (killingFieldM S i) (Uf v) hmdKi (hUf_md v) (Uf u (σ z))
      have hc2 : rate v u =
          S.g.form (σ z) (D_M (killingFieldM S i) (σ z) (Uf v (σ z))) (Uf u (σ z)) +
          S.g.form (σ z) (D_M (Uf u) (σ z) (Uf v (σ z))) (killingFieldM S i (σ z)) :=
        hcM (σ z) (killingFieldM S i) (Uf u) hmdKi (hUf_md u) (Uf v (σ z))
      have hdiff_rate : rate u v - rate v u =
          2 * S.g.form (σ z) (D_M (killingFieldM S i) (σ z) (Uf u (σ z))) (Uf v (σ z)) := by
        rw [hc1, hc2, hD_comm, hK_skew]; ring
      -- 4. Compute each directional derivative by pulling back along `invMap S σ` at `x₀`
      have hrate_eval : ∀ a b : Slot → ℝ, rate a b =
          (∑ α : Fin 2, ∑ β : Fin 2, partialP α (fun w => (G w * conn w) i β) z * a (.inl α) * b (.inl β)) +
          (∑ α : Fin 2, ∑ r : Fin 3, partialP α (fun w => G w i r) z * a (.inl α) * b (.inr r)) := by
        intro a b
        let fb : (Slot → ℝ) → ℝ := fun y => killingOneForm G conn i (y (.inl 0), y (.inl 1)) b
        have hev : (S.g.toPseudoRiemannianMetric.pairField (killingFieldM S i) (Uf b) ∘ invMap S σ) =ᶠ[𝓝 x₀] fb := by
          filter_upwards [hΩo.mem_nhds hx₀Ω, hUf_val b] with y hyΩ hyU
          simp only [Function.comp_apply, PseudoRiemannianMetric.pairField, hyU]
          rw [← mfderiv_invMap_inr S hU hσ_sm hyΩ i, invMap_metric_invariant S hU hσ_sm hyΩ,
              hpull (y (.inl 0), y (.inl 1)) hyΩ, twistedBilinear_killing_eq_oneForm]
        have hF_md0 : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ :=
          ((invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds hx₀Ω)).mdifferentiableAt (by simp)
        have hpair_md : MDifferentiableAt IC₅ 𝓘(ℝ, ℝ)
            (S.g.toPseudoRiemannianMetric.pairField (killingFieldM S i) (Uf b)) (σ z) :=
          S.g.toPseudoRiemannianMetric.pairField_mdifferentiableAt (killingFieldM S i) (Uf b) (σ z) hmdKi (hUf_md b)
        have hcomp_mf :
            fderiv ℝ (S.g.toPseudoRiemannianMetric.pairField (killingFieldM S i) (Uf b) ∘ invMap S σ) x₀ a =
            rate a b := by
          have h := mfderiv_comp_apply (I := 𝓘(ℝ, Slot → ℝ)) (I' := IC₅) (I'' := 𝓘(ℝ, ℝ))
            (g := S.g.toPseudoRiemannianMetric.pairField (killingFieldM S i) (Uf b))
            (f := invMap S σ) x₀ (by rw [invMap_planeToSlot]; exact hpair_md) hF_md0 a
          rw [mfderiv_eq_fderiv] at h
          have h1 : mfderiv IC₅ 𝓘(ℝ, ℝ)
              (S.g.toPseudoRiemannianMetric.pairField (killingFieldM S i) (Uf b)) (invMap S σ x₀)
              (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ a) =
            mfderiv IC₅ 𝓘(ℝ, ℝ)
              (S.g.toPseudoRiemannianMetric.pairField (killingFieldM S i) (Uf b)) (σ z)
              (Uf a (σ z)) := by
            have heq : invMap S σ x₀ = σ z := invMap_planeToSlot S σ z
            have hval : (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ a : Coord5) = (Uf a (σ z) : Coord5) :=
              (hUf_at a).symm
            generalize (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ a : Coord5) = v1 at hval ⊢
            generalize (Uf a (σ z) : Coord5) = v2 at hval ⊢
            subst hval
            rw [heq]
          exact h.trans h1
        rw [← hcomp_mf, hev.fderiv_eq]
        -- Compute `fderiv ℝ fb x₀ a` using the continuous linear projection `projP : (Slot → ℝ) →L[ℝ] Plane`
        let projP : (Slot → ℝ) →L[ℝ] Plane :=
          (ContinuousLinearMap.proj (R := ℝ) (.inl 0 : Slot)).prod
            (ContinuousLinearMap.proj (R := ℝ) (.inl 1 : Slot))
        have hproj_x₀ : projP x₀ = z := rfl
        have hproj_a : projP a = a (.inl 0) • WeylBlackLens.dir 0 + a (.inl 1) • WeylBlackLens.dir 1 := by
          ext <;> simp [projP, WeylBlackLens.dir]
        have hGC_diff : ∀ β : Fin 2, DifferentiableAt ℝ (fun w => (G w * conn w) i β) z := fun β => by
          have heq : (fun w => (G w * conn w) i β) = fun w => ∑ s : Fin 3, G w i s * conn w s β := by
            funext w; simp [Matrix.mul_apply]
          rw [heq]
          exact ((ContDiffOn.sum fun s _ => (hG_sm i s).mul (hconn_sm s β)).contDiffAt
            (hU.mem_nhds hz)).differentiableAt (by simp)
        have hG_diff : ∀ r : Fin 3, DifferentiableAt ℝ (fun w => G w i r) z := fun r =>
          ((hG_sm i r).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
        have hfd1 : HasFDerivAt
            (fun y : Slot → ℝ => ∑ β : Fin 2, (G (projP y) * conn (projP y)) i β * b (.inl β))
            (∑ β : Fin 2, (b (.inl β)) • ((fderiv ℝ (fun w => (G w * conn w) i β) z).comp projP)) x₀ := by
          refine HasFDerivAt.fun_sum fun β _ => ?_
          have hcomp1 : HasFDerivAt (fun w => (G w * conn w) i β)
              (fderiv ℝ (fun w => (G w * conn w) i β) z) (projP x₀) := by
            rw [hproj_x₀]; exact (hGC_diff β).hasFDerivAt
          have h1 := (hcomp1.comp x₀ projP.hasFDerivAt).mul_const (b (.inl β))
          simpa [smul_eq_mul, mul_comm] using h1
        have hfd2 : HasFDerivAt
            (fun y : Slot → ℝ => ∑ r : Fin 3, G (projP y) i r * b (.inr r))
            (∑ r : Fin 3, (b (.inr r)) • ((fderiv ℝ (fun w => G w i r) z).comp projP)) x₀ := by
          refine HasFDerivAt.fun_sum fun r _ => ?_
          have hcomp2 : HasFDerivAt (fun w => G w i r)
              (fderiv ℝ (fun w => G w i r) z) (projP x₀) := by
            rw [hproj_x₀]; exact (hG_diff r).hasFDerivAt
          have h1 := (hcomp2.comp x₀ projP.hasFDerivAt).mul_const (b (.inr r))
          simpa [smul_eq_mul, mul_comm] using h1
        have hfd_fb : HasFDerivAt fb
            ((∑ β : Fin 2, (b (.inl β)) • ((fderiv ℝ (fun w => (G w * conn w) i β) z).comp projP)) +
             (∑ r : Fin 3, (b (.inr r)) • ((fderiv ℝ (fun w => G w i r) z).comp projP))) x₀ :=
          hfd1.add hfd2
        rw [hfd_fb.fderiv]
        simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply,
          ContinuousLinearMap.comp_apply, smul_eq_mul, hproj_a, map_add, map_smul]
        simp only [Fin.sum_univ_two, Fin.sum_univ_three, partialP]
        ring
      rw [← hUf_at u, ← hUf_at v, ← hdiff_rate, hrate_eval u v, hrate_eval v u]
      unfold killingExtDeriv
      simp only [Fin.sum_univ_two, Fin.sum_univ_three]
      ring
    -- Plug into `exterior_circularity_fiveForm_zero`!
    let w5 : Fin 5 → Slot → ℝ :=
      ![Bridges.slotBasis (.inr 0), Bridges.slotBasis (.inr 1), Bridges.slotBasis (.inr 2),
        horizontalLift conn 0 z, horizontalLift conn 1 z]
    have h5 := exterior_circularity_fiveForm_zero S D_M hcM htM i (hσ_reg z hz).1
      (fun k => mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ (w5 k))
    have hmatch :
        OrbitSpace.wedge5
          (fun x => twistedBilinear q G conn z (Bridges.slotBasis (.inr 0)) x)
          (fun x => twistedBilinear q G conn z (Bridges.slotBasis (.inr 1)) x)
          (fun x => twistedBilinear q G conn z (Bridges.slotBasis (.inr 2)) x)
          (killingExtDeriv G conn i z) w5 =
        2 * OrbitSpace.wedge5
          (fun u => S.g.form (σ z) (S.T (σ z)) u)
          (fun u => S.g.form (σ z) (S.Φ₁ (σ z)) u)
          (fun u => S.g.form (σ z) (S.Φ₂ (σ z)) u)
          (fun u w => S.g.form (σ z) (D_M (killingFieldM S i) (σ z) u) w)
          (fun k => mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ (w5 k)) := by
      unfold OrbitSpace.wedge5
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hKpair : ∀ r : Fin 3, ∀ v : Slot → ℝ,
          twistedBilinear q G conn z (Bridges.slotBasis (.inr r)) v =
            S.g.form (σ z) (killingFieldM S r (σ z))
              (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ v) := fun r v => by
        rw [← hpull z hz (Bridges.slotBasis (.inr r)) v,
            mfderiv_invMap_inr S hU hσ_sm hx₀Ω r, invMap_planeToSlot]
      dsimp only
      rw [hKpair 0, hKpair 1, hKpair 2, hKext]
      change _ = 2 * ((Equiv.Perm.sign τ : ℝ) *
        S.g.form (σ z) (killingFieldM S 0 (σ z)) _ *
        S.g.form (σ z) (killingFieldM S 1 (σ z)) _ *
        S.g.form (σ z) (killingFieldM S 2 (σ z)) _ *
        S.g.form (σ z) (D_M (killingFieldM S i) (σ z) _) _)
      ring
    rw [hmatch, h5, mul_zero]
  exact ⟨hG_sm, hconn_sm, hq_sm, hq_pd, hpull, hflat⟩

/-- `S.stationFlow s` pushes each Killing vector field `killingFieldM S r` forward to itself. -/
theorem killingFieldM_pushforward_station (S : SmoothVacuumBlackHoleExterior) (s : ℝ)
    (r : Fin 3) (p : S.M) :
    mfderiv IC₅ IC₅ (S.stationFlow s) p (killingFieldM S r p) =
      killingFieldM S r (S.stationFlow s p) := by
  let orb : ℝ → S.M → S.M :=
    match r with
    | 0 => fun u q => S.stationFlow u q
    | 1 => fun u q => S.axialFlow u 0 q
    | 2 => fun u q => S.axialFlow 0 u q
  have horb_sm : ∀ q, MDifferentiableAt 𝓘(ℝ, ℝ) IC₅ (fun u => orb u q) (0 : ℝ) := fun q => by
    fin_cases r
    · exact (S.station_smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) _
    · exact (S.axial_smooth.comp ((contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const)).mdifferentiable (by simp) _
    · exact (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)).mdifferentiable (by simp) _
  have horb0 : orb 0 p = p := by
    fin_cases r
    · exact S.station_zero p
    · exact S.axial_zero p
    · exact S.axial_zero p
  have hcomm : S.stationFlow s ∘ (fun u => orb u p) = fun u => orb u (S.stationFlow s p) := by
    funext u; fin_cases r
    · simp only [Function.comp_apply, orb, ← S.station_add, add_comm]
    · simp only [Function.comp_apply, orb, S.flow_comm]
    · simp only [Function.comp_apply, orb, S.flow_comm]
  have hgen : ∀ q, mfderiv 𝓘(ℝ, ℝ) IC₅ (fun u => orb u q) (0 : ℝ) (1 : ℝ) = killingFieldM S r q := fun q => by
    fin_cases r
    · exact (S.T_gen q).symm
    · exact (S.Φ₁_gen q).symm
    · exact (S.Φ₂_gen q).symm
  have hcomp := mfderiv_comp_apply (g := S.stationFlow s) (f := fun u => orb u p) (0 : ℝ)
    ((stationFlow_contMDiff S s).mdifferentiable (by simp) _) (horb_sm p) (1 : ℝ)
  rw [hcomm, hgen (S.stationFlow s p)] at hcomp
  have haux : ∀ {q : S.M} (hq : q = p) (v : TangentSpace IC₅ q),
      HEq v (killingFieldM S r p) →
      mfderiv IC₅ IC₅ (S.stationFlow s) q v = killingFieldM S r (S.stationFlow s p) →
      mfderiv IC₅ IC₅ (S.stationFlow s) p (killingFieldM S r p) =
        killingFieldM S r (S.stationFlow s p) := by
    rintro _ rfl _ hv h; rw [← eq_of_heq hv]; exact h
  exact haux horb0 _ (heq_of_eq (hgen p)) hcomp.symm

/-- `S.axialFlow θ₁ θ₂` pushes each Killing vector field `killingFieldM S r` forward to itself. -/
theorem killingFieldM_pushforward_axial (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ)
    (r : Fin 3) (p : S.M) :
    mfderiv IC₅ IC₅ (S.axialFlow θ₁ θ₂) p (killingFieldM S r p) =
      killingFieldM S r (S.axialFlow θ₁ θ₂ p) := by
  let orb : ℝ → S.M → S.M :=
    match r with
    | 0 => fun u q => S.stationFlow u q
    | 1 => fun u q => S.axialFlow u 0 q
    | 2 => fun u q => S.axialFlow 0 u q
  have horb_sm : ∀ q, MDifferentiableAt 𝓘(ℝ, ℝ) IC₅ (fun u => orb u q) (0 : ℝ) := fun q => by
    fin_cases r
    · exact (S.station_smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) _
    · exact (S.axial_smooth.comp ((contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const)).mdifferentiable (by simp) _
    · exact (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)).mdifferentiable (by simp) _
  have horb0 : orb 0 p = p := by
    fin_cases r
    · exact S.station_zero p
    · exact S.axial_zero p
    · exact S.axial_zero p
  have hcomm : S.axialFlow θ₁ θ₂ ∘ (fun u => orb u p) = fun u => orb u (S.axialFlow θ₁ θ₂ p) := by
    funext u; fin_cases r
    · simp only [Function.comp_apply, orb, ← S.flow_comm]
    · simp only [Function.comp_apply, orb, ← S.axial_add]; congr 1 <;> ring
    · simp only [Function.comp_apply, orb, ← S.axial_add]; congr 1 <;> ring
  have hgen : ∀ q, mfderiv 𝓘(ℝ, ℝ) IC₅ (fun u => orb u q) (0 : ℝ) (1 : ℝ) = killingFieldM S r q := fun q => by
    fin_cases r
    · exact (S.T_gen q).symm
    · exact (S.Φ₁_gen q).symm
    · exact (S.Φ₂_gen q).symm
  have hcomp := mfderiv_comp_apply (g := S.axialFlow θ₁ θ₂) (f := fun u => orb u p) (0 : ℝ)
    ((axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) _) (horb_sm p) (1 : ℝ)
  rw [hcomm, hgen (S.axialFlow θ₁ θ₂ p)] at hcomp
  have haux : ∀ {q : S.M} (hq : q = p) (v : TangentSpace IC₅ q),
      HEq v (killingFieldM S r p) →
      mfderiv IC₅ IC₅ (S.axialFlow θ₁ θ₂) q v = killingFieldM S r (S.axialFlow θ₁ θ₂ p) →
      mfderiv IC₅ IC₅ (S.axialFlow θ₁ θ₂) p (killingFieldM S r p) =
        killingFieldM S r (S.axialFlow θ₁ θ₂ p) := by
    rintro _ rfl _ hv h; rw [← eq_of_heq hv]; exact h
  exact haux horb0 _ (heq_of_eq (hgen p)) hcomp.symm

/-- The `3×3` Killing Gram matrix `S.killingGram` is invariant under `S.stationFlow` and `S.axialFlow`. -/
theorem killingGram_station_axial (S : SmoothVacuumBlackHoleExterior) (s θ₁ θ₂ : ℝ) (p : S.M) :
    S.killingGram (S.stationFlow s (S.axialFlow θ₁ θ₂ p)) = S.killingGram p := by
  ext i j
  have hkm : ∀ (q : S.M) (r : Fin 3),
      ![S.T q, S.Φ₁ q, S.Φ₂ q] r = killingFieldM S r q := fun q r => by fin_cases r <;> rfl
  simp only [SmoothVacuumBlackHoleExterior.killingGram, Matrix.of_apply, hkm]
  rw [← killingFieldM_pushforward_station S s i, ← killingFieldM_pushforward_station S s j,
      S.station_isom,
      ← killingFieldM_pushforward_axial S θ₁ θ₂ i, ← killingFieldM_pushforward_axial S θ₁ θ₂ j,
      S.axial_isom]

/-- **Local Circular Block-Diagonal Splitting Theorem (Seam C1):**
On any open simply connected planar domain `U ⊆ Plane`, a smooth section `σ : Plane → S.M`
into `regularExterior S` whose orbit map `circularChartMap S σ` is a local diffeomorphism along
`planeToSlot z` (`z ∈ U`) can be gauge-shifted by a smooth `Φ : Plane → Fin 3 → ℝ` into a
smooth circular section `sec z = S.stationFlow (Φ z 0) (S.axialFlow (Φ z 1) (Φ z 2) (σ z))`
pulling back `S.g` along `circularChartMap S sec` directly to
`WeylMap.blockMetric q (fun w => S.killingGram (sec w))` with smooth positive-definite `q`. -/
theorem local_circular_splitting
    (S : SmoothVacuumBlackHoleExterior) {U : Set Plane} {σ : Plane → S.M}
    (hU : IsOpen U) (hSC : SimplyConnectedSpace U)
    (hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) IC₅ ∞ σ U)
    (hσ_reg : ∀ z ∈ U, σ z ∈ regularExterior S)
    (hσ_bij : ∀ z ∈ U,
      Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (planeToSlot z))) :
    ∃ (Φ : Plane → Fin 3 → ℝ) (q : Plane → WeylMap.BaseMat),
      let sec : Plane → S.M := fun z =>
        S.stationFlow (Φ z 0) (S.axialFlow (Φ z 1) (Φ z 2) (σ z))
      (∀ r : Fin 3, ContDiffOn ℝ ∞ (fun z => Φ z r) U) ∧
      ContMDiffOn 𝓘(ℝ, Plane) IC₅ ∞ sec U ∧
      (∀ z ∈ U, sec z ∈ regularExterior S) ∧
      (∀ a b : Fin 2, ContDiffOn ℝ ∞ (fun z => q z a b) U) ∧
      (∀ z ∈ U, WeylMap.IsPosDef2 (q z)) ∧
      (∀ z ∈ U, ∀ (t θ₁ θ₂ : ℝ) (i j : Slot),
        let v : Slot → ℝ := fun s => match s with
          | .inl 0 => z.1 | .inl 1 => z.2 | .inr 0 => t | .inr 1 => θ₁ | .inr 2 => θ₂
        S.g.form (circularChartMap S sec v)
          (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S sec) v (Pi.single i 1))
          (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S sec) v (Pi.single j 1)) =
        WeylMap.blockMetric q (fun w => S.killingGram (sec w)) z i j) ∧
      (∀ z ∈ U, ∀ (t θ₁ θ₂ : ℝ),
        let v : Slot → ℝ := fun s => match s with
          | .inl 0 => z.1 | .inl 1 => z.2 | .inr 0 => t | .inr 1 => θ₁ | .inr 2 => θ₂
        Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S sec) v)) := by
  let G : Plane → Matrix (Fin 3) (Fin 3) ℝ := fun z => S.killingGram (σ z)
  let mix : Plane → Matrix (Fin 3) (Fin 2) ℝ := fun z =>
    Matrix.of fun r α => S.g.form (σ z) (killingFieldM S r (σ z))
      (mfderiv 𝓘(ℝ, Plane) IC₅ σ z (WeylBlackLens.dir α))
  let h_base : Plane → BaseMat := fun z =>
    Matrix.of fun α β => S.g.form (σ z)
      (mfderiv 𝓘(ℝ, Plane) IC₅ σ z (WeylBlackLens.dir α))
      (mfderiv 𝓘(ℝ, Plane) IC₅ σ z (WeylBlackLens.dir β))
  let conn : Plane → Matrix (Fin 3) (Fin 2) ℝ := fun z => (G z)⁻¹ * mix z
  let q : Plane → BaseMat := fun z => h_base z - (mix z)ᵀ * (G z)⁻¹ * mix z
  obtain ⟨_, hconn_sm, hq_sm, hq_pd, hpull, hflat⟩ :=
    circularity_flat_connection_of_regular_section S hU hσ_sm hσ_reg hσ_bij
  obtain ⟨Φ, hΦ_sm, hΦ_d, hΦ_blk⟩ :=
    exists_orthogonal_splitting_gauge_simplyConnected_smooth q G conn hU hSC hconn_sm hflat
  -- Shared gauge diffeomorphism facts for `sec`
  let sec : Plane → S.M := fun w => S.stationFlow (Φ w 0) (S.axialFlow (Φ w 1) (Φ w 2) (σ w))
  let gauge : (Slot → ℝ) → (Slot → ℝ) := fun y s =>
    match s with | .inl α => y (.inl α) | .inr r => y (.inr r) + Φ (y (.inl 0), y (.inl 1)) r
  have hcomp_eq : circularChartMap S sec = circularChartMap S σ ∘ gauge := by
    funext y
    simp only [Function.comp_apply, circularChartMap, sec, gauge]
    rw [← S.flow_comm, ← S.station_add, ← S.axial_add]
  have hΩo : IsOpen {y : Slot → ℝ | (y (.inl 0), y (.inl 1)) ∈ U} :=
    hU.preimage ((continuous_apply (Sum.inl 0 : Slot)).prodMk (continuous_apply (Sum.inl 1 : Slot)))
  have hgauge_fd : ∀ {z : Plane} (hz : z ∈ U) (t θ₁ θ₂ : ℝ),
      let v : Slot → ℝ := fun s => match s with
        | .inl 0 => z.1 | .inl 1 => z.2 | .inr 0 => t | .inr 1 => θ₁ | .inr 2 => θ₂
      let D : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun r a => partialP a (fun w => Φ w r) z
      HasFDerivAt gauge (Matrix.mulVecLin (orthogonalGauge D)).toContinuousLinearMap v := by
    intro z hz t θ₁ θ₂ v D
    let L_gauge : (Slot → ℝ) →L[ℝ] (Slot → ℝ) :=
      (Matrix.mulVecLin (orthogonalGauge D)).toContinuousLinearMap
    have hL_pi : L_gauge =
        ContinuousLinearMap.pi (fun s => (ContinuousLinearMap.proj (R := ℝ) s).comp L_gauge) := by
      ext w s; rfl
    change HasFDerivAt gauge L_gauge v
    rw [hL_pi, hasFDerivAt_pi]
    intro s
    rcases s with α | r
    · have h1 := (ContinuousLinearMap.proj (R := ℝ) (Sum.inl α : Slot)).hasFDerivAt (x := v)
      have heq_clm : (ContinuousLinearMap.proj (R := ℝ) (Sum.inl α : Slot)).comp L_gauge =
          ContinuousLinearMap.proj (R := ℝ) (Sum.inl α : Slot) := by
        ext w
        simp only [L_gauge, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
          Matrix.mulVec, dotProduct, orthogonalGauge, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply, Matrix.zero_apply,
          zero_mul, Finset.sum_const_zero, add_zero, ite_mul, one_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      rw [heq_clm]
      exact h1
    · let projP : (Slot → ℝ) →L[ℝ] Plane :=
        (ContinuousLinearMap.proj (R := ℝ) (Sum.inl 0 : Slot)).prod
          (ContinuousLinearMap.proj (R := ℝ) (Sum.inl 1 : Slot))
      have hproj_v : projP v = z := rfl
      have hΦ_diff : DifferentiableAt ℝ (fun w => Φ w r) (projP v) := by
        rw [hproj_v]
        exact ((hΦ_sm r).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
      have h1 := (ContinuousLinearMap.proj (R := ℝ) (Sum.inr r : Slot)).hasFDerivAt (x := v)
      have h2 := hΦ_diff.hasFDerivAt.comp v projP.hasFDerivAt
      have heq_clm : (ContinuousLinearMap.proj (R := ℝ) (Sum.inr r : Slot)).comp L_gauge =
          ContinuousLinearMap.proj (R := ℝ) (Sum.inr r : Slot) +
            (fderiv ℝ (fun w => Φ w r) (projP v)).comp projP := by
        ext w
        have hpw : projP w = w (.inl 0) • WeylBlackLens.dir 0 + w (.inl 1) • WeylBlackLens.dir 1 := by
          ext <;> simp [projP, WeylBlackLens.dir]
        simp only [L_gauge, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
          Matrix.mulVec, dotProduct, orthogonalGauge, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          _root_.add_apply, hpw, hproj_v, map_add, map_smul, smul_eq_mul,
          Fin.sum_univ_two, D, Matrix.of_apply, partialP]
        ring
      rw [heq_clm]
      exact h1.add h2
  refine ⟨Φ, q, hΦ_sm, ?_, ?_, hq_sm, hq_pd, ?_, ?_⟩
  · -- Smoothness of `sec` on `U`
    have hΦm : ∀ r : Fin 3, ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun z => Φ z r) U := fun r =>
      contMDiffOn_iff_contDiffOn.mpr (hΦ_sm r)
    have hax : ContMDiffOn 𝓘(ℝ, Plane) IC₅ ∞
        (fun z => S.axialFlow (Φ z 1) (Φ z 2) (σ z)) U :=
      S.axial_smooth.comp_contMDiffOn (((hΦm 1).prodMk (hΦm 2)).prodMk hσ_sm)
    exact S.station_smooth.comp_contMDiffOn ((hΦm 0).prodMk hax)
  · -- `sec z ∈ regularExterior S`
    intro z hz
    exact stationFlow_mem_regularExterior S (Φ z 0)
      (axialFlow_mem_regularExterior S (Φ z 1) (Φ z 2) (hσ_reg z hz))
  · -- Pullback metric equals `blockMetric q (S.killingGram ∘ sec)`
    intro z hz t θ₁ θ₂ i j v
    let D : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun r a => partialP a (fun w => Φ w r) z
    let L_gauge : (Slot → ℝ) →L[ℝ] (Slot → ℝ) :=
      (Matrix.mulVecLin (orthogonalGauge D)).toContinuousLinearMap
    have hfd : HasFDerivAt gauge L_gauge v := hgauge_fd hz t θ₁ θ₂
    have hgv_mem : (gauge v (.inl 0), gauge v (.inl 1)) ∈ U := by simpa [gauge, v] using hz
    have hF_md : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (gauge v) :=
      ((invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds hgv_mem)).mdifferentiableAt (by simp)
    have hpush : ∀ k : Slot,
        mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S sec) v (Pi.single k 1) =
          mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (gauge v) (L_gauge (Bridges.slotBasis k)) := by
      intro k
      rw [hcomp_eq, mfderiv_comp_apply v hF_md hfd.differentiableAt.mdifferentiableAt]
      rw [mfderiv_eq_fderiv, hfd.fderiv]; rfl
    change S.g.form (circularChartMap S sec v)
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S sec) v (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S sec) v (Pi.single j 1)) = _
    rw [hpush i, hpush j, hcomp_eq, Function.comp_apply]
    change S.g.form (invMap S σ (gauge v))
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (gauge v) (L_gauge (Bridges.slotBasis i)))
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (gauge v) (L_gauge (Bridges.slotBasis j))) = _
    rw [invMap_metric_invariant S hU hσ_sm hgv_mem]
    have hgv_z : (gauge v (.inl 0), gauge v (.inl 1)) = z := rfl
    rw [hgv_z, hpull z hz]
    have hG_eq : (fun w => S.killingGram (sec w)) = G := by
      funext w; exact killingGram_station_axial S (Φ w 0) (Φ w 1) (Φ w 2) (σ w)
    rw [hG_eq, ← hΦ_blk z hz]
    -- Expand `twistedBilinear q G conn z (M *ᵥ e_i) (M *ᵥ e_j) = (Mᵀ * T * M) i j`
    have hcol : ∀ k a : Slot, L_gauge (Bridges.slotBasis k) a = orthogonalGauge D a k := fun k a => by
      simp only [L_gauge, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, Bridges.slotBasis, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold twistedBilinear
    simp_rw [hcol]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · -- Local diffeomorphism (`Bijective (mfderiv (circularChartMap S sec) v)`)
    intro z hz t θ₁ θ₂ v
    let D : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun r a => partialP a (fun w => Φ w r) z
    let L_gauge : (Slot → ℝ) →L[ℝ] (Slot → ℝ) :=
      (Matrix.mulVecLin (orthogonalGauge D)).toContinuousLinearMap
    have hfd : HasFDerivAt gauge L_gauge v := hgauge_fd hz t θ₁ θ₂
    have hL_bij : Function.Bijective L_gauge := by
      have hinv : orthogonalGauge (-D) * orthogonalGauge D = 1 := by
        unfold orthogonalGauge; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
      have hinv2 : orthogonalGauge D * orthogonalGauge (-D) = 1 := by
        unfold orthogonalGauge; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
      refine ⟨fun x y hxy => ?_, fun y => ⟨orthogonalGauge (-D) *ᵥ y, ?_⟩⟩
      · calc x = (1 : Matrix Slot Slot ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
          _ = (orthogonalGauge (-D) * orthogonalGauge D) *ᵥ x := by rw [hinv]
          _ = orthogonalGauge (-D) *ᵥ (L_gauge x) := by rw [← Matrix.mulVec_mulVec]; rfl
          _ = orthogonalGauge (-D) *ᵥ (L_gauge y) := by rw [hxy]
          _ = (orthogonalGauge (-D) * orthogonalGauge D) *ᵥ y := by
                change orthogonalGauge (-D) *ᵥ (orthogonalGauge D *ᵥ y) = _
                rw [Matrix.mulVec_mulVec]
          _ = (1 : Matrix Slot Slot ℝ) *ᵥ y := by rw [hinv]
          _ = y := Matrix.one_mulVec y
      · change orthogonalGauge D *ᵥ (orthogonalGauge (-D) *ᵥ y) = y
        rw [Matrix.mulVec_mulVec, hinv2, Matrix.one_mulVec]
    -- `mfderiv (circularChartMap S σ) (gauge v)` is bijective by translation equivariance
    have hgv_mem : (gauge v (.inl 0), gauge v (.inl 1)) ∈ U := by simpa [gauge, v] using hz
    have hF_md : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (gauge v) :=
      ((invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds hgv_mem)).mdifferentiableAt (by simp)
    have hF_bij : Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (gauge v)) := by
      let Φ_fl : S.M → S.M := fun p => S.stationFlow (gauge v (.inr 0)) (S.axialFlow (gauge v (.inr 1)) (gauge v (.inr 2)) p)
      let Φ_inv : S.M → S.M := fun p => S.axialFlow (-gauge v (.inr 1)) (-gauge v (.inr 2)) (S.stationFlow (-gauge v (.inr 0)) p)
      have hΦ_sm : ContMDiff IC₅ IC₅ ∞ Φ_fl :=
        (stationFlow_contMDiff S _).comp (axialFlow_contMDiff S _ _)
      have hΦi_sm : ContMDiff IC₅ IC₅ ∞ Φ_inv :=
        (axialFlow_contMDiff S _ _).comp (stationFlow_contMDiff S _)
      have hΦ_li : Φ_inv ∘ Φ_fl = id := by
        funext p; simp only [Function.comp_apply, id_eq, Φ_inv, Φ_fl, ← S.station_add,
          neg_add_cancel, S.station_zero, ← S.axial_add, S.axial_zero]
      have hΦ_ri : Φ_fl ∘ Φ_inv = id := by
        funext p; simp only [Function.comp_apply, id_eq, Φ_inv, Φ_fl, S.flow_comm,
          ← S.station_add, add_neg_cancel, S.station_zero, ← S.axial_add, S.axial_zero]
      have hΦ_bij : ∀ p, Function.Bijective (mfderiv IC₅ IC₅ Φ_fl p) := fun p => by
        have h1 := mfderiv_comp p (hΦi_sm.mdifferentiable (by simp) _) (hΦ_sm.mdifferentiable (by simp) _)
        rw [hΦ_li, mfderiv_id] at h1
        have hinj : Function.Injective (mfderiv IC₅ IC₅ Φ_fl p) := fun u₁ u₂ hu => by
          have hu1 : u₁ = mfderiv IC₅ IC₅ Φ_inv (Φ_fl p) (mfderiv IC₅ IC₅ Φ_fl p u₁) :=
            congrArg (fun T => T u₁) h1
          have hu2 : u₂ = mfderiv IC₅ IC₅ Φ_inv (Φ_fl p) (mfderiv IC₅ IC₅ Φ_fl p u₂) :=
            congrArg (fun T => T u₂) h1
          rw [hu1, hu2, hu]
        have hsurj : Function.Surjective (mfderiv IC₅ IC₅ Φ_fl p) :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            (f := (mfderiv IC₅ IC₅ Φ_fl p).toLinearMap) rfl).mp hinj
        exact ⟨hinj, hsurj⟩
      let shift : (Slot → ℝ) → (Slot → ℝ) := fun y s =>
        match s with | .inl α => y (.inl α) | .inr r => y (.inr r) + gauge v (.inr r)
      have hshift_fd : HasFDerivAt shift (ContinuousLinearMap.id ℝ (Slot → ℝ)) (planeToSlot z) := by
        have heq : shift = fun y => y + fun s => match s with | .inl _ => 0 | .inr r => gauge v (.inr r) := by
          funext y s; rcases s with α | r <;> simp [shift]
        rw [heq]; exact (hasFDerivAt_id (planeToSlot z)).add_const _
      have hshift0 : shift (planeToSlot z) = gauge v := by
        funext s; rcases s with α | r
        · fin_cases α <;> rfl
        · simp [shift, planeToSlot]
      have hsh_comm : circularChartMap S σ ∘ shift = Φ_fl ∘ circularChartMap S σ := by
        funext y; simp only [Function.comp_apply, circularChartMap, shift, Φ_fl]
        rw [← S.flow_comm, ← S.station_add, ← S.axial_add, add_comm (y (.inr 0)),
            add_comm (y (.inr 1)), add_comm (y (.inr 2))]
      have hF0_md : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (planeToSlot z) :=
        ((invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds (by simpa [planeToSlot] using hz))).mdifferentiableAt (by simp)
      have h12 : (fun w : Slot → ℝ =>
          mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (shift (planeToSlot z)) w) =
          (fun w : Slot → ℝ =>
            mfderiv IC₅ IC₅ Φ_fl (circularChartMap S σ (planeToSlot z))
              (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (planeToSlot z) w)) := by
        funext w
        have h1 := mfderiv_comp_apply (g := circularChartMap S σ) (f := shift) (planeToSlot z)
          (by rwa [hshift0]) hshift_fd.differentiableAt.mdifferentiableAt w
        have h2 := mfderiv_comp_apply (g := Φ_fl) (f := circularChartMap S σ) (planeToSlot z)
          (hΦ_sm.mdifferentiable (by simp) _) hF0_md w
        have hshw : mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Slot → ℝ) shift (planeToSlot z) w = w := by
          rw [mfderiv_eq_fderiv, hshift_fd.fderiv]; rfl
        rw [hshw] at h1
        rw [← h1, hsh_comm, h2]
      have haux : ∀ {y : Slot → ℝ} (hy : y = gauge v),
          Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) y) →
          Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (gauge v)) := by
        rintro _ rfl h; exact h
      apply haux hshift0
      change Function.Bijective (fun w : Slot → ℝ =>
        mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (shift (planeToSlot z)) w)
      rw [h12]
      exact (hΦ_bij _).comp (hσ_bij z hz)
    change Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S sec) v)
    rw [hcomp_eq, mfderiv_comp v hF_md hfd.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, hfd.fderiv]
    exact hF_bij.comp hL_bij

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
