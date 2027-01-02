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


end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
