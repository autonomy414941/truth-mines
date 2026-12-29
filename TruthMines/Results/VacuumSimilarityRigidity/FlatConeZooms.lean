module

public import TruthMines.Results.VacuumSimilarityRigidity.FlatCone
public import TruthMines.Results.VacuumSimilarityRigidity.FlatConeRegion
public import TruthMines.Results.VacuumSimilarityRigidity.MetricFormula
public import TruthMines.Results.VacuumSimilarityRigidity.MetricTangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical charts and all convergence hypotheses in the same example -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
namespace ConeExample
open AtlasConnection
open scoped RealInnerProductSpace
local notation "I₄" => 𝓘(ℝ, V)
local notation "∂₀" => AtlasConnection.chosenFlat (E := V) (M := V)
local notation "T" => axes 0

/-! ## The affine zooms and their Lorentzian volume densities -/

def scale (n : ℕ) : ℝ := (1/1024) * (1/2)^n
theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

def chart (n : ℕ) : OpenPartialHomeomorph V V :=
  ((Homeomorph.addRight (-(4:ℝ) • T)).trans
    (Homeomorph.smulOfNeZero (scale n) (scale_pos n).ne')).symm.toOpenPartialHomeomorph

theorem look (n : ℕ) (y : V) : (chart n).symm y = scale n • (y + (-(4:ℝ)) • T) := rfl

theorem atlas (n : ℕ) : chart n ∈ IsManifold.maximalAtlas I₄ ∞ V := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  refine ⟨?_,?_⟩
  · have h : ContDiff ℝ ∞ (fun x : V => (scale n)⁻¹ • x - (-(4:ℝ)) • T) := by fun_prop
    exact h.contMDiff.contMDiffOn
  · have h : ContDiff ℝ ∞ (fun x : V => scale n • (x + (-(4:ℝ)) • T)) := by fun_prop
    exact h.contMDiff.contMDiffOn

theorem push (n : ℕ) (x y : V) :
    mvfderiv I₄ (chart n) x y = (scale n)⁻¹ • y := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (scale n)⁻¹).sub_const ((-(4:ℝ)) • T)
  rw [mvfderiv_eq_fderiv]
  change (fderiv ℝ (fun z : V => ((scale n)⁻¹ • (id : V → V)) z - (-(4:ℝ)) • T) x) y = _
  rw [h.fderiv]
  rfl

theorem chart_field (n : ℕ) (x : V) (i : Fin 4) :
    AtlasChart.field (chart n) (axes i) x = scale n • axes i := by
  have hp : x ∈ (chart n).source := mem_univ x
  have h := AtlasChart.push_field _ (atlas n) (axes i) hp
  change mvfderiv I₄ (chart n) x (AtlasChart.field (chart n) (axes i) x) = axes i at h
  rw [push] at h
  exact (inv_smul_eq_iff₀ (scale_pos n).ne').mp h

theorem gram_entry (n : ℕ) (y : V) (i j : Fin 4) :
    entry flat (chart n) i j y = scale n^2 * η (axes i) (axes j) := by
  rw [actual_entry flat (atlas n) (mem_univ y)]
  unfold chartFrame
  rw [chart_field, chart_field]
  change η (scale n • axes i) (scale n • axes j) = _
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

theorem density (n : ℕ) (y : V) :
    chartVolumeDensity flat.toPseudoRiemannianMetric (chart n) y = scale n ^ 4 := by
  let v := fun i : Fin 4 => scale n^2 * (if i = 0 then (-1:ℝ) else 1)
  have he : chartGram flat.toPseudoRiemannianMetric (chart n) y = Matrix.diagonal v := by
    ext i j
    change entry flat (chart n) i j y = _
    rw [gram_entry, Matrix.diagonal_apply]
    have hij : η (axes i) (axes j) =
      if i = j then (if i = 0 then -1 else 1) else 0 := (frame y).2 i j
    rw [hij]
    by_cases h : i = j <;> simp [v,h]
  rw [chartVolumeDensity,he,Matrix.det_diagonal,Fin.prod_univ_four]
  have heq : v 0 * v 1 * v 2 * v 3 = -(scale n^4)^2 := by norm_num [v];ring
  rw [heq, abs_neg,abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem regular (n : ℕ) (y : V) :
    RegularScale flat observer (chart n) 1 y := by
  refine ⟨scale n, scale_pos n, (density n y).symm.le, axes, frame _,?_,?_⟩
  · intro i j
    rw [chart_field]
    change |axes.coord i (scale n • axes j)| ≤ 1 * scale n
    rw [map_smul,smul_eq_mul,Module.Basis.coord_apply,Module.Basis.repr_self]
    by_cases h : j = i <;> simp [h, abs_of_pos (scale_pos n), (scale_pos n).le]
  · intro i j
    rw [push]
    change |(scale n)⁻¹ * axes j i| ≤ _
    by_cases h : i = j <;> simp [axis,h,abs_of_pos (inv_pos.mpr (scale_pos n)),
      (inv_pos.mpr (scale_pos n)).le]

/-! ## Disjoint rescaled closed balls in the regular cone -/

theorem scale_bound (n : ℕ) : scale n ≤ 1/1024 :=
  mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

theorem scale_drop {n m : ℕ} (h : n < m) : scale m ≤ scale n/2 := by
  have he : scale (n+1) = scale n / 2 := by rw [scale,scale,pow_succ];ring
  rw [← he,scale,scale]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
    (by norm_num)

theorem time_zoom (n : ℕ) (y : V) :
    time ((chart n).symm y) = scale n * (time y - 4) := by
  rw [look,map_smul,smul_eq_mul,map_add,map_smul,smul_eq_mul,time_T]
  ring

theorem sqR_zoom (n : ℕ) (y : V) : sqR ((chart n).symm y) = scale n ^ 2 * sqR y := by
  have hr : radial ((chart n).symm y) = scale n • radial y := by
    rw [radial,time_zoom,look,radial]
    module
  rw [radial_sq,hr,norm_smul,Real.norm_of_nonneg (scale_pos n).le, mul_pow,radial_sq y]

theorem time_interval (n : ℕ) {y : V} (hy : y ∈ patch) :
    -5 * scale n ≤ time ((chart n).symm y) ∧ time ((chart n).symm y) ≤ -3 * scale n := by
  have h : ‖y‖ ≤ 1 := by simpa [patch] using hy
  obtain ⟨hu,hv⟩ := abs_le.mp ((time_bound y).trans h)
  rw [time_zoom]
  constructor <;> nlinarith [scale_pos n]

theorem location (n : ℕ) (y : V) (hy : y ∈ patch) :
    (chart n).symm y ∈ U ∧ cutoff ((chart n).symm y) = 1 := by
  have h : ‖y‖ ≤ 1 := by simpa [patch] using hy
  obtain ⟨hu,hv⟩ := time_interval n hy
  have hr : sqR ((chart n).symm y) ≤ scale n^2 := by
    rw [sqR_zoom]
    apply mul_le_of_le_one_right (sq_nonneg _)
    rw [sqR]
    nlinarith [sq_nonneg (time y),norm_nonneg y]
  have hp := scale_pos n
  have hb := scale_bound n
  refine ⟨⟨by linarith,by linarith,?_⟩,small_cutoff _ ?_⟩
  · rw [level]
    nlinarith [sq_pos_of_pos hp]
  · rw [sqR] at hr
    nlinarith

theorem apart {n m : ℕ} (h : n < m) :
    Disjoint ((chart n).symm '' patch) ((chart m).symm '' patch) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have h1 := (time_interval n hx).2
  have h2 := (time_interval m hy).1
  rw [he] at h2
  linarith [scale_drop h,scale_pos n]

def zooms : Zooms region where
  e := chart
  C := 1
  pos := one_pos
  atlas := atlas
  covers := fun _ => subset_univ _
  location := location
  separated := fun _ _ h => (lt_or_gt_of_ne h).elim apart fun e => (apart e).symm
  regular := fun n y _ => regular n y

theorem intersects_side (n : ℕ) :
    ∃ y ∈ patch, (zooms.e n).symm y ∈ region.collar.side := by
  let y := axes 1
  have hn : ‖y‖^2 = 1 := by
    have h : η y y = 1 := (frame 0).2 1 1
    have ht : time y = 0 := by change axes 1 0 = 0; norm_num [axis]
    simpa [self,ht] using h
  have hy : y ∈ patch := by
    rw [patch, Metric.mem_closedBall,dist_zero_right]
    nlinarith
  refine ⟨y,hy,(location n y hy).1,?_⟩
  change 0 < sqR ((chart n).symm y)
  have ht : time y = 0 := by change axes 1 0 = 0; norm_num [axis]
  rw [sqR_zoom,sqR,ht,hn]
  simpa using sq_pos_of_pos (scale_pos n)

/-! ## All limit hypotheses on a single four-dimensional vacuum model -/

theorem metric_limit :
    MetricLimit flat zooms.e (chartGram flat.toPseudoRiemannianMetric (chart 0)) := by
  refine ⟨fun n => (scale 0)^2 / (scale n)^2, fun n =>
    div_pos (sq_pos_of_pos (scale_pos 0)) (sq_pos_of_pos (scale_pos n)), ?_⟩
  intro i j
  have hk (n : ℕ) : entry flat (chart n) i j = fun _ => scale n^2 * η (axes i) (axes j) :=
    funext (fun y => gram_entry n y i j)
  have hd (n : ℕ) (y : V) : fderiv ℝ (entry flat (chart n) i j) y = 0 := by
    rw [hk, fderiv_const_apply]
  constructor
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine Eventually.of_forall fun n y _ => ?_
    change dist (entry flat (chart 0) i j y)
      ((scale 0)^2 / (scale n)^2 * entry flat (chart n) i j y) < ε
    have hm : (scale 0)^2 / (scale n)^2 * entry flat (chart n) i j y =
        entry flat (chart 0) i j y := by
      rw [hk n, hk 0]
      have := scale_pos n
      field_simp
    rwa [hm,dist_self]
  intro k
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine Eventually.of_forall fun n y _ => ?_
  change dist (fderiv ℝ (entry flat (chart 0) i j) y (axes k))
    ((scale 0)^2 / (scale n)^2 * fderiv ℝ (entry flat (chart n) i j) y (axes k)) < ε
  rwa [hd,hd,zero_apply,mul_zero,dist_self]

end ConeExample

end TruthMines.Results.VacuumSimilarityRigidity
