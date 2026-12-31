/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicHelicalFrameGeometry
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonMetricData

/-!
# Block Jacobian of the genuine helical normal-chart action

In a local normal strip, the chart change induced by the original
stationary isometry is a time translation, the identity in radius,
and an actual spatial angular chart map. Its differential therefore
depends only on the angular coordinates.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Matrix Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

abbrev E3 := Fin 3 → ℝ

/-- Extract the three angular entries in the native normal chart. -/
def angularProjectionCLM : E →L[ℝ] E3 :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (angularIndex a)

/-- Insert radius zero in spatial angular coordinates. -/
def angularBaseCLM : E3 →L[ℝ] E4 :=
  ContinuousLinearMap.pi (Fin.cases 0 (fun a => ContinuousLinearMap.proj a))

@[simp] lemma angularProjectionCLM_apply (z : E) (a : Fin 3) :
    angularProjectionCLM z a = z (angularIndex a) := rfl

@[simp] lemma angularBaseCLM_apply (y : E3) :
    angularBaseCLM y = Fin.cases 0 y := by
  funext a
  refine Fin.cases ?_ (fun b => ?_) a <;> rfl

namespace NormalChart4

variable {S : HorizonShell4} (c d : NormalChart4 S)

/-- The actual angular action obtained by applying the original spatial
rotation to the inverse radius-zero coordinate chart. -/
def helicalAngularMap (Ω s : ℝ) (y : E3) : E3 :=
  fun a => S.rotFlow (s * Ω) (c.coord.symm (angularBaseCLM y)) (d.index.succAbove a)

lemma helicalAngularMap_smoothAt (Ω s : ℝ) {y : E3}
    (hy : angularBaseCLM y ∈ c.coord.target) :
    ContDiffAt ℝ ∞ (c.helicalAngularMap d Ω s) y := by
  have hq : c.coord.symm (angularBaseCLM y) ∈ S.U_shell := c.inverse_mem_shell hy
  have hc := (c.smooth_inv.contDiffAt (c.coord.open_target.mem_nhds hy)).comp y
    angularBaseCLM.contDiff.contDiffAt
  have hR := ((S.rotFlow_smooth_on_shell (s * Ω)).contDiffAt
    (S.isOpen_shell.mem_nhds hq)).comp y hc
  let L : E4 →L[ℝ] E3 := ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.proj (d.index.succAbove a)
  exact L.contDiff.contDiffAt.comp y hR

def helicalBlockMap (Ω s : ℝ) (z : E) : E :=
  embed4 (z 0 + s) (Fin.cases (z 1) (c.helicalAngularMap d Ω s (angularProjectionCLM z)))

/-- Conditions of the actual local normal strip at a point. The radius
zero inverse chart and the specified normal ray are both genuine chart
points; no helical differential property is assumed. -/
def helicalStripPoint (z : E) : Prop :=
  angularBaseCLM (angularProjectionCLM z) ∈ c.coord.target ∧
  |z 1| < S.r₀ ∧
  S.normalRay (z 1) (c.coord.symm (angularBaseCLM (angularProjectionCLM z))) ∈
    c.coord.source

lemma helicalStripPoint_base {z : E} (hz : c.helicalStripPoint z) :
    c.coord.symm (angularBaseCLM (angularProjectionCLM z)) ∈ S.crossSection := by
  refine ⟨c.inverse_mem_shell hz.1, ?_⟩
  rw [c.inverse_radius hz.1, angularBaseCLM_apply]
  rfl

lemma helicalStripPoint_coordinate {z : E} (hz : c.helicalStripPoint z) :
    let q := c.coord.symm (angularBaseCLM (angularProjectionCLM z))
    embed4 (z 0) (Fin.cases (z 1) (fun a : Fin 3 => q (c.index.succAbove a))) = z := by
  let q := c.coord.symm (angularBaseCLM (angularProjectionCLM z))
  have hq : q ∈ S.crossSection := c.helicalStripPoint_base hz
  have h := c.coord.right_inv hz.1
  have hcoord (a : Fin 3) : q (c.index.succAbove a) = z (angularIndex a) := by
    have hh := congrFun h a.succ
    change c.coord q a.succ = angularBaseCLM (angularProjectionCLM z) a.succ at hh
    rw [c.fromNormal, HorizonShell4.normalCoordinates_succ, S.normalProjection_section hq,
      angularBaseCLM_apply] at hh
    exact hh
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun a => ?_) k
    · rfl
    · exact hcoord a

theorem helicalChartMap_eq_block {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ)
    {z : E} (hz : c.helicalStripPoint z) :
    c.helicalChartMap d Ω s z = c.helicalBlockMap d Ω s z := by
  let q := c.coord.symm (angularBaseCLM (angularProjectionCLM z))
  have hq : q ∈ S.crossSection := c.helicalStripPoint_base hz
  have hZ := c.helicalStripPoint_coordinate hz
  change embed4 (z 0) (Fin.cases (z 1) (fun a : Fin 3 => q (c.index.succAbove a))) = z at hZ
  calc
    _ = c.helicalChartMap d Ω s
        (embed4 (z 0) (Fin.cases (z 1) (fun a : Fin 3 => q (c.index.succAbove a)))) :=
      congrArg _ hZ.symm
    _ = _ := c.helicalChartMap_normalRay d hg s (z 0) hq hz.2.1 hz.2.2

/-- The actual block Jacobian: identity in the first two directions,
and the derivative of the genuine angular chart map in the other
three directions. -/
def helicalBlockDerivative (Ω s : ℝ) (y : E3) : E →L[ℝ] E :=
  ContinuousLinearMap.pi (Fin.cases (ContinuousLinearMap.proj 0)
    (Fin.cases (ContinuousLinearMap.proj 1) fun a : Fin 3 =>
      (ContinuousLinearMap.proj a).comp
        ((fderiv ℝ (c.helicalAngularMap d Ω s) y).comp angularProjectionCLM)))

lemma helicalBlockMap_hasFDerivAt (Ω s : ℝ) {z : E}
    (hz : angularBaseCLM (angularProjectionCLM z) ∈ c.coord.target) :
    HasFDerivAt (c.helicalBlockMap d Ω s)
      (c.helicalBlockDerivative d Ω s (angularProjectionCLM z)) z := by
  have ha := (c.helicalAngularMap_smoothAt d Ω s hz).differentiableAt (by simp)
  have hcomp := ha.hasFDerivAt.comp z angularProjectionCLM.hasFDerivAt
  apply hasFDerivAt_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ((ContinuousLinearMap.proj (0 : I) : E →L[ℝ] ℝ).hasFDerivAt.add_const s)
  · refine Fin.cases ?_ (fun a => ?_) j
    · exact (ContinuousLinearMap.proj (1 : I) : E →L[ℝ] ℝ).hasFDerivAt
    · exact (ContinuousLinearMap.proj a : E3 →L[ℝ] ℝ).hasFDerivAt.comp z hcomp

theorem helicalChartMap_fderiv {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ) {U : Set E} (hU : IsOpen U)
    (hstrip : ∀ z ∈ U, c.helicalStripPoint z) {z : E} (hz : z ∈ U) :
    fderiv ℝ (c.helicalChartMap d Ω s) z =
      c.helicalBlockDerivative d Ω s (angularProjectionCLM z) := by
  have he : c.helicalChartMap d Ω s =ᶠ[𝓝 z] c.helicalBlockMap d Ω s := by
    filter_upwards [hU.mem_nhds hz] with x hx
    exact c.helicalChartMap_eq_block d hg s (hstrip x hx)
  exact he.fderiv_eq.trans (c.helicalBlockMap_hasFDerivAt d Ω s (hstrip z hz).1).fderiv

lemma helicalBlockDerivative_time (Ω s : ℝ) (y : E3) :
    c.helicalBlockDerivative d Ω s y (e 0) = e 0 := by
  have ha : angularProjectionCLM (e 0) = 0 := by
    funext a
    fin_cases a <;> simp [angularProjectionCLM, angularIndex, e]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [helicalBlockDerivative, e]
  · refine Fin.cases ?_ (fun a => ?_) j
    · rfl
    · change (fderiv ℝ (c.helicalAngularMap d Ω s) y (angularProjectionCLM (e 0))) a = _
      rw [ha, map_zero]
      simp [e]

lemma helicalBlockDerivative_radial (Ω s : ℝ) (y : E3) :
    c.helicalBlockDerivative d Ω s y (e 1) = e 1 := by
  have ha : angularProjectionCLM (e 1) = 0 := by
    funext a
    fin_cases a <;> simp [angularProjectionCLM, angularIndex, e]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [helicalBlockDerivative, e]
  · refine Fin.cases ?_ (fun a => ?_) j
    · rfl
    · change (fderiv ℝ (c.helicalAngularMap d Ω s) y (angularProjectionCLM (e 1))) a = _
      rw [ha, map_zero]
      fin_cases a <;> simp [e]

theorem helicalChartMap_fderiv_angular_invariant {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (s : ℝ) {U : Set E} (hU : IsOpen U)
    (hstrip : ∀ z ∈ U, c.helicalStripPoint z) {z z' : E}
    (hz : z ∈ U) (hz' : z' ∈ U) (hy : angularProjectionCLM z = angularProjectionCLM z') :
    fderiv ℝ (c.helicalChartMap d Ω s) z = fderiv ℝ (c.helicalChartMap d Ω s) z' := by
  rw [c.helicalChartMap_fderiv d hg s hU hstrip hz,
    c.helicalChartMap_fderiv d hg s hU hstrip hz', hy]

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
