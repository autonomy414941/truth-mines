module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CompactPaths
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Volterra integration on a fixed interval
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Parametric


open MeasureTheory

set_option backward.isDefEq.respectTransparency false

def time (s : ℝ) : ↥Window := projIcc 0 1 zero_le_one s

lemma time_cont : Continuous time := continuous_projIcc (h := zero_le_one)

@[simp] lemma time_val (s : Window) : time s = s :=
  projIcc_of_mem zero_le_one s.property

@[simp] lemma coe_time {s : ℝ} (h : s ∈ Window) : (time s : ℝ) = s := by
  rw [time, projIcc_of_mem _ h]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def primitiveAt (w : Path Y) : Path Y :=
  BoundedContinuousFunction.mkOfCompact ⟨fun t => ∫ s : ℝ in 0..(t:ℝ), w (time s),
    (intervalIntegral.continuous_primitive
      (fun a b => (w.continuous.comp time_cont).intervalIntegrable a b) 0).comp
        continuous_subtype_val⟩

def primitive : Path Y →L[ℝ] Path Y :=
  LinearMap.mkContinuous
    { toFun := primitiveAt
      map_add' := by
        intro w z
        ext t
        exact intervalIntegral.integral_add
          ((w.continuous.comp time_cont).intervalIntegrable _ _)
          ((z.continuous.comp time_cont).intervalIntegrable _ _)
      map_smul' := by
        intro c w
        ext t
        exact intervalIntegral.integral_smul c _ }
    1 fun w => by
      rw [one_mul]
      apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
      intro t
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := (t:ℝ)) (f := fun s => w (time s)) (C := ‖w‖)
        (fun s _ => w.norm_coe_le_norm _)
      rw [sub_zero, abs_of_nonneg t.property.1] at h
      exact h.trans (mul_le_of_le_one_right (norm_nonneg _) t.property.2)

@[simp] theorem primitive_apply (f : Path Y) (t : Window) :
    primitive f t = ∫ s : ℝ in 0..(t:ℝ), f (time s) := rfl

def actionAt (A : Path (Y →L[ℝ] Y)) : Path Y →L[ℝ] Path Y :=
  LinearMap.mkContinuous
    { toFun := fun w : Path Y => BoundedContinuousFunction.mkOfCompact
        ⟨fun t => A t (w t), A.continuous.clm_apply w.continuous⟩
      map_add' := by intro w z; ext; simp
      map_smul' := by intro c w; ext; simp }
    ‖A‖ fun w => by
      apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
      intro t
      exact ((A t).le_opNorm (w t)).trans
        (mul_le_mul (A.norm_coe_le_norm t) (w.norm_coe_le_norm t) (norm_nonneg (w t)) (norm_nonneg A))

def action : Path (Y →L[ℝ] Y) →L[ℝ] Path Y →L[ℝ] Path Y :=
  LinearMap.mkContinuous
    { toFun := fun A : Path (Y →L[ℝ] Y) => actionAt A
      map_add' := by intro A B; ext; rfl
      map_smul' := by intro c A; ext; rfl }
    1 fun A => by
      rw [one_mul]
      refine (actionAt A).opNorm_le_bound (norm_nonneg A) fun w => ?_
      apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
      intro t
      exact ((A t).le_opNorm (w t)).trans
        (mul_le_mul (A.norm_coe_le_norm t) (w.norm_coe_le_norm t) (norm_nonneg (w t)) (norm_nonneg A))

def volterra : Path (Y →L[ℝ] Y) →L[ℝ] Path Y →L[ℝ] Path Y :=
  ((ContinuousLinearMap.compL ℝ (Path Y) (Path Y) (Path Y)) primitive).comp action

@[simp] theorem volterra_apply (A : Path (Y →L[ℝ] Y)) (w : Path Y) (t : Window) :
    volterra A w t = ∫ s : ℝ in 0..(t:ℝ), A (time s) (w (time s)) := rfl

end TruthMines.SubextremalKerrHorizonGluing.Parametric
