module

public import TruthMines.Results.SubextremalKerrHorizonGluing.VolterraResolvent

/-!
# Transport on paths and naturality under a change of interval
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Parametric


set_option backward.isDefEq.respectTransparency false

open MeasureTheory

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

def constant : Y →L[ℝ] Path Y :=
  LinearMap.mkContinuous
    { toFun := fun y => BoundedContinuousFunction.mkOfCompact ⟨fun _ => y, continuous_const⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun y => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun _ => le_rfl

def source (A : Path (Y →L[ℝ] Y)) (F : Path Y) (y : Y) :=
  resolvent A (constant y + primitive F)

lemma source_smooth :
    ContDiff ℝ ∞ (fun p : Path (Y →L[ℝ] Y) × Path Y × Y => source p.1 p.2.1 p.2.2) := by
  unfold source
  apply (resolvent_smooth.comp contDiff_fst).clm_apply
  exact ((constant (Y := Y)).contDiff.comp (contDiff_snd.comp contDiff_snd)).add
    ((primitive (Y := Y)).contDiff.comp (contDiff_fst.comp contDiff_snd))

def Equation (A : Path (Y →L[ℝ] Y)) (F : Path Y) (y : Y) (w : Path Y) : Prop :=
  ∀ t : Window, w t = y + ∫ r : ℝ in 0..(t:ℝ), A (time r) (w (time r)) + F (time r)

omit [CompleteSpace Y] in
lemma equation_iff (A : Path (Y →L[ℝ] Y)) (F : Path Y) (y : Y) (w : Path Y) :
    Equation A F y w ↔ w = constant y + primitive F + volterra A w := by
  have hA : Continuous (fun r : ℝ => A (time r) (w (time r))) :=
    (A.continuous.comp time_cont).clm_apply (w.continuous.comp time_cont)
  have hF : Continuous (fun r : ℝ => F (time r)) := F.continuous.comp time_cont
  unfold Equation
  simp_rw [intervalIntegral.integral_add (hA.intervalIntegrable _ _) (hF.intervalIntegrable _ _),
    add_comm (∫ r : ℝ in (0:ℝ).._, A (time r) (w (time r))) _, ← add_assoc]
  exact ⟨fun h => BoundedContinuousFunction.ext h, fun h => fun t => DFunLike.congr_fun h t⟩

theorem source_spec (A : Path (Y →L[ℝ] Y)) (F : Path Y) (y : Y) :
    Equation A F y (source A F y) :=
  (equation_iff _ _ _ _).mpr (resolvent_eq A _)

theorem Equation.unique {A : Path (Y →L[ℝ] Y)} {F : Path Y} {y : Y} {w : Path Y}
    (hw : Equation A F y w) : w = source A F y := by
  have h := (equation_iff _ _ _ _).mp hw
  have he : (1 - volterra A) w = constant y + primitive F := sub_eq_iff_eq_add.mpr h
  unfold source resolvent
  rw [← he, ← end_apply, Ring.inverse_mul_cancel _ (volterra_unit A)]
  rfl

end TruthMines.SubextremalKerrHorizonGluing.Parametric
