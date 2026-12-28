module

public import TruthMines.Results.VacuumCurvatureContinuation.TubePrimitive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Approximate Minkowski coordinates on the old cone -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Radial
namespace Fermi

def auxiliary (g : Tensor) (E : Tetrad) (A : ℝ) :=
  vec ∘ potential (center (-A)) (co g E)

variable {g : Tensor} {E : Tetrad} {R Λ M A : ℝ} {p : V}

theorem towards_le (v : V) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ‖Average.path 0 s v‖ ≤ ‖v‖ := by
  have he : Average.path 0 s v = (1-s) • v := by rw [path_apply,zero_apply]; module
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])

theorem late_cone (A : ℝ) : deeper A 0 ⊆ cone A :=
  fun _ hp => ⟨hp.1.le,hp.2.1,hp.2.2.le⟩

theorem auxiliary_control (c : Control g E R Λ M) (ha : 0 < A) (hr : A ≤ R)
    (hp : p ∈ deeper A 0) :
    ContDiffAt ℝ 1 (auxiliary g E A) p ∧
      ‖fderiv ℝ (auxiliary g E A) p - localize g E p‖ ≤ 12*M^2*A := by
  have hc : center (-A) ∈ cone A := center_mem (Time.initial ha)
  have hs := cone_subset hr
  have hh := pot_local (B := co g E) (R := A)
    (fun x hx => (co_smooth c.data (hs hx)).of_le (by simp)) hc hp
  refine ⟨vec.contDiff.contDiffAt.comp p hh.1,?_⟩
  have hl := hh.1.differentiableAt one_ne_zero
  have hder := (vec.hasFDerivAt.comp p hl.hasFDerivAt).fderiv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have he (s) (hs' : s ∈ Icc (0:ℝ) 1) :
      ‖Average.curl (co g E) (rayTo (center (-A)) p s)
        (Average.path 0 s v) (p-center (-A))‖ ≤ 2*M^2*1*(3*A) := by
    refine (curl_bound c (hs (ray_mem hc (late_cone _ hp) hs')) _ _).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((towards_le v hs').trans_eq hv)
      (by positivity)) (chord (late_cone _ hp)) (norm_nonneg _) (by positivity)
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Icc_lt_top he
  rw [Real.volume_real_Icc_of_le zero_le_one,sub_zero,mul_one] at hi
  unfold auxiliary localize
  rw [hder,sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    hh.2 v,map_add,add_sub_cancel_left]
  exact (vec_le _).trans ((mul_le_mul_of_nonneg_left hi (by norm_num)).trans_eq (by ring))

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
