module

public import TruthMines.Results.WeylBlackLens.Directions
public import TruthMines.Results.WeylBlackLens.RotationInfinity
public import TruthMines.Results.WeylBlackLens.RotationPole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonvacuity for a puncture by an extremal Myers–Perry exterior
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace ExtremeMP

def rods := sphericalPattern 0 generator

theorem endpoints : rods.endpoints = {0} := by
  ext i
  simp [Pattern.endpoints,rods,sphericalPattern,polarAxis]

theorem shape : rods.diagram = ([(0,1)],[(1,0)],1) := spherical_shape 0 generator

variable {z : ℝ}

theorem axis_value (d : End) (hz : d.before z 0) : field.g (0,z) = G |z| d.sign := by
  change G _ _ = _
  rw [cs,rad_axis,sub_zero]
  cases d
  · change z < 0 at hz
    simp [End.sign,abs_of_neg hz,hz.ne]
  · change 0 < z at hz
    simp [End.sign,abs_of_pos hz,hz.ne']

theorem axis_cont (hz : z ≠ 0) : ContinuousAt field.g (0,z) := by
  have hr : rad 0 (0,z) ≠ 0 := by simp [rad_axis,hz]
  have ht : ContinuousAt (cs 0) (0,z) :=
    (continuousAt_snd.sub continuousAt_const).div (rad_cont 0).continuousAt hr
  have hh : 0 ≤ rad 0 (0,z) := Real.sqrt_nonneg _
  change ContinuousAt gram (0,z)
  unfold gram G H Angular.val
  fun_prop (disch := positivity)

theorem filled (d : End) {r : ℝ} (hr : 0 < r) :
    (G r d.sign + vecMulVec (dualVector d.unit) (dualVector d.unit)).det = -r^2*H r := by
  have hd : dualVector d.unit = d.unit := by simp [dualVector,End.unit]
  rw [hd,G_form,det_fin_three]
  cases d <;> simp [End.sign,End.unit,End.index,vecMulVec_apply,H] <;>
    field_simp <;> ring

theorem simple (hz : z ∉ rods.endpoints) : SimpleKernel field (rods.n z) z := by
  rw [endpoints,Finset.mem_singleton] at hz
  have aux (d : End) (hd : d.before z 0) : SimpleKernel field d.unit z := by
    refine ⟨by simp [End.unit],axis_cont hz,?_,?_⟩
    · rw [axis_value d hd,G_form]
      cases d <;> ext i <;> fin_cases i <;> simp [End.sign,End.unit,End.index]
    rw [axis_value d hd,filled d (abs_pos.mpr hz)]
    have hp := abs_pos.mpr hz
    unfold H
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hp.ne')) (by positivity)
  rcases lt_or_gt_of_ne hz with h|h
  · rw [rods,spherical_low _ _ h]
    exact aux .left h
  · rw [rods,spherical_high _ le_rfl h]
    exact aux .right h

theorem puncture (d : End) : Tendsto (fun z => field.g (0,z)) (d.germ 0) (𝓝 (G 0 d.sign)) := by
  have hc : ContinuousAt (fun z : ℝ => G |z| d.sign) 0 := by
    unfold G H
    fun_prop (disch := simp)
  have ht := hc.tendsto.mono_left (d.germ_le 0)
  simp only [abs_zero] at ht
  exact ht.congr' ((d.toward 0).mono fun z hz => (axis_value d hz).symm)

/-- A vacuum exterior with a nonzero polar profile and nonzero angular
velocities. Its lapse tends to zero at the puncture. -/
theorem exterior : VacuumExterior field rods where
  vacuum := by rw [endpoints]; exact vacuum
  flat := asymptotic
  length := le_rfl
  time := rfl
  segment h := (lt_irrefl _ h).elim
  puncture _ d := ⟨_,puncture d⟩
  polar := ⟨profile,polar,fun h => (lt_irrefl _ h).elim⟩
  openRod _ hz := simple hz
  slices := slices
  ends := spherical_end field 0 generator
  orientation := by simp [rods,sphericalPattern,polarAxis]
  first := by simp [rods,sphericalPattern,polarAxis]
  next := by simp [rods,sphericalPattern,polarAxis]

end ExtremeMP

end

end TruthMines.Results.WeylBlackLens
