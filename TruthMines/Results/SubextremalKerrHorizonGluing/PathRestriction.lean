module

public import TruthMines.Results.SubextremalKerrHorizonGluing.TransportPaths

/-!
# Restriction of a Volterra solution to a shorter segment
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Parametric


variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

def shrink (t u : Window) : Window :=
  ⟨t.val*u.val, mul_nonneg t.property.1 u.property.1,
    (mul_le_of_le_one_right t.property.1 u.property.2).trans t.property.2⟩

def last : Window := ⟨1, zero_le_one, le_rfl⟩

@[simp] lemma shrink_last (t : Window) : shrink t last = t := by
  apply Subtype.ext
  exact mul_one _

theorem source_restrict (A A' : Path (Y →L[ℝ] Y)) (F F' : Path Y) (y : Y) (t : Window)
    (ha : ∀ u, A' u = t.val • A (shrink t u))
    (hf : ∀ u, F' u = t.val • F (shrink t u)) (s : Window) :
    source A' F' y s = source A F y (shrink t s) := by
  let w := source A F y
  have hc : Continuous (shrink t) :=
    Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
  let z : Path Y :=
    BoundedContinuousFunction.mkOfCompact ⟨fun u => w (shrink t u), w.continuous.comp hc⟩
  have hz : Equation A' F' y z := by
    intro u
    let f := fun r : ℝ => A (time r) (w (time r)) + F (time r)
    have he : z u = y + ∫ r : ℝ in 0..(t.val*u.val), f r :=
      source_spec A F y (shrink t u)
    rw [he]
    congr 1
    have hi := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := u.val) f t.val
    rw [mul_zero] at hi
    rw [← hi, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le u.property.1] at hr
    have hm : r ∈ Window := ⟨hr.1,hr.2.trans u.property.2⟩
    have heq : time (t.val*r) = shrink t (time r) := by
      conv => lhs; rw [← coe_time hm]
      exact time_val (shrink t (time r))
    unfold f
    rw [heq, ha, hf, smul_apply, smul_add]
    rfl
  exact (DFunLike.congr_fun hz.unique s).symm

end TruthMines.SubextremalKerrHorizonGluing.Parametric
