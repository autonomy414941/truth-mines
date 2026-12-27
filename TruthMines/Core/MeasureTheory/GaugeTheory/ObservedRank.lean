module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedRayleigh
import Mathlib.Tactic

/-!
# Subtracting a rank-one kernel from a cubic trace

The formula is valid also for a one-sided projection.
The trial is the unit constant in a probability space.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

def rank (f g : C(X, ℝ)) : Form X :=
  ⟨fun p => f p.1 * g p.2, by fun_prop⟩

omit [T2Space X] [SecondCountableTopology X] in
theorem dot_add (u v f : C(X, ℝ)) :
    dot μ (u+v) f = dot μ u f + dot μ v f := by
  simp only [dot, ContinuousMap.add_apply, add_mul]
  exact integral_add (finite (by fun_prop)) (finite (by fun_prop))

omit [T2Space X] [SecondCountableTopology X] in
theorem dot_sub (u v f : C(X, ℝ)) :
    dot μ (u-v) f = dot μ u f - dot μ v f := by
  simp only [dot, ContinuousMap.sub_apply, sub_mul]
  exact integral_sub (finite (by fun_prop)) (finite (by fun_prop))

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [IsProbabilityMeasure μ] in
theorem dot_smul (t : ℝ) (u f : C(X, ℝ)) :
    dot μ (t • u) f = t * dot μ u f := by
  simp only [dot, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem act_smul (K : Form X) (f : C(X, ℝ)) (t : ℝ) :
    act μ K (t • f) = t • act μ K f := by
  ext x
  simp only [act_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm (K _) t,
    integral_const_mul]

theorem act_add (K : Form X) (f g : C(X, ℝ)) :
    act μ K (f+g) = act μ K f + act μ K g := by
  ext x
  simp only [act_apply, ContinuousMap.add_apply, mul_add]
  exact integral_add (finite (by fun_prop)) (finite (by fun_prop))

theorem act_sub (K L : Form X) (f : C(X, ℝ)) :
    act μ (K-L) f = act μ K f - act μ L f := by
  ext x
  simp only [act_apply, ContinuousMap.sub_apply, sub_mul]
  exact integral_sub (finite (by fun_prop)) (finite (by fun_prop))

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [MeasurableSpace X] in
theorem rank_apply (f g : C(X, ℝ)) (x y : X) : rank f g (x,y) = f x * g y := rfl

theorem act_rank (u v f : C(X, ℝ)) :
    act μ (rank u v) f = dot μ v f • u := by
  ext x
  simp only [act_apply, rank_apply, dot, mul_assoc, integral_const_mul,
    ContinuousMap.smul_apply, smul_eq_mul]
  rw [mul_comm]

theorem close_rank (u v : C(X, ℝ)) (A B : Form X) :
    triple μ (rank u v) A B = dot μ v (act μ A (act μ B u)) := by
  rw [turn,turn]
  unfold triple dot
  rw [integral_prod _ (integrable_walk μ A B (rank u v))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [integral_prod _ (finite (by unfold walk; fun_prop))]
  simp only [walk, rank_apply, act_apply, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  ring

theorem peel (K : Form X) (u v : C(X, ℝ)) :
    cube μ (K-rank u v) = cube μ K - 3 * dot μ v (act μ K (act μ K u)) +
      3 * dot μ v u * dot μ v (act μ K u) - (dot μ v u)^3 := by
  let R := rank u v
  have ht (f : C(X, ℝ)) (t : ℝ) : dot μ v (t • f) = t * dot μ v f := by
    rw [dot_comm, dot_smul, dot_comm]
  change cube μ (K-R) = _
  unfold cube
  rw [sub, minus, minus, turn μ K K R, turn μ K R K, turn μ K K R,
    turn μ K R R, turn μ R K R]
  unfold R
  simp only [close_rank, act_rank, ht]
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
