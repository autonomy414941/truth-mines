module

public import TruthMines.Results.MixedSlicing.RidgeBound

/-!
# Integrating a ridge majorant on a ball by averaging translations
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d n k : ℕ} {a s t u x y r L B R : ℝ} {e : Space d}

lemma slab_translate (he : ‖e‖ = 1) (hu : u ∈ Set.Icc 0 R) (s : ℝ) :
    (∫ y in closedBall (0 : Space d) R, shade (s-⟪y,e⟫)) ≤
      ∫ y in closedBall (0 : Space d) (2*R), shade (s+u-⟪y,e⟫) := by
  let f (y : Space d) := shade (s+u-⟪y,e⟫)
  let F := (closedBall 0 (2*R)).indicator f
  have hc : Continuous f := by unfold f; fun_prop
  have hi : Integrable F :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  have hn : ∀ y, 0 ≤ F y := fun y => Set.indicator_nonneg (fun _ _ => (shade_pos _).le) y
  have ha (y : Space d) (hy : y ∈ closedBall (0 : Space d) R) :
      shade (s-⟪y,e⟫) = F (y+u • e) := by
    have hm : y+u • e ∈ closedBall (0 : Space d) (2*R) := by
      rw [mem_closedBall,dist_zero_right] at hy ⊢
      refine (norm_add_le ..).trans ?_
      rw [norm_smul,he,Real.norm_of_nonneg hu.1,mul_one]
      linarith [hu.2]
    rw [show F (y+u • e) = f (y+u • e) from Set.indicator_of_mem hm _]
    unfold f
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he]
    congr 1
    ring
  rw [setIntegral_congr_fun measurableSet_closedBall ha]
  refine (setIntegral_le_integral (hi.comp_add_right (u • e))
    (ae_of_all _ fun y => hn (y+u • e))).trans_eq ?_
  rw [integral_add_right_eq_self,integral_indicator measurableSet_closedBall]

lemma shade_segment (s a R : ℝ) :
    (∫ u in Set.Icc 0 R, shade (s+u-a)) ≤ shadeMass := by
  simp_rw [show ∀ u, s+u-a = u+(s-a) from fun u => by ring]
  exact (setIntegral_le_integral (shade_int.comp_add_right (s-a))
    (ae_of_all _ fun _ => (shade_pos _).le)).trans_eq (integral_add_right_eq_self shade _)

def slabFactor (d : ℕ) := 2^d * volume.real (ball (0 : Space d) 1) * shadeMass

lemma slabFactor_nn (d : ℕ) : 0 ≤ slabFactor d :=
  mul_nonneg (by positivity) shadeMass_nn

lemma slab (hd : 1 ≤ d) (he : ‖e‖ = 1) (hR : 0 < R) (s : ℝ) :
    (∫ y in closedBall (0 : Space d) R, shade (s-⟪y,e⟫)) ≤
      slabFactor d * R^(d-1) := by
  let f (u : ℝ) (y : Space d) := shade (s+u-⟪y,e⟫)
  let I := Set.Icc 0 R
  let K := closedBall (0 : Space d) (2*R)
  have hc : Continuous (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  have hi : Integrable (Function.uncurry f) ((volume.restrict I).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))
  have ha := setIntegral_mono_on (integrable_const _) hi.integral_prod_left
    measurableSet_Icc (fun u hu => slab_translate he hu s)
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have hb := setIntegral_mono_on hi.integral_prod_right (integrable_const _)
    measurableSet_closedBall (fun y _ => shade_segment s ⟪y,e⟫ R)
  have hj := integral_integral_swap (f := f) hi
  have hx := ha.trans (hj.le.trans hb)
  rw [setIntegral_const, setIntegral_const, smul_eq_mul,smul_eq_mul] at hx
  dsimp only [K,I] at hx
  rw [Real.volume_real_Icc,sub_zero,max_eq_left hR.le,Measure.addHaar_real_closedBall
    _ _ (by positivity),finrank_euclideanSpace_fin,mul_pow] at hx
  refine le_of_mul_le_mul_left (hx.trans_eq ?_) hR
  unfold slabFactor
  rw [show R^d = R^(d-1)*R by rw [← pow_succ,Nat.sub_add_cancel hd]]
  ring

end TruthMines.MixedSlicing
