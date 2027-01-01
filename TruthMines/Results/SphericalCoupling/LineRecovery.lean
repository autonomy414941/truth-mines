module

public import TruthMines.Results.SphericalCoupling.Hyperplanes
public import TruthMines.Results.SphericalCoupling.LineSum
public import TruthMines.Results.SphericalCoupling.WeakRecovery

/-!
# Recovering one smoothed test by a line superposition
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open Finset TruthMines.WeakSlicing

namespace OddCase

variable {d n : ℕ} (A : Slab d n) {f : Test d} {L : ℝ}

def profile (i : ℕ) (f : Test d) (k : Orth d) (t : ℝ) :=
  Abel.line n (step (n+1) (scale i)) (layer A.V A.e f k) t

lemma profile_measurable (i : ℕ) (f : Test d) :
    Measurable (Function.uncurry (profile A i f)) := by
  unfold Function.uncurry profile Abel.line Abel.scan
  apply Finset.measurable_fun_sum
  intro j _
  apply Measurable.const_mul
  apply SphericalSlicing.measurable_integral
  let G (z : (Orth d × ℝ) × ℝ) :=
    (z.1.1,z.1.2+√(j*step (n+1) (scale i)+z.2^2))
  have hg : Continuous G := by unfold G; fun_prop
  have hc := (layer_cont A.V A.e f).comp hg
  exact hc.measurable

def wave (f : Test d) (x : Space d) (s : ℝ) (k : Orth d) (a : ℝ) :=
  layer A.V A.e f k (Chart.scalar A.e k x+√(s+a^2))

variable (ax : Axis A.V A.e) (b : ∀ k, SphericalCoupling.Band (layer A.V A.e f k) L)

include ax b

lemma wave_int (x : Space d) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (Function.uncurry (wave A f x s)) ((orthHaar d).prod volume) := by
  let G (z : Orth d × ℝ) := (z.1, Chart.scalar A.e z.1 x+√(s+z.2^2))
  have hg : Continuous G := by unfold G Chart.scalar; fun_prop
  have hc := (layer_cont A.V A.e f).comp hg
  apply Continuous.integrable_of_hasCompactSupport hc
  refine HasCompactSupport.intro (isCompact_univ.prod
    (isCompact_closedBall (0:ℝ) (‖x‖+4))) fun a ha => ?_
  simp only [Set.mem_prod,mem_univ,true_and,mem_closedBall,dist_zero_right,not_le,
    Real.norm_eq_abs] at ha
  apply (b a.1).high
  have he : |a.2| ≤ √(s+a.2^2) := le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  change 4 < |Chart.scalar A.e a.1 x+√(s+a.2^2)|
  linarith [neg_le_abs (Chart.scalar A.e a.1 x),ax.scalar_bound a.1 x,
    le_abs_self (Chart.scalar A.e a.1 x+√(s+a.2^2))]

variable [NeZero d]

theorem formula (i : ℕ) (hf : vanishes f 4) (x : Space d) :
    radialFactor A.Wide (n+1) (scale i) * A.smooth (scale i) f x =
      ∫ k, profile A i f k (Chart.scalar A.e k x) ∂orthHaar d := by
  have hB := Slab.offset_zero (by norm_num) hf x
  have hs (j : ℕ) := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (step_nn (n+1) (scale i))
  have hi (j : ℕ) := wave_int A ax b x (hs j)
  rw [A.smooth_sum i (by norm_num) hf, radialSum]
  unfold profile Abel.line Abel.scan
  refine Eq.trans ?_ (integral_finsetSum (range (n+1+1))
    (fun j _ => (hi j).integral_prod_left.const_mul (signBin (n+1) j))).symm
  refine sum_congr rfl fun j _ => ?_
  simp only [Function.uncurry_apply_pair]
  rw [A.wide_integral (orbit_cont (offset x f).continuous) hB,integral_const_mul,
    integral_integral_swap (f := wave A f x _) (hi j)]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun a => ?_))
  exact ax.orbit_layer hf x (add_nonneg (hs j) (sq_nonneg _))

end OddCase

end TruthMines.SphericalCoupling
