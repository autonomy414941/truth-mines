module

public import TruthMines.Results.VacuumHarmonicContinuation.NormSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coercivity of the time derivative of the mixed pairing -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

theorem pair_rate (h : Region g U) (hp : p ∈ U) (Λ : ℝ) (d : Idx) :
    Rate g p d (testPair g Λ)
      (Λ * (ip (delta g 2 p d) (row (T g 3 p) 0) +
        ip (T g 2 p) (row (delta g 3 p d) 0))) :=
  ((spinT h hp 2 d).pair (spinT h hp 3 d).time h hp).scale Λ

def noise (g : Sym2Field4) (Λ : ℝ) (p : V) :=
  side (T g 3 p) * normalMag g p + 32 * Λ * mag g 2 p ^ 2 * normalMag g p +
  mag g 2 p * (mag g 4 p + 96 * Λ * mag g 2 p * mag g 3 p)

lemma normal_pair (g : Sym2Field4) (p : V) (d : Idx) :
    |ip (row (T g 3 p) d) (row (T g 3 p) 0) -
       (if d = 0 then normalMag g p ^ 2 else 0)| ≤ side (T g 3 p) * normalMag g p := by
  refine Fin.cases ?_ (fun i => ?_) d
  · simp only [ite_true,ip_self,normalMag,sub_self,abs_zero]
    exact mul_nonneg (side_nn _) (size_nn _)
  rw [ite_eq_right (Fin.succ_ne_zero i),sub_zero]
  exact (ip_size _ _).trans (mul_le_mul_of_nonneg_right (cut_spatial _ _) (size_nn _))

namespace Patch

variable {R Λ : ℝ} (b : Patch g U R Λ) (hp : p ∈ outer R)
include b hp

theorem pair_error (d : Idx) :
    |derivAlong g p d (testPair g Λ) - Λ*(if d = 0 then normalMag g p^2 else 0)| ≤
      Λ * noise g Λ p := by
  rw [(pair_rate b.geo (b.mem hp) Λ d).rate,← mul_sub]
  refine bound_mul (abs_of_pos b.pos).le ?_
  have h₂ : size (shiftTerm g 2 p d) ≤ 32 * Λ * mag g 2 p ^ 2 := by
    refine (shift_bound b.geo (b.mem hp) (b.lapse_pos hp) (b.upper hp) 2 d).trans_eq ?_
    push_cast
    ring
  have h₃ : size (row (delta g 3 p d) 0) ≤
      mag g 4 p + 96*Λ*mag g 2 p*mag g 3 p := by
    refine (cut_size _ _).trans <| (delta_bound b.geo (b.mem hp)
      (b.lapse_pos hp) (b.upper hp) 3 d).trans_eq ?_
    push_cast
    ring
  have h₄ := (ip_size (shiftTerm g 2 p d) (row (T g 3 p) 0)).trans
    (mul_le_mul_of_nonneg_right h₂ (size_nn _))
  have h₅ := (ip_size (T g 2 p) (row (delta g 3 p d) 0)).trans
    (mul_le_mul_of_nonneg_left h₃ (size_nn _))
  rw [delta,ip_add,add_sub_right_comm,add_sub_right_comm]
  exact bound_add (bound_add (normal_pair g p d) h₄) h₅

theorem pair_speed {v : Direction} (hv : v 0 = 1) (hc : causal (g p) v) :
    normalMag g p ^ 2 - trackK Λ * normalMag g p * access g p -
      trackK Λ * mag g 2 p * sourceJ g p ≤ slope v (testPair g Λ) p := by
  have he : |slope v (testPair g Λ) p - admLapse4 g p * (Λ * normalMag g p^2)| ≤
      4 * (Λ * (Λ * noise g Λ p)) := by
    rw [slope_frame b.geo (b.mem hp)]
    have hh := sum_abs4 fun d => bound_mul (b.speeds hp hv hc d) (b.pair_error hp d)
    simpa only [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,b.primary hp hv] using hh
  have hl := b.pos
  have hk : 0 ≤ normalMag g p := size_nn _
  have hf := side_nn (T g 3 p)
  have hy := mag_nn g 2 p
  have hs := mag_nn g 3 p
  have hj := mag_nn g 4 p
  have hu := mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hl).mp (b.lower hp))
    (sq_nonneg (normalMag g p))
  have hh : 4*(Λ*(Λ*noise g Λ p)) ≤
      trackK Λ * normalMag g p * access g p + trackK Λ * mag g 2 p * sourceJ g p := by
    apply sub_nonneg.mp
    unfold trackK noise sourceJ access
    ring_nf
    positivity
  linarith only [hu,hh,(abs_le.mp he).1]

end Patch

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
