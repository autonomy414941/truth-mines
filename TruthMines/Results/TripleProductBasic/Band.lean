/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.BallTransform

/-!
# One negative Fourier level

The difference of two normalized additive balls isolates one
multiplicative annulus, for every conductor-zero scaling.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

@[expose] public def disk (n : ℤ) : LocalField v → ℂ :=
  (lattice v n : Set (LocalField v)).indicator fun _ => 1

@[expose] public def band (n : ℤ) (t : LocalField v) : ℂ :=
  q v ^ (-n) * disk v n t - q v ^ (-(n+1)) * disk v (n+1) t

public lemma disk_apply (n : ℤ) (t : LocalField v) :
    disk v n t = if ‖t‖ ≤ v.step ^ n then 1 else 0 := by
  simp only [disk,Set.indicator,SetLike.mem_coe,mem_lattice_iff]

variable (χ : Scale v)

private lemma cut (n : ℤ) (l : LocalField v) :
    (fun t => disk v n t * phase v χ (l*t)) =
      (lattice v n : Set (LocalField v)).indicator (fun t => phase v χ (l*t)) := by
  funext t
  simp [disk,Set.indicator,ite_mul]

public lemma disk_int (n : ℤ) (l : LocalField v) :
    Integrable (fun t => disk v n t * phase v χ (l*t)) (unitAdditiveHaar v) := by
  rw [cut,integrable_indicator_iff (lattice_measurable v n),lattice_eq_ball]
  exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
    ((phase_continuous v χ).comp (continuous_const.mul continuous_id)).continuousOn

public lemma disk_fourier (n p : ℤ) (z : Angular v) :
    (∫ t, disk v n t * phase v χ (entry v p z * t) ∂unitAdditiveHaar v) =
      if n ≤ p then q v ^ n else 0 := by
  rw [cut,integral_indicator (lattice_measurable v n),ball_transform,norm_entry,
    ← zpow_add₀ v.step_pos.ne']
  have he : v.step ^ (-p+n) ≤ 1 ↔ n ≤ p := by
    rw [← zpow_zero v.step,step_cmp]
    omega
  simp only [he]

public lemma band_int (n : ℤ) (l a : LocalField v) :
    Integrable (fun d => band v n (d+a) * phase v χ (l * (d+a))) (unitAdditiveHaar v) := by
  suffices h : Integrable (fun t => band v n t * phase v χ (l*t)) (unitAdditiveHaar v) from
    h.comp_add_right a
  simp only [band,sub_mul,mul_assoc]
  exact ((disk_int v χ n l).const_mul _).sub ((disk_int v χ (n+1) l).const_mul _)

public lemma band_fourier (n p : ℤ) (z : Angular v) (a : LocalField v) :
    (∫ d, band v n (d+a) * phase v χ (entry v p z * (d+a)) ∂unitAdditiveHaar v) =
      if p = n then 1 else 0 := by
  rw [integral_add_right_eq_self (fun t => band v n t * phase v χ (entry v p z * t))]
  simp only [band,sub_mul,mul_assoc]
  rw [integral_sub ((disk_int v χ n _).const_mul _) ((disk_int v χ (n+1) _).const_mul _),
    integral_const_mul,integral_const_mul,disk_fourier,disk_fourier]
  have hu (k : ℤ) : q v ^ (-k) * q v ^ k = 1 := by
    rw [← zpow_add₀ (q_ne_zero v),neg_add_cancel,zpow_zero]
  split_ifs <;> first | omega | simp only [hu,sub_self,sub_zero,mul_zero]

end TruthMines.Results.TripleProductBasic
