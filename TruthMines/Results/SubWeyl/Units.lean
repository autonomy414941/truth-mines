module

public import TruthMines.Results.SubWeyl.Correction

/-!
# Unit shells and their dependence on the complex parameter

The moving factor is in the second coordinate. For each fixed shell only
finitely many lattice points occur, independently of the complex parameter.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real Set MeasureTheory
open scoped ContDiff

def unitFrame (u : ℝ) (n : ℕ) : Frame := ⟨1,u^n⟩

def shellSum (A : Angle) {u : ℝ} (hu : 1 < u) (j : ℤ) (s : ℂ) (n : ℕ) :=
  absPower (second u j s) (u^n) * centered A (unitFrame u n)
    (mellinWindow (band hu) (first u j s)) (mellinWindow (band hu) (second u j s))

def continuation (A : Angle) {u : ℝ} (hu : 1 < u) (j : ℤ) (s : ℂ) :=
  ((∑' n, shellSum A hu j s n) + correction hu j s / ((2*A.d : ℝ) : ℂ)) / 2

variable (A : Angle) {u : ℝ} (hu : 1 < u)

include hu in
theorem frame_volume (n : ℕ) : (unitFrame u n).vol = u^n := by
  have hp := zero_lt_one.trans hu
  simp [unitFrame,Frame.vol,abs_of_pos (pow_pos hp n)]

include hu in
theorem frame_ge (n : ℕ) : 1 ≤ (unitFrame u n).vol :=
  (frame_volume hu n).symm ▸ one_le_pow₀ hu.le

def nodes (hu : 1 < u) (n : ℕ) :=
  (Frame.finite A (zero_lt_one.trans_le (frame_ge hu n)) 1 1).toFinset

theorem nodes_mem (n : ℕ) (z : Points) :
    z ∈ nodes A hu n ↔ z ∈ (unitFrame u n).box A 1 1 :=
  Set.Finite.mem_toFinset _

theorem nodes_count (n : ℕ) :
    ((nodes A hu n).card : ℝ) ≤ 6*u^n := by
  have hc := Frame.count (zero_lt_one.trans_le (frame_ge hu n)) zero_le_one zero_le_one
    (fun z hz => (nodes_mem A hu n z).mp hz)
  rw [frame_volume hu] at hc
  linarith [one_le_pow₀ hu.le (n := n)]

theorem weight_vanish (ρ σ : ℂ) (n : ℕ) (z : Points) (hz : z ∉ nodes A hu n) :
    weight A (unitFrame u n) (mellinWindow (band hu) ρ) (mellinWindow (band hu) σ) z = 0 := by
  by_cases hx : |(unitFrame u n).x A z| ≤ 1
  · have hy : 1 < |(unitFrame u n).y A z| :=
      lt_of_not_ge fun hy => hz ((nodes_mem A hu n z).mpr ⟨hx,hy⟩)
    simp [weight,mellinWindow,band_out hu hy.le]
  · simp [weight,mellinWindow,band_out hu (lt_of_not_ge hx).le]

theorem diff_window (x : ℝ) :
    Differentiable ℂ (fun z => mellinWindow (band hu) z x) :=
  (diff_absPower x).const_mul _

theorem diff_shell (j : ℤ) (n : ℕ) : Differentiable ℂ (fun s => shellSum A hu j s n) := by
  have hρ := diff_first u j
  have hσ := diff_second u j
  have h := (band_shape hu).entire
  unfold shellSum centered
  simp only [tsum_eq_sum (weight_vanish A hu _ _ n)]
  refine ((diff_absPower _).comp hσ).mul (Differentiable.sub ?_ ?_)
  · exact Differentiable.fun_sum fun z _ =>
      ((diff_window hu _).comp hρ).mul ((diff_window hu _).comp hσ)
  · exact (((h.comp hρ).mul (h.comp hσ)).div_const _).const_mul _

theorem scalar_norm (hu : 1 < u) (j : ℤ) (s : ℂ) (n : ℕ) :
    ‖absPower (second u j s) (u^n)‖ = (u^n)^(-s.re) := by
  have hp := pow_pos (zero_lt_one.trans hu) n
  rw [norm_absPower _ hp.ne',abs_of_pos hp,second_re]

theorem geom_power (hu : 1 < u) (e : ℝ) (n : ℕ) :
    (u^n)^e = (u^e)^n := by
  have hp := (zero_lt_one.trans hu).le
  rw [← Real.rpow_natCast_mul hp,mul_comm,Real.rpow_mul_natCast hp]

theorem geom_summable {e : ℝ} (hu : 1 < u) (he : e < 0) :
    Summable (fun n : ℕ => (u^e)^n) :=
  summable_geometric_of_lt_one (Real.rpow_nonneg (zero_lt_one.trans hu).le _)
    (Real.rpow_lt_one_of_one_lt_of_neg hu he)


end TruthMines.Results.SubWeyl
