module

public import TruthMines.Results.IsingGap.Minimizer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first variation on the centered subspace. This also identifies
the variational gap with the first nonzero eigenvalue. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem right_variation {a b d : ℝ} (hd : 0 < d)
    (h : ∀ t : ℝ, 0 < t → t ≤ d → 0 ≤ 2 * t * a + t ^ 2 * b) : 0 ≤ a := by
  by_contra! hneg
  let t := min d (-a / (|b| + 1))
  have ht : 0 < t := lt_min hd (div_pos (neg_pos.mpr hneg) (by positivity))
  have he := (le_div_iff₀ (by positivity : 0 < |b| + 1)).mp
    (show t ≤ -a / (|b| + 1) from min_le_right _ _)
  have hh : 2 * a + t * b < 0 := by
    linarith [mul_le_mul_of_nonneg_left (le_abs_self b) ht.le]
  linarith [h t ht (min_le_left _ _), mul_neg_of_pos_of_neg ht hh]

variable {J : Bonds V} {f : Obs V}

theorem centered_sum (hf : Centered J f) {g : Obs V} (hg : Centered J g) (t : ℝ) :
    Centered J (f + t • g) := by
  rw [Centered, add_pair, scale_pair, show pairing J f 1 = 0 from hf,
    show pairing J g 1 = 0 from hg]
  ring

theorem norm_variation (J : Bonds V) (f g : Obs V) (t : ℝ) :
    pairing J (f + t • g) (f + t • g) = pairing J f f + 2 * t * pairing J f g +
      t ^ 2 * pairing J g g := by
  rw [add_pair, pair_add, pair_add, scale_pair, pair_scale, scale_pair, pair_scale,
    pairing_comm J g f]
  ring

theorem energy_variation (hJ : Ferromagnetic J) (f g : Obs V) (t : ℝ) :
    pairing J (f + t • g) (generator J (f + t • g)) = pairing J f (generator J f) +
      2 * t * pairing J g (generator J f) + t ^ 2 * pairing J g (generator J g) := by
  rw [generator_add, generator_scale, add_pair, pair_add, pair_add, scale_pair,
    pair_scale, scale_pair, pair_scale, self_adjoint hJ f g]
  ring

theorem gap_eigenvector [Nonempty V] (hJ : Ferromagnetic J) (hc : Centered J f)
    (he : pairing J f (generator J f) = gap J * pairing J f f) :
    generator J f = gap J • f := by
  let g := gap J • f - generator J f
  have hg : Centered J g := by
    rw [Centered, sub_pair, scale_pair, show pairing J f 1 = 0 from hc,
      show pairing J (generator J f) 1 = 0 from generator_centered hJ f, mul_zero, sub_zero]
  have hv : 0 ≤ pairing J g (generator J f) - gap J * pairing J f g := by
    apply right_variation (b := pairing J g (generator J g) - gap J * pairing J g g)
      (by norm_num : (0 : ℝ) < 1)
    intro t ht _
    have hb := (poincare J).2 _ (centered_sum hc hg t)
    rw [norm_variation, energy_variation hJ, he] at hb
    linarith
  have hh : pairing J g g = 0 := by
    apply le_antisymm _ (pairing_nonneg _ _)
    change pairing J g (gap J • f - generator J f) ≤ _
    rw [pair_sub, pair_scale, pairing_comm J g f]
    linarith
  exact (sub_eq_zero.mp (show gap J • f - generator J f = 0 from paired_zero hh)).symm


theorem gap_le_one [Nonempty V] (hJ : Ferromagnetic J) : gap J ≤ 1 := by
  obtain ⟨i⟩ := ‹Nonempty V›
  have h := (poincare J).2 _ (centered_spin J i)
  have he : generator J (spin i) = residual J i (spin i) := by
    rw [generator_spin]
    ext x; simp [residual_apply]
  have hb := projection_minimal hJ i (spin i) 0 (by simp)
  rw [sub_zero] at hb
  rw [he, residual_pair hJ] at h
  exact (mul_le_mul_iff_left₀ (pairing_pos J (spin_ne i))).mp
    (by simpa using h.trans hb)

end TruthMines.Results.IsingGap
