module

public import TruthMines.Results.ContinuedFractions.FourForms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# An auxiliary three-form argument for repeated prefixes

A second column entry which is a fixed real multiple of Q up to
O(1/Q) must be a fixed rational combination of the first column
along the sampling, provided that multiple is a real period.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

open Filter Matrix Core.NumberTheory.Transcendence.CurvePeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling along along_le)
open scoped Topology

def P (d : ℕ → ℤ) (i : ℕ) := (word d 0 i 1 0 : ℝ)

private def forms₃ (α R S : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; α, -1, 0; R, 0, S]

private theorem forms₃_det (α R : ℝ) {S : ℝ} (h : S ≠ 0) : (forms₃ α R S).det ≠ 0 := by
  simp [forms₃, det_fin_three, h]

private theorem forms₃_mem {α R S : ℝ} (hp : α ∈ PeriodReal) (hR : R ∈ PeriodReal)
    (hS : S ∈ PeriodReal) (i j : Fin 3) : forms₃ α R S i j ∈ PeriodReal := by
  fin_cases i <;> fin_cases j <;> simp [forms₃, hp, hR, hS]

variable {b H n : ℕ} {d : ℕ → ℤ} {x : ℕ → ℝ} {j : ℕ → ℕ}

theorem tends_of_window [Sampling] (hj : ∀ᶠ n in along, window n ≤ j n) :
    Tendsto j along atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [hj, (eventually_ge_atTop k).filter_mono along_le] with n he hn
  unfold window at he
  omega

namespace Expansion

variable (hx : Expansion d x) (hd : Alphabet d b)
include hx hd

theorem ratio_tends : Tendsto (fun n => P d n / Q d n) atTop (𝓝 (x 0)) := by
  simpa only [P, Q, center, norm_entry, Rat.cast_div, q, product, liftMat_apply,
    Rat.cast_intCast] using hx.tendsto hd 0

variable [Sampling]

theorem first_independent (hq : Nonquadratic (x 0)) (hj : ∀ᶠ n in along, window n ≤ j n)
    {a c : ℚ} (he : ∀ᶠ n in along, (a : ℝ)*Q d (j n) + (c : ℝ)*P d (j n) = 0) :
    a = 0 ∧ c = 0 := by
  have ht := (((TruthMines.ContinuedFractions.Expansion.ratio_tends hx) hd).comp (tends_of_window hj)).const_mul (c : ℝ)
  refine hq.linear (tendsto_nhds_unique (ht.const_add (a : ℝ)) ?_)
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with n h
  change 0 = (a : ℝ) + c*(P d (j n) / Q d (j n))
  have hne := ((TruthMines.ContinuedFractions.Alphabet.Q_pos hd) (j n)).ne'
  field_simp
  linear_combination -h

omit [Sampling] in
private theorem three_small {m : ℕ} {R S C : ℝ} {t : ℤ} (hm : window n ≤ m)
    (hc : 0 ≤ C) (he : |R * Q d m + S*t| ≤ C * (Q d m)⁻¹) :
    (∏ k, ‖(forms₃ (x 0) R S).mulVec
      (fun l => (![word d 0 m 0 0, word d 0 m 1 0, t] l : ℝ)) k‖) ≤ C * scale (-1) n := by
  have hQ := (TruthMines.ContinuedFractions.Alphabet.Q_pos hd) m
  have h : |Q d m| * |x 0 * Q d m - P d m| ≤ 1 := by
    rw [abs_of_pos hQ]
    exact (mul_le_mul_of_nonneg_left ((TruthMines.ContinuedFractions.Expansion.err_bound hx) hd m 0) hQ.le).trans_eq (mul_inv_cancel₀ hQ.ne')
  have ht := mul_le_mul h he (abs_nonneg _) zero_le_one
  rw [one_mul] at ht
  have ht' := ht.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (scale_pos ..) ((TruthMines.ContinuedFractions.Alphabet.Q_large hd) hm)) hc)
  rw [inv_scale] at ht'
  simpa [forms₃, Fin.prod_univ_three, mulVec, dotProduct, Fin.sum_univ_three, Real.norm_eq_abs,
    Q, P, sub_eq_add_neg] using ht'

theorem three_forms (hp : x 0 ∈ PeriodReal) (hq : Nonquadratic (x 0))
    (hj : ∀ᶠ n in along, window n ≤ j n ∧ j n ≤ H * window n)
    {R S C : ℝ} (hR : R ∈ PeriodReal) (hS : S ∈ PeriodReal) (hs : S ≠ 0) (hc : 0 ≤ C)
    (r : Fin 2) (he : ∀ᶠ n in along,
      |R * Q d (j n) + S * word d 0 (j n) r 1| ≤ C * (Q d (j n))⁻¹) :
    ∃ a c : ℚ, ∀ᶠ n in along, (word d 0 (j n) r 1 : ℝ) =
      (a : ℝ)*Q d (j n) + (c : ℝ)*P d (j n) := by
  let v (n : ℕ) := ![word d 0 (j n) 0 0, word d 0 (j n) 1 0, word d 0 (j n) r 1]
  let B := TruthMines.ContinuedFractions.Alphabet.cost b H + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (TruthMines.ContinuedFractions.Alphabet.cost_nonneg ..) zero_lt_one
  have hh : ∀ᶠ n in along, ‖v n‖ ≤ scale B n := by
    filter_upwards [hj, (eventually_ge_atTop 1).filter_mono along_le] with n hm hn
    have hu (k l : Fin 2) : ‖word d 0 (j n) k l‖ ≤ scale B n := by
      rw [Int.norm_eq_abs]
      exact (TruthMines.ContinuedFractions.Alphabet.Q_entry hd ..).trans (((TruthMines.ContinuedFractions.Alphabet.size hd) _ _ _ hn hm.2).trans
        (scale_mono (lt_add_one _).le _))
    apply (pi_norm_le_iff_of_nonneg (scale_pos ..).le).mpr
    intro k
    fin_cases k
    · exact hu 0 0
    · exact hu 1 0
    · exact hu r 1
  have ht : ∀ᶠ n in along,
      (∏ k, ‖(forms₃ (x 0) R S).mulVec (fun l => (v n l : ℝ)) k‖) ≤ C * scale (-1) n := by
    filter_upwards [hj, he] with n hn hm
    exact (three_small hx) hd hn.1 hc hm
  obtain ⟨p,⟨k,hk⟩,he'⟩ := subspace_relation (by simp : 2 ≤ Fintype.card (Fin 3))
    (forms₃ (x 0) R S) (forms₃_det _ _ hs) (forms₃_mem hp hR hS) _ hB hh ht
  have hp' : ∀ᶠ n in along, (p 0 : ℝ)*Q d (j n) + (p 1 : ℝ)*P d (j n) +
      (p 2 : ℝ)*word d 0 (j n) r 1 = 0 := by
    filter_upwards [he'] with n h
    simp [Fin.sum_univ_three, v] at h
    unfold Q P
    exact_mod_cast h
  have hn : p 2 ≠ 0 := by
    intro hh'
    obtain ⟨h₀,h₁⟩ := (TruthMines.ContinuedFractions.Expansion.first_independent hx) hd hq (hj.mono fun _ h => h.1)
      (a := p 0) (c := p 1) (by simpa [hh'] using hp')
    fin_cases k
    · exact hk h₀
    · exact hk h₁
    · exact hk hh'
  refine ⟨-p 0 / p 2, -p 1 / p 2, ?_⟩
  filter_upwards [hp'] with n h
  have : (p 2 : ℝ) ≠ 0 := by exact_mod_cast hn
  push_cast
  field_simp
  linear_combination h

end Expansion
end TruthMines.ContinuedFractions
