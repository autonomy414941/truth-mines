module

public import TruthMines.DigitFields.Tables

/-!
# A shared denominator for the initial part of a polynomial

The number of shifts in a reading may be arbitrarily large.
After translation to the cutoff, each earlier power is integral.
One copy of every block denominator therefore suffices, up to a
constant integer arising from the rational linear combination.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitFields

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence LowComplexityNumbers MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

open MahlerPeriods.Digits BetaExpansions

variable [Sampling] {A : Type} [Fintype A] {s : A → ℕ → ℚ} {q t : ℕ → ℚ} {H M : ℝ}

def denom (s : A → ℕ → ℚ) (n : ℕ) := ∏ j, (s j n).den

def Initial (s : A → ℕ → ℚ) (q : ℕ → ℚ) :=
  ∃ d : ℕ, 0 < d ∧ ∀ᶠ n in along, (q n).den ∣ d * denom s n

theorem Initial.zero : Initial s 0 :=
  ⟨1,one_pos,.of_forall fun _ => by simp⟩

theorem Initial.add (hq : Initial s q) (ht : Initial s t) : Initial s (q+t) := by
  obtain ⟨d,hd,hq⟩ := hq
  obtain ⟨e,he,ht⟩ := ht
  refine ⟨d*e,mul_pos hd he,?_⟩
  filter_upwards [hq,ht] with n hn hm
  refine (Rat.add_den_dvd_lcm ..).trans (Nat.lcm_dvd (hn.trans ?_) (hm.trans ?_))
  · exact Nat.mul_dvd_mul_right (Nat.dvd_mul_right d e) _
  · exact Nat.mul_dvd_mul_right (Nat.dvd_mul_left e d) _

theorem Initial.smul (hq : Initial s q) (c : ℚ) : Initial s (c • q) := by
  obtain ⟨d,hd,hq⟩ := hq
  refine ⟨c.den*d,mul_pos c.den_pos hd,?_⟩
  filter_upwards [hq] with n hn
  rw [Pi.smul_apply,smul_eq_mul,mul_assoc]
  exact (Rat.mul_den_dvd ..).trans (Nat.mul_dvd_mul_left _ hn)

omit [Sampling] in
private theorem den_le (r : ℚ) : log r.den ≤ height r := by
  rw [height_eq,Module.finrank_self,Nat.cast_one,div_one,Rat.logHeight₁_eq_log_max]
  exact log_le_log (by exact_mod_cast r.den_pos) (by exact_mod_cast le_max_right _ _)

omit [Sampling] in
private theorem height_le {r : ℚ} {X : ℝ} (hX : 0 ≤ X) (hr : ‖(r:ℝ)‖ ≤ exp X) :
    height r ≤ X + log r.den := by
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  rw [Real.norm_eq_abs,Rat.cast_def,abs_div,abs_of_pos hd,div_le_iff₀ hd,
    ← Int.cast_abs,← Int.natCast_natAbs] at hr
  rw [height_eq,Module.finrank_self,Nat.cast_one,div_one,Rat.logHeight₁_eq_log_max,
    ← log_exp X,← log_mul (exp_pos X).ne' hd.ne']
  have hp := r.den_pos
  refine log_le_log (by positivity) ?_
  rw [Nat.cast_max]
  exact max_le hr (le_mul_of_one_le_left hd.le (one_le_exp hX))

theorem Initial.control (hq : Initial s q) (hh : LowComplexityNumbers.Budget s H)
    (hm : Moderate q) (hM : 0 < M) (hs : Small M (value q)) :
    ∀ᶠ n in along, height (q n) ≤ (M+H+1)*n := by
  obtain ⟨d,hd,hq⟩ := hq
  rw [value_def hm] at hs
  filter_upwards [hq,hh,hs.bound,scale_tendsto.eventually (eventually_ge_atTop (log d))]
    with n hn h₁ h₂ h₃
  have he : 0 < denom s n := Finset.prod_pos fun _ _ => Rat.den_pos _
  have hd' := log_le_log (show 0 < ((q n).den : ℝ) by exact_mod_cast Rat.den_pos _)
    (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_dvd (mul_pos hd he) hn))
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),denom,Nat.cast_prod,
    Real.log_prod (fun j _ => Nat.cast_ne_zero.mpr (s j n).den_pos.ne')] at hd'
  have hu := Finset.sum_le_sum (s := Finset.univ) fun j _ => den_le (s j n)
  exact (height_le (r := q n) (X := M*n) (by positivity) h₂).trans (by linarith)

end TruthMines.DigitFields
