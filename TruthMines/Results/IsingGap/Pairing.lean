module

public import TruthMines.Results.IsingGap.Generator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary inner-product identities for the positive Gibbs mass. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pairing_comm (J : Bonds V) (f g : Obs V) : pairing J f g = pairing J g f := by
  apply sum_congr rfl
  intro x _
  ring

theorem pair_add (J : Bonds V) (f g h : Obs V) :
    pairing J f (g + h) = pairing J f g + pairing J f h := by
  simp [pairing, mul_add, sum_add_distrib]

theorem add_pair (J : Bonds V) (f g h : Obs V) :
    pairing J (f + g) h = pairing J f h + pairing J g h := by
  rw [pairing_comm, pair_add, pairing_comm J h f, pairing_comm J h g]

theorem pair_sub (J : Bonds V) (f g h : Obs V) :
    pairing J f (g - h) = pairing J f g - pairing J f h := by
  simp [pairing, mul_sub, sum_sub_distrib]

theorem sub_pair (J : Bonds V) (f g h : Obs V) :
    pairing J (f - g) h = pairing J f h - pairing J g h := by
  rw [pairing_comm, pair_sub, pairing_comm J h f, pairing_comm J h g]

theorem pair_mul (J : Bonds V) (f g h : Obs V) :
    pairing J f (g * h) = pairing J (f * g) h := by
  simp [pairing, mul_assoc]

theorem pair_scale (J : Bonds V) (f : Obs V) (r : ℝ) (g : Obs V) :
    pairing J f (r • g) = r * pairing J f g := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro x _
  ring

theorem scale_pair (J : Bonds V) (r : ℝ) (f g : Obs V) :
    pairing J (r • f) g = r * pairing J f g := by
  rw [pairing_comm, pair_scale, pairing_comm]

theorem pair_sum {ι : Type*} (J : Bonds V) (f : Obs V) (s : Finset ι) (g : ι → Obs V) :
    pairing J f (∑ i ∈ s, g i) = ∑ i ∈ s, pairing J f (g i) := by
  simp only [pairing, Finset.sum_apply, mul_sum]
  rw [sum_comm]

theorem pairing_nonneg (J : Bonds V) (f : Obs V) : 0 ≤ pairing J f f := by
  apply sum_nonneg
  intro x _
  rw [mul_assoc]
  exact mul_nonneg (gibbs_pos J x).le (mul_self_nonneg _)

theorem pairing_pos (J : Bonds V) {f : Obs V} (hf : f ≠ 0) : 0 < pairing J f f := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
  apply sum_pos'
  · intro y _
    rw [mul_assoc]
    exact mul_nonneg (gibbs_pos J y).le (mul_self_nonneg _)
  · refine ⟨x, mem_univ _, ?_⟩
    rw [mul_assoc]
    exact mul_pos (gibbs_pos J x) (mul_self_pos.mpr hx)

theorem paired_zero {J : Bonds V} {f : Obs V} (h : pairing J f f = 0) : f = 0 := by
  by_contra hn
  exact (pairing_pos J hn).ne' h

theorem Antisymmetric.centered {f : Obs V} (hf : Antisymmetric f) (J : Bonds V) :
    Centered J f := by
  have he := sum_rev (fun x => gibbs J x * f x * (1 : Obs V) x)
  unfold Antisymmetric at hf
  simp only [gibbs_rev, Pi.one_apply, hf, mul_neg, neg_mul, sum_neg_distrib] at he
  unfold Centered pairing
  simp only [Pi.one_apply]
  linarith

theorem centered_spin (J : Bonds V) (i : V) : Centered J (spin i) :=
  Antisymmetric.centered (spin_rev i) J

end TruthMines.Results.IsingGap
