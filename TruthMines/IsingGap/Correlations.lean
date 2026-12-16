module

public import TruthMines.IsingGap.Weak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! First moments of the increasing slow mode. The comparison with linear
fields uses positivity of Dirichlet pairings on increasing functions,
without a correlation inequality as an extra hypothesis. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

def signal (J : Bonds V) (f : Obs V) (i : V) := pairing J f (spin i)

def variance (J : Bonds V) (i : V) : Obs V := 1 - bias J i * bias J i

theorem diff_linear (i : V) (a : V → ℝ) :
    diff i (∑ j, a j • spin j) = fun _ => a i := by
  rw [diff_sum, sum_eq_single i]
  · rw [diff_scale, diff_self]
    ext x; simp
  · intro j _ h; rw [diff_scale, diff_other (Ne.symm h), smul_zero]
  · simp

theorem pair_linear (J : Bonds V) (f : Obs V) (a : V → ℝ) :
    pairing J f (∑ j, a j • spin j) = ∑ j, a j * signal J f j := by
  simp only [pair_sum, pair_scale, signal]

variable {J : Bonds V} {f : Obs V}

theorem Slow.bias_pair (hf : Slow J f) (hJ : Ferromagnetic J) (i : V) :
    pairing J f (bias J i) = (1 - gap J) * signal J f i := by
  have hh := self_adjoint hJ f (spin i)
  rw [generator_spin, pair_sub, hf.eigen, pair_scale, pairing_comm J (spin i)] at hh
  unfold signal
  linarith

/-- The expected variance times the difference is exactly the
spectral gap times the one-spin moment. -/
theorem Slow.signal_identity (hf : Slow J f) (hJ : Ferromagnetic J) (i : V) :
    pairing J 1 (variance J i * diff i f) = gap J * signal J f i := by
  have he : variance J i * diff i f =
      spin i * residual J i f + bias J i * residual J i f := by
    ext x
    simp only [variance, residual_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.add_apply]
    linarith [congrArg (fun r => r * diff i f x) (spin_sq i x)]
  rw [he, pair_add, pair_mul, pair_mul, one_mul, one_mul,
    residual_orthogonal hJ _ _ _ (hJ.bias_flip i), add_zero, residual_pair hJ,
    pairing_comm, ← residual_pair hJ]
  have hs : residual J i (spin i) = spin i - bias J i := by ext x; simp [residual_apply]
  rw [hs, pair_sub, hf.bias_pair hJ]
  unfold signal
  ring

variable [Nonempty V]

theorem Slow.signal_nonneg (hf : Slow J f) (hJ : Ferromagnetic J) (i : V) :
    0 ≤ signal J f i := by
  apply hf.positive_pair hJ
  intro j x
  by_cases h : j = i
  · subst j; simp
  · rw [diff_other h]; simp

theorem Slow.signal_bounds (hf : Slow J f) (hJ : Ferromagnetic J) (h : Weak J)
    (i : V) :
    (∑ j, strength J i j * signal J f j) / 4 ≤ (1 - gap J) * signal J f i ∧
    (1 - gap J) * signal J f i ≤ 2 * ∑ j, strength J i j * signal J f j := by
  let l := ∑ j, strength J i j • spin j
  have hlo : Increasing (bias J i - (1 / 4 : ℝ) • l) := by
    intro j x
    unfold l
    rw [diff_sub, diff_scale, diff_linear, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [h.increment_lower hJ j i x]
  have hhi : Increasing ((2 : ℝ) • l - bias J i) := by
    intro j x
    unfold l
    rw [diff_sub, diff_scale, diff_linear, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact sub_nonneg.mpr (bias_increment hJ j i x).2
  have hl := hf.positive_pair hJ hlo
  have hh := hf.positive_pair hJ hhi
  unfold l at hl hh
  rw [pair_sub, pair_scale, pair_linear, hf.bias_pair hJ] at hl hh
  constructor <;> linarith

end TruthMines.IsingGap
