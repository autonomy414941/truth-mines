module

public import TruthMines.Results.IsingGap.Pairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One-site resampling is an orthogonal projection. The identities use the
Gibbs weights derived directly from the couplings. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {J : Bonds V}

theorem log_flip (hJ : Ferromagnetic J) (i : V) (x : State V) :
    logWeight J x - logWeight J (flipAt i x) = 2 * fieldAt J i x * spin i x := by
  let y := flipAt i x
  have he (k : V) :
      spin k x * fieldAt J k x - spin k y * fieldAt J k y =
      (if k = i then 2 * spin i x * fieldAt J i x else 0) +
        2 * spin i x * (J i k * spin k x) := by
    have hh := field_flip J k i x
    rw [hJ.symm k i] at hh
    by_cases h : k = i
    · subst k
      simp only [y, spin_flip, hJ.diag, mul_zero, zero_mul, ↓reduceIte] at hh ⊢
      linarith [congrArg (fun z => spin i x * z) hh]
    · simp only [y, spin_other (Ne.symm h), h, ↓reduceIte]
      linarith [congrArg (fun z => spin k x * z) hh]
  unfold logWeight
  rw [← sub_div, ← sum_sub_distrib]
  change (∑ k, (spin k x * fieldAt J k x - spin k y * fieldAt J k y)) / 2 = _
  simp only [he, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, ← mul_sum]
  unfold fieldAt
  ring

theorem balance (hJ : Ferromagnetic J) (i : V) (x : State V) :
    gibbs J x * (spin i x - bias J i x) =
      -(gibbs J (flipAt i x) * (spin i (flipAt i x) - bias J i (flipAt i x))) := by
  rw [hJ.bias_flip, spin_flip]
  let a := fieldAt J i x * spin i x
  let z := logWeight J x - a
  have he : gibbs J x = Real.exp z * Real.exp a := by
    rw [gibbs, ← Real.exp_add, show z + a = logWeight J x by unfold z; ring]
  have hf : gibbs J (flipAt i x) = Real.exp z * Real.exp (-a) := by
    rw [gibbs, ← Real.exp_add]
    congr 1
    unfold z a
    linarith [log_flip hJ i x]
  have ht : spin i x * bias J i x = Real.tanh a := (spin_tanh i x _).symm
  have hb : (Real.exp a + Real.exp (-a)) * (spin i x * bias J i x) =
      Real.exp a - Real.exp (-a) := by
    rw [ht, Real.tanh_eq]
    exact mul_div_cancel₀ _ (by positivity)
  have hc := congrArg (fun v => Real.exp z * spin i x * v) hb
  rw [he, hf]
  have hd : spin i x ^ 2 = 1 := by rw [sq, spin_sq]
  linarith [congrArg (fun v => Real.exp z * (Real.exp a + Real.exp (-a)) * bias J i x * v) hd]

theorem residual_orthogonal (hJ : Ferromagnetic J) (i : V) (f g : Obs V)
    (hg : ∀ x, g (flipAt i x) = g x) : pairing J g (residual J i f) = 0 := by
  let p := fun x => gibbs J x * g x * residual J i f x
  have he (x : State V) : p (flipAt i x) = -p x := by
    unfold p
    rw [hg, residual_apply, residual_apply, diff_flip]
    have h := balance hJ i x
    linarith [congrArg (fun v => v * g x * diff i f x) h]
  have hh := sum_flip p i
  simp only [he, sum_neg_distrib] at hh
  change ∑ x, p x = 0
  linarith

theorem update_flip (hJ : Ferromagnetic J) (i : V) (f : Obs V) (x : State V) :
    update J i f (flipAt i x) = update J i f x := by
  simp [update, hJ.bias_flip]

theorem residual_pair (hJ : Ferromagnetic J) (i : V) (f g : Obs V) :
    pairing J f (residual J i g) = pairing J (residual J i f) (residual J i g) := by
  rw [show residual J i f = f - update J i f from rfl, sub_pair,
    residual_orthogonal hJ _ _ _ (update_flip hJ i f), sub_zero]

end TruthMines.Results.IsingGap
