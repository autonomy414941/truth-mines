module

public import TruthMines.Results.SandglassCoupling.Preserve

/-!
# Charging one exposed coordinate

A step exposing a bit gives a reduction in its product mean.
We charge the entropy of the bit at the same time and use its
deficit from marginal entropy to control the mean gain.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass.Antithetic

open Finset Filter Real
open TruthMines.Core.InformationTheory
open scoped Classical

variable {Ω Γ Δ I A B : Type} [Fintype Ω]

def baseline (a : ℝ) := a^2 + 0.1296 * variance a

def credit (a w : ℝ) := 0.594*binEntropy a - 0.203*1.36*gain a^2*w

def charge (a w : ℝ) := credit a w + 0.203*baseline a*w

theorem credit_bound (p : Law Ω) {f : Ω → ℝ} (hf : ∀ a, 0 ≤ f a) (hf' : ∀ a, f a ≤ 1)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    0.594 * p.mean (fun a ↦ binEntropy (f a)) - 0.203*1.36*(p.mean fun a ↦ gain (f a))^2*w ≤
      credit (p.mean f) w := by
  have hh := (mul_le_mul_of_nonneg_right (gain_average p f) hw).trans
    (mul_le_of_le_one_right (mul_nonneg (by norm_num) (spread_nonneg p f)) hw')
  unfold credit
  linarith only [hh,spread_nonneg p f,entropy_deficit p hf hf']

namespace Controlled

variable {p : Law Ω} (q : Controlled p) (X : Ω → Finset I) (i : I)

theorem basic : productMean q.joint (miss X i) ≤ baseline (p.absent X i) := by
  have hh := q.high (miss X i)
  rw [bit_spread] at hh
  exact hh

variable [Fintype Γ] (o : Ω → Γ)

def expose : Controlled p :=
  q.step o (fun a ↦ bitSignal (Law.posterior p o (o a)) X i)

theorem charge_step {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    0.594 * (p.info (Law.join o (Law.bit X i)) - p.info o) +
      0.203 * productMean (q.expose X i o).joint (miss X i) * w ≤
        charge (p.absent X i) w := by
  let f (a : Ω) := (Law.posterior p o (o a)).absent X i
  let u := fun a ↦ bitSignal (Law.posterior p o (o a)) X i
  have hd : drift o u (miss X i) = fun a ↦ gain (f a) := by
    funext a
    exact bit_cross ..
  have he : p.mean f = p.absent X i := Law.condition_mean p o (miss X i)
  have hc := credit_bound p (f := f) (fun a ↦ Law.absent_nonneg ..)
    (fun a ↦ Law.absent_le ..) hw hw'
  rw [he] at hc
  have hh := q.refresh_high o u (miss X i)
  rw [bit_spread,hd] at hh
  change productMean (q.expose X i o).joint (miss X i) ≤ baseline (p.absent X i) -
    1.36 * (p.mean fun a ↦ gain (f a))^2 at hh
  have ht : p.info (Law.join o (Law.bit X i)) ≤
      p.info o + p.mean (fun a ↦ binEntropy (f a)) := Law.bit_step p o X i
  unfold charge
  linarith only [hc,ht,mul_le_mul_of_nonneg_right hh hw]

end Controlled


end TruthMines.Sandglass.Antithetic
