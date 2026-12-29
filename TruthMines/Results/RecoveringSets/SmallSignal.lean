module

public import TruthMines.Results.RecoveringSets.Cost

/-!
# Resampling with a half-centered bit

Here the signal is half the deviation of a bit from its conditional
mean, with energy at most 1/16. Its cross moment with the bit is
half the conditional variance.
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringSets

open Finset Real
open TruthMines.Core.InformationTheory
open scoped Classical
open TruthMines.Sandglass
open TruthMines.Sandglass.Antithetic

variable {Ω Γ I : Type} [Fintype Ω]

theorem variance_bound (a : ℝ) : variance a ≤ 1/4 := by
  unfold variance
  nlinarith only [sq_nonneg (a-1/2)]

variable (p : Law Ω) (X : Ω → Finset I) (i : I)

def score : Signal p where
  u a := 0.5 * (miss X i a - p.absent X i)
  bound a := by
    have hl : 0 ≤ miss X i a := off_nonneg ..
    have hu : miss X i a ≤ 1 := off_le ..
    rw [abs_le]
    constructor <;> linarith only [hl,hu,p.absent_nonneg X i,p.absent_le X i]
  zero := by
    rw [Law.mul,Law.sub,Law.const]
    change 0.5 * (p.absent X i - p.absent X i) = 0
    ring
  energy := by
    simp only [mul_pow,Law.mul]
    change 0.5^2 * spread p (miss X i) ≤ 0.36
    rw [bit_spread]
    linarith only [variance_bound (p.absent X i)]

theorem score_energy :
    energy (score p X i) = 0.25 * variance (p.absent X i) := by
  unfold energy Signal.cross
  simp only [← sq,score,mul_pow,Law.mul]
  change 0.5^2 * spread p (miss X i) = _
  rw [bit_spread]
  ring

theorem score_cross :
    (score p X i).cross (miss X i) = 0.5 * variance (p.absent X i) := by
  simp only [Signal.cross,score,mul_assoc,sub_mul,← sq,bit_sq,Law.mul,Law.sub]
  change 0.5 * (p.absent X i - p.absent X i * p.absent X i) = _
  unfold variance
  ring

theorem score_cauchy (f : Ω → ℝ) :
    ((score p X i).cross f)^2 ≤ 0.0625 * spread p f := by
  let s := score p X i
  let c := s.cross f
  have he : p.mean (fun a ↦ s.u a * (f a-p.mean f)) = c := by
    simp only [mul_sub,Law.sub,Law.rmul,s.zero,zero_mul,sub_zero]
    rfl
  have hs : p.mean (fun a ↦ s.u a ^ 2) ≤ 0.0625 := by
    simp only [sq]
    change energy (score p X i) ≤ _
    rw [score_energy]
    linarith only [variance_bound (p.absent X i)]
  have hp := p.mean_nonneg
    (fun a ↦ sq_nonneg ((f a - p.mean f) - (16*c) * s.u a))
  have hi (a : Ω) : ((f a - p.mean f) - (16*c) * s.u a)^2 =
      (f a - p.mean f)^2 - (32*c)*(s.u a*(f a-p.mean f)) + (16*c)^2 * s.u a^2 := by ring
  simp only [hi] at hp
  rw [Law.add,Law.sub,Law.mul,Law.mul,he] at hp
  change c^2 ≤ 0.0625 * p.mean (fun a ↦ (f a - p.mean f)^2)
  linarith only [hp,mul_le_mul_of_nonneg_left hs (sq_nonneg (16*c))]


end TruthMines.RecoveringSets
