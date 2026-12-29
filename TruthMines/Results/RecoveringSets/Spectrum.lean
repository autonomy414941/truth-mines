module

public import TruthMines.Results.RecoveringSets.SmallSignal

/-!
# Covariance control with energy at most 1/16

The negative covariance bound applies to the conditional cross
moments. This gives a positive covariance bound of only 1/256
times the variance, with a subtraction for the current bit.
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

open Controlled

structure Small {p : Law Ω} (q : Controlled p) : Prop where
  low : ∀ f, (p.mean f)^2 - 0.0625 * spread p f ≤ productMean q.joint f
  high : ∀ f, productMean q.joint f ≤ (p.mean f)^2 + 0.00390625 * spread p f

theorem initial (p : Law Ω) : Small (independent p) := by
  let s := Signal.neutral p
  have he (f : Ω → ℝ) : productMean (independent p).joint f = (p.mean f)^2 := by
    change productMean (s.joint s) f = _
    rw [productMean,s.product]
    have hz : s.cross f = 0 := by simp [s,Signal.neutral,Signal.cross]
    rw [hz,zero_mul,sub_zero,sq]
  constructor <;> intro f <;> rw [he] <;> linarith only [spread_nonneg p f]

variable {p : Law Ω} {q : Controlled p} (hq : Small q)
  (X : Ω → Finset I) (i : I) (o : Ω → Γ)

def signals (p : Law Ω) (a : Ω) := score (Law.posterior p o (o a)) X i

def localVar (p : Law Ω) (a : Ω) := variance ((Law.posterior p o (o a)).absent X i)

variable [Fintype Γ]

def expose (q : Controlled p) := q.step o (signals X i o p)

private theorem drift_sq (p : Law Ω) (f : Ω → ℝ) :
    (p.mean (drift o (signals X i o p) f))^2 + spread p (drift o (signals X i o p) f) ≤
      0.0625 * (spread p f - spread p (smooth p o f)) := by
  have h := p.mono (fun a _ ↦ score_cauchy (Law.posterior p o (o a)) X i f)
  simp only [Law.mul,spread_eq,Law.sub,Law.condition_mean,smooth,drift,signals] at h ⊢
  rw [show p.mean (smooth p o f) = p.mean f from Law.condition_mean p o f]
  linarith only [h]

include hq

theorem Small.upper (f : Ω → ℝ) :
    productMean (expose X i o q).joint f ≤ (p.mean f)^2 + 0.00390625 * spread p f -
      1.0625 * (p.mean (drift o (signals X i o p) f))^2 := by
  have hh := hq.high (smooth p o f)
  have he : p.mean (smooth p o f) = p.mean f := Law.condition_mean p o f
  rw [he] at hh
  change productMean (q.refresh o (signals X i o p)) f ≤ _
  rw [q.refresh_product]
  linarith only [hh,hq.low (drift o (signals X i o p) f),drift_sq X i o p f]

theorem Small.step : Small (expose X i o q) where
  low f := by
    have hh := hq.low (smooth p o f)
    have he : p.mean (smooth p o f) = p.mean f := Law.condition_mean p o f
    rw [he] at hh
    change _ ≤ productMean (q.refresh o (signals X i o p)) f
    rw [q.refresh_product]
    linarith only [hh,hq.high (drift o (signals X i o p) f),drift_sq X i o p f,
      spread_nonneg p (drift o (signals X i o p) f)]
  high f := (hq.upper X i o f).trans (sub_le_self _ (by positivity))

omit [Fintype Γ] in
theorem Small.basic : productMean q.joint (miss X i) ≤ (p.absent X i)^2 + 1/1024 := by
  have h := hq.high (miss X i)
  rw [bit_spread] at h
  change _ ≤ (p.mean (miss X i))^2 + 1/1024
  linarith only [h,variance_bound (p.absent X i)]

theorem Small.bonus : productMean (expose X i o q).joint (miss X i) ≤
    (p.absent X i)^2 + 1/1024 - 0.265625 * (p.mean (localVar X i o p))^2 := by
  have h := hq.upper X i o (miss X i)
  unfold drift signals at h
  simp only [bit_spread,score_cross,Law.mul] at h
  unfold localVar
  change _ ≤ (p.mean (miss X i))^2 + 1/1024 - _
  linarith only [h,variance_bound (p.absent X i)]


end TruthMines.RecoveringSets
