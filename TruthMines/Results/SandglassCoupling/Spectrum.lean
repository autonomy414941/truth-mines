module

public import TruthMines.Results.SandglassCoupling.Tilt
public import TruthMines.Core.InformationTheory.FiniteConditional

/-!
# Covariance bounds under sequential resampling

A coupling with covariance between −0.36 and 0.36² times variance
retains these bounds after a conditional rank-one perturbation.
For the bit currently exposed, the upper bound also gains the
square of a mean conditional cross moment.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass.Antithetic

open Finset Filter Real
open TruthMines.Core.InformationTheory
open scoped Classical

variable {Ω Γ Δ I A B : Type} [Fintype Ω]

def productMean (q : Law (Ω × Ω)) (f : Ω → ℝ) :=
  q.mean (fun z ↦ f z.1 * f z.2)

structure Controlled (p : Law Ω) where
  joint : Law (Ω × Ω)
  left : ∀ f : Ω → ℝ, joint.mean (fun z ↦ f z.1) = p.mean f
  right : ∀ f : Ω → ℝ, joint.mean (fun z ↦ f z.2) = p.mean f
  low : ∀ f, (p.mean f)^2 - 0.36*spread p f ≤ productMean joint f
  high : ∀ f, productMean joint f ≤ (p.mean f)^2 + 0.1296*spread p f

namespace Controlled

variable {p : Law Ω} (q : Controlled p)

def independent (p : Law Ω) : Controlled p := by
  let s := Signal.neutral p
  have he (f : Ω → ℝ) : productMean (s.joint s) f = (p.mean f)^2 := by
    rw [productMean,s.product]
    have hz : s.cross f = 0 := by simp [s,Signal.neutral,Signal.cross]
    rw [hz,zero_mul,sub_zero,sq]
  exact ⟨s.joint s,s.left s,s.right s,
    fun f ↦ by rw [he]; exact sub_le_self _ (mul_nonneg (by norm_num) (spread_nonneg ..)),
    fun f ↦ by rw [he]; exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (spread_nonneg ..))⟩

variable (o : Ω → Γ) (u : ∀ a : Ω, Signal (Law.posterior p o (o a)))

def refresh : Law (Ω × Ω) := mix q.joint (fun z ↦ (u z.1).joint (u z.2))

def smooth (p : Law Ω) (o : Ω → Γ) (f : Ω → ℝ) (a : Ω) :=
  (Law.posterior p o (o a)).mean f

def drift (f : Ω → ℝ) (a : Ω) := (u a).cross f

theorem refresh_product (f : Ω → ℝ) :
    productMean (q.refresh o u) f =
      productMean q.joint (smooth p o f) - productMean q.joint (drift o u f) := by
  simp only [productMean,refresh,mix_mean,Signal.product,Law.sub,smooth,drift]

variable [Fintype Γ]

theorem drift_bound (f : Ω → ℝ) :
    (p.mean (drift o u f))^2 + spread p (drift o u f) ≤
      0.36 * (spread p f - spread p (smooth p o f)) := by
  have h := p.mono (fun a _ ↦ (u a).cauchy f)
  simp only [Law.mul,spread_eq,Law.sub,Law.condition_mean,smooth,drift] at h ⊢
  rw [show p.mean (smooth p o f) = p.mean f from Law.condition_mean p o f]
  linarith only [h]

theorem refresh_low (f : Ω → ℝ) :
    (p.mean f)^2 - 0.36*spread p f ≤ productMean (q.refresh o u) f := by
  have hh := q.low (smooth p o f)
  have he : p.mean (smooth p o f) = p.mean f := Law.condition_mean p o f
  rw [he] at hh
  rw [q.refresh_product]
  linarith only [hh,q.high (drift o u f),drift_bound o u f,spread_nonneg p (drift o u f)]

theorem refresh_high (f : Ω → ℝ) :
    productMean (q.refresh o u) f ≤ (p.mean f)^2 + 0.1296*spread p f -
      1.36 * (p.mean (drift o u f))^2 := by
  have hh := q.high (smooth p o f)
  have he : p.mean (smooth p o f) = p.mean f := Law.condition_mean p o f
  rw [he] at hh
  rw [q.refresh_product]
  linarith only [hh,q.low (drift o u f),drift_bound o u f]

def step : Controlled p where
  joint := q.refresh o u
  left f := by
    simp only [refresh,mix_mean,Signal.left]
    exact (q.left (smooth p o f)).trans (Law.condition_mean p o f)
  right f := by
    simp only [refresh,mix_mean,Signal.right]
    exact (q.right (smooth p o f)).trans (Law.condition_mean p o f)
  low := q.refresh_low o u
  high f := (q.refresh_high o u f).trans (sub_le_self _ (by positivity))

end Controlled


end TruthMines.Sandglass.Antithetic
