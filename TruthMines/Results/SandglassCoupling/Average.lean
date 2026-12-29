module

public import TruthMines.Results.SandglassCoupling.Gain
public import TruthMines.Core.InformationTheory.FiniteEntropy
public import TruthMines.Core.InformationTheory.BinaryEntropy

/-!
# Paying for the loss in gain by the entropy deficit

Replacing successive conditional means by a common marginal incurs
a loss in the desired correlation. The quadratic remainder of the
entropy bound pays for this loss.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass.Antithetic

open Finset Filter Real
open TruthMines.Core.InformationTheory
open scoped Classical

variable {Ω Γ Δ I A B : Type} [Fintype Ω]

theorem atom_zero (p : Law Ω) {f : Ω → ℝ} (hf : ∀ a, 0 ≤ f a) (h : p.mean f = 0)
    {a : Ω} (ha : 0 < p.w a) : f a = 0 := by
  have hh : p.w a * f a ≤ p.mean f :=
    single_le_sum (f := fun b ↦ p.w b * f b) (fun b _ ↦ mul_nonneg (p.nonneg b) (hf b))
      (mem_univ a)
  rw [h] at hh
  exact le_antisymm (nonpos_of_mul_nonpos_right hh ha) (hf a)

def spread (p : Law Ω) (f : Ω → ℝ) :=
  p.mean (fun a ↦ (f a - p.mean f)^2)

theorem spread_nonneg (p : Law Ω) (f : Ω → ℝ) : 0 ≤ spread p f :=
  p.mean_nonneg fun _ ↦ sq_nonneg _

theorem spread_eq (p : Law Ω) (f : Ω → ℝ) :
    spread p f = p.mean (fun a ↦ (f a)^2) - (p.mean f)^2 := by
  simp only [spread,sub_sq,Law.add,Law.sub,Law.rmul,Law.mul,Law.const]
  ring

theorem entropy_deficit (p : Law Ω) {f : Ω → ℝ} (hf : ∀ a, 0 ≤ f a) (hf' : ∀ a, f a ≤ 1) :
    spread p f ≤ binEntropy (p.mean f) - p.mean (fun a ↦ binEntropy (f a)) := by
  have he (h : ∀ a, 0 < p.w a → f a = p.mean f) :
      spread p f ≤ binEntropy (p.mean f) - p.mean (fun a ↦ binEntropy (f a)) := by
    have hu : spread p f = 0 := by
      exact (p.congr (g := fun _ ↦ 0) fun a ha ↦ by simp [h a ha]).trans (p.const 0)
    have hv := p.congr (f := fun a ↦ binEntropy (f a)) (g := fun _ ↦ binEntropy (p.mean f))
      fun a ha ↦ congrArg _ (h a ha)
    rw [hu,hv,Law.const,sub_self]
  rcases (p.mean_nonneg hf).eq_or_lt with hz|hp
  · exact he fun a ha ↦ (atom_zero p hf hz.symm ha).trans hz
  rcases (p.mean_le fun a _ ↦ hf' a).eq_or_lt with hz|hp'
  · have hh : p.mean (fun a ↦ 1-f a) = 0 := by rw [Law.sub,Law.const,hz,sub_self]
    exact he fun a ha ↦ by
      have := atom_zero p (f := fun a ↦ 1-f a) (fun a ↦ sub_nonneg.mpr (hf' a)) hh ha
      linarith
  have h := p.mono (fun a _ ↦ binEntropy_tangent (hf a) (hf' a) hp hp')
  rw [Law.sub,Law.add,Law.rmul,Law.rmul,Law.sub,Law.const] at h
  have he' : binEntropy (p.mean f) =
      (1-p.mean f)*(-log (1-p.mean f)) + p.mean f*(-log (p.mean f)) := by
    simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
    ring
  rw [he',spread]
  linarith only [h]

theorem gain_average (p : Law Ω) (f : Ω → ℝ) :
    gain (p.mean f)^2 - (p.mean fun a ↦ gain (f a))^2 ≤ 1.8 * spread p f := by
  obtain ⟨d,hd⟩ := gain_support (p.mean f)
  have hh := p.mono (fun a _ ↦ hd (f a))
  rw [Law.sub,Law.add,Law.mul,Law.mul,Law.const,Law.sub,Law.const,sub_self,mul_zero,
    add_zero] at hh
  have h₀ : gain (p.mean f) + p.mean (fun a ↦ gain (f a)) ≤ 0.6 := by
    linarith [gain_le (p.mean f),p.mean_le (fun a _ ↦ gain_le (f a))]
  have h₁ := add_nonneg (gain_nonneg (p.mean f)) (p.mean_nonneg (fun a ↦ gain_nonneg (f a)))
  rw [sq_sub_sq]
  have h₂ : gain (p.mean f) - p.mean (fun a ↦ gain (f a)) ≤ 3 * spread p f := by
    unfold spread
    linarith only [hh]
  linarith only [mul_le_mul_of_nonneg_right h₂ h₁,
    mul_le_mul_of_nonneg_left h₀ (spread_nonneg p f)]


end TruthMines.Sandglass.Antithetic
