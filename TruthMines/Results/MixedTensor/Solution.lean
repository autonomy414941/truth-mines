module

public import TruthMines.Results.MixedTensor.Statement
public import TruthMines.Results.MixedTensor.Sampling
import TruthMines.Results.MixedTensor.TwoQuartic
import Mathlib.Tactic

/-! # Logarithmic zero exclusion for the seven mixed tensor systems -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MixedTensor

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace Filter Finset

private def Excludes (k : MixedKind) (c : ℝ) : Prop :=
  ∀ {ι : Type} {L : ℝ} {m : ℝ → ι → ℝ} {x : Fin k.arity → ι → ℝ}
    {t : ι → ℝ} {f : ℂ → ℂ}, 1 ≤ L → MixedSystem k L m x t f →
    ∀ h : ℝ, 0 ≤ h → h ≤ c/L → f (-(h:ℂ)) ≠ 0

private theorem excludes (k : MixedKind) (hk : k ≠ .twoQuarticCoincident) :
    ∃ c : ℝ, 0 < c ∧ Excludes k c := by
  obtain ⟨δ,hδ,H⟩ := eventual_moment_gap k hk
  let d := min δ 1
  have hd : 0 < d := lt_min hδ zero_lt_one
  have hd₁ : d ≤ 1 := min_le_right _ _
  have hdδ : d ≤ δ := min_le_left _ _
  refine ⟨d^2/10000, by positivity, ?_⟩
  intro ι L m x t f hL hsys h hh hh' hz
  obtain ⟨base,pt,extra,rep⟩ := hsys
  have hl : 0 < L := by linarith
  let u := d/(100*L)
  have hu : 0 < u := by dsimp [u]; positivity
  have hu' : u ≤ 1 := by
    dsimp [u]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have huL : 100*u*L = d := by dsimp [u]; field_simp
  have he : 10*u*L < δ := by linarith
  have hh₁ : h ≤ d/100*u := by
    apply le_of_mul_le_mul_right _ hl
    have b := (le_div_iff₀ hl).mp hh'
    nlinarith [congrArg (fun z : ℝ => d*z) huL]
  have hdsmall : d/100 ≤ 1 := by linarith
  have hh'₁ : h ≤ 1 := hh₁.trans <| (mul_le_mul_of_nonneg_right hdsmall hu.le).trans
    (by simpa using hu')
  have hdisc := zero_estimate rep.1 hl hu hu' hh hh'₁ hz
  have hfrac : 1-d/100 ≤ u/(u+h) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg hd.le hh]
  let Y := k.targetTrace x t
  have hsum : HasSum (fun j => u*m u j*Y j) (u*(0/u-(deriv f (u:ℂ)/f u).re)) :=
    ((rep.2 u hu hu').mul_left u).congr_fun (fun _ => mul_assoc _ _ _)
  have limit_lower : -1+δ ≤ u*(0/u-(deriv f (u:ℂ)/f u).re) :=
    ge_of_tendsto hsum ((H hl hu hu' he base pt extra).mono (fun _ h => h.le))
  have hscale := mul_le_mul_of_nonneg_left hdisc hu.le
  rw [mul_sub, ← mul_div_assoc, mul_one] at hscale
  simp only [zero_div, zero_sub, mul_neg] at limit_lower
  linarith

private theorem pair (K : FactorType → MixedKind)
    (hK : ∀ r, K r ≠ .twoQuarticCoincident) :
    ∃ c : ℝ, 0 < c ∧ ∀ r, Excludes (K r) c := by
  obtain ⟨c₁,h₁,H₁⟩ := excludes _ (hK .standard)
  obtain ⟨c₂,h₂,H₂⟩ := excludes _ (hK .adjoint)
  refine ⟨min c₁ c₂, lt_min h₁ h₂, ?_⟩
  intro r ι L m x t f hL hsys h hh hhc
  have hl : 0 ≤ L := by linarith
  cases r with
  | standard =>
    exact H₁ hL hsys h hh (hhc.trans (div_le_div_of_nonneg_right (min_le_left _ _) hl))
  | adjoint =>
    exact H₂ hL hsys h hh (hhc.trans (div_le_div_of_nonneg_right (min_le_right _ _) hl))

/-- Explicit degree-15 coincident-quartic zero exclusion. -/
theorem twoQuarticCoincident : Claim.twoQuarticCoincident := prove_twoQuarticCoincident

/-- Degree-16 and degree-24 triple cubic zero exclusion. -/
theorem tripleCubic : Claim.tripleCubic := pair .tripleCubic (fun _ => by simp)

/-- Degree-20 and degree-30 triple quartic zero exclusion. -/
theorem tripleQuartic : Claim.tripleQuartic := pair .tripleQuartic (fun _ => by simp)

/-- Degree-24 and degree-36 four-input zero exclusion. -/
theorem fourMixed : Claim.fourMixed := pair .fourMixed (fun _ => by simp)

end TruthMines.Results.MixedTensor
