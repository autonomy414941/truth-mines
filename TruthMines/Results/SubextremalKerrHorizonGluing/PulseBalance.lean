module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseOperations

/-!
# Transport moments and resonance boundary terms
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {κ μ d e : ℝ} {n m : ℕ} {o z : Vec4}
    {F G : Family} {f g u v : Vec4 → ℝ}

lemma boost_time (κ t : ℝ) (h : z 0 = 0) :
    HasDerivAt (fun r => boost κ r z) (basisVec4 1) t := by
  have he : (fun r => boost κ r z) = fun r => z + r • basisVec4 1 := by
    ext r i
    fin_cases i <;> simp [boost_apply,h,basisVec4_apply]
  rw [he]
  simpa using (((hasDerivAt_id t).smul_const (basisVec4 1)).const_add z)

lemma variation_time (h : Regular κ z (n+1) F) (h₀ : z 0 = 0) {t : ℝ} (ht : t ∈ spanT) :
    HasDerivAt (fun r => variation F (boost κ r z)) (variation (pd 1 F) (boost κ t z)) t := by
  have hd : DifferentiableAt ℝ (variation F) (boost κ t z) :=
    (variation_smooth (h t ht)).differentiableAt (by simp)
  rw [variation_pd 1 ((h t ht).of_le (by norm_cast; omega))]
  exact hd.hasFDerivAt.comp_hasDerivAt t (boost_time κ t h₀)

lemma trace_time (d : ℝ) (h : Regular κ z (n+1) F) (h₀ : z 0 = 0) {t : ℝ} (ht : t ∈ spanT) :
    HasDerivAt (trace κ d F z) (trace κ d (pd 1 F) z t - d * trace κ d F z t) t := by
  have he : HasDerivAt (fun s => Real.exp (-d*s)) (Real.exp (-d*t) * -d) t :=
    ((hasDerivAt_id' t).const_mul (-d)).exp.congr_deriv (by simp)
  exact (he.mul (variation_time h h₀ ht)).congr_deriv (by unfold trace; ring)

/-- A single integration by parts treats both resonant and nonresonant transport. -/
theorem balance (d : ℝ) (h : Regular κ z (n+1) F) (h₀ : z 0 = 0) :
    moment κ d (pd 1 F) z - d * moment κ d F z =
      trace κ d F z (1/4) - trace κ d F z (-(1/4)) := by
  have hg : Regular κ z n (pd 1 F) := fun t ht => pd_smooth 1 (by simpa using h t ht)
  have h₁ := trace_integrable d hg
  have h₂ := (trace_integrable d h).const_mul d
  rw [moment,moment,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub h₁ h₂]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => trace_time d h h₀ ht) (h₁.sub h₂)

/-- At resonance there is no bulk term. -/
theorem terminal (h : Regular κ z (n+1) F) (h₀ : z 0 = 0) :
    variation F (boost κ (1/4) z) =
      variation F (boost κ (-(1/4)) z) + moment κ 0 (pd 1 F) z := by
  have he := balance 0 h h₀
  simp only [trace,zero_mul,neg_zero,Real.exp_zero,one_mul,sub_zero] at he
  linarith

/-- On an interior channel only the algebraic divisor survives. -/
theorem bulk (d : ℝ) (h : Regular κ z (n+1) F) (h₀ : z 0 = 0)
    (hl : variation F (boost κ (-(1/4)) z) = 0)
    (hr : variation F (boost κ (1/4) z) = 0) :
    moment κ d (pd 1 F) z = d * moment κ d F z := by
  have he := balance d h h₀
  simp only [trace,hl,hr,mul_zero,sub_zero] at he
  exact sub_eq_zero.mp he


end TruthMines.SubextremalKerrHorizonGluing.Pulse
