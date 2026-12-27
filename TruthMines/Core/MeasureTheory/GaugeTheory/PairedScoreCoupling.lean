module

public import TruthMines.Core.MeasureTheory.GaugeTheory.PairedScoreOdds
import Mathlib.Tactic

/-!
# Response pricing under a simultaneous coupling of the two observations

Pointwise mismatch costs may depend on the sampled observations. Only
their first moments enter the finite-box criterion. No independence of
mismatches or uniform likelihood ratio for the posteriors is used.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.PairedScore

open _root_.MeasureTheory WilsonCorner MatchedAspect WilsonShapeTwo
open Filter Topology

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p q : Ω → ℝ}
  {s : ℕ} [NeZero s] {t γ e B σ : ℝ}

/-- The conditional probe mean under the enlarged coupling has its
original Wilson average by marginalization. -/
structure Average (μ : Measure Ω) (p : Ω → ℝ) (L : Fin 4 → ℕ) [∀ j, NeZero (L j)]
    (t γ : ℝ) : Prop where
  bound : ∀ x, |p x| < 1
  finite : Integrable p μ
  mean : ∫ x, p x ∂μ = γ * plaquetteMean L t

theorem cost (hp : Average μ p (short s) t γ) (hq : Average μ q (longShape s) t γ)
    (hg : 0 < γ) (D : I → Ω → ℝ)
    (hd : ∀ i, Integrable (D i) μ)
    (hm : ∀ x, |logOdds (p x) - logOdds (q x)| ≤ e + ∑ i, D i x)
    (ha : (∑ i, ∫ x, D i x ∂μ) ≤ B * σ) :
    |change s t| ≤ (e + B*σ)/γ := by
  have hj : Integrable (fun x => ∑ i, D i x) μ :=
    integrable_finsetSum _ fun i _ => hd i
  have hh (x : Ω) : |p x - q x| ≤ e + ∑ i, D i x :=
    (response (hp.bound x) (hq.bound x)).trans (hm x)
  have h1 := integral_mono (μ := μ) (hp.finite.sub hq.finite).abs
    ((integrable_const e).add hj) hh
  have h2 := (abs_integral_le_integral_abs (f := fun x => p x - q x) (μ := μ)).trans h1
  simp only [Pi.add_apply] at h2
  rw [integral_sub hp.finite hq.finite,hp.mean,hq.mean,← mul_sub,abs_mul,abs_of_pos hg,
    integral_add (integrable_const _) hj,integral_const,probReal_univ,one_smul,
    integral_finsetSum _ (fun i _ => hd i)] at h2
  rw [le_div_iff₀ hg,mul_comm]
  exact h2.trans (add_le_add_right ha _)

omit [IsProbabilityMeasure μ] in
theorem weighted {w b : I → ℝ} (D : I → Ω → ℝ) (hb : ∑ i, w i * b i ≤ B)
    (hw : ∀ i, 0 ≤ w i) (hσ : 0 ≤ σ)
    (h : ∀ i, (∫ x, D i x ∂μ) ≤ b i * σ) :
    (∑ i, ∫ x, w i * D i x ∂μ) ≤ B * σ := by
  simp_rw [integral_const_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb hσ)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h i) (hw i)

/-- A root mark can be chosen separately at each parameter. -/
structure Bill (I : Type*) [Fintype I] (μ : Measure Ω) (s : ℕ) [NeZero s]
    (t γ e B σ : ℝ) where
  p : Ω → ℝ
  q : Ω → ℝ
  shortLaw : Average μ p (short s) t γ
  longLaw : Average μ q (longShape s) t γ
  D : I → Ω → ℝ
  finite : ∀ i, Integrable (D i) μ
  compare : ∀ x, |logOdds (p x) - logOdds (q x)| ≤ e + ∑ i, D i x
  avg : (∑ i, ∫ x, D i x ∂μ) ≤ B * σ

theorem from_bills (ν : ℝ → Measure Ω) [∀ x, IsProbabilityMeasure (ν x)]
    {b H : ℝ} (hg : 0 < γ) (ha : 0 ≤ e + B*σ)
    (h : ∀ t ∈ Set.Ico 0 H, Nonempty (Bill I (ν t) s t γ e B σ))
    (he : 2304 * (s:ℝ)^4 * ((e+B*σ)/γ) * H ≤ 0.00492)
    (hb : 0 ≤ b) (hh : b ≤ H) : Test 2 b s := by
  apply window hb hh _ (div_nonneg ha hg.le) he
  intro t ht
  obtain ⟨M⟩ := h t ht
  exact cost M.shortLaw M.longLaw hg M.D M.finite M.compare M.avg

end TruthMines.Core.MeasureTheory.GaugeTheory.PairedScore
