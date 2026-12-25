module

public import TruthMines.Results.Unlinking.Slices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Strict covariance from the common order by absolute value -/

@[expose] public noncomputable section

open scoped Classical RealInnerProductSpace ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory WithLp
namespace TruthMines.Results.Unlinking


private theorem ae_abs_ne : ∀ᵐ p ∂γ.prod γ, |p.1| ≠ |p.2| := by
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  rw [Measure.ae_prod_iff_ae_ae (by
    exact (measurableSet_eq_fun continuous_fst.abs.measurable
      continuous_snd.abs.measurable).compl)]
  refine ae_of_all _ fun s => ?_
  filter_upwards [ae_distinct γ s, ae_distinct γ (-s)] with t h₁ h₂
  exact fun he => (abs_eq_abs.mp he.symm).elim h₁ h₂

private theorem rearrange {a b c d : ℝ} (h : a < b) (h' : c < d) :
    a * d + c * b < a * c + b * d := by
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr h')]

theorem Decreases.pair {A B : ℝ → ℝ} (ha : Decreases A) (hb : Decreases B) :
    ∀ᵐ p ∂γ.prod γ, A p.1 * B p.2 + B p.1 * A p.2 < A p.1 * B p.1 + A p.2 * B p.2 := by
  obtain ⟨P, hp, hp'⟩ := ha
  obtain ⟨Q, hq, hq'⟩ := hb
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hp.and hq),
    Measure.quasiMeasurePreserving_snd.ae (hp.and hq), ae_abs_ne] with p h₁ h₂ hne
  rcases hne.lt_or_gt with h | h
  · have hh := rearrange (hp' _ _ h₁.1 h₂.1 h) (hq' _ _ h₁.2 h₂.2 h)
    linarith
  · exact rearrange (hp' _ _ h₂.1 h₁.1 h) (hq' _ _ h₂.2 h₁.2 h)

theorem strict_covariance {A B : ℝ → ℝ} (ha : Decreases A) (hb : Decreases B)
    (ia : Integrable A γ) (ib : Integrable B γ) (iab : Integrable (fun s => A s * B s) γ) :
    (∫ s, A s ∂γ) * (∫ s, B s ∂γ) < ∫ s, A s * B s ∂γ := by
  have hh := integral_strict ((ia.mul_prod ib).add (ib.mul_prod ia))
    ((iab.comp_fst γ).add (iab.comp_snd γ)) (ha.pair hb)
  simp only [Pi.add_apply, integral_add (ia.mul_prod ib) (ib.mul_prod ia),
    integral_add (iab.comp_fst γ) (iab.comp_snd γ), integral_prod_mul,
    integral_fun_fst (fun s => A s * B s), integral_fun_snd (fun s => A s * B s),
    probReal_univ, one_smul] at hh
  linarith

end TruthMines.Results.Unlinking
