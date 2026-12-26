module

public import TruthMines.Results.FesenkoCentralZeros.Statement
public import Mathlib.Analysis.Complex.Basic

/-!
# Vanishing from sign-minus constituents of the horizontal factors
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

private theorem sign_factor {φ : ℂ → ℂ} (ha : AnalyticAt ℂ φ (1/2))
    (he : ∀ t, φ (1 - t) = -φ t) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ ∀ᶠ s in 𝓝 (1 : ℂ), φ (s/2) = (s - 1) * g s := by
  let f : ℂ → ℂ := fun s ↦ φ (s/2)
  have hf : AnalyticAt ℂ f 1 := ha.comp (f := fun s ↦ s/2) analyticAt_id.div_const
  have hz : f 1 = 0 := by
    have h := he (1/2)
    rw [show (1 : ℂ) - 1/2 = 1/2 by ring] at h
    have hh : 2 * φ (1/2) = 0 := by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact h
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have ho : (↑(1 : ℕ) : ℕ∞) ≤ analyticOrderAt f 1 := by
    rw [Nat.cast_one, Order.one_le_iff_ne_zero, hf.analyticOrderAt_ne_zero]
    exact hz
  obtain ⟨g, hg, heq⟩ := (natCast_le_analyticOrderAt hf).mp ho
  exact ⟨g, hg, by simpa only [f, pow_one, smul_eq_mul] using heq⟩

theorem horizontal_order {K : Type*} [Field K] [NumberField K] {Z : ℂ → ℂ} {D : ℕ}
    (hp : PairedFactors K Z D) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 1 ∧
      ∀ᶠ s in 𝓝 (1 : ℂ), Z (s/2) = (s - 1)^(2*D) * R s := by
  obtain ⟨G, φ, hg, hφ, he⟩ := hp.2.2
  choose g ha heq using fun i ↦ sign_factor (hφ i).1 (hφ i).2
  let R := fun s : ℂ ↦ G (s/2) * ∏ i, (g i s)^2
  refine ⟨R, ?_, ?_⟩
  · have hga : AnalyticAt ℂ (fun s ↦ G (s/2)) 1 :=
      hg.comp (f := fun s ↦ s/2) analyticAt_id.div_const
    have hprod := Finset.analyticAt_prod (𝕜 := ℂ) (f := fun i ↦ g i ^ 2)
      univ (fun i _ ↦ (ha i).pow 2)
    simpa only [R, Pi.mul_def, Pi.pow_def, Finset.prod_apply] using hga.mul hprod
  · have ht : Tendsto (fun s : ℂ ↦ s/2) (𝓝 1) (𝓝 (1/2)) :=
      tendsto_id.div_const _
    filter_upwards [ht.eventually he, eventually_all.mpr heq] with s hs hs'
    rw [hs]
    simp only [R, hs', mul_pow, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      ← pow_mul]
    ring

end TruthMines.Results.FesenkoCentralZeros
