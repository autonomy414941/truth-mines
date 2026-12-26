module

public import TruthMines.Results.HybridDensity.Density

/-! # Counting the zeros of the completion and removing the height threshold -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open Finset Filter
open scoped Classical

variable {d : ℕ} {F : Family d}

/-- Transfer an eventual sample estimate with bounded nonnegative exponents
to analytic orders of the completions at all heights. -/
theorem count_by_samples (hf : F.Admissible) {σ₀ K D : ℝ} (h₀ : 3 / 4 < σ₀)
    (hK : 0 < K) (E : ℝ → ℝ)
    (hE : ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ 1 → 0 ≤ E σ ∧ E σ ≤ D)
    (hsampleBound : ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ 1 →
      ∀ S : Finset Mark, Sample F S T σ → (S.card:ℝ) ≤ K * T^(E σ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ T σ : ℝ, 2 ≤ T → σ₀ ≤ σ → σ ≤ 1 →
      ∀ Z : Finset (Twist × ℂ), (∀ p ∈ Z, p.1 ∈ F.twists ∧
        (p.1.q : ℝ) * (1 + |p.2.im|) ≤ T ∧ σ ≤ p.2.re ∧ p.2.re ≤ 1) →
        (∑ p ∈ Z, (analyticOrderNatAt (F.Λ p.1) p.2 : ℝ)) ≤ C * T^(E σ) := by
  obtain ⟨T₀, ht⟩ := eventually_atTop.mp hsampleBound
  let H := max 2 T₀
  have hh : 1 ≤ H := le_max_of_le_left (by norm_num)
  refine ⟨K * H ^ D, by positivity, ?_⟩
  intro T σ hT hσ hσ' Z hZ
  let U := max H T
  have hu : 2 ≤ U := hT.trans (le_max_right _ _)
  let S := Z.biUnion (copies F)
  have hs (m : Mark) (hm : m ∈ S) :
      m.1 ∈ F.twists ∧ (m.1.q : ℝ) * (1 + |ordinate m|) ≤ U ∧
        (σ ≤ abscissa m ∧ abscissa m ≤ 1) ∧
        m.2.2 < analyticOrderNatAt (F.L m.1) m.2.1 := by
    obtain ⟨p, hp, hc⟩ := mem_biUnion.mp hm
    obtain ⟨rfl, hi⟩ := (mem_copies F p m).mp hc
    obtain ⟨hx, hb, h1, h2⟩ := hZ _ hp
    exact ⟨hx, hb.trans (le_max_right _ _), ⟨h1, h2⟩, by
      rw [hf.multiplicity hx (by linarith : 1 / 2 < m.2.1.re)]
      exact hi⟩
  have hsample : Sample F S U σ :=
    ⟨hu, fun m hm => (hs m hm).1, fun m hm => (hs m hm).2.1,
      fun m hm => (hs m hm).2.2.1, fun m hm => (hs m hm).2.2.2⟩
  rw [count_copies]
  refine (ht U ((le_max_right _ _ : T₀ ≤ H).trans (le_max_left _ _)) σ hσ hσ' S hsample).trans ?_
  have hub : U ≤ H * T := max_le (le_mul_of_one_le_right (by positivity) (by linarith))
    (le_mul_of_one_le_left (by positivity) hh)
  obtain ⟨hp,hpu⟩ := hE σ hσ hσ'
  rw [mul_assoc K]
  apply mul_le_mul_of_nonneg_left _ hK.le
  refine (Real.rpow_le_rpow (by positivity) hub hp).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hh hpu) (by positivity)

end TruthMines.Results.HybridDensity
