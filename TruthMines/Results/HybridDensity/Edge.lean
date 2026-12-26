module

public import TruthMines.Results.HybridDensity.Spacing
public import TruthMines.Results.HybridDensity.Detect

/-! # Absorption and uniform density at the edge -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open HybridDensity Filter Finset

variable {d k : ℕ} {F : Family d} {a D ξ T σ ε A : ℝ}

private theorem absorb {C J X Y P : ℝ} (hC : 0 ≤ C) (hJ : 0 ≤ J) (hY : 0 ≤ Y)
    (hs : C * X ≤ 1/32) (hl : J/4 ≤ P)
    (hu : P^2 ≤ C * (J * (J * X + Y))) : J ≤ 32 * C * Y := by
  rcases hJ.eq_or_lt with h | h
  · rw [← h]; positivity
  have hh := (pow_le_pow_left₀ (by positivity) hl 2).trans hu
  have he := mul_le_mul_of_nonneg_left hs (sq_nonneg J)
  apply le_of_mul_le_mul_left _ h
  linarith

private theorem pay_spacing (ha : 0 < a) (ha' : a ≤ 1) (hT : 2 ≤ T) :
    1 + Real.log T * (1-σ) ≤ (1/a) * T^(a*(1-σ)) := by
  rw [Real.rpow_def_of_pos (by linarith : 0 < T),one_div,inv_mul_eq_div,le_div_iff₀ ha]
  linarith [Real.add_one_le_exp (Real.log T * (a*(1-σ)))]

theorem edge_sample (hf : F.Admissible) (hF : PrimeBound F A) (hA : 1 ≤ A)
    (p : Parameters d k a D ξ) (hc : 2*(D+a)+a ≤ (d:ℝ)+ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ, 1-ξ/20 ≤ σ → σ ≤ 1 →
      ∀ S : Finset Mark, Sample F S T σ →
        (S.card:ℝ) ≤ K * T^(((d:ℝ)+ε)*(1-σ)) := by
  obtain ⟨M,hM,hm⟩ := eventually_spacing hf hF hA p
  obtain ⟨C,hC,hg⟩ := aggregate_bound hf hF hA p.apos p.asmall p.ale p.large
  have ha := p.apos
  have hc0 : 0 < C := by linarith
  let K := 32 * C * (M * (1/a))
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  filter_upwards [hm,eventually_ready hf p,
    eventually_power_small (show 0 < a/32 by positivity) (by norm_num : (0:ℝ) < 1/32) C]
    with T hs r he
  intro σ hσ hu S h
  have hT := h.height
  have ht : 0 < T := by linarith
  have hl : 0 < Real.log T := by linarith [r.log_ge]
  have hΔ := sub_nonneg.mpr hu
  have h1 : 31/32 ≤ σ := by linarith [p.xsmall]
  have h2 := hg S T σ h r.log_ge h1 _ (by positivity :
    0 ≤ M * (1+Real.log T*(1-σ))) (hs σ hσ hu S h)
  have h3 := detect hf r h hσ
  refine (absorb hc0.le (Nat.cast_nonneg _) (by positivity) he h3 h2).trans ?_
  calc
    _ ≤ 32 * C * (T^(2*(D+a)*(1-σ)) * (M * ((1/a) * T^(a*(1-σ))))) := by
      have hp := pay_spacing (σ := σ) ha p.asmall hT
      gcongr
    _ = K * T^((2*(D+a)+a)*(1-σ)) := by
      unfold K
      rw [add_mul (2*(D+a)),Real.rpow_add ht]
      ring
    _ ≤ _ := mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (mul_le_mul_of_nonneg_right hc hΔ))
        (by positivity) (by positivity)

end TruthMines.Results.HybridDensity.LogFree
