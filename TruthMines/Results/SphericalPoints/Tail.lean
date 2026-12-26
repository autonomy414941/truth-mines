module

public import TruthMines.Results.SphericalPoints.Ratio
public import TruthMines.Core.NumberTheory.AbcCounting.RatioCount

/-!
# Counting large residual coefficients

At height T^heightPower the estimates for fixed coefficients apply with
radius T^radiusPower. Normalizing by its square gives a uniform tail
estimate for the distribution on the coefficient triples.
-/

@[expose] public section

open Finset TruthMines.Core.NumberTheory.Campana TruthMines.Core.NumberTheory.AbcCounting Real

noncomputable section

namespace SphericalPoints

variable {s : Signature} {η : ℝ}

def degree (s : Signature) := (uniform_count s).choose

def radiusPower (s : Signature) := 2 * (degree s + 4)

def heightPower (s : Signature) := radiusPower s * s.m

lemma radiusPower_pos (s : Signature) : 0 < radiusPower s := by unfold radiusPower; omega

lemma heightPower_pos (s : Signature) : 0 < heightPower s :=
  Nat.mul_pos (radiusPower_pos s) s.mpos

def normalized (s : Signature) (T : ℝ) (f : Form) :=
  (#(stratum s (T^heightPower s) f) : ℝ) / (T^radiusPower s)^2

lemma normalized_nonneg (s : Signature) (T : ℝ) (f : Form) : 0 ≤ normalized s T f := by
  unfold normalized
  positivity

lemma normalized_sum (s : Signature) (T : ℝ) (S : Finset Form) :
    ∑ f ∈ S, normalized s T f =
      (#((s.points (T^heightPower s)).filter (fun t => label s t ∈ S)) : ℝ) /
        (T^radiusPower s)^2 := by
  simp only [normalized,stratum,← sum_div,← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter]

theorem tail (s : Signature) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ T D : ℝ, 1 ≤ T → 1 ≤ D → ∀ S : Finset Form,
      (∀ f ∈ S, D ≤ f.weight) → ∑ f ∈ S, normalized s T f ≤ C * T^η / D^gain s := by
  have hp := heightPower_pos s
  obtain ⟨C,hC,h⟩ := ratio_count (show 0 < η / heightPower s by positivity)
  refine ⟨C,hC,?_⟩
  intro T D hT hD S hS
  have ht := zero_lt_one.trans_le hT
  have hd := zero_lt_one.trans_le hD
  let U := (s.points (T^heightPower s)).filter (fun t => label s t ∈ S)
  have he : (#U : ℝ) ≤ C * (T^heightPower s)^(η/heightPower s) *
      ((T^radiusPower s)^2 / D^gain s) := by
    refine h _ _ (one_le_pow₀ hT) (by positivity) U ?_
    intro t ht'
    obtain ⟨hm,hw⟩ := mem_filter.mp ht'
    obtain ⟨hg,hh⟩ := mem_triples.mp hm
    exact ⟨hg.1,hh,radical_ratio hg (by rwa [← pow_mul]) hd (hS _ hw)⟩
  rw [← Real.rpow_natCast_mul ht.le,mul_div_cancel₀ _ (by positivity)] at he
  rw [normalized_sum,div_le_iff₀ (by positivity)]
  exact he.trans_eq (by ring)

end SphericalPoints
