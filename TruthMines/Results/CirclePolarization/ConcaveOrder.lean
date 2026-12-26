module

public import TruthMines.Results.CirclePolarization.Integrability

/-!
# Sharp comparison of all integrable concave averages

The single-pole law is an upper bound in concave order. A balanced
configuration realizes that law, and equality for any strictly concave
test already forces balance.
-/

@[expose] public section

open Filter MeasureTheory Set Real Finset

noncomputable section

namespace TruthMines.CirclePolarization

variable {n : ℕ} [NeZero n] {a w : Fin n → ℝ} {φ : ℝ → ℝ}

theorem Cyclic.concave_order (ha : Cyclic a) (hw : ∀ i, 0 < w i)
    (hφ : ConcaveOn ℝ (Ioi 0) φ)
    (hi : IntervalIntegrable (fun y => φ (mass w ^ 2 / sin y ^ 2)) volume 0 π) :
    (∫ y in a 0..a 0 + π, φ (potential w a y)) ≤ ∫ y in (0 : ℝ)..π, φ (mass w ^ 2 / sin y ^ 2) := by
  obtain ⟨hl, el⟩ := ha.transport hw (ha.integrable hw hφ hi)
  obtain ⟨hr, er⟩ := model_change (mass_pos hw) φ
  rw [el, er]
  exact integral_mono hl (hr.mp hi) fun t => (ha.fiber hw t).concave hw ha.separated hφ

theorem Cyclic.balanced_eq (ha : Cyclic a) (hw : ∀ i, 0 < w i) (hb : Balanced w a)
    (hφ : ConcaveOn ℝ (Ioi 0) φ)
    (hi : IntervalIntegrable (fun y => φ (mass w ^ 2 / sin y ^ 2)) volume 0 π) :
    (∫ y in a 0..a 0 + π, φ (potential w a y)) = ∫ y in (0 : ℝ)..π, φ (mass w ^ 2 / sin y ^ 2) := by
  rw [(ha.transport hw (ha.integrable hw hφ hi)).2, (model_change (mass_pos hw) φ).2]
  congr 1
  funext t
  have H := ha.fiber hw t
  unfold model
  rw [← H.density hw, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [branch]
  rw [hb.potential_eq ha.separated (H.regular i), H.level, ← mul_div_assoc, mul_one]

theorem Cyclic.eq_iff_balanced (ha : Cyclic a) (hw : ∀ i, 0 < w i)
    (hφ : StrictConcaveOn ℝ (Ioi 0) φ)
    (hi : IntervalIntegrable (fun y => φ (mass w ^ 2 / sin y ^ 2)) volume 0 π) :
    (∫ y in a 0..a 0 + π, φ (potential w a y)) =
      (∫ y in (0 : ℝ)..π, φ (mass w ^ 2 / sin y ^ 2)) ↔ Balanced w a := by
  refine ⟨fun he => ?_, fun hb => ha.balanced_eq hw hb hφ.concaveOn hi⟩
  obtain ⟨hl, el⟩ := ha.transport hw (ha.integrable hw hφ.concaveOn hi)
  obtain ⟨hr, er⟩ := model_change (mass_pos hw) φ
  rw [el, er] at he
  by_contra hb
  have hs (t : ℝ) := (ha.fiber hw t).strict hw ha.separated hb hφ
  obtain ⟨t, ht⟩ := ((integral_eq_iff_of_ae_le hl (hr.mp hi)
    (Eventually.of_forall fun t => (hs t).le)).mp he).exists
  exact (hs t).ne ht

end TruthMines.CirclePolarization
