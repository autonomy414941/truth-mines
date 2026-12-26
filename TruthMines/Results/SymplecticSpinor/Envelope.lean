module

public import TruthMines.Results.SymplecticSpinor.Statement
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-! # Sharp symplectic cubic envelope and local penalty inequality -/

noncomputable section

namespace TruthMines.Results.SymplecticSpinor

open SymmetricTensor

public lemma exterior_lower_two {s₁ s₂ : ℝ}
    (hs₁ : |s₁| ≤ 2) (hs₂ : |s₂| ≤ 2) :
    0 ≤ (1 + s₁ * s₂) + 3 := by
  obtain ⟨h1l, h1u⟩ := abs_le.mp hs₁
  obtain ⟨h2l, h2u⟩ := abs_le.mp hs₂
  have h1 : 0 ≤ (2 + s₁) * (2 + s₂) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (2 - s₁) * (2 - s₂) := mul_nonneg (by linarith) (by linarith)
  linarith

public lemma symplectic_cubic_two {s₁ s₂ : ℝ}
    (hs₁ : |s₁| ≤ 2) (hs₂ : |s₂| ≤ 2) :
    (3 / 2 - (1 + s₁ * s₂)) * (s₁ + s₂) ^ 2 ≤ (3 / 2) * (9 / 4) := by
  obtain ⟨h1l, h1u⟩ := abs_le.mp hs₁
  obtain ⟨h2l, h2u⟩ := abs_le.mp hs₂
  rcases le_or_gt 0 (s₁ + s₂) with hx | hx
  · have hb : 0 ≤ (2 - s₁) * (2 - s₂) := mul_nonneg (by linarith) (by linarith)
    have h1 : 0 ≤ (s₁ + s₂) ^ 2 * ((2 - s₁) * (2 - s₂)) :=
      mul_nonneg (sq_nonneg _) hb
    have h2 : 0 ≤ (2 * (s₁ + s₂) - 3) ^ 2 * (4 * (s₁ + s₂) + 3) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith [show 27 - 8 * ((3 / 2 - (1 + s₁ * s₂)) * (s₁ + s₂) ^ 2) =
        8 * ((s₁ + s₂) ^ 2 * ((2 - s₁) * (2 - s₂))) +
        (2 * (s₁ + s₂) - 3) ^ 2 * (4 * (s₁ + s₂) + 3) by ring]
  · have hb : 0 ≤ (2 + s₁) * (2 + s₂) := mul_nonneg (by linarith) (by linarith)
    have h1 : 0 ≤ (s₁ + s₂) ^ 2 * ((2 + s₁) * (2 + s₂)) :=
      mul_nonneg (sq_nonneg _) hb
    have h2 : 0 ≤ (2 * (s₁ + s₂) + 3) ^ 2 * (3 - 4 * (s₁ + s₂)) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith [show 27 - 8 * ((3 / 2 - (1 + s₁ * s₂)) * (s₁ + s₂) ^ 2) =
        8 * ((s₁ + s₂) ^ 2 * ((2 + s₁) * (2 + s₂))) +
        (2 * (s₁ + s₂) + 3) ^ 2 * (3 - 4 * (s₁ + s₂)) by ring]

private lemma spinor_penalty_two {p q z w v : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hv : 0 ≤ v)
    (hz : z ^ 2 ≤ p * q) (hr : (3 / 2 - w) * q ≤ 27 / 8) (ha : 0 ≤ w + 3) :
    0 ≤ 262144 * (p + q + 2 * z) + v * p * w - (3 / 2) * v * (p - 9 / 4) +
        (81 / 262144) * (v ^ 2 * p) := by
  let d := p + q + 2 * z
  have hd : 0 ≤ d := by
    unfold d
    by_contra! h
    have hn := mul_neg_of_neg_of_pos h (show 0 < p + q - 2 * z by linarith)
    nlinarith only [hn, hz, sq_nonneg (p - q)]
  by_cases h : (3 / 2 - w) * p ≤ 27 / 8
  · have he := mul_le_mul_of_nonneg_left h hv
    have hn : 0 ≤ (81 / 262144) * (v ^ 2 * p) := by positivity
    have hlin : 0 ≤ v * p * w - (3 / 2) * v * (p - 9 / 4) := by
      linarith [show v * (27 / 8) - v * ((3 / 2 - w) * p) =
        v * p * w - (3 / 2) * v * (p - 9 / 4) by ring]
    unfold d at hd
    linarith
  push Not at h
  have hCw_pos : 0 < 3 / 2 - w := by
    by_contra! h'
    linarith [mul_nonpos_of_nonpos_of_nonneg h' hp]
  have hpq : q < p := by
    by_contra! h'
    linarith [mul_le_mul_of_nonneg_left h' hCw_pos.le]
  have hb : (3 / 2 - w) * p - 27 / 8 ≤ 9 * (p - q) := by
    have h1 : (3 / 2 - w) * p - 27 / 8 ≤ (3 / 2 - w) * (p - q) := by linarith
    have h2 : (3 / 2 - w) * (p - q) ≤ 9 * (p - q) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have he : (p - q) ^ 2 ≤ 4 * p * d := by
    have h' := mul_nonneg (show 0 ≤ p - q by linarith) hd
    unfold d at *
    nlinarith only [h', hz, sq_nonneg (p + q + 2 * z)]
  have ht : 9 * v * (p - q) ≤ 262144 * d + (81 / 262144) * (v ^ 2 * p) := by
    have hsq : (9 * v * (p - q)) ^ 2 ≤ (262144 * d + (81 / 262144) * (v ^ 2 * p)) ^ 2 := by
      have hdiff : (262144 * d + (81 / 262144) * (v ^ 2 * p)) ^ 2 - (9 * v * (p - q)) ^ 2 =
          (262144 * d - (81 / 262144) * (v ^ 2 * p)) ^ 2 +
          81 * v ^ 2 * (4 * p * d - (p - q) ^ 2) := by ring
      have hrem : 0 ≤ 81 * v ^ 2 * (4 * p * d - (p - q) ^ 2) :=
        mul_nonneg (by positivity) (by linarith)
      linarith [sq_nonneg (262144 * d - (81 / 262144) * (v ^ 2 * p))]
    have hrhs : 0 ≤ 262144 * d + (81 / 262144) * (v ^ 2 * p) := by positivity
    nlinarith
  have hv_hb := mul_le_mul_of_nonneg_left hb hv
  unfold d at ht
  linarith [show v * ((3 / 2 - w) * p - 27 / 8) =
      (3 / 2) * v * (p - 9 / 4) - v * p * w by ring,
    show v * (9 * (p - q)) = 9 * v * (p - q) by ring]

/-- Pointwise nonnegativity scaled by 8 so all character weights are integers. -/
public lemma local_spinor_six {ι : Type} {m : ℕ} {a s₁ s₂ z : ι → ℝ}
    (hs : ∀ j, |s₁ j| ≤ 2 ∧ |s₂ j| ≤ 2)
    (hz : ∀ j, z j ^ 2 ≤ P m a j * spinorSq s₁ s₂ j) (j : ι) :
    0 ≤ 2097152 * (P m a j + spinorSq s₁ s₂ j + 2 * z j) +
        8 * (a j ^ 6 * P m a j * exterior s₁ s₂ j) -
        3 * (4 * (a j ^ 6 * P m a j) - 9 * a j ^ 6) +
        (81 / 32768) * (a j ^ 12 * P m a j) := by
  have hp : 0 ≤ P m a j := by unfold P; positivity
  have hq : 0 ≤ spinorSq s₁ s₂ j := by unfold spinorSq; positivity
  have hv : 0 ≤ a j ^ 6 := by positivity
  have hr : (3 / 2 - exterior s₁ s₂ j) * spinorSq s₁ s₂ j ≤ 27 / 8 := by
    unfold exterior spinorSq
    linarith [symplectic_cubic_two (hs j).1 (hs j).2]
  have ha : 0 ≤ exterior s₁ s₂ j + 3 := by
    unfold exterior
    exact exterior_lower_two (hs j).1 (hs j).2
  have hpen := spinor_penalty_two hp hq hv (hz j) hr ha
  have hv2 : (a j ^ 6) ^ 2 = a j ^ 12 := by ring
  rw [hv2] at hpen
  linarith

end TruthMines.Results.SymplecticSpinor
