module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.DiagonalCone.Sector

/-!
# A single momentum component with a residual energy bound
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.DiagonalCone

private theorem separation_algebra {B A u : ℝ}
    (hB : 0 ≤ B) (hB' : B ≤ 1 / 16) (hu : 0 ≤ u)
    (hc : (1 - B) * u ≤ B)
    (hs : A * (1 - (1 - B) * u)^2 ≤ B - (1 - B)^2 * u * (1 - u)) :
    A + (1 - 5 * B) * u ≤ B := by
  have h1 : 0 ≤ 1 - B := by linarith
  have ha : (1 - B)^2 * u ≤ B := by
    rw [sq, mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg h1 hu) (by linarith)).trans hc
  have hb : 1 - 5 * B ≤ (1 - B) * (1 - 3 * B - (1 - B)^2 * u) := by
    calc
      1 - 5 * B ≤ (1 - B) * (1 - 4 * B) := by nlinarith [sq_nonneg B]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h1
  let D := 1 - (1 - B) * u
  have hD : 0 < D := by dsimp [D]; linarith
  have hd : D ≤ 1 := sub_le_self _ (mul_nonneg h1 hu)
  have hp : 0 ≤ (1 - 5 * B) * u := mul_nonneg (by linarith) hu
  have hge : (1 - 5 * B) * u ≤ (B - A) * D^2 := by
    calc
      _ ≤ (1 - B) * (1 - 3 * B - (1 - B)^2 * u) * u :=
        mul_le_mul_of_nonneg_right hb hu
      _ = B * D^2 - (B - (1 - B)^2 * u * (1 - u)) := by dsimp [D]; ring
      _ ≤ _ := by rw [sub_mul]; exact sub_le_sub_left hs _
  have hba := nonneg_of_mul_nonneg_left (hp.trans hge) (pow_pos hD 2)
  linarith [hge.trans (mul_le_of_le_one_right hba (by nlinarith : D^2 ≤ 1))]

private theorem normalize_cone {r u : ℝ} (hr : 0 ≤ r)
    (hc : 2 * (r - r * (1 - 2*u)) ≤ (1 - r)^2) :
    (1 - halfEnergy r ^ 2) * u ≤ halfEnergy r ^ 2 := by
  unfold halfEnergy
  have hp : 0 < 1 + r := by positivity
  field_simp
  linarith

private theorem normalize_sector {r u d : ℝ} (hr : 0 ≤ r)
    (hs : d^2 * (1 + r^2 + 2 * (r * (1 - 2*u)))^2 ≤
      2 * ((1 - r^2)^2 - 4 * (r^2 - (r * (1 - 2*u))^2))) :
    d^2 / 2 * (1 - (1 - halfEnergy r ^ 2) * u)^2 ≤
      halfEnergy r ^ 2 - (1 - halfEnergy r ^ 2)^2 * u * (1-u) := by
  have he : 1 - halfEnergy r ^ 2 = 4*r / (1+r)^2 := by
    unfold halfEnergy
    field_simp
    ring
  rw [he, halfEnergy]
  field_simp
  linarith

/-- One application of the shortened-interval bound. The angular variable u
is sin²(k/2); the diagonal energy contributes on the same quadratic scale. -/
theorem PolynomialTest.split {q r u : ℝ} {z : ℂ} (h : PolynomialTest z q)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : r ≤ 1) (hz : ‖z‖ = r)
    (hu : 0 ≤ u) (hx : z.re = r * (1 - 2*u)) (hb : halfEnergy r ≤ 1 / 4) :
    halfEnergy q ^ 2 / 2 + (1 - 5 * halfEnergy r ^ 2) * u ≤ halfEnergy r ^ 2 := by
  have hzr := hz.trans_le hr
  have hs := h.sector hq hq' hzr
  have hc := (h.mono hq').cone hzr
  rw [hz, hx] at hs hc
  have h0 : 0 ≤ r := hz ▸ norm_nonneg z
  exact separation_algebra (sq_nonneg _) (by nlinarith [halfEnergy_nonneg h0 hr]) hu
    (normalize_cone h0 hc) (normalize_sector h0 hs)

private theorem double_lower {b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) :
    (1 - 5 * b^2) * c^2 ≤ (2*c / (1+c^2))^2 / 4 := by
  have hc2 : c^2 ≤ b^2 := pow_le_pow_left₀ hc hcb _
  calc
    _ ≤ (1 - 2 * c^2) * c^2 :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg c]) (sq_nonneg _)
    _ ≤ _ := by
      field_simp
      nlinarith only [show 0 ≤ c^6 by positivity, show 0 ≤ c^8 by positivity]

/-- Combining the two quantizations replaces the diagonal energy by an ordinary
energy at the same spectator momenta. -/
theorem two_planes {b c a u : ℝ} (hb : b ≤ 1 / 8) (hc : 0 ≤ c)
    (hcb : c ≤ b) (hu : 0 ≤ u)
    (hf : a^2 / 2 + (1 - 5 * b^2) * u ≤ b^2)
    (hr : a ≤ 1 / 4 → (2*c / (1+c^2))^2 / 2 ≤ a^2) :
    (1 - 5 * b^2) * (u + c^2) ≤ b^2 := by
  have hb' : b^2 ≤ 1 / 64 := by nlinarith [hc.trans hcb]
  have hw : 0 ≤ 1 - 5 * b^2 := by linarith
  have ha : a ≤ 1 / 4 := by nlinarith [mul_nonneg hw hu]
  rw [mul_add]
  linarith [hr ha, double_lower hc hcb]

end TruthMines.YangMills4DPlaquetteCorrelationLength.DiagonalCone
