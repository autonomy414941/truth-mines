module

public import TruthMines.Results.CuspidalDensity.ShiftMean

/-! # Absorb both Gram errors against the same sample mass -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open Finset Complex
open scoped ComplexConjugate

variable {ι : Type} {B : Family ι} {T p e X Y δ H σ A Z R : ℝ} {M k : ℕ}
  {S : Finset (ι × ℂ)}

private theorem algebra_term {R D C F Q E Z : ℝ} (hr : 0 ≤ R)
    (hq : Q^2 ≤ F * (C * (R * (R * E + D))))
    (he : F * C * E ≤ 1 / 16) (hd : F * C * D ≤ Z / 16) :
    Q^2 ≤ R^2 / 16 + R * Z / 16 := by
  linarith only [hq, mul_le_mul_of_nonneg_right he (sq_nonneg R),
    mul_le_mul_of_nonneg_right hd hr]

theorem density_criterion (h : B.Valid T p e δ H M) (hT : 1 ≤ T) (he : 0 ≤ e) (hA : e ≤ A)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hk : M + 3 ≤ k) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (hσ : 2 * δ ≤ 2 * σ - 1 - δ) (hs : Box S H σ)
    (hR : 2 ≤ R) (hc : e/2 + 3*δ ≤ δ*R) (hf : B.Reflects T e δ R H M)
    (hL : Y = X * rootLength T e δ)
    (hXk : 4 * (k:ℝ) ≤ X) (hZ : 0 ≤ Z)
    (herr : T ^ δ * err X T p δ σ k ≤ 1 / 16)
    (hmain : T ^ δ * mainTerm Y T A δ σ M k ≤ Z / 16)
    (hie : shiftCost Y T e δ σ k * invEnergy Y T δ k * invError T p δ k ≤ 1 / 16)
    (him : shiftCost Y T e δ σ k * invEnergy Y T δ k * invMain Y T A δ M k ≤ Z / 16) :
    massSum B S ≤ Z := by
  have hr := massSum_nonneg B S
  have h1 := detector_mean h hT he hA hδ hδ' hk hX hXY hσ hs
  have h2 := shifted_mean h hT he hA hδ hδ' hk hX hXY (by linarith) hs hR hc hf
  rw [← hL] at h2
  have h3 := algebra_term (F := 1) (C := T^δ) hr
    (show detectMean B S X Y k ^ 2 ≤ 1 * (T ^ δ * (massSum B S *
      (massSum B S * err X T p δ σ k + mainTerm Y T A δ σ M k))) by simpa using h1)
    (by simpa using herr) (by simpa using hmain)
  have h4 := algebra_term hr (show shiftedMean B S X Y k ^ 2 ≤ shiftCost Y T e δ σ k *
    (invEnergy Y T δ k * (massSum B S *
      (massSum B S * invError T p δ k + invMain Y T A δ M k))) from h2) hie him
  have hh := separate_means B S hX hXk Y
  obtain h0 | h0 := hr.eq_or_lt
  · exact h0.ge.trans hZ
  apply le_of_mul_le_mul_left _ h0
  linarith only [hh,h3,h4]

end TruthMines.Results.CuspidalDensity
