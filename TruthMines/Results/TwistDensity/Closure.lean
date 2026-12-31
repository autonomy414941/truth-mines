module

public import TruthMines.Results.TwistDensity.Tests

/-! # Reflection at the counting abscissa

The same sample gives the ordinary first moment and the detector. The
gain on reflection pays for the two short sums, each bounded by the
square of its length.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDensity

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (smoothingConstant smoothingConstant_nonneg)

open HybridDensity Finset

variable {d k : ℕ} {σ p ε T A R : ℝ} {F : Family d} {S : Finset Mark}
variable {P : Plan d σ p ε}

theorem BandControl.reflected (h : BandControl P F S T k) (hs : Sample F S T σ)
    (hf : F.Admissible) (hg : hasGrowth F A) (hA : 1 ≤ A)
    (hr : reflects F R σ) (hR : 1 ≤ R) (hk : 3 * d + 5 ≤ k)
    (ht' : smoothingConstant k σ * R * T ^ (-(5 * P.z)) ≤ 1 / 2) :
    momentBound F S σ (2 * ((1 + weightTwo F.a) * (T ^ P.z) ^ 2 * S.card)) := by
  have ht : 1 ≤ T := by linarith [hs.height]
  have hw := weightTwo_nonneg F.a
  have hh := smoothingConstant_nonneg k P.lower
  have hu : σ ≤ 7 / 8 := by linarith [P.upper]
  refine momentBound.halve (by positivity) (hs.initial hg hA P.lower hu) ?_
  intro M hM hm v
  have hv : 1 ≤ 1 + |v| := by simp
  let Y := (T * (1 + |v|)) ^ P.D
  have hy : 1 ≤ Y := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le ht hv)
    (by linarith [P.large])
  refine (hs.ordinary hf hg hA hr hR hm P.lower le_rfl hu hk v hy).trans ?_
  rw [add_mul]
  refine add_le_add (h.2 v) ?_
  have he := (mul_le_mul_of_nonneg_left (P.contract ht hv)
    (by positivity : 0 ≤ smoothingConstant k σ * R)).trans ht'
  calc
    _ = smoothingConstant k σ * R *
        (Y ^ (1 - 2 * σ) * (T * (1 + |v|)) ^ reflectPower d σ) *
        (M * (1 + |v|) ^ (2 * d)) := by ring
    _ ≤ 1 / 2 * (M * (1 + |v|) ^ (2 * d)) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by ring

def errorFactor (F : Family d) (k : ℕ) (σ R : ℝ) :=
  smoothingConstant k σ * R * 2 * (1 + weightTwo F.a) * weightTwo F.b

theorem BandControl.empty (h : BandControl P F S T k) (hs : Sample F S T σ)
    (hf : F.Admissible) (hg : hasGrowth F A) (hA : 1 ≤ A)
    (hr : reflects F R σ) (hR : 1 ≤ R) (hk : 3 * d + 5 ≤ k)
    (ht' : smoothingConstant k σ * R * T ^ (-(5 * P.z)) ≤ 1 / 2)
    (hy : 2 * (k : ℝ) ≤ T ^ P.D)
    (he : errorFactor F k σ R * T ^ (-P.z) ≤ 1 / 8) : (S.card : ℝ) ≤ 0 := by
  have ht : 1 ≤ T := by linarith [hs.height]
  have ht0 : 0 < T := by linarith
  obtain ⟨hz,hzy,_⟩ := P.lengths ht
  have hm := h.reflected hs hf hg hA hr hR hk ht'
  have hd := hs.detect hf hg hA hr hR hm P.lower le_rfl (by linarith [P.upper]) le_rfl
    hk hz hzy hy
  have hp := P.contract ht (le_refl (1:ℝ))
  rw [mul_one] at hp
  have hu : 0 ≤ errorFactor F k σ R := by
    have := weightTwo_nonneg F.a
    have := weightTwo_nonneg F.b
    have := smoothingConstant_nonneg k P.lower
    unfold errorFactor
    positivity
  have hpow : T ^ (-(5 * P.z)) * (T ^ P.z) ^ 2 * (T ^ P.z) ^ 2 = T ^ (-P.z) := by
    rw [sq, ← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
    congr 1
    ring
  have hbound : (S.card : ℝ) / 2 ≤ 1 / 8 * S.card + 1 / 8 * S.card := by
    refine hd.trans (add_le_add h.1 ?_)
    rw [show 1 - σ - σ = 1 - 2 * σ by ring]
    calc
      _ = errorFactor F k σ R *
          ((T ^ P.D) ^ (1 - 2 * σ) * T ^ reflectPower d σ) *
          (T ^ P.z) ^ 2 * (T ^ P.z) ^ 2 * S.card := by unfold errorFactor; ring
      _ ≤ errorFactor F k σ R * T ^ (-(5 * P.z)) *
          (T ^ P.z) ^ 2 * (T ^ P.z) ^ 2 * S.card := by gcongr
      _ = errorFactor F k σ R * T ^ (-P.z) * S.card := by rw [← hpow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)
  linarith

end TruthMines.Results.TwistDensity
