module

public import TruthMines.Results.AbcDensity.TiltBound

/-!
# Interpolation for the product constraint

There are two bounds for the product of the addends. Interpolating
them allows us to retain just a small negative power of each excess
after dividing by the modulus.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory ABC.Effective

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {a b c d X H x u σ α β J D : ℝ} {t : RawTriple}

lemma estimate_eq (D J : ℝ) (hx : 0 < X) (hl : 1 < log X) :
    estimate D J X = X^(D + tilt J (log X)) := by
  rw [estimate,rpow_add hx,rpow_def_of_pos hx (tilt J (log X))]
  have hh := zero_lt_one.trans hl
  rw [tilt,mul_div_cancel₀ _ hh.ne']

lemma interpolate (hx : 0 < x) (hH : 0 < H) (hu : 0 ≤ u) (hs : 0 ≤ σ) (hs' : σ ≤ 1)
    (h₁ : x ≤ H^α * u) (h₂ : x ≤ H^β) :
    x ≤ H^(α + (β-α)*σ) * u^(1-σ) := by
  calc
    x = x^σ * x^(1-σ) := by rw [← rpow_add hx,add_sub_cancel, rpow_one]
    _ ≤ (H^β)^σ * (H^α*u)^(1-σ) :=
      mul_le_mul (rpow_le_rpow hx.le h₂ hs) (rpow_le_rpow hx.le h₁ (sub_nonneg.mpr hs'))
        (by positivity) (by positivity)
    _ = _ := by
      rw [mul_rpow (by positivity : 0 ≤ H^α) hu,← mul_assoc,← rpow_mul hH.le,← rpow_mul hH.le,
        ← rpow_add hH]
      ring_nf

lemma area_product (ht : Admissible t) (h : (rad t:ℝ) ≤ (t.2.2:ℝ)^d) :
    area t ≤ (t.2.2:ℝ)^(d-1) * (volume (repeats t):ℝ) := by
  have hp : (0:ℝ) < t.2.2 := Nat.cast_pos.mpr (sum_pos ht)
  rw [rpow_sub hp,rpow_one,div_mul_eq_mul_div,le_div_iff₀ hp,area_volume ht,mul_comm]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

lemma area_product_tilt (hd : 1 ≤ d) (hd' : d ≤ 3) (ha : 0 < a) (hx : 0 < X)
    (hl : 1 < log X) (hs : tilt a (log X) ≤ 1) (ht : t ∈ box d X) :
    area t ≤ budget (d-1) ((3-d)*a) a a a X (repeats t) := by
  obtain ⟨⟨ht,hu⟩,htX⟩ := ht
  have hs₀ := tilt_pos ha hl
  have hp : (0:ℝ) < t.2.2 := by exact_mod_cast sum_pos ht
  have he := area_product ht hu.le
  have hh := area_le ht (le_refl (t.2.2:ℝ))
  rw [← rpow_two] at hh
  have hb : 0 < area t := mul_pos (Nat.cast_pos.mpr ht.1) (Nat.cast_pos.mpr ht.2.1)
  have h := interpolate hb hp (Nat.cast_nonneg _) hs₀.le hs he hh
  have hpos : 0 ≤ d-1 + (2-(d-1))*tilt a (log X) :=
    add_nonneg (by linarith) (mul_nonneg (by linarith) hs₀.le)
  refine h.trans ((mul_le_mul_of_nonneg_right (rpow_le_rpow hp.le htX hpos)
    (by positivity)).trans_eq ?_)
  rw [budget,allowance,estimate_eq _ _ hx hl,volume,Nat.cast_mul,Nat.cast_mul,
    mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity)]
  rw [show (2-(d-1))*tilt a (log X) = tilt ((3-d)*a) (log X) by unfold tilt; ring]
  ring

end TruthMines.Results.AbcDensity
