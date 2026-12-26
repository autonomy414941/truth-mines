module

public import TruthMines.Results.SphericalPoints.Radical

/-!
# The ratio of radical to height in a spherical signature

The common degree m lets us clear the three reciprocal exponents at once.
-/

@[expose] public section

open TruthMines.Core.NumberTheory.ABC.Effective TruthMines.Core.NumberTheory.AbcCounting Real

noncomputable section

namespace SphericalPoints

variable {s : Signature} {X D : ℝ} {t : RawTriple}

def gain (s : Signature) := (power s : ℝ)⁻¹

lemma gain_pos (s : Signature) : 0 < gain s :=
  inv_pos.mpr (Nat.cast_pos.mpr (power_pos s))

lemma gain_le (s : Signature) : gain s ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast power_pos s)

lemma radical_ratio (ht : Good (s.p .a) (s.p .b) (s.p .c) t)
    (hX : (t.2.2 : ℝ) ≤ X^s.m) (hD : 0 < D) (hw : D ≤ (label s t).weight) :
    (rad t : ℝ) ≤ X^2 / D^gain s * t.2.2 := by
  have hn := power_pos s
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn.ne').mp
  rw [mul_pow,gain,Real.rpow_inv_natCast_pow hD.le hn.ne',mul_comm _ D]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) s.mpos.ne').mp
  calc
    _ ≤ (((label s t).weight : ℝ) * (rad t : ℝ)^power s)^s.m := by gcongr
    _ ≤ ((t.2.2 : ℝ) ^ (s.m+2))^power s := by exact_mod_cast radical_weight ht
    _ ≤ ((t.2.2 : ℝ)^s.m * (X^s.m)^2)^power s := by
      rw [pow_add]
      gcongr
    _ = _ := by
      rw [← pow_mul X,mul_comm s.m, pow_mul X,mul_comm _ ((X^2)^s.m),
        ← mul_pow,← pow_mul, mul_comm s.m, pow_mul]

end SphericalPoints
