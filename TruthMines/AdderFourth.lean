module

public import TruthMines.AdderFourth.Regime1
public import TruthMines.AdderFourth.Regime2a
public import TruthMines.AdderFourth.Regime2b
public import TruthMines.AdderFourth.Regime2c
public import TruthMines.AdderFourth.Regime3

/-!
# Gu's Conjecture 5.4 for four i.i.d. binary vector summands (`h = 4`)

Proves Gu's Conjecture 5.4 (`https://arxiv.org/pdf/1809.07364#page=21`) for **four i.i.d. binary
vector summands (`h = 4`) in every dimension `n ≥ 0` across all Rényi orders `a ∈ (1, 2]`** via
tensorization of factored PSD count-level kernels (whereas Ajjanagadde and Polyanskiy's
Conjecture 1, `https://people.lids.mit.edu/yp/homepage/data/addermac_allerton.pdf#page=1`, posed
the two-summand problem for potentially different binary-vector laws at orders `0 ≤ a < 1`, Gu
posed the `h`-fold common-law binary-vector problem for all `h ≥ 2` and `0 ≤ a ≤ 2`):

* `Regime1`: `a ∈ (1, 61/50]` (factored Krawtchouk PSD matrix kernel `κ1 : Kernel 3 5 8`,
  `LDLᵀ` block positivity across `880` micro-steps, non-singular `1/b` cancellation, and `10⁹`-scale
  fixed-point certificates across `88` `b`-steps split at `c = 7/4` into compact `[0, 7/4]` and
  8-slice dyadic/Cauchy–Schwarz tail `[7/4, ∞)` verifiers),
* `Regime2a`: `a ∈ [61/50, 4/3]` (3-point imaginary-phase kernel `kernel3`, quartic SOS + affine certificates),
* `Regime2b`: `a ∈ [4/3, 3/2]` (3-point kernel `kernel3`, quadratic/cubic Young + affine certificates),
* `Regime2c`: `a ∈ [3/2, 17/10]` (3-point kernel `kernel3`, 3-band curvature/Bernstein certificates),
* `Regime3`: `a ∈ [17/10, 2]` (6th-roots-of-unity PSD kernel `κ6 : Kernel 3 6 6` at imaginary
  radii `0, 1/√3, √3`, analytic `a = 2` sum-of-squares proof + 32 sharded stereographic
  affine-arithmetic certificates on `[7/10, 1)`).
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderFourth

open Finset Function Real
open Core.InformationTheory Core.InformationTheory.BinaryAdder Core.Analysis.ReverseMinkowski ManyAdder

variable {n : ℕ} {a : ℝ}

/-- Four independent copies of a binary-word distribution `p` on `{0, 1}ⁿ`. -/
abbrev copies (p : Law (Word n)) : Laws 4 n := BinaryAdder.copies 4 p

private theorem power_sum_lower_regime2a
    (ha_lo : (61 / 50 : ℝ) ≤ a) (ha_hi : a ≤ (4 / 3 : ℝ)) (p : Law (Word n)) :
    binPowers 4 a (1 / 2) ^ n ≤ ∑ s, mass (weights (copies p)) s ^ a := by
  let v : Param := ⟨a - 1, by linarith, by linarith⟩
  have hva : v.a = a := by unfold Param.a; simp [v]
  obtain ⟨hb, hm4, hp0⟩ := Regime2a.kernel3_bounded_regime2a v (by simp [v]; linarith) (by simp [v]; linarith)
  rw [← hva]
  exact v.kernel3.power_sum_lower_of_kernel v.a_gt_one v.a_le_two v.C_pos hb
    (v.kernel3_attains hm4 hp0) p

private theorem power_sum_lower_regime2b
    (ha_lo : (4 / 3 : ℝ) ≤ a) (ha_hi : a ≤ (3 / 2 : ℝ)) (p : Law (Word n)) :
    binPowers 4 a (1 / 2) ^ n ≤ ∑ s, mass (weights (copies p)) s ^ a := by
  let v : Param := ⟨a - 1, by linarith, by linarith⟩
  have hva : v.a = a := by unfold Param.a; simp [v]
  obtain ⟨hb, hm4, hp0⟩ := Regime2b.kernel3_bounded_regime2b v (by simp [v]; linarith) (by simp [v]; linarith)
  rw [← hva]
  exact v.kernel3.power_sum_lower_of_kernel v.a_gt_one v.a_le_two v.C_pos hb
    (v.kernel3_attains hm4 hp0) p

private theorem power_sum_lower_regime2c
    (ha_lo : (3 / 2 : ℝ) ≤ a) (ha_hi : a ≤ (17 / 10 : ℝ)) (p : Law (Word n)) :
    binPowers 4 a (1 / 2) ^ n ≤ ∑ s, mass (weights (copies p)) s ^ a := by
  let v : Param := ⟨a - 1, by linarith, by linarith⟩
  have hva : v.a = a := by unfold Param.a; simp [v]
  obtain ⟨hb, hm4, hp0⟩ := Regime2c.kernel3_bounded_regime2c v (by simp [v]; linarith) (by simp [v]; linarith)
  rw [← hva]
  exact v.kernel3.power_sum_lower_of_kernel v.a_gt_one v.a_le_two v.C_pos hb
    (v.kernel3_attains hm4 hp0) p

/-- **Sharp binomial power-sum lower bound for 4-fold integer convolution (`1 < a ≤ 2`)**:
for any distribution `p` on `{0, 1}ⁿ`, any dimension `n ≥ 0`, and any order `1 < a ≤ 2`, the
`a`-power sum of the 4-fold integer sum of i.i.d. draws from `p` is minimized by the uniform
distribution on `{0, 1}ⁿ`. -/
theorem power_sum_lower (p : Law (Word n)) (ha : 1 < a) (hu : a ≤ 2) :
    binPowers 4 a (1 / 2) ^ n ≤ ∑ s, mass (weights (copies p)) s ^ a := by
  rcases le_total a (61 / 50 : ℝ) with h1 | h1
  · exact Regime1.power_sum_lower_regime1 ha h1 p
  · rcases le_total a (4 / 3 : ℝ) with h2 | h2
    · exact power_sum_lower_regime2a h1 h2 p
    · rcases le_total a (3 / 2 : ℝ) with h3 | h3
      · exact power_sum_lower_regime2b h2 h3 p
      · rcases le_total a (17 / 10 : ℝ) with h4 | h4
        · exact power_sum_lower_regime2c h3 h4 p
        · exact Regime3.power_sum_lower_regime3 h4 hu p

/-- **Gu, Conjecture 5.4 for four i.i.d. binary vector summands (`h = 4`, `n ≥ 0`, `1 < a ≤ 2`)**:
for any probability distribution `p` on `{0, 1}ⁿ`, the Rényi entropy of order `a ∈ (1, 2]` of
the coordinatewise integer sum `X₁ + X₂ + X₃ + X₄` of four independent draws `Xᵢ ~ p` is
maximized by the uniform distribution on `{0, 1}ⁿ`. -/
theorem uniform_maximizes (p : Law (Word n)) (ha : 1 < a) (hu : a ≤ 2) :
    sumEntropy a (copies p) ≤ sumEntropy a (fair 4 n) :=
  sumEntropy_le_fair_of_power_sum_lower ha (power_sum_lower p ha hu)

end TruthMines.AdderFourth
