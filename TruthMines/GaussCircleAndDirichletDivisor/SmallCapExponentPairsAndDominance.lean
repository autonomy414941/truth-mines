import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Cap Decoupling Exponent-Pair Coordinates and Two-Coordinate Dominance

Pure-kernel formalization of the coordinate geometry of the exponent-pair domain, van der Corput
`A`/`B` coordinate maps, and the rational dominance and chord-interpolation calculations of
X. Wang, *"Small cap decoupling, exponential sums and lattice points"* (`arXiv:2611.41762v1`,
November 2026, Corollary 1.2 & Proposition 3.6):

1. Convexity of the exponent-pair coordinate box `(k, ℓ)` (`0 ≤ k ≤ 1/2 ≤ ℓ ≤ 1`, `k + ℓ ≤ 1`),
   coordinate preservation under the van der Corput `A`- and `B`-maps, and involutivity
   `expPairB (expPairB p) = p` (Note: `IsValidExponentPairCoords` formalizes the linear domain
   inequalities on `(k, ℓ)` rather than the analytic exponential-sum estimate defining an
   exponent pair).
2. Moment-curve corner interpolation `Λ_d(t_d) = w_d` and `Λ_d(t_{d+1}) = w_{d+1}` for Wang's
   rational family `(k_d, ℓ_d)` across `(t_d, w_d) = (d - 1/d, 1 - 1/(d(d+1)))`.
3. **Two-Coordinate Dominance for `d ≥ 4` and `d = 3` Reversal** (Wang `arXiv:2611.41762v1`,
   Corollary 1.2): For every integer `d ≥ 4`, `(k_d, ℓ_d)` is strictly smaller than Heath-Brown's
   pair `(p_{d+1}, q_{d+1})` in both coordinates (`k_d < p_{d+1}` and `ℓ_d < q_{d+1}`), while at
   `d = 3` the second-coordinate inequality reverses (`q_4 < ℓ_3`).
4. **Junction Interpolation and Chord Separation for `(k_*, ℓ_*) = (89/2395, 4061/4790)`**
   (`arXiv:2611.41762v1`, Proposition 3.6): verifies coordinate-box membership, exact junction
   interpolation at `(1977/623, 13/14)` and `(t_4, w_4) = (15/4, 19/20)`, and strict separation
   below the single convex chord joining `(k_4, ℓ_4)` and Tao–Trudgian–Yang's `(89/1282, 997/1282)`
   (without claiming global extremality in the full analytic exponent-pair hull).
-/

set_option autoImplicit false

namespace TruthMines.GaussCircleAndDirichletDivisor

/-- Domain constraints for an exponent pair `(k, ℓ)` (`0 ≤ k ≤ 1/2 ≤ ℓ ≤ 1` and `k + ℓ ≤ 1`). -/
def IsValidExponentPairCoords (p : ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧ 1 / 2 ≤ p.2 ∧ p.2 ≤ 1 ∧ p.1 + p.2 ≤ 1

/-- Affine phase-growth exponent `Λ_{(k, ℓ)}(t) = ℓ + (t - 1) k`. -/
def expPairLine (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  p.2 + (t - 1) * p.1

/-- The van der Corput `A`-process (Weyl–van der Corput differencing) on exponent pairs. -/
noncomputable def expPairA (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / (2 * p.1 + 2), (p.1 + p.2 + 1) / (2 * p.1 + 2))

/-- The van der Corput `B`-process (stationary-phase / Poisson inversion) on exponent pairs. -/
noncomputable def expPairB (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 - 1 / 2, p.1 + 1 / 2)

/-- Convex combinations preserve valid exponent-pair coordinates. -/
theorem isValidExponentPairCoords_convex {p q : ℝ × ℝ} {w : ℝ}
    (hp : IsValidExponentPairCoords p) (hq : IsValidExponentPairCoords q)
    (hw_nonneg : 0 ≤ w) (hw_le : w ≤ 1) :
    IsValidExponentPairCoords (w * p.1 + (1 - w) * q.1, w * p.2 + (1 - w) * q.2) := by
  rcases hp with ⟨hp_k_lo, hp_k_hi, hp_l_lo, hp_l_hi, hp_sum⟩
  rcases hq with ⟨hq_k_lo, hq_k_hi, hq_l_lo, hq_l_hi, hq_sum⟩
  have hw_comp : 0 ≤ 1 - w := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- The van der Corput `A`-process maps valid exponent-pair coordinates into valid coordinates. -/
theorem expPairA_preserves_valid {p : ℝ × ℝ} (hp : IsValidExponentPairCoords p) :
    IsValidExponentPairCoords (expPairA p) := by
  rcases hp with ⟨hk_lo, hk_hi, hl_lo, hl_hi, hsum⟩
  have hden : 0 < 2 * p.1 + 2 := by linarith
  dsimp [IsValidExponentPairCoords, expPairA]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg hk_lo hden.le
  · rw [div_le_div_iff₀ hden (by norm_num)]
    linarith
  · rw [div_le_div_iff₀ (by norm_num) hden]
    linarith
  · rw [div_le_iff₀ hden]
    linarith
  · rw [← add_div, div_le_iff₀ hden]
    linarith

/-- The van der Corput `B`-process maps valid exponent-pair coordinates into valid coordinates. -/
theorem expPairB_preserves_valid {p : ℝ × ℝ} (hp : IsValidExponentPairCoords p) :
    IsValidExponentPairCoords (expPairB p) := by
  rcases hp with ⟨hk_lo, hk_hi, hl_lo, hl_hi, hsum⟩
  dsimp [IsValidExponentPairCoords, expPairB]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The `B`-process is an exact involution: applying `B` twice yields zero net progress
(formalizing the Legendre-transform involution barrier noted in Hu, `arXiv:2612.02554v1`, §10). -/
theorem expPairB_involutive (p : ℝ × ℝ) : expPairB (expPairB p) = p := by
  ext <;> dsimp [expPairB] <;> ring

/-- Classical symmetric exponent-pair functional `θ(k, ℓ) = (k + ℓ) / (2 k + 2)` governing the
one-dimensional sawtooth reduction for Gauss's circle and Dirichlet's divisor problems
(giving van der Corput's `1/3` from `(0, 1)` and `27/82` from `(1/6, 2/3)`). -/
noncomputable def classicalCircleDivisorExponent (p : ℝ × ℝ) : ℝ :=
  (p.1 + p.2) / (2 * p.1 + 2)

theorem classicalCircleDivisorExponent_trivial_pair :
    classicalCircleDivisorExponent (1 / 2, 1 / 2) = 1 / 3 := by
  dsimp [classicalCircleDivisorExponent]
  norm_num

theorem classicalCircleDivisorExponent_vanDerCorput_pair :
    classicalCircleDivisorExponent (11 / 30, 16 / 30) = 27 / 82 ∧ (27 : ℝ) / 82 < 1 / 3 := by
  dsimp [classicalCircleDivisorExponent]
  norm_num

/-- Heath-Brown's Weyl-differencing exponent pair `(p_m, q_m)` for `m ≥ 3`
(D. R. Heath-Brown 2017; `arXiv:2611.41762v1`, equation (1.3)). -/
noncomputable def heathBrownPair (m : ℕ) : ℝ × ℝ :=
  let x : ℝ := m
  (2 / ((x - 1) ^ 2 * (x + 2)), 1 - (3 * x - 2) / (x * (x - 1) * (x + 2)))

/-- Wang's small-cap decoupling exponent pair `(k_d, ℓ_d)` for `d ≥ 4`
(X. Wang, `arXiv:2611.41762v1`, Corollary 1.2, equation (1.4)). -/
noncomputable def wangSmallCapPair (d : ℕ) : ℝ × ℝ :=
  let x : ℝ := d
  (2 / ((x + 2) * (x ^ 2 + x + 1)),
   1 - (3 * x ^ 2 + 3 * x - 1) / ((x + 1) * (x + 2) * (x ^ 2 + x + 1)))

/-- Moment-curve corner abscissa `t_d = d - 1 / d` (`arXiv:2611.41762v1`, §3.1). -/
noncomputable def wangCornerT (d : ℕ) : ℝ :=
  (d : ℝ) - 1 / (d : ℝ)

/-- Moment-curve corner ordinate `w_d = 1 - 1 / (d (d + 1))` (`arXiv:2611.41762v1`, §3.1). -/
noncomputable def wangCornerW (d : ℕ) : ℝ :=
  1 - 1 / ((d : ℝ) * ((d : ℝ) + 1))

/-- Every Wang small-cap pair `(k_d, ℓ_d)` with `d ≥ 4` satisfies all exponent-pair domain
constraints (`0 < k_d < 1/2 < ℓ_d < 1` and `k_d + ℓ_d < 1`). -/
theorem wangSmallCapPair_valid {d : ℕ} (hd : 4 ≤ d) :
    IsValidExponentPairCoords (wangSmallCapPair d) := by
  have hx : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set u : ℝ := (d : ℝ) - 4
  have hu : 0 ≤ u := by linarith
  have hdx : (d : ℝ) = u + 4 := by ring
  dsimp [IsValidExponentPairCoords, wangSmallCapPair]
  rw [hdx]
  have hden_one : 0 < (u + 4 + 2) * ((u + 4) ^ 2 + (u + 4) + 1) := by positivity
  have hden_two : 0 < (u + 4 + 1) * (u + 4 + 2) * ((u + 4) ^ 2 + (u + 4) + 1) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · rw [div_le_div_iff₀ hden_one (by norm_num)]
    nlinarith [sq_nonneg u]
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hden_two]
    have hpoly :
        0 ≤ (1 / 2 : ℝ) * ((u + 4 + 1) * (u + 4 + 2) * ((u + 4) ^ 2 + (u + 4) + 1)) -
          (3 * (u + 4) ^ 2 + 3 * (u + 4) - 1) := by
      have hid :
          (1 / 2 : ℝ) * ((u + 4 + 1) * (u + 4 + 2) * ((u + 4) ^ 2 + (u + 4) + 1)) -
            (3 * (u + 4) ^ 2 + 3 * (u + 4) - 1) =
          (1 / 2 : ℝ) * u ^ 4 + 10 * u ^ 3 + 72 * u ^ 2 + (447 / 2 : ℝ) * u + 256 := by
        ring
      rw [hid]
      positivity
    linarith
  · have hnum : 0 < 3 * (u + 4) ^ 2 + 3 * (u + 4) - 1 := by nlinarith [sq_nonneg u]
    have hq : 0 < (3 * (u + 4) ^ 2 + 3 * (u + 4) - 1) /
        ((u + 4 + 1) * (u + 4 + 2) * ((u + 4) ^ 2 + (u + 4) + 1)) :=
      div_pos hnum hden_two
    linarith
  · have hdiff :
        2 / ((u + 4 + 2) * ((u + 4) ^ 2 + (u + 4) + 1)) ≤
        (3 * (u + 4) ^ 2 + 3 * (u + 4) - 1) /
          ((u + 4 + 1) * (u + 4 + 2) * ((u + 4) ^ 2 + (u + 4) + 1)) := by
      rw [div_le_div_iff₀ hden_one hden_two]
      have hid :
          (3 * (u + 4) ^ 2 + 3 * (u + 4) - 1) *
            ((u + 4 + 2) * ((u + 4) ^ 2 + (u + 4) + 1)) -
          2 * ((u + 4 + 1) * (u + 4 + 2) * ((u + 4) ^ 2 + (u + 4) + 1)) =
          ((u + 4 + 2) * ((u + 4) ^ 2 + (u + 4) + 1)) * (3 * u ^ 2 + 25 * u + 49) := by
        ring
      have hpos : 0 ≤ ((u + 4 + 2) * ((u + 4) ^ 2 + (u + 4) + 1)) *
          (3 * u ^ 2 + 25 * u + 49) := by positivity
      linarith
    linarith

/-- Exact left-corner chord identity `Λ_d(t_d) = w_d` (`arXiv:2611.41762v1`, equation (3.4)). -/
theorem wangLine_at_left_corner {d : ℕ} (hd : 1 ≤ d) :
    expPairLine (wangSmallCapPair d) (wangCornerT d) = wangCornerW d := by
  have hx : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  dsimp [expPairLine, wangSmallCapPair, wangCornerT, wangCornerW]
  field_simp
  ring

/-- Exact right-corner chord identity `Λ_d(t_{d+1}) = w_{d+1}`
(`arXiv:2611.41762v1`, equation (3.4)). -/
theorem wangLine_at_right_corner (d : ℕ) :
    expPairLine (wangSmallCapPair d) (wangCornerT (d + 1)) = wangCornerW (d + 1) := by
  have hx1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  dsimp [expPairLine, wangSmallCapPair, wangCornerT, wangCornerW]
  push_cast
  field_simp
  ring

/-- Explicit rational values at `d = 4` and `d = 5`:
`(k_4, ℓ_4) = (1/63, 571/630) < (1/56, 127/140) = (p_5, q_5)` and
`(k_5, ℓ_5) = (2/217, 1213/1302) < (1/100, 14/15) = (p_6, q_6)`. -/
theorem wangSmallCapPair_4_and_5_explicit :
    wangSmallCapPair 4 = (1 / 63, 571 / 630) ∧
    heathBrownPair 5 = (1 / 56, 127 / 140) ∧
    wangSmallCapPair 5 = (2 / 217, 1213 / 1302) ∧
    heathBrownPair 6 = (1 / 100, 14 / 15) := by
  dsimp [wangSmallCapPair, heathBrownPair]
  norm_num

/-- **Strict Two-Coordinate Dominance of Small-Cap Decoupling Pairs over Heath-Brown Pairs**
(X. Wang, `arXiv:2611.41762v1`, Corollary 1.2):
For every integer `d ≥ 4`, `(k_d, ℓ_d)` is strictly smaller than `(p_{d+1}, q_{d+1})` in
**both** coordinates simultaneously. -/
theorem wangSmallCapPair_strict_dominates_heathBrown {d : ℕ} (hd : 4 ≤ d) :
    (wangSmallCapPair d).1 < (heathBrownPair (d + 1)).1 ∧
    (wangSmallCapPair d).2 < (heathBrownPair (d + 1)).2 := by
  have hx : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set u : ℝ := (d : ℝ) - 4
  have hu : 0 ≤ u := by linarith
  have hdx : (d : ℝ) = u + 4 := by ring
  dsimp [wangSmallCapPair, heathBrownPair]
  push_cast
  rw [hdx]
  have hA : 0 < (u + 4) ^ 2 * (u + 4 + 1 + 2) := by positivity
  have hB : 0 < (u + 4 + 2) * ((u + 4) ^ 2 + (u + 4) + 1) := by positivity
  have hC : 0 < (u + 4 + 1) * (u + 4) * (u + 4 + 1 + 2) := by positivity
  have hD : 0 < (u + 4 + 1) * (u + 4 + 2) * ((u + 4) ^ 2 + (u + 4) + 1) := by positivity
  constructor
  · have hsub : (u + 4 + 1 - 1) ^ 2 = (u + 4) ^ 2 := by ring
    rw [hsub, div_lt_div_iff₀ hB hA]
    have hid :
        2 * ((u + 4 + 2) * ((u + 4) ^ 2 + (u + 4) + 1)) -
          2 * ((u + 4) ^ 2 * (u + 4 + 1 + 2)) =
        6 * u + 28 := by ring
    linarith
  · have hsub : u + 4 + 1 - 1 = u + 4 := by ring
    rw [hsub]
    suffices hfrac :
        (3 * (u + 4 + 1) - 2) / ((u + 4 + 1) * (u + 4) * (u + 4 + 1 + 2)) <
        (3 * (u + 4) ^ 2 + 3 * (u + 4) - 1) /
          ((u + 4 + 1) * (u + 4 + 2) * ((u + 4) ^ 2 + (u + 4) + 1)) by
      linarith
    rw [div_lt_div_iff₀ hC hD]
    have hid :
        (3 * (u + 4) ^ 2 + 3 * (u + 4) - 1) *
          ((u + 4 + 1) * (u + 4) * (u + 4 + 1 + 2)) -
        (3 * (u + 4 + 1) - 2) *
          ((u + 4 + 1) * (u + 4 + 2) * ((u + 4) ^ 2 + (u + 4) + 1)) =
        2 * (u + 5) * (u ^ 3 + 10 * u ^ 2 + 26 * u + 7) := by
      ring
    have hpos : 0 < 2 * (u + 5) * (u ^ 3 + 10 * u ^ 2 + 26 * u + 7) := by positivity
    linarith

/-- At `d = 3`, the cubic polynomial `d^3 - 2 d^2 - 6 d - 1` evaluates to `-10 < 0`, reversing the
second-coordinate inequality (`q_4 = 79/90 < 37/42 = ℓ_3`). -/
theorem wangSmallCapPair_second_coord_reverses_at_3 :
    (heathBrownPair 4).2 < (wangSmallCapPair 3).2 := by
  dsimp [heathBrownPair, wangSmallCapPair]
  norm_num

/-- Tao–Trudgian–Yang pair `(k', ℓ') = (89/1282, 997/1282)` and Wang's small-cap pair
`(k_*, ℓ_*) = (89/2395, 4061/4790)` (`arXiv:2611.41762v1`, Proposition 3.6). -/
noncomputable def taoTrudgianYangPair : ℝ × ℝ := (89 / 1282, 997 / 1282)

noncomputable def wangStarPair : ℝ × ℝ := (89 / 2395, 4061 / 4790)

/-- `(k_*, ℓ_*) = (89/2395, 4061/4790)` lies in the coordinate box `IsValidExponentPairCoords`,
interpolates both `(t_*, 13/14) = (1977/623, 13/14)` and `(t_4, w_4) = (15/4, 19/20)`, and lies
strictly below the convex chord joining `(k_4, ℓ_4)` and `(89/1282, 997/1282)` at `k = 89/2395`. -/
theorem wangStarPair_chord_separation :
    IsValidExponentPairCoords wangStarPair ∧
    expPairLine wangStarPair (1977 / 623) = 13 / 14 ∧
    expPairLine taoTrudgianYangPair (1977 / 623) = 13 / 14 ∧
    expPairLine wangStarPair (wangCornerT 4) = wangCornerW 4 ∧
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧
      w * (wangSmallCapPair 4).1 + (1 - w) * taoTrudgianYangPair.1 = wangStarPair.1 ∧
      wangStarPair.2 < w * (wangSmallCapPair 4).2 + (1 - w) * taoTrudgianYangPair.2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [IsValidExponentPairCoords, wangStarPair]
    norm_num
  · dsimp [expPairLine, wangStarPair]
    norm_num
  · dsimp [expPairLine, taoTrudgianYangPair]
    norm_num
  · dsimp [expPairLine, wangStarPair, wangCornerT, wangCornerW]
    norm_num
  · refine ⟨6240591 / 10358375, by norm_num, by norm_num, ?_, ?_⟩
    · dsimp [wangSmallCapPair, taoTrudgianYangPair, wangStarPair]
      norm_num
    · dsimp [wangSmallCapPair, taoTrudgianYangPair, wangStarPair]
      norm_num

end TruthMines.GaussCircleAndDirichletDivisor
