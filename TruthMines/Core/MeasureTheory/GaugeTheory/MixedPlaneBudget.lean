module

public import TruthMines.Core.MeasureTheory.GaugeTheory.MixedPlanePrices
public import TruthMines.Core.MeasureTheory.GaugeTheory.PrismStarBudget
import Mathlib.Tactic

/-!
# Two explicit four-dimensional budgets

The finite mask net, vacuum correction and remaining tail are separate
inputs. The signed residual after the positive comparison is charged
only after the spectral mixture of the two positive parts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.MixedPlane

open Matrix _root_.MeasureTheory

structure Budget where
  lists : Prices
  low : ℝ
  third : ℝ
  net : ℝ
  vacuum : ℝ
  tail : ℝ
  mid : ℝ
  combined : ℝ
  full : ℝ
  gate : ℝ
  slack : ℝ

def row109 : Budget :=
  ⟨prices109, 0.024205, 0.069726, 0.012733300, 0.000006455, 0.000659,
    0.110666, 0.143338, 0.181172, 0.003455, 0.003⟩

def row110 : Budget :=
  ⟨prices110, 0.026489, 0.075286, 0.016333, 0.000008, 0.002031,
    0.125335, 0.160191, 0.203928, 0.004927, 0.000065⟩

def Budget.Valid (u : Budget) : Prop :=
  u.lists.Valid ∧ 0 ≤ u.low ∧ 0 < u.mid ∧ 0 ≤ u.combined ∧
  0.00001 ≤ u.gate ∧ u.gate < 1 ∧ u.slack < 1 ∧
  u.net / 1.062456^2 + u.vacuum ≤ 0.96^2 * u.mid^2 ∧
  SpectralMixture.price u.low u.mid * u.third^3 + u.mid^3 +
    3 * u.low * u.mid^2 + 3 * u.low^2 * u.mid ≤ u.combined^3 ∧
  0.96 * (u.combined + u.lists.residual + u.tail) ≤ u.full ∧
  u.full^3 ≤ u.gate * 1.19855^3 ∧
  ((1+u.gate)/(1-u.gate)) / (1-u.slack) ≤ 1.004975^2

theorem budget109 : row109.Valid := by
  refine ⟨valid109, ?_⟩
  norm_num [row109, prices109, SpectralMixture.price]

theorem budget110 : row110.Valid := by
  refine ⟨valid110, ?_⟩
  norm_num [row110, prices110, SpectralMixture.price]

/-- The floor on the fourfold spatial partition uses only the isolated
plane plaquettes in the constant-vector trial. -/
theorem spatial_floor {x : ℝ} (hx : 0.24902 ≤ x) :
    1.062456 ≤ (1 + 16*x^4*(2*x)^2)^4 := by
  have hn : 0 ≤ x := by linarith only [hx]
  calc
    _ ≤ (1+16*(0.24902:ℝ)^4*(2*0.24902)^2)^4 := by norm_num
    _ ≤ _ := by gcongr

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

structure Mix (u : Budget) (U : Matrix I J ℝ) (a : I → ℝ) (b : J → ℝ)
    (c r n : ℝ) : Prop where
  cols : Uᵀ * U = 1
  rows : U * Uᵀ = 1
  low : ∀ i, 0 ≤ a i ∧ a i ≤ u.low
  mid : ∀ j, 0 ≤ b j
  third : ∑ i, (a i)^3 ≤ u.third^3
  second : 0.96^2 * ∑ j, (b j)^2 ≤ u.net/1.062456^2 + u.vacuum
  cube : c^3 ≤ trace ((diagonal a + SpectralMixture.rotated U b)^3)
  full : n ≤ 0.96 * (c + r + u.tail)

variable {u : Budget} {U : Matrix I J ℝ} {a : I → ℝ} {b : J → ℝ} {c r n : ℝ}

theorem Mix.bound (h : Mix u U a b c r n) (hu : u.Valid) (hr : r ≤ u.lists.residual) :
    n ≤ u.full := by
  obtain ⟨_, hl, hm, hc, _, _, _, hs, ht, hf, _⟩ := hu
  have hs' : (∑ j, (b j)^2) ≤ u.mid^2 := by linarith only [h.second, hs]
  have h₁ := SpectralMixture.trace_bound U h.cols h.rows a b u.low u.mid u.third
    hm hl h.low h.mid h.third hs'
  have h₂ := of_power hc (by decide : 3 ≠ 0) (h.cube.trans (h₁.trans ht))
  linarith only [h.full, hr, hf, h₂]

theorem Budget.Valid.comparison (hu : u.Valid) {A : ℝ}
    (hn : 0 ≤ n) (hs : n ≤ u.full) (ha : 1.19855 ≤ A) :
    n^3 ≤ u.gate * A^3 := by
  obtain ⟨_, _, _, _, hg, _, _, _, _, _, hc, _⟩ := hu
  have hm : 0 ≤ u.gate := by linarith only [hg]
  exact (pow_le_pow_left₀ hn hs 3).trans
    (hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ha 3) hm))

end TruthMines.Core.MeasureTheory.GaugeTheory.MixedPlane
