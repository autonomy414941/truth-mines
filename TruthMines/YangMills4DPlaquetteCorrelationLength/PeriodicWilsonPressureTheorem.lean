module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicTransferSpectrum
public import TruthMines.YangMills4DPlaquetteCorrelationLength.SUNHaarDensityAtIdentity
public import TruthMines.YangMills4DPlaquetteCorrelationLength.WilsonPressureAssembly

/-!
# The volume-uniform periodic Wilson weak-coupling pressure

For every fixed `N ≥ 2`, this is a constant-term estimate for the
ordinary four-dimensional periodic `SU(N)` Wilson partition function.
The error is uniform when every torus side is at least twice the
mesoscopic side. No mass-gap or continuum-limit assertion is made.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory
open scoped BigOperators

private theorem torusPressure_eq_perSite {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] (β : ℝ) :
    torusPressure N L β = Real.log (partitionFunction N L β) / (Fintype.card (Site4D L) : ℝ) := by
  have hcard : (Fintype.card (Site4D L) : ℝ) = ∏ i : Fin 4, (L i : ℝ) := by
    rw [Fintype.card_pi, Nat.cast_prod]
    simp only [ZMod.card]
  rw [torusPressure, hcard]

/-- Weak-coupling pressure of the actual periodic Wilson theory. Its constant
is expressed using the local normalized Haar density and the Maxwell integral. -/
theorem periodic_wilson_weakCoupling_pressure (N : ℕ) (hN : 2 ≤ N) :
    ∃ (c β₀ C : ℝ), 0 < c ∧ Real.exp 1 < β₀ ∧ 0 < C ∧
    IsSUNHaarExponentialDensity (le_trans (by decide) hN) c ∧
    ∀ β : ℝ, β₀ ≤ β →
      ∀ (L : Fin 4 → ℕ) [∀ i, NeZero (L i)],
        (∀ i, 2 * wilsonPressureBoxScale β ≤ L i) →
        let D : ℝ := ((N ^ 2 - 1 : ℕ) : ℝ)
        |torusPressure N L β + (3 * D / 2) * Real.log β -
            (3 * Real.log c + (3 * D / 2) * Real.log (2 * Real.pi * (N : ℝ)) -
              D * maxwellDispersionIntegral4D)| ≤
          C * Real.log β / (wilsonPressureBoxScale β : ℝ) := by
  obtain ⟨β₀, r, δ, c, Cj, V, Φ, j, hβ₀, hr₀, hr₁, hδ, hc, hCj, hV, _, hΦ, hj,
      hball, hexp, hinv, hjb, hchart, hreg⟩ := exists_weakCoupling_tile_regime hN
  let D : ℝ := (N ^ 2 - 1 : ℕ)
  let C := wilsonPressureTileError N c + (288 * D + 1030)
  have hC : 0 < C := by dsimp only [C, D, wilsonPressureTileError]; positivity
  have hN₁ : 1 ≤ N := by omega
  have hDensity : IsSUNHaarExponentialDensity hN₁ c :=
    isSUNHaarExponentialDensity_of_chart hN₁ hr₀ hc hCj hV hΦ hexp hinv
      (fun x hx => (hjb x hx).2.2) hchart
  refine ⟨c, β₀, C, hc, hβ₀, hC, hDensity, fun β hβ L _ hL => ?_⟩
  let n := wilsonPressureBoxScale β
  obtain ⟨hβe, hn4, _, hnUpper, hTiny, hSurfBall, h₄, h₅, h₆a, h₆b, h₇⟩ := hreg hβ
  rw [neg_mul] at hTiny hSurfBall
  have hn : 1 ≤ n := by
    change 4 ≤ n at hn4
    omega
  have hβp : 0 < β := (Real.exp_pos _).trans hβe
  have hβ₁ : 1 ≤ β := (Real.one_le_exp zero_le_one).trans hβe.le
  have hnβ : (n : ℝ) ≤ β := hnUpper.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hβ₁ (show (1 : ℝ) / 24 ≤ 1 by norm_num))
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hjn (x : Fin (N ^ 2 - 1) → ℝ) (hx : (∑ a, (x a) ^ 2) < r ^ 2) : 0 ≤ j x :=
    (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hjb x hx).1
  have hEach (a : TileIdx L n) :
      0 < boxTileSurfPartFn N (tileSide L n a) β ∧
      boxTilePartFn N (tileSide L n a) β ≤
        Real.exp ((256 * D + 6) * (n : ℝ) ^ 3 * Real.log β) *
          boxTileSurfPartFn N (tileSide L n a) β ∧
      |Real.log (boxTilePartFn N (tileSide L n a) β) / (Fintype.card (BoxSite (tileSide L n a)) : ℝ) -
        wilsonPressureBulk N c β| ≤ wilsonPressureTileError N c * Real.log β / (n : ℝ) := by
    let m := tileSide L n a
    have hm := tileSide_pos hn hL a
    have hm₁ := tileSide_ge hn hL a
    have hm₂ := tileSide_le_two_mul hn hL a
    obtain ⟨hCpos, hBridge⟩ :=
      tileHaar_gaussianBridge_exact hN (boxOrthonormalToNonTreeEquiv hm)
        (Real.sqrt_pos.mpr (div_pos hNp hβp)) hc hV hj hjn hchart
    obtain ⟨hSurf, hpart, hLow, _, hHigh⟩ :=
      boxTile_partition_gaussian_bounds hN hm hm₂ hn4 hβe hr₀ hr₁ hδ hCj hCpos hV
        (Φ_inv := Φ) hball hexp hinv hjb hBridge hTiny h₄ h₅ h₆a h₆b h₇
    exact ⟨hSurf, hpart, boxTile_logPressure_bound hN hn hm₁ hm₂ hc hβe hnβ hLow hHigh hCpos⟩
  have hRatio := torusPartRatio_le hN hn4 hL hβe hSurfBall
    (fun a => ⟨(hEach a).1, (hEach a).2.1⟩)
  have hResult := torus_logPressure_of_tiles hN hn4 hL hβe hRatio (fun a => (hEach a).2.2)
  rw [torusPressure_eq_perSite]
  change |Real.log (partitionFunction N L β) / (Fintype.card (Site4D L) : ℝ) +
      (3 * D / 2) * Real.log β -
      (3 * Real.log c + (3 * D / 2) * Real.log (2 * Real.pi * (N : ℝ)) -
        D * maxwellDispersionIntegral4D)| ≤ C * Real.log β / (n : ℝ)
  have hIdentity :
      Real.log (partitionFunction N L β) / (Fintype.card (Site4D L) : ℝ) +
        (3 * D / 2) * Real.log β -
        (3 * Real.log c + (3 * D / 2) * Real.log (2 * Real.pi * (N : ℝ)) -
          D * maxwellDispersionIntegral4D) =
      Real.log (partitionFunction N L β) / (Fintype.card (Site4D L) : ℝ) -
        wilsonPressureBulk N c β := by
    dsimp only [wilsonPressureBulk, D]
    ring
  rw [hIdentity]
  exact hResult

end TruthMines.YangMills4DPlaquetteCorrelationLength
