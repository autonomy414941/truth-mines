module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicTransferSpectrum
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.SUNHaarDensityAtIdentity
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.WilsonPressureAssembly

/-! # Uniform weak-coupling pressure of the periodic Wilson law -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory Filter Topology
open scoped BigOperators

private theorem torusPressure_eq_perSite {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] (β : ℝ) :
    torusPressure N L β = Real.log (partitionFunction N L β) / (Fintype.card (Site4D L) : ℝ) := by
  have hcard : (Fintype.card (Site4D L) : ℝ) = ∏ i : Fin 4, (L i : ℝ) := by
    rw [Fintype.card_pi, Nat.cast_prod]
    simp only [ZMod.card]
  rw [torusPressure, hcard]

/-- Simultaneous smallness of the five tile constraints for p < 1/18. -/
private theorem eventually_pressure_tile_monomials {p ε : ℝ}
    (hp : p < 1 / 18) (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ {n : ℕ}, 1 ≤ n → (n : ℝ) ≤ β ^ p →
      ∀ {k l : ℕ}, k ≤ 18 → l ≤ 3 → (n : ℝ) ^ k * (Real.log β) ^ l / β < ε := by
  let q : ℝ := (1 - 18 * p) / 3
  have hq : 0 < q := by dsimp [q]; linarith
  have hlim := (isLittleO_log_rpow_atTop hq).tendsto_div_nhds_zero
  have hcube : Tendsto (fun β : ℝ => (Real.log β / β ^ q) ^ 3) atTop (𝓝 0) := by
    simpa using hlim.pow 3
  filter_upwards [eventually_gt_atTop (Real.exp 1),
    hcube.eventually (gt_mem_nhds hε)] with β he hz
  intro n hn hnβ k l hk hl
  have hb : 0 < β := (Real.exp_pos 1).trans he
  have hlog : 1 ≤ Real.log β := by
    rw [← Real.log_exp 1]
    exact (Real.log_lt_log (Real.exp_pos 1) he).le
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPow : (n : ℝ) ^ k ≤ β ^ (18 * p) := calc
    _ ≤ (n : ℝ) ^ 18 := pow_le_pow_right₀ hn₁ hk
    _ ≤ (β ^ p) ^ 18 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnβ 18
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
      congr 1
      push_cast
      ring
  have hlogPow : (Real.log β) ^ l ≤ (Real.log β) ^ 3 := pow_le_pow_right₀ hlog hl
  have hqPow : (β ^ q) ^ 3 = β ^ (1 - 18 * p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    congr 1
    dsimp [q]
    ring
  calc
    _ ≤ β ^ (18 * p) * (Real.log β) ^ 3 / β :=
      div_le_div_of_nonneg_right (mul_le_mul hnPow hlogPow (by positivity) (by positivity)) hb.le
    _ = (Real.log β / β ^ q) ^ 3 := by
      rw [div_pow, hqPow]
      apply (div_eq_div_iff hb.ne' (Real.rpow_pos_of_pos hb _).ne').2
      calc
        _ = (β ^ (18 * p) * β ^ (1 - 18 * p)) * (Real.log β) ^ 3 := by ring
        _ = _ := by rw [← Real.rpow_add hb, show 18 * p + (1 - 18 * p) = 1 by ring,
                        Real.rpow_one, mul_comm]
    _ < ε := hz

set_option maxHeartbeats 400000 in
/-- Periodic Wilson pressure for every tile side 4 ≤ n ≤ β^p, p < 1/18.
The constant uses the normalized local Haar density and the Maxwell integral. -/
theorem periodic_wilson_weakCoupling_pressure (N : ℕ) (hN : 2 ≤ N) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ IsSUNHaarExponentialDensity (le_trans (by decide) hN) c ∧
      ∀ p : ℝ, p < 1 / 18 → ∃ β₀, Real.exp 1 < β₀ ∧
        ∀ β : ℝ, β₀ ≤ β → ∀ n : ℕ, 4 ≤ n → (n : ℝ) ≤ β ^ p →
          ∀ (L : Fin 4 → ℕ) [∀ i, NeZero (L i)], (∀ i, 2 * n ≤ L i) →
            let D : ℝ := ((N ^ 2 - 1 : ℕ) : ℝ)
            |torusPressure N L β + (3 * D / 2) * Real.log β -
                (3 * Real.log c + (3 * D / 2) * Real.log (2 * Real.pi * (N : ℝ)) -
                  D * maxwellDispersionIntegral4D)| ≤ C * Real.log β / (n : ℝ) := by
  obtain ⟨β₀, r, δ, c, Cj, V, Φ, j, hβ₀, hr₀, hr₁, hδ, hc, hCj, hV, _, hΦ, hj,
      hball, hexp, hinv, hjb, hchart, hreg⟩ := exists_weakCoupling_tile_regime hN
  let D : ℝ := (N ^ 2 - 1 : ℕ)
  let C := wilsonPressureTileError N c + (288 * D + 1030)
  have hC : 0 < C := by dsimp only [C, D, wilsonPressureTileError]; positivity
  have hN₁ : 1 ≤ N := by omega
  have hDensity : IsSUNHaarExponentialDensity hN₁ c :=
    isSUNHaarExponentialDensity_of_chart hN₁ hr₀ hc hCj hV hΦ hexp hinv
      (fun x hx => (hjb x hx).2.2) hchart
  refine ⟨c, C, hc, hC, hDensity, ?_⟩
  intro p hp₁₈
  let A := tileGoodCoeff N
  let a₄ := 72 * A * (N : ℝ)
  let a₅ := 64 * Cj * a₄
  let a₆ := 96 * 6 * (N : ℝ) * (144 * A) ^ 2
  let a₇ := 6 * A * a₆
  let a₈ := 25 * (N : ℝ) * 6 * D * 257
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hD : 0 < D := by
    dsimp [D]
    exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt (by nlinarith : 1 < N ^ 2))
  have hA : 0 < A := by dsimp [A, tileGoodCoeff]; positivity
  have ha₄ : 0 < a₄ := by dsimp [a₄]; positivity
  have ha₅ : 0 < a₅ := by dsimp [a₅]; positivity
  have ha₆ : 0 < a₆ := by dsimp [a₆]; positivity
  have ha₇ : 0 < a₇ := by dsimp [a₇]; positivity
  have ha₈ : 0 < a₈ := by dsimp [a₈]; positivity
  let ε := min ((min r δ) ^ 2 / a₄)
    (min ((1 / 2 : ℝ) / a₅) (min ((1 / 4 : ℝ) / a₆) (min ((1 / 4 : ℝ) / a₇) (1 / a₈))))
  have hrδ := lt_min hr₀ hδ
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (eventually_pressure_tile_monomials hp₁₈ hε)
  refine ⟨max β₀ B, hβ₀.trans_le (le_max_left _ _),
    fun β hβ n hn4 hnScale L _ hL => ?_⟩
  obtain ⟨hβe, _, _, _, hTiny, hSurfBall, _⟩ :=
    hreg ((le_max_left β₀ B).trans hβ)
  rw [neg_mul] at hTiny hSurfBall
  have hn : 1 ≤ n := by omega
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hβp : 0 < β := (Real.exp_pos _).trans hβe
  have hβ₁ : 1 ≤ β := (Real.one_le_exp zero_le_one).trans hβe.le
  have hlog : 0 ≤ Real.log β := Real.log_nonneg hβ₁
  have hnβ : (n : ℝ) ≤ β := hnScale.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hβ₁ (show p ≤ 1 by linarith))
  have small {k l : ℕ} (hk : k ≤ 18) (hl : l ≤ 3) {a t : ℝ}
      (ha : 0 < a) (ht : ε ≤ t / a) :
      a * (n : ℝ) ^ k * (Real.log β) ^ l / β < t := calc
    _ = a * ((n : ℝ) ^ k * (Real.log β) ^ l / β) := by ring
    _ < a * (t / a) :=
      mul_lt_mul_of_pos_left ((hB β ((le_max_right β₀ B).trans hβ) hn hnScale hk hl).trans_le ht)
        ha
    _ = t := by field_simp
  have h₄ : a₄ * (n : ℝ) ^ 5 * Real.log β / β < (min r δ) ^ 2 := by
    simpa only [pow_one] using small (k := 5) (l := 1) (by decide) (by decide) ha₄
      (min_le_left _ _)
  have h₅ : 64 * (n : ℝ) ^ 4 * Cj * (a₄ * (n : ℝ) ^ 5 * Real.log β / β) ≤ 1 / 2 := by
    have hs := small (k := 9) (l := 1) (by decide) (by decide) ha₅
      (show ε ≤ (1 / 2 : ℝ) / a₅ from (min_le_right _ _).trans (min_le_left _ _))
    convert hs.le using 1
    dsimp [a₅]
    ring
  let E := (1 / (N : ℝ)) * ((6 / β) *
    (24 * (N : ℝ) * (n : ℝ) * (6 * A * (n : ℝ) ^ 4 * Real.log β)) ^ 2)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have heq : 96 * (n : ℝ) ^ 4 * E = a₆ * (n : ℝ) ^ 14 * (Real.log β) ^ 2 / β := by
    dsimp [E, a₆]
    field_simp
    ring
  have h₆a : 96 * (n : ℝ) ^ 4 * E ≤ 1 / 4 := by
    rw [heq]
    exact (small (by decide) (by decide) ha₆
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le
  have h₆b : Real.sqrt (96 * (n : ℝ) ^ 4) *
      Real.sqrt (6 * A * (n : ℝ) ^ 4 * Real.log β) * Real.sqrt E ≤ 1 / 2 := by
    let u := Real.sqrt (96 * (n : ℝ) ^ 4) *
      Real.sqrt (6 * A * (n : ℝ) ^ 4 * Real.log β) * Real.sqrt E
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hsq : u ^ 2 = a₇ * (n : ℝ) ^ 18 * (Real.log β) ^ 3 / β := by
      dsimp [u]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt hE]
      calc
        _ = (96 * (n : ℝ) ^ 4 * E) * (6 * A * (n : ℝ) ^ 4 * Real.log β) := by ring
        _ = _ := by rw [heq]; dsimp [a₇]; ring
    have hs := small (k := 18) (l := 3) (by decide) (by decide) ha₇
      (show ε ≤ (1 / 4 : ℝ) / a₇ from
        (min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
    change u ≤ 1 / 2
    nlinarith [hsq.trans_lt hs]
  have h₇ : 25 * (N : ℝ) * (6 * (n : ℝ)) * D * (256 * (n : ℝ) ^ 3 + 1) ≤ β ^ 2 := by
    have hpow : 1 ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn₁
    have hs := small (k := 4) (l := 0) (by decide) (by decide) ha₈
      (show ε ≤ 1 / a₈ from (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    rw [pow_zero, mul_one, div_lt_iff₀ hβp, one_mul] at hs
    calc
      _ ≤ 25 * (N : ℝ) * (6 * (n : ℝ)) * D * (257 * (n : ℝ) ^ 3) := by
        gcongr
        linarith
      _ = a₈ * (n : ℝ) ^ 4 := by dsimp [a₈]; ring
      _ ≤ β := hs.le
      _ ≤ β ^ 2 := by nlinarith [mul_nonneg hβp.le (sub_nonneg.mpr hβ₁)]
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
  convert hResult using 2
  dsimp only [wilsonPressureBulk]
  ring

/-- Joint weak-coupling and large-volume pressure limit on periodic rectangles.
The lower bound on each period need only grow faster than log β. -/
theorem tendsto_periodic_wilson_pressure_joint (N : ℕ) (hN : 2 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ IsSUNHaarExponentialDensity (le_trans (by decide) hN) c ∧
      ∀ {ι : Type*} {l : Filter ι} {β : ι → ℝ} {M : ι → ℕ} (L : ι → Fin 4 → ℕ)
        [∀ i j, NeZero (L i j)], Tendsto β l atTop →
        Tendsto (fun i => (M i : ℝ) / Real.log (β i)) l atTop →
        (∀ i j, M i ≤ L i j) →
        let D : ℝ := (N ^ 2 - 1 : ℕ)
        Tendsto (fun i => torusPressure N (L i) (β i) + (3 * D / 2) * Real.log (β i))
          l (𝓝 (3 * Real.log c + (3 * D / 2) * Real.log (2 * Real.pi * (N : ℝ)) -
            D * maxwellDispersionIntegral4D)) := by
  obtain ⟨c, C, hc, hC, hcD, hP⟩ := periodic_wilson_weakCoupling_pressure N hN
  let p : ℝ := 1 / 24
  have hp : 0 < p := by norm_num [p]
  obtain ⟨b, hb, hbound⟩ := hP p (by norm_num [p])
  refine ⟨c, hc, hcD, ?_⟩
  intro ι l β M L inst hβ hM hL
  have hPow := (tendsto_rpow_atTop hp).comp hβ
  have h₁ := ((isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero).comp hβ
  have h₂ : Tendsto (fun i => Real.log (β i) / (M i : ℝ)) l (𝓝 0) := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp hM
  have hErr : Tendsto (fun i => (2 * C) * (Real.log (β i) / β i ^ p) +
      (4 * C) * (Real.log (β i) / (M i : ℝ))) l (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, add_zero] using
      (h₁.const_mul (2 * C)).add (h₂.const_mul (4 * C))
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hβ.eventually (eventually_ge_atTop b), hPow.eventually (eventually_ge_atTop 4),
    hM.eventually (eventually_ge_atTop 8), hErr.eventually (gt_mem_nhds hε)] with i hi hi₁ hi₂ he
  let x := min (β i ^ p) ((M i : ℝ) / 2)
  let n : ℕ := ⌊x⌋₊
  have hlog : 1 ≤ Real.log (β i) := by
    rw [← Real.log_exp 1]
    exact (Real.log_lt_log (Real.exp_pos 1) (hb.trans_le hi)).le
  have hM' : (8 : ℝ) ≤ M i := by
    have hm := (le_div_iff₀ (zero_lt_one.trans_le hlog)).mp hi₂
    linarith
  have hx : 4 ≤ x := le_min hi₁ (by linarith)
  have hn : 4 ≤ n := Nat.le_floor hx
  have hn_le : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hn_half : x / 2 ≤ (n : ℝ) := by
    have h := Nat.lt_floor_add_one x
    change x < (n : ℝ) + 1 at h
    linarith
  have hperiod (j : Fin 4) : 2 * n ≤ L i j := by
    have hm := hn_le.trans (min_le_right (β i ^ p) ((M i : ℝ) / 2))
    have hnM : 2 * (n : ℝ) ≤ M i := by linarith
    exact (show 2 * n ≤ M i by exact_mod_cast hnM).trans (hL i j)
  rw [Real.dist_eq]
  refine ((hbound (β i) hi n hn (hn_le.trans (min_le_left _ _)) (L i) hperiod).trans ?_).trans_lt he
  have hlog₀ : 0 ≤ Real.log (β i) := zero_le_one.trans hlog
  have hβpos : 0 < β i := (Real.exp_pos 1).trans (hb.trans_le hi)
  calc
    C * Real.log (β i) / (n : ℝ) ≤ C * Real.log (β i) / (x / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg hC.le hlog₀) (by linarith) hn_half
    _ = 2 * C * (Real.log (β i) / x) := by ring
    _ ≤ _ := by
      dsimp only [x]
      rcases le_total (β i ^ p) ((M i : ℝ) / 2) with ht | ht
      · rw [min_eq_left ht]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right ht]
        rw [show 2 * C * (Real.log (β i) / ((M i : ℝ) / 2)) =
          4 * C * (Real.log (β i) / (M i : ℝ)) by ring]
        exact le_add_of_nonneg_left (by positivity)

end TruthMines.YangMills4DPlaquetteCorrelationLength
