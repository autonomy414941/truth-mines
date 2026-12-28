module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.BoxGaussianNormalization
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.BoxMaxwellPressureEstimate
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.TileEntropyAndGaussianCoupling

/-!
# Combining the exact Gaussian pressure with the native Wilson tiling
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators

/-- The native open-box links have exactly one missing face for each
orientation, with each face counted in its own orientation. -/
theorem card_boxLink_surface {m : Fin 4 → ℕ} (hm : ∀ i, 0 < m i) :
    (Fintype.card (BoxLink m) : ℝ) +
      (∑ i : Fin 4, (Fintype.card (BoxSite m) : ℝ) / (m i : ℝ)) =
      4 * (Fintype.card (BoxSite m) : ℝ) := by
  classical
  let T (i : Fin 4) := {k : BoxSite m // ∀ j ∈ ({i} : Finset (Fin 4)), (k j).val + 1 < m j}
  let P (i : Fin 4) (k : BoxSite m) := (k i).val + 1 < m i
  let z (i : Fin 4) : Fin (m i) := ⟨m i - 1, by have := hm i; omega⟩
  have hc (i : Fin 4) : (Fintype.card (T i) : ℝ) + (Fintype.card (BoxSite m) : ℝ) / m i =
      (Fintype.card (BoxSite m) : ℝ) := by
    let e₁ : T i ≃ {k : BoxSite m // P i k} := Equiv.subtypeEquivRight (fun k => by simp [P])
    let e₂ : {k : BoxSite m // ¬P i k} ≃ {k : BoxSite m // k i = z i} :=
      Equiv.subtypeEquivRight fun k => by
        simp only [P, Fin.ext_iff, z]
        have h := (k i).isLt
        omega
    have hnat : Fintype.card {k : BoxSite m // P i k} + Fintype.card {k : BoxSite m // ¬P i k} =
        Fintype.card (BoxSite m) := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr (Equiv.sumCompl (P i))
    have hf := card_boxGridFace_real i (z i)
    have hf' : (Fintype.card {k : BoxSite m // k i = z i} : ℝ) =
        (Fintype.card (BoxSite m) : ℝ) / (m i : ℝ) := by
      rw [Fintype.card_subtype]
      exact hf
    rw [Fintype.card_congr e₁, ← hf', ← Fintype.card_congr e₂, ← Nat.cast_add, hnat]
  have hE : (Fintype.card (BoxLink m) : ℝ) = ∑ i : Fin 4, (Fintype.card (T i) : ℝ) := by
    rw [Fintype.card_congr (boxLinkIndexedByDirection m), Fintype.card_sigma, Nat.cast_sum]
  rw [hE, ← Finset.sum_add_distrib]
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

/-- Per vertex, only a surface-sized error separates the non-tree link
count from three free spatial-type components. -/
theorem card_boxNonTreeLink_per_site {m : Fin 4 → ℕ} {n : ℕ} (hn : 0 < n) (hm : ∀ i, n ≤ m i) :
    |(Fintype.card (BoxNonTreeLink m) : ℝ) / (Fintype.card (BoxSite m) : ℝ) - 3| ≤
      5 / (n : ℝ) := by
  let V : ℝ := Fintype.card (BoxSite m)
  let A := ∑ i : Fin 4, V / (m i : ℝ)
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hV_ge : (n : ℝ) ≤ V := boxSite_card_scale_le hn hm
  have hV : 0 < V := hn₀.trans_le hV_ge
  have hA₀ : 0 ≤ A := Finset.sum_nonneg fun _ _ => by dsimp only [V]; positivity
  have hA : A ≤ 4 * V / (n : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin 4, V / (n : ℝ) := Finset.sum_le_sum fun i _ =>
        div_le_div_of_nonneg_left hV.le hn₀ (by exact_mod_cast hm i)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hE := card_boxLink_surface (fun i => hn.trans_le (hm i))
  have hK := card_boxNonTreeLink_cast (fun i => hn.trans_le (hm i))
  have hK' : (Fintype.card (BoxNonTreeLink m) : ℝ) - 3 * V = 1 - A := by
    dsimp only [V, A]
    linarith only [hE, hK]
  have hAV : A / V ≤ 4 / (n : ℝ) := by
    apply (div_le_iff₀ hV).2
    calc
      _ ≤ 4 * V / (n : ℝ) := hA
      _ = _ := by ring
  have hOne : 1 / V ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_left zero_le_one hn₀ hV_ge
  change |(Fintype.card (BoxNonTreeLink m) : ℝ) / V - 3| ≤ _
  rw [show (Fintype.card (BoxNonTreeLink m) : ℝ) / V - 3 =
    ((Fintype.card (BoxNonTreeLink m) : ℝ) - 3 * V) / V by rw [sub_div, mul_div_cancel_right₀ _ hV.ne']]
  rw [hK', sub_div, abs_le]
  simp only [div_eq_mul_inv, one_mul] at hAV hOne ⊢
  have hNinv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn₀.le
  have hVinv : 0 ≤ V⁻¹ := inv_nonneg.mpr hV.le
  exact ⟨by linarith only [hAV, hNinv, hVinv],
    by linarith only [hOne, hNinv, mul_nonneg hA₀ hVinv]⟩

/-- The affine bulk pressure before extracting the one-link coupling power. -/
noncomputable def wilsonPressureBulk (N : ℕ) (c β : ℝ) : ℝ :=
  let D : ℝ := (N ^ 2 - 1 : ℕ)
  3 * Real.log c + (3 * D / 2) * (Real.log (2 * Real.pi * (N : ℝ)) - Real.log β) -
    D * maxwellDispersionIntegral4D

/-- A fixed coefficient for the bounded aspect-ratio tile error. -/
noncomputable def wilsonPressureTileError (N : ℕ) (c : ℝ) : ℝ :=
  let D : ℝ := (N ^ 2 - 1 : ℕ)
  let A := |Real.log c| + (D / 2) * (|Real.log (2 * Real.pi * (N : ℝ))| + 1)
  320 * D + 6 + 5 * A

/-- Uniform full-tile pressure estimate from the established
Gaussian comparison and the native Maxwell log determinant. -/
theorem boxTile_logPressure_bound {N : ℕ} (hN : 2 ≤ N)
    {m : Fin 4 → ℕ} {n : ℕ} (hn : 0 < n) (hm : ∀ i, n ≤ m i) (hM : ∀ i, m i ≤ 2 * n)
    {β c : ℝ} (hc : 0 < c) (hβ : Real.exp 1 < β) (hnβ : (n : ℝ) ≤ β)
    (hLow : tileHaarGaussianConstant (boxOrthonormalToNonTreeEquiv (fun i => hn.trans_le (hm i)))
      (Real.sqrt ((N : ℝ) / β)) c (N ^ 2 - 1) / boxTilePartFn N m β ≤
      Real.exp ((256 * ((N ^ 2 - 1 : ℕ) : ℝ) + 3) * (n : ℝ) ^ 3 * Real.log β))
    (hHigh : boxTilePartFn N m β ≤ 2 * Real.exp 2 *
      tileHaarGaussianConstant (boxOrthonormalToNonTreeEquiv (fun i => hn.trans_le (hm i)))
        (Real.sqrt ((N : ℝ) / β)) c (N ^ 2 - 1))
    (hC : 0 < tileHaarGaussianConstant (boxOrthonormalToNonTreeEquiv (fun i => hn.trans_le (hm i)))
      (Real.sqrt ((N : ℝ) / β)) c (N ^ 2 - 1)) :
    |Real.log (boxTilePartFn N m β) / (Fintype.card (BoxSite m) : ℝ) -
      wilsonPressureBulk N c β| ≤ wilsonPressureTileError N c * Real.log β / (n : ℝ) := by
  let hm₀ (i : Fin 4) : 0 < m i := hn.trans_le (hm i)
  let C := tileHaarGaussianConstant (boxOrthonormalToNonTreeEquiv hm₀)
    (Real.sqrt ((N : ℝ) / β)) c (N ^ 2 - 1)
  let D : ℝ := (N ^ 2 - 1 : ℕ)
  let V : ℝ := Fintype.card (BoxSite m)
  let K : ℝ := Fintype.card (BoxNonTreeLink m)
  let Q := Real.log (boxNativeAxialMaxwellMatrix m).det
  let Z := boxTilePartFn N m β
  let A := Real.log c + (D / 2) * (Real.log (2 * Real.pi * (N : ℝ)) - Real.log β)
  let A₀ := |Real.log c| + (D / 2) * (|Real.log (2 * Real.pi * (N : ℝ))| + 1)
  let e := Real.log β / (n : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hZ : 0 < Z := boxTilePartFn_pos N m β
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hV : 0 < V := hn₀.trans_le (boxSite_card_scale_le hn hm)
  have hβ₀ : 0 < β := (Real.exp_pos _).trans hβ
  have hβl : 1 ≤ Real.log β := by
    simpa using (Real.log_lt_log (Real.exp_pos 1) hβ).le
  have hlogβ : 0 ≤ Real.log β := zero_le_one.trans hβl
  have hlogn := Real.log_nonneg hn₁
  have hlognβ := Real.log_le_log hn₀ hnβ
  have hC₀ : 0 < C := hC
  have hlnC : Real.log C = K * A - (D / 2) * Q := by
    have h := log_boxTileGaussianConstant hm₀ hN hβ₀ hc
    change Real.log C = K * Real.log c +
      (K * D / 2) * (Real.log (2 * Real.pi * (N : ℝ)) - Real.log β) - (D / 2) * Q at h
    rw [h]
    dsimp only [A]
    ring
  have hErrLow : Real.log C - Real.log Z ≤ (256 * D + 3) * (n : ℝ) ^ 3 * Real.log β := by
    have h := Real.log_le_log (div_pos hC₀ hZ) hLow
    rw [Real.log_div hC₀.ne' hZ.ne', Real.log_exp] at h
    exact h
  have hErrHigh : Real.log Z - Real.log C ≤ 3 := by
    have h := Real.log_le_log hZ hHigh
    rw [Real.log_mul (by positivity) hC₀.ne', Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp] at h
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h, h2]
  have hnlog : 1 ≤ (n : ℝ) ^ 3 * Real.log β := by
    simpa only [one_mul] using mul_le_mul (one_le_pow₀ hn₁) hβl zero_le_one (by positivity)
  have hPow : (n : ℝ) ^ 4 ≤ V := by
    have h : ((n ^ 4 : ℕ) : ℝ) ≤ V := Nat.cast_le.mpr (boxSite_card_bounds hm hM).1
    simpa only [Nat.cast_pow] using h
  have hErr : |(Real.log Z - Real.log C) / V| ≤ (256 * D + 6) * e := by
    have h0 : |Real.log Z - Real.log C| ≤ (256 * D + 6) * (n : ℝ) ^ 3 * Real.log β := by
      have hx := mul_nonneg hD (sub_nonneg.mpr hnlog)
      exact abs_le.mpr ⟨by nlinarith only [hErrLow, hnlog], by nlinarith only [hErrHigh, hnlog, hD, hx]⟩
    rw [abs_div, abs_of_pos hV]
    apply (div_le_iff₀ hV).2
    exact h0.trans (by
      calc
        _ = ((256 * D + 6) * e) * (n : ℝ) ^ 4 := by dsimp only [e]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by dsimp only [e]; positivity))
  have hA : |A| ≤ A₀ * Real.log β := by
    let l := Real.log (2 * Real.pi * (N : ℝ))
    have hl₀ : 0 ≤ |l| := abs_nonneg _
    have hc₀ : 0 ≤ |Real.log c| := abs_nonneg _
    change |Real.log c + D / 2 * (l - Real.log β)| ≤ _
    calc
      _ ≤ |Real.log c| + (D / 2) * (|l| + Real.log β) := by
        refine (abs_add_le ..).trans (add_le_add (le_refl _) ?_)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ D / 2)]
        exact mul_le_mul_of_nonneg_left (by simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg hlogβ] using abs_sub_le l 0 (Real.log β))
          (by positivity)
      _ ≤ A₀ * Real.log β := by
        have h₁ := mul_nonneg hc₀ (sub_nonneg.mpr hβl)
        have h₂ := mul_nonneg (mul_nonneg hD hl₀) (sub_nonneg.mpr hβl)
        dsimp only [A₀]
        change _ ≤ (|Real.log c| + D / 2 * (|l| + 1)) * Real.log β
        nlinarith only [h₁, h₂]
  have hTermA : |(K / V - 3) * A| ≤ 5 * A₀ * e := by
    rw [abs_mul]
    calc
      _ ≤ (5 / (n : ℝ)) * (A₀ * Real.log β) :=
        mul_le_mul (card_boxNonTreeLink_per_site hn hm) hA (abs_nonneg _) (by positivity)
      _ = _ := by dsimp only [e]; ring
  have hQ : |Q / V - 2 * maxwellDispersionIntegral4D| ≤ 128 * e := by
    refine (boxNativeAxialMaxwell_pressure_estimate hn hm hM).trans ?_
    dsimp only [e]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hβl, hlognβ]) hn₀.le
  have hTermQ : |(D / 2) * (Q / V - 2 * maxwellDispersionIntegral4D)| ≤ 64 * D * e := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ D / 2)]
    exact (mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ D / 2)).trans_eq (by ring)
  have hForm : Real.log Z / V - wilsonPressureBulk N c β =
      (Real.log Z - Real.log C) / V + (K / V - 3) * A -
        (D / 2) * (Q / V - 2 * maxwellDispersionIntegral4D) := by
    rw [hlnC]
    dsimp only [wilsonPressureBulk, A]
    ring
  change |Real.log Z / V - wilsonPressureBulk N c β| ≤ _
  rw [hForm]
  calc
    _ ≤ |(Real.log Z - Real.log C) / V| + |(K / V - 3) * A| +
        |(D / 2) * (Q / V - 2 * maxwellDispersionIntegral4D)| := by
      refine (abs_sub_le _ 0 _).trans ?_
      simpa only [sub_zero, zero_sub, abs_neg] using
        add_le_add (abs_add_le ((Real.log Z - Real.log C) / V) ((K / V - 3) * A)) (le_refl _)
    _ ≤ (256 * D + 6) * e + 5 * A₀ * e + 64 * D * e := add_le_add (add_le_add hErr hTermA) hTermQ
    _ = _ := by dsimp only [wilsonPressureTileError, A₀, e]; ring

private theorem tileSite_volume_sum {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] {n : ℕ}
    (hn : 1 ≤ n) (hL : ∀ i, 2 * n ≤ L i) :
    (∑ a : TileIdx L n, (Fintype.card (BoxSite (tileSide L n a)) : ℝ)) =
      (Fintype.card (Site4D L) : ℝ) := by
  rw [← Nat.cast_sum]
  have h : (∑ a : TileIdx L n, Fintype.card (BoxSite (tileSide L n a))) =
      Fintype.card (Site4D L) := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (tileSiteEquiv hn hL)
  exact_mod_cast h

/-- Volume normalization propagates the uniform open-tile pressure bound
through the exact periodic Wilson forest gauge, without any global small-field
restriction. -/
theorem torus_logPressure_of_tiles {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] {n : ℕ} (hn4 : 4 ≤ n) (hL : ∀ i, 2 * n ≤ L i)
    {β : ℝ} (hβ : Real.exp 1 < β) {p M : ℝ}
    (hRatio : (∏ a : TileIdx L n, boxTilePartFn N (tileSide L n a) β) / partitionFunction N L β ≤
      Real.exp ((288 * ((N ^ 2 - 1 : ℕ) : ℝ) + 1030) * (n : ℝ) ^ 3 * Real.log β *
        (Fintype.card (TileIdx L n) : ℝ)))
    (hTiles : ∀ a : TileIdx L n,
      |Real.log (boxTilePartFn N (tileSide L n a) β) / (Fintype.card (BoxSite (tileSide L n a)) : ℝ) -
        p| ≤ M * Real.log β / (n : ℝ)) :
    |Real.log (partitionFunction N L β) / (Fintype.card (Site4D L) : ℝ) - p| ≤
      (M + (288 * ((N ^ 2 - 1 : ℕ) : ℝ) + 1030)) * Real.log β / (n : ℝ) := by
  classical
  let D : ℝ := (N ^ 2 - 1 : ℕ)
  let B : ℝ := 288 * D + 1030
  let e := Real.log β / (n : ℝ)
  let V : ℝ := Fintype.card (Site4D L)
  let K : ℝ := Fintype.card (TileIdx L n)
  let v (a : TileIdx L n) : ℝ := Fintype.card (BoxSite (tileSide L n a))
  let f (a : TileIdx L n) := Real.log (boxTilePartFn N (tileSide L n a) β)
  let Z := partitionFunction N L β
  let Zp := ∏ a : TileIdx L n, boxTilePartFn N (tileSide L n a) β
  let S := ∑ a, f a
  have hn : 1 ≤ n := by omega
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hβ₀ : 0 < β := (Real.exp_pos _).trans hβ
  have hβ₁ : 1 ≤ β := (Real.one_le_exp zero_le_one).trans hβ.le
  have hLog := Real.log_nonneg hβ₁
  have hB : 0 ≤ B := by dsimp only [B, D]; positivity
  have he : 0 ≤ e := div_nonneg hLog hn₀.le
  have hZ : 0 < Z := partitionFunction_pos N L β
  have hZp : 0 < Zp := Finset.prod_pos fun a _ => boxTilePartFn_pos N (tileSide L n a) β
  have hV : 0 < V := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩)
  have hv (a : TileIdx L n) : 0 < v a := hn₀.trans_le
    (boxSite_card_scale_le hn (tileSide_ge hn hL a))
  have hVsum : (∑ a, v a) = V := tileSite_volume_sum hn hL
  have hLogProd : Real.log Zp = S :=
    Real.log_prod fun a _ => (boxTilePartFn_pos N (tileSide L n a) β).ne'
  have hZUpper : Real.log Z ≤ S :=
    (Real.log_le_log hZ (partitionFunction_le_tileProduct hn hL (by omega : 1 ≤ N) hβ₀.le)).trans_eq hLogProd
  have hVol : (n : ℝ) ^ 4 * K ≤ V := by
    calc
      _ = ∑ _a : TileIdx L n, (n : ℝ) ^ 4 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, K]
        ring
      _ ≤ ∑ a, v a := by
        apply Finset.sum_le_sum
        intro a _
        have h : n ^ 4 ≤ Fintype.card (BoxSite (tileSide L n a)) :=
          (boxSite_card_bounds (tileSide_ge hn hL a) (tileSide_le_two_mul hn hL a)).1
        have hr : ((n ^ 4 : ℕ) : ℝ) ≤ v a := Nat.cast_le.mpr h
        simpa only [Nat.cast_pow] using hr
      _ = _ := hVsum
  have hPartDiff : S - Real.log Z ≤ B * e * V := by
    have hR := Real.log_le_log (div_pos hZp hZ) hRatio
    rw [Real.log_div hZp.ne' hZ.ne', Real.log_exp] at hR
    rw [← hLogProd]
    exact hR.trans (by
      calc
        B * (n : ℝ) ^ 3 * Real.log β * K = (B * e) * ((n : ℝ) ^ 4 * K) := by
          dsimp only [e]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hVol (mul_nonneg hB he))
  have hOne (a : TileIdx L n) : |f a - v a * p| ≤ M * e * v a := by
    have ha := hTiles a
    change |f a / v a - p| ≤ M * Real.log β / (n : ℝ) at ha
    have hEq : f a / v a - p = (f a - v a * p) / v a := by
      rw [sub_div, mul_comm (v a) p, mul_div_cancel_right₀ _ (hv a).ne']
    rw [hEq, abs_div, abs_of_pos (hv a)] at ha
    exact (div_le_iff₀ (hv a)).mp (by simpa only [e, mul_div_assoc] using ha)
  have hSum : |S - V * p| ≤ M * e * V := by
    have hf : S - V * p = ∑ a, (f a - v a * p) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hVsum]
    rw [hf]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun a _ => hOne a).trans_eq (by rw [← Finset.mul_sum, hVsum])
  have hCalc : Real.log Z / V - p = (Real.log Z - V * p) / V := by
    rw [sub_div, mul_comm V p, mul_div_cancel_right₀ _ hV.ne']
  change |Real.log Z / V - p| ≤ _
  rw [hCalc, abs_div, abs_of_pos hV]
  refine (div_le_iff₀ hV).2 ?_
  have hS₁ := (abs_le.mp hSum).1
  have hS₂ := (abs_le.mp hSum).2
  rw [show (M + B) * Real.log β / (n : ℝ) = (M + B) * e from mul_div_assoc .., abs_le]
  exact ⟨by linarith only [hS₁, hPartDiff], by nlinarith only [hS₂, hZUpper, mul_nonneg (mul_nonneg hB he) hV.le]⟩

end TruthMines.YangMills4DPlaquetteCorrelationLength
