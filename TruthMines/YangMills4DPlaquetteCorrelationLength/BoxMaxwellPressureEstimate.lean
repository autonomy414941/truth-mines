module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TruthMines.YangMills4DPlaquetteCorrelationLength.BoxAxialDispersion
public import TruthMines.YangMills4DPlaquetteCorrelationLength.BoxDispersionIntegral
public import TruthMines.YangMills4DPlaquetteCorrelationLength.BoxGridCornerGap

/-!
# Volume-uniform asymptotics of the native axial Maxwell determinant
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

/-- Four-dimensional volume bounds for mesoscopic rectangles. -/
theorem boxSite_card_bounds {m : Fin 4 → ℕ} {n : ℕ} (hm : ∀ i, n ≤ m i) (hM : ∀ i, m i ≤ 2 * n) :
    n ^ 4 ≤ Fintype.card (BoxSite m) ∧ Fintype.card (BoxSite m) ≤ (2 * n) ^ 4 := by
  rw [boxSite_card]
  constructor
  · calc
      _ = ∏ _i : Fin 4, n := by simp
      _ ≤ _ := Finset.prod_le_prod fun i _ => hm i
  · calc
      _ ≤ ∏ _i : Fin 4, 2 * n := Finset.prod_le_prod fun i _ => hM i
      _ = _ := by simp

theorem boxSite_card_scale_le {m : Fin 4 → ℕ} {n : ℕ} (hn : 0 < n) (hm : ∀ i, n ≤ m i) :
    (n : ℝ) ≤ Fintype.card (BoxSite m) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (n : ℝ) ^ 4 ≤ Fintype.card (BoxSite m) := by
    rw [boxSite_card, Nat.cast_prod]
    calc
      _ = ∏ _i : Fin 4, (n : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => by exact_mod_cast hm i)
  calc
    _ = 1 * (n : ℝ) := by ring
    _ ≤ (n : ℝ) ^ 4 := by
      rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ]
      exact mul_le_mul_of_nonneg_right (one_le_pow₀ hn') (by positivity)
    _ ≤ _ := h₂

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith only [h]

private theorem log_sixteen_le_four : Real.log 16 ≤ 4 := by
  calc
    _ = Real.log ((2 : ℝ) ^ 4) := by norm_num
    _ = 4 * Real.log 2 := by simp [Real.log_pow]
    _ ≤ _ := by linarith only [log_two_le_one]

private theorem boxGrid_dispersion_sample_lower {m : Fin 4 → ℕ} {n : ℕ} (hn : 0 < n)
    (hm : ∀ i, n ≤ m i) (hM : ∀ i, m i ≤ 2 * n) (k : BoxSite m)
    (hk : k ≠ boxRoot m (fun i => hn.trans_le (hm i))) :
    1 / (n : ℝ) ^ 2 ≤ wilsonBoxDispersion (boxGridLow k) := by
  have hi : ∃ i, 0 < (k i).val := by
    by_contra! h
    apply hk
    funext i
    exact Fin.ext (Nat.eq_zero_of_le_zero (h i))
  obtain ⟨i, hi⟩ := hi
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmi : (0 : ℝ) < m i := by exact_mod_cast hn.trans_le (hm i)
  have hmi' : (m i : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hM i
  have hki : (1 : ℝ) ≤ (k i).val := by exact_mod_cast hi
  have hlo : 1 / (2 * (n : ℝ)) ≤ boxGridLow k i :=
    (div_le_div_of_nonneg_left zero_le_one hmi hmi').trans (div_le_div_of_nonneg_right hki hmi.le)
  calc
    _ = 4 * (1 / (2 * (n : ℝ))) ^ 2 := by field_simp; norm_num
    _ ≤ 4 * (boxGridLow k i) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo _) (by positivity)
    _ ≤ _ := wilsonBoxDispersion_coord_lower (boxGridLow_mem (fun j => hn.trans_le (hm j)) k) i

/-- Every finite box sample, including the conventionally zero log at the
origin, lies within a logarithmic envelope under the mesoscopic sizing. -/
theorem abs_log_wilsonBoxDispersion_grid {m : Fin 4 → ℕ} {n : ℕ} (hn : 0 < n)
    (hm : ∀ i, n ≤ m i) (hM : ∀ i, m i ≤ 2 * n) (k : BoxSite m) :
    |Real.log (wilsonBoxDispersion (boxGridLow k))| ≤ 4 * (1 + Real.log n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Real.log_nonneg hn'
  by_cases hk : k = boxRoot m (fun i => hn.trans_le (hm i))
  · subst k
    have hz : boxGridLow (boxRoot m (fun i => hn.trans_le (hm i))) = 0 := by
      funext i
      simp [boxGridLow, boxRoot]
    rw [hz, show wilsonBoxDispersion (0 : Fin 4 → ℝ) = 0 by simp [wilsonBoxDispersion],
      Real.log_zero, abs_zero]
    positivity
  · have heq : wilsonBoxClippedLog n (boxGridLow k) = Real.log (wilsonBoxDispersion (boxGridLow k)) := by
      rw [wilsonBoxClippedLog, max_eq_right (boxGrid_dispersion_sample_lower hn hm hM k hk)]
    rw [← heq, abs_le]
    obtain ⟨h₁, h₂⟩ := wilsonBoxClippedLog_bounds hn (boxGridLow k)
    exact ⟨by linarith only [h₁, hlog], by linarith only [h₂, hlog, log_sixteen_le_four]⟩

/-- Quantitative convergence of the scalar log-dispersion frequency sums,
with the convention `log 0 = 0` at the sole zero mode. -/
theorem wilsonBoxDispersion_grid_integral {m : Fin 4 → ℕ} {n : ℕ} (hn : 0 < n)
    (hm : ∀ i, n ≤ m i) (hM : ∀ i, m i ≤ 2 * n) :
    |(∑ k : BoxSite m, Real.log (wilsonBoxDispersion (boxGridLow k))) /
        (Fintype.card (BoxSite m) : ℝ) - maxwellDispersionIntegral4D| ≤
      20 * (1 + Real.log n) / (n : ℝ) := by
  classical
  let g (k : BoxSite m) := Real.log (wilsonBoxDispersion (boxGridLow k))
  let f (k : BoxSite m) := wilsonBoxClippedLog n (boxGridLow k)
  let z := boxRoot m (fun i => hn.trans_le (hm i))
  let V : ℝ := Fintype.card (BoxSite m)
  let J := ∫ x in Set.Icc (0 : Fin 4 → ℝ) 1, wilsonBoxClippedLog n x
  let e := (1 + Real.log n) / (n : ℝ)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn'
  have hlog := Real.log_nonneg hn'
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hV_ge : (n : ℝ) ≤ V := boxSite_card_scale_le hn hm
  have hV : 0 < V := hn₀.trans_le hV_ge
  have hz : boxGridLow z = 0 := by
    funext i
    simp [z, boxGridLow, boxRoot]
  have hZero : wilsonBoxDispersion (boxGridLow z) = 0 := by
    rw [hz]
    simp [wilsonBoxDispersion]
  have hg : g z = 0 := by simp [g, hZero]
  have hf : f z = -2 * Real.log n := by
    dsimp only [f]
    rw [wilsonBoxClippedLog, hZero, max_eq_left (by positivity), one_div, Real.log_inv, Real.log_pow,
      Nat.cast_ofNat]
    ring
  have hS :
      (∑ k : BoxSite m, g k) = (∑ k : BoxSite m, f k) + 2 * Real.log n := by
    have hG := Finset.add_sum_erase Finset.univ g (Finset.mem_univ z)
    have hF := Finset.add_sum_erase Finset.univ f (Finset.mem_univ z)
    rw [hg, zero_add] at hG
    rw [hf] at hF
    have hgf : (∑ k ∈ Finset.univ.erase z, g k) = ∑ k ∈ Finset.univ.erase z, f k := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [g, f, wilsonBoxClippedLog,
        max_eq_right (boxGrid_dispersion_sample_lower hn hm hM k (Finset.mem_erase.mp hk).1)]
    linarith only [hG, hF, hgf]
  obtain ⟨hI₀, hI₁⟩ := wilsonBoxDispersion_clipping hn
  obtain ⟨hJ₀, hJ₁⟩ := boxGridIntegral_sub_lower hn hm (wilsonBoxClippedLog n)
    (continuous_wilsonBoxClippedLog hn) (monotoneOn_wilsonBoxClippedLog hn)
    (by linarith only [hlog] : -2 * Real.log n ≤ 4)
    (fun x _ =>
      let h := wilsonBoxClippedLog_bounds hn x
      ⟨h.1, h.2.trans log_sixteen_le_four⟩)
  have hJ' : J - (∑ k, f k) / V ≤ 16 * e := by
    refine hJ₁.trans ?_
    dsimp only [e]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hn₀.le
    linarith only [hlog]
  have hI' : J - maxwellDispersionIntegral4D ≤ 2 * e := by
    dsimp only [e]
    rw [← mul_div_assoc]
    exact hI₁
  have hR₀ : 0 ≤ (2 * Real.log n) / V := by positivity
  have hR : (2 * Real.log n) / V ≤ 2 * e :=
    (div_le_div_of_nonneg_left (by positivity) hn₀ hV_ge).trans (by
      dsimp only [e]
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hn₀.le
      linarith)
  change |(∑ k, g k) / V - maxwellDispersionIntegral4D| ≤ _
  rw [hS, add_div, abs_le]
  rw [show 20 * (1 + Real.log n) / (n : ℝ) = 20 * e by simp only [e, mul_div_assoc]]
  exact ⟨by linarith only [hR₀, hI₀, hJ', he], by linarith only [hI', hR, hJ₀, he]⟩

/-- The scalar tensor spectrum is sampled at the actual open-box grid. -/
theorem boxScalarModeTotal_eq_dispersion_grid {m : Fin 4 → ℕ} (hm : ∀ i, 0 < m i)
    (k : BoxSite (boxCellSide m ∅)) :
    boxCellModeTotal m hm ∅ k = wilsonBoxDispersion (boxGridLow (boxEmptyCellEquiv m k)) := by
  rw [boxCellModeTotal, wilsonBoxDispersion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [boxCoordinateModeValue_formula]
  have h := congrArg (fun x : BoxSite m => (x i).val) (boxEmptyCellEquiv_apply k)
  change ((boxEmptyCellEquiv m k) i).val = (k i).val at h
  have hs : Real.pi * ((k i).val : ℝ) / (2 * (m i : ℝ)) =
      Real.pi * (((k i).val : ℝ) / (m i : ℝ)) / 2 := by
    have hmi : (m i : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (hm i))
    field_simp
  simp [boxGridLow, h, hs]

/-- Actual open-box Maxwell log determinant in the native site grid. -/
theorem boxNativeAxialMaxwell_logdet_grid {m : Fin 4 → ℕ} (hm : ∀ i, 0 < m i) :
    let f (k : BoxSite m) := Real.log (wilsonBoxDispersion (boxGridLow k))
    Real.log (boxNativeAxialMaxwellMatrix m).det =
      Real.log (Fintype.card (BoxSite m) : ℝ) + 2 * (∑ k : BoxSite m, f k) -
        ∑ a : Fin 4, ∑ k ∈ Finset.univ.filter (fun k : BoxSite m => (k a).val = 0), f k := by
  intro f
  let e := boxEmptyCellEquiv m
  have hFill (a : Fin 4) (k : BoxSite (boxCellSide m ∅)) : (e k a).val = (k a).val := rfl
  have hFace (a : Fin 4) :
      (∑ k ∈ Finset.univ.filter (fun k : BoxSite (boxCellSide m ∅) => (k a).val = 0), f (e k)) =
        ∑ k ∈ Finset.univ.filter (fun k : BoxSite m => (k a).val = 0), f k := by
    rw [Finset.sum_filter, Finset.sum_filter]
    simp only [← hFill a]
    exact e.sum_comp (fun k => if (k a).val = 0 then f k else 0)
  rw [boxNativeAxialMaxwell_logdet_scalar_faces m hm]
  simp_rw [boxScalarModeTotal_eq_dispersion_grid hm]
  change Real.log _ + 2 * (∑ k, f (e k)) - (∑ a, ∑ k ∈
    Finset.univ.filter (fun k : BoxSite (boxCellSide m ∅) => (k a).val = 0), f (e k)) = _
  simp_rw [hFace]
  rw [e.sum_comp f]

/-- Uniform finite-size correction of the axial Maxwell constant on all
mesoscopic rectangles of bounded aspect ratio. -/
theorem boxNativeAxialMaxwell_pressure_estimate {m : Fin 4 → ℕ} {n : ℕ} (hn : 0 < n)
    (hm : ∀ i, n ≤ m i) (hM : ∀ i, m i ≤ 2 * n) :
    |Real.log (boxNativeAxialMaxwellMatrix m).det / (Fintype.card (BoxSite m) : ℝ) -
      2 * maxwellDispersionIntegral4D| ≤ 64 * (1 + Real.log n) / (n : ℝ) := by
  classical
  let V : ℝ := Fintype.card (BoxSite m)
  let e := (1 + Real.log n) / (n : ℝ)
  let f (k : BoxSite m) := Real.log (wilsonBoxDispersion (boxGridLow k))
  let F (a : Fin 4) := Finset.univ.filter (fun k : BoxSite m => (k a).val = 0)
  let S := ∑ k : BoxSite m, f k
  let T := ∑ a : Fin 4, ∑ k ∈ F a, f k
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn'
  have hlog := Real.log_nonneg hn'
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hV_ge : (n : ℝ) ≤ V := boxSite_card_scale_le hn hm
  have hV : 0 < V := hn₀.trans_le hV_ge
  have hV_le : V ≤ (2 * (n : ℝ)) ^ 4 := by
    have hc : V ≤ (((2 * n) ^ 4 : ℕ) : ℝ) := Nat.cast_le.mpr (boxSite_card_bounds hm hM).2
    push_cast at hc
    exact hc
  have hlogV : 0 ≤ Real.log V := Real.log_nonneg (hn'.trans hV_ge)
  have hlogV' : Real.log V ≤ 4 * (1 + Real.log n) := by
    have hl := Real.log_le_log hV hV_le
    rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) hn₀.ne'] at hl
    linarith only [hl, log_two_le_one]
  have hV' : Real.log V / V ≤ 4 * e := by
    refine (div_le_div_of_nonneg_left hlogV hn₀ hV_ge).trans ?_
    dsimp only [e]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlogV' hn₀.le
  have hFcard (a : Fin 4) : ((F a).card : ℝ) ≤ V / (n : ℝ) := by
    let v : Fin (m a) := ⟨0, hn.trans_le (hm a)⟩
    have heq : F a = Finset.univ.filter (fun k : BoxSite m => k a = v) := by
      ext k
      simp [F, Fin.ext_iff, v]
    rw [heq, card_boxGridFace_real]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn₀ (by exact_mod_cast hm a)
  have hT : |T| ≤ 16 * V * e := by
    have hpoint (k : BoxSite m) : |f k| ≤ 4 * (1 + Real.log n) :=
      abs_log_wilsonBoxDispersion_grid hn hm hM k
    have hEach (a : Fin 4) : |∑ k ∈ F a, f k| ≤ V / (n : ℝ) * (4 * (1 + Real.log n)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun k _ => hpoint k).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hFcard a) (by positivity))
    calc
      _ ≤ ∑ a : Fin 4, |∑ k ∈ F a, f k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin 4, V / (n : ℝ) * (4 * (1 + Real.log n)) := Finset.sum_le_sum fun a _ => hEach a
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, e]
        ring
  have hT' : |T / V| ≤ 16 * e := by
    rw [abs_div, abs_of_pos hV]
    exact (div_le_iff₀ hV).2 (hT.trans_eq (by ring))
  have hS : |S / V - maxwellDispersionIntegral4D| ≤ 20 * e := by
    rw [show 20 * e = 20 * (1 + Real.log n) / (n : ℝ) by simp only [e, mul_div_assoc]]
    exact wilsonBoxDispersion_grid_integral hn hm hM
  rw [boxNativeAxialMaxwell_logdet_grid (fun i => hn.trans_le (hm i))]
  rw [show 64 * (1 + Real.log n) / (n : ℝ) = 64 * e by simp only [e, mul_div_assoc]]
  change |(Real.log V + 2 * S - T) / V - 2 * maxwellDispersionIntegral4D| ≤ 64 * e
  rw [sub_div, add_div, mul_div_assoc, abs_le]
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hS
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp hT'
  have hv₀ : 0 ≤ Real.log V / V := div_nonneg hlogV hV.le
  exact ⟨by linarith only [hs₁, ht₂, hv₀, he], by linarith only [hs₂, ht₁, hV', he]⟩

/-- The four-dimensional bulk axial Maxwell constant of Chatterjee's
Eq. (2.3) and Brennecke's Theorem 2, Eq. (14). For cubes, reversing the
axis enumeration takes the present tree to the tree in Brennecke Eq. (3). -/
theorem tendsto_openBox_axialMaxwell_bulk4D :
    Tendsto (fun n : ℕ =>
      -Real.log (boxNativeAxialMaxwellMatrix (fun _ : Fin 4 => n)).det / (2 * (n : ℝ) ^ 4))
      atTop (𝓝 (-maxwellDispersionIntegral4D)) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
  have hsum : Tendsto (fun x : ℝ => (1 + Real.log x) / x) atTop (𝓝 0) := by
    simpa only [add_div, one_div, zero_add] using (tendsto_inv_atTop_zero.add hlog)
  have hreal : Tendsto (fun x : ℝ => 32 * (1 + Real.log x) / x) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (32 : ℝ)) atTop (𝓝 32)).mul hsum)
  have hnat := hreal.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hnat.eventually (Iio_mem_nhds hε))
  refine ⟨max k 1, fun n hn => ?_⟩
  have hn1 : 0 < n := (lt_of_lt_of_le zero_lt_one (le_max_right k 1)).trans_le hn
  let q := Real.log (boxNativeAxialMaxwellMatrix (fun _ : Fin 4 => n)).det
  have hV : (Fintype.card (BoxSite (fun _ : Fin 4 => n)) : ℝ) = (n : ℝ) ^ 4 := by
    rw [boxSite_card]
    simp
  have h := boxNativeAxialMaxwell_pressure_estimate (m := fun _ : Fin 4 => n) hn1
    (fun _ => le_rfl) (fun _ => by omega)
  rw [hV] at h
  rw [Real.dist_eq]
  change |-q / (2 * (n : ℝ) ^ 4) - -maxwellDispersionIntegral4D| < ε
  rw [show -q / (2 * (n : ℝ) ^ 4) - -maxwellDispersionIntegral4D =
      -(q / (n : ℝ) ^ 4 - 2 * maxwellDispersionIntegral4D) / 2 by ring,
    abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)).trans_lt (by
    have ht := hk n ((le_max_left k 1).trans hn)
    change 32 * (1 + Real.log n) / (n : ℝ) < ε at ht
    convert ht using 1; ring)

end TruthMines.YangMills4DPlaquetteCorrelationLength
