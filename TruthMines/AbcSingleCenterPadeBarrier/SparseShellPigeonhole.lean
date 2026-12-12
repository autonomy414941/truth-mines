import TruthMines.NumberFieldSubexponentialAbc.MinkowskiShellAndGenerators

/-!
# Selective-Coordinate Sparse Adelic Pigeonhole over Algebraic Number Fields

Refines `exists_shell_pigeonhole` by bucketing fractional-part rounding residuals only on an active
coordinate subset `S_act`, replacing `μ ^ r_gen` by `μ ^ S_act.card`.
-/

set_option autoImplicit false

namespace TruthMines.AbcSingleCenterPadeBarrier

open scoped Classical Finset BigOperators NumberField
open TruthMines.NumberFieldSubexponentialAbc

/-! ## Section 3: Selective-Coordinate Sparse Adelic Pigeonhole -/

/-- When `2 * μ * J * (e ℓ).natAbs < A`, the nearest-integer exponent
`f j ℓ = ⌊(e ℓ : ℝ) * (j / A) + 1 / 2⌋` vanishes on `j ∈ [1, J]` and its rounding residual
`p_err j ℓ = f j ℓ - (e ℓ : ℝ) * (j / A)` satisfies `|p_err j ℓ| ≤ 1 / (2 * μ)` without any
fractional-part bucketing. -/
lemma inactive_p_err_abs_le {r_gen A J μ : ℕ} (hA : 0 < A) (hμ : 1 ≤ μ)
    (e : Fin r_gen → ℤ) {j : ℕ} (hj : j ∈ Finset.Icc 1 J) {ℓ : Fin r_gen}
    (hsmall : 2 * μ * J * (e ℓ).natAbs < A) :
    let f_val : ℤ := ⌊(e ℓ : ℝ) * ((j : ℝ) / (A : ℝ)) + 1 / 2⌋
    let p_val : ℝ := (f_val : ℝ) - (e ℓ : ℝ) * ((j : ℝ) / (A : ℝ))
    |p_val| ≤ 1 / (2 * (μ : ℝ)) := by
  intro f_val p_val
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hμ_ge1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := zero_lt_one.trans_le hμ_ge1
  have hj_le : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hsmall_r :
      2 * (μ : ℝ) * (J : ℝ) * ((e ℓ).natAbs : ℝ) < (A : ℝ) := by
    exact_mod_cast hsmall
  set t : ℝ := (e ℓ : ℝ) * ((j : ℝ) / (A : ℝ))
  have ht_abs_lt : |t| < 1 / (2 * (μ : ℝ)) := by
    dsimp only [t]
    rw [abs_mul, abs_div, abs_of_nonneg hj_nn, abs_of_pos hA_pos]
    have he_abs : |(e ℓ : ℝ)| = ((e ℓ).natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [he_abs, ← mul_div_assoc, div_lt_div_iff₀ hA_pos (by positivity)]
    have hm : ((e ℓ).natAbs : ℝ) * (j : ℝ) ≤ ((e ℓ).natAbs : ℝ) * (J : ℝ) :=
      mul_le_mul_of_nonneg_left hj_le (Nat.cast_nonneg _)
    nlinarith
  have hinv_le_half : 1 / (2 * (μ : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have ht_bounds : -1 / 2 < t ∧ t < 1 / 2 := by
    have hlt : |t| < 1 / 2 := ht_abs_lt.trans_le hinv_le_half
    have hab := abs_lt.mp hlt
    exact ⟨by linarith, hab.2⟩
  have hf0 : f_val = 0 := by
    dsimp only [f_val]
    change ⌊t + 1 / 2⌋ = 0
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨by linarith [ht_bounds.1], by linarith [ht_bounds.2]⟩
  have hp_eq : p_val = -t := by
    dsimp only [p_val]
    rw [hf0, Int.cast_zero, zero_sub]
  rw [hp_eq, abs_neg]
  exact ht_abs_lt.le

/-- **Selective-Coordinate Sparse Adelic Pigeonhole Theorem over `K`**:
Refines `exists_shell_pigeonhole` by bucketing fractional-part rounding errors only on an active
generator subset `S_act ⊆ Finset.univ`, reducing the fractional-part bucket factor from `μ ^ r_gen`
to `μ ^ S_act.card` whenever inactive coordinates satisfy `|p_err j ℓ| ≤ 1 / (2 * μ)` on `[1, J]`. -/
theorem exists_sparse_shell_pigeonhole {K : Type*} [Field K] [NumberField K]
    {r_gen : ℕ} (g : Fin r_gen → 𝓞 K) (hg_ne : ∀ ℓ : Fin r_gen, g ℓ ≠ 0)
    {J μ : ℕ} (hJ : 1 ≤ J) (hμ : 1 ≤ μ)
    (f : ℕ → Fin r_gen → ℤ) (p_err : ℕ → Fin r_gen → ℝ)
    (hp_err : ∀ j ∈ Finset.Icc 1 J, ∀ ℓ : Fin r_gen,
      -1 / 2 < p_err j ℓ ∧ p_err j ℓ ≤ 1 / 2)
    (S_act : Finset (Fin r_gen))
    (hp_inactive : ∀ j ∈ Finset.Icc 1 J, ∀ ℓ : Fin r_gen,
      ℓ ∉ S_act → |p_err j ℓ| ≤ 1 / (2 * (μ : ℝ)))
    (S_fin : Finset (NumberField.FinitePlace K)) (e_fin : NumberField.FinitePlace K → ℕ)
    (hg_unit : ∀ v ∈ S_fin, ∀ ℓ : Fin r_gen, v ((g ℓ : 𝓞 K) : K) = 1)
    (g_arch : NumberField.InfinitePlace K → ℝ) (hg_nn : ∀ w, 0 ≤ g_arch w)
    {L_bound : ℝ} (hL_one : 1 ≤ L_bound)
    (hL_log : ∀ j ∈ Finset.Icc 1 J, ∀ w : NumberField.InfinitePlace K,
      0 < g_arch w →
        |Real.log (w (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f j ℓ)))| ≤ L_bound)
    {R_box : ℕ} (hR_pos : 1 ≤ R_box)
    (hG_gt :
      (Module.finrank ℚ K : ℝ) * Real.log (2 * (shellArchFactor K * (R_box : ℝ))) <
        (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
          ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w) :
    let B_arch : ℝ := shellArchFactor K * (R_box : ℝ)
    let δ_fin : NumberField.FinitePlace K → ℝ :=
      fun v => (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v))⁻¹
    let G_tot : ℝ :=
      (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
        ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w
    ∃ (Jset : Finset ℕ) (ρ_map : ℕ → 𝓞 K),
      Jset.Nonempty ∧
      Jset ⊆ Finset.Icc 1 J ∧
      (J : ℝ) * ((R_box : ℝ) ^ (Module.finrank ℚ K)) ≤
        (Jset.card : ℝ) *
          ((μ : ℝ) ^ S_act.card * ((544 * (L_bound + 2)) ^ (Module.finrank ℚ K)) *
            Real.exp G_tot) ∧
      (∀ j ∈ Jset, ρ_map j ≠ 0) ∧
      (∀ j ∈ Jset, ∀ w : NumberField.InfinitePlace K,
        w ((ρ_map j : 𝓞 K) : K) ≤ B_arch) ∧
      (∀ j₁ ∈ Jset, ∀ j₂ ∈ Jset, ∀ ℓ : Fin r_gen,
        |p_err j₁ ℓ - p_err j₂ ℓ| ≤ 1 / (μ : ℝ)) ∧
      (∀ j₁ ∈ Jset, ∀ j₂ ∈ Jset, ∀ v ∈ S_fin,
        v (((ρ_map j₁ : 𝓞 K) : K) *
            (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f j₁ ℓ - f j₂ ℓ)) -
          ((ρ_map j₂ : 𝓞 K) : K)) ≤ δ_fin v) ∧
      (∀ j₁ ∈ Jset, ∀ j₂ ∈ Jset, ∀ w : NumberField.InfinitePlace K,
        0 < g_arch w →
          w ((((ρ_map j₁ : 𝓞 K) : K) *
              (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f j₁ ℓ - f j₂ ℓ))) /
            ((ρ_map j₂ : 𝓞 K) : K) - 1) ≤ Real.exp (-g_arch w)) := by
  intro B_arch δ_fin G_tot
  obtain ⟨B_shell, hcard_shell, hB_ge3, hα_ne, hw_bounds⟩ :=
    exists_integer_basis_shell (K := K) hR_pos
  have hB_pos : 0 < B_arch := by linarith
  let Q₀ : Ideal (𝓞 K) := ∏ v ∈ S_fin, v.maximalIdeal.asIdeal ^ (e_fin v)
  have hQ₀_norm :
      Ideal.absNorm Q₀ =
        ∏ v ∈ S_fin, (Ideal.absNorm v.maximalIdeal.asIdeal) ^ (e_fin v) := by
    dsimp only [Q₀]
    rw [map_prod]
    refine Finset.prod_congr rfl fun v _ => map_pow _ _ _
  have hQ₀_pos : 0 < Ideal.absNorm Q₀ := by
    rw [hQ₀_norm]
    refine Finset.prod_pos fun v _ => pow_pos ?_ _
    exact zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
  have hQ₀_fin : Finite (𝓞 K ⧸ Q₀) :=
    (Ideal.absNorm_ne_zero_iff Q₀).mp hQ₀_pos.ne'
  have hcard_Q₀ : Nat.card (𝓞 K ⧸ Q₀) = Ideal.absNorm Q₀ :=
    (Submodule.cardQuot_apply Q₀).symm
  let equiv_Q₀ : (𝓞 K ⧸ Q₀) ≃ Fin (Ideal.absNorm Q₀) := by
    let _ : Finite (𝓞 K ⧸ Q₀) := hQ₀_fin
    exact hcard_Q₀ ▸ Finite.equivFin (𝓞 K ⧸ Q₀)
  have hex_umod : ∀ ℓ : Fin r_gen, ∃ u : (𝓞 K ⧸ Q₀)ˣ,
      (u : 𝓞 K ⧸ Q₀) = Ideal.Quotient.mk Q₀ (g ℓ) :=
    fun ℓ => exists_quotient_unit_of_finitePlace_eq_one S_fin e_fin
      (fun v hv => hg_unit v hv ℓ)
  choose u_mod hu_mod using hex_umod
  let κ : NumberField.InfinitePlace K → ℝ := fun w => 4 * Real.exp (g_arch w)
  let I_mag : NumberField.InfinitePlace K → Finset ℤ :=
    fun w => Finset.Icc
      ⌊κ w * (Real.log B_arch - L_bound - 2)⌋
      ⌊κ w * (Real.log B_arch + L_bound + 2)⌋
  let I_arg : NumberField.InfinitePlace K → Finset ℤ :=
    fun w =>
      if w.IsReal then ({0, ⌊κ w * Real.pi⌋} : Finset ℤ)
      else Finset.Icc ⌊-4 * κ w⌋ ⌊4 * κ w⌋
  let polarBox : NumberField.InfinitePlace K → Finset (ℤ × ℤ) :=
    fun w => if 0 < g_arch w then I_mag w ×ˢ I_arg w else ({(0, 0)} : Finset (ℤ × ℤ))
  let errBox : Fin r_gen → Finset ℤ :=
    fun ℓ => if ℓ ∈ S_act then Finset.Ico (0 : ℤ) (μ : ℤ) else ({0} : Finset ℤ)
  let ξ_val : ℕ → 𝓞 K → K :=
    fun j α => ((α : 𝓞 K) : K) * ∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f j ℓ)
  have hξ_ne : ∀ j (α : 𝓞 K), α ≠ 0 → ξ_val j α ≠ 0 := by
    intro j α hα
    refine mul_ne_zero (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hα) ?_
    refine Finset.prod_ne_zero_iff.mpr fun ℓ _ => ?_
    exact zpow_ne_zero _ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne ℓ))
  let Φ_res : ℕ × 𝓞 K → Fin (Ideal.absNorm Q₀) :=
    fun p => equiv_Q₀ (Ideal.Quotient.mk Q₀ p.2 *
      ∏ ℓ : Fin r_gen, (((u_mod ℓ) ^ (f p.1 ℓ) : (𝓞 K ⧸ Q₀)ˣ) : 𝓞 K ⧸ Q₀))
  let Φ_arch : ℕ × 𝓞 K → (NumberField.InfinitePlace K → ℤ × ℤ) :=
    fun p w =>
      if 0 < g_arch w then
        (⌊κ w * Real.log (w (ξ_val p.1 p.2))⌋,
         ⌊κ w * Complex.arg (w.embedding (ξ_val p.1 p.2))⌋)
      else (0, 0)
  let Φ_err : ℕ × 𝓞 K → (Fin r_gen → ℤ) :=
    fun p ℓ => if ℓ ∈ S_act then ⌊(μ : ℝ) * (1 / 2 - p_err p.1 ℓ)⌋ else 0
  let BucketSet :=
    (Finset.univ : Finset (Fin (Ideal.absNorm Q₀))) ×ˢ
      (Fintype.piFinset polarBox ×ˢ Fintype.piFinset errBox)
  let Φ := fun p : ℕ × 𝓞 K => (Φ_res p, (Φ_arch p, Φ_err p))
  let Domain : Finset (ℕ × 𝓞 K) := Finset.Icc 1 J ×ˢ B_shell
  have hΦ_maps : ∀ p ∈ Domain, Φ p ∈ BucketSet := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hj_mem, hα_mem⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · refine Fintype.mem_piFinset.mpr fun w => ?_
      dsimp only [Φ, Φ_arch, polarBox]
      by_cases hgw : 0 < g_arch w
      · simp only [hgw, ↓reduceIte, Finset.mem_product]
        have hκ_pos : 0 < κ w := by dsimp only [κ]; positivity
        constructor
        · dsimp only [I_mag]
          rw [Finset.mem_Icc]
          have hwα := hw_bounds p.2 hα_mem w
          have hwα_pos : 0 < w ((p.2 : 𝓞 K) : K) := by linarith
          have hΓ_pos : 0 < w (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p.1 ℓ)) := by
            refine NumberField.InfinitePlace.pos_iff.mpr ?_
            refine Finset.prod_ne_zero_iff.mpr fun ℓ _ => ?_
            exact zpow_ne_zero _ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne ℓ))
          have hlog_ξ :
              Real.log (w (ξ_val p.1 p.2)) =
                Real.log (w ((p.2 : 𝓞 K) : K)) +
                  Real.log (w (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p.1 ℓ))) := by
            dsimp only [ξ_val]
            rw [map_mul, Real.log_mul hwα_pos.ne' hΓ_pos.ne']
          have hlog_α_low : Real.log B_arch - 2 ≤ Real.log (w ((p.2 : 𝓞 K) : K)) := by
            have h1 := Real.log_le_log (by positivity) hwα.1
            rw [Real.log_div hB_pos.ne' (by norm_num)] at h1
            have h3 := log_three_lt_two
            linarith
          have hlog_α_up : Real.log (w ((p.2 : 𝓞 K) : K)) ≤ Real.log B_arch :=
            Real.log_le_log hwα_pos hwα.2
          have hlog_Γ := abs_le.mp (hL_log p.1 hj_mem w hgw)
          constructor
          · exact Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hκ_pos.le)
          · exact Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hκ_pos.le)
        · dsimp only [I_arg]
          by_cases hw_real : w.IsReal
          · simp only [hw_real, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
            set r : ℝ := w.embedding_of_isReal hw_real (ξ_val p.1 p.2)
            have hr_eq : (r : ℂ) = w.embedding (ξ_val p.1 p.2) :=
              NumberField.InfinitePlace.embedding_of_isReal_apply hw_real _
            rw [← hr_eq]
            by_cases hr_nn : 0 ≤ r
            · left
              rw [Complex.arg_ofReal_of_nonneg hr_nn, mul_zero, Int.floor_zero]
            · right
              rw [Complex.arg_ofReal_of_neg (lt_of_not_ge hr_nn)]
          · simp only [hw_real, ↓reduceIte, Finset.mem_Icc]
            have harg1 : -4 ≤ Complex.arg (w.embedding (ξ_val p.1 p.2)) := by
              have h1 := Complex.neg_pi_lt_arg (w.embedding (ξ_val p.1 p.2))
              have h2 := Real.pi_lt_four
              linarith
            have harg2 : Complex.arg (w.embedding (ξ_val p.1 p.2)) ≤ 4 :=
              (Complex.arg_le_pi _).trans Real.pi_lt_four.le
            constructor
            · exact Int.floor_mono (by nlinarith [hκ_pos, harg1, harg2])
            · exact Int.floor_mono (by nlinarith [hκ_pos, harg1, harg2])
      · simp only [hgw, ↓reduceIte, Finset.mem_singleton]
    · refine Fintype.mem_piFinset.mpr fun ℓ => ?_
      dsimp only [Φ, Φ_err, errBox]
      by_cases hℓ : ℓ ∈ S_act
      · simp only [hℓ, ↓reduceIte, Finset.mem_Ico]
        have hp := hp_err p.1 hj_mem ℓ
        have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hμ)
        refine ⟨Int.floor_nonneg.mpr (by nlinarith), ?_⟩
        rw [Int.floor_lt]
        push_cast
        nlinarith
      · simp only [hℓ, ↓reduceIte, Finset.mem_singleton]
  have hpolar_card :
      ∀ w : NumberField.InfinitePlace K,
        ((polarBox w).card : ℝ) ≤
          (544 * (L_bound + 2)) * Real.exp ((w.mult : ℝ) * g_arch w) := by
    intro w
    dsimp only [polarBox]
    by_cases hgw : 0 < g_arch w
    · simp only [hgw, ↓reduceIte, Finset.card_product, Nat.cast_mul]
      have hexp_ge1 : 1 ≤ Real.exp (g_arch w) := Real.one_le_exp (hg_nn w)
      have hκ_eq : κ w = 4 * Real.exp (g_arch w) := rfl
      have hmag_le : ((I_mag w).card : ℝ) ≤ 16 * (L_bound + 2) * Real.exp (g_arch w) := by
        dsimp only [I_mag]
        have huv : κ w * (Real.log B_arch - L_bound - 2) ≤
            κ w * (Real.log B_arch + L_bound + 2) := by
          have hκ_nn : 0 ≤ κ w := by rw [hκ_eq]; positivity
          nlinarith
        have hc := card_Icc_floor_le huv
        rw [hκ_eq] at hc
        nlinarith
      dsimp only [I_arg]
      by_cases hw_real : w.IsReal
      · simp only [hw_real, ↓reduceIte]
        have hmult1 : w.mult = 1 := hw_real.mult_eq_one
        rw [hmult1, Nat.cast_one, one_mul]
        have harg_le : (({0, ⌊κ w * Real.pi⌋} : Finset ℤ).card : ℝ) ≤ 2 := by
          have hnat : ({0, ⌊κ w * Real.pi⌋} : Finset ℤ).card ≤ 2 :=
            (Finset.card_insert_le _ _).trans (by simp)
          exact_mod_cast hnat
        have hmul := mul_le_mul hmag_le harg_le (Nat.cast_nonneg _) (by positivity)
        nlinarith [Real.exp_pos (g_arch w)]
      · simp only [hw_real, ↓reduceIte]
        have hw_comp : w.IsComplex :=
          (NumberField.InfinitePlace.not_isReal_iff_isComplex).mp hw_real
        have hmult2 : w.mult = 2 := hw_comp.mult_eq_two
        rw [hmult2, Nat.cast_ofNat]
        have huv_arg : -4 * κ w ≤ 4 * κ w := by
          have : 0 < κ w := by rw [hκ_eq]; positivity
          linarith
        have hc_arg := card_Icc_floor_le huv_arg
        rw [hκ_eq] at hc_arg
        have harg_le : ((Finset.Icc ⌊-4 * κ w⌋ ⌊4 * κ w⌋).card : ℝ) ≤
            34 * Real.exp (g_arch w) := by
          rw [hκ_eq]
          linarith
        have hmul := mul_le_mul hmag_le harg_le (Nat.cast_nonneg _) (by positivity)
        have hexp2 : Real.exp (g_arch w) * Real.exp (g_arch w) = Real.exp (2 * g_arch w) := by
          rw [← Real.exp_add]
          ring_nf
        nlinarith [Real.exp_pos (2 * g_arch w)]
    · simp only [hgw, ↓reduceIte, Finset.card_singleton, Nat.cast_one]
      have hexp_ge1 : 1 ≤ Real.exp ((w.mult : ℝ) * g_arch w) :=
        Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (hg_nn w))
      nlinarith
  have herrBox_card : (Fintype.piFinset errBox).card = μ ^ S_act.card := by
    rw [Fintype.card_piFinset]
    have hpt : ∀ ℓ : Fin r_gen, (errBox ℓ).card = if ℓ ∈ S_act then μ else 1 := by
      intro ℓ
      dsimp only [errBox]
      by_cases hℓ : ℓ ∈ S_act
      · simp [hℓ, Int.card_Ico]
      · simp [hℓ]
    simp_rw [hpt]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hfilt : (Finset.univ.filter (fun ℓ : Fin r_gen => ℓ ∈ S_act)) = S_act := by
      ext ℓ
      simp
    rw [hfilt]
  have hBucket_le :
      (BucketSet.card : ℝ) ≤
        (μ : ℝ) ^ S_act.card * ((544 * (L_bound + 2)) ^ (Module.finrank ℚ K)) * Real.exp G_tot := by
    dsimp only [BucketSet]
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      Fintype.card_piFinset, herrBox_card]
    push_cast
    have hQ₀_exp :
        (Ideal.absNorm Q₀ : ℝ) =
          Real.exp (∑ v ∈ S_fin,
            (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
      rw [hQ₀_norm, Real.exp_sum]
      push_cast
      refine Finset.prod_congr rfl fun v _ => ?_
      have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        exact_mod_cast
          (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
      rw [mul_comm (e_fin v : ℝ), Real.exp_mul, Real.exp_log hN_pos, Real.rpow_natCast]
    have hpolar_prod :
        (∏ w : NumberField.InfinitePlace K, ((polarBox w).card : ℝ)) ≤
          ((544 * (L_bound + 2)) ^ (Module.finrank ℚ K)) *
            Real.exp (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w) := by
      calc
        (∏ w : NumberField.InfinitePlace K, ((polarBox w).card : ℝ))
          ≤ ∏ w : NumberField.InfinitePlace K,
              ((544 * (L_bound + 2)) * Real.exp ((w.mult : ℝ) * g_arch w)) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun w _ => hpolar_card w)
        _ = ((544 * (L_bound + 2)) ^ (Fintype.card (NumberField.InfinitePlace K))) *
              Real.exp (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
        _ ≤ ((544 * (L_bound + 2)) ^ (Module.finrank ℚ K)) *
              Real.exp (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w) := by
            have hcard_inf : Fintype.card (NumberField.InfinitePlace K) ≤ Module.finrank ℚ K := by
              calc
                Fintype.card (NumberField.InfinitePlace K)
                  = ∑ _u : NumberField.InfinitePlace K, 1 := by
                      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
                _ ≤ ∑ u : NumberField.InfinitePlace K, u.mult :=
                      Finset.sum_le_sum fun u _ => NumberField.InfinitePlace.mult_pos
                _ = Module.finrank ℚ K := NumberField.InfinitePlace.sum_mult_eq
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by linarith) hcard_inf) (Real.exp_pos _).le
    rw [hQ₀_exp]
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpolar_prod (pow_nonneg (Nat.cast_nonneg μ) S_act.card))
      (Real.exp_pos (∑ v ∈ S_fin,
        (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))).le
    have hrhs_eq :
        Real.exp (∑ v ∈ S_fin,
            (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) *
          ((((544 * (L_bound + 2)) ^ (Module.finrank ℚ K)) *
            Real.exp (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w)) *
            (μ : ℝ) ^ S_act.card) =
        (μ : ℝ) ^ S_act.card * ((544 * (L_bound + 2)) ^ (Module.finrank ℚ K)) * Real.exp G_tot := by
      dsimp only [G_tot]
      rw [Real.exp_add]
      ring
    linarith
  have hDom_card : Domain.card = J * R_box ^ (Module.finrank ℚ K) := by
    dsimp only [Domain]
    rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, hcard_shell]
  have hDom_pos : 0 < Domain.card := by
    rw [hDom_card]
    exact mul_pos hJ (pow_pos hR_pos _)
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hDom_pos
  have hBucket_ne : BucketSet.Nonempty := ⟨Φ p₀, hΦ_maps p₀ hp₀⟩
  obtain ⟨b_win, _, hb_max⟩ :=
    Finset.exists_max_image BucketSet (fun b => ({p ∈ Domain | Φ p = b}).card) hBucket_ne
  let Fiber := Domain.filter fun p => Φ p = b_win
  have hDom_le_mul : Domain.card ≤ BucketSet.card * Fiber.card := by
    rw [Finset.card_eq_sum_card_fiberwise hΦ_maps]
    calc
      ∑ b ∈ BucketSet, ({p ∈ Domain | Φ p = b}).card
        ≤ ∑ _b ∈ BucketSet, Fiber.card := Finset.sum_le_sum fun b hb => hb_max b hb
      _ = BucketSet.card * Fiber.card := by
          rw [Finset.sum_const, smul_eq_mul]
  have hFiber_pos : 0 < Fiber.card := by
    by_contra h0
    have hf0 : Fiber.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hf0, mul_zero] at hDom_le_mul
    omega
  have hFiber_ne : Fiber.Nonempty := Finset.card_pos.mp hFiber_pos
  have hpair_res :
      ∀ {p₁ p₂ : ℕ × 𝓞 K}, p₁ ∈ Fiber → p₂ ∈ Fiber →
        ∀ v ∈ S_fin,
          v (((p₁.2 : 𝓞 K) : K) *
              (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p₁.1 ℓ - f p₂.1 ℓ)) -
            ((p₂.2 : 𝓞 K) : K)) ≤ δ_fin v := by
    intro p₁ p₂ hp₁ hp₂
    have hΦ_eq : Φ p₁ = Φ p₂ := by
      rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
    have hres_eq : Φ_res p₁ = Φ_res p₂ := congrArg Prod.fst hΦ_eq
    have hq_eq := equiv_Q₀.injective hres_eq
    exact finitePlace_sub_le_of_quotient_eq g S_fin e_fin hg_unit u_mod hu_mod hq_eq
  have hpair_arch :
      ∀ {p₁ p₂ : ℕ × 𝓞 K}, p₁ ∈ Fiber → p₂ ∈ Fiber →
        ∀ w : NumberField.InfinitePlace K, 0 < g_arch w →
          w ((((p₁.2 : 𝓞 K) : K) *
              (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p₁.1 ℓ - f p₂.1 ℓ))) /
            ((p₂.2 : 𝓞 K) : K) - 1) ≤ Real.exp (-g_arch w) := by
    intro p₁ p₂ hp₁ hp₂ w hgw
    have hα₁_mem : p₁.2 ∈ B_shell := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
    have hα₂_mem : p₂.2 ∈ B_shell := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
    have hξ₁_ne : ξ_val p₁.1 p₁.2 ≠ 0 := hξ_ne p₁.1 p₁.2 (hα_ne p₁.2 hα₁_mem)
    have hξ₂_ne : ξ_val p₂.1 p₂.2 ≠ 0 := hξ_ne p₂.1 p₂.2 (hα_ne p₂.2 hα₂_mem)
    have hΦ_eq : Φ p₁ = Φ p₂ := by
      rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
    have harch_eq : Φ_arch p₁ w = Φ_arch p₂ w :=
      congr_fun (congrArg (fun x => x.2.1) hΦ_eq) w
    dsimp only [Φ_arch] at harch_eq
    simp only [hgw, ↓reduceIte, Prod.mk.injEq] at harch_eq
    have hκ_pos : 0 < κ w := by dsimp only [κ]; positivity
    have hκ_inv : (κ w)⁻¹ = (1 / 4) * Real.exp (-g_arch w) := by
      dsimp only [κ]
      rw [Real.exp_neg]
      field_simp
    have hfloor_diff : ∀ {a b : ℝ}, ⌊a⌋ = ⌊b⌋ → |a - b| ≤ 1 := by
      intro a b hfl
      have ha1 := Int.floor_le a
      have ha2 := (Int.lt_floor_add_one a).le
      have hb1 := Int.floor_le b
      have hb2 := (Int.lt_floor_add_one b).le
      rw [hfl] at ha1 ha2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hlog_close :
        |Real.log ‖w.embedding (ξ_val p₁.1 p₁.2)‖ -
          Real.log ‖w.embedding (ξ_val p₂.1 p₂.2)‖| ≤ (1 / 4) * Real.exp (-g_arch w) := by
      simp only [NumberField.InfinitePlace.norm_embedding_eq]
      have hd := hfloor_diff harch_eq.1
      have hm := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hκ_pos.le)
      rw [mul_one, hκ_inv] at hm
      have hlhs :
          (κ w)⁻¹ * |κ w * Real.log (w (ξ_val p₁.1 p₁.2)) -
            κ w * Real.log (w (ξ_val p₂.1 p₂.2))| =
          |Real.log (w (ξ_val p₁.1 p₁.2)) - Real.log (w (ξ_val p₂.1 p₂.2))| := by
        rw [← mul_sub, abs_mul, abs_of_pos hκ_pos, inv_mul_cancel_left₀ hκ_pos.ne']
      rw [hκ_inv] at hlhs
      rwa [hlhs] at hm
    have harg_close :
        |Complex.arg (w.embedding (ξ_val p₁.1 p₁.2)) -
          Complex.arg (w.embedding (ξ_val p₂.1 p₂.2))| ≤ (1 / 4) * Real.exp (-g_arch w) := by
      have hd := hfloor_diff harch_eq.2
      have hm := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hκ_pos.le)
      rw [mul_one, hκ_inv] at hm
      have hlhs :
          (κ w)⁻¹ * |κ w * Complex.arg (w.embedding (ξ_val p₁.1 p₁.2)) -
            κ w * Complex.arg (w.embedding (ξ_val p₂.1 p₂.2))| =
          |Complex.arg (w.embedding (ξ_val p₁.1 p₁.2)) -
            Complex.arg (w.embedding (ξ_val p₂.1 p₂.2))| := by
        rw [← mul_sub, abs_mul, abs_of_pos hκ_pos, inv_mul_cancel_left₀ hκ_pos.ne']
      rw [hκ_inv] at hlhs
      rwa [hlhs] at hm
    have hemb₁_ne : w.embedding (ξ_val p₁.1 p₁.2) ≠ 0 :=
      (map_ne_zero w.embedding).mpr hξ₁_ne
    have hemb₂_ne : w.embedding (ξ_val p₂.1 p₂.2) ≠ 0 :=
      (map_ne_zero w.embedding).mpr hξ₂_ne
    have hpolar := complex_polar_ratio_sub_one_le hemb₁_ne hemb₂_ne (hg_nn w) hlog_close harg_close
    have hratio_eq :
        (((p₁.2 : 𝓞 K) : K) *
            (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p₁.1 ℓ - f p₂.1 ℓ))) /
          ((p₂.2 : 𝓞 K) : K) =
        (ξ_val p₁.1 p₁.2) / (ξ_val p₂.1 p₂.2) := by
      dsimp only [ξ_val]
      have hprod_div :
          (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p₁.1 ℓ - f p₂.1 ℓ)) =
            (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p₁.1 ℓ)) /
              (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p₂.1 ℓ)) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun ℓ _ => ?_
        exact zpow_sub₀ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne ℓ)) _ _
      rw [hprod_div]
      have hΓ₂_ne : (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p₂.1 ℓ)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun ℓ _ => ?_
        exact zpow_ne_zero _ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne ℓ))
      have hα₂_ne : ((p₂.2 : 𝓞 K) : K) ≠ 0 :=
        NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hα_ne p₂.2 hα₂_mem)
      field_simp [hΓ₂_ne, hα₂_ne]
    rw [hratio_eq, ← NumberField.InfinitePlace.norm_embedding_eq, map_sub, map_div₀, map_one]
    exact hpolar
  have hpair_err :
      ∀ {p₁ p₂ : ℕ × 𝓞 K}, p₁ ∈ Fiber → p₂ ∈ Fiber →
        ∀ ℓ : Fin r_gen, |p_err p₁.1 ℓ - p_err p₂.1 ℓ| ≤ 1 / (μ : ℝ) := by
    intro p₁ p₂ hp₁ hp₂ ℓ
    have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hμ)
    by_cases hℓ : ℓ ∈ S_act
    · have hΦ_eq : Φ p₁ = Φ p₂ := by
        rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
      have herr_eq : Φ_err p₁ ℓ = Φ_err p₂ ℓ :=
        congr_fun (congrArg (fun x => x.2.2) hΦ_eq) ℓ
      dsimp only [Φ_err] at herr_eq
      simp only [hℓ, ↓reduceIte] at herr_eq
      have ha1 := Int.floor_le ((μ : ℝ) * (1 / 2 - p_err p₁.1 ℓ))
      have ha2 := (Int.lt_floor_add_one ((μ : ℝ) * (1 / 2 - p_err p₁.1 ℓ))).le
      have hb1 := Int.floor_le ((μ : ℝ) * (1 / 2 - p_err p₂.1 ℓ))
      have hb2 := (Int.lt_floor_add_one ((μ : ℝ) * (1 / 2 - p_err p₂.1 ℓ))).le
      rw [herr_eq] at ha1 ha2
      have hdiff : |(μ : ℝ) * (p_err p₁.1 ℓ - p_err p₂.1 ℓ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_pos hμ_pos] at hdiff
      rwa [le_div_iff₀' hμ_pos]
    · have hj₁ : p₁.1 ∈ Finset.Icc 1 J := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
      have hj₂ : p₂.1 ∈ Finset.Icc 1 J := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
      have hi₁ := hp_inactive p₁.1 hj₁ ℓ hℓ
      have hi₂ := hp_inactive p₂.1 hj₂ ℓ hℓ
      have htri : |p_err p₁.1 ℓ - p_err p₂.1 ℓ| ≤ |p_err p₁.1 ℓ| + |p_err p₂.1 ℓ| := by
        rw [sub_eq_add_neg, ← abs_neg (p_err p₂.1 ℓ)]
        exact abs_add_le _ _
      have hsum_half : 1 / (2 * (μ : ℝ)) + 1 / (2 * (μ : ℝ)) = 1 / (μ : ℝ) := by
        field_simp [hμ_pos.ne']
        ring
      linarith
  have hfst_inj : Set.InjOn Prod.fst (Fiber : Set (ℕ × 𝓞 K)) := by
    intro p₁ hp₁ p₂ hp₂ hj_eq
    have hp₁F : p₁ ∈ Fiber := Finset.mem_coe.mp hp₁
    have hp₂F : p₂ ∈ Fiber := Finset.mem_coe.mp hp₂
    refine Prod.ext hj_eq ?_
    by_contra hα_diff
    set Δα : 𝓞 K := p₁.2 - p₂.2
    have hΔ_ne : ((Δα : 𝓞 K) : K) ≠ 0 :=
      NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (sub_ne_zero.mpr hα_diff)
    have hfin_le :
        (∏ᶠ v : NumberField.FinitePlace K, v ((Δα : 𝓞 K) : K)) ≤
          ∏ v ∈ S_fin, δ_fin v := by
      have hpt_S : ∀ v ∈ S_fin, v ((Δα : 𝓞 K) : K) ≤ δ_fin v := by
        intro v hv
        have hr := hpair_res hp₁F hp₂F v hv
        have hprod1 : (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p₁.1 ℓ - f p₂.1 ℓ)) = 1 := by
          refine Finset.prod_eq_one fun ℓ _ => ?_
          rw [hj_eq, sub_self, zpow_zero]
        rw [hprod1, mul_one] at hr
        dsimp only [Δα]
        push_cast
        exact hr
      have hpt_all : ∀ v : NumberField.FinitePlace K, v ((Δα : 𝓞 K) : K) ≤ 1 := by
        intro v
        rw [← NumberField.FinitePlace.norm_embedding_eq,
          NumberField.RingOfIntegers.coe_eq_algebraMap]
        exact NumberField.FinitePlace.norm_le_one K v.maximalIdeal Δα
      let U := S_fin ∪ (NumberField.FinitePlace.hasFiniteMulSupport hΔ_ne).toFinset
      have hfp :
          (∏ᶠ v : NumberField.FinitePlace K, v ((Δα : 𝓞 K) : K)) =
            ∏ v ∈ U, v ((Δα : 𝓞 K) : K) := by
        refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
        exact Finset.mem_coe.mpr (Finset.mem_union_right _
          ((Set.Finite.mem_toFinset _).mpr hv))
      rw [hfp]
      calc
        (∏ v ∈ U, v ((Δα : 𝓞 K) : K))
          ≤ ∏ v ∈ S_fin, v ((Δα : 𝓞 K) : K) := by
            rw [← Finset.prod_sdiff (Finset.subset_union_left (s₁ := S_fin))]
            have hsdiff_le : (∏ v ∈ U \ S_fin, v ((Δα : 𝓞 K) : K)) ≤ 1 :=
              Finset.prod_le_one₀ (fun v _ => apply_nonneg v _) (fun v _ => hpt_all v)
            have hS_nn : 0 ≤ ∏ v ∈ S_fin, v ((Δα : 𝓞 K) : K) :=
              Finset.prod_nonneg fun v _ => apply_nonneg v _
            nlinarith
        _ ≤ ∏ v ∈ S_fin, δ_fin v :=
            Finset.prod_le_prod₀ (fun v _ => apply_nonneg v _) hpt_S
    have hα₁_mem : p₁.2 ∈ B_shell := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁F).1).2
    have hα₂_mem : p₂.2 ∈ B_shell := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂F).1).2
    have harch_le :
        (∏ w : NumberField.InfinitePlace K, w ((Δα : 𝓞 K) : K) ^ w.mult) ≤
          (2 * B_arch) ^ (Module.finrank ℚ K) *
            Real.exp (-∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w) := by
      have hpt_w :
          ∀ w : NumberField.InfinitePlace K,
            w ((Δα : 𝓞 K) : K) ≤ (2 * B_arch) * Real.exp (-g_arch w) := by
        intro w
        by_cases hgw : 0 < g_arch w
        · have ha := hpair_arch hp₁F hp₂F w hgw
          have hprod1 : (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (f p₁.1 ℓ - f p₂.1 ℓ)) = 1 := by
            refine Finset.prod_eq_one fun ℓ _ => ?_
            rw [hj_eq, sub_self, zpow_zero]
          rw [hprod1, mul_one] at ha
          have hα₂_ne : ((p₂.2 : 𝓞 K) : K) ≠ 0 :=
            NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hα_ne p₂.2 hα₂_mem)
          have hwα₂ : w ((p₂.2 : 𝓞 K) : K) ≤ B_arch := (hw_bounds p₂.2 hα₂_mem w).2
          have heq : ((Δα : 𝓞 K) : K) =
              (((p₁.2 : 𝓞 K) : K) / ((p₂.2 : 𝓞 K) : K) - 1) * ((p₂.2 : 𝓞 K) : K) := by
            dsimp only [Δα]
            push_cast
            field_simp [hα₂_ne]
          rw [heq, map_mul, mul_comm]
          calc
            w ((p₂.2 : 𝓞 K) : K) * w (((p₁.2 : 𝓞 K) : K) / ((p₂.2 : 𝓞 K) : K) - 1)
              ≤ B_arch * Real.exp (-g_arch w) :=
                mul_le_mul hwα₂ ha (apply_nonneg w _) (by positivity)
            _ ≤ (2 * B_arch) * Real.exp (-g_arch w) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        · have hgw0 : g_arch w = 0 := le_antisymm (le_of_not_gt hgw) (hg_nn w)
          rw [hgw0, neg_zero, Real.exp_zero, mul_one]
          have hw1 := (hw_bounds p₁.2 hα₁_mem w).2
          have hw2 := (hw_bounds p₂.2 hα₂_mem w).2
          have hsub : ((Δα : 𝓞 K) : K) = ((p₁.2 : 𝓞 K) : K) + (-((p₂.2 : 𝓞 K) : K)) := by
            dsimp only [Δα]
            push_cast
            ring
          rw [hsub]
          have htri :
              w (((p₁.2 : 𝓞 K) : K) + (-((p₂.2 : 𝓞 K) : K))) ≤
                w ((p₁.2 : 𝓞 K) : K) + w (-((p₂.2 : 𝓞 K) : K)) := w.val.add_le _ _
          have hneg : w (-((p₂.2 : 𝓞 K) : K)) = w ((p₂.2 : 𝓞 K) : K) := w.val.map_neg _
          linarith
      calc
        (∏ w : NumberField.InfinitePlace K, w ((Δα : 𝓞 K) : K) ^ w.mult)
          ≤ ∏ w : NumberField.InfinitePlace K,
              ((2 * B_arch) ^ w.mult * Real.exp (-((w.mult : ℝ) * g_arch w))) := by
            refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _) fun w _ => ?_
            have hp := pow_le_pow_left₀ (apply_nonneg w _) (hpt_w w) w.mult
            rw [mul_pow, ← Real.exp_nat_mul] at hp
            simpa [mul_neg] using hp
        _ = (2 * B_arch) ^ (Module.finrank ℚ K) *
              Real.exp (-∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w) := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
              NumberField.InfinitePlace.sum_mult_eq, ← Real.exp_sum, Finset.sum_neg_distrib]
    have hpf := NumberField.prod_abs_eq_one hΔ_ne
    have h1_le :
        (1 : ℝ) ≤
          (2 * B_arch) ^ (Module.finrank ℚ K) *
            Real.exp (-∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w) *
            ∏ v ∈ S_fin, δ_fin v := by
      have hm := mul_le_mul harch_le hfin_le
        (finprod_nonneg fun v => apply_nonneg v _)
        (mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le)
      rwa [hpf] at hm
    have hδ_exp :
        (∏ v ∈ S_fin, δ_fin v) =
          Real.exp (-∑ v ∈ S_fin,
            (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun v _ => ?_
      dsimp only [δ_fin]
      have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        exact_mod_cast
          (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
      rw [← neg_mul, mul_comm (-(e_fin v : ℝ)), Real.exp_mul, Real.exp_log hN_pos,
        Real.rpow_neg hN_pos.le, Real.rpow_natCast]
    rw [hδ_exp] at h1_le
    have h1_exp :
        (1 : ℝ) ≤ (2 * B_arch) ^ (Module.finrank ℚ K) * Real.exp (-G_tot) := by
      have hrw :
          (2 * B_arch) ^ (Module.finrank ℚ K) *
            Real.exp (-∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w) *
            Real.exp (-∑ v ∈ S_fin,
              (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
          (2 * B_arch) ^ (Module.finrank ℚ K) * Real.exp (-G_tot) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp only [G_tot]
        ring
      rwa [hrw] at h1_le
    have hlog1 := Real.log_nonneg h1_exp
    rw [Real.log_mul (pow_pos (by positivity) _).ne' (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp] at hlog1
    linarith [hG_gt]
  let Jset : Finset ℕ := Fiber.image Prod.fst
  have hJset_ne : Jset.Nonempty := hFiber_ne.image Prod.fst
  have hJset_sub : Jset ⊆ Finset.Icc 1 J := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hJset_card_eq : Jset.card = Fiber.card :=
    Finset.card_image_of_injOn hfst_inj
  have hJset_card_bound :
      (J : ℝ) * ((R_box : ℝ) ^ (Module.finrank ℚ K)) ≤
        (Jset.card : ℝ) *
          ((μ : ℝ) ^ S_act.card * ((544 * (L_bound + 2)) ^ (Module.finrank ℚ K)) *
            Real.exp G_tot) := by
    have h1 : (Domain.card : ℝ) ≤ (BucketSet.card : ℝ) * (Fiber.card : ℝ) := by
      exact_mod_cast hDom_le_mul
    rw [hDom_card, ← hJset_card_eq] at h1
    push_cast at h1
    calc
      (J : ℝ) * ((R_box : ℝ) ^ (Module.finrank ℚ K))
        ≤ (BucketSet.card : ℝ) * (Jset.card : ℝ) := h1
      _ = (Jset.card : ℝ) * (BucketSet.card : ℝ) := mul_comm _ _
      _ ≤ (Jset.card : ℝ) *
            ((μ : ℝ) ^ S_act.card * ((544 * (L_bound + 2)) ^ (Module.finrank ℚ K)) *
              Real.exp G_tot) :=
          mul_le_mul_of_nonneg_left hBucket_le (Nat.cast_nonneg _)
  let ρ_map : ℕ → 𝓞 K :=
    fun j => if hj : j ∈ Jset then ((Finset.mem_image.mp hj).choose).2 else 0
  have hpair_mem : ∀ {j : ℕ} (hj : j ∈ Jset), (j, ρ_map j) ∈ Fiber := by
    intro j hj
    dsimp only [ρ_map]
    simp only [hj, ↓reduceDIte]
    have hspec := (Finset.mem_image.mp hj).choose_spec
    have heq : (j, ((Finset.mem_image.mp hj).choose).2) = (Finset.mem_image.mp hj).choose :=
      Prod.ext hspec.2.symm rfl
    rw [heq]
    exact hspec.1
  refine ⟨Jset, ρ_map, hJset_ne, hJset_sub, hJset_card_bound, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact hα_ne (ρ_map j) (Finset.mem_product.mp (Finset.mem_filter.mp (hpair_mem hj)).1).2
  · intro j hj w
    exact (hw_bounds (ρ_map j)
      (Finset.mem_product.mp (Finset.mem_filter.mp (hpair_mem hj)).1).2 w).2
  · intro j₁ hj₁ j₂ hj₂ ℓ
    exact hpair_err (hpair_mem hj₁) (hpair_mem hj₂) ℓ
  · intro j₁ hj₁ j₂ hj₂ v hv
    exact hpair_res (hpair_mem hj₁) (hpair_mem hj₂) v hv
  · intro j₁ hj₁ j₂ hj₂ w hgw
    exact hpair_arch (hpair_mem hj₁) (hpair_mem hj₂) w hgw



end TruthMines.AbcSingleCenterPadeBarrier
