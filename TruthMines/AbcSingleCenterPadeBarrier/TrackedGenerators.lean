import TruthMines.NumberFieldSubexponentialAbc.MinkowskiShellAndGenerators

/-!
# Intrinsic Finite-Place Valuation Multiplicity and Tracked Unit-Balanced Generators

Defines `finitePlaceOrdAbs` and `abcLogValuationSum` on `abcInvolution x` and enriches the
unit-balanced generator decomposition of `(abcInvolution x) ^ fieldExponent K` by separating the
`≤ [K : ℚ]` fundamental-unit indices from finite-place principal generators.
-/

set_option autoImplicit false

namespace TruthMines.AbcSingleCenterPadeBarrier

open scoped Classical Finset BigOperators NumberField
open TruthMines.NumberFieldSubexponentialAbc

/-! ## Section 1: Intrinsic Finite-Place Valuation Multiplicity and Baselines -/

/-- Intrinsic normalized valuation multiplicity `|log (v z)| / log N(v)` of `z ∈ K` at a finite
place `v` of `K` (equal to `|ord_v(z)|` whenever `z ≠ 0`). -/
noncomputable def finitePlaceOrdAbs {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) (z : K) : ℝ :=
  |Real.log (v z)| / Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

/-- Intrinsic logarithmic valuation sum `∑_{v ∈ abcFinSupport x} log⁺ |ord_v(x / (x - 1))|` on the
`S₃`-involution `y = abcInvolution x = x / (x - 1)`. -/
noncomputable def abcLogValuationSum {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) : ℝ :=
  ∑ v ∈ abcFinSupport x hx0 hx1, Real.posLog (finitePlaceOrdAbs v (abcInvolution x))

lemma finitePlace_log_absNorm_ge_log_two {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) :
    Real.log 2 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  refine Real.log_le_log zero_lt_two ?_
  have h2 : 2 ≤ Ideal.absNorm v.maximalIdeal.asIdeal :=
    NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  exact_mod_cast h2

lemma finitePlace_log_absNorm_pos {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) :
    0 < Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
  (Real.log_pos one_lt_two).trans_le (finitePlace_log_absNorm_ge_log_two v)

lemma finitePlaceOrdAbs_nonneg {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) (z : K) :
    0 ≤ finitePlaceOrdAbs v z :=
  div_nonneg (abs_nonneg _) (finitePlace_log_absNorm_pos v).le

lemma abcLogValuationSum_nonneg {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    0 ≤ abcLogValuationSum hx0 hx1 :=
  Finset.sum_nonneg fun _ _ => Real.posLog_nonneg

/-- For any finite set `S` of finite places of `K` and any `z ≠ 0`,
`∑_{v ∈ S} |log (v z)| ≤ 2 * Height.logHeight₁ z`. -/
lemma sum_abs_log_finitePlace_le_two_mul_logHeight₁ {K : Type*} [Field K] [NumberField K]
    (S : Finset (NumberField.FinitePlace K)) {z : K} (hz : z ≠ 0) :
    (∑ v ∈ S, |Real.log (v z)|) ≤ 2 * Height.logHeight₁ z := by
  have hpos_le : ∀ {u : K} (hu : u ≠ 0), (∑ v ∈ S, Real.posLog (v u)) ≤ Height.logHeight₁ u := by
    intro u hu
    rw [NumberField.logHeight₁_eq]
    have harch_nn : 0 ≤ ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w u) :=
      Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg w.mult) Real.posLog_nonneg
    let U := S ∪ (NumberField.FinitePlace.hasFiniteMulSupport hu).toFinset
    have hfin_eq :
        (∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v u)) =
          ∑ v ∈ U, Real.posLog (v u) := by
      refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
      rw [Function.mem_support] at hv
      have hv1 : v u ≠ 1 := by
        intro h1
        apply hv
        rw [h1, Real.posLog_one]
      exact Finset.mem_coe.mpr (Finset.mem_union_right _
        ((Set.Finite.mem_toFinset _).mpr hv1))
    rw [hfin_eq]
    have hsub : (∑ v ∈ S, Real.posLog (v u)) ≤ ∑ v ∈ U, Real.posLog (v u) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        fun _ _ _ => Real.posLog_nonneg
    linarith
  have hpt : ∀ v ∈ S, |Real.log (v z)| = Real.posLog (v z) + Real.posLog (v (z⁻¹)) := by
    intro v _
    have hv_pos : 0 < v z := NumberField.FinitePlace.pos_iff.mpr hz
    rw [Real.abs_log_eq_posLog_add_posLog_inv, map_inv₀]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  have h1 := hpos_le hz
  have h2 := hpos_le (inv_ne_zero hz)
  rw [Height.logHeight₁_inv] at h2
  linarith

/-- Sum of `finitePlaceOrdAbs v z` across any `S` is at most `(2 / log 2) * Height.logHeight₁ z`. -/
lemma sum_finitePlaceOrdAbs_le {K : Type*} [Field K] [NumberField K]
    (S : Finset (NumberField.FinitePlace K)) {z : K} (hz : z ≠ 0) :
    (∑ v ∈ S, finitePlaceOrdAbs v z) ≤ (2 / Real.log 2) * Height.logHeight₁ z := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2, Finset.sum_mul]
  calc
    ∑ v ∈ S, finitePlaceOrdAbs v z * Real.log 2
      ≤ ∑ v ∈ S, |Real.log (v z)| := by
        refine Finset.sum_le_sum fun v _ => ?_
        unfold finitePlaceOrdAbs
        have hN := finitePlace_log_absNorm_ge_log_two v
        have hN_pos := finitePlace_log_absNorm_pos v
        rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]
        exact mul_le_mul_of_nonneg_left hN (abs_nonneg _)
    _ ≤ 2 * Height.logHeight₁ z := sum_abs_log_finitePlace_le_two_mul_logHeight₁ S hz


/-! ## Section 2: Tracked Unit-Balanced Generator Decomposition -/

/-- Unit-balanced algebraic-integer generator decomposition of
`z_tilde = (abcInvolution x) ^ fieldExponent K` tracking the `≤ [K : ℚ]` fundamental-unit indices
`S_unit` separately from the finite-place principal generator indices `ψ : P_y → Fin r_gen`, where
each `v ∈ P_y` satisfies `((e (ψ v)).natAbs : ℝ) = (torsionCard K : ℝ) * finitePlaceOrdAbs v y`. -/
theorem exists_tracked_generator_decomposition {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hz1 : (abcInvolution x) ^ fieldExponent K ≠ 1)
    {W_tilde : ℝ} (hW : 16 ≤ W_tilde) (hW_rad : logarithmicRadical x ≤ W_tilde) :
    let y : K := abcInvolution x
    let z_tilde : K := y ^ fieldExponent K
    ∃ (r_gen : ℕ) (g : Fin r_gen → 𝓞 K) (e : Fin r_gen → ℤ) (A : ℕ)
      (S_unit : Finset (Fin r_gen))
      (P_y : Finset (NumberField.FinitePlace K))
      (ψ : {v : NumberField.FinitePlace K // v ∈ P_y} → Fin r_gen),
      0 < r_gen ∧
      0 < A ∧
      (∀ ℓ : Fin r_gen, g ℓ ≠ 0) ∧
      z_tilde = (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (e ℓ)) ∧
      (∀ v : NumberField.FinitePlace K, (1 : ℝ) < v x →
        ∀ ℓ : Fin r_gen, v ((g ℓ : 𝓞 K) : K) = 1) ∧
      (r_gen : ℝ) ≤ genConstantW K * W_tilde / Real.log W_tilde ∧
      (∑ ℓ : Fin r_gen, Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) ≤ genConstantW K * W_tilde ∧
      (∑ ℓ : Fin r_gen, ((e ℓ).natAbs : ℝ) * Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) ≤
        genConstantH K * Height.logHeight₁ y ∧
      (∀ ℓ : Fin r_gen, (e ℓ).natAbs ≤ A) ∧
      (fieldExponent K : ℝ) * Height.logHeight₁ y ≤
        (A : ℝ) * (genConstantW K * W_tilde) ∧
      (A : ℝ) ≤ genConstantH K * Height.logHeight₁ y ∧
      S_unit.card ≤ Module.finrank ℚ K ∧
      P_y ⊆ abcFinSupport x hx0 hx1 ∧
      (∀ ℓ : Fin r_gen, ℓ ∈ S_unit ∨ ∃ v : {v // v ∈ P_y}, ψ v = ℓ) ∧
      (∀ v : {v // v ∈ P_y},
        ((e (ψ v)).natAbs : ℝ) =
          (torsionCard K : ℝ) * finitePlaceOrdAbs v.val y) := by
  intro y z_tilde
  have hy0 : y ≠ 0 := abcInvolution_ne_zero hx0 hx1
  obtain ⟨a, b, hb_mem, hy_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) y
  have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_mem
  have hy_div : y = (a : K) / (b : K) := by
    simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using hy_eq.symm
  have ha_ne : a ≠ 0 := by
    intro ha0
    apply hy0
    rw [hy_div, ha0]
    simp
  let S_ab : Finset (NumberField.FinitePlace K) :=
    ((NumberField.FinitePlace.hasFiniteMulSupport_int ha_ne).union
      (NumberField.FinitePlace.hasFiniteMulSupport_int hb_ne)).toFinset
  let m_a : NumberField.FinitePlace K → ℕ :=
    fun v => multiplicity v.maximalIdeal.asIdeal (Ideal.span {a})
  let m_b : NumberField.FinitePlace K → ℕ :=
    fun v => multiplicity v.maximalIdeal.asIdeal (Ideal.span {b})
  let ord_y : NumberField.FinitePlace K → ℤ := fun v => (m_a v : ℤ) - (m_b v : ℤ)
  let P_y : Finset (NumberField.FinitePlace K) := S_ab.filter fun v => ord_y v ≠ 0
  have hvy_eq : ∀ v : NumberField.FinitePlace K,
      v y = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (-ord_y v) := by
    intro v
    have hma := NumberField.FinitePlace.apply_mul_absNorm_pow_eq_one v ha_ne
    have hmb := NumberField.FinitePlace.apply_mul_absNorm_pow_eq_one v hb_ne
    have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast
        (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
    have hva : v (a : K) = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (-(m_a v : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      apply mul_right_cancel₀ (pow_pos hN_pos (m_a v)).ne'
      rw [inv_mul_cancel₀ (pow_pos hN_pos (m_a v)).ne']
      exact hma
    have hvb : v (b : K) = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (-(m_b v : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      apply mul_right_cancel₀ (pow_pos hN_pos (m_b v)).ne'
      rw [inv_mul_cancel₀ (pow_pos hN_pos (m_b v)).ne']
      exact hmb
    rw [hy_div, map_div₀, hva, hvb, ← zpow_sub₀ hN_pos.ne']
    congr 1
    dsimp only [ord_y]
    omega
  have hord_eq_finitePlaceOrdAbs :
      ∀ v : NumberField.FinitePlace K,
        ((ord_y v).natAbs : ℝ) = finitePlaceOrdAbs v y := by
    intro v
    unfold finitePlaceOrdAbs
    have hlogN_pos := finitePlace_log_absNorm_pos v
    rw [hvy_eq v, Real.log_zpow, Int.cast_neg, abs_mul, abs_neg,
      Nat.cast_natAbs, Int.cast_abs, abs_of_pos hlogN_pos,
      mul_div_cancel_right₀ _ hlogN_pos.ne']
  have hPy_sub : P_y ⊆ abcFinSupport x hx0 hx1 := by
    intro v hv
    have hord_ne : ord_y v ≠ 0 := (Finset.mem_filter.mp hv).2
    have hvy_ne : v y ≠ 1 := by
      rw [hvy_eq v]
      intro h1
      have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
      have hz0 := (zpow_eq_one_iff_right₀ (zero_le_one.trans hgt.le) hgt.ne').mp h1
      exact hord_ne (neg_eq_zero.mp hz0)
    rw [← abcFinSupport_abcInvolution_eq hx0 hx1, mem_abcFinSupport_iff]
    exact Or.inl hvy_ne
  have hvx_gt_one_not_mem : ∀ v : NumberField.FinitePlace K, (1 : ℝ) < v x → v ∉ P_y := by
    intro v hvx hm
    have hord_ne : ord_y v ≠ 0 := (Finset.mem_filter.mp hm).2
    have hv1 : v (1 : K) = 1 := map_one v
    have hle1 : v x ≤ max (v (x - 1)) (v (1 : K)) := by
      have h := NumberField.FinitePlace.add_le v (x - 1) 1
      rwa [sub_add_cancel] at h
    rw [hv1] at hle1
    have hvx_le : v x ≤ v (x - 1) := by
      rcases le_max_iff.mp hle1 with h | h
      · exact h
      · linarith
    have hvsub_le : v (x - 1) ≤ v x := by
      have h := NumberField.FinitePlace.add_le v x (-1)
      rw [← sub_eq_add_neg, map_neg_eq_map, hv1] at h
      exact h.trans (max_eq_left hvx.le).le
    have hveq : v (x - 1) = v x := le_antisymm hvsub_le hvx_le
    have hvy1 : v y = 1 := by
      dsimp only [y, abcInvolution]
      rw [map_div₀, hveq, div_self (zero_lt_one.trans hvx).ne']
    rw [hvy_eq v] at hvy1
    have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    have hz0 := (zpow_eq_one_iff_right₀ (zero_le_one.trans hgt.le) hgt.ne').mp hvy1
    exact hord_ne (neg_eq_zero.mp hz0)
  set h_K := NumberField.classNumber K
  set w_K := torsionCard K
  have hS_a : ∀ v : NumberField.FinitePlace K, v (a : K) ≠ 1 → v ∈ S_ab := by
    intro v hva
    dsimp only [S_ab]
    rw [Set.Finite.mem_toFinset, Set.mem_union, Function.mem_mulSupport]
    exact Or.inl hva
  have hS_b : ∀ v : NumberField.FinitePlace K, v (b : K) ≠ 1 → v ∈ S_ab := by
    intro v hvb
    dsimp only [S_ab]
    rw [Set.Finite.mem_toFinset, Set.mem_union, Function.mem_mulSupport]
    exact Or.inr hvb
  obtain ⟨u_a, hua⟩ := exists_unit_mul_balancedGen_pow ha_ne S_ab hS_a
  obtain ⟨u_b, hub⟩ := exists_unit_mul_balancedGen_pow hb_ne S_ab hS_b
  let u_y : (𝓞 K)ˣ := u_a * u_b⁻¹
  have hy_pow_hK :
      y ^ h_K = ((u_y : 𝓞 K) : K) *
        ∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (ord_y v) := by
    rw [hy_div, div_pow]
    have ha_cast : ((a : K)) ^ h_K =
        ((u_a : 𝓞 K) : K) * ∏ v ∈ S_ab, ((balancedGen v : 𝓞 K) : K) ^ (m_a v) := by
      have hc := congrArg (algebraMap (𝓞 K) K) hua
      simp only [← NumberField.RingOfIntegers.coe_eq_algebraMap] at hc
      push_cast at hc
      exact hc
    have hb_cast : ((b : K)) ^ h_K =
        ((u_b : 𝓞 K) : K) * ∏ v ∈ S_ab, ((balancedGen v : 𝓞 K) : K) ^ (m_b v) := by
      have hc := congrArg (algebraMap (𝓞 K) K) hub
      simp only [← NumberField.RingOfIntegers.coe_eq_algebraMap] at hc
      push_cast at hc
      exact hc
    rw [ha_cast, hb_cast]
    have hub_coe : ((u_y : 𝓞 K) : K) = ((u_a : 𝓞 K) : K) / ((u_b : 𝓞 K) : K) := by
      have h1 : (u_y : 𝓞 K) * (u_b : 𝓞 K) = (u_a : 𝓞 K) := by
        dsimp only [u_y]
        rw [← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]
      have h2 := congrArg (fun r : 𝓞 K => (r : K)) h1
      push_cast at h2
      have hub_ne : ((u_b : 𝓞 K) : K) ≠ 0 :=
        NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero u_b)
      exact eq_div_of_mul_eq hub_ne h2
    rw [hub_coe, mul_div_mul_comm, ← Finset.prod_div_distrib]
    congr 1
    have hprod_S :
        (∏ v ∈ S_ab, (((balancedGen v : 𝓞 K) : K) ^ (m_a v) /
          ((balancedGen v : 𝓞 K) : K) ^ (m_b v))) =
        ∏ v ∈ S_ab, ((balancedGen v : 𝓞 K) : K) ^ (ord_y v) := by
      refine Finset.prod_congr rfl fun v _ => ?_
      have hbg_ne : ((balancedGen v : 𝓞 K) : K) ≠ 0 :=
        NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (balancedGen_ne_zero v)
      rw [← zpow_natCast ((balancedGen v : 𝓞 K) : K) (m_a v),
        ← zpow_natCast ((balancedGen v : 𝓞 K) : K) (m_b v),
        ← zpow_sub₀ hbg_ne]
    rw [hprod_S]
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun v hvS hvP => ?_
    have hord0 : ord_y v = 0 := by
      by_contra hne
      exact hvP (Finset.mem_filter.mpr ⟨hvS, hne⟩)
    rw [hord0, zpow_zero]
  obtain ⟨⟨ζ_sub, c⟩, hu_y_eq⟩ := (NumberField.Units.exist_unique_eq_mul_prod K u_y).exists
  dsimp only at hu_y_eq
  have huy_pow_wK :
      (((u_y ^ w_K : (𝓞 K)ˣ) : 𝓞 K) : K) =
        ∏ t : Fin (NumberField.Units.rank K),
          ((NumberField.Units.fundSystem K t : 𝓞 K) : K) ^ ((w_K : ℤ) * c t) := by
    have h1 : u_y ^ w_K =
        (∏ t : Fin (NumberField.Units.rank K),
          (NumberField.Units.fundSystem K t) ^ (c t)) ^ w_K := by
      rw [hu_y_eq, mul_pow, torsion_pow_torsionCard_eq_one ζ_sub.prop, one_mul]
    let unitToK : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
    have hunitToK_coe : ∀ v : (𝓞 K)ˣ, ((unitToK v : Kˣ) : K) = ((v : 𝓞 K) : K) :=
      fun _ => (NumberField.RingOfIntegers.coe_eq_algebraMap _).symm
    rw [h1, ← hunitToK_coe, map_pow, map_prod, ← Finset.prod_pow, Units.coe_prod]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [map_zpow, ← zpow_natCast, ← zpow_mul, mul_comm (c t),
      Units.val_zpow_eq_zpow_val, hunitToK_coe]
  have hz_tilde_prod :
      z_tilde =
        (∏ t : Fin (NumberField.Units.rank K),
          ((NumberField.Units.fundSystem K t : 𝓞 K) : K) ^ ((w_K : ℤ) * c t)) *
        (∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ ((w_K : ℤ) * ord_y v)) := by
    have hexp : z_tilde = (y ^ h_K) ^ w_K := by
      dsimp only [z_tilde, fieldExponent, h_K, w_K]
      rw [pow_mul]
    have huy_cast : (((u_y : 𝓞 K) : K)) ^ w_K = (((u_y ^ w_K : (𝓞 K)ˣ) : 𝓞 K) : K) := by
      rw [Units.val_pow_eq_pow_val]
      push_cast
      rfl
    rw [hexp, hy_pow_hK, mul_pow, huy_cast, huy_pow_wK, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm (ord_y v)]
  let ι := Fin (NumberField.Units.rank K) ⊕ {v : NumberField.FinitePlace K // v ∈ P_y}
  let equiv_fin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  set r_gen : ℕ := Fintype.card ι
  let g₀ : ι → 𝓞 K :=
    Sum.elim (fun t => (NumberField.Units.fundSystem K t : 𝓞 K)) (fun v => balancedGen v.val)
  let e₀ : ι → ℤ :=
    Sum.elim (fun t => (w_K : ℤ) * c t) (fun v => (w_K : ℤ) * ord_y v.val)
  let g : Fin r_gen → 𝓞 K := g₀ ∘ equiv_fin.symm
  let e : Fin r_gen → ℤ := e₀ ∘ equiv_fin.symm
  let S_unit : Finset (Fin r_gen) :=
    Finset.univ.image (fun t : Fin (NumberField.Units.rank K) => equiv_fin (Sum.inl t))
  let ψ : {v : NumberField.FinitePlace K // v ∈ P_y} → Fin r_gen :=
    fun v => equiv_fin (Sum.inr v)
  have hz_prod :
      z_tilde = ∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (e ℓ) := by
    have hcomp :
        (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (e ℓ)) =
          ∏ idx : ι, ((g₀ idx : 𝓞 K) : K) ^ (e₀ idx) := by
      dsimp only [g, e, Function.comp_def]
      exact equiv_fin.symm.prod_comp (fun idx : ι => ((g₀ idx : 𝓞 K) : K) ^ (e₀ idx))
    rw [hcomp, Fintype.prod_sum_type]
    dsimp only [g₀, e₀, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.prod_coe_sort P_y (fun v => ((balancedGen v : 𝓞 K) : K) ^ ((w_K : ℤ) * ord_y v))]
    exact hz_tilde_prod
  have hr_pos : 0 < r_gen := by
    by_contra h0
    have hr0 : r_gen = 0 := Nat.eq_zero_of_not_pos h0
    have h1 : z_tilde = 1 := by
      rw [hz_prod]
      have hempty : IsEmpty (Fin r_gen) := hr0 ▸ Fin.isEmpty
      exact Finset.prod_of_isEmpty _
    exact hz1 h1
  have huniv_ne : (Finset.univ : Finset (Fin r_gen)).Nonempty := by
    have _ : Nonempty (Fin r_gen) := Fin.pos_iff_nonempty.mp hr_pos
    exact Finset.univ_nonempty
  let A : ℕ := Finset.sup' Finset.univ huniv_ne fun ℓ => (e ℓ).natAbs
  have hA_ge : ∀ ℓ : Fin r_gen, (e ℓ).natAbs ≤ A :=
    fun ℓ => Finset.le_sup' (fun i : Fin r_gen => (e i).natAbs) (Finset.mem_univ ℓ)
  have hA_pos : 0 < A := by
    by_contra h0
    have hA0 : A = 0 := Nat.eq_zero_of_not_pos h0
    have hall0 : ∀ ℓ : Fin r_gen, e ℓ = 0 := by
      intro ℓ
      have hle := hA_ge ℓ
      rw [hA0] at hle
      exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    have h1 : z_tilde = 1 := by
      rw [hz_prod]
      refine Finset.prod_eq_one fun ℓ _ => ?_
      rw [hall0 ℓ, zpow_zero]
    exact hz1 h1
  have hg_ne : ∀ ℓ : Fin r_gen, g ℓ ≠ 0 := by
    intro ℓ
    dsimp only [g, Function.comp_def]
    rcases equiv_fin.symm ℓ with t | v
    · exact Units.ne_zero _
    · exact balancedGen_ne_zero v.val
  have hg_unit_at_vx :
      ∀ v : NumberField.FinitePlace K, (1 : ℝ) < v x →
        ∀ ℓ : Fin r_gen, v ((g ℓ : 𝓞 K) : K) = 1 := by
    intro v hvx ℓ
    dsimp only [g, Function.comp_def]
    rcases equiv_fin.symm ℓ with t | v'
    · dsimp only [g₀, Sum.elim_inl]
      set u := NumberField.Units.fundSystem K t
      have hle1 : v ((u : 𝓞 K) : K) ≤ 1 := by
        rw [← NumberField.FinitePlace.norm_embedding_eq,
          NumberField.RingOfIntegers.coe_eq_algebraMap]
        exact NumberField.FinitePlace.norm_le_one K v.maximalIdeal (u : 𝓞 K)
      have hle2 : v (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ≤ 1 := by
        rw [← NumberField.FinitePlace.norm_embedding_eq,
          NumberField.RingOfIntegers.coe_eq_algebraMap]
        exact NumberField.FinitePlace.norm_le_one K v.maximalIdeal ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
      have hmul1 : v ((u : 𝓞 K) : K) * v (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
        rw [← map_mul]
        have h1 : ((u : 𝓞 K) : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
          norm_cast
          exact Units.mul_inv u
        rw [h1, map_one]
      have hge1 : 1 ≤ v ((u : 𝓞 K) : K) := by
        have hm := mul_le_mul_of_nonneg_left hle2 (apply_nonneg v ((u : 𝓞 K) : K))
        linarith
      exact le_antisymm hle1 hge1
    · dsimp only [g₀, Sum.elim_inr]
      have hv_not : v ∉ P_y := hvx_gt_one_not_mem v hvx
      have hne : v ≠ v'.val := fun heq => hv_not (heq ▸ v'.prop)
      exact balancedGen_other v'.val hne
  set n_K : ℝ := (Module.finrank ℚ K : ℝ)
  have hn_pos : 0 < n_K := finrank_rat_cast_pos K
  have hlogW_ge1 : 1 ≤ Real.log W_tilde := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
        have h := Real.add_one_le_exp (-1 / 2 : ℝ)
        linarith
      have hm : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
        calc
          (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
            ≤ Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; norm_num
      linarith
    have hexp1_le4 : Real.exp 1 ≤ 4 := by
      have h2 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      rw [h2]
      nlinarith [hexp_half, Real.exp_pos (1 / 2 : ℝ)]
    linarith
  have hlogW_pos : 0 < Real.log W_tilde := zero_lt_one.trans_le hlogW_ge1
  have hW_div_log_ge1 : 1 ≤ W_tilde / Real.log W_tilde := by
    rw [one_le_div hlogW_pos]
    have h1 : Real.log W_tilde ≤ Real.sqrt W_tilde := log_le_sqrt_of_one_le (by linarith)
    have h2 : Real.sqrt W_tilde ≤ W_tilde := by
      have hsq : Real.sqrt W_tilde * 1 ≤ Real.sqrt W_tilde * Real.sqrt W_tilde := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith)
      rwa [mul_one, Real.mul_self_sqrt (by linarith)] at hsq
    exact h1.trans h2
  have hsum_abc_le :
      ∑ v ∈ abcFinSupport x hx0 hx1, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
        n_K * W_tilde := by
    rw [← finrank_mul_logarithmicRadical_eq hx0 hx1]
    exact mul_le_mul_of_nonneg_left hW_rad hn_pos.le
  have hPy_card_le : (P_y.card : ℝ) ≤ 3 * n_K * W_tilde / Real.log W_tilde := by
    have h1 : (P_y.card : ℝ) ≤ ((abcFinSupport x hx0 hx1).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hPy_sub
    exact h1.trans (card_finset_finitePlace_le (abcFinSupport x hx0 hx1) hW hsum_abc_le)
  have hrank_nat_le : NumberField.Units.rank K ≤ Module.finrank ℚ K := by
    have h1 : NumberField.Units.rank K ≤ Fintype.card (NumberField.InfinitePlace K) :=
      Nat.sub_le _ _
    have h2 : Fintype.card (NumberField.InfinitePlace K) ≤ Module.finrank ℚ K := by
      calc
        Fintype.card (NumberField.InfinitePlace K)
          = ∑ _u : NumberField.InfinitePlace K, 1 := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
        _ ≤ ∑ u : NumberField.InfinitePlace K, u.mult :=
              Finset.sum_le_sum fun u _ => NumberField.InfinitePlace.mult_pos
        _ = Module.finrank ℚ K := NumberField.InfinitePlace.sum_mult_eq
    exact h1.trans h2
  have hrank_le : (NumberField.Units.rank K : ℝ) ≤ n_K := Nat.cast_le.mpr hrank_nat_le
  have hr_gen_bound : (r_gen : ℝ) ≤ genConstantW K * W_tilde / Real.log W_tilde := by
    have hr_eq : r_gen = NumberField.Units.rank K + P_y.card := by
      dsimp only [r_gen, ι]
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    rw [hr_eq, Nat.cast_add]
    have hrank_div : (NumberField.Units.rank K : ℝ) ≤ n_K * (W_tilde / Real.log W_tilde) :=
      hrank_le.trans (le_mul_of_one_le_right hn_pos.le hW_div_log_ge1)
    have h4 : 4 * n_K ≤ genConstantW K := by
      unfold genConstantW
      have hub : 0 ≤ unitBalanceConstant K := unitBalanceConstant_nonneg K
      have hfund : 0 ≤ ∑ t : Fin (NumberField.Units.rank K),
          Height.logHeight₁ ((NumberField.Units.fundSystem K t : 𝓞 K) : K) :=
        Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
      have hhK : (0 : ℝ) ≤ (NumberField.classNumber K : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hmul4 : 4 * n_K * (W_tilde / Real.log W_tilde) ≤
        genConstantW K * (W_tilde / Real.log W_tilde) :=
      mul_le_mul_of_nonneg_right h4 (zero_le_one.trans hW_div_log_ge1)
    linarith [show n_K * (W_tilde / Real.log W_tilde) + 3 * n_K * W_tilde / Real.log W_tilde =
      4 * n_K * (W_tilde / Real.log W_tilde) by ring,
      show genConstantW K * (W_tilde / Real.log W_tilde) =
        genConstantW K * W_tilde / Real.log W_tilde by ring]
  have hPy_logN_le :
      ∑ v ∈ P_y, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ n_K * W_tilde := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hPy_sub fun v _ _ => ?_).trans hsum_abc_le
    exact (finitePlace_log_absNorm_pos v).le
  have hsum_g_le :
      (∑ ℓ : Fin r_gen, Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) ≤ genConstantW K * W_tilde := by
    have hcomp :
        (∑ ℓ : Fin r_gen, Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) =
          ∑ idx : ι, Height.logHeight₁ ((g₀ idx : 𝓞 K) : K) := by
      dsimp only [g, Function.comp_def]
      exact equiv_fin.symm.sum_comp (fun idx : ι => Height.logHeight₁ ((g₀ idx : 𝓞 K) : K))
    rw [hcomp, Fintype.sum_sum_type]
    dsimp only [g₀, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_coe_sort P_y (fun v => Height.logHeight₁ ((balancedGen v : 𝓞 K) : K))]
    have hPy_h_le :
        (∑ v ∈ P_y, Height.logHeight₁ ((balancedGen v : 𝓞 K) : K)) ≤
          (h_K : ℝ) * (n_K * W_tilde) + 3 * n_K * W_tilde * unitBalanceConstant K := by
      calc
        ∑ v ∈ P_y, Height.logHeight₁ ((balancedGen v : 𝓞 K) : K)
          ≤ ∑ v ∈ P_y, ((h_K : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
              unitBalanceConstant K) :=
            Finset.sum_le_sum fun v _ => balancedGen_logHeight₁_le v
        _ = (h_K : ℝ) * (∑ v ∈ P_y, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
              (P_y.card : ℝ) * unitBalanceConstant K := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (h_K : ℝ) * (n_K * W_tilde) +
              (3 * n_K * W_tilde / Real.log W_tilde) * unitBalanceConstant K := by
            refine add_le_add
              (mul_le_mul_of_nonneg_left hPy_logN_le (Nat.cast_nonneg h_K))
              (mul_le_mul_of_nonneg_right hPy_card_le (unitBalanceConstant_nonneg K))
        _ ≤ (h_K : ℝ) * (n_K * W_tilde) + 3 * n_K * W_tilde * unitBalanceConstant K := by
            have hdiv : 3 * n_K * W_tilde / Real.log W_tilde ≤ 3 * n_K * W_tilde :=
              div_le_self (by positivity) hlogW_ge1
            have hmul := mul_le_mul_of_nonneg_right hdiv (unitBalanceConstant_nonneg K)
            linarith
    set S_fund : ℝ := ∑ t : Fin (NumberField.Units.rank K),
      Height.logHeight₁ ((NumberField.Units.fundSystem K t : 𝓞 K) : K)
    have hS_fund_nn : 0 ≤ S_fund := Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
    have hfund_le : S_fund ≤ S_fund * W_tilde :=
      le_mul_of_one_le_right hS_fund_nn (by linarith)
    have hgen_def :
        genConstantW K * W_tilde =
          (1 + 4 * n_K) * W_tilde + (h_K : ℝ) * (n_K * W_tilde) +
            3 * n_K * W_tilde * unitBalanceConstant K + S_fund * W_tilde := by
      unfold genConstantW
      dsimp only [h_K, n_K, S_fund]
      ring
    rw [hgen_def]
    have hpos_extra : 0 ≤ (1 + 4 * n_K) * W_tilde := by positivity
    linarith
  have hord_logN_sum :
      (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        2 * Height.logHeight₁ y := by
    have hpt : ∀ v ∈ P_y,
        ((ord_y v).natAbs : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) =
          |Real.log (v y)| := by
      intro v _
      rw [hord_eq_finitePlaceOrdAbs v]
      unfold finitePlaceOrdAbs
      exact div_mul_cancel₀ _ (finitePlace_log_absNorm_pos v).ne'
    rw [Finset.sum_congr rfl hpt]
    exact sum_abs_log_finitePlace_le_two_mul_logHeight₁ P_y hy0
  have hord_sum :
      (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ)) ≤ (2 / Real.log 2) * Height.logHeight₁ y := by
    simp_rw [hord_eq_finitePlaceOrdAbs]
    exact sum_finitePlaceOrdAbs_le P_y hy0
  have huy_height_le :
      Height.logHeight₁ ((u_y : 𝓞 K) : K) ≤
        (3 * (h_K : ℝ) + 2 * unitBalanceConstant K / Real.log 2) * Height.logHeight₁ y := by
    have huy_eq :
        ((u_y : 𝓞 K) : K) =
          y ^ h_K * ∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (-ord_y v) := by
      have hinv :
          (∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (ord_y v)) *
            (∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (-ord_y v)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun v _ => ?_
        have hbg_ne : ((balancedGen v : 𝓞 K) : K) ≠ 0 :=
          NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (balancedGen_ne_zero v)
        rw [← zpow_add₀ hbg_ne, add_neg_cancel, zpow_zero]
      calc
        ((u_y : 𝓞 K) : K)
          = ((u_y : 𝓞 K) : K) *
              ((∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (ord_y v)) *
                (∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (-ord_y v))) := by
              rw [hinv, mul_one]
        _ = (((u_y : 𝓞 K) : K) *
              (∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (ord_y v))) *
              (∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (-ord_y v)) := by ring
        _ = y ^ h_K * ∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (-ord_y v) := by
              rw [← hy_pow_hK]
    rw [huy_eq]
    calc
      Height.logHeight₁ (y ^ h_K * ∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (-ord_y v))
        ≤ Height.logHeight₁ (y ^ h_K) +
            Height.logHeight₁ (∏ v ∈ P_y, ((balancedGen v : 𝓞 K) : K) ^ (-ord_y v)) :=
          Height.logHeight₁_mul_le _ _
      _ ≤ (h_K : ℝ) * Height.logHeight₁ y +
            ∑ v ∈ P_y, Height.logHeight₁ (((balancedGen v : 𝓞 K) : K) ^ (-ord_y v)) := by
          rw [Height.logHeight₁_pow]
          exact add_le_add le_rfl (Height.logHeight₁_prod_le P_y _)
      _ = (h_K : ℝ) * Height.logHeight₁ y +
            ∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
              Height.logHeight₁ ((balancedGen v : 𝓞 K) : K) := by
          congr 1
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Height.logHeight₁_zpow, Int.natAbs_neg]
      _ ≤ (h_K : ℝ) * Height.logHeight₁ y +
            ∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
              ((h_K : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
                unitBalanceConstant K) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun v _ => ?_)
          exact mul_le_mul_of_nonneg_left (balancedGen_logHeight₁_le v) (Nat.cast_nonneg _)
      _ = (h_K : ℝ) * Height.logHeight₁ y +
            (h_K : ℝ) * (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
            unitBalanceConstant K * (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ)) := by
          have hsplit :
              (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
                ((h_K : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
                  unitBalanceConstant K)) =
              (h_K : ℝ) * (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
                Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
              unitBalanceConstant K * (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ)) := by
            calc
              (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
                  ((h_K : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
                    unitBalanceConstant K))
                = (∑ v ∈ P_y, (h_K : ℝ) * (((ord_y v).natAbs : ℝ) *
                    Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))) +
                  ∑ v ∈ P_y, unitBalanceConstant K * ((ord_y v).natAbs : ℝ) := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun v _ => ?_
                    ring
              _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
          rw [hsplit]
          ring
      _ ≤ (h_K : ℝ) * Height.logHeight₁ y +
            (h_K : ℝ) * (2 * Height.logHeight₁ y) +
            unitBalanceConstant K * ((2 / Real.log 2) * Height.logHeight₁ y) := by
          refine add_le_add
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hord_logN_sum (Nat.cast_nonneg _)))
            (mul_le_mul_of_nonneg_left hord_sum (unitBalanceConstant_nonneg K))
      _ = (3 * (h_K : ℝ) + 2 * unitBalanceConstant K / Real.log 2) * Height.logHeight₁ y := by
          ring
  set c_u : ℝ := 3 * (h_K : ℝ) + 2 * unitBalanceConstant K / Real.log 2
  have hct_le : ∀ t : Fin (NumberField.Units.rank K),
      ((c t).natAbs : ℝ) ≤ unitCoordConstant K * c_u * Height.logHeight₁ y := by
    intro t
    have habs : ((c t).natAbs : ℝ) = |(c t : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [habs]
    have h1 := unit_repr_coord_abs_le ζ_sub.prop hu_y_eq t
    have h2 : unitCoordConstant K * Height.logHeight₁ ((u_y : 𝓞 K) : K) ≤
        unitCoordConstant K * (c_u * Height.logHeight₁ y) :=
      mul_le_mul_of_nonneg_left huy_height_le
        (zero_le_one.trans (one_le_unitCoordConstant K))
    linarith [show unitCoordConstant K * (c_u * Height.logHeight₁ y) =
      unitCoordConstant K * c_u * Height.logHeight₁ y by ring]
  have hHy_nn : 0 ≤ Height.logHeight₁ y := Height.zero_le_logHeight₁ y
  have hsum_eg_le :
      (∑ ℓ : Fin r_gen, ((e ℓ).natAbs : ℝ) * Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) ≤
        genConstantH K * Height.logHeight₁ y := by
    have hcomp :
        (∑ ℓ : Fin r_gen, ((e ℓ).natAbs : ℝ) * Height.logHeight₁ ((g ℓ : 𝓞 K) : K)) =
          ∑ idx : ι, ((e₀ idx).natAbs : ℝ) * Height.logHeight₁ ((g₀ idx : 𝓞 K) : K) := by
      dsimp only [g, e, Function.comp_def]
      exact equiv_fin.symm.sum_comp
        (fun idx : ι => ((e₀ idx).natAbs : ℝ) * Height.logHeight₁ ((g₀ idx : 𝓞 K) : K))
    rw [hcomp, Fintype.sum_sum_type]
    dsimp only [g₀, e₀, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_coe_sort P_y (fun v =>
      (((w_K : ℤ) * ord_y v).natAbs : ℝ) * Height.logHeight₁ ((balancedGen v : 𝓞 K) : K))]
    have hleft :
        (∑ t : Fin (NumberField.Units.rank K),
          (((w_K : ℤ) * c t).natAbs : ℝ) *
            Height.logHeight₁ ((NumberField.Units.fundSystem K t : 𝓞 K) : K)) ≤
          (w_K : ℝ) * unitCoordConstant K * c_u *
            (∑ t : Fin (NumberField.Units.rank K),
              Height.logHeight₁ ((NumberField.Units.fundSystem K t : 𝓞 K) : K)) *
            Height.logHeight₁ y := by
      calc
        (∑ t : Fin (NumberField.Units.rank K),
            (((w_K : ℤ) * c t).natAbs : ℝ) *
              Height.logHeight₁ ((NumberField.Units.fundSystem K t : 𝓞 K) : K))
          ≤ ∑ t : Fin (NumberField.Units.rank K),
              ((w_K : ℝ) * (unitCoordConstant K * c_u * Height.logHeight₁ y)) *
                Height.logHeight₁ ((NumberField.Units.fundSystem K t : 𝓞 K) : K) := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Height.zero_le_logHeight₁ _)
            exact mul_le_mul_of_nonneg_left (hct_le t) (Nat.cast_nonneg _)
        _ = _ := by
            rw [← Finset.mul_sum]
            ring
    have hright :
        (∑ v ∈ P_y,
          (((w_K : ℤ) * ord_y v).natAbs : ℝ) *
            Height.logHeight₁ ((balancedGen v : 𝓞 K) : K)) ≤
          (w_K : ℝ) * (2 * (h_K : ℝ) + 2 * unitBalanceConstant K / Real.log 2) *
            Height.logHeight₁ y := by
      calc
        (∑ v ∈ P_y,
            (((w_K : ℤ) * ord_y v).natAbs : ℝ) *
              Height.logHeight₁ ((balancedGen v : 𝓞 K) : K))
          = (w_K : ℝ) * ∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
              Height.logHeight₁ ((balancedGen v : 𝓞 K) : K) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul, mul_assoc]
        _ ≤ (w_K : ℝ) * ∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
              ((h_K : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
                unitBalanceConstant K) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_left (balancedGen_logHeight₁_le v) (Nat.cast_nonneg _)
        _ = (w_K : ℝ) * ((h_K : ℝ) *
              (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
                Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
              unitBalanceConstant K * (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ))) := by
            congr 1
            calc
              (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
                  ((h_K : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) +
                    unitBalanceConstant K))
                = (∑ v ∈ P_y, (h_K : ℝ) * (((ord_y v).natAbs : ℝ) *
                    Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))) +
                  ∑ v ∈ P_y, unitBalanceConstant K * ((ord_y v).natAbs : ℝ) := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun v _ => ?_
                    ring
              _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (w_K : ℝ) * ((h_K : ℝ) * (2 * Height.logHeight₁ y) +
              unitBalanceConstant K * ((2 / Real.log 2) * Height.logHeight₁ y)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact add_le_add
              (mul_le_mul_of_nonneg_left hord_logN_sum (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_left hord_sum (unitBalanceConstant_nonneg K))
        _ = (w_K : ℝ) * (2 * (h_K : ℝ) + 2 * unitBalanceConstant K / Real.log 2) *
              Height.logHeight₁ y := by ring
    have hextra_nn :
        0 ≤ (1 + (w_K : ℝ) * (2 / Real.log 2) +
          (w_K : ℝ) * unitCoordConstant K * c_u * (1 + (NumberField.Units.rank K : ℝ))) *
          Height.logHeight₁ y := by
      have huc_nn : 0 ≤ unitCoordConstant K := zero_le_one.trans (one_le_unitCoordConstant K)
      have hub := unitBalanceConstant_nonneg K
      have hlog2 := Real.log_pos one_lt_two
      dsimp only [c_u]
      positivity
    have hgenH_def :
        genConstantH K * Height.logHeight₁ y =
          (w_K : ℝ) * unitCoordConstant K * c_u *
            (∑ t : Fin (NumberField.Units.rank K),
              Height.logHeight₁ ((NumberField.Units.fundSystem K t : 𝓞 K) : K)) *
            Height.logHeight₁ y +
          (w_K : ℝ) * (2 * (h_K : ℝ) + 2 * unitBalanceConstant K / Real.log 2) *
            Height.logHeight₁ y +
          (1 + (w_K : ℝ) * (2 / Real.log 2) +
            (w_K : ℝ) * unitCoordConstant K * c_u * (1 + (NumberField.Units.rank K : ℝ))) *
            Height.logHeight₁ y := by
      unfold genConstantH
      dsimp only [h_K, w_K, c_u]
      ring
    rw [hgenH_def]
    linarith
  have hA_lower :
      (fieldExponent K : ℝ) * Height.logHeight₁ y ≤ (A : ℝ) * (genConstantW K * W_tilde) := by
    have hz_h : (fieldExponent K : ℝ) * Height.logHeight₁ y = Height.logHeight₁ z_tilde :=
      (Height.logHeight₁_pow y (fieldExponent K)).symm
    rw [hz_h, hz_prod]
    calc
      Height.logHeight₁ (∏ ℓ : Fin r_gen, ((g ℓ : 𝓞 K) : K) ^ (e ℓ))
        ≤ ∑ ℓ : Fin r_gen, Height.logHeight₁ (((g ℓ : 𝓞 K) : K) ^ (e ℓ)) :=
          Height.logHeight₁_prod_le _ _
      _ = ∑ ℓ : Fin r_gen, ((e ℓ).natAbs : ℝ) * Height.logHeight₁ ((g ℓ : 𝓞 K) : K) := by
          refine Finset.sum_congr rfl fun ℓ _ => Height.logHeight₁_zpow _ _
      _ ≤ ∑ ℓ : Fin r_gen, (A : ℝ) * Height.logHeight₁ ((g ℓ : 𝓞 K) : K) := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (Height.zero_le_logHeight₁ _)
          exact_mod_cast hA_ge ℓ
      _ = (A : ℝ) * ∑ ℓ : Fin r_gen, Height.logHeight₁ ((g ℓ : 𝓞 K) : K) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (A : ℝ) * (genConstantW K * W_tilde) :=
          mul_le_mul_of_nonneg_left hsum_g_le (Nat.cast_nonneg A)
  have hA_upper : (A : ℝ) ≤ genConstantH K * Height.logHeight₁ y := by
    obtain ⟨ℓ_max, _, hℓ_max⟩ := Finset.exists_mem_eq_sup' huniv_ne (fun ℓ => (e ℓ).natAbs)
    have hA_eq : A = (e ℓ_max).natAbs := hℓ_max
    rw [hA_eq]
    dsimp only [e, Function.comp_def]
    have huc_nn : 0 ≤ unitCoordConstant K := zero_le_one.trans (one_le_unitCoordConstant K)
    have hub : 0 ≤ unitBalanceConstant K := unitBalanceConstant_nonneg K
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hfund : 0 ≤ ∑ t' : Fin (NumberField.Units.rank K),
        Height.logHeight₁ ((NumberField.Units.fundSystem K t' : 𝓞 K) : K) :=
      Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
    rcases equiv_fin.symm ℓ_max with t | v
    · dsimp only [e₀, Sum.elim_inl]
      rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]
      have h1 : (w_K : ℝ) * ((c t).natAbs : ℝ) ≤
          ((w_K : ℝ) * unitCoordConstant K * c_u) * Height.logHeight₁ y := by
        have hm := mul_le_mul_of_nonneg_left (hct_le t) (Nat.cast_nonneg w_K)
        linarith
      have hcoef : (w_K : ℝ) * unitCoordConstant K * c_u ≤ genConstantH K := by
        unfold genConstantH
        have hmain : (w_K : ℝ) * unitCoordConstant K * c_u * 1 ≤
            (w_K : ℝ) * unitCoordConstant K * c_u *
              (1 + (NumberField.Units.rank K : ℝ) +
                ∑ t' : Fin (NumberField.Units.rank K),
                  Height.logHeight₁ ((NumberField.Units.fundSystem K t' : 𝓞 K) : K)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [c_u]; positivity)
          have hrk : (0 : ℝ) ≤ (NumberField.Units.rank K : ℝ) := Nat.cast_nonneg _
          linarith
        have hw1 : (0 : ℝ) ≤ (w_K : ℝ) *
            (2 * (h_K : ℝ) + 2 * unitBalanceConstant K / Real.log 2 + 2 / Real.log 2) := by
          positivity
        dsimp only [h_K, w_K, c_u] at hmain hw1 ⊢
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hcoef hHy_nn)
    · dsimp only [e₀, Sum.elim_inr]
      rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]
      have hv_le : ((ord_y v.val).natAbs : ℝ) ≤ (2 / Real.log 2) * Height.logHeight₁ y := by
        have hsingle : ((ord_y v.val).natAbs : ℝ) ≤ ∑ v' ∈ P_y, ((ord_y v').natAbs : ℝ) :=
          Finset.single_le_sum (f := fun v' => ((ord_y v').natAbs : ℝ))
            (fun _ _ => Nat.cast_nonneg _) v.prop
        exact hsingle.trans hord_sum
      have h1 : (w_K : ℝ) * ((ord_y v.val).natAbs : ℝ) ≤
          ((w_K : ℝ) * (2 / Real.log 2)) * Height.logHeight₁ y := by
        have hm := mul_le_mul_of_nonneg_left hv_le (Nat.cast_nonneg w_K)
        linarith
      have hcoef : (w_K : ℝ) * (2 / Real.log 2) ≤ genConstantH K := by
        unfold genConstantH
        have hw1 : (0 : ℝ) ≤ (w_K : ℝ) *
            (2 * (h_K : ℝ) + 2 * unitBalanceConstant K / Real.log 2) := by positivity
        have hw2 : (0 : ℝ) ≤ (w_K : ℝ) * unitCoordConstant K * c_u *
            (1 + (NumberField.Units.rank K : ℝ) +
              ∑ t' : Fin (NumberField.Units.rank K),
                Height.logHeight₁ ((NumberField.Units.fundSystem K t' : 𝓞 K) : K)) := by
          dsimp only [c_u]; positivity
        dsimp only [h_K, w_K, c_u] at hw1 hw2 ⊢
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hcoef hHy_nn)
  -- Tracked unit/place partition properties
  have hS_unit_card : S_unit.card ≤ Module.finrank ℚ K := by
    dsimp only [S_unit]
    exact Finset.card_image_le.trans (by simpa using hrank_nat_le)
  have hcover : ∀ ℓ : Fin r_gen, ℓ ∈ S_unit ∨ ∃ v : {v // v ∈ P_y}, ψ v = ℓ := by
    intro ℓ
    rcases hsymm : equiv_fin.symm ℓ with t | v
    · left
      dsimp only [S_unit]
      refine Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ?_⟩
      rw [← hsymm, Equiv.apply_symm_apply]
    · right
      refine ⟨v, ?_⟩
      dsimp only [ψ]
      rw [← hsymm, Equiv.apply_symm_apply]
  have he_ψ : ∀ v : {v // v ∈ P_y},
      ((e (ψ v)).natAbs : ℝ) = (torsionCard K : ℝ) * finitePlaceOrdAbs v.val y := by
    intro v
    dsimp only [e, ψ, Function.comp_def]
    rw [Equiv.symm_apply_apply]
    dsimp only [e₀, Sum.elim_inr, w_K]
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul, hord_eq_finitePlaceOrdAbs v.val]
  exact ⟨r_gen, g, e, A, S_unit, P_y, ψ, hr_pos, hA_pos, hg_ne, hz_prod, hg_unit_at_vx,
    hr_gen_bound, hsum_g_le, hsum_eg_le, hA_ge, hA_lower, hA_upper,
    hS_unit_card, hPy_sub, hcover, he_ψ⟩


end TruthMines.AbcSingleCenterPadeBarrier
