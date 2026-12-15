import Mathlib.Data.Nat.Factorization.Basic
import TruthMines.UnconditionalPrimeGaps.PageAndLogDerivBounds

/-!
# Unconditional W-Trick Elimination of Exceptional (Siegel) Zeros

Combines `landau_page_at_most_one_exceptional` with:
1. `primitive_quadratic_not_dvd_odd_sq` and `primitive_quadratic_not_dvd_sixteen`: the conductor `d`
   of any primitive quadratic Dirichlet character (`IsPrimitive χ`, `χ ^ 2 = 1`) is not divisible by
   `p ^ 2` for any odd prime `p`, nor by `16`, hence divides `8 * ∏_{p ∣ d} p`.
2. `exists_real_zfr_for_bounded_conductors`: for any fixed conductor bound `D₀`, continuity and
   nonvanishing of `L(1, χ)` across the finite family of nonprincipal quadratic characters of level
   `≤ D₀` yield a uniform real zero-free interval `[1 - δ₀, 1]`.
3. `exists_excised_prime_gt_wheel_zero_free`: for any fixed wheel threshold `w₀`, there exists
   `Q_min ≥ 1` such that for every `Q₁ ≥ Q_min`, there is a single prime `p_bad > w₀` (hence coprime
   to the fixed wheel `W₀ = ∏_{p ≤ w₀} p`) such that **every** nonprincipal Dirichlet character `χ`
   of any modulus `q` with `χ.conductor ≤ Q₁` and `¬ (p_bad ∣ χ.conductor)` is zero-free throughout
   `s.re ≥ 1 - cZFR / (2 * logScale Q₁ s.im)`.
-/

set_option autoImplicit false

open scoped BigOperators
open Complex DirichletCharacter Metric Filter Topology

namespace TruthMines.UnconditionalPrimeGaps

/-! ### 1. Conductor radical bound for primitive quadratic characters -/

private lemma zmod_ker_unitsMap_rep {m d : ℕ} [NeZero d] (hm : m ∣ d)
    {u : (ZMod d)ˣ} (hu : u ∈ (ZMod.unitsMap hm).ker) :
    ∃ k : ℤ, (u : ZMod d) = 1 + (k : ZMod d) * (m : ZMod d) := by
  rw [MonoidHom.mem_ker, ZMod.unitsMap_def, ← Units.val_inj, Units.coe_map,
    Units.val_one, MonoidHom.coe_ofClass] at hu
  have hval : ((u : ZMod d).val : ZMod d) = (u : ZMod d) := ZMod.natCast_zmod_val (u : ZMod d)
  have hcast : (((u : ZMod d).val : ℕ) : ZMod m) = 1 := by
    rw [← map_natCast (ZMod.castHom hm (ZMod m)) (u : ZMod d).val, hval]
    exact hu
  have hzero : (((((u : ZMod d).val : ℤ) - 1) : ℤ) : ZMod m) = 0 := by
    push_cast
    rw [hcast, sub_self]
  rcases ZMod.intCast_zmod_eq_zero_iff_dvd _ _ |>.mp hzero with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have : ((u : ZMod d).val : ℤ) = 1 + k * (m : ℤ) := by linarith
  have h1 := congrArg (Int.cast : ℤ → ZMod d) this
  push_cast at h1
  rwa [hval] at h1

private lemma one_add_nilpotent_pow {R : Type*} [CommRing R] {x : R} (hx : x ^ 2 = 0) (j : ℕ) :
    (1 + x) ^ j = 1 + (j : R) * x := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ, ih]
      push_cast
      have : (1 + (j : R) * x) * (1 + x) = 1 + ((j : R) + 1) * x + (j : R) * x ^ 2 := by ring
      rw [this, hx, mul_zero, add_zero]

/-- No odd prime square `p ^ 2` divides the conductor of a primitive quadratic character. -/
theorem primitive_quadratic_not_dvd_odd_sq {d : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hprim : IsPrimitive χ) (hsq : χ ^ 2 = 1)
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ¬ (p ^ 2 ∣ d) := by
  intro hdvd
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp_dvd_d : p ∣ d := dvd_trans (dvd_pow_self p two_ne_zero) hdvd
  let m : ℕ := d / p
  have hmp : m * p = d := Nat.div_mul_cancel hp_dvd_d
  have hm_dvd : m ∣ d := ⟨p, hmp.symm⟩
  have hp_dvd_m : p ∣ m := by
    rcases hdvd with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have : m * p = (p * r) * p := by rw [hmp, hr]; ring
    exact Nat.eq_of_mul_eq_mul_right hp.pos this
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hm_lt : m < d := Nat.div_lt_self hd_pos hp.one_lt
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hmp; exact NeZero.ne d hmp.symm)
  have hfac : FactorsThrough χ m := by
    rw [factorsThrough_iff_ker_unitsMap hm_dvd]
    intro u hu
    rcases zmod_ker_unitsMap_rep hm_dvd hu with ⟨k, hku⟩
    have hm_sq : ((m : ZMod d) * (k : ZMod d)) ^ 2 = 0 := by
      rcases hp_dvd_m with ⟨r, hr⟩
      have hm2_eq : m ^ 2 = d * r := by rw [sq, ← hmp, hr]; ring
      have hm2_zero : (m : ZMod d) ^ 2 = 0 := by
        have h0 : ((m ^ 2 : ℕ) : ZMod d) = 0 := by
          rw [hm2_eq]; push_cast; rw [ZMod.natCast_self, zero_mul]
        simpa using h0
      calc ((m : ZMod d) * (k : ZMod d)) ^ 2 = (m : ZMod d) ^ 2 * (k : ZMod d) ^ 2 := by ring
        _ = 0 := by rw [hm2_zero, zero_mul]
    have hup : (u : ZMod d) ^ p = 1 := by
      rw [hku, mul_comm (k : ZMod d) (m : ZMod d), one_add_nilpotent_pow hm_sq p]
      have hpm0 : ((p : ZMod d) * ((m : ZMod d) * (k : ZMod d))) = 0 := by
        have h1 : (p : ZMod d) * (m : ZMod d) = ((m * p : ℕ) : ZMod d) := by push_cast; ring
        rw [← mul_assoc, h1, hmp, ZMod.natCast_self, zero_mul]
      rw [hpm0, add_zero]
    have hχu2 : χ (u : ZMod d) ^ 2 = 1 := by
      rw [← χ.pow_apply' two_ne_zero, hsq, MulChar.one_apply u.isUnit]
    have hχup : χ (u : ZMod d) ^ p = 1 := by
      rw [← map_pow, hup, map_one]
    rcases hp_odd with ⟨t, ht⟩
    rw [ht, pow_add, pow_one, pow_mul, hχu2, one_pow, one_mul] at hχup
    rw [MonoidHom.mem_ker]
    exact Units.ext hχup
  have hcond_dvd : χ.conductor ∣ m := conductor_dvd_of_mem_conductorSet χ hfac
  have hcond_le : χ.conductor ≤ m := Nat.le_of_dvd hm_pos hcond_dvd
  rw [isPrimitive_def] at hprim
  omega

/-- `16` never divides the conductor of a primitive quadratic character. -/
theorem primitive_quadratic_not_dvd_sixteen {d : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hprim : IsPrimitive χ) (hsq : χ ^ 2 = 1) :
    ¬ (16 ∣ d) := by
  intro hdvd
  rcases hdvd with ⟨r, hr⟩
  have hr_pos : 0 < r := by
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    omega
  let m : ℕ := 8 * r
  let h : ℕ := 4 * r
  have h2m : 2 * m = d := by dsimp [m]; omega
  have hm_dvd : m ∣ d := ⟨2, by linarith⟩
  have hm_lt : m < d := by dsimp [m]; omega
  have hm_pos : 0 < m := by dsimp [m]; omega
  have hfac : FactorsThrough χ m := by
    rw [factorsThrough_iff_ker_unitsMap hm_dvd]
    intro u hu
    rcases zmod_ker_unitsMap_rep hm_dvd hu with ⟨k, hku⟩
    have hχu1 : χ (u : ZMod d) = 1 := by
      rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have hkm0 : ((t + t : ℤ) : ZMod d) * (m : ZMod d) = 0 := by
          have hdm0 : ((2 * m : ℕ) : ZMod d) = 0 := by rw [h2m, ZMod.natCast_self]
          push_cast at hdm0 ⊢
          calc ((t : ZMod d) + (t : ZMod d)) * (m : ZMod d)
              = (t : ZMod d) * (2 * (m : ZMod d)) := by ring
            _ = 0 := by rw [hdm0, mul_zero]
        rw [hku, hkm0, add_zero, map_one]
      · have hkm_eq : ((2 * t + 1 : ℤ) : ZMod d) * (m : ZMod d) = (m : ZMod d) := by
          have hdm0 : ((2 * m : ℕ) : ZMod d) = 0 := by rw [h2m, ZMod.natCast_self]
          push_cast at hdm0 ⊢
          calc (2 * (t : ZMod d) + 1) * (m : ZMod d)
              = (t : ZMod d) * (2 * (m : ZMod d)) + (m : ZMod d) := by ring
            _ = (m : ZMod d) := by rw [hdm0, mul_zero, zero_add]
        have hu_sq : (u : ZMod d) = (1 + (h : ZMod d)) ^ 2 := by
          rw [hku, hkm_eq]
          have hh2 : (h : ZMod d) ^ 2 = 0 := by
            have hh2_eq : h ^ 2 = d * r := by dsimp [h]; rw [hr]; ring
            have h0 : ((h ^ 2 : ℕ) : ZMod d) = 0 := by
              rw [hh2_eq]; push_cast; rw [ZMod.natCast_self, zero_mul]
            simpa using h0
          have h2h : 2 * (h : ZMod d) = (m : ZMod d) := by
            have : 2 * h = m := by dsimp [h, m]; ring
            have h1 := congrArg (Nat.cast : ℕ → ZMod d) this
            simpa using h1
          calc 1 + (m : ZMod d) = 1 + 2 * (h : ZMod d) + (h : ZMod d) ^ 2 := by
                rw [h2h, hh2, add_zero]
            _ = (1 + (h : ZMod d)) ^ 2 := by ring
        have hy_unit : IsUnit (1 + (h : ZMod d)) := by
          have : IsUnit ((1 + (h : ZMod d)) ^ 2) := hu_sq ▸ u.isUnit
          exact (isUnit_pow_iff two_ne_zero).mp this
        rw [hu_sq, map_pow, ← χ.pow_apply' two_ne_zero, hsq, MulChar.one_apply hy_unit]
    rw [MonoidHom.mem_ker]
    exact Units.ext hχu1
  have hcond_dvd : χ.conductor ∣ m := conductor_dvd_of_mem_conductorSet χ hfac
  have hcond_le : χ.conductor ≤ m := Nat.le_of_dvd hm_pos hcond_dvd
  rw [isPrimitive_def] at hprim
  omega

/-- Fixed wheel modulus `W₀(w₀) = ∏_{p ≤ w₀, p prime} p`. -/
def wheelModulus (w₀ : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 w₀).filter Nat.Prime, p

lemma wheelModulus_pos (w₀ : ℕ) : 0 < wheelModulus w₀ := by
  dsimp [wheelModulus]
  refine Finset.prod_pos fun p hp => ?_
  exact (Finset.mem_filter.mp hp).2.pos

/-- If every prime factor of the conductor `d` of a primitive quadratic character is `≤ w₀`,
then `d ∣ 8 * wheelModulus w₀`, and in particular `d ≤ 8 * wheelModulus w₀`. -/
theorem primitive_quadratic_conductor_le_eight_mul_wheel {d w₀ : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hprim : IsPrimitive χ) (hsq : χ ^ 2 = 1)
    (hprimes : ∀ p ∈ d.primeFactors, p ≤ w₀) :
    d ≤ 8 * wheelModulus w₀ := by
  have hW_pos : 0 < 8 * wheelModulus w₀ := Nat.mul_pos (by norm_num) (wheelModulus_pos w₀)
  refine Nat.le_of_dvd hW_pos ?_
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  have hp_dvd_d : p ∣ d := dvd_trans (dvd_pow_self p (by omega)) hpk
  have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_d, NeZero.ne d⟩
  have hp_le : p ≤ w₀ := hprimes p hp_mem
  have hp_in_S : p ∈ (Finset.Icc 1 w₀).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hp_le⟩, hp⟩
  have hp_dvd_W : p ∣ wheelModulus w₀ := Finset.dvd_prod_of_mem _ hp_in_S
  by_cases hp2 : p = 2
  · subst hp2
    have hk_le3 : k ≤ 3 := by
      by_contra hgt
      have h16 : 16 ∣ d := by
        have h4 : 2 ^ 4 ∣ 2 ^ k := pow_dvd_pow 2 (by omega)
        exact dvd_trans (by norm_num : 16 ∣ 2 ^ 4) (dvd_trans h4 hpk)
      exact primitive_quadratic_not_dvd_sixteen hprim hsq h16
    have h2k_8 : 2 ^ k ∣ 8 := by
      have : 8 = 2 ^ 3 := by norm_num
      rw [this]; exact pow_dvd_pow 2 hk_le3
    exact dvd_trans h2k_8 (Nat.dvd_mul_right 8 _)
  · have hk_eq1 : k = 1 := by
      by_contra hne1
      have h2_le : 2 ≤ k := by omega
      have hp2_dvd : p ^ 2 ∣ d := dvd_trans (pow_dvd_pow p h2_le) hpk
      exact primitive_quadratic_not_dvd_odd_sq hprim hsq hp hp2 hp2_dvd
    subst hk_eq1
    rw [pow_one]
    exact dvd_trans hp_dvd_W (Nat.dvd_mul_left _ 8)

/-! ### 2. Uniform real zero-free interval for bounded conductors -/

private lemma finite_quadratic_chars (d : ℕ) [NeZero d] :
    Finite {χ : DirichletCharacter ℂ d // χ ^ 2 = 1} := by
  classical
  let enc : {χ : DirichletCharacter ℂ d // χ ^ 2 = 1} → (ZMod d → Fin 3) :=
    fun χ x =>
      if χ.1 x = 0 then 0 else if χ.1 x = 1 then 1 else 2
  refine Finite.of_injective enc ?_
  intro χ₁ χ₂ heq
  apply Subtype.ext
  ext x
  have h1 := congrFun heq x
  dsimp [enc] at h1
  have hq1 := MulChar.isQuadratic_iff_sq_eq_one.mpr χ₁.2 x
  have hq2 := MulChar.isQuadratic_iff_sq_eq_one.mpr χ₂.2 x
  have h10 : (1 : ℂ) ≠ 0 := one_ne_zero
  have hm10 : (-1 : ℂ) ≠ 0 := by norm_num
  have hm11 : (-1 : ℂ) ≠ 1 := by norm_num
  rcases hq1 with ha | ha | ha <;> rcases hq2 with hb | hb | hb <;>
    simp [ha, hb, h10, hm10, hm11] at h1 ⊢

private lemma exists_real_zfr_single_level (d : ℕ) [NeZero d] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (χ : DirichletCharacter ℂ d), χ ≠ 1 → χ ^ 2 = 1 →
      ∀ β : ℝ, 1 - δ ≤ β → β ≤ 1 → LFunction χ (β : ℂ) ≠ 0 := by
  classical
  have : Finite {χ : DirichletCharacter ℂ d // χ ^ 2 = 1} := finite_quadratic_chars d
  let _ : Fintype {χ : DirichletCharacter ℂ d // χ ^ 2 = 1} := Fintype.ofFinite _
  have hsingle : ∀ (ψ : {χ : DirichletCharacter ℂ d // χ ^ 2 = 1}),
      ∃ δ : ℝ, 0 < δ ∧ (ψ.1 ≠ 1 → ∀ β : ℝ, 1 - δ ≤ β → β ≤ 1 → LFunction ψ.1 (β : ℂ) ≠ 0) := by
    intro ψ
    by_cases hne : ψ.1 = 1
    · exact ⟨1, zero_lt_one, fun h => False.elim (h hne)⟩
    · have hcont : ContinuousAt (LFunction ψ.1) 1 := (differentiable_LFunction hne 1).continuousAt
      have hnz1 : LFunction ψ.1 1 ≠ 0 := LFunction_ne_zero_of_one_le_re ψ.1 (.inl hne) le_rfl
      rcases Metric.continuousAt_iff.mp hcont (‖LFunction ψ.1 1‖ / 2)
        (half_pos (norm_pos_iff.mpr hnz1)) with ⟨δ, hδ_pos, hball⟩
      refine ⟨δ / 2, half_pos hδ_pos, fun _ β hlo hhi => ?_⟩
      have hdist : dist (β : ℂ) 1 < δ := by
        rw [dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith
      have hlt := hball hdist
      rw [dist_eq_norm] at hlt
      intro h0
      rw [h0, zero_sub, norm_neg] at hlt
      linarith [norm_nonneg (LFunction ψ.1 1)]
  have hfinset : ∀ (S : Finset {χ : DirichletCharacter ℂ d // χ ^ 2 = 1}),
      ∃ δ : ℝ, 0 < δ ∧ ∀ ψ ∈ S, ψ.1 ≠ 1 →
        ∀ β : ℝ, 1 - δ ≤ β → β ≤ 1 → LFunction ψ.1 (β : ℂ) ≠ 0 := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · exact ⟨1, zero_lt_one, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    · intro ψ T _ ih
      rcases hsingle ψ with ⟨δ₁, hδ₁_pos, h₁⟩
      rcases ih with ⟨δ₂, hδ₂_pos, h₂⟩
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun φ hφ hne β hlo hhi => ?_⟩
      rcases Finset.mem_insert.mp hφ with rfl | hmem
      · exact h₁ hne β (by linarith [min_le_left δ₁ δ₂]) hhi
      · exact h₂ φ hmem hne β (by linarith [min_le_right δ₁ δ₂]) hhi
  rcases hfinset Finset.univ with ⟨δ, hδ_pos, hall⟩
  exact ⟨δ, hδ_pos, fun χ hne hsq β hlo hhi =>
    hall ⟨χ, hsq⟩ (Finset.mem_univ _) hne β hlo hhi⟩

/-- For any fixed conductor bound `D₀`, there exists `δ₀ > 0` such that no nonprincipal quadratic
Dirichlet character of modulus `2 ≤ d ≤ D₀` vanishes on `[1 - δ₀, 1]`. -/
theorem exists_real_zfr_for_bounded_conductors (D₀ : ℕ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (d : ℕ) [NeZero d], 2 ≤ d → d ≤ D₀ →
      ∀ (χ : DirichletCharacter ℂ d), χ ≠ 1 → χ ^ 2 = 1 →
        ∀ β : ℝ, 1 - δ₀ ≤ β → β ≤ 1 → LFunction χ (β : ℂ) ≠ 0 := by
  induction D₀ with
  | zero =>
      exact ⟨1, zero_lt_one, fun d _ hd2 hd0 => by omega⟩
  | succ m ih =>
      rcases ih with ⟨δ₁, hδ₁_pos, h₁⟩
      by_cases hm2 : 2 ≤ m + 1
      · have hne0 : NeZero (m + 1) := ⟨by omega⟩
        rcases @exists_real_zfr_single_level (m + 1) hne0 with ⟨δ₂, hδ₂_pos, h₂⟩
        refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun d _ hd2 hdm χ hne hsq β hlo hhi => ?_⟩
        rcases Nat.of_le_succ hdm with hle | rfl
        · exact h₁ d hd2 hle χ hne hsq β (by linarith [min_le_left δ₁ δ₂]) hhi
        · exact h₂ χ hne hsq β (by linarith [min_le_right δ₁ δ₂]) hhi
      · exact ⟨δ₁, hδ₁_pos, fun d _ hd2 hdm => by omega⟩

/-! ### 3. Master W-Trick Excised-Prime Zero-Free Region Theorem -/

/-- **Unconditional Wheel-Compatible Landau–Page Zero-Free Region**:
For every fixed wheel prime threshold `w₀`, there exists `Q_min ≥ 1` such that for every
`Q₁ ≥ Q_min`, there exists a single prime `p_bad > w₀` (hence `¬ (p_bad ∣ wheelModulus w₀)`)
such that **every** nonprincipal Dirichlet character `χ` modulo any `q ≥ 1` with
`χ.conductor ≤ Q₁` and `¬ (p_bad ∣ χ.conductor)` is zero-free across
`1 - cZFR / (2 * logScale Q₁ s.im) ≤ s.re`. -/
theorem exists_excised_prime_gt_wheel_zero_free (w₀ : ℕ) :
    ∃ Q_min : ℕ, 1 ≤ Q_min ∧ ∀ {Q₁ : ℕ}, Q_min ≤ Q₁ →
      ∃ p_bad : ℕ, Nat.Prime p_bad ∧ w₀ < p_bad ∧
        ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
          χ ≠ 1 → χ.conductor ≤ Q₁ → ¬ (p_bad ∣ χ.conductor) →
          ∀ {s : ℂ}, 1 - cZFR / (2 * logScale Q₁ s.im) ≤ s.re →
            LFunction χ s ≠ 0 := by
  rcases exists_real_zfr_for_bounded_conductors (8 * wheelModulus w₀) with ⟨δ₀, hδ₀_pos, hno_small⟩
  let Q_min : ℕ := ⌈Real.exp (cZFR / δ₀)⌉₊ + 1
  refine ⟨Q_min, by dsimp [Q_min]; omega, fun {Q₁} hQ₁_ge => ?_⟩
  have hQ₁_1 : 1 ≤ Q₁ := le_trans (by dsimp [Q_min]; omega) hQ₁_ge
  have hwidth_le : cZFR / (2 * logScale Q₁ 0) ≤ δ₀ := by
    have hexp_le : Real.exp (cZFR / δ₀) ≤ (Q₁ : ℝ) := by
      calc Real.exp (cZFR / δ₀) ≤ (⌈Real.exp (cZFR / δ₀)⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (Q_min : ℝ) := by dsimp [Q_min]; push_cast; linarith
        _ ≤ (Q₁ : ℝ) := by exact_mod_cast hQ₁_ge
    have hlog_ge : cZFR / δ₀ ≤ Real.log ((Q₁ : ℝ) * 4) := by
      rw [← Real.log_exp (cZFR / δ₀)]
      exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_pos (cZFR / δ₀)])
    have hL_ge : cZFR / δ₀ ≤ 2 * logScale Q₁ 0 := by
      dsimp [logScale]
      rw [abs_zero, zero_add]
      have hpos : 0 ≤ cZFR / δ₀ := div_nonneg cZFR_pos.le hδ₀_pos.le
      linarith
    have h2L_pos : 0 < 2 * logScale Q₁ 0 := mul_pos zero_lt_two (logScale_pos hQ₁_1 0)
    rw [div_le_iff₀ h2L_pos]
    have := (div_le_iff₀ hδ₀_pos).mp hL_ge
    linarith
  by_cases hexc : ∃ (d_bad : ℕ), 2 ≤ d_bad ∧ d_bad ≤ Q₁ ∧
      ∃ (hne : NeZero d_bad) (χ_bad : DirichletCharacter ℂ d_bad),
        @IsPrimitive ℂ _ d_bad χ_bad ∧ χ_bad ^ 2 = 1 ∧
        ∃ β_bad : ℝ, 1 - cZFR / (2 * logScale Q₁ 0) ≤ β_bad ∧
          @LFunction d_bad hne χ_bad (β_bad : ℂ) = 0
  · rcases hexc with ⟨d_bad, hd_bad2, hd_bad_le, hne_bad, χ_bad, hprim_bad, hsq_bad,
      β_bad, hβ_bad, hz_bad⟩
    have hχ_bad_ne : χ_bad ≠ 1 := by
      intro h1
      have hc1 : χ_bad.conductor = 1 := by
        rw [h1]; exact @conductor_one ℂ _ d_bad hne_bad
      rw [isPrimitive_def] at hprim_bad
      omega
    have : NeZero d_bad := hne_bad
    have hβ_bad_le1 : β_bad ≤ 1 := by
      by_contra hgt; push Not at hgt
      exact LFunction_ne_zero_of_one_le_re χ_bad (.inl hχ_bad_ne)
        (by simpa using hgt.le) hz_bad
    have hnot_all_le : ¬ (∀ p ∈ d_bad.primeFactors, p ≤ w₀) := by
      intro hall_le
      have hd_le_wheel : d_bad ≤ 8 * wheelModulus w₀ :=
        @primitive_quadratic_conductor_le_eight_mul_wheel d_bad w₀ hne_bad χ_bad
          hprim_bad hsq_bad hall_le
      exact @hno_small d_bad hne_bad hd_bad2 hd_le_wheel χ_bad hχ_bad_ne hsq_bad β_bad
        (by linarith) hβ_bad_le1 hz_bad
    push Not at hnot_all_le
    rcases hnot_all_le with ⟨p_bad, hp_mem, hp_gt⟩
    rcases Nat.mem_primeFactors.mp hp_mem with ⟨hp_prime, hp_dvd_bad, _⟩
    refine ⟨p_bad, hp_prime, hp_gt, fun {q} _ χ hχ hcond_le hndvd {s} hs => ?_⟩
    have hs_pos : 0 < s.re := by
      have h60 : 60 ≤ logScale Q₁ s.im := sixty_le_logScale hQ₁_1 s.im
      have h1 : cZFR / (2 * logScale Q₁ s.im) ≤ 1 / 2 := by
        dsimp [cZFR]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    refine LFunction_ne_zero_of_conductor_zfr hχ hcond_le hndvd hs_pos ?_
    intro d _ hd2 hd_le hndvd_d χ₀ hprim₀
    have hχ₀_ne : χ₀ ≠ 1 := by
      intro h1; rw [isPrimitive_def, h1, conductor_one] at hprim₀; omega
    by_cases hcond : χ₀ ^ 2 ≠ 1 ∨ s.im ≠ 0
    · refine LFunction_zero_free_region hd2 hχ₀_ne ?_ hcond
      have hLd : logScale d s.im ≤ 2 * logScale Q₁ s.im := by
        have h1 : logScale d s.im ≤ logScale Q₁ s.im :=
          logScale_mono_left (by omega) hd_le s.im
        have h2 : 0 < logScale Q₁ s.im := logScale_pos hQ₁_1 s.im
        linarith
      have hdiv : cZFR / (2 * logScale Q₁ s.im) ≤ cZFR / logScale d s.im :=
        div_le_div_of_nonneg_left cZFR_pos.le (logScale_pos (by omega) s.im) hLd
      linarith
    · push Not at hcond
      rcases hcond with ⟨hsq₀, him0⟩
      intro hz₀
      have hs_eq : s = (s.re : ℂ) := by apply Complex.ext <;> simp [him0]
      rw [hs_eq] at hz₀
      rw [him0] at hs
      rcases @landau_page_at_most_one_exceptional Q₁ d d_bad _ hne_bad hQ₁_1
        hd2 hd_le hd_bad2 hd_bad_le χ₀ χ_bad hprim₀ hprim_bad hsq₀ hsq_bad
        s.re β_bad hs hz₀ hβ_bad hz_bad with ⟨rfl, _⟩
      exact hndvd_d hp_dvd_bad
  · rcases Nat.exists_infinite_primes (w₀ + 1) with ⟨p_bad, hp_ge, hp_prime⟩
    refine ⟨p_bad, hp_prime, by omega, fun {q} _ χ hχ hcond_le hndvd {s} hs => ?_⟩
    have hs_pos : 0 < s.re := by
      have h60 : 60 ≤ logScale Q₁ s.im := sixty_le_logScale hQ₁_1 s.im
      have h1 : cZFR / (2 * logScale Q₁ s.im) ≤ 1 / 2 := by
        dsimp [cZFR]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    refine LFunction_ne_zero_of_conductor_zfr hχ hcond_le hndvd hs_pos ?_
    intro d hne_d hd2 hd_le _ χ₀ hprim₀
    have hχ₀_ne : χ₀ ≠ 1 := by
      intro h1; rw [isPrimitive_def, h1, conductor_one] at hprim₀; omega
    by_cases hcond : χ₀ ^ 2 ≠ 1 ∨ s.im ≠ 0
    · refine LFunction_zero_free_region hd2 hχ₀_ne ?_ hcond
      have hLd : logScale d s.im ≤ 2 * logScale Q₁ s.im := by
        have h1 : logScale d s.im ≤ logScale Q₁ s.im :=
          logScale_mono_left (by omega) hd_le s.im
        have h2 : 0 < logScale Q₁ s.im := logScale_pos hQ₁_1 s.im
        linarith
      have hdiv : cZFR / (2 * logScale Q₁ s.im) ≤ cZFR / logScale d s.im :=
        div_le_div_of_nonneg_left cZFR_pos.le (logScale_pos (by omega) s.im) hLd
      linarith
    · push Not at hcond
      rcases hcond with ⟨hsq₀, him0⟩
      intro hz₀
      have hs_eq : s = (s.re : ℂ) := by apply Complex.ext <;> simp [him0]
      rw [hs_eq] at hz₀
      rw [him0] at hs
      exact hexc ⟨d, hd2, hd_le, hne_d, χ₀, hprim₀, hsq₀, s.re, hs, hz₀⟩

end TruthMines.UnconditionalPrimeGaps
