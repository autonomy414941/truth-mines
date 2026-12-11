import TruthMines.DirichletTwistLandauAndPolyaBarriers.PolyaVinogradovAndGaussSumNorm
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Five-Way Non-Weakening Equivalence of Dirichlet GRH, Critical-Strip Zero Symmetry, Imprimitive `Re s = 0` Zero-Lattice Barriers, and Coprime Twist Entireness

Formalizes the complete analytic `L`-function reduction and symmetry tower connecting Mathlib's
`DirichletCharacter.LFunction`, `riemannZeta`, and `@[wikidata Q205966] RiemannHypothesis` to
Alpöge's `ExtendedRiemannHypothesis.lean` and Banks's four-form equivalence table
(`arXiv:2612.09198` §3.1, §8, and §10.1 Table 2):

1. **Euler Factor Nonvanishing on `Re s > 0` and Level-Change Zero Invariance
   (`eulerFactor_ne_zero_of_pos_re`, `LFunction_changeLevel_eq_zero_iff_of_pos_re`)**:
   Proves `1 - z * p ^ (-s) ≠ 0` whenever `2 ≤ p`, `‖z‖ ≤ 1`, and `0 < s.re`, establishing that
   level-change Euler factors introduce no zeros anywhere in the open right half-plane `Re s > 0`.
2. **Primitive Functional-Equation Zero Symmetry in the Critical Strip
   (`isPrimitive_inv`, `gammaFactor_ne_zero_of_pos_re`, `primitive_LFunction_zero_symm`)**:
   Combines `IsPrimitive.completedLFunction_one_sub`, Archimedean `Gammaℝ` nonvanishing on
   `Re s > 0`, and unit-circle root-number nonvanishing (`rootNumber_ne_zero_of_isPrimitive` from
   `PolyaVinogradovAndGaussSumNorm`) to prove `LFunction χ s = 0 ↔ LFunction χ⁻¹ (1 - s) = 0`
   for every primitive character `χ` and `0 < s.re < 1`.
3. **Complete Classification of `riemannZeta` Zeros on `Re s ≤ 0` and `N = 1` Equivalence with
   Mathlib's `RiemannHypothesis` (`riemannZeta_eq_zero_iff_trivial_of_re_le_zero`,
   `dirichlet_grh_level_one_iff_riemannHypothesis`)**:
   Proves unconditionally that on `Re s ≤ 0`, `riemannZeta s = 0 ↔ ∃ n : ℕ, s = -2 * (n + 1)`, and
   deduces exact equivalence between `N = 1` critical-strip localization of `DirichletCharacter.LFunction`
   and Mathlib's `@[wikidata Q205966] RiemannHypothesis`.
4. **Entire Continuation Uniqueness and Five-Way Non-Weakening Dirichlet GRH Equivalence
   (`exists_unique_entire_dirichlet_L_continuation`, `dirichlet_grh_five_way_equivalence`)**:
   Proves for every fixed base modulus `M₀ : ℕ` (`[NeZero M₀]`, covering `M₀ = 1680` and
   `M₀ = 18480 = 2^4 * 3 * 5 * 7 * 11`) the unconditional equivalence of:
   - `DirichletGRHMultipleHalfPlane M₀` (zero-freeness on `Re s > 1 / 2` restricted to moduli `M₀ ∣ q`),
   - `DirichletGRHHalfPlane` (zero-freeness on `Re s > 1 / 2` across all moduli `N ≥ 1`),
   - `DirichletGRHPrimitiveStrip` (critical-line localization `Re s = 1 / 2` on `0 < Re s < 1` for primitive `χ`),
   - `DirichletGRHAllStrip` (critical-line localization `Re s = 1 / 2` on `0 < Re s < 1` for all `χ`),
   - `AlpogeExtendedRiemannHypothesisForm` (the entire-continuation statement of `ExtendedRiemannHypothesis.lean`),
   together with unconditional implication of Mathlib's `RiemannHypothesis`.
5. **Imprimitive `Re s = 0` Infinite Zero-Lattice Barrier and Coprime Twist Non-Principality
   (`imprimitive_LFunction_imaginary_axis_zeros_barrier`, `coprime_twist_nonprincipal_and_entire`)**:
   Proves that imprimitive level changes acquire infinitely many vertical-lattice zeros
   `s_k = (2 π k / log p) i` on `Re s = 0` whenever `p ∣ N` and `χ p = 1`, while twisting **every**
   character `ψ` modulo `q₀` by a non-principal character `χ_d` modulo a coprime `d` yields a
   strictly non-principal character `ψ.mul χ_d ≠ 1` with globally entire `LFunction (ψ.mul χ_d)`
   and `LFunction (ψ.mul χ_d) 1 ≠ 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.DirichletTwistLandauAndPolyaBarriers

open scoped Real Topology
open Complex DirichletCharacter Finset Filter

/-! ## Euler factor nonvanishing on `Re s > 0` and level-change zero invariance -/

/-- For `p ≥ 2` and `s ∈ ℂ` with `0 < s.re`, the norm of `(p : ℂ) ^ (-s)` is strictly `< 1`. -/
theorem norm_natCast_cpow_neg_lt_one {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  have hp_ne0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  rw [Complex.cpow_def_of_ne_zero hp_ne0 (-s)]
  have hlog_eq : Complex.log (p : ℂ) = ((Real.log (p : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast p, Complex.ofReal_log (Nat.cast_nonneg p)]
  rw [hlog_eq, Complex.norm_exp]
  have hre : (((Real.log (p : ℝ) : ℝ) : ℂ) * (-s)).re = Real.log (p : ℝ) * (-s.re) := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      zero_mul, sub_zero]
  rw [hre, Real.exp_lt_one_iff]
  exact mul_neg_of_pos_of_neg hlog_pos (neg_lt_zero.mpr hs)

/-- Every local Euler factor `1 - z * p ^ (-s)` with `2 ≤ p` and `‖z‖ ≤ 1` is nonzero on `Re s > 0`. -/
theorem eulerFactor_ne_zero_of_pos_re {p : ℕ} (hp : 2 ≤ p) {z : ℂ} (hz : ‖z‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) :
    1 - z * (p : ℂ) ^ (-s) ≠ 0 := by
  intro hzero
  have heq : z * (p : ℂ) ^ (-s) = 1 := sub_eq_zero.mp hzero |>.symm
  have hnorm1 : ‖z * (p : ℂ) ^ (-s)‖ = 1 := by rw [heq, norm_one]
  have hlt : ‖z * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    have hp_lt := norm_natCast_cpow_neg_lt_one hp hs
    calc ‖z‖ * ‖(p : ℂ) ^ (-s)‖
        ≤ 1 * ‖(p : ℂ) ^ (-s)‖ :=
          mul_le_mul_of_nonneg_right hz (norm_nonneg _)
      _ = ‖(p : ℂ) ^ (-s)‖ := one_mul _
      _ < 1 := hp_lt
  linarith

/-- Any finite product of Dirichlet-character Euler factors over `N.primeFactors` is nonzero on
`Re s > 0`. -/
theorem prod_eulerFactor_ne_zero_of_pos_re {M : ℕ} [NeZero M] (N : ℕ)
    (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : 0 < s.re) :
    (∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (-s))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  exact eulerFactor_ne_zero_of_pos_re hp_prime.two_le (DirichletCharacter.norm_le_one χ _) hs

/-- On `Re s > 0` (away from the trivial-character pole `s = 1`), changing the modulus level from
`M` to `N` (`M ∣ N`) preserves zeros of `DirichletCharacter.LFunction` identically. -/
theorem LFunction_changeLevel_eq_zero_iff_of_pos_re {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ∣ N) (χ : DirichletCharacter ℂ M) {s : ℂ}
    (hχs : χ ≠ 1 ∨ s ≠ 1) (hs : 0 < s.re) :
    LFunction (changeLevel hMN χ) s = 0 ↔ LFunction χ s = 0 := by
  rw [LFunction_changeLevel hMN χ hχs, mul_eq_zero]
  have hprod : (∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (-s))) ≠ 0 :=
    prod_eulerFactor_ne_zero_of_pos_re N χ hs
  exact ⟨fun h => h.resolve_right hprod, fun h => Or.inl h⟩

/-! ## Archimedean Gamma nonvanishing and primitive critical-strip zero symmetry -/

/-- The inverse of a primitive Dirichlet character is also primitive. -/
theorem isPrimitive_inv {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    (χ⁻¹).IsPrimitive := by
  rw [IsPrimitive] at hχ ⊢
  rw [conductor_inv, hχ]

/-- The Archimedean Gamma factor `gammaFactor χ s` has no zeros in the open right half-plane
`Re s > 0`. -/
theorem gammaFactor_ne_zero_of_pos_re {N : ℕ} (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 0 < s.re) :
    gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with heven | hodd
  · rw [heven.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [hodd.gammaFactor_def]
    refine Complex.Gammaℝ_ne_zero_of_re_pos ?_
    simp only [Complex.add_re, Complex.one_re]
    linarith

/-- **Critical-Strip Functional-Equation Zero Symmetry**:
For every primitive Dirichlet character `χ : DirichletCharacter ℂ N` and every `s ∈ ℂ` in the open
critical strip `0 < s.re < 1`, `L(s, χ) = 0 ↔ L(1 - s, χ⁻¹) = 0`. -/
theorem primitive_LFunction_zero_symm {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    LFunction χ s = 0 ↔ LFunction χ⁻¹ (1 - s) = 0 := by
  have hs_ne0 : s ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hs0; linarith
  have h1s_re : 0 < (1 - s).re := by
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have h1s_ne0 : 1 - s ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at h1s_re; linarith
  have hγ_s : gammaFactor χ s ≠ 0 := gammaFactor_ne_zero_of_pos_re χ hs0
  have hγ_1s : gammaFactor χ⁻¹ (1 - s) ≠ 0 := gammaFactor_ne_zero_of_pos_re χ⁻¹ h1s_re
  rw [LFunction_eq_completed_div_gammaFactor χ s (.inl hs_ne0),
      LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (.inl h1s_ne0)]
  rw [div_eq_zero_iff, div_eq_zero_iff]
  have hcomp_iff :
      completedLFunction χ s = 0 ↔ completedLFunction χ⁻¹ (1 - s) = 0 := by
    have hfe := hχ.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at hfe
    rw [hfe]
    have hN_ne0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hpow_ne0 : (N : ℂ) ^ ((1 - s) - 1 / 2) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hN_ne0]
      exact Complex.exp_ne_zero _
    have hroot_ne0 : rootNumber χ ≠ 0 := rootNumber_ne_zero_of_isPrimitive hχ
    have hcoef_ne0 : (N : ℂ) ^ ((1 - s) - 1 / 2) * rootNumber χ ≠ 0 :=
      mul_ne_zero hpow_ne0 hroot_ne0
    rw [mul_eq_zero]
    exact ⟨fun h => h.resolve_left hcoef_ne0, fun h => Or.inr h⟩
  constructor
  · intro h
    exact Or.inl (hcomp_iff.mp (h.resolve_right hγ_s))
  · intro h
    exact Or.inl (hcomp_iff.mpr (h.resolve_right hγ_1s))

/-! ## Complete classification of `riemannZeta` zeros on `Re s ≤ 0` and `N = 1` RH equivalence -/

/-- **Complete Classification of `riemannZeta` Zeros in the Closed Left Half-Plane `Re s ≤ 0`**:
For every `s ∈ ℂ` with `s.re ≤ 0`, `riemannZeta s = 0` if and only if `s` is a negative even integer
`-2 * (n + 1)` (`n : ℕ`). -/
theorem riemannZeta_eq_zero_iff_trivial_of_re_le_zero {s : ℂ} (hs : s.re ≤ 0) :
    riemannZeta s = 0 ↔ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
  constructor
  · intro hzero
    have hs_ne0 : s ≠ 0 := by
      intro h0
      rw [h0, riemannZeta_zero] at hzero
      norm_num at hzero
    have h1s_ge1 : 1 ≤ (1 - s).re := by
      simp only [Complex.sub_re, Complex.one_re]; linarith
    have h1s_ne0 : 1 - s ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at h1s_ge1
      linarith
    have hζ_1s : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1s_ge1
    rw [riemannZeta_def_of_ne_zero h1s_ne0] at hζ_1s
    have hcomp_1s : completedRiemannZeta (1 - s) ≠ 0 := by
      intro hc0
      apply hζ_1s
      rw [hc0, zero_div]
    have hcomp_s : completedRiemannZeta s ≠ 0 := by
      rwa [completedRiemannZeta_one_sub s] at hcomp_1s
    rw [riemannZeta_def_of_ne_zero hs_ne0, div_eq_zero_iff] at hzero
    have hγ0 : Gammaℝ s = 0 := hzero.resolve_left hcomp_s
    obtain ⟨m, hm⟩ := Complex.Gammaℝ_eq_zero_iff.mp hγ0
    rcases m with _ | n
    · exfalso
      apply hs_ne0
      simpa using hm
    · refine ⟨n, ?_⟩
      push_cast at hm ⊢
      ring_nf at hm ⊢
      exact hm
  · rintro ⟨n, rfl⟩
    exact riemannZeta_neg_two_mul_nat_add_one n

/-- Critical-strip zero localization for `DirichletCharacter.LFunction` at modulus `N = 1` is
unconditionally equivalent to Mathlib's `@[wikidata Q205966] RiemannHypothesis`. -/
theorem dirichlet_grh_level_one_iff_riemannHypothesis :
    (∀ (χ : DirichletCharacter ℂ 1) (s : ℂ),
      0 < s.re → s.re < 1 → LFunction χ s = 0 → s.re = 1 / 2) ↔
    RiemannHypothesis := by
  constructor
  · intro h1 s hζ hnot_triv _hs_ne1
    by_cases hs_le0 : s.re ≤ 0
    · exfalso
      apply hnot_triv
      obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_trivial_of_re_le_zero hs_le0).mp hζ
      exact ⟨n, by simpa using hn⟩
    · by_cases hs_ge1 : 1 ≤ s.re
      · exact False.elim (riemannZeta_ne_zero_of_one_le_re hs_ge1 hζ)
      · have hs0 : 0 < s.re := not_le.mp hs_le0
        have hs1 : s.re < 1 := not_le.mp hs_ge1
        have hL : LFunction (1 : DirichletCharacter ℂ 1) s = 0 := by
          rwa [LFunction_modOne_eq]
        exact h1 1 s hs0 hs1 hL
  · intro hRH χ s hs0 hs1 hL
    rw [LFunction_modOne_eq] at hL
    have hs_ne1 : s ≠ 1 := by
      intro h; rw [h, Complex.one_re] at hs1; linarith
    have hnot_triv : ¬∃ n : ℕ, s = -2 * (↑n + 1) := by
      rintro ⟨n, rfl⟩
      have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
        norm_num [Complex.mul_re, Complex.add_re]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    exact hRH s hL hnot_triv hs_ne1

/-! ## Entire continuation bridge to Alpöge's `ExtendedRiemannHypothesis.lean` and 5-way GRH equivalence -/

/-- Canonical entire continuation of `(if χ = 1 then s - 1 else 1) * LSeries (χ ·) s` to all of `ℂ`,
matching `LFunctionTrivChar₁ N` when `χ = 1` and `LFunction χ` when `χ ≠ 1`. -/
noncomputable def canonicalEntireDirichletL {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) : ℂ → ℂ := by
  classical
  exact if χ = 1 then LFunctionTrivChar₁ N else LFunction χ

/-- `canonicalEntireDirichletL χ` is globally complex-differentiable on `ℂ`, agrees with
`(if χ = 1 then s - 1 else 1) * LSeries (χ ·) s` on `Re s > 1`, and satisfies
`canonicalEntireDirichletL χ s = (if χ = 1 then s - 1 else 1) * LFunction χ s` for all `s ≠ 1`. -/
theorem canonicalEntireDirichletL_spec {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    Differentiable ℂ (canonicalEntireDirichletL χ) ∧
    (∀ s : ℂ, 1 < s.re →
      canonicalEntireDirichletL χ s =
        (by classical exact if χ = 1 then s - 1 else 1) * LSeries (fun n => χ n) s) ∧
    (∀ s : ℂ, s ≠ 1 →
      canonicalEntireDirichletL χ s =
        (by classical exact if χ = 1 then s - 1 else 1) * LFunction χ s) := by
  classical
  by_cases hχ : χ = 1
  · subst hχ
    refine ⟨?_, ?_, ?_⟩
    · simpa [canonicalEntireDirichletL] using differentiable_LFunctionTrivChar₁ N
    · intro s hs
      have hs_ne1 : s ≠ 1 := by
        intro h; rw [h, Complex.one_re] at hs; linarith
      simp only [canonicalEntireDirichletL, ↓reduceIte, LFunctionTrivChar₁,
        Function.update_of_ne hs_ne1, LFunctionTrivChar]
      rw [LFunction_eq_LSeries 1 hs]
    · intro s hs_ne1
      simp only [canonicalEntireDirichletL, ↓reduceIte, LFunctionTrivChar₁,
        Function.update_of_ne hs_ne1, LFunctionTrivChar]
  · refine ⟨?_, ?_, ?_⟩
    · simpa [canonicalEntireDirichletL, hχ] using differentiable_LFunction hχ
    · intro s hs
      simp only [canonicalEntireDirichletL, hχ, ↓reduceIte, one_mul]
      exact LFunction_eq_LSeries χ hs
    · intro s _hs_ne1
      simp [canonicalEntireDirichletL, hχ]

/-- **Uniqueness of the Entire Dirichlet `L`-Continuation on All of `ℂ`**:
Any entire function `L : ℂ → ℂ` agreeing with `(if χ = 1 then s - 1 else 1) * LSeries (χ ·) s` on
`Re s > 1` is identically equal to `canonicalEntireDirichletL χ` on all of `ℂ`. -/
theorem entire_dirichlet_L_eq_canonical {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {L : ℂ → ℂ} (hL_diff : Differentiable ℂ L)
    (hL_ser : ∀ s : ℂ, 1 < s.re →
      L s = (by classical exact if χ = 1 then s - 1 else 1) * LSeries (fun n => χ n) s) :
    L = canonicalEntireDirichletL χ := by
  obtain ⟨hcan_diff, hcan_ser, _⟩ := canonicalEntireDirichletL_spec χ
  have hL_an : AnalyticOnNhd ℂ L Set.univ :=
    (Differentiable.differentiableOn hL_diff).analyticOnNhd isOpen_univ
  have hcan_an : AnalyticOnNhd ℂ (canonicalEntireDirichletL χ) Set.univ :=
    (Differentiable.differentiableOn hcan_diff).analyticOnNhd isOpen_univ
  have hev : L =ᶠ[𝓝 (2 : ℂ)] canonicalEntireDirichletL χ := by
    have hnhds : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)
    filter_upwards [hnhds] with z hz
    rw [hL_ser z hz, hcan_ser z hz]
  exact AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) hL_an hcan_an (z₀ := (2 : ℂ)) hev

/-- Form 1 (Banks Table 2 (i), generalized to arbitrary base modulus `M₀`):
Zero-freeness of `L(s, χ)` on `Re s > 1 / 2` restricted to moduli `q` divisible by `M₀`
(covering `M₀ = 1680` and `M₀ = 18480 = 2^4 * 3 * 5 * 7 * 11`). -/
def DirichletGRHMultipleHalfPlane (M₀ : ℕ) : Prop :=
  ∀ (q : ℕ) [NeZero q], M₀ ∣ q →
    ∀ (χ : DirichletCharacter ℂ q) (s : ℂ),
      (χ ≠ 1 ∨ s ≠ 1) → 1 / 2 < s.re → LFunction χ s ≠ 0

/-- Form 2 (Banks Table 2 (ii)):
Zero-freeness of `L(s, χ)` on `Re s > 1 / 2` across all moduli `N ≥ 1`. -/
def DirichletGRHHalfPlane : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    (χ ≠ 1 ∨ s ≠ 1) → 1 / 2 < s.re → LFunction χ s ≠ 0

/-- Form 3 (Banks Table 2 (iii)):
All critical-strip zeros (`0 < Re s < 1`) of primitive Dirichlet `L`-functions lie on `Re s = 1 / 2`. -/
def DirichletGRHPrimitiveStrip : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ.IsPrimitive → ∀ (s : ℂ), 0 < s.re → s.re < 1 → LFunction χ s = 0 → s.re = 1 / 2

/-- Form 4 (Banks Table 2 (iv)):
All critical-strip zeros (`0 < Re s < 1`) of arbitrary-level Dirichlet `L`-functions lie on
`Re s = 1 / 2`. -/
def DirichletGRHAllStrip : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → LFunction χ s = 0 → s.re = 1 / 2

/-- Form 5 (Alpöge's `ExtendedRiemannHypothesis.lean` formulation):
For every modulus `q` (`[NeZero q]`) and every `χ : DirichletCharacter ℂ q`, there exists an entire
continuation `L` of `(if χ = 1 then s - 1 else 1) * LSeries (χ ·) s` from `Re s > 1` whose zeros in
`0 < Re ρ < 1` satisfy `Re ρ = 1 / 2`. -/
def AlpogeExtendedRiemannHypothesisForm : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    ∃ L : ℂ → ℂ,
      Differentiable ℂ L ∧
      (∀ s : ℂ, 1 < s.re →
        L s = (by classical exact if χ = 1 then s - 1 else 1) * LSeries (fun n => χ n) s) ∧
      ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → L ρ = 0 → ρ.re = 1 / 2

/-- **Five-Way Non-Weakening Equivalence of Dirichlet GRH & Reduction to `RiemannHypothesis`**:
For any fixed base modulus `M₀ : ℕ` (`[NeZero M₀]`), `DirichletGRHMultipleHalfPlane M₀`,
`DirichletGRHHalfPlane`, `DirichletGRHPrimitiveStrip`, `DirichletGRHAllStrip`, and
`AlpogeExtendedRiemannHypothesisForm` are unconditionally mutually equivalent, and each implies
Mathlib's `@[wikidata Q205966] RiemannHypothesis`. -/
theorem dirichlet_grh_five_way_equivalence (M₀ : ℕ) [NeZero M₀] :
    (DirichletGRHMultipleHalfPlane M₀ ↔ DirichletGRHHalfPlane) ∧
    (DirichletGRHHalfPlane ↔ DirichletGRHPrimitiveStrip) ∧
    (DirichletGRHPrimitiveStrip ↔ DirichletGRHAllStrip) ∧
    (DirichletGRHAllStrip ↔ AlpogeExtendedRiemannHypothesisForm) ∧
    (AlpogeExtendedRiemannHypothesisForm → RiemannHypothesis) := by
  have h12 : DirichletGRHMultipleHalfPlane M₀ → DirichletGRHHalfPlane := by
    intro h1 N _ χ s hχs hs_half hzero
    let q : ℕ := M₀ * N
    have hq0 : NeZero q := ⟨mul_ne_zero (NeZero.ne M₀) (NeZero.ne N)⟩
    have hM₀q : M₀ ∣ q := dvd_mul_right M₀ N
    have hNq : N ∣ q := dvd_mul_left N M₀
    let χ' : DirichletCharacter ℂ q := @changeLevel ℂ _ N q hNq χ
    have hχs' : χ' ≠ 1 ∨ s ≠ 1 := by
      rcases hχs with hχ | hs1
      · left
        intro h1'
        exact hχ ((@changeLevel_eq_one_iff ℂ _ N q hq0 χ hNq).mp h1')
      · exact Or.inr hs1
    have hL_eq :
        @LFunction q hq0 χ' s =
          LFunction χ s * ∏ p ∈ q.primeFactors, (1 - χ p * (p : ℂ) ^ (-s)) :=
      @LFunction_changeLevel N q _ hq0 hNq χ s hχs
    have hne : @LFunction q hq0 χ' s ≠ 0 := @h1 q hq0 hM₀q χ' s hχs' hs_half
    rw [hL_eq, hzero, zero_mul] at hne
    exact hne rfl
  have h23 : DirichletGRHHalfPlane → DirichletGRHPrimitiveStrip := by
    intro h2 N _ χ hprim s hs0 hs1 hzero
    have hs_ne1 : s ≠ 1 := by
      intro h; rw [h, Complex.one_re] at hs1; linarith
    by_contra hne_half
    rcases lt_or_gt_of_ne hne_half with hlt | hgt
    · have h1s_gt : 1 / 2 < (1 - s).re := by
        simp only [Complex.sub_re, Complex.one_re]; linarith
      have h1s_ne1 : 1 - s ≠ 1 := by
        intro h
        have hre : (1 - s).re = 1 := by rw [h, Complex.one_re]
        simp only [Complex.sub_re, Complex.one_re] at hre
        linarith
      have hzero_inv : LFunction χ⁻¹ (1 - s) = 0 :=
        (primitive_LFunction_zero_symm hprim hs0 hs1).mp hzero
      exact h2 N χ⁻¹ (1 - s) (.inr h1s_ne1) h1s_gt hzero_inv
    · exact h2 N χ s (.inr hs_ne1) hgt hzero
  have h34 : DirichletGRHPrimitiveStrip → DirichletGRHAllStrip := by
    intro h3 N _ χ s hs0 hs1 hzero
    have hs_ne1 : s ≠ 1 := by
      intro h; rw [h, Complex.one_re] at hs1; linarith
    rcases (⟨χ.conductor, rfl⟩ : ∃ f : ℕ, f = χ.conductor) with ⟨f, hf_eq⟩
    have hf0 : NeZero f := ⟨hf_eq ▸ χ.conductor_ne_zero⟩
    have hfN : f ∣ N := hf_eq ▸ χ.conductor_dvd_level
    let χ₀ : DirichletCharacter ℂ f :=
      hf_eq ▸ χ.primitiveCharacter
    have hχ_eq : @changeLevel ℂ _ f N hfN χ₀ = χ := by
      subst hf_eq
      exact χ.changeLevel_primitiveCharacter
    have hprim₀ : χ₀.IsPrimitive := by
      subst hf_eq
      exact χ.primitiveCharacter_isPrimitive
    rw [← hχ_eq] at hzero
    have hzero₀ : @LFunction f hf0 χ₀ s = 0 :=
      (@LFunction_changeLevel_eq_zero_iff_of_pos_re f N hf0 _ hfN χ₀ s (.inr hs_ne1) hs0).mp hzero
    exact @h3 f hf0 χ₀ hprim₀ s hs0 hs1 hzero₀
  have h45 : DirichletGRHAllStrip → AlpogeExtendedRiemannHypothesisForm := by
    intro h4 q _ χ
    obtain ⟨hdiff, hser, haway⟩ := canonicalEntireDirichletL_spec χ
    refine ⟨canonicalEntireDirichletL χ, hdiff, hser, fun ρ hρ0 hρ1 hL0 => ?_⟩
    have hρ_ne1 : ρ ≠ 1 := by
      intro h; rw [h, Complex.one_re] at hρ1; linarith
    rw [haway ρ hρ_ne1] at hL0
    have hfac_ne0 : ((by classical exact if χ = 1 then ρ - 1 else 1) : ℂ) ≠ 0 := by
      classical
      split_ifs with hχ
      · exact sub_ne_zero.mpr hρ_ne1
      · exact one_ne_zero
    have hLf0 : LFunction χ ρ = 0 := (mul_eq_zero.mp hL0).resolve_left hfac_ne0
    exact h4 q χ ρ hρ0 hρ1 hLf0
  have h51 : AlpogeExtendedRiemannHypothesisForm → DirichletGRHMultipleHalfPlane M₀ := by
    intro h5 q _ _hM₀q χ s hχs hs_half hLf0
    by_cases hs_ge1 : 1 ≤ s.re
    · exact LFunction_ne_zero_of_one_le_re χ hχs hs_ge1 hLf0
    · have hs1 : s.re < 1 := not_le.mp hs_ge1
      have hs0 : 0 < s.re := by linarith
      have hs_ne1 : s ≠ 1 := by
        intro h; rw [h, Complex.one_re] at hs1; linarith
      obtain ⟨L, hL_diff, hL_ser, hL_zeros⟩ := h5 q χ
      have hL_eq : L = canonicalEntireDirichletL χ :=
        entire_dirichlet_L_eq_canonical χ hL_diff hL_ser
      obtain ⟨_, _, hcan_away⟩ := canonicalEntireDirichletL_spec χ
      have hLs0 : L s = 0 := by
        rw [hL_eq, hcan_away s hs_ne1, hLf0, mul_zero]
      have hre_half : s.re = 1 / 2 := hL_zeros s hs0 hs1 hLs0
      linarith
  have h21 : DirichletGRHHalfPlane → DirichletGRHMultipleHalfPlane M₀ :=
    fun h2 q _ _ χ s hχs hs => h2 q χ s hχs hs
  refine ⟨⟨h12, h21⟩, ⟨h23, fun h3 => h12 (h51 (h45 (h34 h3)))⟩,
    ⟨h34, fun h4 => h23 (h12 (h51 (h45 h4)))⟩,
    ⟨h45, fun h5 => h34 (h23 (h12 (h51 h5)))⟩, ?_⟩
  intro h5
  have h4 : DirichletGRHAllStrip := h34 (h23 (h12 (h51 h5)))
  exact dirichlet_grh_level_one_iff_riemannHypothesis.mp (fun χ s hs0 hs1 hL => h4 1 χ s hs0 hs1 hL)

/-! ## Imprimitive `Re s = 0` infinite zero-lattice barrier and coprime twist non-principality -/

/-- **Imprimitive Imaginary-Axis Infinite Zero-Lattice Barrier**:
Whenever `M ∣ N`, `p ∈ N.primeFactors`, and `χ : DirichletCharacter ℂ M` satisfies `χ p = 1`
(for example when `χ = 1` and `p ∣ N` with `p ∤ 1`, or whenever `χ` splits at an extra prime `p ∣ N`),
the lifted imprimitive `L`-function `LFunction (changeLevel hMN χ)` vanishes along the infinite
vertical arithmetic progression `s_k = ((2 * π * k / log p : ℝ) : ℂ) * I` (`k ∈ ℤ`) on the boundary
line `Re s = 0`. Consequently, critical-strip GRH for arbitrary-level characters **cannot** be
strengthened from the open strip `0 < Re s < 1` to the closed strip `0 ≤ Re s ≤ 1`. -/
theorem imprimitive_LFunction_imaginary_axis_zeros_barrier {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ∣ N) (χ : DirichletCharacter ℂ M) {p : ℕ}
    (hp : p ∈ N.primeFactors) (hχp : χ p = 1) :
    let sOf : ℤ → ℂ := fun k => (((2 * Real.pi * (k : ℝ) / Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I
    Function.Injective sOf ∧
    ∀ k : ℤ, (sOf k).re = 0 ∧ sOf k ≠ 1 ∧ LFunction (changeLevel hMN χ) (sOf k) = 0 := by
  intro sOf
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hp_ne0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hlog_ne0 : Real.log (p : ℝ) ≠ 0 := hlog_pos.ne'
  have hlog_c_ne0 : ((Real.log (p : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_ne0
  refine ⟨?_, fun k => ?_⟩
  · intro j k hjk
    have him : (sOf j).im = (sOf k).im := congrArg Complex.im hjk
    have him_eval : ∀ m : ℤ, (sOf m).im = 2 * Real.pi * (m : ℝ) / Real.log (p : ℝ) := by
      intro m
      dsimp [sOf]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [him_eval j, him_eval k] at him
    have hmul : 2 * Real.pi * (j : ℝ) = 2 * Real.pi * (k : ℝ) :=
      (div_left_inj' hlog_ne0).mp him
    have h2pi_ne0 : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hreal : (j : ℝ) = (k : ℝ) := mul_left_cancel₀ h2pi_ne0 hmul
    exact Int.cast_injective hreal
  · have hre : (sOf k).re = 0 := by
      dsimp [sOf]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hne1 : sOf k ≠ 1 := by
      intro h1
      have h1re : (sOf k).re = 1 := by rw [h1, Complex.one_re]
      linarith
    refine ⟨hre, hne1, ?_⟩
    rw [LFunction_changeLevel hMN χ (.inr hne1)]
    have hfac0 : 1 - χ p * (p : ℂ) ^ (-sOf k) = 0 := by
      rw [hχp, one_mul]
      have hpow1 : (p : ℂ) ^ (-sOf k) = 1 := by
        rw [Complex.cpow_def_of_ne_zero hp_ne0 (-sOf k)]
        have hlog_eq : Complex.log (p : ℂ) = ((Real.log (p : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast p, Complex.ofReal_log (Nat.cast_nonneg p)]
        rw [hlog_eq]
        have hexp_arg :
            ((Real.log (p : ℝ) : ℝ) : ℂ) * (-sOf k) =
              ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          dsimp [sOf]
          rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul,
            Complex.ofReal_ofNat, Complex.ofReal_intCast]
          field_simp [hlog_c_ne0]
          push_cast
          ring
        rw [hexp_arg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
      rw [hpow1, sub_self]
    rw [Finset.prod_eq_zero hp hfac0, mul_zero]

/-- **Coprime Twist Non-Principality and Global Entire Continuation**:
Let `q₀` and `d` be coprime positive moduli (`Nat.Coprime q₀ d`) and let `χ_d : DirichletCharacter ℂ d`
be non-principal (`χ_d ≠ 1`). Then for **every** Dirichlet character `ψ : DirichletCharacter ℂ q₀`
(including the principal character `ψ = 1`), the twisted product
`ψ.mul χ_d : DirichletCharacter ℂ (Nat.lcm q₀ d)` is strictly non-principal (`ψ.mul χ_d ≠ 1`), its
Dirichlet `L`-function `LFunction (ψ.mul χ_d)` is globally entire on all of `ℂ` (no pole at `s = 1`),
and `LFunction (ψ.mul χ_d) 1 ≠ 0`. -/
theorem coprime_twist_nonprincipal_and_entire {q₀ d : ℕ} [NeZero q₀] [NeZero d]
    (hcop : Nat.Coprime q₀ d) {χ_d : DirichletCharacter ℂ d} (hχ_d : χ_d ≠ 1)
    (ψ : DirichletCharacter ℂ q₀) :
    let hL0 : NeZero (Nat.lcm q₀ d) := ⟨Nat.lcm_ne_zero (NeZero.ne q₀) (NeZero.ne d)⟩
    ψ.mul χ_d ≠ 1 ∧
    Differentiable ℂ (@LFunction (Nat.lcm q₀ d) hL0 (ψ.mul χ_d)) ∧
    @LFunction (Nat.lcm q₀ d) hL0 (ψ.mul χ_d) 1 ≠ 0 := by
  have hL0 : NeZero (Nat.lcm q₀ d) := ⟨Nat.lcm_ne_zero (NeZero.ne q₀) (NeZero.ne d)⟩
  have hne1 : ψ.mul χ_d ≠ 1 := by
    intro hmul1
    have hdef :
        changeLevel (Nat.dvd_lcm_left q₀ d) ψ * changeLevel (Nat.dvd_lcm_right q₀ d) χ_d = 1 :=
      hmul1
    have heq_inv :
        changeLevel (Nat.dvd_lcm_right q₀ d) χ_d =
          changeLevel (Nat.dvd_lcm_left q₀ d) (ψ⁻¹) := by
      rw [map_inv]
      exact mul_eq_one_iff_eq_inv'.mp hdef
    have hft : (changeLevel (Nat.dvd_lcm_right q₀ d) χ_d).FactorsThrough q₀ := by
      rw [heq_inv]
      exact (ψ⁻¹).changeLevel_factorsThrough (Nat.dvd_lcm_left q₀ d)
    have hcond_dvd_q₀ :
        (changeLevel (Nat.dvd_lcm_right q₀ d) χ_d).conductor ∣ q₀ :=
      (changeLevel (Nat.dvd_lcm_right q₀ d) χ_d).conductor_dvd_of_mem_conductorSet hft
    rw [χ_d.conductor_changeLevel (Nat.dvd_lcm_right q₀ d)] at hcond_dvd_q₀
    have hcond_dvd_d : χ_d.conductor ∣ d := χ_d.conductor_dvd_level
    have hcond_dvd_gcd : χ_d.conductor ∣ Nat.gcd q₀ d :=
      Nat.dvd_gcd hcond_dvd_q₀ hcond_dvd_d
    rw [hcop.gcd_eq_one] at hcond_dvd_gcd
    have hcond_eq1 : χ_d.conductor = 1 := Nat.dvd_one.mp hcond_dvd_gcd
    exact hχ_d (χ_d.eq_one_iff_conductor_eq_one.mpr hcond_eq1)
  exact ⟨hne1, differentiable_LFunction hne1, LFunction_apply_one_ne_zero hne1⟩

end TruthMines.DirichletTwistLandauAndPolyaBarriers
