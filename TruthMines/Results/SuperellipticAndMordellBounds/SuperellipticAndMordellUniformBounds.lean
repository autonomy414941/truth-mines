module

public import TruthMines.Results.SuperellipticAndMordellBounds.HyperellipticCurveUniformBounds
public import TruthMines.Core.Analysis.SubexponentialGrowth

/-!
# Curve- and Field-Uniform Sub-Exponential Bounds for General Superelliptic and Mordell Equations

This module proves the main uniform theorems of the package `TruthMines.SuperellipticAndMordellBounds`
in pure-kernel Lean 4 (zero `sorry`, zero `native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only):

1. **General Superelliptic Curve- and Field-Uniform Bound** (`superelliptic_equation_curve_field_uniform_subexponential`):
   For every degree bound `d_max : ℕ`, every exponent `m ≥ 3`, every polynomial degree `r ≥ 3`, and
   every `ε > 0`, letting `n_{m,r} := m ^ 2 * (m - 1) * r * (r - 1) * (r - 2)`, there exist
   constants `C_0, C_1 > 0` (depending only on `d_max, m, r, ε`) such that for every number field `K`
   with `[K : ℚ] ≤ d_max`, every separable polynomial `f : K[X]` of degree `r`, every `b ∈ K \ {0}`,
   every finite set `S : Finset (FinitePlace K)`, and every `S`-integral solution `(x, y) ∈ K × K`
   to `f(x) = b y^m`,
   `h_K(x) ≤ C_0 * H(f) + C_0 * |D_K|^{n_{m,r} + ε} * rad_K(f, b)^{n_{m,r} - 1 + ε} * exp(C_1 * subexpPsi(max (r_K(S)) 16))`.

2. **Mordell Equation Curve- and Field-Uniform Bound** (`mordell_equation_curve_field_uniform_subexponential`):
   Specializing to `y^2 = x^3 + k` (`k ∈ K \ {0}`, `[K : ℚ] ≤ d_max`, `IsSIntegral S x`) via
   `f(X) = X^3 + k`, `b = 1` and bounding `curveRadicalNorm (X^3 + C k) 1 ≤ 3^{2 d_max} * paramRadicalNorm k`
   from `discr (X^3 + C k) = -27 k^2`, we obtain
   `h_K(x) ≤ C_0 * h_K(k) + C_0 * |D_K|^{24 + ε} * paramRadicalNorm(k)^{23 + ε} * exp(C_1 * subexpPsi(max (r_K(S)) 16))`.
   This complements the modularity-based `K = ℚ` bounds of von Känel–Matschke (2023) across
   arbitrary bounded-degree number fields `[K : ℚ] ≤ d_max`. Compared against specializing
   Bérczes et al. (2025, `Forum Math.` 37(1), 135–158, Theorem 2.1(i), Eq. (2.8)) to `m = 2`,
   `r = 3`, `f(X) = X^3 + k` (`k ∈ O_S \ {0}`), and `b = 1` (where `N_S(b)^{16 r^3} = N_S(1)^{432} = 1`
   and `k` enters through the multiplicative polynomial height `H(f^*)^{50 d r^4} = exp(4050 d h_K(k))`
   alongside `(432 |S|)^{6480 |S|} |D_K|^{216} Q_S^{540}`), combining the uniform Kummer-tower
   reduction with `linear_discriminant_uniform_abc_bound` replaces the exponential height factor
   `exp(4050 d h_K(k))` by linear `C_0 h_K(k)` plus the squarefree radical `paramRadicalNorm(k)^{23 + ε}`,
   lowers `|D_K|^{216}` to `|D_K|^{24 + ε}`, eliminates `(432 |S|)^{6480 |S|}`, and lowers
   `Q_S^{540}` to `exp(C_1 * subexpPsi(max (r_K(S)) 16))`.

3. **Non-Vacuity Witnesses**:
   Explicitly instantiates both theorems over `ℚ` (`(2, 1)` on `X^3 - X = 6 y^3` and `(2, 3)` on
   `3^2 = 2^3 + 1`).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Classical BigOperators NumberField Polynomial nonZeroDivisors
open NumberField Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.SzpiroAndEffectiveShafarevich

open TruthMines.Core.Analysis.SubexponentialGrowth (subexpPsi subexpPsi_ge_2)

namespace TruthMines.SuperellipticAndMordellBounds

universe u

/-! ## Section 1: Superelliptic Kummer-Cyclotomic `S`-Unit Cross-Ratio Helpers -/

private lemma finitePlace_finset_sum_le {M : Type*} [Field M] [NumberField M]
    (𝔓 : FinitePlace M) {ι : Type*} (s : Finset ι) (g : ι → M) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ i ∈ s, 𝔓 (g i) ≤ B) :
    𝔓 (∑ i ∈ s, g i) ≤ B := by
  induction s using Finset.cons_induction with
  | empty => simpa using hB
  | cons a t hat ih =>
    rw [Finset.sum_cons]
    have ha : 𝔓 (g a) ≤ B := hg a (Finset.mem_cons_self a t)
    have ht : 𝔓 (∑ i ∈ t, g i) ≤ B := ih fun i hi => hg i (Finset.mem_cons_of_mem hi)
    exact (FinitePlace.add_le 𝔓 _ _).trans (max_le ha ht)

private lemma sub_pow_eq_mul_geom_sum₂ {R : Type*} [CommRing R] (a b : R) (m : ℕ) :
    a ^ m - b ^ m = (a - b) * ∑ j ∈ Finset.range m, a ^ j * b ^ (m - 1 - j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.succ_sub_one, Nat.sub_self, pow_zero, mul_one, mul_add]
    have hsum :
        (∑ j ∈ Finset.range m, a ^ j * b ^ (m - j)) =
          b * ∑ j ∈ Finset.range m, a ^ j * b ^ (m - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hexp : m - j = (m - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hsum, ← mul_assoc, mul_comm (a - b) b, mul_assoc, ← ih]
    ring

private lemma finitePlace_sub_eq_of_sub_pow_eq {M : Type*} [Field M] [NumberField M]
    (𝔓 : FinitePlace M) {m : ℕ} (hm1 : 1 ≤ m) {a b : M} {q : ℝ} (hq : 0 < q)
    (ha : 𝔓 a ≤ q) (hb : 𝔓 b ≤ q) (hpow : 𝔓 (a ^ m - b ^ m) = q ^ m) :
    𝔓 (a - b) = q := by
  let S_sum : M := ∑ j ∈ Finset.range m, a ^ j * b ^ (m - 1 - j)
  have hsub_le : 𝔓 (a - b) ≤ q := by
    rw [sub_eq_add_neg]
    have h := FinitePlace.add_le 𝔓 a (-b)
    rw [map_neg_eq_map] at h
    exact h.trans (max_le ha hb)
  have hsum_le : 𝔓 S_sum ≤ q ^ (m - 1) := by
    dsimp only [S_sum]
    refine finitePlace_finset_sum_le 𝔓 (Finset.range m) _ (pow_nonneg hq.le _) fun j hj => ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    rw [map_mul, map_pow, map_pow]
    have h1 : 𝔓 a ^ j ≤ q ^ j := pow_le_pow_left₀ (apply_nonneg 𝔓 a) ha j
    have h2 : 𝔓 b ^ (m - 1 - j) ≤ q ^ (m - 1 - j) :=
      pow_le_pow_left₀ (apply_nonneg 𝔓 b) hb (m - 1 - j)
    have hmul : 𝔓 a ^ j * 𝔓 b ^ (m - 1 - j) ≤ q ^ j * q ^ (m - 1 - j) :=
      mul_le_mul h1 h2 (pow_nonneg (apply_nonneg 𝔓 b) _) (pow_nonneg hq.le _)
    have hexp : j + (m - 1 - j) = m - 1 := by omega
    rwa [← pow_add, hexp] at hmul
  have hprod : 𝔓 (a - b) * 𝔓 S_sum = q * q ^ (m - 1) := by
    rw [← map_mul, ← sub_pow_eq_mul_geom_sum₂ a b m, hpow]
    have hexp : m = 1 + (m - 1) := by omega
    conv_lhs => rw [hexp, pow_add, pow_one]
  have hsum_pos : 0 < q ^ (m - 1) := pow_pos hq (m - 1)
  refine le_antisymm hsub_le ?_
  by_contra hlt
  push Not at hlt
  have h1 : 𝔓 (a - b) * 𝔓 S_sum ≤ 𝔓 (a - b) * q ^ (m - 1) :=
    mul_le_mul_of_nonneg_left hsum_le (apply_nonneg 𝔓 (a - b))
  have h2 : 𝔓 (a - b) * q ^ (m - 1) < q * q ^ (m - 1) :=
    mul_lt_mul_of_pos_right hlt hsum_pos
  linarith

set_option maxHeartbeats 400000 in
private lemma superelliptic_crossRatios_are_sUnits
    {K M : Type u} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    {f : K[X]} (hsep : f.Separable) (hr1 : 1 ≤ f.natDegree) {b : K} (hb : b ≠ 0)
    {m : ℕ} (hm3 : 3 ≤ m) (hm_ne : (m : K) ≠ 0)
    {S : Finset (FinitePlace K)} {x : K} (hxS : IsSIntegral S x)
    {α₁ α₂ α₃ ζ ρ₁ ρ₂ : M}
    (hα₁ : Polynomial.eval α₁ (f.map (algebraMap K M)) = 0)
    (hα₂ : Polynomial.eval α₂ (f.map (algebraMap K M)) = 0)
    (hα₃ : Polynomial.eval α₃ (f.map (algebraMap K M)) = 0)
    (h₁₂ : α₁ ≠ α₂) (h₁₃ : α₁ ≠ α₃) (h₂₃ : α₂ ≠ α₃)
    (hx₃ : algebraMap K M x ≠ α₃)
    (hζ : ζ ^ m = 1)
    (hρ₁ : ρ₁ ^ m = (algebraMap K M x - α₁) / (algebraMap K M x - α₃))
    (hρ₂ : ρ₂ ^ m = (algebraMap K M x - α₂) / (algebraMap K M x - α₃))
    (hz₁_0 : (ρ₂ - 1) / (ρ₁ - 1) ≠ 0)
    (h1z₁_0 : 1 - (ρ₂ - 1) / (ρ₁ - 1) ≠ 0)
    (hz₂_0 : (ρ₂ - ζ) / (ρ₁ - ζ) ≠ 0)
    (h1z₂_0 : 1 - (ρ₂ - ζ) / (ρ₁ - ζ) ≠ 0) :
    let T_all : Finset (FinitePlace M) :=
      liftFinitePlaceSet M (S ∪ curveBadPlaces f b ∪ sUnitSupport (m : K) hm_ne)
    IsSUnit T_all ((ρ₂ - 1) / (ρ₁ - 1)) ∧
    IsSUnit T_all (1 - (ρ₂ - 1) / (ρ₁ - 1)) ∧
    IsSUnit T_all ((ρ₂ - ζ) / (ρ₁ - ζ)) ∧
    IsSUnit T_all (1 - (ρ₂ - ζ) / (ρ₁ - ζ)) := by
  intro T_all
  let x_M : M := algebraMap K M x
  have hm1 : 1 ≤ m := by omega
  have hρ₁_m1 : ρ₁ - 1 ≠ 0 := by
    intro h0
    have h1 : ρ₁ = 1 := sub_eq_zero.mp h0
    have hpow : ρ₁ ^ m = 1 := by rw [h1, one_pow]
    rw [hρ₁, div_eq_one_iff_eq (sub_ne_zero.mpr hx₃)] at hpow
    exact h₁₃ (by linear_combination -hpow)
  have hρ₁_mζ : ρ₁ - ζ ≠ 0 := by
    intro h0
    have h1 : ρ₁ = ζ := sub_eq_zero.mp h0
    have hpow : ρ₁ ^ m = 1 := by rw [h1, hζ]
    rw [hρ₁, div_eq_one_iff_eq (sub_ne_zero.mpr hx₃)] at hpow
    exact h₁₃ (by linear_combination -hpow)
  have h1z₁_eq : 1 - (ρ₂ - 1) / (ρ₁ - 1) = (ρ₁ - ρ₂) / (ρ₁ - 1) := by
    field_simp [hρ₁_m1]; ring
  have h1z₂_eq : 1 - (ρ₂ - ζ) / (ρ₁ - ζ) = (ρ₁ - ρ₂) / (ρ₁ - ζ) := by
    field_simp [hρ₁_mζ]; ring
  have hlocal :
      ∀ 𝔓 : FinitePlace M, 𝔓 ∉ T_all →
        𝔓 ((ρ₂ - 1) / (ρ₁ - 1)) = 1 ∧
        𝔓 (1 - (ρ₂ - 1) / (ρ₁ - 1)) = 1 ∧
        𝔓 ((ρ₂ - ζ) / (ρ₁ - ζ)) = 1 ∧
        𝔓 (1 - (ρ₂ - ζ) / (ρ₁ - ζ)) = 1 := by
    intro 𝔓 hnot
    have hv_not :
        restrictFinitePlace K 𝔓 ∉ S ∪ curveBadPlaces f b ∪ sUnitSupport (m : K) hm_ne :=
      fun hmem => hnot ((mem_liftFinitePlaceSet_iff _ 𝔓).mpr hmem)
    have hv_not_S : restrictFinitePlace K 𝔓 ∉ S := fun h =>
      hv_not (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hv_not_bad : restrictFinitePlace K 𝔓 ∉ curveBadPlaces f b := fun h =>
      hv_not (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have h𝔓_x : 𝔓 x_M ≤ 1 :=
      (finitePlace_algebraMap_le_one_iff 𝔓 x).mpr (hxS (restrictFinitePlace K 𝔓) hv_not_S)
    obtain ⟨h_int, h_diff⟩ :=
      roots_integral_and_unit_diffs_in_any_extension hsep hr1 hb 𝔓 hv_not_bad
    have hα₁_le1 : 𝔓 α₁ ≤ 1 := h_int α₁ hα₁
    have hα₂_le1 : 𝔓 α₂ ≤ 1 := h_int α₂ hα₂
    have hα₃_le1 : 𝔓 α₃ ≤ 1 := h_int α₃ hα₃
    have hdiff₁₂ : 𝔓 (α₂ - α₁) = 1 := h_diff α₂ α₁ hα₂ hα₁ h₁₂.symm
    have hdiff₁₃ : 𝔓 (α₃ - α₁) = 1 := h_diff α₃ α₁ hα₃ hα₁ h₁₃.symm
    have hdiff₂₃ : 𝔓 (α₃ - α₂) = 1 := h_diff α₃ α₂ hα₃ hα₂ h₂₃.symm
    have h𝔓_ζ : 𝔓 ζ = 1 := by
      have hp : 𝔓 ζ ^ m = 1 := by rw [← map_pow, hζ, map_one]
      have hnn := apply_nonneg 𝔓 ζ
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 𝔓 ζ ^ m < 1 := pow_lt_one₀ hnn hlt (by omega)
        linarith
      · have : 1 < 𝔓 ζ ^ m := one_lt_pow₀ hgt (by omega)
        linarith
    have hsub_le1 : ∀ α : M, 𝔓 α ≤ 1 → 𝔓 (x_M - α) ≤ 1 := by
      intro α hα
      rw [sub_eq_add_neg]
      have h := FinitePlace.add_le 𝔓 x_M (-α)
      rw [map_neg_eq_map] at h
      exact h.trans (max_le h𝔓_x hα)
    have hxα₁_le1 : 𝔓 (x_M - α₁) ≤ 1 := hsub_le1 α₁ hα₁_le1
    have hxα₂_le1 : 𝔓 (x_M - α₂) ≤ 1 := hsub_le1 α₂ hα₂_le1
    have hxα₃_le1 : 𝔓 (x_M - α₃) ≤ 1 := hsub_le1 α₃ hα₃_le1
    have h_max_x₁₃ : max (𝔓 (x_M - α₁)) (𝔓 (x_M - α₃)) = 1 := by
      refine le_antisymm (max_le hxα₁_le1 hxα₃_le1) ?_
      have h1 : α₃ - α₁ = (x_M - α₁) - (x_M - α₃) := by ring
      have h2 := FinitePlace.add_le 𝔓 (x_M - α₁) (-(x_M - α₃))
      rw [map_neg_eq_map, ← sub_eq_add_neg, ← h1, hdiff₁₃] at h2
      exact h2
    have h_max_x₂₃ : max (𝔓 (x_M - α₂)) (𝔓 (x_M - α₃)) = 1 := by
      refine le_antisymm (max_le hxα₂_le1 hxα₃_le1) ?_
      have h1 : α₃ - α₂ = (x_M - α₂) - (x_M - α₃) := by ring
      have h2 := FinitePlace.add_le 𝔓 (x_M - α₂) (-(x_M - α₃))
      rw [map_neg_eq_map, ← sub_eq_add_neg, ← h1, hdiff₂₃] at h2
      exact h2
    have hρ₁_pow_1 : ρ₁ ^ m - 1 ^ m = (α₃ - α₁) / (x_M - α₃) := by
      rw [one_pow]; dsimp only [x_M]; rw [hρ₁]
      field_simp [sub_ne_zero.mpr hx₃]; ring
    have hρ₂_pow_1 : ρ₂ ^ m - 1 ^ m = (α₃ - α₂) / (x_M - α₃) := by
      rw [one_pow]; dsimp only [x_M]; rw [hρ₂]
      field_simp [sub_ne_zero.mpr hx₃]; ring
    have hρ₁_pow_ζ : ρ₁ ^ m - ζ ^ m = (α₃ - α₁) / (x_M - α₃) := by
      rw [hζ, ← one_pow m]; exact hρ₁_pow_1
    have hρ₂_pow_ζ : ρ₂ ^ m - ζ ^ m = (α₃ - α₂) / (x_M - α₃) := by
      rw [hζ, ← one_pow m]; exact hρ₂_pow_1
    have hρ₁₂_pow : ρ₁ ^ m - ρ₂ ^ m = (α₂ - α₁) / (x_M - α₃) := by
      dsimp only [x_M]; rw [hρ₁, hρ₂]
      field_simp [sub_ne_zero.mpr hx₃]; ring
    by_cases hx₃_eq1 : 𝔓 (x_M - α₃) = 1
    · have hρ₁_le1 : 𝔓 ρ₁ ≤ 1 := by
        have hp : 𝔓 ρ₁ ^ m ≤ 1 := by
          rw [← map_pow, hρ₁, map_div₀, hx₃_eq1, div_one]
          exact hxα₁_le1
        by_contra hgt
        push Not at hgt
        have : 1 < 𝔓 ρ₁ ^ m := one_lt_pow₀ hgt (by omega)
        linarith
      have hρ₂_le1 : 𝔓 ρ₂ ≤ 1 := by
        have hp : 𝔓 ρ₂ ^ m ≤ 1 := by
          rw [← map_pow, hρ₂, map_div₀, hx₃_eq1, div_one]
          exact hxα₂_le1
        by_contra hgt
        push Not at hgt
        have : 1 < 𝔓 ρ₂ ^ m := one_lt_pow₀ hgt (by omega)
        linarith
      have hρ₁m1 : 𝔓 (ρ₁ - 1) = 1 :=
        finitePlace_sub_eq_of_sub_pow_eq 𝔓 hm1 zero_lt_one hρ₁_le1 (by simp)
          (by rw [hρ₁_pow_1, map_div₀, hdiff₁₃, hx₃_eq1, div_one, one_pow])
      have hρ₂m1 : 𝔓 (ρ₂ - 1) = 1 :=
        finitePlace_sub_eq_of_sub_pow_eq 𝔓 hm1 zero_lt_one hρ₂_le1 (by simp)
          (by rw [hρ₂_pow_1, map_div₀, hdiff₂₃, hx₃_eq1, div_one, one_pow])
      have hρ₁mζ : 𝔓 (ρ₁ - ζ) = 1 :=
        finitePlace_sub_eq_of_sub_pow_eq 𝔓 hm1 zero_lt_one hρ₁_le1 h𝔓_ζ.le
          (by rw [hρ₁_pow_ζ, map_div₀, hdiff₁₃, hx₃_eq1, div_one, one_pow])
      have hρ₂mζ : 𝔓 (ρ₂ - ζ) = 1 :=
        finitePlace_sub_eq_of_sub_pow_eq 𝔓 hm1 zero_lt_one hρ₂_le1 h𝔓_ζ.le
          (by rw [hρ₂_pow_ζ, map_div₀, hdiff₂₃, hx₃_eq1, div_one, one_pow])
      have hρ₁₂m : 𝔓 (ρ₁ - ρ₂) = 1 :=
        finitePlace_sub_eq_of_sub_pow_eq 𝔓 hm1 zero_lt_one hρ₁_le1 hρ₂_le1
          (by rw [hρ₁₂_pow, map_div₀, hdiff₁₂, hx₃_eq1, div_one, one_pow])
      rw [h1z₁_eq, h1z₂_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [map_div₀, hρ₂m1, hρ₁m1, div_one]
      · rw [map_div₀, hρ₁₂m, hρ₁m1, div_one]
      · rw [map_div₀, hρ₂mζ, hρ₁mζ, div_one]
      · rw [map_div₀, hρ₁₂m, hρ₁mζ, div_one]
    · have hx₃_lt1 : 𝔓 (x_M - α₃) < 1 := lt_of_le_of_ne hxα₃_le1 hx₃_eq1
      have hx₃_pos : 0 < 𝔓 (x_M - α₃) :=
        lt_of_le_of_ne (apply_nonneg 𝔓 _) (Ne.symm (fun h0 => sub_ne_zero.mpr hx₃ ((map_eq_zero 𝔓).mp h0)))
      have hx₁_eq1 : 𝔓 (x_M - α₁) = 1 := by
        rcases le_or_gt (𝔓 (x_M - α₁)) (𝔓 (x_M - α₃)) with hle | hlt
        · rw [max_eq_right hle] at h_max_x₁₃; exact absurd h_max_x₁₃ hx₃_eq1
        · rwa [max_eq_left hlt.le] at h_max_x₁₃
      have hx₂_eq1 : 𝔓 (x_M - α₂) = 1 := by
        rcases le_or_gt (𝔓 (x_M - α₂)) (𝔓 (x_M - α₃)) with hle | hlt
        · rw [max_eq_right hle] at h_max_x₂₃; exact absurd h_max_x₂₃ hx₃_eq1
        · rwa [max_eq_left hlt.le] at h_max_x₂₃
      let q : ℝ := 𝔓 ρ₁
      have hq_pow : q ^ m = (𝔓 (x_M - α₃))⁻¹ := by
        dsimp only [q]
        rw [← map_pow, hρ₁, map_div₀, hx₁_eq1, one_div]
      have hq_gt1 : 1 < q := by
        have hq_pow_gt1 : 1 < q ^ m := by
          rw [hq_pow]
          exact one_lt_inv₀ hx₃_pos |>.mpr hx₃_lt1
        by_contra hle
        push Not at hle
        have : q ^ m ≤ 1 := pow_le_one₀ (apply_nonneg 𝔓 ρ₁) hle
        linarith
      have hq_pos : 0 < q := zero_lt_one.trans hq_gt1
      have hρ₂_eq_q : 𝔓 ρ₂ = q := by
        have hp : 𝔓 ρ₂ ^ m = q ^ m := by
          rw [← map_pow, hρ₂, map_div₀, hx₂_eq1, one_div, hq_pow]
        have hnn₁ := apply_nonneg 𝔓 ρ₂
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : 𝔓 ρ₂ ^ m < q ^ m := pow_lt_pow_left₀ hlt hnn₁ (by omega)
          linarith
        · have : q ^ m < 𝔓 ρ₂ ^ m := pow_lt_pow_left₀ hgt hq_pos.le (by omega)
          linarith
      have hρ₁m1 : 𝔓 (ρ₁ - 1) = q :=
        finitePlace_sub_eq_of_sub_pow_eq 𝔓 hm1 hq_pos le_rfl (by rw [map_one]; exact hq_gt1.le)
          (by rw [hρ₁_pow_1, map_div₀, hdiff₁₃, one_div, hq_pow])
      have hρ₂m1 : 𝔓 (ρ₂ - 1) = q :=
        finitePlace_sub_eq_of_sub_pow_eq 𝔓 hm1 hq_pos hρ₂_eq_q.le (by rw [map_one]; exact hq_gt1.le)
          (by rw [hρ₂_pow_1, map_div₀, hdiff₂₃, one_div, hq_pow])
      have hρ₁mζ : 𝔓 (ρ₁ - ζ) = q :=
        finitePlace_sub_eq_of_sub_pow_eq 𝔓 hm1 hq_pos le_rfl (by rw [h𝔓_ζ]; exact hq_gt1.le)
          (by rw [hρ₁_pow_ζ, map_div₀, hdiff₁₃, one_div, hq_pow])
      have hρ₂mζ : 𝔓 (ρ₂ - ζ) = q :=
        finitePlace_sub_eq_of_sub_pow_eq 𝔓 hm1 hq_pos hρ₂_eq_q.le (by rw [h𝔓_ζ]; exact hq_gt1.le)
          (by rw [hρ₂_pow_ζ, map_div₀, hdiff₂₃, one_div, hq_pow])
      have hρ₁₂m : 𝔓 (ρ₁ - ρ₂) = q :=
        finitePlace_sub_eq_of_sub_pow_eq 𝔓 hm1 hq_pos le_rfl hρ₂_eq_q.le
          (by rw [hρ₁₂_pow, map_div₀, hdiff₁₂, one_div, hq_pow])
      rw [h1z₁_eq, h1z₂_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [map_div₀, hρ₂m1, hρ₁m1, div_self hq_pos.ne']
      · rw [map_div₀, hρ₁₂m, hρ₁m1, div_self hq_pos.ne']
      · rw [map_div₀, hρ₂mζ, hρ₁mζ, div_self hq_pos.ne']
      · rw [map_div₀, hρ₁₂m, hρ₁mζ, div_self hq_pos.ne']
  exact ⟨⟨hz₁_0, fun 𝔓 h => (hlocal 𝔓 h).1⟩,
    ⟨h1z₁_0, fun 𝔓 h => (hlocal 𝔓 h).2.1⟩,
    ⟨hz₂_0, fun 𝔓 h => (hlocal 𝔓 h).2.2.1⟩,
    ⟨h1z₂_0, fun 𝔓 h => (hlocal 𝔓 h).2.2.2⟩⟩

/-! ## Section 2: General Superelliptic Curve- and Field-Uniform Sub-Exponential Bound -/

set_option maxHeartbeats 600000 in
/-- **Curve- and Field-Uniform Sub-Exponential Height Bound for General Superelliptic Equations**
(`f(x) = b y^m`, `3 ≤ m`, `3 ≤ f.natDegree`, `f.Separable`, `[K : ℚ] ≤ d_max`):
For every degree bound `d_max : ℕ`, every exponent `m : ℕ` (`3 ≤ m`), every polynomial degree
`r : ℕ` (`3 ≤ r`), and every `ε > 0`, letting `n_mr := m ^ 2 * (m - 1) * r * (r - 1) * (r - 2)`,
there exist constants `C_0 > 0` and `C_1 > 0` (depending only on `d_max, m, r, ε`) such that for
every number field `K` (`[K : ℚ] ≤ d_max`), every separable polynomial `f : K[X]` of degree `r`,
every `b ∈ K \ {0}`, every `S : Finset (FinitePlace K)`, and every solution `(x, y) ∈ K × K` to
`f.eval x = b * y ^ m` with `IsSIntegral S x`,
`absoluteLogHeight x ≤ C_0 * (∑ j ∈ Finset.range (r + 1), absoluteLogHeight (f.coeff j)) + C_0 * |(NumberField.discr K : ℝ)| ^ ((n_mr : ℝ) + ε) * (curveRadicalNorm f b) ^ (((n_mr - 1 : ℕ) : ℝ) + ε) * Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16))`. -/
theorem superelliptic_equation_curve_field_uniform_subexponential
    (d_max m r : ℕ) (hm3 : 3 ≤ m) (hr3 : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C_0 C_1 : ℝ), 0 < C_0 ∧ 0 < C_1 ∧
      ∀ (K : Type u) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (f : K[X]), f.Separable → f.natDegree = r →
        ∀ (b : K), b ≠ 0 →
        ∀ (S : Finset (FinitePlace K)) (x y : K),
          IsSIntegral S x →
          f.eval x = b * y ^ m →
          let n_mr : ℕ := m ^ 2 * (m - 1) * r * (r - 1) * (r - 2)
          absoluteLogHeight x ≤
            C_0 * (∑ j ∈ Finset.range (r + 1), absoluteLogHeight (f.coeff j)) +
              C_0 * |(NumberField.discr K : ℝ)| ^ ((n_mr : ℝ) + ε) *
                (curveRadicalNorm f b) ^ (((n_mr - 1 : ℕ) : ℝ) + ε) *
                Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by
  let n_mr : ℕ := m ^ 2 * (m - 1) * r * (r - 1) * (r - 2)
  by_cases hd0 : d_max = 0
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    intro K _ _ hdeg
    have hpos : 1 ≤ Module.finrank ℚ K := finrank_rat_pos K
    omega
  have hd_pos : 1 ≤ d_max := Nat.pos_of_ne_zero hd0
  have hn_mr_pos : 1 ≤ n_mr := by
    dsimp only [n_mr]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) 2) (by omega))
      (by omega)) (by omega)) (by omega)
  obtain ⟨C_abc, C_1, hCabc_pos, hC1_pos, habc_engine⟩ :=
    abc_height_le_of_unramified_sunit (d_max := d_max) (M_deg := n_mr) (N_nat := m)
      hd_pos hn_mr_pos (by omega) hε
  let D_dm : ℝ := 2 * (d_max : ℝ) * (n_mr : ℝ)
  let C_0 : ℝ :=
    max (4 * D_dm * (d_max : ℝ) + D_dm * (Real.log (r : ℝ) + 1) + 1)
      (8 * (m : ℝ) * D_dm * C_abc + D_dm * (2 * Real.log (r : ℝ) + (8 * (m : ℝ) + 2) * Real.log 2) + 1)
  have hD_nn : 0 ≤ D_dm := by positivity
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hC0_pos : 0 < C_0 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_0, C_1, hC0_pos, hC1_pos, ?_⟩
  intro K _ _ hdeg_K f hsep hdeg_f b hb S x y hxS heq
  have hr1 : 1 ≤ f.natDegree := by omega
  have hr2 : 2 ≤ f.natDegree := by omega
  have hDK_ge1 : 1 ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hrad_ge1 : 1 ≤ curveRadicalNorm f b := one_le_curveRadicalNorm f b
  have hexp_ge1 : 1 ≤ Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by
    have hpsi2 : 2 ≤ subexpPsi (max (siegelLogConductor S) 16) := subexpPsi_ge_2 (le_max_right _ _)
    exact Real.one_le_exp (mul_nonneg hC1_pos.le (by linarith))
  have hmain_factor_ge1 :
      1 ≤ |(NumberField.discr K : ℝ)| ^ ((n_mr : ℝ) + ε) *
            (curveRadicalNorm f b) ^ (((n_mr - 1 : ℕ) : ℝ) + ε) *
            Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by
    have hp1 : 1 ≤ |(NumberField.discr K : ℝ)| ^ ((n_mr : ℝ) + ε) :=
      Real.one_le_rpow hDK_ge1 (by positivity)
    have hp2 : 1 ≤ (curveRadicalNorm f b) ^ (((n_mr - 1 : ℕ) : ℝ) + ε) :=
      Real.one_le_rpow hrad_ge1 (by positivity)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp1 hp2) hexp_ge1
  let H_f : ℝ := ∑ j ∈ Finset.range (r + 1), absoluteLogHeight (f.coeff j)
  have hHf_nn : 0 ≤ H_f := by
    refine Finset.sum_nonneg fun j _ => ?_
    unfold absoluteLogHeight
    refine div_nonneg ?_ (finrank_rat_cast_pos K).le
    rw [NumberField.logHeight₁_eq]
    exact add_nonneg
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
      (finsum_nonneg fun _ => Real.posLog_nonneg)
  -- Construct `G := f.SplittingField` and adjoin `3` distinct roots `α₁, α₂, α₃` step by step
  let G : Type u := f.SplittingField
  have _ : FiniteDimensional K G := Polynomial.IsSplittingField.finiteDimensional G f
  let _ : NumberField G := NumberField.of_module_finite K G
  have hsp : (f.map (algebraMap K G)).Splits := Polynomial.IsSplittingField.splits G f
  have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let T_K : Finset (FinitePlace K) := curveBadPlaces f b ∪ sUnitSupport (m : K) hm_ne
  -- Step 1: `E₁ = K(α₁)` (`[E₁ : K] ≤ r`)
  obtain ⟨E₁, _, _, _, _, _, α₁_E₁, hα₁_ev1, hdeg1, hunram1⟩ :=
    exists_separable_root_base_extension K G hsep hr1 hb hsp
      (T_K := T_K) Finset.subset_union_left
  -- Step 2: `E₂ = E₁(α₂)` (`[E₂ : E₁] ≤ r - 1`)
  obtain ⟨E₂, _, _, _, _, _, _, _, _, α₂_E₂, hα₂_ev2, hne_21, hdeg2, hunram2⟩ :=
    exists_separable_root_step_extension K E₁ G hsep hr1 hb hsp {α₁_E₁}
      (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hα₁_ev1)
      (by rw [Finset.card_singleton, hdeg_f]; omega)
      (T_K := T_K) Finset.subset_union_left hunram1
  let α₁_E₂ : E₂ := algebraMap E₁ E₂ α₁_E₁
  have h₁₂_E₂ : α₁_E₂ ≠ α₂_E₂ := hne_21 α₁_E₁ (Finset.mem_singleton_self _)
  have hα₁_ev2 : Polynomial.eval α₁_E₂ (f.map (algebraMap K E₂)) = 0 := by
    have hmap : f.map (algebraMap K E₂) = (f.map (algebraMap K E₁)).map (algebraMap E₁ E₂) := by
      rw [Polynomial.map_map]; congr 1; ext z; exact IsScalarTower.algebraMap_apply K E₁ E₂ z
    rw [hmap, Polynomial.eval_map, Polynomial.eval₂_hom, hα₁_ev1, map_zero]
  -- Step 3: `L = E₂(α₃)` (`[L : E₂] ≤ r - 2`)
  have hcard_U2 : ({α₁_E₂, α₂_E₂} : Finset E₂).card = 2 := Finset.card_pair h₁₂_E₂
  obtain ⟨L, _, _, _, _, _, _, _, _, α₃_L, hα₃_evL, hne_3, hdeg3, hunramL⟩ :=
    exists_separable_root_step_extension K E₂ G hsep hr1 hb hsp {α₁_E₂, α₂_E₂}
      (fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | h2
        · exact hα₁_ev2
        · rw [Finset.mem_singleton.mp h2]; exact hα₂_ev2)
      (by rw [hcard_U2, hdeg_f]; omega)
      (T_K := T_K) Finset.subset_union_left hunram2
  let α₁_L : L := algebraMap E₂ L α₁_E₂
  let α₂_L : L := algebraMap E₂ L α₂_E₂
  have h₁₂_L : α₁_L ≠ α₂_L := fun h => h₁₂_E₂ ((algebraMap E₂ L).injective h)
  have h₁₃_L : α₁_L ≠ α₃_L := hne_3 α₁_E₂ (Finset.mem_insert_self _ _)
  have h₂₃_L : α₂_L ≠ α₃_L := hne_3 α₂_E₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hα₁_evL : Polynomial.eval α₁_L (f.map (algebraMap K L)) = 0 := by
    have hmap : f.map (algebraMap K L) = (f.map (algebraMap K E₂)).map (algebraMap E₂ L) := by
      rw [Polynomial.map_map]; congr 1; ext z; exact IsScalarTower.algebraMap_apply K E₂ L z
    rw [hmap, Polynomial.eval_map, Polynomial.eval₂_hom, hα₁_ev2, map_zero]
  have hα₂_evL : Polynomial.eval α₂_L (f.map (algebraMap K L)) = 0 := by
    have hmap : f.map (algebraMap K L) = (f.map (algebraMap K E₂)).map (algebraMap E₂ L) := by
      rw [Polynomial.map_map]; congr 1; ext z; exact IsScalarTower.algebraMap_apply K E₂ L z
    rw [hmap, Polynomial.eval_map, Polynomial.eval₂_hom, hα₂_ev2, map_zero]
  have hdeg_KL : Module.finrank K L ≤ r * (r - 1) * (r - 2) := by
    have hm1 : Module.finrank K E₂ = Module.finrank K E₁ * Module.finrank E₁ E₂ :=
      (Module.finrank_mul_finrank K E₁ E₂).symm
    have hm2 : Module.finrank K L = Module.finrank K E₂ * Module.finrank E₂ L :=
      (Module.finrank_mul_finrank K E₂ L).symm
    rw [hdeg_f] at hdeg1
    rw [Finset.card_singleton, hdeg_f] at hdeg2
    rw [hcard_U2, hdeg_f] at hdeg3
    rw [hm2, hm1]
    exact Nat.mul_le_mul (Nat.mul_le_mul hdeg1 hdeg2) hdeg3
  -- Degenerate root case: `x` coincides with one of `α₁, α₂, α₃`
  by_cases hx_root :
      algebraMap K L x = α₁_L ∨ algebraMap K L x = α₂_L ∨ algebraMap K L x = α₃_L
  · have hev_x : Polynomial.eval (algebraMap K L x) (f.map (algebraMap K L)) = 0 := by
      rcases hx_root with h1 | h2 | h3
      · rw [h1]; exact hα₁_evL
      · rw [h2]; exact hα₂_evL
      · rw [h3]; exact hα₃_evL
    have hroot_ub := root_absoluteLogHeight_le_sum_coeff hr1 hev_x
    rw [hdeg_f] at hroot_ub
    have hx_bc := absoluteLogHeight_le_baseChange (L := L) x
    have hdeg_QL : Module.finrank ℚ L ≤ d_max * n_mr := by
      have hm : Module.finrank ℚ L = Module.finrank ℚ K * Module.finrank K L :=
        (Module.finrank_mul_finrank ℚ K L).symm
      have hKL_mr : Module.finrank K L ≤ n_mr := by
        dsimp only [n_mr]
        have hle : r * (r - 1) * (r - 2) ≤ m ^ 2 * (m - 1) * (r * (r - 1) * (r - 2)) :=
          Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos (by omega) 2) (by omega))
        exact hdeg_KL.trans (hle.trans_eq (by ring))
      rw [hm]
      exact Nat.mul_le_mul hdeg_K hKL_mr
    have hnL_le : (Module.finrank ℚ L : ℝ) ≤ (d_max : ℝ) * (n_mr : ℝ) := by
      exact_mod_cast hdeg_QL
    have h2nL_le : 2 * (Module.finrank ℚ L : ℝ) ≤ D_dm := by
      dsimp only [D_dm]
      nlinarith
    have h4D_le : 2 * (Module.finrank ℚ L : ℝ) * (2 * (Module.finrank ℚ K : ℝ)) ≤ C_0 := by
      have h1 : 4 * D_dm * (d_max : ℝ) + D_dm * (Real.log (r : ℝ) + 1) + 1 ≤ C_0 := le_max_left _ _
      have hnK_le : (Module.finrank ℚ K : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hdeg_K
      have hprod :
          2 * (Module.finrank ℚ L : ℝ) * (2 * (Module.finrank ℚ K : ℝ)) ≤
            D_dm * (2 * (d_max : ℝ)) := by
        gcongr
      linarith [mul_nonneg hD_nn (show 0 ≤ Real.log (r : ℝ) + 1 by linarith [hlogr_nn])]
    have h2nL_log_le : 2 * (Module.finrank ℚ L : ℝ) * Real.log (r : ℝ) ≤ C_0 := by
      have h1 : 4 * D_dm * (d_max : ℝ) + D_dm * (Real.log (r : ℝ) + 1) + 1 ≤ C_0 := le_max_left _ _
      have hprod : 2 * (Module.finrank ℚ L : ℝ) * Real.log (r : ℝ) ≤ D_dm * Real.log (r : ℝ) := by
        gcongr
      have hd_nn : 0 ≤ (d_max : ℝ) := Nat.cast_nonneg _
      nlinarith [hD_nn, hd_nn]
    have hterm2 :
        C_0 ≤ C_0 * (|(NumberField.discr K : ℝ)| ^ ((n_mr : ℝ) + ε) *
          (curveRadicalNorm f b) ^ (((n_mr - 1 : ℕ) : ℝ) + ε) *
          Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16))) :=
      le_mul_of_one_le_right hC0_pos.le hmain_factor_ge1
    have hmul_Hf :
        2 * (Module.finrank ℚ L : ℝ) * (2 * (Module.finrank ℚ K : ℝ)) * H_f ≤ C_0 * H_f :=
      mul_le_mul_of_nonneg_right h4D_le hHf_nn
    have hroot_nn : 0 ≤ absoluteLogHeight (algebraMap K L x) := by
      unfold absoluteLogHeight
      refine div_nonneg ?_ (finrank_rat_cast_pos L).le
      rw [NumberField.logHeight₁_eq]
      exact add_nonneg
        (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
        (finsum_nonneg fun _ => Real.posLog_nonneg)
    have hmul_root :
        2 * (Module.finrank ℚ L : ℝ) * absoluteLogHeight (algebraMap K L x) ≤
          2 * (Module.finrank ℚ L : ℝ) * Real.log (r : ℝ) +
            2 * (Module.finrank ℚ L : ℝ) * (2 * (Module.finrank ℚ K : ℝ)) * H_f := by
      have h := mul_le_mul_of_nonneg_left hroot_ub (by positivity : 0 ≤ 2 * (Module.finrank ℚ L : ℝ))
      linarith
    dsimp only [H_f] at hmul_Hf hmul_root
    linarith [hx_bc, hmul_root, hmul_Hf, h2nL_log_le, hterm2]
  push Not at hx_root
  rcases hx_root with ⟨hx₁_L, hx₂_L, hx₃_L⟩
  -- Step 4: Adjoin `m`-th root of unity `ζ` over `L`: `E = L(ζ)` (`[E : L] ≤ m - 1`)
  obtain ⟨E, _, _, _, _, _, ζ_E, hζ_powE, hζ_ne1E, _, hdeg_LE, hunramE⟩ :=
    exists_cyclotomic_step_extension K L hm3 Finset.subset_union_right hunramL
  let α₁_E : E := algebraMap L E α₁_L
  let α₂_E : E := algebraMap L E α₂_L
  let α₃_E : E := algebraMap L E α₃_L
  have hx₁_E : algebraMap K E x ≠ α₁_E := by
    intro h; apply hx₁_L; apply (algebraMap L E).injective
    rwa [← IsScalarTower.algebraMap_apply K L E]
  have hx₂_E : algebraMap K E x ≠ α₂_E := by
    intro h; apply hx₂_L; apply (algebraMap L E).injective
    rwa [← IsScalarTower.algebraMap_apply K L E]
  have hx₃_E : algebraMap K E x ≠ α₃_E := by
    intro h; apply hx₃_L; apply (algebraMap L E).injective
    rwa [← IsScalarTower.algebraMap_apply K L E]
  have hα₁_evE : Polynomial.eval α₁_E (f.map (algebraMap K E)) = 0 := by
    have hmap : f.map (algebraMap K E) = (f.map (algebraMap K L)).map (algebraMap L E) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K L E]
    rw [hmap, Polynomial.eval_map, Polynomial.eval₂_hom, hα₁_evL, map_zero]
  have hα₂_evE : Polynomial.eval α₂_E (f.map (algebraMap K E)) = 0 := by
    have hmap : f.map (algebraMap K E) = (f.map (algebraMap K L)).map (algebraMap L E) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K L E]
    rw [hmap, Polynomial.eval_map, Polynomial.eval₂_hom, hα₂_evL, map_zero]
  have hα₃_evE : Polynomial.eval α₃_E (f.map (algebraMap K E)) = 0 := by
    have hmap : f.map (algebraMap K E) = (f.map (algebraMap K L)).map (algebraMap L E) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K L E]
    rw [hmap, Polynomial.eval_map, Polynomial.eval₂_hom, hα₃_evL, map_zero]
  -- Step 5 & 6: Adjoin `ρ₁ = ((x - α₁)/(x - α₃))^{1/m}` and `ρ₂ = ((x - α₂)/(x - α₃))^{1/m}`
  let γ₁_L : L := (algebraMap K L x - α₁_L) / (algebraMap K L x - α₃_L)
  let γ₂_L : L := (algebraMap K L x - α₂_L) / (algebraMap K L x - α₃_L)
  have hγ₁_L_ne : γ₁_L ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx₁_L) (sub_ne_zero.mpr hx₃_L)
  have hγ₂_L_ne : γ₂_L ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx₂_L) (sub_ne_zero.mpr hx₃_L)
  let γ₁ : E := (algebraMap K E x - α₁_E) / (algebraMap K E x - α₃_E)
  let γ₂ : E := (algebraMap K E x - α₂_E) / (algebraMap K E x - α₃_E)
  have hγ₁_eq : γ₁ = algebraMap L E γ₁_L := by
    dsimp only [γ₁, γ₁_L, α₁_E, α₃_E]
    rw [map_div₀, map_sub, map_sub, ← IsScalarTower.algebraMap_apply K L E]
  have hγ₂_eq : γ₂ = algebraMap L E γ₂_L := by
    dsimp only [γ₂, γ₂_L, α₂_E, α₃_E]
    rw [map_div₀, map_sub, map_sub, ← IsScalarTower.algebraMap_apply K L E]
  have hγ₁_ne : γ₁ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx₁_E) (sub_ne_zero.mpr hx₃_E)
  have hγ₂_ne : γ₂ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx₂_E) (sub_ne_zero.mpr hx₃_E)
  obtain ⟨M₁, _, _, _, _, _, ρ₁_M₁, hρ₁_pow1, hdeg_M₁, hunram_M₁⟩ :=
    exists_kummer_step_extension K E (by omega : 2 ≤ m) hγ₁_ne
      Finset.subset_union_right hunramE fun w₀ hw₀ => by
        rw [hγ₁_eq]
        apply ordPlace_algebraMap_dvd_of_dvd (by omega) hγ₁_L_ne w₀
        apply ordPlace_root_sub_ratio_dvd_of_eval_eq_mul_pow (G := G) hsep hr2 hb (by omega) hsp
          hα₁_evL hα₃_evL heq hx₁_L hx₃_L (restrictFinitePlace L w₀)
        rw [restrictFinitePlace_tower K L E w₀]
        exact fun hbad => hw₀ (Finset.mem_union_left _ hbad)
  let γ₂_M₁ : M₁ := algebraMap E M₁ γ₂
  have hγ₂_M₁_ne : γ₂_M₁ ≠ 0 := (_root_.map_ne_zero (algebraMap E M₁)).mpr hγ₂_ne
  obtain ⟨M₂, _, _, _, _, _, ρ₂, hρ₂_pow, hdeg_M₂, hunram_M₂⟩ :=
    exists_kummer_step_extension K M₁ (by omega : 2 ≤ m) hγ₂_M₁_ne
      Finset.subset_union_right hunram_M₁ fun w₁ hw₁ => by
        apply ordPlace_algebraMap_dvd_of_dvd (by omega) hγ₂_ne w₁
        rw [hγ₂_eq]
        apply ordPlace_algebraMap_dvd_of_dvd (by omega) hγ₂_L_ne (restrictFinitePlace E w₁)
        apply ordPlace_root_sub_ratio_dvd_of_eval_eq_mul_pow (G := G) hsep hr2 hb (by omega) hsp
          hα₂_evL hα₃_evL heq hx₂_L hx₃_L (restrictFinitePlace L (restrictFinitePlace E w₁))
        rw [restrictFinitePlace_tower K L E (restrictFinitePlace E w₁),
          restrictFinitePlace_tower K E M₁ w₁]
        exact fun hbad => hw₁ (Finset.mem_union_left _ hbad)
  -- Degree `[M₂ : K] ≤ n_mr = m^2 * (m - 1) * r * (r - 1) * (r - 2)`
  have hdeg_KM₂ : Module.finrank K M₂ ≤ n_mr := by
    have hm0 : Module.finrank K E = Module.finrank K L * Module.finrank L E :=
      (Module.finrank_mul_finrank K L E).symm
    have hm1 : Module.finrank K M₁ = Module.finrank K E * Module.finrank E M₁ :=
      (Module.finrank_mul_finrank K E M₁).symm
    have hm2 : Module.finrank K M₂ = Module.finrank K M₁ * Module.finrank M₁ M₂ :=
      (Module.finrank_mul_finrank K M₁ M₂).symm
    rw [hm2, hm1, hm0]
    calc
      Module.finrank K L * Module.finrank L E * Module.finrank E M₁ * Module.finrank M₁ M₂
        ≤ (r * (r - 1) * (r - 2)) * (m - 1) * m * m :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hdeg_KL hdeg_LE) hdeg_M₁) hdeg_M₂
      _ = n_mr := by dsimp only [n_mr]; ring
  -- Transfer `α₁, α₂, α₃, ζ, ρ₁` into `M₂`
  let _ : Algebra E M₂ := ((algebraMap M₁ M₂).comp (algebraMap E M₁)).toAlgebra
  have _ : IsScalarTower E M₁ M₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower K E M₂ := IsScalarTower.of_algebraMap_eq fun z => by
    change algebraMap K M₂ z = algebraMap M₁ M₂ (algebraMap E M₁ (algebraMap K E z))
    rw [← IsScalarTower.algebraMap_apply K E M₁, ← IsScalarTower.algebraMap_apply K M₁ M₂]
  let α₁ : M₂ := algebraMap E M₂ α₁_E
  let α₂ : M₂ := algebraMap E M₂ α₂_E
  let α₃ : M₂ := algebraMap E M₂ α₃_E
  let ζ : M₂ := algebraMap E M₂ ζ_E
  let ρ₁ : M₂ := algebraMap M₁ M₂ ρ₁_M₁
  let x_M : M₂ := algebraMap K M₂ x
  have h₁₂ : α₁ ≠ α₂ := fun h => h₁₂_L ((algebraMap L E).injective ((algebraMap E M₂).injective h))
  have h₁₃ : α₁ ≠ α₃ := fun h => h₁₃_L ((algebraMap L E).injective ((algebraMap E M₂).injective h))
  have h₂₃ : α₂ ≠ α₃ := fun h => h₂₃_L ((algebraMap L E).injective ((algebraMap E M₂).injective h))
  have hx₃ : x_M ≠ α₃ := by
    intro h; apply hx₃_E; apply (algebraMap E M₂).injective
    rwa [← IsScalarTower.algebraMap_apply K E M₂]
  have hζ_pow : ζ ^ m = 1 := by
    dsimp only [ζ]; rw [← map_pow, hζ_powE, map_one]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h; apply hζ_ne1E; apply (algebraMap E M₂).injective; rwa [map_one]
  have hα₁_M : Polynomial.eval α₁ (f.map (algebraMap K M₂)) = 0 := by
    have hmap : f.map (algebraMap K M₂) = (f.map (algebraMap K E)).map (algebraMap E M₂) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K E M₂]
    rw [hmap, Polynomial.eval_map, Polynomial.eval₂_hom, hα₁_evE, map_zero]
  have hα₃_M : Polynomial.eval α₃ (f.map (algebraMap K M₂)) = 0 := by
    have hmap : f.map (algebraMap K M₂) = (f.map (algebraMap K E)).map (algebraMap E M₂) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K E M₂]
    rw [hmap, Polynomial.eval_map, Polynomial.eval₂_hom, hα₃_evE, map_zero]
  have hα₂_M : Polynomial.eval α₂ (f.map (algebraMap K M₂)) = 0 := by
    have hmap : f.map (algebraMap K M₂) = (f.map (algebraMap K E)).map (algebraMap E M₂) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K E M₂]
    rw [hmap, Polynomial.eval_map, Polynomial.eval₂_hom, hα₂_evE, map_zero]
  have hρ₁_M : ρ₁ ^ m = (x_M - α₁) / (x_M - α₃) := by
    dsimp only [ρ₁, x_M, α₁, α₃]
    rw [← map_pow, hρ₁_pow1]
    dsimp only [γ₁]
    rw [← IsScalarTower.algebraMap_apply E M₁ M₂, map_div₀, map_sub, map_sub,
      IsScalarTower.algebraMap_apply K E M₂]
  have hρ₂_M : ρ₂ ^ m = (x_M - α₂) / (x_M - α₃) := by
    dsimp only [x_M, α₂, α₃]
    rw [hρ₂_pow]
    dsimp only [γ₂_M₁, γ₂]
    rw [← IsScalarTower.algebraMap_apply E M₁ M₂, map_div₀, map_sub, map_sub,
      IsScalarTower.algebraMap_apply K E M₂]
  -- Non-degeneracy of `z₁ = (ρ₂ - 1)/(ρ₁ - 1)` and `z₂ = (ρ₂ - ζ)/(ρ₁ - ζ)`
  have hρ₁_m1 : ρ₁ - 1 ≠ 0 := by
    intro h0
    have h1 : ρ₁ = 1 := sub_eq_zero.mp h0
    have hpow : ρ₁ ^ m = 1 := by rw [h1, one_pow]
    rw [hρ₁_M, div_eq_one_iff_eq (sub_ne_zero.mpr hx₃)] at hpow
    exact h₁₃ (by linear_combination -hpow)
  have hρ₂_m1 : ρ₂ - 1 ≠ 0 := by
    intro h0
    have h1 : ρ₂ = 1 := sub_eq_zero.mp h0
    have hpow : ρ₂ ^ m = 1 := by rw [h1, one_pow]
    rw [hρ₂_M, div_eq_one_iff_eq (sub_ne_zero.mpr hx₃)] at hpow
    exact h₂₃ (by linear_combination -hpow)
  have hρ₁_mζ : ρ₁ - ζ ≠ 0 := by
    intro h0
    have h1 : ρ₁ = ζ := sub_eq_zero.mp h0
    have hpow : ρ₁ ^ m = 1 := by rw [h1, hζ_pow]
    rw [hρ₁_M, div_eq_one_iff_eq (sub_ne_zero.mpr hx₃)] at hpow
    exact h₁₃ (by linear_combination -hpow)
  have hρ₂_mζ : ρ₂ - ζ ≠ 0 := by
    intro h0
    have h1 : ρ₂ = ζ := sub_eq_zero.mp h0
    have hpow : ρ₂ ^ m = 1 := by rw [h1, hζ_pow]
    rw [hρ₂_M, div_eq_one_iff_eq (sub_ne_zero.mpr hx₃)] at hpow
    exact h₂₃ (by linear_combination -hpow)
  have hρ₁_sub_ρ₂ : ρ₁ - ρ₂ ≠ 0 := by
    intro h0
    have h1 : ρ₁ = ρ₂ := sub_eq_zero.mp h0
    have hpow : ρ₁ ^ m = ρ₂ ^ m := by rw [h1]
    rw [hρ₁_M, hρ₂_M, div_eq_div_iff (sub_ne_zero.mpr hx₃) (sub_ne_zero.mpr hx₃)] at hpow
    have hmul : (x_M - α₁ - (x_M - α₂)) * (x_M - α₃) = 0 := by linear_combination hpow
    have hα : α₂ - α₁ = 0 := (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hx₃) |> fun h => by
      linear_combination h
    exact h₁₂ (sub_eq_zero.mp hα).symm
  let z₁ : M₂ := (ρ₂ - 1) / (ρ₁ - 1)
  let z₂ : M₂ := (ρ₂ - ζ) / (ρ₁ - ζ)
  have hz₁_0 : z₁ ≠ 0 := div_ne_zero hρ₂_m1 hρ₁_m1
  have h1z₁_0 : 1 - z₁ ≠ 0 := by
    have h : 1 - z₁ = (ρ₁ - ρ₂) / (ρ₁ - 1) := by dsimp only [z₁]; field_simp [hρ₁_m1]; ring
    rw [h]; exact div_ne_zero hρ₁_sub_ρ₂ hρ₁_m1
  have hz₁_1 : z₁ ≠ 1 := fun h => h1z₁_0 (sub_eq_zero.mpr h.symm)
  have hz₂_0 : z₂ ≠ 0 := div_ne_zero hρ₂_mζ hρ₁_mζ
  have h1z₂_0 : 1 - z₂ ≠ 0 := by
    have h : 1 - z₂ = (ρ₁ - ρ₂) / (ρ₁ - ζ) := by dsimp only [z₂]; field_simp [hρ₁_mζ]; ring
    rw [h]; exact div_ne_zero hρ₁_sub_ρ₂ hρ₁_mζ
  have hz₂_1 : z₂ ≠ 1 := fun h => h1z₂_0 (sub_eq_zero.mpr h.symm)
  -- S-unitness and height bounds on `z₁, z₂`
  obtain ⟨hsu_z₁, hsu_1z₁, hsu_z₂, hsu_1z₂⟩ :=
    superelliptic_crossRatios_are_sUnits hsep hr1 hb hm3 hm_ne hxS
      hα₁_M hα₂_M hα₃_M h₁₂ h₁₃ h₂₃ hx₃ hζ_pow hρ₁_M hρ₂_M hz₁_0 h1z₁_0 hz₂_0 h1z₂_0
  let B_main : ℝ :=
    |(NumberField.discr K : ℝ)| ^ ((n_mr : ℝ) + ε) *
      (curveRadicalNorm f b) ^ (((n_mr - 1 : ℕ) : ℝ) + ε) *
      Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16))
  have hhz₁ : absoluteLogHeight z₁ ≤ C_abc * B_main := by
    simpa only [B_main, curveRadicalNorm, mul_assoc] using
      habc_engine K M₂ hdeg_K hdeg_KM₂ S (curveBadPlaces f b) hunram_M₂ z₁ hz₁_0 hz₁_1 hsu_z₁ hsu_1z₁
  have hhz₂ : absoluteLogHeight z₂ ≤ C_abc * B_main := by
    simpa only [B_main, curveRadicalNorm, mul_assoc] using
      habc_engine K M₂ hdeg_K hdeg_KM₂ S (curveBadPlaces f b) hunram_M₂ z₂ hz₂_0 hz₂_1 hsu_z₂ hsu_1z₂
  -- Algebraic recovery of `ρ₁` and `x_M`
  have hz₁_sub_z₂ : z₁ - z₂ ≠ 0 := by
    have hdiff : z₁ - z₂ = ((ζ - 1) * (ρ₁ - ρ₂)) / ((ρ₁ - 1) * (ρ₁ - ζ)) := by
      dsimp only [z₁, z₂]
      field_simp [hρ₁_m1, hρ₁_mζ]; ring
    rw [hdiff]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hζ_ne1) hρ₁_sub_ρ₂)
      (mul_ne_zero hρ₁_m1 hρ₁_mζ)
  have hρ₁_rec : ρ₁ = ((ζ - 1) + z₁ - z₂ * ζ) / (z₁ - z₂) := by
    apply mul_right_cancel₀ hz₁_sub_z₂
    rw [div_mul_cancel₀ _ hz₁_sub_z₂]
    dsimp only [z₁, z₂]
    field_simp [hρ₁_m1, hρ₁_mζ]; ring
  have hρ₁_pow_ne1 : ρ₁ ^ m - 1 ≠ 0 := by
    intro h0
    have hpow : ρ₁ ^ m = 1 := sub_eq_zero.mp h0
    rw [hρ₁_M, div_eq_one_iff_eq (sub_ne_zero.mpr hx₃)] at hpow
    exact h₁₃ (by linear_combination -hpow)
  have hxM_rec : x_M = (ρ₁ ^ m * α₃ - α₁) / (ρ₁ ^ m - 1) := by
    apply mul_right_cancel₀ hρ₁_pow_ne1
    rw [div_mul_cancel₀ _ hρ₁_pow_ne1]
    have hlin : ρ₁ ^ m * (x_M - α₃) = x_M - α₁ := by
      rw [hρ₁_M, div_mul_cancel₀ _ (sub_ne_zero.mpr hx₃)]
    linear_combination hlin
  -- Weil height inequalities in `M₂`
  have hhζ : absoluteLogHeight ζ = 0 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hmul : (m : ℝ) * absoluteLogHeight ζ = 0 := by
      have hp := absoluteLogHeight_pow ζ m
      rw [hζ_pow, absoluteLogHeight_one] at hp
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hm_pos.ne'
  have hhρ₁ :
      absoluteLogHeight ρ₁ ≤
        2 * absoluteLogHeight z₁ + 2 * absoluteLogHeight z₂ + 4 * Real.log 2 := by
    rw [hρ₁_rec]
    have h1 := absoluteLogHeight_div_le ((ζ - 1) + z₁ - z₂ * ζ) (z₁ - z₂)
    have h2 := absoluteLogHeight_sub_le ((ζ - 1) + z₁) (z₂ * ζ)
    have h3 := absoluteLogHeight_add_le (ζ - 1) z₁
    have h4 := absoluteLogHeight_sub_le ζ (1 : M₂)
    have h5 := absoluteLogHeight_mul_le z₂ ζ
    have h6 := absoluteLogHeight_sub_le z₁ z₂
    have h7 : absoluteLogHeight (1 : M₂) = 0 := absoluteLogHeight_one
    linarith
  have hhxM :
      absoluteLogHeight x_M ≤
        2 * (m : ℝ) * absoluteLogHeight ρ₁ + absoluteLogHeight α₁ + absoluteLogHeight α₃ +
          2 * Real.log 2 := by
    rw [hxM_rec]
    have h1 := absoluteLogHeight_div_le (ρ₁ ^ m * α₃ - α₁) (ρ₁ ^ m - 1)
    have h2 := absoluteLogHeight_sub_le (ρ₁ ^ m * α₃) α₁
    have h3 := absoluteLogHeight_mul_le (ρ₁ ^ m) α₃
    have h4 := absoluteLogHeight_sub_le (ρ₁ ^ m) (1 : M₂)
    have h5 : absoluteLogHeight (ρ₁ ^ m) = (m : ℝ) * absoluteLogHeight ρ₁ :=
      absoluteLogHeight_pow ρ₁ m
    have h6 : absoluteLogHeight (1 : M₂) = 0 := absoluteLogHeight_one
    linarith
  have hhα₁ :
      absoluteLogHeight α₁ ≤ Real.log (r : ℝ) + 2 * (d_max : ℝ) * H_f := by
    have h := root_absoluteLogHeight_le_sum_coeff hr1 hα₁_M
    rw [hdeg_f] at h
    have hnK_le : (Module.finrank ℚ K : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hdeg_K
    have h2nK : 2 * (Module.finrank ℚ K : ℝ) * H_f ≤ 2 * (d_max : ℝ) * H_f :=
      mul_le_mul_of_nonneg_right (by linarith) hHf_nn
    dsimp only [H_f] at h2nK ⊢
    linarith
  have hhα₃ :
      absoluteLogHeight α₃ ≤ Real.log (r : ℝ) + 2 * (d_max : ℝ) * H_f := by
    have h := root_absoluteLogHeight_le_sum_coeff hr1 hα₃_M
    rw [hdeg_f] at h
    have hnK_le : (Module.finrank ℚ K : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hdeg_K
    have h2nK : 2 * (Module.finrank ℚ K : ℝ) * H_f ≤ 2 * (d_max : ℝ) * H_f :=
      mul_le_mul_of_nonneg_right (by linarith) hHf_nn
    dsimp only [H_f] at h2nK ⊢
    linarith
  have hx_bc_raw := absoluteLogHeight_le_baseChange (L := M₂) x
  have hdeg_QM₂ : Module.finrank ℚ M₂ ≤ d_max * n_mr := by
    have hm : Module.finrank ℚ M₂ = Module.finrank ℚ K * Module.finrank K M₂ :=
      (Module.finrank_mul_finrank ℚ K M₂).symm
    rw [hm]
    exact Nat.mul_le_mul hdeg_K hdeg_KM₂
  have h2nM_le : 2 * (Module.finrank ℚ M₂ : ℝ) ≤ D_dm := by
    have hnM : (Module.finrank ℚ M₂ : ℝ) ≤ (d_max : ℝ) * (n_mr : ℝ) := by exact_mod_cast hdeg_QM₂
    dsimp only [D_dm]
    linarith
  have hxM_nn : 0 ≤ absoluteLogHeight x_M := by
    unfold absoluteLogHeight
    refine div_nonneg ?_ (finrank_rat_cast_pos M₂).le
    rw [NumberField.logHeight₁_eq]
    exact add_nonneg
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
      (finsum_nonneg fun _ => Real.posLog_nonneg)
  have hx_bc : absoluteLogHeight x ≤ D_dm * absoluteLogHeight x_M :=
    hx_bc_raw.trans (mul_le_mul_of_nonneg_right h2nM_le hxM_nn)
  have hC0_ge1 : 4 * D_dm * (d_max : ℝ) ≤ C_0 := by
    have h : 4 * D_dm * (d_max : ℝ) + D_dm * (Real.log (r : ℝ) + 1) + 1 ≤ C_0 := le_max_left _ _
    have hlog1 : 0 ≤ Real.log (r : ℝ) + 1 := by linarith [hlogr_nn]
    nlinarith [hD_nn]
  have hC0_ge2 :
      8 * (m : ℝ) * D_dm * C_abc + D_dm * (2 * Real.log (r : ℝ) + (8 * (m : ℝ) + 2) * Real.log 2) ≤
        C_0 := by
    have h :
        8 * (m : ℝ) * D_dm * C_abc +
          D_dm * (2 * Real.log (r : ℝ) + (8 * (m : ℝ) + 2) * Real.log 2) + 1 ≤ C_0 :=
      le_max_right _ _
    linarith
  have hHf_bound : (4 * D_dm * (d_max : ℝ)) * H_f ≤ C_0 * H_f :=
    mul_le_mul_of_nonneg_right hC0_ge1 hHf_nn
  have hB_ge1 : 1 ≤ B_main := hmain_factor_ge1
  have hconst_B :
      D_dm * (2 * Real.log (r : ℝ) + (8 * (m : ℝ) + 2) * Real.log 2) ≤
        D_dm * (2 * Real.log (r : ℝ) + (8 * (m : ℝ) + 2) * Real.log 2) * B_main :=
    le_mul_of_one_le_right (mul_nonneg hD_nn (by positivity)) hB_ge1
  have hB_bound :
      (8 * (m : ℝ) * D_dm * C_abc +
        D_dm * (2 * Real.log (r : ℝ) + (8 * (m : ℝ) + 2) * Real.log 2)) * B_main ≤
        C_0 * B_main :=
    mul_le_mul_of_nonneg_right hC0_ge2 (zero_le_one.trans hB_ge1)
  have hxM_mul :
      D_dm * absoluteLogHeight x_M ≤
        8 * (m : ℝ) * D_dm * C_abc * B_main +
          D_dm * (2 * Real.log (r : ℝ) + (8 * (m : ℝ) + 2) * Real.log 2) +
          (4 * D_dm * (d_max : ℝ)) * H_f := by
    have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have h2m_ρ₁ :
        2 * (m : ℝ) * absoluteLogHeight ρ₁ ≤
          8 * (m : ℝ) * C_abc * B_main + 8 * (m : ℝ) * Real.log 2 := by
      have h1 :
          absoluteLogHeight ρ₁ ≤ 2 * (C_abc * B_main) + 2 * (C_abc * B_main) + 4 * Real.log 2 := by
        linarith [hhρ₁, hhz₁, hhz₂]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * (m : ℝ))
      linarith
    have hsum :
        absoluteLogHeight x_M ≤
          8 * (m : ℝ) * C_abc * B_main +
            (2 * Real.log (r : ℝ) + (8 * (m : ℝ) + 2) * Real.log 2) +
            4 * (d_max : ℝ) * H_f := by
      dsimp only [H_f, B_main] at hhα₁ hhα₃ ⊢
      linarith [hhxM, h2m_ρ₁, hhα₁, hhα₃]
    have hmul := mul_le_mul_of_nonneg_left hsum hD_nn
    linarith
  dsimp only [H_f, B_main] at hHf_bound hconst_B hB_bound hxM_mul
  linarith [hx_bc, hxM_mul, hHf_bound, hconst_B, hB_bound]

/-- **Non-Vacuity Witness for `superelliptic_equation_curve_field_uniform_subexponential`**:
Instantiates `K = ℚ` (`d_max = 1`), `m = 3`, `r = 3`, `f(X) = X^3 - X` (separable), `b = 6 ≠ 0`,
`S = ∅`, and the integral point `(x, y) = (2, 1)` on `X^3 - X = 6 y^3`. -/
theorem superelliptic_equation_curve_field_uniform_witness :
    ∃ (C_0 C_1 : ℝ), 0 < C_0 ∧ 0 < C_1 ∧
      let f : ℚ[X] := X ^ 3 - X
      f.Separable ∧
      f.natDegree = 3 ∧
      IsSIntegral (∅ : Finset (FinitePlace ℚ)) (2 : ℚ) ∧
      f.eval (2 : ℚ) = (6 : ℚ) * (1 : ℚ) ^ 3 ∧
      absoluteLogHeight (2 : ℚ) ≤
        C_0 * (∑ j ∈ Finset.range 4, absoluteLogHeight (f.coeff j)) +
          C_0 * |(NumberField.discr ℚ : ℝ)| ^ ((108 : ℝ) + (1 / 10 : ℝ)) *
            (curveRadicalNorm f (6 : ℚ)) ^ ((107 : ℝ) + (1 / 10 : ℝ)) *
            Real.exp (C_1 * subexpPsi (max (siegelLogConductor (∅ : Finset (FinitePlace ℚ))) 16)) := by
  obtain ⟨C_0, C_1, hC0, hC1, hthm⟩ :=
    superelliptic_equation_curve_field_uniform_subexponential.{0} 1 3 3 le_rfl le_rfl
      (ε := (1 / 10 : ℝ)) (by norm_num)
  let f : ℚ[X] := X ^ 3 - X
  have hf_deg : f.natDegree = 3 := by
    dsimp only [f]
    compute_degree!
  have hf_sep : f.Separable := by
    refine ⟨Polynomial.C (1 / 2 : ℚ) * (-9 * X),
      Polynomial.C (1 / 2 : ℚ) * (3 * X ^ 2 - 2), ?_⟩
    dsimp only [f]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have hinner : (-9 * X) * (X ^ 3 - X) +
        (3 * X ^ 2 - 2) * (((3 : ℕ) : ℚ[X]) * X ^ (3 - 1) - 1) = (2 : ℚ[X]) := by
      rw [show (3 - 1 : ℕ) = 2 from rfl, Nat.cast_ofNat]
      ring
    calc
      Polynomial.C (1 / 2 : ℚ) * (-9 * X) * (X ^ 3 - X) +
          Polynomial.C (1 / 2 : ℚ) * (3 * X ^ 2 - 2) * (((3 : ℕ) : ℚ[X]) * X ^ (3 - 1) - 1)
        = Polynomial.C (1 / 2 : ℚ) *
            ((-9 * X) * (X ^ 3 - X) + (3 * X ^ 2 - 2) * (((3 : ℕ) : ℚ[X]) * X ^ (3 - 1) - 1)) := by
          ring
      _ = Polynomial.C (1 / 2 : ℚ) * Polynomial.C (2 : ℚ) := by rw [hinner]; rfl
      _ = 1 := by rw [← Polynomial.C_mul]; norm_num
  have hxS : IsSIntegral (∅ : Finset (FinitePlace ℚ)) (2 : ℚ) := by
    intro v _
    have h : (2 : ℚ) = 1 + 1 := by norm_num
    rw [h]
    exact (FinitePlace.add_le v 1 1).trans (by simp)
  have heval : f.eval (2 : ℚ) = (6 : ℚ) * (1 : ℚ) ^ 3 := by
    dsimp only [f]; norm_num
  have hdeg_Q : Module.finrank ℚ ℚ ≤ 1 := by simp
  have hbound := hthm ℚ hdeg_Q f hf_sep hf_deg (6 : ℚ) (by norm_num) ∅ (2 : ℚ) (1 : ℚ) hxS heval
  dsimp only at hbound
  have hn1 : ((3 ^ 2 * (3 - 1) * 3 * (3 - 1) * (3 - 2) : ℕ) : ℝ) = 108 := by norm_num
  have hn2 : ((3 ^ 2 * (3 - 1) * 3 * (3 - 1) * (3 - 2) - 1 : ℕ) : ℝ) = 107 := by norm_num
  rw [show 3 + 1 = 4 from rfl, hn1, hn2] at hbound
  exact ⟨C_0, C_1, hC0, hC1, hf_sep, hf_deg, hxS, heval, hbound⟩

/-! ## Section 3: Mordell Equation (`y^2 = x^3 + k`) Curve- and Field-Uniform Bound -/

private lemma mordell_poly_separable {K : Type*} [Field K] [CharZero K] {k : K} (hk : k ≠ 0) :
    (X ^ 3 + Polynomial.C k).Separable := by
  have h3k : (3 * k) ≠ 0 := mul_ne_zero (by norm_num) hk
  refine ⟨Polynomial.C ((3 * k)⁻¹) * 3, Polynomial.C ((3 * k)⁻¹) * (-X), ?_⟩
  rw [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C, add_zero]
  have hinner :
      (3 : K[X]) * (X ^ 3 + Polynomial.C k) + (-X) * (((3 : ℕ) : K[X]) * X ^ (3 - 1)) =
        Polynomial.C (3 * k) := by
    rw [show (3 - 1 : ℕ) = 2 from rfl, Nat.cast_ofNat, Polynomial.C_mul, Polynomial.C_ofNat]
    ring
  calc
    Polynomial.C ((3 * k)⁻¹) * 3 * (X ^ 3 + Polynomial.C k) +
        Polynomial.C ((3 * k)⁻¹) * (-X) * (((3 : ℕ) : K[X]) * X ^ (3 - 1))
      = Polynomial.C ((3 * k)⁻¹) *
          ((3 : K[X]) * (X ^ 3 + Polynomial.C k) + (-X) * (((3 : ℕ) : K[X]) * X ^ (3 - 1))) := by
        ring
    _ = Polynomial.C ((3 * k)⁻¹) * Polynomial.C (3 * k) := by rw [hinner]
    _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ h3k, map_one]

private lemma mordell_curveRadicalNorm_le {K : Type*} [Field K] [NumberField K]
    {k : K} (hk : k ≠ 0) :
    curveRadicalNorm (X ^ 3 + Polynomial.C k) (1 : K) ≤
      paramRadicalNorm k * (3 : ℝ) ^ (2 * Module.finrank ℚ K) := by
  let f : K[X] := X ^ 3 + Polynomial.C k
  have h3_ne : (3 : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  have hf_sub : curveBadPlaces f (1 : K) ⊆ paramBadPlaces k ∪ sUnitSupport (3 : K) h3_ne := by
    intro v hv
    by_contra hnot
    have hv_k : v k = 1 :=
      notMem_paramBadPlaces hk fun hk_mem => hnot (Finset.mem_union_left _ hk_mem)
    have hv_3 : v (3 : K) = 1 := by
      by_contra h3_1
      exact hnot (Finset.mem_union_right _ ((mem_sUnitSupport_iff h3_ne v).mpr h3_1))
    have hcoeff_int : ∀ i : ℕ, v (f.coeff i) ≤ 1 := by
      intro i
      dsimp only [f]
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      by_cases hi3 : i = 3
      · subst hi3; simp [map_one]
      · by_cases hi0 : i = 0
        · subst hi0; simp [hv_k]
        · simp [hi3, hi0]
    have hf_deg : f.natDegree = 3 := by
      dsimp only [f]; compute_degree!
    have hlead : f.leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff, hf_deg]
      dsimp only [f]
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      simp
    have hf_deg_bot : f.degree = 3 :=
      (Polynomial.degree_eq_iff_natDegree_eq_of_pos (by decide)).mpr hf_deg
    have hdiscr : f.discr = -27 * k ^ 2 := by
      have hd := Polynomial.discr_of_degree_eq_three hf_deg_bot
      dsimp only [f] at hd ⊢
      have hc0 : (X ^ 3 + Polynomial.C k).coeff 0 = k := by simp
      have hc1 : (X ^ 3 + Polynomial.C k).coeff 1 = 0 := by simp
      have hc2 : (X ^ 3 + Polynomial.C k).coeff 2 = 0 := by simp
      have hc3 : (X ^ 3 + Polynomial.C k).coeff 3 = 1 := by simp
      rw [hc0, hc1, hc2, hc3] at hd
      rw [hd]
      ring
    have hv_discr : v f.discr = 1 := by
      rw [hdiscr, map_mul, map_neg_eq_map, show (27 : K) = (3 : K) ^ 3 by norm_num,
        map_pow, map_pow, hv_3, hv_k, one_pow, one_pow, mul_one]
    have hnot_bad : v ∉ curveBadPlaces f (1 : K) := by
      rw [curveBadPlaces]
      simp only [Finset.mem_union, not_or]
      refine ⟨⟨⟨(notMem_polyCoeffPoleSupport_iff f v).mpr hcoeff_int, ?_⟩, ?_⟩, ?_⟩
      · split_ifs with ha
        · simp
        · exact fun hmem => ((mem_sUnitSupport_iff ha v).mp hmem) (by rw [hlead, map_one])
      · split_ifs with h1
        · simp
        · exact fun hmem => ((mem_sUnitSupport_iff h1 v).mp hmem) (by rw [map_one])
      · split_ifs with hd
        · simp
        · exact fun hmem => ((mem_sUnitSupport_iff hd v).mp hmem) hv_discr
    exact hnot_bad hv
  have hprod_sub :
      curveRadicalNorm f (1 : K) ≤
        ∏ v ∈ paramBadPlaces k ∪ sUnitSupport (3 : K) h3_ne,
          (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    unfold curveRadicalNorm
    have hnat :
        ∏ v ∈ curveBadPlaces f (1 : K), Ideal.absNorm v.maximalIdeal.asIdeal ≤
          ∏ v ∈ paramBadPlaces k ∪ sUnitSupport (3 : K) h3_ne,
            Ideal.absNorm v.maximalIdeal.asIdeal :=
      Finset.prod_le_prod_of_subset_of_one_le hf_sub fun v _ _ =>
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    exact_mod_cast hnat
  have hunion := prod_absNorm_union_le_mul (paramBadPlaces k) (sUnitSupport (3 : K) h3_ne)
  have h3_le :
      (∏ v ∈ sUnitSupport (3 : K) h3_ne, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        (3 : ℝ) ^ (2 * Module.finrank ℚ K) :=
    prod_absNorm_sUnitSupport_natCast_le (K := K) (N := 3) (by decide)
  have hrad_nn : 0 ≤ paramRadicalNorm k := zero_le_one.trans (one_le_paramRadicalNorm k)
  exact hprod_sub.trans (hunion.trans (mul_le_mul_of_nonneg_left h3_le hrad_nn))

/-- **Curve- and Field-Uniform Sub-Exponential Height Bound for Mordell Equations**
(`y^2 = x^3 + k`, `k ∈ K \ {0}`, `[K : ℚ] ≤ d_max`, `IsSIntegral S x`):
For every degree bound `d_max : ℕ` and every `ε > 0`, there exist constants `C_0 > 0` and `C_1 > 0`
(depending only on `d_max, ε`) such that for every number field `K` with `[K : ℚ] ≤ d_max`, every
`k ∈ K \ {0}`, every `S : Finset (FinitePlace K)`, and every `S`-integral solution `(x, y) ∈ K × K`
to `y ^ 2 = x ^ 3 + k`,
`absoluteLogHeight x ≤ C_0 * absoluteLogHeight k + C_0 * |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) * (paramRadicalNorm k) ^ ((23 : ℝ) + ε) * Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16))`. -/
theorem mordell_equation_curve_field_uniform_subexponential
    (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C_0 C_1 : ℝ), 0 < C_0 ∧ 0 < C_1 ∧
      ∀ (K : Type u) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (k : K), k ≠ 0 →
        ∀ (S : Finset (FinitePlace K)) (x y : K),
          IsSIntegral S x →
          y ^ 2 = x ^ 3 + k →
          absoluteLogHeight x ≤
            C_0 * absoluteLogHeight k +
              C_0 * |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
                (paramRadicalNorm k) ^ ((23 : ℝ) + ε) *
                Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by
  obtain ⟨C_hyp, C_1, hChyp_pos, hC1_pos, hhyp⟩ :=
    hyperelliptic_equation_curve_field_uniform_subexponential d_max 3 le_rfl hε
  let C_3 : ℝ := (3 : ℝ) ^ ((2 * (d_max : ℝ)) * ((23 : ℝ) + ε))
  let C_0 : ℝ := C_hyp * max 1 C_3
  have hC3_pos : 0 < C_3 := Real.rpow_pos_of_pos (by norm_num) _
  have hC0_pos : 0 < C_0 := mul_pos hChyp_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨C_0, C_1, hC0_pos, hC1_pos, ?_⟩
  intro K _ _ hdeg_K k hk S x y hxS heq
  let f : K[X] := X ^ 3 + Polynomial.C k
  have hf_sep : f.Separable := mordell_poly_separable hk
  have hf_deg : f.natDegree = 3 := by dsimp only [f]; compute_degree!
  have heval : f.eval x = (1 : K) * y ^ 2 := by
    dsimp only [f]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      one_mul]
    exact heq.symm
  have hbound := hhyp K hdeg_K f hf_sep hf_deg (1 : K) one_ne_zero S x y hxS heval
  have hm1 : ((4 * 3 * (3 - 1) * (3 - 2) : ℕ) : ℝ) = 24 := by norm_num
  have hm2 : ((4 * 3 * (3 - 1) * (3 - 2) - 1 : ℕ) : ℝ) = 23 := by norm_num
  rw [hm1, hm2] at hbound
  have hHf :
      ∑ j ∈ Finset.range (3 + 1), absoluteLogHeight (f.coeff j) = absoluteLogHeight k := by
    dsimp only [f]
    rw [show (3 + 1 : ℕ) = 4 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hc0 : (X ^ 3 + Polynomial.C k).coeff 0 = k := by simp
    have hc1 : (X ^ 3 + Polynomial.C k).coeff 1 = 0 := by simp
    have hc2 : (X ^ 3 + Polynomial.C k).coeff 2 = 0 := by simp
    have hc3 : (X ^ 3 + Polynomial.C k).coeff 3 = 1 := by simp
    rw [hc0, hc1, hc2, hc3, absoluteLogHeight_zero, absoluteLogHeight_one]
    ring
  have hrad_le := mordell_curveRadicalNorm_le hk
  have h3_mono : (3 : ℝ) ^ (2 * Module.finrank ℚ K) ≤ (3 : ℝ) ^ (2 * d_max) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hdeg_K)
  have hrad_nn : 0 ≤ paramRadicalNorm k := zero_le_one.trans (one_le_paramRadicalNorm k)
  have hrad_le' : curveRadicalNorm f (1 : K) ≤ paramRadicalNorm k * (3 : ℝ) ^ (2 * d_max) :=
    hrad_le.trans (mul_le_mul_of_nonneg_left h3_mono hrad_nn)
  have hpow_rad :
      (curveRadicalNorm f (1 : K)) ^ ((23 : ℝ) + ε) ≤
        C_3 * (paramRadicalNorm k) ^ ((23 : ℝ) + ε) := by
    have hp1 :
        (curveRadicalNorm f (1 : K)) ^ ((23 : ℝ) + ε) ≤
          (paramRadicalNorm k * (3 : ℝ) ^ (2 * d_max)) ^ ((23 : ℝ) + ε) :=
      Real.rpow_le_rpow (zero_le_one.trans (one_le_curveRadicalNorm f 1)) hrad_le' (by positivity)
    have hmul :
        (paramRadicalNorm k * (3 : ℝ) ^ (2 * d_max)) ^ ((23 : ℝ) + ε) =
          (paramRadicalNorm k) ^ ((23 : ℝ) + ε) *
            ((3 : ℝ) ^ (2 * d_max)) ^ ((23 : ℝ) + ε) :=
      Real.mul_rpow hrad_nn (by positivity)
    have h3_eq : ((3 : ℝ) ^ (2 * d_max)) ^ ((23 : ℝ) + ε) = C_3 := by
      dsimp only [C_3]
      rw [← Real.rpow_natCast (3 : ℝ) (2 * d_max), ← Real.rpow_mul (by norm_num)]
      push_cast; rfl
    rw [hmul, h3_eq, mul_comm] at hp1
    exact hp1
  have hk_nn : 0 ≤ absoluteLogHeight k := by
    unfold absoluteLogHeight
    refine div_nonneg ?_ (finrank_rat_cast_pos K).le
    rw [NumberField.logHeight₁_eq]
    exact add_nonneg
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
      (finsum_nonneg fun _ => Real.posLog_nonneg)
  have hChyp_le1 : C_hyp ≤ C_0 := by
    dsimp only [C_0]
    exact le_mul_of_one_le_right hChyp_pos.le (le_max_left _ _)
  have hChyp_le2 : C_hyp * C_3 ≤ C_0 := by
    dsimp only [C_0]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hChyp_pos.le
  have hterm1 : C_hyp * absoluteLogHeight k ≤ C_0 * absoluteLogHeight k :=
    mul_le_mul_of_nonneg_right hChyp_le1 hk_nn
  have hfac_nn :
      0 ≤ |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
            Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by positivity
  have hterm2 :
      C_hyp * |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
          (curveRadicalNorm f (1 : K)) ^ ((23 : ℝ) + ε) *
          Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) ≤
        C_0 * |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
          (paramRadicalNorm k) ^ ((23 : ℝ) + ε) *
          Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by
    calc
      C_hyp * |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
          (curveRadicalNorm f (1 : K)) ^ ((23 : ℝ) + ε) *
          Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16))
        ≤ C_hyp * |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
            (C_3 * (paramRadicalNorm k) ^ ((23 : ℝ) + ε)) *
            Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by
          gcongr
      _ = (C_hyp * C_3) * |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
            (paramRadicalNorm k) ^ ((23 : ℝ) + ε) *
            Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by ring
      _ ≤ C_0 * |(NumberField.discr K : ℝ)| ^ ((24 : ℝ) + ε) *
            (paramRadicalNorm k) ^ ((23 : ℝ) + ε) *
            Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by
          gcongr
  rw [hHf] at hbound
  linarith

/-- **Non-Vacuity Witness for `mordell_equation_curve_field_uniform_subexponential`**:
Instantiates `K = ℚ` (`d_max = 1`), `k = 1 ≠ 0`, `S = ∅`, and `(x, y) = (2, 3)` on
`3 ^ 2 = 2 ^ 3 + 1`. -/
theorem mordell_equation_curve_field_uniform_witness :
    ∃ (C_0 C_1 : ℝ), 0 < C_0 ∧ 0 < C_1 ∧
      IsSIntegral (∅ : Finset (FinitePlace ℚ)) (2 : ℚ) ∧
      (3 : ℚ) ^ 2 = (2 : ℚ) ^ 3 + 1 ∧
      absoluteLogHeight (2 : ℚ) ≤
        C_0 * absoluteLogHeight (1 : ℚ) +
          C_0 * |(NumberField.discr ℚ : ℝ)| ^ ((24 : ℝ) + (1 / 10 : ℝ)) *
            (paramRadicalNorm (1 : ℚ)) ^ ((23 : ℝ) + (1 / 10 : ℝ)) *
            Real.exp (C_1 * subexpPsi (max (siegelLogConductor (∅ : Finset (FinitePlace ℚ))) 16)) := by
  obtain ⟨C_0, C_1, hC0, hC1, hthm⟩ :=
    mordell_equation_curve_field_uniform_subexponential.{0} 1 (ε := (1 / 10 : ℝ)) (by norm_num)
  have hxS : IsSIntegral (∅ : Finset (FinitePlace ℚ)) (2 : ℚ) := by
    intro v _
    have h : (2 : ℚ) = 1 + 1 := by norm_num
    rw [h]
    exact (FinitePlace.add_le v 1 1).trans (by simp)
  have heq : (3 : ℚ) ^ 2 = (2 : ℚ) ^ 3 + 1 := by norm_num
  have hdeg_Q : Module.finrank ℚ ℚ ≤ 1 := by simp
  have hbound := hthm ℚ hdeg_Q (1 : ℚ) one_ne_zero ∅ (2 : ℚ) (3 : ℚ) hxS heq
  exact ⟨C_0, C_1, hC0, hC1, hxS, heq, hbound⟩

end TruthMines.SuperellipticAndMordellBounds
