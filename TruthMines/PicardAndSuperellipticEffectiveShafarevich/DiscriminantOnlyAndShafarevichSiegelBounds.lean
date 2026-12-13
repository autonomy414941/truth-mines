import TruthMines.PicardAndSuperellipticEffectiveShafarevich.EffectiveSuperellipticAndPicardShafarevich
import TruthMines.SuperellipticAndMordellBounds.SuperellipticAndMordellUniformBounds

/-!
# Coefficient-Height-Free Superelliptic Bounds & Moduli-Uniform Shafarevich–Siegel Point Bounds

This module combines the Effective Monic Polynomial Discriminant Reduction theorem
(`monic_separable_sunit_discriminant_translation_bound`), the Effective Coprime Superelliptic &
Nonspecial Picard Shafarevich theorem (`coprime_superelliptic_effective_shafarevich`), and the
Kummer–subexponential `S`-unit engine (`hyperelliptic_equation_curve_field_uniform_subexponential`,
`superelliptic_equation_curve_field_uniform_subexponential`) to prove two landmark Diophantine
height theorems and unconditional Siegel finiteness over arbitrary algebraic number fields:

1. **Trelina–Győry–Pintér Coefficient-Height-Free Superelliptic & Hyperelliptic Bound
   (`superelliptic_sIntegral_points_discriminant_only_bound`)**:
   For every exponent `m ≥ 2`, polynomial degree `r ≥ 3`, degree bound `[K : ℚ] ≤ d_max`, and
   `ε > 0` (`n_{m, r} = m^2 (m - 1) r (r - 1) (r - 2)`), every monic separable `S₀`-integral
   polynomial `f ∈ K[X]` of degree `r` admits an `S₀`-integral translation center `τ_f ∈ 𝓞_{K, S₀}`
   (depending **only** on `S₀` and `f`, independent of `S`) such that for **every** finite place set
   `S` containing `S₀` and **every** `S`-integral solution `(x, y)` to `y^m = f(x)`,
   `max(h_K(x - τ_f), h_K(y)) ≤ C_0 * h_K(f.discr) + C_0 * |discr K|^{n_{m, r} + ε} * (monicDiscrRadicalNorm S₀ f)^{n_{m, r} - 1 + ε} * exp(C_1 * subexpPsi (max (siegelLogConductor S) 16))`
   with **zero** dependence on the naive coefficient height `∑_j h_K(f_j)` and sub-exponential
   conductor dependence on `S` (modernizing Trelina, *Dokl. Akad. Nauk BSSR* **22**, 1978, 881–884;
   Győry, *J. Reine Angew. Math.* **346**, 1984; Brindza, *Acta Math. Hungar.* **44**, 1984; and
   Bérczes–Evertse–Győry, *Compos. Math.* **149**, 2013).
2. **Unconditional Siegel Finiteness for All Monic Separable Superelliptic Curves
   (`superelliptic_sIntegral_points_finiteness`)**:
   Combines the unified Kummer height bound with Northcott's theorem to prove that for **every**
   number field `K`, `m ≥ 2`, `r ≥ 3`, `S : Finset (FinitePlace K)`, and **every** monic separable
   polynomial `f ∈ K[X]` of degree `r` (with no coefficient-integrality hypothesis), the set of
   `S`-integral points `{ p : K × K | IsSIntegral S p.1 ∧ p.2 ^ m = f.eval p.1 }` is finite.
3. **Moduli-Uniform Shafarevich–Siegel Height Bound Across Good-Reduction Families
   (`shafarevich_uniform_superelliptic_siegel_bound`, `shafarevich_uniform_picard_siegel_bound`)**:
   For every `W : CoprimeSuperellipticCurve K m n` (`m ≥ 2, n ≥ 3, gcd(m, n) = 1, [K : ℚ] ≤ d_max`)
   with good reduction outside `S₀`, on the canonical depressed `𝓞_K`-integral model `W' = chg • W`,
   every `S`-integral point `(x', y')` (for arbitrary `S`) satisfies
   `max(h_K(x'), h_K(y')) ≤ C_0 * |discr K|^{(3 n_{m, n} - 1)/2 + ε} * (∏_{v ∈ S₀} N(v))^{n_{m, n} - 1 + ε} * exp(C_1 * subexpPsi (max (siegelLogConductor S) 16))`
   with **zero** dependence on the individual curve `W`, its coefficients, `h_K`, or `R_K`
   (specializing to exponents `(1295 / 2 + ε, 431 + ε)` for nonspecial Picard curves `m = 3, n = 4`).
-/

set_option autoImplicit false

noncomputable section

open scoped Classical Finset BigOperators NumberField Polynomial
open NumberField Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.SzpiroAndEffectiveShafarevich
open TruthMines.HyperellipticEffectiveShafarevich
open TruthMines.SuperellipticAndMordellBounds

namespace TruthMines.PicardAndSuperellipticEffectiveShafarevich

universe u

/-! ## Section 1: Sub-Exponential Conductor, Evaluation Height & Unified Kummer Engine (`m ≥ 2`) -/

/-- Unified Kummer–splitting degree exponent `n_{m, r} = m^2 (m - 1) r (r - 1) (r - 2)`, matching
`4 r (r - 1) (r - 2)` for hyperelliptic equations (`m = 2`) and `m^2 (m - 1) r (r - 1) (r - 2)` for
higher superelliptic equations (`m ≥ 3`), and taking the value `432` for nonspecial Picard curves
(`m = 3, r = 4`). -/
def superellipticExponent (m r : ℕ) : ℕ :=
  m ^ 2 * (m - 1) * r * (r - 1) * (r - 2)

lemma twentyFour_le_superellipticExponent {m r : ℕ} (hm : 2 ≤ m) (hr : 3 ≤ r) :
    24 ≤ superellipticExponent m r := by
  unfold superellipticExponent
  have hm2 : 4 ≤ m ^ 2 := by nlinarith
  calc
    24 = 4 * 1 * 3 * 2 * 1 := rfl
    _ ≤ m ^ 2 * (m - 1) * r * (r - 1) * (r - 2) :=
      Nat.mul_le_mul
        (Nat.mul_le_mul
          (Nat.mul_le_mul
            (Nat.mul_le_mul hm2 (by omega))
            hr)
          (by omega))
        (by omega)

lemma subexpPsi_nonneg_of_sixteen_le {W : ℝ} (hW : 16 ≤ W) : 0 ≤ subexpPsi W := by
  unfold subexpPsi
  have hlogW : (2 : ℝ) ≤ Real.log W :=
    log_16_ge_2.trans (Real.log_le_log (by norm_num) hW)
  have hloglogW : (1 / 2 : ℝ) ≤ Real.log (Real.log W) :=
    half_le_log_log_of_16_le hW
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

lemma one_le_exp_mul_subexpPsi_max {K : Type*} [Field K] [NumberField K]
    {C_1 : ℝ} (hC1 : 0 ≤ C_1) (S : Finset (FinitePlace K)) :
    1 ≤ Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) :=
  Real.one_le_exp_iff.mpr
    (mul_nonneg hC1 (subexpPsi_nonneg_of_sixteen_le (le_max_right _ 16)))

private lemma absoluteLogHeight_finset_sum_range_le {K : Type*} [Field K] [NumberField K]
    (N : ℕ) (a : ℕ → K) :
    absoluteLogHeight (∑ j ∈ Finset.range N, a j) ≤
      (N : ℝ) * Real.log 2 + ∑ j ∈ Finset.range N, absoluteLogHeight (a j) := by
  induction N with
  | zero =>
    simp [absoluteLogHeight_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hadd := absoluteLogHeight_add_le (∑ j ∈ Finset.range k, a j) (a k)
    push_cast
    linarith [ih]

lemma absoluteLogHeight_eval_le {K : Type*} [Field K] [NumberField K]
    (g : K[X]) {r : ℕ} (hdeg : g.natDegree ≤ r) (u : K) :
    absoluteLogHeight (g.eval u) ≤
      ((r + 1 : ℕ) : ℝ) * Real.log 2 +
        (∑ j ∈ Finset.range (r + 1), absoluteLogHeight (g.coeff j)) +
        ((r * (r + 1) : ℕ) : ℝ) * absoluteLogHeight u := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) u]
  have h1 := absoluteLogHeight_finset_sum_range_le (r + 1) (fun j => g.coeff j * u ^ j)
  have hterm :
      ∀ j ∈ Finset.range (r + 1),
        absoluteLogHeight (g.coeff j * u ^ j) ≤
          absoluteLogHeight (g.coeff j) + (r : ℝ) * absoluteLogHeight u := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc
      absoluteLogHeight (g.coeff j * u ^ j)
        ≤ absoluteLogHeight (g.coeff j) + absoluteLogHeight (u ^ j) :=
          absoluteLogHeight_mul_le _ _
      _ = absoluteLogHeight (g.coeff j) + (j : ℝ) * absoluteLogHeight u := by
          rw [absoluteLogHeight_pow]
      _ ≤ absoluteLogHeight (g.coeff j) + (r : ℝ) * absoluteLogHeight u :=
          add_le_add_right (mul_le_mul_of_nonneg_right hj_le (absoluteLogHeight_nonneg u)) _
  have hsum_le :
      (∑ j ∈ Finset.range (r + 1), absoluteLogHeight (g.coeff j * u ^ j)) ≤
        (∑ j ∈ Finset.range (r + 1), absoluteLogHeight (g.coeff j)) +
          ((r * (r + 1) : ℕ) : ℝ) * absoluteLogHeight u := by
    calc
      (∑ j ∈ Finset.range (r + 1), absoluteLogHeight (g.coeff j * u ^ j))
        ≤ ∑ j ∈ Finset.range (r + 1),
            (absoluteLogHeight (g.coeff j) + (r : ℝ) * absoluteLogHeight u) :=
          Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.range (r + 1), absoluteLogHeight (g.coeff j)) +
            ((r * (r + 1) : ℕ) : ℝ) * absoluteLogHeight u := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  linarith

lemma absoluteLogHeight_of_pow_eq_eval_le {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (hm1 : 1 ≤ m) {g : K[X]} {r : ℕ} (hdeg : g.natDegree ≤ r)
    {u y : K} (heq : y ^ m = g.eval u) :
    absoluteLogHeight y ≤
      ((r + 1 : ℕ) : ℝ) * Real.log 2 +
        (∑ j ∈ Finset.range (r + 1), absoluteLogHeight (g.coeff j)) +
        ((r * (r + 1) : ℕ) : ℝ) * absoluteLogHeight u := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hy_nn : 0 ≤ absoluteLogHeight y := absoluteLogHeight_nonneg y
  have h1 : absoluteLogHeight y ≤ (m : ℝ) * absoluteLogHeight y :=
    le_mul_of_one_le_left hy_nn hm_ge1
  have h2 : (m : ℝ) * absoluteLogHeight y = absoluteLogHeight (g.eval u) := by
    rw [← absoluteLogHeight_pow, heq]
  linarith [absoluteLogHeight_eval_le g hdeg u]

/-- **Unified All-Exponent (`m ≥ 2`, `r ≥ 3`) Curve- and Field-Uniform Superelliptic Bound**:
Combines `hyperelliptic_equation_curve_field_uniform_subexponential` (`m = 2`) and
`superelliptic_equation_curve_field_uniform_subexponential` (`m ≥ 3`) into a single theorem valid
for all `2 ≤ m` and `3 ≤ r` with exponent `n_{m, r} = superellipticExponent m r`. -/
theorem unified_superelliptic_equation_subexponential
    (d_max m r : ℕ) (hm2 : 2 ≤ m) (hr3 : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    let n_mr : ℕ := superellipticExponent m r
    ∃ (C_0 C_1 : ℝ), 0 < C_0 ∧ 0 < C_1 ∧
      ∀ (K : Type u) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (f : K[X]), f.Separable → f.natDegree = r →
        ∀ (b : K), b ≠ 0 →
        ∀ (S : Finset (FinitePlace K)) (x y : K),
          IsSIntegral S x →
          f.eval x = b * y ^ m →
          absoluteLogHeight x ≤
            C_0 * (∑ j ∈ Finset.range (r + 1), absoluteLogHeight (f.coeff j)) +
              C_0 * |(NumberField.discr K : ℝ)| ^ ((n_mr : ℝ) + ε) *
                (curveRadicalNorm f b) ^ (((n_mr - 1 : ℕ) : ℝ) + ε) *
                Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by
  intro n_mr
  by_cases hm_eq : m = 2
  · subst hm_eq
    obtain ⟨C_0, C_1, hC0, hC1, hhyp⟩ :=
      hyperelliptic_equation_curve_field_uniform_subexponential.{u} d_max r hr3 hε
    refine ⟨C_0, C_1, hC0, hC1, fun K _ _ hdeg f hsep hdeg_f b hb S x y hxS heq => ?_⟩
    have hexp : n_mr = 4 * r * (r - 1) * (r - 2) := by
      dsimp only [n_mr, superellipticExponent]
      norm_num
    rw [hexp]
    exact hhyp K hdeg f hsep hdeg_f b hb S x y hxS heq
  · have hm3 : 3 ≤ m := by omega
    exact superelliptic_equation_curve_field_uniform_subexponential.{u} d_max m r hm3 hr3 hε

/-! ## Section 2: Trelina–Győry–Pintér Coefficient-Height-Free Superelliptic Bounds & Finiteness -/

/-- Intrinsic bad places of a monic polynomial `f : K[X]` whose coefficients are `S₀`-integral:
`S₀ ∪ supp(f.discr)`. When `S₀ = ∅` (`f ∈ 𝓞_K[X]`), this depends **only** on `f.discr`. -/
def monicDiscrBadPlaces {K : Type*} [Field K] [NumberField K]
    (S₀ : Finset (FinitePlace K)) (f : K[X]) : Finset (FinitePlace K) :=
  S₀ ∪ (if hd : f.discr = 0 then ∅ else sUnitSupport f.discr hd)

/-- Squarefree product of prime-ideal norms over `monicDiscrBadPlaces S₀ f`. -/
def monicDiscrRadicalNorm {K : Type*} [Field K] [NumberField K]
    (S₀ : Finset (FinitePlace K)) (f : K[X]) : ℝ :=
  ∏ v ∈ monicDiscrBadPlaces S₀ f, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

lemma one_le_monicDiscrRadicalNorm {K : Type*} [Field K] [NumberField K]
    (S₀ : Finset (FinitePlace K)) (f : K[X]) :
    1 ≤ monicDiscrRadicalNorm S₀ f :=
  one_le_finset_prod_absNorm (monicDiscrBadPlaces S₀ f)

private lemma finset_prod_absNorm_mono {K : Type*} [Field K] [NumberField K]
    {A B : Finset (FinitePlace K)} (hAB : A ⊆ B) :
    (∏ v ∈ A, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
      ∏ v ∈ B, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  have hsplit : B = A ∪ (B \ A) := (Finset.union_sdiff_of_subset hAB).symm
  rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
  exact le_mul_of_one_le_right
    (zero_le_one.trans (one_le_finset_prod_absNorm A))
    (one_le_finset_prod_absNorm (B \ A))

lemma curveBadPlaces_subset_monicDiscrBadPlaces {K : Type*} [Field K] [NumberField K]
    {S₀ : Finset (FinitePlace K)} {f g : K[X]}
    (hg_mon : g.Monic) (hg_int : ∀ i : ℕ, IsSIntegral S₀ (g.coeff i))
    (hdiscr_eq : g.discr = f.discr) :
    curveBadPlaces g (1 : K) ⊆ monicDiscrBadPlaces S₀ f := by
  intro v hv
  unfold curveBadPlaces at hv
  rcases Finset.mem_union.mp hv with hv123 | hv4
  · rcases Finset.mem_union.mp hv123 with hv12 | hv3
    · rcases Finset.mem_union.mp hv12 with hv1 | hv2
      · refine Finset.mem_union_left _ ?_
        by_contra hnotS₀
        have hall : ∀ i : ℕ, v (g.coeff i) ≤ 1 := fun i => hg_int i v hnotS₀
        exact ((notMem_polyCoeffPoleSupport_iff g v).mpr hall) hv1
      · exfalso
        have hlc : g.leadingCoeff = 1 := hg_mon.leadingCoeff
        rw [hlc] at hv2
        simp only [one_ne_zero, ↓reduceDIte] at hv2
        exact ((mem_sUnitSupport_iff one_ne_zero v).mp hv2) (map_one v)
    · exfalso
      simp only [one_ne_zero, ↓reduceDIte] at hv3
      exact ((mem_sUnitSupport_iff one_ne_zero v).mp hv3) (map_one v)
  · refine Finset.mem_union_right _ ?_
    rwa [hdiscr_eq] at hv4

lemma curveRadicalNorm_le_monicDiscrRadicalNorm {K : Type*} [Field K] [NumberField K]
    {S₀ : Finset (FinitePlace K)} {f g : K[X]}
    (hg_mon : g.Monic) (hg_int : ∀ i : ℕ, IsSIntegral S₀ (g.coeff i))
    (hdiscr_eq : g.discr = f.discr) :
    curveRadicalNorm g (1 : K) ≤ monicDiscrRadicalNorm S₀ f :=
  finset_prod_absNorm_mono (curveBadPlaces_subset_monicDiscrBadPlaces hg_mon hg_int hdiscr_eq)

/-- **Trelina–Győry–Pintér Coefficient-Height-Free Superelliptic & Hyperelliptic Bound**:
For every exponent `m ≥ 2`, polynomial degree `r ≥ 3`, degree bound `d_max : ℕ`, and `ε > 0`
(`n_{m, r} = m^2 (m - 1) r (r - 1) (r - 2)`), there exist constants `C_0 > 0` and `C_1 > 0`
(depending **only** on `d_max`, `m`, `r`, and `ε`, with **zero** dependence on `K`, `h_K`, `R_K`,
`S₀`, `S`, or `f`) such that for every algebraic number field `K` (`[K : ℚ] ≤ d_max`), every finite
place set `S₀ : Finset (FinitePlace K)`, and every monic separable `S₀`-integral polynomial
`f : K[X]` of degree `r`, there exists an `S₀`-integral center `τ_f : K` (`IsSIntegral S₀ τ_f`,
depending only on `S₀` and `f`) such that:
1. every shifted coefficient satisfies
   `h_K((f.comp (X + C τ_f)).coeff i) ≤ h_K(f.discr) + C_0 * |discr K|^{n_{m, r} + ε} * (monicDiscrRadicalNorm S₀ f)^{n_{m, r} - 1 + ε}`, and
2. for **every** finite place set `S : Finset (FinitePlace K)` with `S₀ ⊆ S` and **every**
   `S`-integral solution `(x, y)` to `y^m = f.eval x` (`IsSIntegral S x`),
   `max (h_K(x - τ_f)) (h_K(y)) ≤ C_0 * h_K(f.discr) + C_0 * |discr K|^{n_{m, r} + ε} * (monicDiscrRadicalNorm S₀ f)^{n_{m, r} - 1 + ε} * exp(C_1 * subexpPsi (max (siegelLogConductor S) 16))`,
with **zero** dependence on `∑_j h_K(f.coeff j)`. -/
theorem superelliptic_sIntegral_points_discriminant_only_bound
    (d_max m r : ℕ) (hm2 : 2 ≤ m) (hr3 : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    let n_mr : ℕ := superellipticExponent m r
    ∃ (C_0 C_1 : ℝ), 0 < C_0 ∧ 0 < C_1 ∧
      ∀ (K : Type u) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (S₀ : Finset (FinitePlace K)) (f : K[X]),
          f.Monic →
          f.Separable →
          f.natDegree = r →
          (∀ i : ℕ, IsSIntegral S₀ (f.coeff i)) →
          ∃ τ_f : K,
            IsSIntegral S₀ τ_f ∧
            (∀ i : ℕ,
              absoluteLogHeight ((f.comp (X + Polynomial.C τ_f)).coeff i) ≤
                absoluteLogHeight f.discr +
                  C_0 * |(NumberField.discr K : ℝ)| ^ ((n_mr : ℝ) + ε) *
                    (monicDiscrRadicalNorm S₀ f) ^ (((n_mr - 1 : ℕ) : ℝ) + ε)) ∧
            ∀ (S : Finset (FinitePlace K)),
              S₀ ⊆ S →
              ∀ (x y : K),
                IsSIntegral S x →
                y ^ m = f.eval x →
                max (absoluteLogHeight (x - τ_f)) (absoluteLogHeight y) ≤
                  C_0 * absoluteLogHeight f.discr +
                    C_0 * |(NumberField.discr K : ℝ)| ^ ((n_mr : ℝ) + ε) *
                      (monicDiscrRadicalNorm S₀ f) ^ (((n_mr - 1 : ℕ) : ℝ) + ε) *
                      Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by
  intro n_mr
  let m_r : ℕ := r * (r - 1) * (r - 2)
  have hmr_le : m_r ≤ n_mr := by
    dsimp only [m_r, n_mr, superellipticExponent]
    have hm_fac : 1 ≤ m ^ 2 * (m - 1) :=
      Nat.mul_pos (pow_pos (by omega) 2) (by omega)
    calc
      r * (r - 1) * (r - 2)
        = 1 * r * (r - 1) * (r - 2) := by ring
      _ ≤ (m ^ 2 * (m - 1)) * r * (r - 1) * (r - 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm_fac))
  obtain ⟨C_tr, hCtr_pos, htr⟩ :=
    monic_separable_sunit_discriminant_translation_bound.{u} r hr3 d_max hε
  obtain ⟨C_kum, C_1, hCkum_pos, hC1_pos, hkum⟩ :=
    unified_superelliptic_equation_subexponential.{u} d_max m r hm2 hr3 hε
  let R_deg : ℝ := ((r + 1 : ℕ) : ℝ)
  let R_quad : ℝ := ((r * (r + 1) : ℕ) : ℝ)
  let A_coeff : ℝ := 1 + R_quad * C_kum
  let C_0 : ℝ :=
    max (C_tr + 1)
      (max (A_coeff * R_deg)
        (R_deg * Real.log 2 + A_coeff * R_deg * C_tr + R_quad * C_kum + C_kum + 1))
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hA_pos : 0 < A_coeff := by dsimp only [A_coeff, R_quad]; positivity
  have hC0_pos : 0 < C_0 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_0, C_1, hC0_pos, hC1_pos, ?_⟩
  intro K _ _ hdeg_K S₀ f hf_mon hf_sep hf_deg hf_int
  let B_f : Finset (FinitePlace K) := monicDiscrBadPlaces S₀ f
  have hS₀_sub_Bf : S₀ ⊆ B_f := Finset.subset_union_left
  have hf_discr_ne : f.discr ≠ 0 := by
    let L := f.SplittingField
    let φ := algebraMap K L
    have hsp : (f.map φ).Splits := Polynomial.SplittingField.splits f
    have hprod := prod_root_diffs_eq_sign_mul_discr hf_mon hf_sep (by rw [hf_deg]; omega) hsp
    dsimp only at hprod
    intro h0
    rw [h0, map_zero, mul_zero] at hprod
    rcases Finset.prod_eq_zero_iff.mp hprod with ⟨α, _, hinner0⟩
    rcases Finset.prod_eq_zero_iff.mp hinner0 with ⟨β, hβ_er, hsub0⟩
    exact (Finset.mem_erase.mp hβ_er).1 (sub_eq_zero.mp hsub0).symm
  have hf_discr_sunit : IsSUnit B_f f.discr := by
    refine ⟨hf_discr_ne, fun v hv_not => ?_⟩
    have hv_not_supp : v ∉ sUnitSupport f.discr hf_discr_ne := by
      intro hmem
      apply hv_not
      refine Finset.mem_union_right _ ?_
      simpa [hf_discr_ne] using hmem
    exact by_contra fun hne => hv_not_supp ((mem_sUnitSupport_iff hf_discr_ne v).mpr hne)
  obtain ⟨τ_f, hτ_int, hτ_coeff⟩ :=
    htr hdeg_K S₀ B_f hS₀_sub_Bf f hf_mon hf_sep hf_deg hf_int hf_discr_sunit
  let g : K[X] := f.comp (X + Polynomial.C τ_f)
  have hg_aff : g = affineScalePoly f 1 τ_f := by
    dsimp only [g, affineScalePoly]; simp
  have hg_mon : g.Monic := hg_aff ▸ affineScalePoly_monic hf_mon one_ne_zero τ_f
  have hg_sep : g.Separable := hg_aff ▸ affineScalePoly_separable hf_mon hf_sep one_ne_zero τ_f
  have hg_deg : g.natDegree = r := by
    rw [hg_aff, affineScalePoly_natDegree f one_ne_zero τ_f, hf_deg]
  have hg_discr : g.discr = f.discr :=
    comp_X_add_C_discr hf_mon hf_sep (by rw [hf_deg]; omega) τ_f
  have hg_int : ∀ i : ℕ, IsSIntegral S₀ (g.coeff i) := by
    intro i v hv_not
    exact finitePlace_comp_X_add_C_coeff_le_one v (fun j => hf_int j v hv_not) (hτ_int v hv_not) i
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : 1 ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    dsimp only [D_K]; rw [← Int.cast_abs]; exact_mod_cast h1
  let N_Bf : ℝ := monicDiscrRadicalNorm S₀ f
  have hNBf_ge1 : 1 ≤ N_Bf := one_le_monicDiscrRadicalNorm S₀ f
  have hDK_pow_le : D_K ^ ((m_r : ℝ) + ε) ≤ D_K ^ ((n_mr : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hDK_ge1 (by
      have : (m_r : ℝ) ≤ (n_mr : ℝ) := by exact_mod_cast hmr_le
      linarith)
  have hNBf_pow_le :
      N_Bf ^ (((m_r - 1 : ℕ) : ℝ) + ε) ≤ N_Bf ^ (((n_mr - 1 : ℕ) : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hNBf_ge1 (by
      have : ((m_r - 1 : ℕ) : ℝ) ≤ ((n_mr - 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.sub_le_sub_right hmr_le 1)
      linarith)
  let M_tr : ℝ := D_K ^ ((n_mr : ℝ) + ε) * N_Bf ^ (((n_mr - 1 : ℕ) : ℝ) + ε)
  have hMtr_ge1 : 1 ≤ M_tr :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hDK_ge1 (by positivity))
      (Real.one_le_rpow hNBf_ge1 (by positivity))
  have hg_coeff_Mtr :
      ∀ i : ℕ, absoluteLogHeight (g.coeff i) ≤ absoluteLogHeight f.discr + C_tr * M_tr := by
    intro i
    have hi := hτ_coeff i
    have hprod_le :
        D_K ^ ((m_r : ℝ) + ε) * N_Bf ^ (((m_r - 1 : ℕ) : ℝ) + ε) ≤ M_tr :=
      mul_le_mul hDK_pow_le hNBf_pow_le
        (Real.rpow_nonneg (zero_le_one.trans hNBf_ge1) _)
        (Real.rpow_nonneg (zero_le_one.trans hDK_ge1) _)
    have hCmul :
        C_tr * D_K ^ ((m_r : ℝ) + ε) * N_Bf ^ (((m_r - 1 : ℕ) : ℝ) + ε) ≤ C_tr * M_tr := by
      calc
        C_tr * D_K ^ ((m_r : ℝ) + ε) * N_Bf ^ (((m_r - 1 : ℕ) : ℝ) + ε)
          = C_tr * (D_K ^ ((m_r : ℝ) + ε) * N_Bf ^ (((m_r - 1 : ℕ) : ℝ) + ε)) := by ring
        _ ≤ C_tr * M_tr := mul_le_mul_of_nonneg_left hprod_le hCtr_pos.le
    exact hi.trans (add_le_add_right hCmul _)
  refine ⟨τ_f, hτ_int, fun i => ?_, fun S hS₀_S x y hxS heq => ?_⟩
  · have hCtr_le_C0 : C_tr ≤ C_0 := by
      have : C_tr + 1 ≤ C_0 := le_max_left _ _
      linarith
    have h1 : C_tr * M_tr ≤ C_0 * M_tr :=
      mul_le_mul_of_nonneg_right hCtr_le_C0 (zero_le_one.trans hMtr_ge1)
    have hrw :
        C_0 * M_tr =
          C_0 * |(NumberField.discr K : ℝ)| ^ ((n_mr : ℝ) + ε) *
            (monicDiscrRadicalNorm S₀ f) ^ (((n_mr - 1 : ℕ) : ℝ) + ε) := by
      dsimp only [M_tr, D_K, N_Bf]; ring
    rw [← hrw]
    exact (hg_coeff_Mtr i).trans (add_le_add_right h1 _)
  · let u : K := x - τ_f
    have hu_S : IsSIntegral S u := by
      intro v hv_notS
      have hv_notS₀ : v ∉ S₀ := fun h => hv_notS (hS₀_S h)
      dsimp only [u]
      rw [sub_eq_add_neg]
      exact (FinitePlace.add_le v x (-τ_f)).trans
        (max_le (hxS v hv_notS) (by rw [map_neg_eq_map]; exact hτ_int v hv_notS₀))
    have hg_eval : g.eval u = (1 : K) * y ^ m := by
      dsimp only [g, u]
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        sub_add_cancel, ← heq, one_mul]
    have hu_bound := hkum K hdeg_K g hg_sep hg_deg (1 : K) one_ne_zero S u y hu_S hg_eval
    have hrad_le : curveRadicalNorm g (1 : K) ≤ N_Bf :=
      curveRadicalNorm_le_monicDiscrRadicalNorm hg_mon hg_int hg_discr
    have hrad_pow_le :
        (curveRadicalNorm g (1 : K)) ^ (((n_mr - 1 : ℕ) : ℝ) + ε) ≤
          N_Bf ^ (((n_mr - 1 : ℕ) : ℝ) + ε) :=
      Real.rpow_le_rpow (zero_le_one.trans (one_le_curveRadicalNorm g 1)) hrad_le (by positivity)
    let E_S : ℝ := Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16))
    have hES_ge1 : 1 ≤ E_S := one_le_exp_mul_subexpPsi_max hC1_pos.le S
    have hsum_g :
        (∑ j ∈ Finset.range (r + 1), absoluteLogHeight (g.coeff j)) ≤
          R_deg * absoluteLogHeight f.discr + (R_deg * C_tr) * M_tr := by
      calc
        (∑ j ∈ Finset.range (r + 1), absoluteLogHeight (g.coeff j))
          ≤ ∑ _j ∈ Finset.range (r + 1), (absoluteLogHeight f.discr + C_tr * M_tr) :=
            Finset.sum_le_sum fun j _ => hg_coeff_Mtr j
        _ = R_deg * absoluteLogHeight f.discr + (R_deg * C_tr) * M_tr := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            dsimp only [R_deg]; ring
    have hkum_term2 :
        C_kum * D_K ^ ((n_mr : ℝ) + ε) *
            (curveRadicalNorm g (1 : K)) ^ (((n_mr - 1 : ℕ) : ℝ) + ε) * E_S ≤
          C_kum * (M_tr * E_S) := by
      have hCD_nn : 0 ≤ C_kum * D_K ^ ((n_mr : ℝ) + ε) :=
        mul_nonneg hCkum_pos.le (Real.rpow_nonneg (zero_le_one.trans hDK_ge1) _)
      have h1 := mul_le_mul_of_nonneg_left hrad_pow_le hCD_nn
      have h2 := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hES_ge1)
      have hrw :
          C_kum * D_K ^ ((n_mr : ℝ) + ε) * (N_Bf ^ (((n_mr - 1 : ℕ) : ℝ) + ε)) * E_S =
            C_kum * (M_tr * E_S) := by dsimp only [M_tr]; ring
      rwa [hrw] at h2
    have hMtr_le_ME : M_tr ≤ M_tr * E_S :=
      le_mul_of_one_le_right (zero_le_one.trans hMtr_ge1) hES_ge1
    have h1_le_ME : 1 ≤ M_tr * E_S :=
      one_le_mul_of_one_le_of_one_le hMtr_ge1 hES_ge1
    have hu_le :
        absoluteLogHeight u ≤
          (C_kum * R_deg) * absoluteLogHeight f.discr +
            (C_kum * R_deg * C_tr + C_kum) * (M_tr * E_S) := by
      have hmul_sum := mul_le_mul_of_nonneg_left hsum_g hCkum_pos.le
      have hCtr_nn : 0 ≤ C_kum * R_deg * C_tr := by positivity
      have hM_mul : (C_kum * R_deg * C_tr) * M_tr ≤ (C_kum * R_deg * C_tr) * (M_tr * E_S) :=
        mul_le_mul_of_nonneg_left hMtr_le_ME hCtr_nn
      linarith [hu_bound, hkum_term2]
    have hy_eval_le :
        absoluteLogHeight y ≤
          R_deg * Real.log 2 +
            (∑ j ∈ Finset.range (r + 1), absoluteLogHeight (g.coeff j)) +
            R_quad * absoluteLogHeight u :=
      absoluteLogHeight_of_pow_eq_eval_le (m := m) (by omega) hg_deg.le
        (by rw [hg_eval, one_mul])
    have hC0_ge_discr : A_coeff * R_deg ≤ C_0 :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hC0_ge_main :
        R_deg * Real.log 2 + A_coeff * R_deg * C_tr + R_quad * C_kum + C_kum ≤ C_0 := by
      have : R_deg * Real.log 2 + A_coeff * R_deg * C_tr + R_quad * C_kum + C_kum + 1 ≤ C_0 :=
        (le_max_right _ _).trans (le_max_right _ _)
      linarith
    have hdiscr_nn : 0 ≤ absoluteLogHeight f.discr := absoluteLogHeight_nonneg _
    have hRdeg_nn : 0 ≤ R_deg := by dsimp only [R_deg]; positivity
    have hRquad_nn : 0 ≤ R_quad := by dsimp only [R_quad]; positivity
    have hCkum_le_A : C_kum ≤ A_coeff := by
      dsimp only [A_coeff]
      have hRq1 : (1 : ℝ) ≤ R_quad := by
        dsimp only [R_quad]
        exact_mod_cast (show 1 ≤ r * (r + 1) by nlinarith)
      nlinarith
    have htarget_eq :
        C_0 * absoluteLogHeight f.discr + C_0 * (M_tr * E_S) =
          C_0 * absoluteLogHeight f.discr +
            C_0 * |(NumberField.discr K : ℝ)| ^ ((n_mr : ℝ) + ε) *
              (monicDiscrRadicalNorm S₀ f) ^ (((n_mr - 1 : ℕ) : ℝ) + ε) *
              Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by
      dsimp only [M_tr, D_K, N_Bf, E_S]; ring
    rw [← htarget_eq]
    refine max_le ?_ ?_
    · have ha : C_kum * R_deg ≤ C_0 :=
        (mul_le_mul_of_nonneg_right hCkum_le_A hRdeg_nn).trans hC0_ge_discr
      have hb : C_kum * R_deg * C_tr + C_kum ≤ C_0 := by
        have h1 : C_kum * R_deg * C_tr ≤ A_coeff * R_deg * C_tr :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCkum_le_A hRdeg_nn) hCtr_pos.le
        have h2 : 0 ≤ R_deg * Real.log 2 := mul_nonneg hRdeg_nn hlog2_nn
        have h3 : 0 ≤ R_quad * C_kum := mul_nonneg hRquad_nn hCkum_pos.le
        linarith
      nlinarith [hu_le, mul_le_mul_of_nonneg_right ha hdiscr_nn,
        mul_le_mul_of_nonneg_right hb (zero_le_one.trans h1_le_ME)]
    · have hy_comb :
          absoluteLogHeight y ≤
            (A_coeff * R_deg) * absoluteLogHeight f.discr +
              (R_deg * Real.log 2 + A_coeff * R_deg * C_tr + R_quad * C_kum) * (M_tr * E_S) := by
        have hRq_u := mul_le_mul_of_nonneg_left hu_le hRquad_nn
        have hconst_ME : R_deg * Real.log 2 ≤ (R_deg * Real.log 2) * (M_tr * E_S) :=
          le_mul_of_one_le_right (mul_nonneg hRdeg_nn hlog2_nn) h1_le_ME
        have hsum_ME : (R_deg * C_tr) * M_tr ≤ (R_deg * C_tr) * (M_tr * E_S) :=
          mul_le_mul_of_nonneg_left hMtr_le_ME (mul_nonneg hRdeg_nn hCtr_pos.le)
        have hA_expand :
            R_deg + R_quad * (C_kum * R_deg) = A_coeff * R_deg := by
          dsimp only [A_coeff]; ring
        have hA_tr_expand :
            R_deg * C_tr + R_quad * (C_kum * R_deg * C_tr + C_kum) =
              A_coeff * R_deg * C_tr + R_quad * C_kum := by
          dsimp only [A_coeff]; ring
        linarith [hy_eval_le, hsum_g]
      have hb :
          R_deg * Real.log 2 + A_coeff * R_deg * C_tr + R_quad * C_kum ≤ C_0 := by
        linarith [hCkum_pos]
      nlinarith [hy_comb, mul_le_mul_of_nonneg_right hC0_ge_discr hdiscr_nn,
        mul_le_mul_of_nonneg_right hb (zero_le_one.trans h1_le_ME)]

/-- **Unconditional Siegel Finiteness Theorem for Superelliptic & Hyperelliptic Curves**:
For every algebraic number field `K`, every exponent `m ≥ 2`, every polynomial degree `r ≥ 3`,
every finite set of places `S : Finset (FinitePlace K)`, and **every** monic separable polynomial
`f : K[X]` of degree `r` (with no coefficient-integrality restriction), the set of `S`-integral
points `{ p : K × K | IsSIntegral S p.1 ∧ p.2 ^ m = f.eval p.1 }` is finite. -/
theorem superelliptic_sIntegral_points_finiteness
    (K : Type u) [Field K] [NumberField K]
    (m r : ℕ) (hm2 : 2 ≤ m) (hr3 : 3 ≤ r)
    (S : Finset (FinitePlace K)) (f : K[X])
    (hf_sep : f.Separable) (hf_deg : f.natDegree = r) :
    { p : K × K | IsSIntegral S p.1 ∧ p.2 ^ m = f.eval p.1 }.Finite := by
  obtain ⟨C_0, C_1, _, _, hkum⟩ :=
    unified_superelliptic_equation_subexponential.{u} (Module.finrank ℚ K) m r hm2 hr3 zero_lt_one
  let n_mr : ℕ := superellipticExponent m r
  let H_f : ℝ := ∑ j ∈ Finset.range (r + 1), absoluteLogHeight (f.coeff j)
  let B_x : ℝ :=
    C_0 * H_f +
      C_0 * |(NumberField.discr K : ℝ)| ^ ((n_mr : ℝ) + 1) *
        (curveRadicalNorm f (1 : K)) ^ (((n_mr - 1 : ℕ) : ℝ) + 1) *
        Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16))
  let B_y : ℝ :=
    ((r + 1 : ℕ) : ℝ) * Real.log 2 + H_f + ((r * (r + 1) : ℕ) : ℝ) * B_x
  let B_max : ℝ := (Module.finrank ℚ K : ℝ) * max B_x B_y
  let Box : Set K := { z : K | Height.logHeight₁ z ≤ B_max }
  have hBox_fin : Box.Finite := NumberField.finite_setOfPred_logHeight₁_le (K := K) B_max
  refine (hBox_fin.prod hBox_fin).subset ?_
  rintro ⟨x, y⟩ ⟨hxS, heq⟩
  have hx_le : absoluteLogHeight x ≤ B_x :=
    hkum K le_rfl f hf_sep hf_deg (1 : K) one_ne_zero S x y hxS (by rw [← heq, one_mul])
  have hy_le : absoluteLogHeight y ≤ B_y := by
    have h1 := absoluteLogHeight_of_pow_eq_eval_le (by omega) hf_deg.le heq
    have hmul :
        ((r * (r + 1) : ℕ) : ℝ) * absoluteLogHeight x ≤ ((r * (r + 1) : ℕ) : ℝ) * B_x :=
      mul_le_mul_of_nonneg_left hx_le (Nat.cast_nonneg _)
    dsimp only [B_y, H_f] at *
    linarith
  refine ⟨?_, ?_⟩
  · rw [Set.mem_ofPred_eq, logHeight₁_eq_finrank_mul_absoluteLogHeight]
    exact mul_le_mul_of_nonneg_left (hx_le.trans (le_max_left _ _)) (Nat.cast_nonneg _)
  · rw [Set.mem_ofPred_eq, logHeight₁_eq_finrank_mul_absoluteLogHeight]
    exact mul_le_mul_of_nonneg_left (hy_le.trans (le_max_right _ _)) (Nat.cast_nonneg _)

/-! ## Section 3: Moduli-Uniform Shafarevich–Siegel Height Bounds Across Good-Reduction Families -/

/-- **Moduli-Uniform Shafarevich–Siegel Height Bound for Coprime Pointed Superelliptic Curves**:
For every coprime pair `(m, n)` (`2 ≤ m`, `3 ≤ n`, `Nat.Coprime m n`), field-degree bound
`d_max : ℕ`, and `ε > 0` (`n_{m, n} = m^2 (m - 1) n (n - 1) (n - 2)`), there exist constants
`C_0 > 0` and `C_1 > 0` (depending **only** on `m`, `n`, `d_max`, and `ε`, with **zero** dependence
on `K`, `h_K`, `R_K`, `S₀`, `S`, or the curve `W`) such that for every algebraic number field `K`
(`[K : ℚ] ≤ d_max`), every bad-reduction set `S₀ : Finset (FinitePlace K)`, and every curve
`W : CoprimeSuperellipticCurve K m n` satisfying `W.HasGoodReductionOutside S₀`, there exists an
explicit variable change `chg : CoprimeSuperellipticChange K m n` such that `W' := chg • W` is
depressed and globally `𝓞_K`-integral, and for **every** finite place set
`S : Finset (FinitePlace K)` and **every** `S`-integral point `(x', y')` on `W'`
(`IsSIntegral S x'`, `W'.evalLHS x' y' = W'.P.eval x'`),
`max (h_K(x')) (h_K(y')) ≤ C_0 * |discr K|^{(3 n_{m, n} - 1)/2 + ε} * (∏_{v ∈ S₀} N(v))^{n_{m, n} - 1 + ε} * exp(C_1 * subexpPsi (max (siegelLogConductor S) 16))`. -/
theorem shafarevich_uniform_superelliptic_siegel_bound
    (m n : ℕ) (hm : 2 ≤ m) (hn : 3 ≤ n) (hcop : Nat.Coprime m n)
    (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let n_mn : ℕ := superellipticExponent m n
    ∃ (C_0 C_1 : ℝ), 0 < C_0 ∧ 0 < C_1 ∧
      ∀ (K : Type u) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (S₀ : Finset (FinitePlace K)) (W : CoprimeSuperellipticCurve K m n),
          W.HasGoodReductionOutside S₀ →
          ∃ chg : CoprimeSuperellipticChange K m n,
            (chg • W).IsDepressed ∧
            (chg • W).IsGlobalIntegral ∧
            ∀ (S : Finset (FinitePlace K)) (x' y' : K),
              IsSIntegral S x' →
              (chg • W).evalLHS x' y' = (chg • W).P.eval x' →
              max (absoluteLogHeight x') (absoluteLogHeight y') ≤
                C_0 * |(NumberField.discr K : ℝ)| ^ (((3 * (n_mn : ℝ) - 1) / 2) + ε) *
                  (∏ v ∈ S₀, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                    (((n_mn - 1 : ℕ) : ℝ) + ε) *
                  Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by
  intro n_mn
  have hε2 : 0 < ε / 2 := half_pos hε
  let m_n : ℕ := n * (n - 1) * (n - 2)
  have hmn_ge24 : 24 ≤ n_mn := twentyFour_le_superellipticExponent hm hn
  have hmn_sub : m_n ≤ n_mn := by
    dsimp only [m_n, n_mn, superellipticExponent]
    have hm_fac : 1 ≤ m ^ 2 * (m - 1) :=
      Nat.mul_pos (pow_pos (by omega) 2) (by omega)
    calc
      n * (n - 1) * (n - 2)
        = 1 * n * (n - 1) * (n - 2) := by ring
      _ ≤ (m ^ 2 * (m - 1)) * n * (n - 1) * (n - 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm_fac))
  obtain ⟨C_shaf, hCshaf_pos, hshaf⟩ :=
    coprime_superelliptic_effective_shafarevich.{u} m n hm hn hcop d_max hε2
  obtain ⟨C_kum, C_1, hCkum_pos, hC1_pos, hkum⟩ :=
    unified_superelliptic_equation_subexponential.{u} d_max m n hm hn hε2
  let exp_rad : ℝ := ((n_mn - 1 : ℕ) : ℝ) + ε / 2
  have hexp_rad_pos : 0 < exp_rad := by dsimp only [exp_rad]; positivity
  let K_fac : ℝ := ((((3 * m * n : ℕ) : ℝ) ^ d_max) ^ exp_rad)
  have h3mn_ge1 : (1 : ℝ) ≤ ((3 * m * n : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ 3 * m * n by nlinarith)
  have hK_fac_pos : 0 < K_fac :=
    Real.rpow_pos_of_pos (pow_pos (zero_lt_one.trans_le h3mn_ge1) d_max) _
  let N_deg : ℝ := ((n + 1 : ℕ) : ℝ)
  let N_quad : ℝ := ((n * (n + 1) : ℕ) : ℝ)
  let C_x : ℝ := C_kum * N_deg * C_shaf + C_kum * K_fac
  let C_0 : ℝ := N_deg * Real.log 2 + N_deg * C_shaf + (N_quad + 1) * C_x + 1
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hCx_pos : 0 < C_x := by dsimp only [C_x, N_deg]; positivity
  have hC0_pos : 0 < C_0 := by dsimp only [C_0, N_deg, N_quad]; positivity
  refine ⟨C_0, C_1, hC0_pos, hC1_pos, ?_⟩
  intro K _ _ hdeg_K S₀ W hgood
  obtain ⟨chg, hdep, hglob, hdefect, hcoeff_shaf⟩ := hshaf hdeg_K S₀ W hgood
  let W' := chg • W
  have hW'P_eq : W'.P = W'.completedPoly := by
    unfold CoprimeSuperellipticCurve.completedPoly CoprimeSuperellipticCurve.shiftPoly
    rw [hdep.1, mul_zero, zero_pow (by omega), add_zero]
  have hW'P_sep : W'.P.Separable := hW'P_eq ▸ W'.completedPoly_separable
  have hW'P_discr_ne : W'.P.discr ≠ 0 := hW'P_eq ▸ W'.completedPoly_discr_ne_zero
  have hW'P_int_empty : ∀ i : ℕ, IsSIntegral ∅ (W'.P.coeff i) := by
    intro i v _
    exact (hglob.isLocalIntegral v).1 i
  have hrad_W' :
      curveRadicalNorm W'.P (1 : K) ≤
        ((3 * m * n : ℕ) : ℝ) ^ d_max *
          Real.sqrt |(NumberField.discr K : ℝ)| *
          (∏ v ∈ S₀, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
    have h1 : curveRadicalNorm W'.P (1 : K) ≤ monicDiscrRadicalNorm ∅ W'.P :=
      curveRadicalNorm_le_monicDiscrRadicalNorm W'.monic_P hW'P_int_empty rfl
    have h2 :
        monicDiscrRadicalNorm ∅ W'.P =
          ∏ v ∈ sUnitSupport W'.P.discr hW'P_discr_ne,
            (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      unfold monicDiscrRadicalNorm monicDiscrBadPlaces
      simp [hW'P_discr_ne]
    have h3 := hdefect hW'P_discr_ne
    have h4 :
        ((3 * m * n : ℕ) : ℝ) ^ (Module.finrank ℚ K) ≤ ((3 * m * n : ℕ) : ℝ) ^ d_max :=
      pow_le_pow_right₀ h3mn_ge1 hdeg_K
    have hfac_nn :
        0 ≤ Real.sqrt |(NumberField.discr K : ℝ)| *
            (∏ v ∈ S₀, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) :=
      mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans (one_le_finset_prod_absNorm S₀))
    have h5 :
        ((3 * m * n : ℕ) : ℝ) ^ (Module.finrank ℚ K) *
            Real.sqrt |(NumberField.discr K : ℝ)| *
            (∏ v ∈ S₀, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          ((3 * m * n : ℕ) : ℝ) ^ d_max *
            Real.sqrt |(NumberField.discr K : ℝ)| *
            (∏ v ∈ S₀, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
      calc
        ((3 * m * n : ℕ) : ℝ) ^ (Module.finrank ℚ K) *
            Real.sqrt |(NumberField.discr K : ℝ)| *
            (∏ v ∈ S₀, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
          = ((3 * m * n : ℕ) : ℝ) ^ (Module.finrank ℚ K) *
              (Real.sqrt |(NumberField.discr K : ℝ)| *
                (∏ v ∈ S₀, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))) := by ring
        _ ≤ ((3 * m * n : ℕ) : ℝ) ^ d_max *
              (Real.sqrt |(NumberField.discr K : ℝ)| *
                (∏ v ∈ S₀, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))) :=
            mul_le_mul_of_nonneg_right h4 hfac_nn
        _ = ((3 * m * n : ℕ) : ℝ) ^ d_max *
              Real.sqrt |(NumberField.discr K : ℝ)| *
              (∏ v ∈ S₀, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by ring
    exact (h1.trans_eq h2).trans (h3.trans h5)
  refine ⟨chg, hdep, hglob, fun S x' y' hx'S heval => ?_⟩
  have hy'_pow : y' ^ m = W'.P.eval x' := by
    rwa [W'.evalLHS_eq_pow_of_Q_eq_zero hdep.1 x' y'] at heval
  have hx'_kum := hkum K hdeg_K W'.P hW'P_sep W'.natDegree_P (1 : K) one_ne_zero S x' y' hx'S
    (by rw [← hy'_pow, one_mul])
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : 1 ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    dsimp only [D_K]; rw [← Int.cast_abs]; exact_mod_cast h1
  let N_S₀ : ℝ := ∏ v ∈ S₀, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hNS₀_ge1 : 1 ≤ N_S₀ := one_le_finset_prod_absNorm S₀
  let E_S : ℝ := Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16))
  have hES_ge1 : 1 ≤ E_S := one_le_exp_mul_subexpPsi_max hC1_pos.le S
  let M_target : ℝ :=
    D_K ^ (((3 * (n_mn : ℝ) - 1) / 2) + ε) *
      N_S₀ ^ (((n_mn - 1 : ℕ) : ℝ) + ε) * E_S
  have hM_target_ge1 : 1 ≤ M_target :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow hDK_ge1 (by
          have : (24 : ℝ) ≤ (n_mn : ℝ) := by exact_mod_cast hmn_ge24
          linarith))
        (Real.one_le_rpow hNS₀_ge1 (by positivity)))
      hES_ge1
  have hshaf_le_target :
      D_K ^ ((m_n : ℝ) + ε / 2) * N_S₀ ^ (((m_n - 1 : ℕ) : ℝ) + ε / 2) ≤ M_target := by
    have hexp_D : (m_n : ℝ) + ε / 2 ≤ ((3 * (n_mn : ℝ) - 1) / 2) + ε := by
      have h1 : (m_n : ℝ) ≤ (n_mn : ℝ) := by exact_mod_cast hmn_sub
      have h2 : (24 : ℝ) ≤ (n_mn : ℝ) := by exact_mod_cast hmn_ge24
      linarith
    have hexp_N : ((m_n - 1 : ℕ) : ℝ) + ε / 2 ≤ ((n_mn - 1 : ℕ) : ℝ) + ε := by
      have h1 : ((m_n - 1 : ℕ) : ℝ) ≤ ((n_mn - 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.sub_le_sub_right hmn_sub 1)
      linarith
    have hD := Real.rpow_le_rpow_of_exponent_le hDK_ge1 hexp_D
    have hN := Real.rpow_le_rpow_of_exponent_le hNS₀_ge1 hexp_N
    have hDN := mul_le_mul hD hN
      (Real.rpow_nonneg (zero_le_one.trans hNS₀_ge1) _)
      (Real.rpow_nonneg (zero_le_one.trans hDK_ge1) _)
    exact hDN.trans
      (le_mul_of_one_le_right
        (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hDK_ge1) _)
          (Real.rpow_nonneg (zero_le_one.trans hNS₀_ge1) _))
        hES_ge1)
  have hH_P :
      (∑ j ∈ Finset.range (n + 1), absoluteLogHeight (W'.P.coeff j)) ≤
        (N_deg * C_shaf) * M_target := by
    have hpt : ∀ j : ℕ, absoluteLogHeight (W'.P.coeff j) ≤ C_shaf * M_target := by
      intro j
      have hj := hcoeff_shaf j
      have hmul :
          C_shaf * D_K ^ ((m_n : ℝ) + ε / 2) * N_S₀ ^ (((m_n - 1 : ℕ) : ℝ) + ε / 2) ≤
            C_shaf * M_target := by
        calc
          C_shaf * D_K ^ ((m_n : ℝ) + ε / 2) * N_S₀ ^ (((m_n - 1 : ℕ) : ℝ) + ε / 2)
            = C_shaf * (D_K ^ ((m_n : ℝ) + ε / 2) * N_S₀ ^ (((m_n - 1 : ℕ) : ℝ) + ε / 2)) := by
                ring
          _ ≤ C_shaf * M_target := mul_le_mul_of_nonneg_left hshaf_le_target hCshaf_pos.le
      exact hj.trans hmul
    calc
      (∑ j ∈ Finset.range (n + 1), absoluteLogHeight (W'.P.coeff j))
        ≤ ∑ _j ∈ Finset.range (n + 1), (C_shaf * M_target) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = (N_deg * C_shaf) * M_target := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp only [N_deg]; ring
  have hkum_rad_target :
      D_K ^ ((n_mn : ℝ) + ε / 2) *
          (curveRadicalNorm W'.P (1 : K)) ^ exp_rad * E_S ≤
        K_fac * M_target := by
    have hrpow1 := Real.rpow_le_rpow (z := exp_rad)
      (zero_le_one.trans (one_le_curveRadicalNorm W'.P 1)) hrad_W' hexp_rad_pos.le
    have hpow_pos : 0 ≤ ((3 * m * n : ℕ) : ℝ) ^ d_max :=
      pow_nonneg (zero_le_one.trans h3mn_ge1) d_max
    have hsqrt_nn : 0 ≤ Real.sqrt D_K := Real.sqrt_nonneg D_K
    have hrpow_split :
        (((3 * m * n : ℕ) : ℝ) ^ d_max * Real.sqrt D_K * N_S₀) ^ exp_rad =
          K_fac * (Real.sqrt D_K) ^ exp_rad * N_S₀ ^ exp_rad := by
      rw [Real.mul_rpow (mul_nonneg hpow_pos hsqrt_nn) (zero_le_one.trans hNS₀_ge1),
        Real.mul_rpow hpow_pos hsqrt_nn]
    rw [hrpow_split] at hrpow1
    have hsqrt_rpow :
        (Real.sqrt D_K) ^ exp_rad = D_K ^ (exp_rad / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (zero_le_one.trans hDK_ge1)]
      congr 1; ring
    rw [hsqrt_rpow] at hrpow1
    have hsub_cast : ((n_mn - 1 : ℕ) : ℝ) = (n_mn : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hD_comb :
        D_K ^ ((n_mn : ℝ) + ε / 2) * D_K ^ (exp_rad / 2) ≤
          D_K ^ (((3 * (n_mn : ℝ) - 1) / 2) + ε) := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hDK_ge1)]
      refine Real.rpow_le_rpow_of_exponent_le hDK_ge1 ?_
      dsimp only [exp_rad]
      rw [hsub_cast]
      linarith
    have hN_le : N_S₀ ^ exp_rad ≤ N_S₀ ^ (((n_mn - 1 : ℕ) : ℝ) + ε) :=
      Real.rpow_le_rpow_of_exponent_le hNS₀_ge1 (by dsimp only [exp_rad]; linarith)
    calc
      D_K ^ ((n_mn : ℝ) + ε / 2) * (curveRadicalNorm W'.P (1 : K)) ^ exp_rad * E_S
        ≤ D_K ^ ((n_mn : ℝ) + ε / 2) * (K_fac * D_K ^ (exp_rad / 2) * N_S₀ ^ exp_rad) * E_S := by
          gcongr
      _ = K_fac * ((D_K ^ ((n_mn : ℝ) + ε / 2) * D_K ^ (exp_rad / 2)) * N_S₀ ^ exp_rad * E_S) := by
          ring
      _ ≤ K_fac * (D_K ^ (((3 * (n_mn : ℝ) - 1) / 2) + ε) *
            N_S₀ ^ (((n_mn - 1 : ℕ) : ℝ) + ε) * E_S) := by
          have hDN :
              (D_K ^ ((n_mn : ℝ) + ε / 2) * D_K ^ (exp_rad / 2)) * N_S₀ ^ exp_rad ≤
                D_K ^ (((3 * (n_mn : ℝ) - 1) / 2) + ε) * N_S₀ ^ (((n_mn - 1 : ℕ) : ℝ) + ε) :=
            mul_le_mul hD_comb hN_le
              (Real.rpow_nonneg (zero_le_one.trans hNS₀_ge1) _)
              (Real.rpow_nonneg (zero_le_one.trans hDK_ge1) _)
          have hDNE := mul_le_mul_of_nonneg_right hDN (zero_le_one.trans hES_ge1)
          exact mul_le_mul_of_nonneg_left hDNE hK_fac_pos.le
  have hx'_le : absoluteLogHeight x' ≤ C_x * M_target := by
    have h1 := mul_le_mul_of_nonneg_left hH_P hCkum_pos.le
    have h2 :
        C_kum * D_K ^ ((n_mn : ℝ) + ε / 2) *
            (curveRadicalNorm W'.P (1 : K)) ^ exp_rad * E_S ≤
          (C_kum * K_fac) * M_target := by
      have hm := mul_le_mul_of_nonneg_left hkum_rad_target hCkum_pos.le
      linarith
    dsimp only [C_x]
    linarith [hx'_kum]
  have hy'_le :
      absoluteLogHeight y' ≤
        (N_deg * Real.log 2 + N_deg * C_shaf + N_quad * C_x) * M_target := by
    have h1 := absoluteLogHeight_of_pow_eq_eval_le (m := m) (by omega) W'.natDegree_P.le hy'_pow
    have hconst_M : N_deg * Real.log 2 ≤ (N_deg * Real.log 2) * M_target :=
      le_mul_of_one_le_right (mul_nonneg (by dsimp only [N_deg]; positivity) hlog2_nn) hM_target_ge1
    have hQx : N_quad * absoluteLogHeight x' ≤ (N_quad * C_x) * M_target := by
      have hNq_nn : 0 ≤ N_quad := by dsimp only [N_quad]; positivity
      have hm := mul_le_mul_of_nonneg_left hx'_le hNq_nn
      linarith
    linarith [hH_P]
  have htarget_rw :
      C_0 * M_target =
        C_0 * |(NumberField.discr K : ℝ)| ^ (((3 * (n_mn : ℝ) - 1) / 2) + ε) *
          (∏ v ∈ S₀, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
            (((n_mn - 1 : ℕ) : ℝ) + ε) *
          Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by
    dsimp only [M_target, D_K, N_S₀, E_S]; ring
  rw [← htarget_rw]
  have hCx_le_C0 : C_x ≤ C_0 := by
    dsimp only [C_0]
    have h1 : 0 ≤ N_deg * Real.log 2 := mul_nonneg (by dsimp only [N_deg]; positivity) hlog2_nn
    have h2 : 0 ≤ N_deg * C_shaf := mul_nonneg (by dsimp only [N_deg]; positivity) hCshaf_pos.le
    have h3 : 0 ≤ N_quad * C_x := mul_nonneg (by dsimp only [N_quad]; positivity) hCx_pos.le
    linarith
  have hy_C_le_C0 : N_deg * Real.log 2 + N_deg * C_shaf + N_quad * C_x ≤ C_0 := by
    dsimp only [C_0]; linarith [hCx_pos]
  refine max_le ?_ ?_
  · exact hx'_le.trans (mul_le_mul_of_nonneg_right hCx_le_C0 (zero_le_one.trans hM_target_ge1))
  · exact hy'_le.trans (mul_le_mul_of_nonneg_right hy_C_le_C0 (zero_le_one.trans hM_target_ge1))

/-- **Moduli-Uniform Shafarevich–Siegel Height Bound for Nonspecial Picard Curves**
(`m = 3, n = 4`, genus `3`, `n_{3, 4} = 432`, `(3 * 432 - 1) / 2 = 1295 / 2`, `n_{3, 4} - 1 = 431`):
Every nonspecial Picard curve `W : CoprimeSuperellipticCurve K 3 4` (`[K : ℚ] ≤ d_max`) with good
reduction outside `S₀` admits an explicit variable change `chg` such that on the depressed
`𝓞_K`-integral Picard model `W' = chg • W`, every `S`-integral point `(x', y')` (`y'³ = W'.P.eval x'`)
satisfies
`max (h_K x') (h_K y') ≤ C_0 * |discr K|^{1295 / 2 + ε} * (∏_{v ∈ S₀} N(v))^{431 + ε} * exp(C_1 * subexpPsi (max (siegelLogConductor S) 16))`
uniformly across all Picard curves in the Shafarevich family. -/
theorem shafarevich_uniform_picard_siegel_bound
    (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C_0 C_1 : ℝ), 0 < C_0 ∧ 0 < C_1 ∧
      ∀ (K : Type u) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (S₀ : Finset (FinitePlace K)) (W : CoprimeSuperellipticCurve K 3 4),
          W.HasGoodReductionOutside S₀ →
          ∃ chg : CoprimeSuperellipticChange K 3 4,
            (chg • W).IsDepressed ∧
            (chg • W).IsGlobalIntegral ∧
            ∀ (S : Finset (FinitePlace K)) (x' y' : K),
              IsSIntegral S x' →
              (chg • W).evalLHS x' y' = (chg • W).P.eval x' →
              max (absoluteLogHeight x') (absoluteLogHeight y') ≤
                C_0 * |(NumberField.discr K : ℝ)| ^ (((1295 : ℝ) / 2) + ε) *
                  (∏ v ∈ S₀, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ((431 : ℝ) + ε) *
                  Real.exp (C_1 * subexpPsi (max (siegelLogConductor S) 16)) := by
  obtain ⟨C_0, C_1, hC0, hC1, hgen⟩ :=
    shafarevich_uniform_superelliptic_siegel_bound.{u} 3 4 (by decide) (by decide) (by decide)
      d_max hε
  refine ⟨C_0, C_1, hC0, hC1, fun K _ _ hdeg S₀ W hgood => ?_⟩
  obtain ⟨chg, hdep, hglob, hpts⟩ := hgen K hdeg S₀ W hgood
  refine ⟨chg, hdep, hglob, fun S x' y' hx' hev => ?_⟩
  have h1 := hpts S x' y' hx' hev
  have hexp1 : ((3 * (superellipticExponent 3 4 : ℝ) - 1) / 2) = (1295 : ℝ) / 2 := by
    unfold superellipticExponent; norm_num
  have hexp2 : (((superellipticExponent 3 4 - 1 : ℕ) : ℝ)) = 431 := by
    unfold superellipticExponent; norm_num
  rwa [hexp1, hexp2] at h1

/-- **Concrete Non-Vacuity Witness on the Genus-`3` Picard Curve `Y³ = X⁴ + 7` Over `ℚ`**:
Instantiates `K = ℚ`, `(m, n) = (3, 4)` (`superellipticGenus 3 4 = 3`), `f = X⁴ + 7`, and the
`ℤ`-integral point `(x, y) = (1, 2)` (`2³ = 1⁴ + 7`, `S = ∅`), witnessing both
`superelliptic_sIntegral_points_discriminant_only_bound` and `superelliptic_sIntegral_points_finiteness`. -/
theorem picard_discriminant_only_point_witness :
    let f : ℚ[X] := X ^ 4 + Polynomial.C (7 : ℚ)
    f.Monic ∧ f.Separable ∧ f.natDegree = 4 ∧
      IsSIntegral (∅ : Finset (FinitePlace ℚ)) (1 : ℚ) ∧
      (2 : ℚ) ^ 3 = f.eval (1 : ℚ) ∧
      { p : ℚ × ℚ | IsSIntegral (∅ : Finset (FinitePlace ℚ)) p.1 ∧ p.2 ^ 3 = f.eval p.1 }.Finite ∧
      ∃ (C_0 C_1 : ℝ) (τ_f : ℚ),
        0 < C_0 ∧ 0 < C_1 ∧
        IsSIntegral (∅ : Finset (FinitePlace ℚ)) τ_f ∧
        max (absoluteLogHeight ((1 : ℚ) - τ_f)) (absoluteLogHeight (2 : ℚ)) ≤
          C_0 * absoluteLogHeight f.discr +
            C_0 * |(NumberField.discr ℚ : ℝ)| ^ ((432 : ℝ) + (1 / 10 : ℝ)) *
              (monicDiscrRadicalNorm (∅ : Finset (FinitePlace ℚ)) f) ^ ((431 : ℝ) + (1 / 10 : ℝ)) *
              Real.exp (C_1 * subexpPsi
                (max (siegelLogConductor (∅ : Finset (FinitePlace ℚ))) 16)) := by
  intro f
  have hf_mon : f.Monic := (Polynomial.monic_X_pow 4).add_of_left (by
    rw [Polynomial.degree_C (by norm_num : (7 : ℚ) ≠ 0), Polynomial.degree_X_pow]; decide)
  have hf_sep : f.Separable := separable_X_pow_add_C (by decide) (by norm_num : (7 : ℚ) ≠ 0)
  have hf_deg : f.natDegree = 4 := by
    dsimp only [f]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 4
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; decide
  have hf_int : ∀ i : ℕ, IsSIntegral (∅ : Finset (FinitePlace ℚ)) (f.coeff i) := by
    intro i v _
    dsimp only [f]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    have hv_nat : ∀ k : ℕ, v (k : ℚ) ≤ 1 := fun k => by
      have hcoe : (k : ℚ) = algebraMap (𝓞 ℚ) ℚ (k : 𝓞 ℚ) := by norm_cast
      rw [hcoe, ← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one ℚ v.maximalIdeal (k : 𝓞 ℚ)
    split_ifs <;> try simp only [zero_add, add_zero]
    · exact (FinitePlace.add_le v 1 7).trans (max_le (map_one v).le (hv_nat 7))
    · exact (map_one v).le
    · exact hv_nat 7
    · rw [map_zero]; exact zero_le_one
  have hx1 : IsSIntegral (∅ : Finset (FinitePlace ℚ)) (1 : ℚ) := fun v _ => (map_one v).le
  have hev : (2 : ℚ) ^ 3 = f.eval (1 : ℚ) := by
    dsimp only [f]
    norm_num [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have hfin := superelliptic_sIntegral_points_finiteness.{0} ℚ 3 4 (by decide) (by decide)
    ∅ f hf_sep hf_deg
  obtain ⟨C_0, C_1, hC0, hC1, hthm⟩ :=
    superelliptic_sIntegral_points_discriminant_only_bound.{0} 1 3 4 (by decide) (by decide)
      (ε := (1 / 10 : ℝ)) (by norm_num)
  obtain ⟨τ_f, hτ_int, _, hpts⟩ :=
    hthm ℚ (Module.finrank_self ℚ).le ∅ f hf_mon hf_sep hf_deg hf_int
  have hbound := hpts ∅ (Finset.Subset.refl _) (1 : ℚ) (2 : ℚ) hx1 hev
  have hexp1 : (superellipticExponent 3 4 : ℝ) = 432 := by unfold superellipticExponent; norm_num
  have hexp2 : ((superellipticExponent 3 4 - 1 : ℕ) : ℝ) = 431 := by
    unfold superellipticExponent; norm_num
  rw [hexp1, hexp2] at hbound
  exact ⟨hf_mon, hf_sep, hf_deg, hx1, hev, hfin, C_0, C_1, τ_f, hC0, hC1, hτ_int, hbound⟩

end TruthMines.PicardAndSuperellipticEffectiveShafarevich
