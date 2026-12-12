import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Valuation-Ring Logarithmic Pluriform Lattice on $\mathbb{P}^1_F \setminus \{0, 1, \infty\}$

In `SharpMordellConjecture.lean` (lines 407–415), `LangSilvermanConjecture.lean`, and
`BombieriLangHeights.lean`, Alpöge avoids integral scheme models when defining integral logarithmic
$m$-pluriforms on a pointed curve. Instead, he imposes an *all-valuation-ring* test over the
function field $K / k$:

```
def power (ω : Ω[K⁄k]) : ⨂[K]^m Ω[K⁄k] := tprod K fun _ => ω
def IsLogarithmic (ω : ⨂[K]^m Ω[K⁄k]) (v : AbsoluteValue k ℝ) : Prop :=
  ∀ W : ValuationSubring K,
    (∀ a, algebraMap k K a ∈ W ↔ v a ≤ 1) →
    ∃ c ∈ W, ∃ u : K, ω = c • power k m (u⁻¹ • D k K u)
```

This module characterizes Alpöge's all-valuation-ring logarithmic lattice on the rational function
field $K = \mathrm{RatFunc}\, F$ of $\mathbb{P}^1_F$:
1. **Universal valuation-ring dichotomy (`inv_mem_or_sub_one_inv_mem`)**: in *every* field $K$ and
   *every* valuation subring $W \subset K$, every element $x \in K$ satisfies
   $x^{-1} \in W \lor (x - 1)^{-1} \in W$.
2. **All-valuation-ring integrality of monomial logarithmic pluriforms
   (`monomialPluriform_isLogarithmic_allValuationSubrings`)**: every monomial $m$-form
   $\omega_{k_0, k_1} = z^{-k_0}(z - 1)^{-k_1} (dz)^{\otimes m}$ on $\mathrm{RatFunc}\, F$ with
   $k_0 \le m$, $k_1 \le m$, and $m \le k_0 + k_1$ admits an explicit representation
   $c \cdot (u^{-1} du)^{\otimes m}$ with $c \in W$ inside *every* valuation subring
   $W \subset \mathrm{RatFunc}\, F$ (choosing $u = z$ when $(z - 1)^{-1} \in W$ and $u = z - 1$
   when $z^{-1} \in W$).
3. **Gauss valuation subring $W_{\mathrm{Gauss}}(v)$ and Kähler contraction converse
   (`isLogarithmicPluriform_imp_gaussRatFunc_le_one`)**: for every nonarchimedean absolute value
   $v$ on $F$, extending the $v$-adic Gauss norm to $\mathrm{RatFunc}\, F$ yields a valuation
   subring $W_{\mathrm{Gauss}}(v)$ extending $\{a \in F : v(a) \le 1\}$ on which every logarithmic
   derivative $u^{-1} (du/dX)$ has Gauss norm $\le 1$. Contracting $\Omega[\mathrm{RatFunc}\, F / F]^{\otimes m}$
   against $\frac{d}{dX}$ proves that every $v$-logarithmic $m$-form $s \cdot (dX)^{\otimes m}$ has
   Gauss norm $\le 1$, giving an upper bound $v(a) \le (\|s_0\|_{\mathrm{Gauss}, v})^{-1}$ on any
   global $F$-line $F \cdot s_0$.
4. **Three-corner simplex identity (`threeCornerLogMax_eq`)**: for every $m \ge 3$, the maximum of
   the three integrable corner forms $(m - 1, m - 1)$, $(2, m - 1)$, and $(m - 1, 2)$ equals
   $(m - 3) \max(0, u_0, u_1) - (m - 1)(u_0 + u_1)$.
-/

set_option autoImplicit false

namespace TruthMines.LogarithmicPluriformShtukaBarriers

open scoped Polynomial nonZeroDivisors TensorProduct
open BigOperators Polynomial

/-! ## 1. Verbatim Alpöge pluriform power and all-valuation-ring `IsLogarithmic` predicate -/

/-- Alpöge's $m$-fold symmetric tensor power `power k m ω = tprod K (fun _ => ω)` in
`⨂[K]^m Ω[K⁄k]` (`SharpMordellConjecture.lean` line 407). -/
noncomputable def pluriformPower (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]
    (m : ℕ) (ω : Ω[K⁄k]) : ⨂[K] (_ : Fin m), Ω[K⁄k] :=
  PiTensorProduct.tprod K fun _ => ω

/-- Multilinearity of `pluriformPower`: scaling `ω` by `a ∈ K` scales `pluriformPower k m ω` by
`a ^ m`. -/
theorem pluriformPower_smul (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]
    (m : ℕ) (a : K) (ω : Ω[K⁄k]) :
    pluriformPower k m (a • ω) = (a ^ m) • pluriformPower k m ω := by
  unfold pluriformPower
  have h := (PiTensorProduct.tprod K (s := fun (_ : Fin m) => Ω[K⁄k])).map_smul_univ
    (fun _ => a) (fun _ => ω)
  simpa [Finset.prod_const, Finset.card_fin] using h

/-- Alpöge's model-free all-valuation-ring logarithmic integrality predicate `IsLogarithmic`
(`SharpMordellConjecture.lean` line 413). -/
def IsLogarithmicPluriform {k K : Type*} [Field k] [Field K] [Algebra k K] {m : ℕ}
    (ω : ⨂[K] (_ : Fin m), Ω[K⁄k]) (v : AbsoluteValue k ℝ) : Prop :=
  ∀ W : ValuationSubring K,
    (∀ a : k, algebraMap k K a ∈ W ↔ v a ≤ 1) →
    ∃ c ∈ W, ∃ u : K, ω = c • pluriformPower k m (u⁻¹ • KaehlerDifferential.D k K u)

/-! ## 2. Universal valuation-ring dichotomy and all-valuation-ring monomial family -/

/-- **Universal valuation-ring dichotomy**: in every field $K$ and every valuation subring
$W \subset K$, every $x \in K$ satisfies $x^{-1} \in W \lor (x - 1)^{-1} \in W$. -/
theorem inv_mem_or_sub_one_inv_mem {K : Type*} [Field K] (W : ValuationSubring K) (x : K) :
    x⁻¹ ∈ W ∨ (x - 1)⁻¹ ∈ W := by
  by_cases hx0 : x = 0
  · subst hx0
    left
    simp
  · by_cases hx1 : x - 1 = 0
    · right
      rw [hx1, inv_zero]
      exact W.zero_mem
    · rcases W.mem_or_inv_mem (x * (x - 1)⁻¹) with h | h
      · right
        have hsub : x * (x - 1)⁻¹ - 1 = (x - 1)⁻¹ := by
          field_simp [hx1]
          ring
        rw [← hsub]
        exact W.sub_mem h W.one_mem
      · left
        have hsub : 1 - (x * (x - 1)⁻¹)⁻¹ = x⁻¹ := by
          field_simp [hx0, hx1]
          ring
        rw [← hsub]
        exact W.sub_mem W.one_mem h

theorem ratFunc_X_ne_zero (F : Type*) [Field F] : (RatFunc.X : RatFunc F) ≠ 0 := by
  intro h
  have hnum := congrArg RatFunc.num h
  simp [RatFunc.num_X, Polynomial.X_ne_zero] at hnum

theorem ratFunc_X_sub_one_ne_zero (F : Type*) [Field F] : (RatFunc.X : RatFunc F) - 1 ≠ 0 := by
  intro h
  have h1 : (RatFunc.X : RatFunc F) = 1 := sub_eq_zero.mp h
  have hnum := congrArg (fun p : F[X] => p.coeff 1) (congrArg RatFunc.num h1)
  simp [RatFunc.num_X, Polynomial.coeff_one] at hnum

/-- Rational coefficient `z^(-k₀) * (z - 1)^(-k₁)` of the monomial $m$-pluriform on
$\mathbb{P}^1_F \setminus \{0, 1, \infty\}$. -/
noncomputable def monomialSection (F : Type*) [Field F] (k₀ k₁ : ℕ) : RatFunc F :=
  ((RatFunc.X : RatFunc F) ^ k₀)⁻¹ * (((RatFunc.X : RatFunc F) - 1) ^ k₁)⁻¹

/-- Monomial $m$-pluriform `z^(-k₀) * (z - 1)^(-k₁) • (Dz)^⊗m` in `⨂[RatFunc F]^m Ω[RatFunc F⁄F]`. -/
noncomputable def monomialPluriform (F : Type*) [Field F] (m k₀ k₁ : ℕ) :
    ⨂[RatFunc F] (_ : Fin m), Ω[RatFunc F⁄F] :=
  monomialSection F k₀ k₁ • pluriformPower F m (KaehlerDifferential.D F (RatFunc F) RatFunc.X)

/-- **All-valuation-ring integrality of monomial logarithmic pluriforms**:
whenever `k₀ ≤ m`, `k₁ ≤ m`, and `m ≤ k₀ + k₁`, `monomialPluriform F m k₀ k₁` is of the form
`c • (u⁻¹ Du)^⊗m` with `c ∈ W` inside *every* valuation subring `W` of `RatFunc F`. -/
theorem monomialPluriform_isLogarithmic_allValuationSubrings
    (F : Type*) [Field F] {m k₀ k₁ : ℕ}
    (hk₀ : k₀ ≤ m) (hk₁ : k₁ ≤ m) (hm : m ≤ k₀ + k₁)
    (W : ValuationSubring (RatFunc F)) :
    ∃ c ∈ W, ∃ u : RatFunc F,
      monomialPluriform F m k₀ k₁ =
        c • pluriformPower F m (u⁻¹ • KaehlerDifferential.D F (RatFunc F) u) := by
  let z : RatFunc F := RatFunc.X
  have hz0 : z ≠ 0 := ratFunc_X_ne_zero F
  have hz1 : z - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero F
  rcases inv_mem_or_sub_one_inv_mem W z with hz0_inv | hz1_inv
  · let c : RatFunc F := (1 - z⁻¹) ^ (m - k₁) * (z⁻¹) ^ (k₀ + k₁ - m)
    have hcW : c ∈ W :=
      mul_mem (pow_mem (sub_mem W.one_mem hz0_inv) _) (pow_mem hz0_inv _)
    refine ⟨c, hcW, z - 1, ?_⟩
    unfold monomialPluriform monomialSection
    have hDz : KaehlerDifferential.D F (RatFunc F) (z - 1) =
        KaehlerDifferential.D F (RatFunc F) z := by
      rw [map_sub, Derivation.map_one_eq_zero, sub_zero]
    rw [hDz, pluriformPower_smul, smul_smul, inv_pow]
    congr 1
    have h1z : 1 - z⁻¹ = (z - 1) * z⁻¹ := by
      rw [sub_mul, one_mul, mul_inv_cancel₀ hz0]
    have hpow1 : (z - 1) ^ (m - k₁) * ((z - 1) ^ m)⁻¹ = ((z - 1) ^ k₁)⁻¹ := by
      have hsplit : (z - 1) ^ m = (z - 1) ^ (m - k₁) * (z - 1) ^ k₁ := by
        rw [← pow_add, Nat.sub_add_cancel hk₁]
      rw [hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz1), one_mul]
    have hpowz : (z⁻¹) ^ (m - k₁) * (z⁻¹) ^ (k₀ + k₁ - m) = (z ^ k₀)⁻¹ := by
      have hexp : m - k₁ + (k₀ + k₁ - m) = k₀ := by omega
      rw [← pow_add, hexp, inv_pow]
    calc
      (z ^ k₀)⁻¹ * ((z - 1) ^ k₁)⁻¹
          = ((z⁻¹) ^ (m - k₁) * (z⁻¹) ^ (k₀ + k₁ - m)) *
              ((z - 1) ^ (m - k₁) * ((z - 1) ^ m)⁻¹) := by
            rw [hpowz, hpow1]
      _ = ((z - 1) * z⁻¹) ^ (m - k₁) * (z⁻¹) ^ (k₀ + k₁ - m) * ((z - 1) ^ m)⁻¹ := by
            rw [mul_pow]
            ring
      _ = c * ((z - 1) ^ m)⁻¹ := by
            dsimp [c]
            rw [h1z]
  · let c : RatFunc F := (1 + (z - 1)⁻¹) ^ (m - k₀) * ((z - 1)⁻¹) ^ (k₀ + k₁ - m)
    have hcW : c ∈ W :=
      mul_mem (pow_mem (add_mem W.one_mem hz1_inv) _) (pow_mem hz1_inv _)
    refine ⟨c, hcW, z, ?_⟩
    unfold monomialPluriform monomialSection
    rw [pluriformPower_smul, smul_smul, inv_pow]
    congr 1
    have h1z : 1 + (z - 1)⁻¹ = z * (z - 1)⁻¹ := by
      calc
        1 + (z - 1)⁻¹ = (z - 1) * (z - 1)⁻¹ + 1 * (z - 1)⁻¹ := by
          rw [mul_inv_cancel₀ hz1, one_mul]
        _ = z * (z - 1)⁻¹ := by
          rw [← add_mul, sub_add_cancel]
    have hpowz : z ^ (m - k₀) * (z ^ m)⁻¹ = (z ^ k₀)⁻¹ := by
      have hsplit : z ^ m = z ^ (m - k₀) * z ^ k₀ := by
        rw [← pow_add, Nat.sub_add_cancel hk₀]
      rw [hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz0), one_mul]
    have hpow1 : ((z - 1)⁻¹) ^ (m - k₀) * ((z - 1)⁻¹) ^ (k₀ + k₁ - m) = ((z - 1) ^ k₁)⁻¹ := by
      have hexp : m - k₀ + (k₀ + k₁ - m) = k₁ := by omega
      rw [← pow_add, hexp, inv_pow]
    calc
      (z ^ k₀)⁻¹ * ((z - 1) ^ k₁)⁻¹
          = (z ^ (m - k₀) * (z ^ m)⁻¹) *
              (((z - 1)⁻¹) ^ (m - k₀) * ((z - 1)⁻¹) ^ (k₀ + k₁ - m)) := by
            rw [hpowz, hpow1]
      _ = (z * (z - 1)⁻¹) ^ (m - k₀) * ((z - 1)⁻¹) ^ (k₀ + k₁ - m) * (z ^ m)⁻¹ := by
            rw [mul_pow]
            ring
      _ = c * (z ^ m)⁻¹ := by
            dsimp [c]
            rw [h1z]

/-- Immediate specialization to Alpöge's `IsLogarithmicPluriform` at any absolute value `v`. -/
theorem monomialPluriform_isLogarithmicPluriform
    (F : Type*) [Field F] {m k₀ k₁ : ℕ}
    (hk₀ : k₀ ≤ m) (hk₁ : k₁ ≤ m) (hm : m ≤ k₀ + k₁)
    (v : AbsoluteValue F ℝ) :
    IsLogarithmicPluriform (monomialPluriform F m k₀ k₁) v :=
  fun W _ => monomialPluriform_isLogarithmic_allValuationSubrings F hk₀ hk₁ hm W

/-! ## 3. Gauss valuation subring $W_{\mathrm{Gauss}}(v)$ and Kähler contraction converse -/

section GaussConverse

variable {F : Type*} [Field F]

/-- Multiplicative `MonoidWithZeroHom` wrapping the $v$-adic polynomial Gauss norm at radius $1$. -/
noncomputable def polyGaussHom (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v) :
    F[X] →*₀ ℝ where
  toFun p := p.gaussNorm v 1
  map_zero' := Polynomial.gaussNorm_zero v 1
  map_one' := by
    have h : (Polynomial.C (1 : F)).gaussNorm v 1 = v 1 := Polynomial.gaussNorm_C v 1 1
    simpa using h
  map_mul' := Polynomial.gaussNorm_mul hna zero_lt_one

private theorem poly_gaussNorm_pos (v : AbsoluteValue F ℝ) {p : F[X]} (hp : p ≠ 0) :
    0 < p.gaussNorm v 1 := by
  have hlc : 0 < v (p.coeff p.natDegree) :=
    v.pos (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hle : v (p.coeff p.natDegree) ≤ p.gaussNorm v 1 := by
    simpa using p.le_gaussNorm v zero_le_one p.natDegree
  exact lt_of_lt_of_le hlc hle

private theorem polyGaussHom_mem_nonZeroDivisors (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v) :
    F[X]⁰ ≤ ℝ⁰.comap (polyGaussHom v hna) := by
  intro p hp
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  exact ne_of_gt (poly_gaussNorm_pos v (mem_nonZeroDivisors_iff_ne_zero.mp hp))

/-- Extension of the $v$-adic Gauss norm from `F[X]` to `RatFunc F`. -/
noncomputable def gaussRatFunc (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v) :
    RatFunc F →*₀ ℝ :=
  RatFunc.liftMonoidWithZeroHom (polyGaussHom v hna) (polyGaussHom_mem_nonZeroDivisors v hna)

theorem gaussRatFunc_div (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v) (p q : F[X]) :
    gaussRatFunc v hna (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q) =
      p.gaussNorm v 1 / q.gaussNorm v 1 :=
  RatFunc.liftMonoidWithZeroHom_apply_div (polyGaussHom v hna)
    (polyGaussHom_mem_nonZeroDivisors v hna) p q

@[simp]
theorem gaussRatFunc_algebraMap (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v) (p : F[X]) :
    gaussRatFunc v hna (algebraMap F[X] (RatFunc F) p) = p.gaussNorm v 1 := by
  have h := gaussRatFunc_div v hna p 1
  have h1 : (1 : F[X]).gaussNorm v 1 = 1 := (polyGaussHom v hna).map_one
  simpa [h1] using h

@[simp]
theorem gaussRatFunc_C (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v) (a : F) :
    gaussRatFunc v hna (algebraMap F (RatFunc F) a) = v a := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, gaussRatFunc_algebraMap,
    Polynomial.gaussNorm_C]

@[simp]
theorem gaussRatFunc_X (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v) :
    gaussRatFunc v hna (RatFunc.X : RatFunc F) = 1 := by
  rw [← RatFunc.algebraMap_X, gaussRatFunc_algebraMap]
  have hX : (Polynomial.X : F[X]) = Polynomial.monomial 1 (1 : F) := by
    simp [Polynomial.monomial_one_one_eq_X]
  rw [hX, Polynomial.gaussNorm_monomial, v.map_one, one_pow, mul_one]

theorem gaussRatFunc_nonneg (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v) (f : RatFunc F) :
    0 ≤ gaussRatFunc v hna f := by
  rw [← RatFunc.num_div_denom f, gaussRatFunc_div]
  exact div_nonneg (f.num.gaussNorm_nonneg v zero_le_one) (f.denom.gaussNorm_nonneg v zero_le_one)

theorem gaussRatFunc_eq_zero_iff (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v) (f : RatFunc F) :
    gaussRatFunc v hna f = 0 ↔ f = 0 := by
  constructor
  · intro h
    by_contra hf
    have hinv : gaussRatFunc v hna f * gaussRatFunc v hna f⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hf, map_one]
    rw [h, zero_mul] at hinv
    exact zero_ne_one hinv
  · rintro rfl
    exact map_zero _

theorem gaussRatFunc_neg (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v) (f : RatFunc F) :
    gaussRatFunc v hna (-f) = gaussRatFunc v hna f := by
  have hneg : (-f : RatFunc F) = algebraMap F (RatFunc F) (-1 : F) * f := by simp
  rw [hneg, map_mul, gaussRatFunc_C, v.map_neg, v.map_one, one_mul]

theorem gaussRatFunc_add_le (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v)
    (f g : RatFunc F) :
    gaussRatFunc v hna (f + g) ≤ max (gaussRatFunc v hna f) (gaussRatFunc v hna g) := by
  have hqd_f : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hqd_g : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hmap_f : algebraMap F[X] (RatFunc F) f.denom ≠ 0 :=
    fun h => hqd_f ((RatFunc.algebraMap_injective F) (by simpa using h))
  have hmap_g : algebraMap F[X] (RatFunc F) g.denom ≠ 0 :=
    fun h => hqd_g ((RatFunc.algebraMap_injective F) (by simpa using h))
  have hsum : f + g =
      algebraMap F[X] (RatFunc F) (f.num * g.denom + f.denom * g.num) /
        algebraMap F[X] (RatFunc F) (f.denom * g.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [div_add_div _ _ hmap_f hmap_g]
    simp [map_add, map_mul]
  have hgf_pos : 0 < f.denom.gaussNorm v 1 := poly_gaussNorm_pos v hqd_f
  have hgg_pos : 0 < g.denom.gaussNorm v 1 := poly_gaussNorm_pos v hqd_g
  have hultra := Polynomial.isNonarchimedean_gaussNorm v hna zero_le_one
    (f.num * g.denom) (f.denom * g.num)
  rw [Polynomial.gaussNorm_mul hna zero_lt_one,
    Polynomial.gaussNorm_mul hna zero_lt_one] at hultra
  rw [hsum, gaussRatFunc_div, Polynomial.gaussNorm_mul hna zero_lt_one]
  calc
    (f.num * g.denom + f.denom * g.num).gaussNorm v 1 /
        (f.denom.gaussNorm v 1 * g.denom.gaussNorm v 1)
        ≤ max (f.num.gaussNorm v 1 * g.denom.gaussNorm v 1)
            (f.denom.gaussNorm v 1 * g.num.gaussNorm v 1) /
          (f.denom.gaussNorm v 1 * g.denom.gaussNorm v 1) :=
          div_le_div_of_nonneg_right hultra (le_of_lt (mul_pos hgf_pos hgg_pos))
    _ = max (f.num.gaussNorm v 1 * g.denom.gaussNorm v 1 /
            (f.denom.gaussNorm v 1 * g.denom.gaussNorm v 1))
          (f.denom.gaussNorm v 1 * g.num.gaussNorm v 1 /
            (f.denom.gaussNorm v 1 * g.denom.gaussNorm v 1)) := by
          rw [max_div_div_right (le_of_lt (mul_pos hgf_pos hgg_pos))]
    _ = max (gaussRatFunc v hna f) (gaussRatFunc v hna g) := by
          have h1 : f.num.gaussNorm v 1 * g.denom.gaussNorm v 1 /
              (f.denom.gaussNorm v 1 * g.denom.gaussNorm v 1) = gaussRatFunc v hna f := by
            conv_rhs => rw [← RatFunc.num_div_denom f, gaussRatFunc_div]
            field_simp [ne_of_gt hgf_pos, ne_of_gt hgg_pos]
          have h2 : f.denom.gaussNorm v 1 * g.num.gaussNorm v 1 /
              (f.denom.gaussNorm v 1 * g.denom.gaussNorm v 1) = gaussRatFunc v hna g := by
            conv_rhs => rw [← RatFunc.num_div_denom g, gaussRatFunc_div]
            field_simp [ne_of_gt hgf_pos, ne_of_gt hgg_pos]
          rw [h1, h2]

/-- The $v$-adic Gauss valuation subring $W_{\mathrm{Gauss}}(v) = \{f \in F(X) : \|f\|_{\mathrm{Gauss}, v} \le 1\}$. -/
noncomputable def gaussValuationSubring (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v) :
    ValuationSubring (RatFunc F) where
  carrier := {f : RatFunc F | gaussRatFunc v hna f ≤ 1}
  mul_mem' {f g} hf hg := by
    change gaussRatFunc v hna f ≤ 1 at hf
    change gaussRatFunc v hna g ≤ 1 at hg
    change gaussRatFunc v hna (f * g) ≤ 1
    rw [map_mul]
    have hg0 : 0 ≤ gaussRatFunc v hna g := gaussRatFunc_nonneg v hna g
    nlinarith
  one_mem' := by
    change gaussRatFunc v hna 1 ≤ 1
    rw [map_one]
  add_mem' {f g} hf hg :=
    (gaussRatFunc_add_le v hna f g).trans (max_le hf hg)
  zero_mem' := by
    change gaussRatFunc v hna 0 ≤ 1
    rw [map_zero]
    exact zero_le_one
  neg_mem' {f} hf := by
    change gaussRatFunc v hna (-f) ≤ 1
    rwa [gaussRatFunc_neg]
  mem_or_inv_mem' f := by
    by_cases hf : gaussRatFunc v hna f ≤ 1
    · exact Or.inl hf
    · right
      have hgt : 1 < gaussRatFunc v hna f := lt_of_not_ge hf
      change gaussRatFunc v hna f⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt hgt)

/-- $W_{\mathrm{Gauss}}(v)$ satisfies Alpöge's exact base-field compatibility condition
`∀ a : F, algebraMap F (RatFunc F) a ∈ W ↔ v a ≤ 1`. -/
theorem algebraMap_mem_gaussValuationSubring_iff
    (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v) (a : F) :
    algebraMap F (RatFunc F) a ∈ gaussValuationSubring v hna ↔ v a ≤ 1 := by
  change gaussRatFunc v hna (algebraMap F (RatFunc F) a) ≤ 1 ↔ v a ≤ 1
  rw [gaussRatFunc_C]

/-! ### Rational-function derivation `d/dX` and contraction of $\Omega[F(X)/F]^{\otimes m}$ -/

private noncomputable def ratFuncDerivFun (f : RatFunc F) : RatFunc F :=
  algebraMap F[X] (RatFunc F) (f.num.derivative * f.denom - f.num * f.denom.derivative) /
    algebraMap F[X] (RatFunc F) (f.denom ^ 2)

private theorem ratFuncDerivFun_div (p q : F[X]) (hq : q ≠ 0) :
    ratFuncDerivFun (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q) =
      algebraMap F[X] (RatFunc F) (p.derivative * q - p * q.derivative) /
        algebraMap F[X] (RatFunc F) (q ^ 2) := by
  let f : RatFunc F := algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q
  have hfd : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hmap_fd : algebraMap F[X] (RatFunc F) f.denom ≠ 0 :=
    fun h => hfd ((RatFunc.algebraMap_injective F) (by simpa using h))
  have hmap_q : algebraMap F[X] (RatFunc F) q ≠ 0 :=
    fun h => hq ((RatFunc.algebraMap_injective F) (by simpa using h))
  have hmap_fd2 : algebraMap F[X] (RatFunc F) (f.denom ^ 2) ≠ 0 :=
    fun h => pow_ne_zero 2 hfd ((RatFunc.algebraMap_injective F) (by simpa using h))
  have hmap_q2 : algebraMap F[X] (RatFunc F) (q ^ 2) ≠ 0 :=
    fun h => pow_ne_zero 2 hq ((RatFunc.algebraMap_injective F) (by simpa using h))
  have heq_frac : algebraMap F[X] (RatFunc F) f.num / algebraMap F[X] (RatFunc F) f.denom =
      algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q :=
    RatFunc.num_div_denom f
  have hcross_map : algebraMap F[X] (RatFunc F) (f.num * q) =
      algebraMap F[X] (RatFunc F) (p * f.denom) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hmap_fd hmap_q).mp heq_frac
  have hcross : f.num * q = p * f.denom := RatFunc.algebraMap_injective F hcross_map
  have hderiv : f.num.derivative * q + f.num * q.derivative =
      p.derivative * f.denom + p * f.denom.derivative := by
    have := congrArg Polynomial.derivative hcross
    simpa [Polynomial.derivative_mul] using this
  have hpoly : (f.num.derivative * f.denom - f.num * f.denom.derivative) * q ^ 2 =
      (p.derivative * q - p * q.derivative) * f.denom ^ 2 := by
    have hdiff :
        (f.num.derivative * f.denom - f.num * f.denom.derivative) * q ^ 2 -
          (p.derivative * q - p * q.derivative) * f.denom ^ 2 =
        ((f.num.derivative * q + f.num * q.derivative) -
            (p.derivative * f.denom + p * f.denom.derivative)) * (f.denom * q) -
          (f.num * q - p * f.denom) * (f.denom.derivative * q + f.denom * q.derivative) := by
      ring
    have hzero : (f.num.derivative * f.denom - f.num * f.denom.derivative) * q ^ 2 -
        (p.derivative * q - p * q.derivative) * f.denom ^ 2 = 0 := by
      rw [hdiff, hderiv, hcross]
      ring
    exact sub_eq_zero.mp hzero
  change ratFuncDerivFun f = _
  unfold ratFuncDerivFun
  rw [div_eq_div_iff hmap_fd2 hmap_q2, ← map_mul, ← map_mul, hpoly]

variable (F) in
/-- Standard `F`-derivation `d/dX` on `RatFunc F`. -/
noncomputable def ratFuncDeriv : Derivation F (RatFunc F) (RatFunc F) where
  toFun := ratFuncDerivFun
  map_add' x y := by
    have hqx : x.denom ≠ 0 := RatFunc.denom_ne_zero x
    have hqy : y.denom ≠ 0 := RatFunc.denom_ne_zero y
    have hmx : algebraMap F[X] (RatFunc F) x.denom ≠ 0 :=
      fun h => hqx ((RatFunc.algebraMap_injective F) (by simpa using h))
    have hmy : algebraMap F[X] (RatFunc F) y.denom ≠ 0 :=
      fun h => hqy ((RatFunc.algebraMap_injective F) (by simpa using h))
    have hmx2 : algebraMap F[X] (RatFunc F) (x.denom ^ 2) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero 2 hmx
    have hmy2 : algebraMap F[X] (RatFunc F) (y.denom ^ 2) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero 2 hmy
    have hsum : x + y =
        algebraMap F[X] (RatFunc F) (x.num * y.denom + x.denom * y.num) /
          algebraMap F[X] (RatFunc F) (x.denom * y.denom) := by
      conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
      rw [div_add_div _ _ hmx hmy]
      simp [map_add, map_mul]
    rw [hsum, ratFuncDerivFun_div _ _ (mul_ne_zero hqx hqy)]
    unfold ratFuncDerivFun
    rw [div_add_div _ _ hmx2 hmy2,
      div_eq_div_iff (by rw [map_pow, map_mul]; exact pow_ne_zero 2 (mul_ne_zero hmx hmy))
        (mul_ne_zero hmx2 hmy2)]
    simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul, map_pow]
    ring
  map_smul' c x := by
    have hqx : x.denom ≠ 0 := RatFunc.denom_ne_zero x
    have hsmul : c • x =
        algebraMap F[X] (RatFunc F) (c • x.num) / algebraMap F[X] (RatFunc F) x.denom := by
      conv_lhs => rw [← RatFunc.num_div_denom x]
      rw [RatFunc.div_smul]
    simp only [RingHom.id_apply]
    rw [hsmul, ratFuncDerivFun_div _ _ hqx]
    unfold ratFuncDerivFun
    have hderiv_smul : (c • x.num).derivative = c • x.num.derivative :=
      Polynomial.derivative_smul c x.num
    rw [hderiv_smul]
    have hlin : (c • x.num.derivative) * x.denom - (c • x.num) * x.denom.derivative =
        c • (x.num.derivative * x.denom - x.num * x.denom.derivative) := by
      rw [smul_mul_assoc, smul_mul_assoc, smul_sub]
    rw [hlin, RatFunc.div_smul]
  map_one_eq_zero' := by
    change ratFuncDerivFun (1 : RatFunc F) = 0
    have h1 : (1 : RatFunc F) = algebraMap F[X] (RatFunc F) 1 / algebraMap F[X] (RatFunc F) 1 := by
      simp
    rw [h1, ratFuncDerivFun_div 1 1 one_ne_zero]
    simp
  leibniz' x y := by
    change ratFuncDerivFun (x * y) = x • ratFuncDerivFun y + y • ratFuncDerivFun x
    have hqx : x.denom ≠ 0 := RatFunc.denom_ne_zero x
    have hqy : y.denom ≠ 0 := RatFunc.denom_ne_zero y
    have hmx : algebraMap F[X] (RatFunc F) x.denom ≠ 0 :=
      fun h => hqx ((RatFunc.algebraMap_injective F) (by simpa using h))
    have hmy : algebraMap F[X] (RatFunc F) y.denom ≠ 0 :=
      fun h => hqy ((RatFunc.algebraMap_injective F) (by simpa using h))
    have hmul : x * y =
        algebraMap F[X] (RatFunc F) (x.num * y.num) /
          algebraMap F[X] (RatFunc F) (x.denom * y.denom) := by
      conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
      rw [div_mul_div_comm, ← map_mul, ← map_mul]
    simp only [smul_eq_mul]
    rw [hmul, ratFuncDerivFun_div _ _ (mul_ne_zero hqx hqy)]
    have hx_eq : x = algebraMap F[X] (RatFunc F) x.num / algebraMap F[X] (RatFunc F) x.denom :=
      (RatFunc.num_div_denom x).symm
    have hy_eq : y = algebraMap F[X] (RatFunc F) y.num / algebraMap F[X] (RatFunc F) y.denom :=
      (RatFunc.num_div_denom y).symm
    have hrhs : x * ratFuncDerivFun y + y * ratFuncDerivFun x =
        (algebraMap F[X] (RatFunc F) x.num / algebraMap F[X] (RatFunc F) x.denom) * ratFuncDerivFun y +
        (algebraMap F[X] (RatFunc F) y.num / algebraMap F[X] (RatFunc F) y.denom) * ratFuncDerivFun x := by
      congr 1
      · rw [← hx_eq]
      · rw [← hy_eq]
    rw [hrhs]
    unfold ratFuncDerivFun
    simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul, map_pow]
    field_simp [hmx, hmy]
    ring

@[simp]
theorem ratFuncDeriv_X : ratFuncDeriv F (RatFunc.X : RatFunc F) = 1 := by
  change ratFuncDerivFun (RatFunc.X : RatFunc F) = 1
  have hX : (RatFunc.X : RatFunc F) =
      algebraMap F[X] (RatFunc F) Polynomial.X / algebraMap F[X] (RatFunc F) 1 := by
    simp
  rw [hX, ratFuncDerivFun_div Polynomial.X 1 one_ne_zero]
  simp

/-- Nonarchimedean Gauss norm of `p.derivative` never exceeds that of `p`. -/
theorem poly_gaussNorm_derivative_le (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v)
    (p : F[X]) :
    p.derivative.gaussNorm v 1 ≤ p.gaussNorm v 1 := by
  obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm v 1 p.derivative
  rw [hi, one_pow, mul_one, Polynomial.coeff_derivative, ← Nat.cast_add_one, v.map_mul]
  have hnat : v ((i + 1 : ℕ) : F) ≤ 1 :=
    hna.apply_natCast_le_one (by simp) v.map_one
  calc
    v (p.coeff (i + 1)) * v ((i + 1 : ℕ) : F)
        ≤ v (p.coeff (i + 1)) * 1 :=
          mul_le_mul_of_nonneg_left hnat (v.nonneg _)
    _ = v (p.coeff (i + 1)) * (1 : ℝ) ^ (i + 1) := by simp
    _ ≤ p.gaussNorm v 1 := p.le_gaussNorm v zero_le_one (i + 1)

/-- **Logarithmic derivative Gauss bound**: for every nonarchimedean absolute value `v` on `F`
and every `u ∈ RatFunc F`, `‖u⁻¹ * (du/dX)‖_{Gauss, v} ≤ 1`. -/
theorem gaussRatFunc_logDeriv_le_one (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v)
    (u : RatFunc F) :
    gaussRatFunc v hna (u⁻¹ * ratFuncDeriv F u) ≤ 1 := by
  by_cases hu : u = 0
  · subst hu
    simp
  · have hqu : u.denom ≠ 0 := RatFunc.denom_ne_zero u
    have hpu : u.num ≠ 0 := by
      intro h0
      apply hu
      rw [← RatFunc.num_div_denom u, h0, map_zero, zero_div]
    have hmp : algebraMap F[X] (RatFunc F) u.num ≠ 0 :=
      fun h => hpu ((RatFunc.algebraMap_injective F) (by simpa using h))
    have hmq : algebraMap F[X] (RatFunc F) u.denom ≠ 0 :=
      fun h => hqu ((RatFunc.algebraMap_injective F) (by simpa using h))
    have hlog : u⁻¹ * ratFuncDeriv F u =
        algebraMap F[X] (RatFunc F) (u.num.derivative * u.denom - u.num * u.denom.derivative) /
          algebraMap F[X] (RatFunc F) (u.num * u.denom) := by
      have hu_inv : u⁻¹ =
          (algebraMap F[X] (RatFunc F) u.num / algebraMap F[X] (RatFunc F) u.denom)⁻¹ :=
        congrArg Inv.inv (RatFunc.num_div_denom u).symm
      have hd_eq : ratFuncDeriv F u =
          algebraMap F[X] (RatFunc F) (u.num.derivative * u.denom - u.num * u.denom.derivative) /
            algebraMap F[X] (RatFunc F) (u.denom ^ 2) := rfl
      rw [hu_inv, hd_eq, inv_div, map_pow, map_mul]
      field_simp [hmp, hmq]
    have hgp_pos : 0 < u.num.gaussNorm v 1 := poly_gaussNorm_pos v hpu
    have hgq_pos : 0 < u.denom.gaussNorm v 1 := poly_gaussNorm_pos v hqu
    rw [hlog, gaussRatFunc_div, Polynomial.gaussNorm_mul hna zero_lt_one,
      div_le_one (mul_pos hgp_pos hgq_pos)]
    have hsub : u.num.derivative * u.denom - u.num * u.denom.derivative =
        u.num.derivative * u.denom + (-(u.num * u.denom.derivative)) := sub_eq_add_neg _ _
    have hneg_norm : (-(u.num * u.denom.derivative)).gaussNorm v 1 =
        (u.num * u.denom.derivative).gaussNorm v 1 := by
      rw [← gaussRatFunc_algebraMap v hna, map_neg, gaussRatFunc_neg, gaussRatFunc_algebraMap]
    calc
      (u.num.derivative * u.denom - u.num * u.denom.derivative).gaussNorm v 1
          ≤ max ((u.num.derivative * u.denom).gaussNorm v 1)
              ((-(u.num * u.denom.derivative)).gaussNorm v 1) := by
            rw [hsub]
            exact Polynomial.isNonarchimedean_gaussNorm v hna zero_le_one _ _
      _ = max (u.num.derivative.gaussNorm v 1 * u.denom.gaussNorm v 1)
            (u.num.gaussNorm v 1 * u.denom.derivative.gaussNorm v 1) := by
            rw [hneg_norm, Polynomial.gaussNorm_mul hna zero_lt_one,
              Polynomial.gaussNorm_mul hna zero_lt_one]
      _ ≤ u.num.gaussNorm v 1 * u.denom.gaussNorm v 1 := by
            refine max_le ?_ ?_
            · exact mul_le_mul_of_nonneg_right (poly_gaussNorm_derivative_le v hna u.num)
                (le_of_lt hgq_pos)
            · exact mul_le_mul_of_nonneg_left (poly_gaussNorm_derivative_le v hna u.denom)
                (le_of_lt hgp_pos)

variable (F) in
/-- `RatFunc F`-linear contraction `Ω[RatFunc F⁄F]⊗m →ₗ[RatFunc F] RatFunc F` induced by `d/dX`. -/
noncomputable def contractPluriform (m : ℕ) :
    (⨂[RatFunc F] (_ : Fin m), Ω[RatFunc F⁄F]) →ₗ[RatFunc F] RatFunc F :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra (RatFunc F) (Fin m) (RatFunc F)).compLinearMap
      fun _ => (ratFuncDeriv F).liftKaehlerDifferential)

@[simp]
theorem contractPluriform_pluriformPower (m : ℕ) (ω : Ω[RatFunc F⁄F]) :
    contractPluriform F m (pluriformPower F m ω) =
      ((ratFuncDeriv F).liftKaehlerDifferential ω) ^ m := by
  simp [contractPluriform, pluriformPower, Finset.prod_const]

/-- **Kähler contraction converse theorem**: for any nonarchimedean absolute value `v` on `F`,
if `s • (DX)^⊗m` satisfies Alpöge's `IsLogarithmicPluriform` at `v`, then `‖s‖_{Gauss, v} ≤ 1`. -/
theorem isLogarithmicPluriform_imp_gaussRatFunc_le_one
    (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v) {m : ℕ} (s : RatFunc F)
    (hlog : IsLogarithmicPluriform
      (s • pluriformPower F m (KaehlerDifferential.D F (RatFunc F) RatFunc.X)) v) :
    gaussRatFunc v hna s ≤ 1 := by
  obtain ⟨c, hcW, u, heq⟩ :=
    hlog (gaussValuationSubring v hna) (algebraMap_mem_gaussValuationSubring_iff v hna)
  have hcon := congrArg (contractPluriform F m) heq
  simp only [map_smul, contractPluriform_pluriformPower,
    Derivation.liftKaehlerDifferential_comp_D, ratFuncDeriv_X, one_pow,
    smul_eq_mul, mul_one] at hcon
  have hc_le : gaussRatFunc v hna c ≤ 1 := hcW
  have hpow_le : gaussRatFunc v hna (u⁻¹ * ratFuncDeriv F u) ^ m ≤ 1 :=
    pow_le_one₀ (gaussRatFunc_nonneg v hna _) (gaussRatFunc_logDeriv_le_one v hna u)
  have hpow_nonneg : 0 ≤ gaussRatFunc v hna (u⁻¹ * ratFuncDeriv F u) ^ m :=
    pow_nonneg (gaussRatFunc_nonneg v hna _) m
  rw [hcon, map_mul, map_pow]
  nlinarith

/-- **Global-line nonarchimedean cap**: if a scalar multiple `(a • s₀) • (DX)^⊗m` (`s₀ ≠ 0`)
satisfies `IsLogarithmicPluriform` at `v`, then `v a ≤ (‖s₀‖_{Gauss, v})⁻¹`. -/
theorem isLogarithmicPluriform_globalLine_le
    (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v) {m : ℕ}
    {s₀ : RatFunc F} (hs₀ : s₀ ≠ 0) (a : F)
    (hlog : IsLogarithmicPluriform
      ((algebraMap F (RatFunc F) a * s₀) •
        pluriformPower F m (KaehlerDifferential.D F (RatFunc F) RatFunc.X)) v) :
    v a ≤ (gaussRatFunc v hna s₀)⁻¹ := by
  have hle := isLogarithmicPluriform_imp_gaussRatFunc_le_one v hna
    (algebraMap F (RatFunc F) a * s₀) hlog
  rw [map_mul, gaussRatFunc_C] at hle
  have hs₀_pos : 0 < gaussRatFunc v hna s₀ :=
    lt_of_le_of_ne (gaussRatFunc_nonneg v hna s₀)
      (Ne.symm ((gaussRatFunc_eq_zero_iff v hna s₀).not.mpr hs₀))
  rw [← one_div, le_div_iff₀ hs₀_pos]
  exact hle

end GaussConverse

/-! ## 4. Three-corner simplex identity for $m \ge 3$ -/

/-- For every $m \ge 3$ and any real pair `(u₀, u₁)` (representing `(log |x|_v, log |x - 1|_v)`
at either a finite or an infinite place `v`), the maximum over the three integrable corner
exponents `(m - 1, m - 1)`, `(2, m - 1)`, and `(m - 1, 2)` equals
`((m : ℝ) - 3) * max 0 (max u₀ u₁) - ((m : ℝ) - 1) * (u₀ + u₁)`. -/
theorem threeCornerLogMax_eq {m : ℕ} (hm : 3 ≤ m) (u₀ u₁ : ℝ) :
    max (-((m : ℝ) - 1) * u₀ - ((m : ℝ) - 1) * u₁)
      (max (-2 * u₀ - ((m : ℝ) - 1) * u₁) (-((m : ℝ) - 1) * u₀ - 2 * u₁)) =
      ((m : ℝ) - 3) * max 0 (max u₀ u₁) - ((m : ℝ) - 1) * (u₀ + u₁) := by
  have hm3 : 0 ≤ (m : ℝ) - 3 := by
    have : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    linarith
  have hc1 : -((m : ℝ) - 1) * u₀ - ((m : ℝ) - 1) * u₁ =
      ((m : ℝ) - 3) * 0 - ((m : ℝ) - 1) * (u₀ + u₁) := by ring
  have hc2 : -2 * u₀ - ((m : ℝ) - 1) * u₁ =
      ((m : ℝ) - 3) * u₀ - ((m : ℝ) - 1) * (u₀ + u₁) := by ring
  have hc3 : -((m : ℝ) - 1) * u₀ - 2 * u₁ =
      ((m : ℝ) - 3) * u₁ - ((m : ℝ) - 1) * (u₀ + u₁) := by ring
  rw [hc1, hc2, hc3]
  have hsub : ∀ a b c d : ℝ, max (a - d) (max (b - d) (c - d)) = max a (max b c) - d := by
    intro a b c d
    rw [max_sub_sub_right b c d, max_sub_sub_right a (max b c) d]
  rw [hsub, ← mul_max_of_nonneg u₀ u₁ hm3, ← mul_max_of_nonneg 0 (max u₀ u₁) hm3]

end TruthMines.LogarithmicPluriformShtukaBarriers
