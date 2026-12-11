/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Order.Interval.Set.Card
import Mathlib.RingTheory.LaurentSeries

/-!
# Weierstrass Semigroup Filtration, Algebraic Riemann–Roch, `[2g, 4g]` Propagation, and All-Genus Cusp Collapse

In `SharpMordellConjecture.lean` (lines 44–65), Levent Alpöge models a pointed smooth projective
curve `(C, x)` of genus `g` over a field `F` purely algebraically as a subalgebra `A ⊂ F⸨X⸩` of the
formal Laurent series field satisfying:

```
def IsPointedCurve (g : ℕ) (A : Subalgebra F F⸨X⸩) : Prop :=
  Algebra.Smooth F A ∧ (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g

def IsDisc (g : ℕ) {A : Subalgebra F F⸨X⸩} (v : AbsoluteValue E ℝ)
    (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop :=
  μ ≠ 0 ∧
  (∀ f : A, (ι f).order = f.1.order ∧
    (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
  ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ f ∈ Submodule.span E (Set.range ι),
    f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧ ∀ n, v (f.coeff n) ≤ 1
```

This module establishes the structural foundations and first positive-genus barrier of Alpöge's
formal-disc Weierstrass-gap interface across all genera `g`:

1. **Holomorphic constant rigidity (`eq_algebraMap_of_order_nonneg`)**: in every subalgebra
   `A ⊂ F⸨X⸩` with `∀ f ∈ A, f.order ≤ 0`, every element with `0 ≤ f.order` is a constant in `F`.
2. **Universal Weierstrass `[2g, ∞)` non-gap theorem (`weierstrass_nongap_of_two_mul_genus_le`,
   `exists_monic_pole_of_two_mul_genus_le`, `weierstrass_gap_mem_Icc`)**: purely from additive
   semigroup closure of pole orders and the involution `j ↔ k - j` with left inverse
   `y ↦ min y (k - y)`, every `k ≥ 2g` is realized by a monic-polar element `f ∈ A`
   (`f.order = -k`, `f.leadingCoeff = 1`), and every Weierstrass gap lies in `[1, 2g - 1]`.
3. **Pure algebraic Riemann–Roch dimension formula (`finrank_poleFiltration_eq`)**: the pole-order
   filtration `A_{≤ k} = {f ∈ F⸨X⸩ | f ∈ A ∧ ∀ n < -k, f.coeff n = 0}` is finite-dimensional over
   `F` for every `k : ℕ` and satisfies `Module.finrank F (poleFiltration A k) = k + 1 - g` for all
   `k ≥ 2g`.
4. **Nonarchimedean `[2g, 4g] → [2g, ∞)` semigroup propagation
   (`formalIsDisc_nonarchimedean_all_poles_ge`)**: because every `k ≥ 2g` (`g ≥ 1`) decomposes as
   `q * (2g) + m` with `m ∈ [2g, 4g]` and the nonarchimedean Laurent sup-norm is submultiplicative
   on the `E`-subalgebra `Submodule.span E (Set.range ι)`, `FormalIsDisc g v ι μ` automatically
   produces integral monic-polar witnesses of **every** pole order `k ≥ 2g` at any nonarchimedean
   place `v`.
5. **All-genus singular cusp collapse barrier (`cuspSubalgebra_isWeierstrassPointedSubalgebra`,
   `cuspSubalgebra_formalHeightLe_all`, `cuspSubalgebra_not_bddBelow_formalHeightLe`)**: for
   **every** genus `g ≥ 1`, the singular `g`-cusp monomial subalgebra
   `A_{cusp, g} = F[X^{-(g+1)}, ..., X^{-(2g+1)}] ⊂ F⸨X⸩` satisfies `(∀ f ∈ A, f.order ≤ 0)` and
   has exact Weierstrass gap set `{1, ..., g}` of cardinality `g`, yet admits
   `FormalIsDisc g v ((laurentScaleAlgHom hμ).comp A.val) μ` for **every** `μ ∈ E^\times` at
   **every** place `v`, causing `FormalHeightLe g A_{cusp, g} h` (`MilnorWood.HeightLe g`) to hold
   for **every** `h : ℝ` (`¬ BddBelow {h | FormalHeightLe g A_{cusp, g} h}`). Thus
   `Algebra.Smooth F A` in `MilnorWood.IsPointedCurve` is strictly indispensable at every positive
   genus `g ≥ 1` for `MilnorWood.HeightLe` to be bounded below (note that `SmoothCurve.Pair.DiscLe`
   in `Least` and `WeilOfDiscs` operates on smooth curve pairs with additional expansion and
   divisor-ideal clauses).
-/

set_option autoImplicit false

namespace TruthMines.WeierstrassGapFormalDiscHeights

open scoped BigOperators LaurentSeries NumberField
open Module NumberField

/-! ## 1. Verbatim Alpöge formal-disc Weierstrass-gap definitions -/

/-- The Weierstrass gap set `{k : ℕ | ∀ f ∈ A, f.order ≠ -(k : ℤ)}` of a subalgebra
`A ⊂ F⸨X⸩` (`SharpMordellConjecture.lean` line 45). -/
def weierstrassGapSet {F : Type*} [Field F] (A : Subalgebra F F⸨X⸩) : Set ℕ :=
  {k : ℕ | ∀ f ∈ A, f.order ≠ -(k : ℤ)}

/-- The complementary Weierstrass pole monoid (non-gap set)
`{k : ℕ | ∃ f ∈ A, f.order = -(k : ℤ)}`. -/
def weierstrassNonGapSet {F : Type*} [Field F] (A : Subalgebra F F⸨X⸩) : Set ℕ :=
  {k : ℕ | ∃ f ∈ A, f.order = -(k : ℤ)}

theorem mem_weierstrassNonGapSet_iff {F : Type*} [Field F] (A : Subalgebra F F⸨X⸩) (k : ℕ) :
    k ∈ weierstrassNonGapSet A ↔ k ∉ weierstrassGapSet A := by
  simp [weierstrassNonGapSet, weierstrassGapSet]

/-- Order-and-gap half of Alpöge's `IsPointedCurve g A` (`SharpMordellConjecture.lean` line 44),
isolating the Laurent-order nonpositivity and Weierstrass gap count from `Algebra.Smooth F A`. -/
def IsWeierstrassPointedSubalgebra {F : Type*} [Field F] (g : ℕ) (A : Subalgebra F F⸨X⸩) : Prop :=
  (∀ f ∈ A, f.order ≤ 0) ∧ (weierstrassGapSet A).encard = (g : ℕ∞)

/-- Alpöge's verbatim `IsDisc g v ι μ` predicate (`SharpMordellConjecture.lean` lines 47–50). -/
def FormalIsDisc {F E : Type*} [Field F] [Field E] [Algebra F E]
    (g : ℕ) {A : Subalgebra F F⸨X⸩} (v : AbsoluteValue E ℝ)
    (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop :=
  μ ≠ 0 ∧
    (∀ f : A, (ι f).order = f.1.order ∧
      (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
    ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ f ∈ Submodule.span E (Set.range ι),
      f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧ ∀ n : ℤ, v (f.coeff n) ≤ 1

/-- Alpöge's verbatim `HeightLe g A h` formal-disc height predicate
(`SharpMordellConjecture.lean` lines 56–60). -/
def FormalHeightLe {F : Type} [Field F] [NumberField F]
    (g : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E),
    letI : Field E := ‹Field E›
    letI : NumberField E := ‹NumberField E›
    letI : Algebra F E := ‹Algebra F E›
    ∃ (μ : InfinitePlace E → E) (ν : FinitePlace E → E),
      (∀ v : InfinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, FormalIsDisc g v.1 ι (μ v)) ∧
      (∀ w : FinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, FormalIsDisc g w.1 ι (ν w)) ∧
      {w : FinitePlace E | w (ν w) ≠ 1}.Finite ∧
      -((∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v))) +
          (∑ᶠ w : FinitePlace E, Real.log (w (ν w)))) ≤
        (Module.finrank F E : ℝ) * h

/-! ## 2. Holomorphic constant rigidity and numerical semigroup structure -/

theorem algebraMap_laurent_coeff {F E : Type*} [Field F] [Field E] [Algebra F E]
    (r : F) (n : ℤ) :
    (algebraMap F E⸨X⸩ r).coeff n = if n = 0 then algebraMap F E r else 0 := by
  change (HahnSeries.ofPowerSeries ℤ E (algebraMap F (PowerSeries E) r)).coeff n = _
  rw [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> rfl

theorem algebraMap_laurent_self_coeff {F : Type*} [Field F] (r : F) (n : ℤ) :
    (algebraMap F F⸨X⸩ r).coeff n = if n = 0 then r else 0 := by
  simpa using algebraMap_laurent_coeff (F := F) (E := F) r n

theorem laurent_smul_eq_algebraMap_mul {E : Type*} [Field E] (c : E) (f : E⸨X⸩) :
    c • f = algebraMap E E⸨X⸩ c * f := by
  have hC : algebraMap E E⸨X⸩ c = HahnSeries.single 0 c := by
    ext m
    rw [algebraMap_laurent_self_coeff, HahnSeries.coeff_single]
    split_ifs <;> rfl
  ext n
  rw [HahnSeries.coeff_smul, smul_eq_mul, hC, mul_comm (HahnSeries.single 0 c) f, HahnSeries.coeff_mul_single_zero, mul_comm]

/-- **Holomorphic constant rigidity**: if `∀ f ∈ A, f.order ≤ 0`, then every `f ∈ A` with
`0 ≤ f.order` is equal to `algebraMap F F⸨X⸩ (f.coeff 0)`. -/
theorem eq_algebraMap_of_order_nonneg {F : Type*} [Field F] {A : Subalgebra F F⸨X⸩}
    (hA : ∀ f ∈ A, f.order ≤ 0) {f : F⸨X⸩} (hf : f ∈ A) (hord : 0 ≤ f.order) :
    f = algebraMap F F⸨X⸩ (f.coeff 0) := by
  let r : F⸨X⸩ := f - algebraMap F F⸨X⸩ (f.coeff 0)
  have hrA : r ∈ A := A.sub_mem hf (A.algebraMap_mem (f.coeff 0))
  have hr_zero : r = 0 := by
    by_contra hr_ne
    have hle0 : r.order ≤ 0 := hA r hrA
    have hcoeff_ne : r.coeff r.order ≠ 0 :=
      fun h0 => hr_ne (HahnSeries.coeff_order_eq_zero.mp h0)
    have hr_coeff : ∀ m : ℤ, r.coeff m = f.coeff m - (algebraMap F F⸨X⸩ (f.coeff 0)).coeff m :=
      fun _ => rfl
    rcases lt_or_eq_of_le hle0 with hlt | heq
    · apply hcoeff_ne
      rw [hr_coeff, algebraMap_laurent_self_coeff]
      split_ifs with h0
      · omega
      · rw [sub_zero]
        exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hlt hord)
    · apply hcoeff_ne
      rw [heq, hr_coeff, algebraMap_laurent_self_coeff]
      simp
  exact sub_eq_zero.mp hr_zero

theorem zero_mem_weierstrassNonGapSet {F : Type*} [Field F] (A : Subalgebra F F⸨X⸩) :
    0 ∈ weierstrassNonGapSet A :=
  ⟨1, A.one_mem, by simp⟩

theorem zero_notMem_weierstrassGapSet {F : Type*} [Field F] (A : Subalgebra F F⸨X⸩) :
    0 ∉ weierstrassGapSet A :=
  (mem_weierstrassNonGapSet_iff A 0).mp (zero_mem_weierstrassNonGapSet A)

/-- The Weierstrass pole orders of any subalgebra `A ⊂ F⸨X⸩` form an additive submonoid of `ℕ`. -/
theorem weierstrassNonGapSet_add {F : Type*} [Field F] (A : Subalgebra F F⸨X⸩)
    {a b : ℕ} (ha : a ∈ weierstrassNonGapSet A) (hb : b ∈ weierstrassNonGapSet A) :
    a + b ∈ weierstrassNonGapSet A := by
  by_cases ha0 : a = 0
  · subst ha0; simpa using hb
  · by_cases hb0 : b = 0
    · subst hb0; simpa using ha
    · obtain ⟨fa, hfaA, hfa_ord⟩ := ha
      obtain ⟨fb, hfbA, hfb_ord⟩ := hb
      have hfa_ne : fa ≠ 0 := by
        rintro rfl
        simp [ha0] at hfa_ord
      have hfb_ne : fb ≠ 0 := by
        rintro rfl
        simp [hb0] at hfb_ord
      have hlca : fa.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hfa_ne
      have hlcb : fb.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hfb_ne
      refine ⟨fa * fb, A.mul_mem hfaA hfbA, ?_⟩
      rw [HahnSeries.order_mul_of_ne_zero (mul_ne_zero hlca hlcb), hfa_ord, hfb_ord]
      omega

/-! ## 3. Universal Weierstrass `[2g, ∞)` non-gap theorem and sharp `[1, 2g - 1]` gap bound -/

/-- **Universal Weierstrass `[2g, ∞)` Non-Gap Theorem**:
in any subalgebra `A ⊂ F⸨X⸩` whose Weierstrass gap set has cardinality `g`, every integer
`k ≥ 2 * g` is a non-gap (`k ∉ weierstrassGapSet A`). -/
theorem weierstrass_nongap_of_two_mul_genus_le {F : Type*} [Field F]
    {g : ℕ} {A : Subalgebra F F⸨X⸩}
    (hcard : (weierstrassGapSet A).encard = (g : ℕ∞)) {k : ℕ} (hk : 2 * g ≤ k) :
    k ∉ weierstrassGapSet A := by
  classical
  intro hk_gap
  let φ : Fin (g + 1) → ℕ := fun j =>
    if j.1 = 0 then k
    else if j.1 ∈ weierstrassGapSet A then j.1 else k - j.1
  have hφ_mem : ∀ j : Fin (g + 1), φ j ∈ weierstrassGapSet A := by
    intro j
    dsimp [φ]
    split_ifs with hj0 hjg
    · exact hk_gap
    · exact hjg
    · by_contra hkj_not_gap
      have h1 : j.1 ∈ weierstrassNonGapSet A :=
        (mem_weierstrassNonGapSet_iff A j.1).mpr hjg
      have h2 : k - j.1 ∈ weierstrassNonGapSet A :=
        (mem_weierstrassNonGapSet_iff A (k - j.1)).mpr hkj_not_gap
      have hsum := weierstrassNonGapSet_add A h1 h2
      have hj_le_k : j.1 ≤ k := by omega
      rw [Nat.add_sub_of_le hj_le_k] at hsum
      exact ((mem_weierstrassNonGapSet_iff A k).mp hsum) hk_gap
  have hφ_left_inv : ∀ j : Fin (g + 1), min (φ j) (k - φ j) = j.1 := by
    intro j
    dsimp [φ]
    split_ifs with hj0 hjg
    · omega
    · omega
    · omega
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    ext
    calc
      i.1 = min (φ i) (k - φ i) := (hφ_left_inv i).symm
      _ = min (φ j) (k - φ j) := by rw [hij]
      _ = j.1 := hφ_left_inv j
  have hle : ((g + 1 : ℕ) : ℕ∞) ≤ (weierstrassGapSet A).encard :=
    (Set.le_encard_iff_exists_fin_injective (weierstrassGapSet A) (g + 1)).mpr ⟨φ, hφ_mem, hφ_inj⟩
  rw [hcard, Nat.cast_le] at hle
  omega

/-- Every Weierstrass gap of a genus-`g` subalgebra `A ⊂ F⸨X⸩` lies in `Set.Icc 1 (2 * g - 1)`. -/
theorem weierstrass_gap_mem_Icc {F : Type*} [Field F] {g : ℕ} {A : Subalgebra F F⸨X⸩}
    (hcard : (weierstrassGapSet A).encard = (g : ℕ∞)) {k : ℕ}
    (hk : k ∈ weierstrassGapSet A) :
    1 ≤ k ∧ k ≤ 2 * g - 1 := by
  have hk0 : k ≠ 0 := fun h0 => zero_notMem_weierstrassGapSet A (h0 ▸ hk)
  have hlt : k < 2 * g := by
    by_contra hge
    exact weierstrass_nongap_of_two_mul_genus_le hcard (Nat.not_lt.mp hge) hk
  omega

/-- **Monic-polar existence for every `k ≥ 2g`**: in any subalgebra `A ⊂ F⸨X⸩` with gap count `g`,
every pole order `k ≥ 2 * g` is realized by an element `f ∈ A` with `f ≠ 0`, `f.order = -(k : ℤ)`,
and `f.leadingCoeff = 1`. -/
theorem exists_monic_pole_of_two_mul_genus_le {F : Type*} [Field F]
    {g : ℕ} {A : Subalgebra F F⸨X⸩}
    (hcard : (weierstrassGapSet A).encard = (g : ℕ∞)) {k : ℕ} (hk : 2 * g ≤ k) :
    ∃ f ∈ A, f ≠ 0 ∧ f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 := by
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨1, A.one_mem, one_ne_zero, by simp, by simp⟩
  · have hng : k ∈ weierstrassNonGapSet A :=
      (mem_weierstrassNonGapSet_iff A k).mpr (weierstrass_nongap_of_two_mul_genus_le hcard hk)
    obtain ⟨f₀, hf₀A, hf₀_ord⟩ := hng
    have hf₀_ne : f₀ ≠ 0 := by
      rintro rfl
      simp [hk0] at hf₀_ord
    have hlc_ne : f₀.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hf₀_ne
    let c : F⸨X⸩ := algebraMap F F⸨X⸩ (f₀.leadingCoeff)⁻¹
    have hcA : c ∈ A := A.algebraMap_mem _
    have hc_eq : c = HahnSeries.single 0 (f₀.leadingCoeff)⁻¹ := by
      ext n
      rw [algebraMap_laurent_self_coeff, HahnSeries.coeff_single]
      split_ifs <;> rfl
    have hc_ord : c.order = 0 := by
      rw [hc_eq, HahnSeries.order_single (inv_ne_zero hlc_ne)]
    have hc_lc : c.leadingCoeff = (f₀.leadingCoeff)⁻¹ := by
      rw [HahnSeries.leadingCoeff_eq, hc_ord, hc_eq, HahnSeries.coeff_single_same]
    refine ⟨c * f₀, A.mul_mem hcA hf₀A, mul_ne_zero ?_ hf₀_ne, ?_, ?_⟩
    · rw [hc_eq]
      exact HahnSeries.single_ne_zero (inv_ne_zero hlc_ne)
    · rw [HahnSeries.order_mul_of_ne_zero (by rw [hc_lc]; exact inv_mul_cancel₀ hlc_ne ▸ one_ne_zero),
        hc_ord, zero_add, hf₀_ord]
    · rw [HahnSeries.leadingCoeff_mul, hc_lc, inv_mul_cancel₀ hlc_ne]

/-! ## 4. Pure algebraic Riemann–Roch dimension formula `dim_F A_{≤ k} = k + 1 - g` -/

/-- The pole-order `F`-submodule `A_{≤ k} = {f : F⸨X⸩ | f ∈ A ∧ ∀ n < -k, f.coeff n = 0}`. -/
def poleFiltration {F : Type*} [Field F] (A : Subalgebra F F⸨X⸩) (k : ℕ) : Submodule F F⸨X⸩ where
  carrier := {f : F⸨X⸩ | f ∈ A ∧ ∀ n : ℤ, n < -(k : ℤ) → f.coeff n = 0}
  zero_mem' := ⟨A.zero_mem, fun _ _ => rfl⟩
  add_mem' {a b} ha hb :=
    ⟨A.add_mem ha.1 hb.1, fun n hn => by
      rw [HahnSeries.coeff_add, ha.2 n hn, hb.2 n hn, add_zero]⟩
  smul_mem' c {a} ha :=
    ⟨by rw [laurent_smul_eq_algebraMap_mul]; exact A.mul_mem (A.algebraMap_mem c) ha.1,
     fun n hn => by
      rw [HahnSeries.coeff_smul, smul_eq_mul, ha.2 n hn, mul_zero]⟩

theorem mem_poleFiltration_iff_order_ge {F : Type*} [Field F] (A : Subalgebra F F⸨X⸩)
    (k : ℕ) (f : F⸨X⸩) :
    f ∈ poleFiltration A k ↔ f ∈ A ∧ -(k : ℤ) ≤ f.order := by
  constructor
  · rintro ⟨hfA, hf⟩
    refine ⟨hfA, ?_⟩
    by_cases hf0 : f = 0
    · rw [hf0, HahnSeries.order_zero]
      omega
    · by_contra hlt
      push Not at hlt
      have hne : f.coeff f.order ≠ 0 :=
        fun h0 => hf0 (HahnSeries.coeff_order_eq_zero.mp h0)
      exact hne (hf f.order hlt)
  · rintro ⟨hfA, hord⟩
    exact ⟨hfA, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn hord)⟩

theorem poleFiltration_mono {F : Type*} [Field F] (A : Subalgebra F F⸨X⸩) {j k : ℕ}
    (hjk : j ≤ k) :
    poleFiltration A j ≤ poleFiltration A k := by
  rintro f ⟨hfA, hf⟩
  exact ⟨hfA, fun n hn => hf n (by omega)⟩

/-- At `k = 0`, `poleFiltration A 0` is isomorphic to `F` whenever `∀ f ∈ A, f.order ≤ 0`. -/
noncomputable def poleFiltrationZeroEquiv {F : Type*} [Field F] {A : Subalgebra F F⸨X⸩}
    (hA : ∀ f ∈ A, f.order ≤ 0) :
    poleFiltration A 0 ≃ₗ[F] F where
  toFun f := f.1.coeff 0
  map_add' _ _ := HahnSeries.coeff_add
  map_smul' c a := by
    change (c • a.1).coeff 0 = c * a.1.coeff 0
    rw [HahnSeries.coeff_smul, smul_eq_mul]
  invFun c := ⟨algebraMap F F⸨X⸩ c, A.algebraMap_mem c, fun n hn => by
    rw [algebraMap_laurent_self_coeff]
    split_ifs with h0
    · omega
    · rfl⟩
  left_inv f := by
    ext n
    have hord : 0 ≤ f.1.order := by
      have h := ((mem_poleFiltration_iff_order_ge A 0 f.1).mp f.2).2
      simpa using h
    have heq := eq_algebraMap_of_order_nonneg hA f.2.1 hord
    exact congrArg (fun s : F⸨X⸩ => s.coeff n) heq.symm
  right_inv c := by
    change (algebraMap F F⸨X⸩ c).coeff 0 = c
    rw [algebraMap_laurent_self_coeff]
    simp

private theorem poleFiltration_succ_eq_of_gap {F : Type*} [Field F] {A : Subalgebra F F⸨X⸩}
    {k : ℕ} (hgap : k + 1 ∈ weierstrassGapSet A) :
    poleFiltration A (k + 1) = poleFiltration A k := by
  apply le_antisymm
  · rintro f ⟨hfA, hf⟩
    refine ⟨hfA, fun n hn => ?_⟩
    rcases lt_or_eq_of_le (show n ≤ -((k + 1 : ℕ) : ℤ) by omega) with hlt | rfl
    · exact hf n hlt
    · by_contra hne
      have hord_eq : f.order = -((k + 1 : ℕ) : ℤ) := by
        apply le_antisymm
        · exact HahnSeries.order_le_of_coeff_ne_zero hne
        · exact ((mem_poleFiltration_iff_order_ge A (k + 1) f).mp ⟨hfA, hf⟩).2
      exact hgap f hfA hord_eq
  · exact poleFiltration_mono A (Nat.le_succ k)

private noncomputable def poleFiltrationSuccEquivOfNonGap {F : Type*} [Field F]
    {A : Subalgebra F F⸨X⸩} {k : ℕ}
    {w : F⸨X⸩} (hw_mem : w ∈ poleFiltration A (k + 1))
    (hw_coeff : w.coeff (-((k + 1 : ℕ) : ℤ)) = 1) :
    (poleFiltration A k × F) ≃ₗ[F] poleFiltration A (k + 1) where
  toFun p :=
    ⟨p.1.1 + p.2 • w,
      (poleFiltration A (k + 1)).add_mem
        (poleFiltration_mono A (Nat.le_succ k) p.1.2)
        ((poleFiltration A (k + 1)).smul_mem p.2 hw_mem)⟩
  map_add' p q := by
    ext n
    change ((p.1.1 + q.1.1) + (p.2 + q.2) • w).coeff n =
      ((p.1.1 + p.2 • w) + (q.1.1 + q.2 • w)).coeff n
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul]
    ring
  map_smul' c p := by
    ext n
    rw [RingHom.id_apply]
    change (c • p.1.1 + (c * p.2) • w).coeff n = (c • (p.1.1 + p.2 • w)).coeff n
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul]
    ring
  invFun f :=
    let c : F := f.1.coeff (-((k + 1 : ℕ) : ℤ))
    (⟨f.1 - c • w,
      A.sub_mem f.2.1 (by
        rw [laurent_smul_eq_algebraMap_mul]
        exact A.mul_mem (A.algebraMap_mem c) hw_mem.1),
      fun n hn => by
        rcases lt_or_eq_of_le (show n ≤ -((k + 1 : ℕ) : ℤ) by omega) with hlt | rfl
        · rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul,
            f.2.2 n hlt, hw_mem.2 n hlt, mul_zero, sub_zero]
        · rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul,
            hw_coeff, mul_one, sub_self]⟩, c)
  left_inv p := by
    have hc : (p.1.1 + p.2 • w).coeff (-((k + 1 : ℕ) : ℤ)) = p.2 := by
      rw [HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul,
        p.1.2.2 (-((k + 1 : ℕ) : ℤ)) (by omega), zero_add, hw_coeff, mul_one]
    apply Prod.ext
    · ext n
      change (p.1.1 + p.2 • w - (p.1.1 + p.2 • w).coeff (-((k + 1 : ℕ) : ℤ)) • w).coeff n =
        p.1.1.coeff n
      rw [hc, add_sub_cancel_right]
    · exact hc
  right_inv f := by
    ext n
    change (f.1 - f.1.coeff (-((k + 1 : ℕ) : ℤ)) • w +
      f.1.coeff (-((k + 1 : ℕ) : ℤ)) • w).coeff n = f.1.coeff n
    rw [sub_add_cancel]

theorem poleFiltration_finiteDimensional_and_finrank {F : Type*} [Field F]
    {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) (k : ℕ) :
    letI := Classical.decPred (· ∈ weierstrassGapSet A)
    FiniteDimensional F (poleFiltration A k) ∧
      Module.finrank F (poleFiltration A k) +
        ((Finset.Icc 1 k).filter (· ∈ weierstrassGapSet A)).card = k + 1 := by
  classical
  induction k with
  | zero =>
      have heq := poleFiltrationZeroEquiv hA
      have hfd : FiniteDimensional F (poleFiltration A 0) :=
        Module.Finite.equiv heq.symm
      have hfr : Module.finrank F (poleFiltration A 0) = 1 := by
        rw [LinearEquiv.finrank_eq heq, Module.finrank_self]
      have hemp : (Finset.Icc 1 0).filter (· ∈ weierstrassGapSet A) = ∅ := by simp
      refine ⟨hfd, ?_⟩
      rw [hfr, hemp, Finset.card_empty]
  | succ k ih =>
      obtain ⟨hfd_k, hfr_k⟩ := ih
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot_mem : k + 1 ∉ Finset.Icc 1 k := by simp
      by_cases hgap : k + 1 ∈ weierstrassGapSet A
      · have hsub_eq := poleFiltration_succ_eq_of_gap hgap
        rw [hsub_eq]
        refine ⟨hfd_k, ?_⟩
        rw [hIcc, Finset.filter_insert]
        split_ifs
        rw [Finset.card_insert_of_notMem (fun hm => hnot_mem (Finset.mem_of_mem_filter _ hm))]
        omega
      · have hng : k + 1 ∈ weierstrassNonGapSet A :=
          (mem_weierstrassNonGapSet_iff A (k + 1)).mpr hgap
        obtain ⟨w₀, hw₀A, hw₀_ord⟩ := hng
        have hw₀_ne : w₀ ≠ 0 := by
          rintro rfl
          rw [HahnSeries.order_zero] at hw₀_ord
          omega
        have hw₀_c : w₀.coeff (-((k + 1 : ℕ) : ℤ)) ≠ 0 := by
          rw [← hw₀_ord]
          exact fun h0 => hw₀_ne (HahnSeries.coeff_order_eq_zero.mp h0)
        let w : F⸨X⸩ := (w₀.coeff (-((k + 1 : ℕ) : ℤ)))⁻¹ • w₀
        have hw_mem : w ∈ poleFiltration A (k + 1) := by
          refine ⟨by dsimp [w]; rw [laurent_smul_eq_algebraMap_mul]; exact A.mul_mem (A.algebraMap_mem _) hw₀A,
            fun n hn => ?_⟩
          have hwn0 : w₀.coeff n = 0 :=
            HahnSeries.coeff_eq_zero_of_lt_order (by rw [hw₀_ord]; exact hn)
          dsimp [w]
          rw [hwn0, mul_zero]
        have hw_coeff : w.coeff (-((k + 1 : ℕ) : ℤ)) = 1 := by
          dsimp [w]
          exact inv_mul_cancel₀ hw₀_c
        have heq_succ := poleFiltrationSuccEquivOfNonGap hw_mem hw_coeff
        let _ : FiniteDimensional F (poleFiltration A k) := hfd_k
        have hfd_succ : FiniteDimensional F (poleFiltration A (k + 1)) :=
          Module.Finite.equiv heq_succ
        have hfr_succ : Module.finrank F (poleFiltration A (k + 1)) =
            Module.finrank F (poleFiltration A k) + 1 := by
          rw [← LinearEquiv.finrank_eq heq_succ, Module.finrank_prod, Module.finrank_self]
        refine ⟨hfd_succ, ?_⟩
        rw [hfr_succ, hIcc, Finset.filter_insert]
        split_ifs
        omega

/-- **Pure Algebraic Riemann–Roch Filtration Dimension Theorem**:
for every pointed curve subalgebra `A ⊂ F⸨X⸩` satisfying `IsWeierstrassPointedSubalgebra g A` and
every `k ≥ 2 * g`, `Module.finrank F (poleFiltration A k) = k + 1 - g`. -/
theorem finrank_poleFiltration_eq {F : Type*} [Field F] {g : ℕ} {A : Subalgebra F F⸨X⸩}
    (hA : IsWeierstrassPointedSubalgebra g A) {k : ℕ} (hk : 2 * g ≤ k) :
    Module.finrank F (poleFiltration A k) = k + 1 - g := by
  classical
  obtain ⟨hord, hcard⟩ := hA
  have hrec := (poleFiltration_finiteDimensional_and_finrank hord k).2
  let S_fin := (Finset.Icc 1 k).filter (· ∈ weierstrassGapSet A)
  have hset_eq : (S_fin : Set ℕ) = weierstrassGapSet A := by
    ext m
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · exact fun h => h.2
    · intro hm
      obtain ⟨hm1, hm2⟩ := weierstrass_gap_mem_Icc hcard hm
      exact ⟨⟨hm1, by omega⟩, hm⟩
  have hcard_eq : S_fin.card = g := by
    have henc : ((S_fin : Set ℕ).encard) = (g : ℕ∞) := by
      rw [hset_eq, hcard]
    rw [Set.encard_coe_eq_coe_finsetCard] at henc
    exact Nat.cast_injective henc
  have hchanged : Module.finrank F (poleFiltration A k) + S_fin.card = k + 1 := hrec
  rw [hcard_eq] at hchanged
  omega

/-! ## 5. Nonarchimedean `[2g, 4g] → [2g, ∞)` semigroup propagation for `FormalIsDisc` -/

/-- Every integer `k ≥ 2 * g` (`g ≥ 1`) decomposes as `q * (2 * g) + m` with
`m ∈ Set.Icc (2 * g) (4 * g)`. -/
theorem exists_mul_two_mul_genus_add_mem_Icc {g k : ℕ} (hg : 1 ≤ g) (hk : 2 * g ≤ k) :
    ∃ (q m : ℕ), m ∈ Set.Icc (2 * g) (4 * g) ∧ k = q * (2 * g) + m := by
  let q := (k - 2 * g) / (2 * g)
  let m := 2 * g + (k - 2 * g) % (2 * g)
  have h2g_pos : 0 < 2 * g := by omega
  have hmod_lt : (k - 2 * g) % (2 * g) < 2 * g := Nat.mod_lt _ h2g_pos
  have hdiv_mod : 2 * g * ((k - 2 * g) / (2 * g)) + (k - 2 * g) % (2 * g) = k - 2 * g :=
    Nat.div_add_mod (k - 2 * g) (2 * g)
  refine ⟨q, m, ⟨by omega, by omega⟩, ?_⟩
  dsimp [q, m]
  have hcomm : ((k - 2 * g) / (2 * g)) * (2 * g) = 2 * g * ((k - 2 * g) / (2 * g)) :=
    Nat.mul_comm _ _
  omega

private theorem nonarchimedean_finset_sum_le_one {E ι : Type*} [Field E]
    (v : AbsoluteValue E ℝ) (hna : IsNonarchimedean v) (S : Finset ι) (f : ι → E)
    (hf : ∀ i ∈ S, v (f i) ≤ 1) :
    v (∑ i ∈ S, f i) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hna _ _).trans
        (max_le (hf a (Finset.mem_insert_self a s))
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Nonarchimedean submultiplicativity of the unit ball `{f ∈ E⸨X⸩ | ∀ n : ℤ, v (f.coeff n) ≤ 1}`. -/
theorem nonarchimedean_laurent_mul_coeff_le_one {E : Type*} [Field E]
    (v : AbsoluteValue E ℝ) (hna : IsNonarchimedean v) {u w : E⸨X⸩}
    (hu : ∀ n : ℤ, v (u.coeff n) ≤ 1) (hw : ∀ n : ℤ, v (w.coeff n) ≤ 1) (n : ℤ) :
    v ((u * w).coeff n) ≤ 1 := by
  rw [HahnSeries.coeff_mul]
  refine nonarchimedean_finset_sum_le_one v hna _ _ fun ij _ => ?_
  rw [v.map_mul]
  have h1 := hu ij.1
  have h2 := hw ij.2
  have hnn := v.nonneg (w.coeff ij.2)
  nlinarith

private theorem laurent_mul_smul_comm {E : Type*} [Field E] (c : E) (a b : E⸨X⸩) :
    a * (c • b) = c • (a * b) := by
  rw [laurent_smul_eq_algebraMap_mul, laurent_smul_eq_algebraMap_mul]
  ring

private theorem laurent_smul_mul_assoc {E : Type*} [Field E] (c : E) (a b : E⸨X⸩) :
    (c • a) * b = c • (a * b) := by
  rw [laurent_smul_eq_algebraMap_mul, laurent_smul_eq_algebraMap_mul]
  ring

private theorem span_range_algHom_one_mem {F E : Type*} [Field F] [Field E] [Algebra F E]
    {A : Subalgebra F F⸨X⸩} (ι : A →ₐ[F] E⸨X⸩) :
    (1 : E⸨X⸩) ∈ Submodule.span E (Set.range ι) := by
  have h1 : (1 : E⸨X⸩) = ι 1 := (map_one ι).symm
  rw [h1]
  exact Submodule.subset_span ⟨1, rfl⟩

private theorem span_range_algHom_mul_mem {F E : Type*} [Field F] [Field E] [Algebra F E]
    {A : Subalgebra F F⸨X⸩} (ι : A →ₐ[F] E⸨X⸩) {u w : E⸨X⸩}
    (hu : u ∈ Submodule.span E (Set.range ι)) (hw : w ∈ Submodule.span E (Set.range ι)) :
    u * w ∈ Submodule.span E (Set.range ι) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨a, rfl⟩
      induction hw using Submodule.span_induction with
      | mem y hy =>
          rcases hy with ⟨b, rfl⟩
          rw [← map_mul]
          exact Submodule.subset_span ⟨a * b, rfl⟩
      | zero =>
          rw [mul_zero]
          exact Submodule.zero_mem _
      | add y₁ y₂ _ _ ih₁ ih₂ =>
          rw [mul_add]
          exact Submodule.add_mem _ ih₁ ih₂
      | smul c y _ ih =>
          rw [laurent_mul_smul_comm]
          exact Submodule.smul_mem _ c ih
  | zero =>
      rw [zero_mul]
      exact Submodule.zero_mem _
  | add x₁ x₂ _ _ ih₁ ih₂ =>
      rw [add_mul]
      exact Submodule.add_mem _ ih₁ ih₂
  | smul c x _ ih =>
      rw [laurent_smul_mul_assoc]
      exact Submodule.smul_mem _ c ih

/-- **Nonarchimedean `[2g, 4g] → [2g, ∞)` Semigroup Propagation**:
for every `g ≥ 1` and every nonarchimedean absolute value `v` on `E`, Alpöge's finite window
condition `FormalIsDisc g v ι μ` (`k ∈ [2g, 4g]`) automatically propagates to **all** pole orders
`k ≥ 2 * g`. -/
theorem formalIsDisc_nonarchimedean_all_poles_ge {F E : Type*} [Field F] [Field E] [Algebra F E]
    {g : ℕ} (hg : 1 ≤ g) {A : Subalgebra F F⸨X⸩}
    {v : AbsoluteValue E ℝ} (hna : IsNonarchimedean v)
    {ι : A →ₐ[F] E⸨X⸩} {μ : E} (hdisc : FormalIsDisc g v ι μ)
    {k : ℕ} (hk : 2 * g ≤ k) :
    ∃ f ∈ Submodule.span E (Set.range ι),
      f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧ ∀ n : ℤ, v (f.coeff n) ≤ 1 := by
  obtain ⟨q, m, hmIcc, hk_eq⟩ := exists_mul_two_mul_genus_add_mem_Icc hg hk
  obtain ⟨f₂g, hf₂g_mem, hf₂g_ord, hf₂g_lc, hf₂g_le⟩ :=
    hdisc.2.2 (2 * g) ⟨le_refl _, by omega⟩
  obtain ⟨fm, hfm_mem, hfm_ord, hfm_lc, hfm_le⟩ := hdisc.2.2 m hmIcc
  have hpow : ∀ r : ℕ,
      (f₂g ^ r) ∈ Submodule.span E (Set.range ι) ∧
      (f₂g ^ r).order = -((r * (2 * g) : ℕ) : ℤ) ∧
      (f₂g ^ r).leadingCoeff = 1 ∧
      ∀ n : ℤ, v ((f₂g ^ r).coeff n) ≤ 1 := by
    intro r
    induction r with
    | zero =>
        refine ⟨span_range_algHom_one_mem ι, by simp, by simp, fun n => ?_⟩
        rw [pow_zero, HahnSeries.coeff_one]
        split_ifs <;> simp
    | succ r ih =>
        obtain ⟨hr_mem, hr_ord, hr_lc, hr_le⟩ := ih
        rw [pow_succ]
        refine ⟨span_range_algHom_mul_mem ι hr_mem hf₂g_mem, ?_, ?_,
          nonarchimedean_laurent_mul_coeff_le_one v hna hr_le hf₂g_le⟩
        · rw [HahnSeries.order_mul_of_ne_zero (by rw [hr_lc, hf₂g_lc, one_mul]; exact one_ne_zero),
            hr_ord, hf₂g_ord]
          push_cast
          ring
        · rw [HahnSeries.leadingCoeff_mul, hr_lc, hf₂g_lc, one_mul]
  obtain ⟨hq_mem, hq_ord, hq_lc, hq_le⟩ := hpow q
  refine ⟨f₂g ^ q * fm, span_range_algHom_mul_mem ι hq_mem hfm_mem, ?_, ?_,
    nonarchimedean_laurent_mul_coeff_le_one v hna hq_le hfm_le⟩
  · rw [HahnSeries.order_mul_of_ne_zero (by rw [hq_lc, hfm_lc, one_mul]; exact one_ne_zero),
      hq_ord, hfm_ord, hk_eq]
    push_cast
    ring
  · rw [HahnSeries.leadingCoeff_mul, hq_lc, hfm_lc, one_mul]

/-! ## 6. All-genus singular `g`-cusp collapse barrier (`¬ BddBelow {h | FormalHeightLe g A h}`) -/

/-- The singular `g`-cusp monomial subalgebra
`A_{cusp, g} = {f ∈ F⸨X⸩ | (∀ n > 0, f.coeff n = 0) ∧ (∀ k ∈ [1, g], f.coeff (-k) = 0)}`
generated by `X^{-(g+1)}, ..., X^{-(2g+1)}`. -/
def cuspSubalgebra (F : Type*) [Field F] (g : ℕ) : Subalgebra F F⸨X⸩ where
  carrier := {f : F⸨X⸩ | (∀ n : ℤ, 0 < n → f.coeff n = 0) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ g → f.coeff (-(k : ℤ)) = 0)}
  mul_mem' {a b} ha hb := by
    have hsupp : ∀ {s : F⸨X⸩},
        ((∀ n : ℤ, 0 < n → s.coeff n = 0) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ g → s.coeff (-(k : ℤ)) = 0)) →
        ∀ m ∈ s.support, m = 0 ∨ m ≤ -((g + 1 : ℕ) : ℤ) := by
      intro s hs m hm
      have hne : s.coeff m ≠ 0 := by simpa using hm
      by_cases hm0 : m = 0
      · exact Or.inl hm0
      · right
        by_contra hgt
        push Not at hgt
        rcases lt_trichotomy m 0 with hneg | rfl | hpos
        · let k : ℕ := (-m).toNat
          have hk1 : 1 ≤ k := by omega
          have hkg : k ≤ g := by omega
          have hm_eq : m = -(k : ℤ) := by omega
          rw [hm_eq] at hne
          exact hne (hs.2 k hk1 hkg)
        · exact hm0 rfl
        · exact hne (hs.1 m hpos)
    constructor
    · intro n hn
      change (a * b).coeff n = 0
      rw [HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ij hij => ?_
      rw [Finset.mem_antidiagonal] at hij
      have hi := hsupp ha ij.1 hij.1
      have hj := hsupp hb ij.2 hij.2.1
      have hsum := hij.2.2
      omega
    · intro k hk1 hkg
      change (a * b).coeff (-(k : ℤ)) = 0
      rw [HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ij hij => ?_
      rw [Finset.mem_antidiagonal] at hij
      have hi := hsupp ha ij.1 hij.1
      have hj := hsupp hb ij.2 hij.2.1
      have hsum := hij.2.2
      omega
  one_mem' := by
    constructor
    · intro n hn
      change (1 : F⸨X⸩).coeff n = 0
      rw [HahnSeries.coeff_one]
      split_ifs with h0
      · omega
      · rfl
    · intro k hk1 _
      change (1 : F⸨X⸩).coeff (-(k : ℤ)) = 0
      rw [HahnSeries.coeff_one]
      split_ifs with h0
      · omega
      · rfl
  add_mem' {a b} ha hb :=
    ⟨fun n hn => by
      change (a + b).coeff n = 0
      rw [HahnSeries.coeff_add, ha.1 n hn, hb.1 n hn, add_zero],
     fun k hk1 hkg => by
      change (a + b).coeff (-(k : ℤ)) = 0
      rw [HahnSeries.coeff_add, ha.2 k hk1 hkg, hb.2 k hk1 hkg, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  algebraMap_mem' r :=
    ⟨fun n hn => by
      rw [algebraMap_laurent_self_coeff]
      split_ifs with h0
      · omega
      · rfl,
     fun k hk1 _ => by
      rw [algebraMap_laurent_self_coeff]
      split_ifs with h0
      · omega
      · rfl⟩

theorem single_neg_mem_cuspSubalgebra {F : Type*} [Field F] {g k : ℕ}
    (hk : g + 1 ≤ k) :
    HahnSeries.single (-(k : ℤ)) (1 : F) ∈ cuspSubalgebra F g := by
  constructor
  · intro n hn
    rw [HahnSeries.coeff_single]
    split_ifs with h0
    · omega
    · rfl
  · intro j hj1 hjg
    rw [HahnSeries.coeff_single]
    split_ifs with h0
    · omega
    · rfl

theorem weierstrassGapSet_cuspSubalgebra (F : Type*) [Field F] (g : ℕ) :
    weierstrassGapSet (cuspSubalgebra F g) = Set.Icc 1 g := by
  ext k
  simp only [weierstrassGapSet, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · intro hgap
    have hk0 : k ≠ 0 := fun h0 =>
      zero_notMem_weierstrassGapSet (cuspSubalgebra F g) (h0 ▸ hgap)
    have hle : k ≤ g := by
      by_contra hgt
      have hmem : HahnSeries.single (-(k : ℤ)) (1 : F) ∈ cuspSubalgebra F g :=
        single_neg_mem_cuspSubalgebra (by omega)
      exact hgap _ hmem (HahnSeries.order_single one_ne_zero)
    exact ⟨by omega, hle⟩
  · rintro ⟨hk1, hkg⟩ f hf hord
    have hf_ne : f ≠ 0 := by
      rintro rfl
      simp [show k ≠ 0 by omega] at hord
    have hcoeff_ne : f.coeff f.order ≠ 0 :=
      fun h0 => hf_ne (HahnSeries.coeff_order_eq_zero.mp h0)
    rw [hord] at hcoeff_ne
    exact hcoeff_ne (hf.2 k hk1 hkg)

/-- For every `g : ℕ`, `cuspSubalgebra F g` satisfies `IsWeierstrassPointedSubalgebra g`. -/
theorem cuspSubalgebra_isWeierstrassPointedSubalgebra (F : Type*) [Field F] (g : ℕ) :
    IsWeierstrassPointedSubalgebra g (cuspSubalgebra F g) := by
  refine ⟨?_, ?_⟩
  · intro f hf
    by_cases hf0 : f = 0
    · subst hf0; simp
    · by_contra hpos
      push Not at hpos
      have hne : f.coeff f.order ≠ 0 :=
        fun h0 => hf0 (HahnSeries.coeff_order_eq_zero.mp h0)
      exact hne (hf.1 f.order hpos)
  · rw [weierstrassGapSet_cuspSubalgebra, Set.encard_Icc, Nat.card_Icc]
    simp

/-! ### Formal Laurent coordinate-rescaling `X ↦ μ X` and all-scale admissibility of `A_{cusp, g}` -/

private noncomputable def laurentScaleFun {F E : Type*} [Field F] [Field E] [Algebra F E]
    {μ : E} (_hμ : μ ≠ 0) (f : F⸨X⸩) : E⸨X⸩ where
  coeff n := μ ^ n * algebraMap F E (f.coeff n)
  isPWO_support' := by
    refine f.isPWO_support.mono ?_
    intro n hn
    simp only [Function.mem_support] at hn ⊢
    exact fun h0 => hn (by simp [h0])

@[simp]
private theorem laurentScaleFun_coeff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {μ : E} (hμ : μ ≠ 0) (f : F⸨X⸩) (n : ℤ) :
    (laurentScaleFun hμ f).coeff n = μ ^ n * algebraMap F E (f.coeff n) := rfl

private theorem laurentScaleFun_support {F E : Type*} [Field F] [Field E] [Algebra F E]
    {μ : E} (hμ : μ ≠ 0) (f : F⸨X⸩) :
    (laurentScaleFun hμ f).support = f.support := by
  ext n
  simp only [HahnSeries.mem_support, laurentScaleFun_coeff]
  constructor
  · exact fun h h0 => h (by simp [h0])
  · intro h
    exact mul_ne_zero (zpow_ne_zero n hμ) (by simpa using h)

/-- The `F`-algebra homomorphism `F⸨X⸩ →ₐ[F] E⸨X⸩` sending `∑ a_n X^n` to `∑ μ^n a_n X^n`. -/
noncomputable def laurentScaleAlgHom {F E : Type*} [Field F] [Field E] [Algebra F E]
    {μ : E} (hμ : μ ≠ 0) : F⸨X⸩ →ₐ[F] E⸨X⸩ where
  toFun := laurentScaleFun hμ
  map_one' := by
    ext n
    simp only [laurentScaleFun_coeff, HahnSeries.coeff_one]
    split_ifs with hn
    · subst hn; simp
    · simp
  map_mul' x y := by
    ext n
    simp only [laurentScaleFun_coeff, HahnSeries.coeff_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun ij _ => ij) ?_ ?_ ?_ ?_
    · intro ij hij
      rw [Finset.mem_antidiagonal] at hij ⊢
      rwa [laurentScaleFun_support hμ x, laurentScaleFun_support hμ y]
    · intro _ _ _ _ h; exact h
    · intro ij hij
      refine ⟨ij, ?_, rfl⟩
      rw [Finset.mem_antidiagonal] at hij ⊢
      rwa [laurentScaleFun_support hμ x, laurentScaleFun_support hμ y] at hij
    · intro ij hij
      rw [Finset.mem_antidiagonal] at hij
      rw [← hij.2.2, zpow_add₀ hμ, map_mul]
      ring
  map_zero' := by
    ext n
    simp
  map_add' x y := by
    ext n
    simp [HahnSeries.coeff_add, map_add, mul_add]
  commutes' r := by
    ext n
    rw [laurentScaleFun_coeff, algebraMap_laurent_self_coeff, algebraMap_laurent_coeff]
    split_ifs with hn
    · subst hn; simp
    · simp

theorem laurentScaleAlgHom_order {F E : Type*} [Field F] [Field E] [Algebra F E]
    {μ : E} (hμ : μ ≠ 0) (f : F⸨X⸩) :
    (laurentScaleAlgHom (F := F) hμ f).order = f.order := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hsf : laurentScaleAlgHom (F := F) hμ f ≠ 0 := by
      intro h0
      apply hf
      rw [← HahnSeries.support_eq_empty_iff, ← laurentScaleFun_support hμ f]
      exact HahnSeries.support_eq_empty_iff.mpr h0
    apply le_antisymm
    · refine HahnSeries.order_le_of_coeff_ne_zero ?_
      have hne : f.coeff f.order ≠ 0 := fun h0 => hf (HahnSeries.coeff_order_eq_zero.mp h0)
      change μ ^ f.order * algebraMap F E (f.coeff f.order) ≠ 0
      exact mul_ne_zero (zpow_ne_zero _ hμ) (by simpa using hne)
    · refine HahnSeries.order_le_of_coeff_ne_zero ?_
      let g := laurentScaleAlgHom (F := F) hμ f
      have hne : g.coeff g.order ≠ 0 := fun h0 => hsf (HahnSeries.coeff_order_eq_zero.mp h0)
      change μ ^ g.order * algebraMap F E (f.coeff g.order) ≠ 0 at hne
      intro h0
      have h0' : f.coeff g.order = 0 := h0
      rw [h0', map_zero, mul_zero] at hne
      exact hne rfl

theorem laurentScaleAlgHom_leadingCoeff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {μ : E} (hμ : μ ≠ 0) (f : F⸨X⸩) :
    (laurentScaleAlgHom (F := F) hμ f).leadingCoeff =
      μ ^ f.order * algebraMap F E f.leadingCoeff := by
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, laurentScaleAlgHom_order hμ f]
  rfl

/-- **All-Scale Admissibility of `cuspSubalgebra F g` for Every `g ≥ 1`**:
for every positive genus `g ≥ 1`, every absolute value `v` on `E`, and **every** `μ ∈ E^\times`,
`FormalIsDisc g v ((laurentScaleAlgHom hμ).comp (cuspSubalgebra F g).val) μ` holds unconditionally. -/
theorem cuspSubalgebra_formalIsDisc_of_ne_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    {g : ℕ} (hg : 1 ≤ g) (v : AbsoluteValue E ℝ) {μ : E} (hμ : μ ≠ 0) :
    FormalIsDisc g v ((laurentScaleAlgHom (F := F) hμ).comp (cuspSubalgebra F g).val) μ := by
  refine ⟨hμ, ?_, ?_⟩
  · intro f
    exact ⟨laurentScaleAlgHom_order hμ f.1, laurentScaleAlgHom_leadingCoeff hμ f.1⟩
  · intro k hk
    have hgk : g + 1 ≤ k := by
      have hk_lo : 2 * g ≤ k := hk.1
      omega
    let w_k : cuspSubalgebra F g :=
      ⟨HahnSeries.single (-(k : ℤ)) (1 : F), single_neg_mem_cuspSubalgebra hgk⟩
    let ι := (laurentScaleAlgHom (F := F) hμ).comp (cuspSubalgebra F g).val
    let f_k : E⸨X⸩ := (μ ^ (k : ℤ)) • ι w_k
    have hf_span : f_k ∈ Submodule.span E (Set.range ι) :=
      Submodule.smul_mem _ (μ ^ (k : ℤ)) (Submodule.subset_span ⟨w_k, rfl⟩)
    have hf_eq : f_k = HahnSeries.single (-(k : ℤ)) (1 : E) := by
      ext n
      change ((μ ^ (k : ℤ)) • laurentScaleFun hμ w_k.1).coeff n =
        (HahnSeries.single (-(k : ℤ)) (1 : E)).coeff n
      rw [HahnSeries.coeff_smul, smul_eq_mul, laurentScaleFun_coeff]
      dsimp [w_k]
      rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
      split_ifs with hn
      · rw [hn, map_one, mul_one, ← zpow_add₀ hμ, add_neg_cancel, zpow_zero]
      · simp
    refine ⟨f_k, hf_span, ?_, ?_, ?_⟩
    · rw [hf_eq, HahnSeries.order_single one_ne_zero]
    · rw [hf_eq, HahnSeries.leadingCoeff_eq, HahnSeries.order_single one_ne_zero,
        HahnSeries.coeff_single_same]
    · intro n
      rw [hf_eq, HahnSeries.coeff_single]
      split_ifs <;> simp

/-- **All-Genus Singular Cusp Collapse Theorem (`g ≥ 1`)**:
for every number field `F`, every positive genus `g ≥ 1`, and **every** real bound `h : ℝ`
(arbitrarily negative), `FormalHeightLe g (cuspSubalgebra F g) h` holds unconditionally. -/
theorem cuspSubalgebra_formalHeightLe_all {F : Type} [Field F] [NumberField F]
    {g : ℕ} (hg : 1 ≤ g) (h : ℝ) :
    FormalHeightLe g (cuspSubalgebra F g) h := by
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (Real.exp (-h)))
  have hN1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
  have hN_exp : Real.exp (-h) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
  have hN_ne : ((N : F)) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by
      have : (1 : ℕ) < N := by exact_mod_cast hN1
      omega)
  refine ⟨F, inferInstance, inferInstance, Algebra.id F,
    (fun _ => (N : F)), (fun _ => (1 : F)), ?_, ?_, ?_, ?_⟩
  · intro v
    exact ⟨(laurentScaleAlgHom hN_ne).comp (cuspSubalgebra F g).val,
      cuspSubalgebra_formalIsDisc_of_ne_zero hg v.1 hN_ne⟩
  · intro w
    exact ⟨(laurentScaleAlgHom one_ne_zero).comp (cuspSubalgebra F g).val,
      cuspSubalgebra_formalIsDisc_of_ne_zero hg w.1 one_ne_zero⟩
  · convert Set.finite_empty
    ext w
    simp
  · have hfin_zero : (∑ᶠ w : FinitePlace F, Real.log (w (1 : F))) = 0 := by
      simp
    have hvN : ∀ v : InfinitePlace F, v (N : F) = (N : ℝ) := by
      intro v
      rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
    have hsum_mult : (∑ v : InfinitePlace F, (v.mult : ℝ)) = (Module.finrank ℚ F : ℝ) := by
      exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := F)
    have hdeg_pos : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by
      have : 0 < Module.finrank ℚ F := Module.finrank_pos
      exact_mod_cast this
    have hlogN_gt : -h < Real.log (N : ℝ) := by
      rw [← Real.log_exp (-h)]
      exact Real.log_lt_log (Real.exp_pos _) hN_exp
    have hlogN_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos hN1
    simp_rw [hvN]
    rw [hfin_zero, add_zero, ← Finset.sum_mul, hsum_mult]
    have hfin_self : @Module.finrank F F _ _ (@Algebra.toModule F F _ _ (Algebra.id F)) = 1 :=
      Module.finrank_self F
    rw [hfin_self, Nat.cast_one, one_mul]
    nlinarith

/-- Consequently, at **every** positive genus `g ≥ 1`, `{h : ℝ | FormalHeightLe g (cuspSubalgebra F g) h}`
(`MilnorWood.HeightLe g`) is unbounded below (`¬ BddBelow`), proving that `Algebra.Smooth F A`
cannot be dropped from `MilnorWood.IsPointedCurve g A` if `MilnorWood.HeightLe g A` is to admit any
finite lower bound. -/
theorem cuspSubalgebra_not_bddBelow_formalHeightLe (F : Type) [Field F] [NumberField F]
    {g : ℕ} (hg : 1 ≤ g) :
    ¬ BddBelow {h : ℝ | FormalHeightLe g (cuspSubalgebra F g) h} := by
  rintro ⟨B, hB⟩
  have hlt : B - 1 < B := by linarith
  exact not_le_of_gt hlt (hB (cuspSubalgebra_formalHeightLe_all hg (B - 1)))

end TruthMines.WeierstrassGapFormalDiscHeights
