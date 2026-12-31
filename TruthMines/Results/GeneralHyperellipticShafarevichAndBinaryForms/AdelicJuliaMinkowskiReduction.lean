module

public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TruthMines.Core.NumberTheory.MinkowskiFractionalIdealAndCovering
public import TruthMines.Results.GeneralHyperellipticShafarevichAndBinaryForms.FourRootCrossRatioSubextension

/-!
# Adelic Julia Root Scales, Cross-Ratio Determinant Identities & Rank-2 `SL₂(𝓞 K)` Reduction

This module develops the unified place-by-place Julia root-scaling theory and the class-number-
and regulator-free rank-2 Minkowski–Voronoi `SL₂(𝓞 K)` lattice reduction over algebraic number
fields `K`:

1. **Unified Multiplicative Place Julia Root Scales (`juliaRootScale`, `mul_prod_juliaRootScale_eq`,
   `juliaPairwiseDet_pow_eq_prod_one_sub_crossRatio`)**:
   For any separable polynomial `F : K[X]` of degree `n ≥ 4` splitting over `G` and any
   multiplicative place norm `abv : G → ℝ` (archimedean or non-archimedean), defines the normalized
   Julia root scale
   `t̃(θ) = |F'(θ)|^{1 / (n - 2)} * |Δ_n(F)|^{-1 / ((2n - 2)(n - 2))}`
   and proves both the exact discriminant product identity
   `|b_n| * ∏_{θ ∈ R} t̃(θ) = |Δ_n(F)|^{1 / (2n - 2)}`
   and the exact cross-ratio determinant identity
   `(|θ₁ - θ₂| / (t̃(θ₁) t̃(θ₂)))^{(n - 1)(n - 2)} = ∏_{θ₃, θ₄ ≠ θ₁, θ₂} |1 - cr(θ₁, θ₂, θ₃, θ₄)|`,
   together with Cramer interpolation of all `n` normalized root linear forms from any distinct pair
   `(θ₁, θ₂)`.
2. **Adelic Voronoi Covering in `mixedSpace K` & Coprime Rank-2 Unimodular `SL₂(𝓞 K)` Completion
   (`exists_ringOfIntegers_mixedSpace_approx`, `exists_sl2_completion_of_balanced_first_col`)**:
   Extends Voronoi cylinder approximation in `mixedEmbedding.euclidean.mixedSpace K` to arbitrary
   adelic archimedean targets and lifts any balanced rank-2 Minkowski pair `(ẽ₁, ẽ₂) ∈ (𝓞 K)²` of
   bounded determinant norm to an explicit matrix `φ ∈ SL₂(𝓞 K)` without class-number or unit-
   regulator dependence.
3. **Sharp `1 / (n - 2)` Archimedean Julia–Minkowski `SL₂(𝓞 K)` Reduction
   (`exists_sl2_archimedean_julia_reduction`)**:
   Combines rank-2 geometry of numbers on `(mixedSpace K)²` with the leading/subleading non-zero
   algebraic-integer norm lower bound (`1 ≤ |N_{K/ℚ}(c_n)|` or `1 ≤ |N_{K/ℚ}(c_{n - 1})|`) to
   establish the sharp `1 / (n - 2)` leading coefficient on `h_K(binaryFormDiscr n F)` under
   `SL₂(𝓞 K)` reduction.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Classical Finset BigOperators NumberField nonZeroDivisors Polynomial ENNReal NNReal
  Matrix
open NumberField Polynomial MeasureTheory
open TruthMines.Core
open TruthMines.Core.NumberTheory
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.HyperellipticEffectiveShafarevich

namespace TruthMines.GeneralHyperellipticShafarevichAndBinaryForms

universe u

/-! ## Section 1: Unified Julia Root Scales, Cross-Ratio Determinants & Cramer Interpolation -/

/-- Unified multiplicative place-norm axioms on a field `G`, satisfied simultaneously by complex
embeddings `z ↦ ‖σ z‖`, archimedean places `w : InfinitePlace G`, non-archimedean places
`u : FinitePlace G`, and `v`-adic algebraic-closure embeddings `z ↦ ‖ι_v z‖`. -/
structure IsMulPlaceNorm {G : Type*} [Field G] (abv : G → ℝ) : Prop where
  nonneg : ∀ x : G, 0 ≤ abv x
  eq_zero_iff : ∀ x : G, abv x = 0 ↔ x = 0
  map_one : abv 1 = 1
  map_neg_one : abv (-1) = 1
  map_mul : ∀ x y : G, abv (x * y) = abv x * abv y

namespace IsMulPlaceNorm

variable {G : Type*} [Field G] {abv : G → ℝ}

lemma map_zero (h : IsMulPlaceNorm abv) : abv 0 = 0 :=
  (h.eq_zero_iff 0).mpr rfl

lemma pos_of_ne_zero (h : IsMulPlaceNorm abv) {x : G} (hx : x ≠ 0) : 0 < abv x :=
  lt_of_le_of_ne (h.nonneg x) fun h0 => hx ((h.eq_zero_iff x).mp h0.symm)

lemma map_neg (h : IsMulPlaceNorm abv) (x : G) : abv (-x) = abv x := by
  have hrw : -x = (-1 : G) * x := by ring
  rw [hrw, h.map_mul, h.map_neg_one, one_mul]

lemma map_sub_comm (h : IsMulPlaceNorm abv) (x y : G) : abv (x - y) = abv (y - x) := by
  have hrw : x - y = -(y - x) := by ring
  rw [hrw, h.map_neg]

lemma map_pow (h : IsMulPlaceNorm abv) (x : G) : ∀ m : ℕ, abv (x ^ m) = (abv x) ^ m
  | 0 => by rw [pow_zero, pow_zero, h.map_one]
  | m + 1 => by rw [pow_succ, pow_succ, h.map_mul, h.map_pow x m]

lemma map_inv (h : IsMulPlaceNorm abv) (x : G) : abv (x⁻¹) = (abv x)⁻¹ := by
  by_cases hx : x = 0
  · rw [hx, inv_zero, h.map_zero, inv_zero]
  · have hpos : 0 < abv x := h.pos_of_ne_zero hx
    apply mul_left_cancel₀ hpos.ne'
    rw [← h.map_mul, mul_inv_cancel₀ hx, h.map_one, mul_inv_cancel₀ hpos.ne']

lemma map_div (h : IsMulPlaceNorm abv) (x y : G) : abv (x / y) = abv x / abv y := by
  rw [div_eq_mul_inv, h.map_mul, h.map_inv, ← div_eq_mul_inv]

lemma map_prod {ι : Type*} (h : IsMulPlaceNorm abv) (s : Finset ι) (f : ι → G) :
    abv (∏ i ∈ s, f i) = ∏ i ∈ s, abv (f i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, h.map_one]
  | cons a t _ ih => rw [Finset.prod_cons, Finset.prod_cons, h.map_mul, ih]

lemma of_ringHom_normedField {E : Type*} [NormedField E] (ψ : G →+* E) :
    IsMulPlaceNorm (fun x : G => ‖ψ x‖) where
  nonneg x := norm_nonneg (ψ x)
  eq_zero_iff x := by rw [norm_eq_zero, map_eq_zero]
  map_one := by rw [RingHom.map_one, norm_one]
  map_neg_one := by rw [RingHom.map_neg, RingHom.map_one, norm_neg, norm_one]
  map_mul x y := by rw [RingHom.map_mul, norm_mul]

lemma of_infinitePlace [NumberField G] (w : InfinitePlace G) :
    IsMulPlaceNorm (fun x : G => w x) where
  nonneg x := apply_nonneg w x
  eq_zero_iff x := by
    constructor
    · intro h0
      by_contra hx
      exact (InfinitePlace.pos_iff.mpr hx).ne' h0
    · rintro rfl; exact _root_.map_zero w
  map_one := _root_.map_one w
  map_neg_one := by
    have hneg : w (-1 : G) = w (1 : G) := w.1.map_neg 1
    rw [hneg, _root_.map_one]
  map_mul x y := _root_.map_mul w x y

lemma of_finitePlace [NumberField G] (u : FinitePlace G) :
    IsMulPlaceNorm (fun x : G => u x) where
  nonneg x := apply_nonneg u x
  eq_zero_iff x := by
    constructor
    · intro h0
      by_contra hx
      exact (FinitePlace.pos_iff.mpr hx).ne' h0
    · rintro rfl; exact _root_.map_zero u
  map_one := _root_.map_one u
  map_neg_one := by rw [map_neg_eq_map, _root_.map_one]
  map_mul x y := _root_.map_mul u x y

end IsMulPlaceNorm

/-- Exact factorization of `binaryFormDiscr n F` into the product of derivative values at all `n`
roots of `F` over an extension `G` where `F` splits:
`φ (binaryFormDiscr n F) * (φ (F.coeff n)) ^ n = (-1)^(n(n-1)/2) * (φ (F.coeff n))^(2n - 2) * ∏ θ ∈ R, (F.map φ).derivative.eval θ`. -/
lemma binaryFormDiscr_mul_pow_eq_prod_derivative_eval
    {K G : Type*} [Field K] [CharZero K] [Field G] [Algebra K G]
    {n : ℕ} (hn2 : 2 ≤ n) {F : K[X]} (hF_deg : F.natDegree = n)
    (hF_sep : F.Separable) (hsp : (F.map (algebraMap K G)).Splits) :
    let φ := algebraMap K G
    let R := (F.map φ).roots.toFinset
    φ (binaryFormDiscr n F) * (φ (F.coeff n)) ^ n =
      (-1 : G) ^ (n * (n - 1) / 2) * (φ (F.coeff n)) ^ (2 * n - 2) *
        ∏ θ ∈ R, (F.map φ).derivative.eval θ := by
  intro φ R
  have hF0 : F ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hF_deg; omega
  have hF_top : F.coeff n ≠ 0 := by rw [← hF_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hF0
  have hnodup : (F.map φ).roots.Nodup := Polynomial.nodup_roots hF_sep.map
  have hdeg_G : (F.map φ).natDegree = n :=
    (F.natDegree_map_eq_of_injective φ.injective).trans hF_deg
  have hcard_R : R.card = n := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hdeg_G]
  let F_mon : K[X] := C ((F.coeff n)⁻¹) * F
  have hF_mon : F_mon.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff,
      Polynomial.natDegree_C_mul (inv_ne_zero hF_top), hF_deg]
    dsimp only [F_mon]; rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hF_top]
  have hper_root :
      ∀ θ ∈ R,
        (F.map φ).derivative.eval θ =
          φ (F.coeff n) * ∏ β ∈ R.erase θ, (θ - β) := by
    intro θ hθ
    have hF_mon_sp : (F_mon.map φ).Splits := by
      dsimp only [F_mon]; rw [Polynomial.map_mul, Polynomial.map_C]
      exact Polynomial.Splits.mul (Polynomial.Splits.C _) hsp
    have hnd_mon : (F_mon.map φ).roots.Nodup := by
      dsimp only [F_mon]
      rw [Polynomial.map_mul, Polynomial.map_C,
        Polynomial.roots_C_mul _ ((map_ne_zero φ).mpr (inv_ne_zero hF_top))]
      exact hnodup
    have hr_mon : (F_mon.map φ).roots = (F.map φ).roots := by
      dsimp only [F_mon]
      rw [Polynomial.map_mul, Polynomial.map_C,
        Polynomial.roots_C_mul _ ((map_ne_zero φ).mpr (inv_ne_zero hF_top))]
    have hθ_roots : θ ∈ (F_mon.map φ).roots := by
      rw [hr_mon]; exact Multiset.mem_toFinset.mp hθ
    have hev_mon := hF_mon_sp.eval_root_derivative (hF_mon.map φ) hθ_roots
    have her_eq : ((F_mon.map φ).roots.erase θ).toFinset = R.erase θ := by
      rw [hr_mon]
      ext x
      rw [Multiset.mem_toFinset, Finset.mem_erase, Multiset.mem_toFinset]
      exact hnodup.mem_erase_iff
    have hprod_er :
        (((F_mon.map φ).roots.erase θ).map fun a => θ - a).prod =
          ∏ β ∈ R.erase θ, (θ - β) := by
      rw [← her_eq]
      have hrec : ∀ (s : Multiset G), s.Nodup →
          (s.map fun a => θ - a).prod = ∏ x ∈ s.toFinset, (θ - x) := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          obtain ⟨ha, ht⟩ := Multiset.nodup_cons.mp hs
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.toFinset_cons,
            Finset.prod_insert (Multiset.mem_toFinset.not.mpr ha), ih ht]
      exact hrec _ (hnd_mon.erase θ)
    rw [hprod_er] at hev_mon
    have hFeq : F.map φ = C (φ (F.coeff n)) * F_mon.map φ := by
      have h1 : F = C (F.coeff n) * F_mon := by
        dsimp only [F_mon]
        rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hF_top, Polynomial.C_1, one_mul]
      have hm := congrArg (Polynomial.map φ) h1
      rwa [Polynomial.map_mul, Polynomial.map_C] at hm
    rw [hFeq, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, hev_mon]
  have hdiscr := binaryFormDiscr_eq_prod_root_diffs (L := G) (by omega) hF_deg hF_sep hsp
  dsimp only at hdiscr
  rw [Finset.prod_congr rfl hper_root, Finset.prod_mul_distrib, Finset.prod_const, hcard_R, hdiscr]
  ring

/-- Per-root derivative expansion `(F.map φ).derivative.eval θ = φ (F.coeff n) * ∏ β ∈ R.erase θ, (θ - β)`
and place-norm discriminant identity `abv (φ (binaryFormDiscr n F)) = (abv (φ (F.coeff n)))^(n - 2) * ∏ θ ∈ R, abv ((F.map φ).derivative.eval θ)`. -/
lemma abv_binaryFormDiscr_eq_pow_mul_prod_derivative
    {K G : Type*} [Field K] [CharZero K] [Field G] [Algebra K G]
    {abv : G → ℝ} (habv : IsMulPlaceNorm abv)
    {n : ℕ} (hn2 : 2 ≤ n) {F : K[X]} (hF_deg : F.natDegree = n)
    (hF_sep : F.Separable) (hsp : (F.map (algebraMap K G)).Splits) :
    let φ := algebraMap K G
    let R := (F.map φ).roots.toFinset
    abv (φ (binaryFormDiscr n F)) =
      (abv (φ (F.coeff n))) ^ (n - 2) * ∏ θ ∈ R, abv ((F.map φ).derivative.eval θ) ∧
    ∀ θ ∈ R, abv ((F.map φ).derivative.eval θ) =
      abv (φ (F.coeff n)) * ∏ β ∈ R.erase θ, abv (θ - β) := by
  intro φ R
  have hF0 : F ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hF_deg; omega
  have hF_top : F.coeff n ≠ 0 := by rw [← hF_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hF0
  have hbn_pos : 0 < abv (φ (F.coeff n)) := habv.pos_of_ne_zero ((map_ne_zero φ).mpr hF_top)
  have hid := binaryFormDiscr_mul_pow_eq_prod_derivative_eval hn2 hF_deg hF_sep hsp
  dsimp only at hid
  have habv_id := congrArg abv hid
  rw [habv.map_mul, habv.map_pow, habv.map_mul, habv.map_mul, habv.map_pow, habv.map_neg_one,
    one_pow, one_mul, habv.map_pow, habv.map_prod] at habv_id
  have hpow_split :
      (abv (φ (F.coeff n))) ^ (2 * n - 2) =
        (abv (φ (F.coeff n))) ^ n * (abv (φ (F.coeff n))) ^ (n - 2) := by
    rw [← pow_add, show n + (n - 2) = 2 * n - 2 by omega]
  rw [hpow_split] at habv_id
  have hfirst :
      abv (φ (binaryFormDiscr n F)) =
        (abv (φ (F.coeff n))) ^ (n - 2) * ∏ θ ∈ R, abv ((F.map φ).derivative.eval θ) :=
    mul_left_cancel₀ (pow_pos hbn_pos n).ne' (by linear_combination habv_id)
  refine ⟨hfirst, fun θ hθ => ?_⟩
  have hnodup : (F.map φ).roots.Nodup := Polynomial.nodup_roots hF_sep.map
  let F_mon : K[X] := C ((F.coeff n)⁻¹) * F
  have hF_mon : F_mon.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff,
      Polynomial.natDegree_C_mul (inv_ne_zero hF_top), hF_deg]
    dsimp only [F_mon]; rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hF_top]
  have hF_mon_sp : (F_mon.map φ).Splits := by
    dsimp only [F_mon]; rw [Polynomial.map_mul, Polynomial.map_C]
    exact Polynomial.Splits.mul (Polynomial.Splits.C _) hsp
  have hnd_mon : (F_mon.map φ).roots.Nodup := by
    dsimp only [F_mon]
    rw [Polynomial.map_mul, Polynomial.map_C,
      Polynomial.roots_C_mul _ ((map_ne_zero φ).mpr (inv_ne_zero hF_top))]
    exact hnodup
  have hr_mon : (F_mon.map φ).roots = (F.map φ).roots := by
    dsimp only [F_mon]
    rw [Polynomial.map_mul, Polynomial.map_C,
      Polynomial.roots_C_mul _ ((map_ne_zero φ).mpr (inv_ne_zero hF_top))]
  have hθ_roots : θ ∈ (F_mon.map φ).roots := by
    rw [hr_mon]; exact Multiset.mem_toFinset.mp hθ
  have hev_mon := hF_mon_sp.eval_root_derivative (hF_mon.map φ) hθ_roots
  have her_eq : ((F_mon.map φ).roots.erase θ).toFinset = R.erase θ := by
    rw [hr_mon]
    ext x
    rw [Multiset.mem_toFinset, Finset.mem_erase, Multiset.mem_toFinset]
    exact hnodup.mem_erase_iff
  have hprod_er :
      (((F_mon.map φ).roots.erase θ).map fun a => θ - a).prod =
        ∏ β ∈ R.erase θ, (θ - β) := by
    rw [← her_eq]
    have hrec : ∀ (s : Multiset G), s.Nodup →
        (s.map fun a => θ - a).prod = ∏ x ∈ s.toFinset, (θ - x) := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        obtain ⟨ha, ht⟩ := Multiset.nodup_cons.mp hs
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.toFinset_cons,
          Finset.prod_insert (Multiset.mem_toFinset.not.mpr ha), ih ht]
    exact hrec _ (hnd_mon.erase θ)
  rw [hprod_er] at hev_mon
  have hFeq : F.map φ = C (φ (F.coeff n)) * F_mon.map φ := by
    have h1 : F = C (F.coeff n) * F_mon := by
      dsimp only [F_mon]
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hF_top, Polynomial.C_1, one_mul]
    have hm := congrArg (Polynomial.map φ) h1
    rwa [Polynomial.map_mul, Polynomial.map_C] at hm
  rw [hFeq, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, hev_mon,
    habv.map_mul, habv.map_prod]

/-- Normalized Julia root scale `t̃(θ) = |F'(θ)|^{1 / (n - 2)} * |Δ_n(F)|^{-1 / ((2n - 2)(n - 2))}`
associated to a root `θ` of a degree-`n` polynomial `F : K[X]` under a multiplicative place norm
`abv : G → ℝ`. -/
def juliaRootScale {K G : Type*} [Field K] [Field G] [Algebra K G]
    (abv : G → ℝ) (n : ℕ) (F : K[X]) (θ : G) : ℝ :=
  (abv ((F.map (algebraMap K G)).derivative.eval θ)) ^ ((1 : ℝ) / ((n : ℝ) - 2)) *
    (abv (algebraMap K G (binaryFormDiscr n F))) ^
      (-(1 : ℝ) / ((2 * (n : ℝ) - 2) * ((n : ℝ) - 2)))

/-- Pairwise determinant `|θ₁ - θ₂| / (t̃(θ₁) * t̃(θ₂))` of the two normalized Julia root linear
forms attached to `θ₁` and `θ₂`. -/
def juliaPairwiseDet {K G : Type*} [Field K] [Field G] [Algebra K G]
    (abv : G → ℝ) (n : ℕ) (F : K[X]) (θ₁ θ₂ : G) : ℝ :=
  abv (θ₁ - θ₂) / (juliaRootScale abv n F θ₁ * juliaRootScale abv n F θ₂)

lemma juliaRootScale_pos
    {K G : Type*} [Field K] [CharZero K] [Field G] [Algebra K G]
    {abv : G → ℝ} (habv : IsMulPlaceNorm abv)
    {n : ℕ} (hn3 : 3 ≤ n) {F : K[X]} (hF_deg : F.natDegree = n)
    (hF_discr : binaryFormDiscr n F ≠ 0) (hsp : (F.map (algebraMap K G)).Splits)
    {θ : G} (hθ : θ ∈ (F.map (algebraMap K G)).roots.toFinset) :
    0 < juliaRootScale abv n F θ := by
  let φ := algebraMap K G
  have hsep : F.Separable := separable_of_binaryFormDiscr_ne_zero (by omega) hF_deg hF_discr
  obtain ⟨_, hper⟩ := abv_binaryFormDiscr_eq_pow_mul_prod_derivative habv (by omega) hF_deg hsep hsp
  have hF0 : F ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hF_deg; omega
  have hF_top : F.coeff n ≠ 0 := by rw [← hF_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hF0
  have hderiv_pos : 0 < abv ((F.map φ).derivative.eval θ) := by
    rw [hper θ hθ]
    refine mul_pos (habv.pos_of_ne_zero ((map_ne_zero φ).mpr hF_top)) ?_
    refine Finset.prod_pos fun β hβ => ?_
    exact habv.pos_of_ne_zero (sub_ne_zero.mpr (Finset.mem_erase.mp hβ).1.symm)
  have hΔ_pos : 0 < abv (φ (binaryFormDiscr n F)) :=
    habv.pos_of_ne_zero ((map_ne_zero φ).mpr hF_discr)
  unfold juliaRootScale
  exact mul_pos (Real.rpow_pos_of_pos hderiv_pos _) (Real.rpow_pos_of_pos hΔ_pos _)

/-- **Exact Julia Root-Scale Product Identity**:
For every degree `n ≥ 3` polynomial `F : K[X]` (`F.natDegree = n`, `binaryFormDiscr n F ≠ 0`)
splitting over `G` and every `habv : IsMulPlaceNorm abv`,
`abv (φ (F.coeff n)) * ∏ θ ∈ R, juliaRootScale abv n F θ = (abv (φ (binaryFormDiscr n F))) ^ (1 / (2n - 2))`. -/
theorem mul_prod_juliaRootScale_eq
    {K G : Type*} [Field K] [CharZero K] [Field G] [Algebra K G]
    {abv : G → ℝ} (habv : IsMulPlaceNorm abv)
    {n : ℕ} (hn3 : 3 ≤ n) {F : K[X]} (hF_deg : F.natDegree = n)
    (hF_discr : binaryFormDiscr n F ≠ 0) (hsp : (F.map (algebraMap K G)).Splits) :
    let φ := algebraMap K G
    let R := (F.map φ).roots.toFinset
    abv (φ (F.coeff n)) * (∏ θ ∈ R, juliaRootScale abv n F θ) =
      (abv (φ (binaryFormDiscr n F))) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) := by
  intro φ R
  have hsep : F.Separable := separable_of_binaryFormDiscr_ne_zero (by omega) hF_deg hF_discr
  have hnodup : (F.map φ).roots.Nodup := Polynomial.nodup_roots hsep.map
  have hdeg_G : (F.map φ).natDegree = n :=
    (F.natDegree_map_eq_of_injective φ.injective).trans hF_deg
  have hcard_R : R.card = n := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hdeg_G]
  obtain ⟨hΔ_eq, hper⟩ :=
    abv_binaryFormDiscr_eq_pow_mul_prod_derivative habv (by omega) hF_deg hsep hsp
  have hF0 : F ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hF_deg; omega
  have hF_top : F.coeff n ≠ 0 := by rw [← hF_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hF0
  have hbn_pos : 0 < abv (φ (F.coeff n)) := habv.pos_of_ne_zero ((map_ne_zero φ).mpr hF_top)
  have hΔ_pos : 0 < abv (φ (binaryFormDiscr n F)) :=
    habv.pos_of_ne_zero ((map_ne_zero φ).mpr hF_discr)
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have h2n2_pos : (0 : ℝ) < 2 * (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  unfold juliaRootScale
  have hprod_rpow :
      (∏ θ ∈ R, (abv ((F.map φ).derivative.eval θ)) ^ ((1 : ℝ) / ((n : ℝ) - 2))) =
        (∏ θ ∈ R, abv ((F.map φ).derivative.eval θ)) ^ ((1 : ℝ) / ((n : ℝ) - 2)) :=
    Real.finsetProd_rpow R (fun θ => abv ((F.map φ).derivative.eval θ))
      (fun θ _ => habv.nonneg _) ((1 : ℝ) / ((n : ℝ) - 2))
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_R, hprod_rpow,
    ← Real.rpow_natCast _ n, ← Real.rpow_mul hΔ_pos.le]
  have hprod_deriv :
      ∏ θ ∈ R, abv ((F.map φ).derivative.eval θ) =
        abv (φ (binaryFormDiscr n F)) / (abv (φ (F.coeff n))) ^ (n - 2) := by
    rw [eq_div_iff (pow_pos hbn_pos _).ne', mul_comm]
    exact hΔ_eq.symm
  have hbn_pow :
      ((abv (φ (F.coeff n))) ^ (n - 2)) ^ ((1 : ℝ) / ((n : ℝ) - 2)) = abv (φ (F.coeff n)) := by
    rw [← Real.rpow_natCast (abv (φ (F.coeff n))) (n - 2), ← Real.rpow_mul hbn_pos.le,
      Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat, mul_one_div_cancel hn2_pos.ne',
      Real.rpow_one]
  rw [hprod_deriv, Real.div_rpow hΔ_pos.le (pow_nonneg hbn_pos.le _), hbn_pow, ← mul_assoc,
    mul_div_cancel₀ _ hbn_pos.ne', ← Real.rpow_add hΔ_pos]
  congr 1
  rw [eq_div_iff h2n2_pos.ne']
  have hclear :
      ((1 : ℝ) / ((n : ℝ) - 2) +
          -(1 : ℝ) / ((2 * (n : ℝ) - 2) * ((n : ℝ) - 2)) * (n : ℝ)) *
        ((2 * (n : ℝ) - 2) * ((n : ℝ) - 2)) =
      (n : ℝ) - 2 := by
    rw [add_mul, one_div_mul_eq_div, mul_div_cancel_right₀ _ hn2_pos.ne',
      mul_right_comm, div_mul_cancel₀ _ (mul_ne_zero h2n2_pos.ne' hn2_pos.ne')]
    ring
  apply mul_right_cancel₀ hn2_pos.ne'
  linear_combination hclear

/-- **Exact Julia Pairwise-Determinant Cross-Ratio Identity**:
For every degree `n ≥ 4` polynomial `F : K[X]` (`F.natDegree = n`, `binaryFormDiscr n F ≠ 0`)
splitting over `G`, every `habv : IsMulPlaceNorm abv`, and every distinct pair of roots
`θ₁ ≠ θ₂` in `R = (F.map (algebraMap K G)).roots.toFinset`,
`(juliaPairwiseDet abv n F θ₁ θ₂) ^ ((n - 1) * (n - 2)) = ∏ θ₃ ∈ (R.erase θ₁).erase θ₂, ∏ θ₄ ∈ ((R.erase θ₁).erase θ₂).erase θ₃, abv (1 - fourRootCrossRatio θ₁ θ₂ θ₃ θ₄)`. -/
theorem juliaPairwiseDet_pow_eq_prod_one_sub_crossRatio
    {K G : Type*} [Field K] [CharZero K] [Field G] [Algebra K G]
    {abv : G → ℝ} (habv : IsMulPlaceNorm abv)
    {n : ℕ} (hn4 : 4 ≤ n) {F : K[X]} (hF_deg : F.natDegree = n)
    (hF_discr : binaryFormDiscr n F ≠ 0) (hsp : (F.map (algebraMap K G)).Splits)
    {θ₁ θ₂ : G} (hθ₁ : θ₁ ∈ (F.map (algebraMap K G)).roots.toFinset)
    (hθ₂ : θ₂ ∈ (F.map (algebraMap K G)).roots.toFinset) (h12 : θ₁ ≠ θ₂) :
    let R := (F.map (algebraMap K G)).roots.toFinset
    let U := (R.erase θ₁).erase θ₂
    (juliaPairwiseDet abv n F θ₁ θ₂) ^ ((n - 1) * (n - 2)) =
      ∏ θ₃ ∈ U, ∏ θ₄ ∈ U.erase θ₃, abv (1 - fourRootCrossRatio θ₁ θ₂ θ₃ θ₄) := by
  intro R U
  let φ := algebraMap K G
  have hsep : F.Separable := separable_of_binaryFormDiscr_ne_zero (by omega) hF_deg hF_discr
  have hnodup : (F.map φ).roots.Nodup := Polynomial.nodup_roots hsep.map
  have hdeg_G : (F.map φ).natDegree = n :=
    (F.natDegree_map_eq_of_injective φ.injective).trans hF_deg
  have hcard_R : R.card = n := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hdeg_G]
  have hθ₂_er1 : θ₂ ∈ R.erase θ₁ := Finset.mem_erase.mpr ⟨h12.symm, hθ₂⟩
  have hθ₁_er2 : θ₁ ∈ R.erase θ₂ := Finset.mem_erase.mpr ⟨h12, hθ₁⟩
  have hcard_U : U.card = n - 2 := by
    dsimp only [U]
    rw [Finset.card_erase_of_mem hθ₂_er1, Finset.card_erase_of_mem hθ₁, hcard_R]
    omega
  obtain ⟨_, hper⟩ :=
    abv_binaryFormDiscr_eq_pow_mul_prod_derivative habv (by omega) hF_deg hsep hsp
  have hF0 : F ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hF_deg; omega
  have hF_top : F.coeff n ≠ 0 := by rw [← hF_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hF0
  let B : ℝ := abv (φ (F.coeff n))
  let D12 : ℝ := abv (θ₁ - θ₂)
  let P1 : ℝ := ∏ γ ∈ U, abv (θ₁ - γ)
  let P2 : ℝ := ∏ γ ∈ U, abv (θ₂ - γ)
  let PU : ℝ := ∏ γ ∈ U, ∏ δ ∈ U.erase γ, abv (γ - δ)
  let Δ_abv : ℝ := abv (φ (binaryFormDiscr n F))
  have hB_pos : 0 < B := habv.pos_of_ne_zero ((map_ne_zero φ).mpr hF_top)
  have hD12_pos : 0 < D12 := habv.pos_of_ne_zero (sub_ne_zero.mpr h12)
  have hU_ne1 : ∀ γ ∈ U, θ₁ ≠ γ := fun γ hγ =>
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase hγ)).1.symm
  have hU_ne2 : ∀ γ ∈ U, θ₂ ≠ γ := fun γ hγ => (Finset.mem_erase.mp hγ).1.symm
  have hP1_pos : 0 < P1 :=
    Finset.prod_pos fun γ hγ => habv.pos_of_ne_zero (sub_ne_zero.mpr (hU_ne1 γ hγ))
  have hP2_pos : 0 < P2 :=
    Finset.prod_pos fun γ hγ => habv.pos_of_ne_zero (sub_ne_zero.mpr (hU_ne2 γ hγ))
  have hPU_pos : 0 < PU :=
    Finset.prod_pos fun γ _ => Finset.prod_pos fun δ hδ =>
      habv.pos_of_ne_zero (sub_ne_zero.mpr (Finset.mem_erase.mp hδ).1.symm)
  have hΔ_pos : 0 < Δ_abv := habv.pos_of_ne_zero ((map_ne_zero φ).mpr hF_discr)
  -- Express `d_θ₁`, `d_θ₂`, and `Δ_abv` in terms of `B`, `D12`, `P1`, `P2`, `PU`
  have hd1_eq : abv ((F.map φ).derivative.eval θ₁) = B * D12 * P1 := by
    rw [hper θ₁ hθ₁, ← Finset.mul_prod_erase (R.erase θ₁) _ hθ₂_er1]
    dsimp only [B, D12, P1, U]; ring
  have hd2_eq : abv ((F.map φ).derivative.eval θ₂) = B * D12 * P2 := by
    have her_eq : (R.erase θ₂).erase θ₁ = U := by
      ext x
      simp only [U, Finset.mem_erase, and_left_comm]
    rw [hper θ₂ hθ₂, ← Finset.mul_prod_erase (R.erase θ₂) _ hθ₁_er2, her_eq,
      habv.map_sub_comm θ₂ θ₁]
    dsimp only [B, D12, P2]; ring
  have hΔ_decomp :
      Δ_abv = B ^ (2 * (n - 1)) * D12 ^ 2 * P1 ^ 2 * P2 ^ 2 * PU := by
    have hdiscr_G := binaryFormDiscr_eq_prod_root_diffs (L := G) (by omega) hF_deg hsep hsp
    dsimp only at hdiscr_G
    have habv_d := congrArg abv hdiscr_G
    rw [habv.map_mul, habv.map_mul, habv.map_pow, habv.map_neg_one, one_pow, one_mul,
      habv.map_pow, habv.map_prod] at habv_d
    change Δ_abv = B ^ (2 * n - 2) * ∏ α ∈ R, abv (∏ β ∈ R.erase α, (α - β)) at habv_d
    have hinner :
        (∏ α ∈ R, abv (∏ β ∈ R.erase α, (α - β))) =
          D12 ^ 2 * P1 ^ 2 * P2 ^ 2 * PU := by
      have hrw1 :
          (∏ α ∈ R, abv (∏ β ∈ R.erase α, (α - β))) =
            ∏ α ∈ R, ∏ β ∈ R.erase α, abv (α - β) :=
        Finset.prod_congr rfl fun α _ => habv.map_prod _ _
      have hsplit_outer :
          (∏ α ∈ R, ∏ β ∈ R.erase α, abv (α - β)) =
            (∏ β ∈ R.erase θ₁, abv (θ₁ - β)) *
              ((∏ β ∈ R.erase θ₂, abv (θ₂ - β)) *
                ∏ γ ∈ U, ∏ β ∈ R.erase γ, abv (γ - β)) := by
        rw [← Finset.mul_prod_erase R (fun α => ∏ β ∈ R.erase α, abv (α - β)) hθ₁,
          ← Finset.mul_prod_erase (R.erase θ₁) (fun α => ∏ β ∈ R.erase α, abv (α - β)) hθ₂_er1]
      have h_at1 : (∏ β ∈ R.erase θ₁, abv (θ₁ - β)) = D12 * P1 :=
        (Finset.mul_prod_erase (R.erase θ₁) (fun β => abv (θ₁ - β)) hθ₂_er1).symm
      have h_at2 : (∏ β ∈ R.erase θ₂, abv (θ₂ - β)) = D12 * P2 := by
        have her_eq : (R.erase θ₂).erase θ₁ = U := by
          ext x; simp only [U, Finset.mem_erase, and_left_comm]
        rw [← Finset.mul_prod_erase (R.erase θ₂) (fun β => abv (θ₂ - β)) hθ₁_er2, her_eq,
          habv.map_sub_comm θ₂ θ₁]
      have h_atU :
          (∏ γ ∈ U, ∏ β ∈ R.erase γ, abv (γ - β)) = P1 * P2 * PU := by
        have hper_γ :
            ∀ γ ∈ U,
              (∏ β ∈ R.erase γ, abv (γ - β)) =
                abv (θ₁ - γ) * (abv (θ₂ - γ) * ∏ δ ∈ U.erase γ, abv (γ - δ)) := by
          intro γ hγ
          have h1_in : θ₁ ∈ R.erase γ :=
            Finset.mem_erase.mpr ⟨hU_ne1 γ hγ, hθ₁⟩
          have h2_in : θ₂ ∈ (R.erase γ).erase θ₁ :=
            Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨hU_ne2 γ hγ, hθ₂⟩⟩
          have her_U : ((R.erase γ).erase θ₁).erase θ₂ = U.erase γ := by
            ext x; simp only [U, Finset.mem_erase]; tauto
          rw [← Finset.mul_prod_erase (R.erase γ) _ h1_in,
            ← Finset.mul_prod_erase ((R.erase γ).erase θ₁) _ h2_in,
            her_U, habv.map_sub_comm γ θ₁, habv.map_sub_comm γ θ₂]
        rw [Finset.prod_congr rfl hper_γ, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        dsimp only [P1, P2, PU]; ring
      rw [hrw1, hsplit_outer, h_at1, h_at2, h_atU]; ring
    rw [habv_d, hinner, show 2 * n - 2 = 2 * (n - 1) by omega]
    ring
  -- Express the RHS cross-ratio product in terms of `D12`, `P1`, `P2`, `PU`
  have hrhs_eq :
      (∏ θ₃ ∈ U, ∏ θ₄ ∈ U.erase θ₃, abv (1 - fourRootCrossRatio θ₁ θ₂ θ₃ θ₄)) =
        (D12 ^ ((n - 2) * (n - 3)) * PU) / (P1 ^ (n - 3) * P2 ^ (n - 3)) := by
    have hper_pair :
        ∀ γ ∈ U,
          (∏ δ ∈ U.erase γ, abv (1 - fourRootCrossRatio θ₁ θ₂ γ δ)) =
            (D12 ^ (n - 3) * ∏ δ ∈ U.erase γ, abv (γ - δ)) /
              ((P1 / abv (θ₁ - γ)) * (abv (θ₂ - γ)) ^ (n - 3)) := by
      intro γ hγ
      have hcard_er : (U.erase γ).card = n - 3 := by
        rw [Finset.card_erase_of_mem hγ, hcard_U]; omega
      have hterm :
          ∀ δ ∈ U.erase γ,
            abv (1 - fourRootCrossRatio θ₁ θ₂ γ δ) =
              (D12 * abv (γ - δ)) / (abv (θ₁ - δ) * abv (θ₂ - γ)) := by
        intro δ hδ
        have hδU : δ ∈ U := Finset.mem_of_mem_erase hδ
        rw [one_sub_fourRootCrossRatio (hU_ne1 δ hδU) (hU_ne2 γ hγ), habv.map_div,
          habv.map_mul, habv.map_mul, habv.map_sub_comm γ θ₂]
      have hP1_er :
          (∏ δ ∈ U.erase γ, abv (θ₁ - δ)) = P1 / abv (θ₁ - γ) := by
        have hpos_1γ : 0 < abv (θ₁ - γ) :=
          habv.pos_of_ne_zero (sub_ne_zero.mpr (hU_ne1 γ hγ))
        rw [eq_div_iff hpos_1γ.ne', mul_comm]
        exact Finset.mul_prod_erase U (fun x => abv (θ₁ - x)) hγ
      rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, hcard_er, hP1_er]
    rw [Finset.prod_congr rfl hper_pair, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_const, hcard_U, ← pow_mul, Finset.prod_pow]
    have hP1_div :
        (∏ γ ∈ U, (P1 / abv (θ₁ - γ))) = P1 ^ (n - 3) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, hcard_U]
      change P1 ^ (n - 2) / P1 = P1 ^ (n - 3)
      rw [div_eq_iff hP1_pos.ne', ← pow_succ, show n - 3 + 1 = n - 2 by omega]
    rw [hP1_div, Nat.mul_comm (n - 3) (n - 2)]
  -- Compare squares of LHS and RHS (pure integer exponents!)
  have ht1_pos : 0 < juliaRootScale abv n F θ₁ :=
    juliaRootScale_pos habv (by omega) hF_deg hF_discr hsp hθ₁
  have ht2_pos : 0 < juliaRootScale abv n F θ₂ :=
    juliaRootScale_pos habv (by omega) hF_deg hF_discr hsp hθ₂
  have hlhs_nn : 0 ≤ (juliaPairwiseDet abv n F θ₁ θ₂) ^ ((n - 1) * (n - 2)) :=
    pow_nonneg (div_nonneg hD12_pos.le (mul_pos ht1_pos ht2_pos).le) _
  have hrhs_nn :
      0 ≤ ∏ θ₃ ∈ U, ∏ θ₄ ∈ U.erase θ₃, abv (1 - fourRootCrossRatio θ₁ θ₂ θ₃ θ₄) :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => habv.nonneg _
  rw [← sq_eq_sq₀ hlhs_nn hrhs_nn, hrhs_eq]
  let E_exp : ℕ := 2 * (n - 1) * (n - 2)
  have hE_eq : ((n - 1) * (n - 2)) * 2 = E_exp := by dsimp only [E_exp]; ring
  rw [← pow_mul, hE_eq]
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith
  have h2n2_pos : (0 : ℝ) < 2 * (n : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith
  have hE_cast : (E_exp : ℝ) = (2 * (n : ℝ) - 2) * ((n : ℝ) - 2) := by
    dsimp only [E_exp]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_one, Nat.cast_ofNat]
    ring
  have hscale_pow :
      ∀ {θ : G}, θ ∈ R →
        (juliaRootScale abv n F θ) ^ E_exp =
          (abv ((F.map φ).derivative.eval θ)) ^ (2 * (n - 1)) * Δ_abv⁻¹ := by
    intro θ _
    unfold juliaRootScale
    rw [mul_pow, ← Real.rpow_natCast _ E_exp, ← Real.rpow_natCast _ E_exp,
      ← Real.rpow_mul (habv.nonneg _), ← Real.rpow_mul hΔ_pos.le, hE_cast]
    have hexp1 :
        ((1 : ℝ) / ((n : ℝ) - 2)) * ((2 * (n : ℝ) - 2) * ((n : ℝ) - 2)) =
          ((2 * (n - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      field_simp [hn2_pos.ne']
    have hexp2 :
        (-(1 : ℝ) / ((2 * (n : ℝ) - 2) * ((n : ℝ) - 2))) *
            ((2 * (n : ℝ) - 2) * ((n : ℝ) - 2)) = -1 :=
      div_mul_cancel₀ (-1 : ℝ) (mul_ne_zero h2n2_pos.ne' hn2_pos.ne')
    rw [hexp1, hexp2, Real.rpow_natCast, Real.rpow_neg_one]
  unfold juliaPairwiseDet
  rw [div_pow, mul_pow, hscale_pow hθ₁, hscale_pow hθ₂, hd1_eq, hd2_eq, div_pow]
  change D12 ^ E_exp /
      (((B * D12 * P1) ^ (2 * (n - 1)) * Δ_abv⁻¹) *
        ((B * D12 * P2) ^ (2 * (n - 1)) * Δ_abv⁻¹)) =
    (D12 ^ ((n - 2) * (n - 3)) * PU) ^ 2 / (P1 ^ (n - 3) * P2 ^ (n - 3)) ^ 2
  have hden1_ne :
      (((B * D12 * P1) ^ (2 * (n - 1)) * Δ_abv⁻¹) *
        ((B * D12 * P2) ^ (2 * (n - 1)) * Δ_abv⁻¹)) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hB_pos.ne' hD12_pos.ne') hP1_pos.ne'))
        (inv_ne_zero hΔ_pos.ne'))
      (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hB_pos.ne' hD12_pos.ne') hP2_pos.ne'))
        (inv_ne_zero hΔ_pos.ne'))
  have hden2_ne : ((P1 ^ (n - 3) * P2 ^ (n - 3)) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (pow_ne_zero _ hP1_pos.ne') (pow_ne_zero _ hP2_pos.ne'))
  rw [div_eq_div_iff hden1_ne hden2_ne]
  have hcancel_inv :
      (((B * D12 * P1) ^ (2 * (n - 1)) * Δ_abv⁻¹) *
          ((B * D12 * P2) ^ (2 * (n - 1)) * Δ_abv⁻¹)) =
        ((B * D12 * P1) ^ (2 * (n - 1)) * (B * D12 * P2) ^ (2 * (n - 1))) * (Δ_abv ^ 2)⁻¹ := by
    rw [sq, mul_inv]; ring
  rw [hcancel_inv]
  apply mul_right_cancel₀ (pow_ne_zero 2 hΔ_pos.ne')
  have hrhs_mul :
      (D12 ^ ((n - 2) * (n - 3)) * PU) ^ 2 *
          (((B * D12 * P1) ^ (2 * (n - 1)) * (B * D12 * P2) ^ (2 * (n - 1))) * (Δ_abv ^ 2)⁻¹) *
          Δ_abv ^ 2 =
        (D12 ^ ((n - 2) * (n - 3)) * PU) ^ 2 *
          ((B * D12 * P1) ^ (2 * (n - 1)) * (B * D12 * P2) ^ (2 * (n - 1))) := by
    rw [mul_assoc, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hΔ_pos.ne'), mul_one]
  rw [hrhs_mul, hΔ_decomp]
  have hexp_D : E_exp + 4 = 4 * (n - 1) + 2 * ((n - 2) * (n - 3)) := by
    dsimp only [E_exp]
    have h1 : n = (n - 3) + 3 := by omega
    have h2 : n - 1 = (n - 3) + 2 := by omega
    have h3 : n - 2 = (n - 3) + 1 := by omega
    rw [h2, h3]; ring
  have hexp_P : 2 * (n - 3) + 4 = 2 * (n - 1) := by omega
  simp only [mul_pow, ← pow_mul]
  calc
    D12 ^ E_exp * (P1 ^ ((n - 3) * 2) * P2 ^ ((n - 3) * 2)) *
        (B ^ (2 * (n - 1) * 2) * D12 ^ (2 * 2) * P1 ^ (2 * 2) * P2 ^ (2 * 2) * PU ^ 2)
      = B ^ (2 * (n - 1) * 2) *
          (D12 ^ E_exp * D12 ^ 4) *
          (P1 ^ (2 * (n - 3)) * P1 ^ 4) *
          (P2 ^ (2 * (n - 3)) * P2 ^ 4) *
          PU ^ 2 := by
        rw [show (n - 3) * 2 = 2 * (n - 3) by ring]; ring
    _ = B ^ (2 * (n - 1) * 2) *
          D12 ^ (4 * (n - 1) + 2 * ((n - 2) * (n - 3))) *
          P1 ^ (2 * (n - 1)) *
          P2 ^ (2 * (n - 1)) *
          PU ^ 2 := by
        rw [← pow_add D12, ← pow_add P1, ← pow_add P2, hexp_D, hexp_P]
    _ = D12 ^ ((n - 2) * (n - 3) * 2) * PU ^ 2 *
          (B ^ (2 * (n - 1)) * D12 ^ (2 * (n - 1)) * P1 ^ (2 * (n - 1)) *
            (B ^ (2 * (n - 1)) * D12 ^ (2 * (n - 1)) * P2 ^ (2 * (n - 1)))) := by
        rw [pow_add D12 (4 * (n - 1)) (2 * ((n - 2) * (n - 3))),
          show 4 * (n - 1) = 2 * (n - 1) + 2 * (n - 1) by ring,
          pow_add D12 (2 * (n - 1)) (2 * (n - 1)),
          show 2 * (n - 1) * 2 = 2 * (n - 1) + 2 * (n - 1) by ring,
          pow_add B (2 * (n - 1)) (2 * (n - 1)),
          show 2 * ((n - 2) * (n - 3)) = (n - 2) * (n - 3) * 2 by ring]
        ring

/-- Exact `2 × 2` Cramer identity expressing any root linear form `x₀ - θ_k * x₁` in terms of two
reference root linear forms `x₀ - θ₁ * x₁` and `x₀ - θ₂ * x₁`. -/
lemma cramer_root_linearForm_eq {G : Type*} [CommRing G]
    (θ₁ θ₂ θ_k x₀ x₁ : G) :
    (θ₂ - θ₁) * (x₀ - θ_k * x₁) =
      (θ₂ - θ_k) * (x₀ - θ₁ * x₁) - (θ₁ - θ_k) * (x₀ - θ₂ * x₁) := by
  ring

/-- Exact `2 × 2` determinant identity of two root linear forms evaluated on two vectors
`(u₀, u₁)` and `(v₀, v₁)`:
`(u₀ - θ₁ * u₁) * (v₀ - θ₂ * v₁) - (v₀ - θ₁ * v₁) * (u₀ - θ₂ * u₁) = (θ₁ - θ₂) * (u₀ * v₁ - u₁ * v₀)`. -/
lemma det_root_linearForm_pair_eq {G : Type*} [CommRing G]
    (θ₁ θ₂ u₀ u₁ v₀ v₁ : G) :
    (u₀ - θ₁ * u₁) * (v₀ - θ₂ * v₁) - (v₀ - θ₁ * v₁) * (u₀ - θ₂ * u₁) =
      (θ₁ - θ₂) * (u₀ * v₁ - u₁ * v₀) := by
  ring

/-- Archimedean Cramer bound for all `n` normalized Julia root linear forms from a single
distinguished pair `(θ₁, θ₂)` (`θ₁ ≠ θ₂`). -/
lemma juliaNormalizedForm_le_of_pair_le_arch
    {K G : Type*} [Field K] [CharZero K] [Field G] [Algebra K G]
    {abv : G → ℝ} (habv : IsMulPlaceNorm abv)
    (hadd : ∀ x y : G, abv (x + y) ≤ abv x + abv y)
    {n : ℕ} (hn3 : 3 ≤ n) {F : K[X]} (hF_deg : F.natDegree = n)
    (hF_discr : binaryFormDiscr n F ≠ 0) (hsp : (F.map (algebraMap K G)).Splits)
    {θ₁ θ₂ : G} (hθ₁ : θ₁ ∈ (F.map (algebraMap K G)).roots.toFinset)
    (hθ₂ : θ₂ ∈ (F.map (algebraMap K G)).roots.toFinset) (h12 : θ₁ ≠ θ₂)
    {x₀ x₁ : G} {B_pair : ℝ} (hB_nn : 0 ≤ B_pair)
    (h1 : abv (x₀ - θ₁ * x₁) / juliaRootScale abv n F θ₁ ≤ B_pair)
    (h2 : abv (x₀ - θ₂ * x₁) / juliaRootScale abv n F θ₂ ≤ B_pair)
    {θ_k : G} (hθ_k : θ_k ∈ (F.map (algebraMap K G)).roots.toFinset) :
    abv (x₀ - θ_k * x₁) / juliaRootScale abv n F θ_k ≤
      ((juliaPairwiseDet abv n F θ₂ θ_k + juliaPairwiseDet abv n F θ₁ θ_k) /
        juliaPairwiseDet abv n F θ₁ θ₂ + 1) * B_pair := by
  have ht1_pos : 0 < juliaRootScale abv n F θ₁ :=
    juliaRootScale_pos habv hn3 hF_deg hF_discr hsp hθ₁
  have ht2_pos : 0 < juliaRootScale abv n F θ₂ :=
    juliaRootScale_pos habv hn3 hF_deg hF_discr hsp hθ₂
  have htk_pos : 0 < juliaRootScale abv n F θ_k :=
    juliaRootScale_pos habv hn3 hF_deg hF_discr hsp hθ_k
  have hδ12_pos : 0 < juliaPairwiseDet abv n F θ₁ θ₂ :=
    div_pos (habv.pos_of_ne_zero (sub_ne_zero.mpr h12)) (mul_pos ht1_pos ht2_pos)
  have hδ_nn : ∀ a b : G, a ∈ (F.map (algebraMap K G)).roots.toFinset →
      b ∈ (F.map (algebraMap K G)).roots.toFinset → 0 ≤ juliaPairwiseDet abv n F a b :=
    fun a b ha hb => div_nonneg (habv.nonneg _)
      (mul_pos (juliaRootScale_pos habv hn3 hF_deg hF_discr hsp ha)
        (juliaRootScale_pos habv hn3 hF_deg hF_discr hsp hb)).le
  by_cases hk1 : θ_k = θ₁
  · subst hk1
    refine h1.trans ?_
    have hge1 :
        1 ≤ (juliaPairwiseDet abv n F θ₂ θ_k + juliaPairwiseDet abv n F θ_k θ_k) /
              juliaPairwiseDet abv n F θ_k θ₂ + 1 :=
      le_add_of_nonneg_left
        (div_nonneg (add_nonneg (hδ_nn _ _ hθ₂ hθ₁) (hδ_nn _ _ hθ₁ hθ₁)) hδ12_pos.le)
    nlinarith
  by_cases hk2 : θ_k = θ₂
  · subst hk2
    refine h2.trans ?_
    have hge1 :
        1 ≤ (juliaPairwiseDet abv n F θ_k θ_k + juliaPairwiseDet abv n F θ₁ θ_k) /
              juliaPairwiseDet abv n F θ₁ θ_k + 1 :=
      le_add_of_nonneg_left
        (div_nonneg (add_nonneg (hδ_nn _ _ hθ₂ hθ₂) (hδ_nn _ _ hθ₁ hθ₂)) hδ12_pos.le)
    nlinarith
  have hcram := congrArg abv (cramer_root_linearForm_eq θ₁ θ₂ θ_k x₀ x₁)
  rw [habv.map_mul, habv.map_sub_comm θ₂ θ₁] at hcram
  have hsub_le :
      abv ((θ₂ - θ_k) * (x₀ - θ₁ * x₁) - (θ₁ - θ_k) * (x₀ - θ₂ * x₁)) ≤
        abv (θ₂ - θ_k) * abv (x₀ - θ₁ * x₁) + abv (θ₁ - θ_k) * abv (x₀ - θ₂ * x₁) := by
    rw [sub_eq_add_neg]
    calc
      abv ((θ₂ - θ_k) * (x₀ - θ₁ * x₁) + -((θ₁ - θ_k) * (x₀ - θ₂ * x₁)))
        ≤ abv ((θ₂ - θ_k) * (x₀ - θ₁ * x₁)) + abv (-((θ₁ - θ_k) * (x₀ - θ₂ * x₁))) :=
          hadd _ _
      _ = abv (θ₂ - θ_k) * abv (x₀ - θ₁ * x₁) + abv (θ₁ - θ_k) * abv (x₀ - θ₂ * x₁) := by
          rw [habv.map_neg, habv.map_mul, habv.map_mul]
  rw [← hcram] at hsub_le
  have h1' : abv (x₀ - θ₁ * x₁) ≤ B_pair * juliaRootScale abv n F θ₁ :=
    (div_le_iff₀ ht1_pos).mp h1
  have h2' : abv (x₀ - θ₂ * x₁) ≤ B_pair * juliaRootScale abv n F θ₂ :=
    (div_le_iff₀ ht2_pos).mp h2
  have hcomb :
      abv (θ₁ - θ₂) * abv (x₀ - θ_k * x₁) ≤
        (abv (θ₂ - θ_k) * juliaRootScale abv n F θ₁ +
          abv (θ₁ - θ_k) * juliaRootScale abv n F θ₂) * B_pair := by
    calc
      abv (θ₁ - θ₂) * abv (x₀ - θ_k * x₁)
        ≤ abv (θ₂ - θ_k) * abv (x₀ - θ₁ * x₁) + abv (θ₁ - θ_k) * abv (x₀ - θ₂ * x₁) := hsub_le
      _ ≤ abv (θ₂ - θ_k) * (B_pair * juliaRootScale abv n F θ₁) +
            abv (θ₁ - θ_k) * (B_pair * juliaRootScale abv n F θ₂) :=
          add_le_add (mul_le_mul_of_nonneg_left h1' (habv.nonneg _))
            (mul_le_mul_of_nonneg_left h2' (habv.nonneg _))
      _ = (abv (θ₂ - θ_k) * juliaRootScale abv n F θ₁ +
            abv (θ₁ - θ_k) * juliaRootScale abv n F θ₂) * B_pair := by ring
  have hD12_pos : 0 < abv (θ₁ - θ₂) := habv.pos_of_ne_zero (sub_ne_zero.mpr h12)
  have hratio_eq :
      (abv (θ₂ - θ_k) * juliaRootScale abv n F θ₁ +
          abv (θ₁ - θ_k) * juliaRootScale abv n F θ₂) /
        (abv (θ₁ - θ₂) * juliaRootScale abv n F θ_k) =
      (juliaPairwiseDet abv n F θ₂ θ_k + juliaPairwiseDet abv n F θ₁ θ_k) /
        juliaPairwiseDet abv n F θ₁ θ₂ := by
    unfold juliaPairwiseDet
    field_simp [ht1_pos.ne', ht2_pos.ne', htk_pos.ne', hD12_pos.ne']
  have hstep :
      abv (x₀ - θ_k * x₁) / juliaRootScale abv n F θ_k ≤
        ((juliaPairwiseDet abv n F θ₂ θ_k + juliaPairwiseDet abv n F θ₁ θ_k) /
          juliaPairwiseDet abv n F θ₁ θ₂) * B_pair := by
    rw [← hratio_eq, div_le_iff₀ htk_pos]
    have hdiv :
        abv (x₀ - θ_k * x₁) ≤
          (abv (θ₂ - θ_k) * juliaRootScale abv n F θ₁ +
              abv (θ₁ - θ_k) * juliaRootScale abv n F θ₂) *
            B_pair / abv (θ₁ - θ₂) :=
      (le_div_iff₀ hD12_pos).mpr (by linarith [hcomb])
    calc
      abv (x₀ - θ_k * x₁)
        ≤ (abv (θ₂ - θ_k) * juliaRootScale abv n F θ₁ +
            abv (θ₁ - θ_k) * juliaRootScale abv n F θ₂) * B_pair / abv (θ₁ - θ₂) := hdiv
      _ = (abv (θ₂ - θ_k) * juliaRootScale abv n F θ₁ +
            abv (θ₁ - θ_k) * juliaRootScale abv n F θ₂) /
          (abv (θ₁ - θ₂) * juliaRootScale abv n F θ_k) * B_pair *
          juliaRootScale abv n F θ_k := by
        field_simp [htk_pos.ne', hD12_pos.ne']
  exact hstep.trans (by nlinarith)

/-- Product-of-linear-factors coefficient bound under an archimedean norm (`abv (x + y) ≤ abv x + abv y`):
every coefficient of `∏ α ∈ s, (C (u α) * X + C (w α))` has `abv ≤ 2^s.card * ∏ α ∈ s, max (abv (u α)) (abv (w α))`. -/
private lemma abv_coeff_prod_linear_le_arch
    {G ι : Type*} [Field G] {abv : G → ℝ} (habv : IsMulPlaceNorm abv)
    (hadd : ∀ x y : G, abv (x + y) ≤ abv x + abv y)
    (s : Finset ι) (u w : ι → G) (j : ℕ) :
    abv ((∏ α ∈ s, (C (u α) * X + C (w α) : G[X])).coeff j) ≤
      (2 : ℝ) ^ s.card * ∏ α ∈ s, max (abv (u α)) (abv (w α)) := by
  induction s using Finset.cons_induction generalizing j with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, Finset.prod_empty, mul_one,
      Polynomial.coeff_one]
    split_ifs
    · rw [habv.map_one]
    · rw [habv.map_zero]; exact zero_le_one
  | cons a t hat ih =>
    rw [Finset.prod_cons, Finset.card_cons, Finset.prod_cons]
    set P_t : G[X] := ∏ α ∈ t, (C (u α) * X + C (w α))
    set M_a : ℝ := max (abv (u a)) (abv (w a))
    set M_t : ℝ := (2 : ℝ) ^ t.card * ∏ α ∈ t, max (abv (u α)) (abv (w α))
    have hMa_nn : 0 ≤ M_a := (habv.nonneg (u a)).trans (le_max_left _ _)
    have hMt_nn : 0 ≤ M_t :=
      mul_nonneg (by positivity)
        (Finset.prod_nonneg fun α _ => (habv.nonneg (u α)).trans (le_max_left _ _))
    have hrw_coeff :
        ((C (u a) * X + C (w a)) * P_t).coeff j =
          u a * (X * P_t).coeff j + w a * P_t.coeff j := by
      rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have hXPt : abv ((X * P_t).coeff j) ≤ M_t := by
      cases j with
      | zero =>
        rw [mul_comm X P_t, Polynomial.coeff_mul_X_zero, habv.map_zero]
        exact hMt_nn
      | succ k =>
        rw [mul_comm X P_t, Polynomial.coeff_mul_X]
        exact ih k
    rw [hrw_coeff]
    calc
      abv (u a * (X * P_t).coeff j + w a * P_t.coeff j)
        ≤ abv (u a * (X * P_t).coeff j) + abv (w a * P_t.coeff j) := hadd _ _
      _ = abv (u a) * abv ((X * P_t).coeff j) + abv (w a) * abv (P_t.coeff j) := by
          rw [habv.map_mul, habv.map_mul]
      _ ≤ M_a * M_t + M_a * M_t :=
          add_le_add
            (mul_le_mul (le_max_left _ _) hXPt (habv.nonneg _) hMa_nn)
            (mul_le_mul (le_max_right _ _) (ih j) (habv.nonneg _) hMa_nn)
      _ = (2 : ℝ) ^ (t.card + 1) * (M_a * ∏ α ∈ t, max (abv (u α)) (abv (w α))) := by
          dsimp only [M_t]; rw [pow_succ]; ring

/-- Product-of-linear-factors coefficient bound under an ultrametric norm (`abv (x + y) ≤ max (abv x) (abv y)`):
every coefficient of `∏ α ∈ s, (C (u α) * X + C (w α))` has `abv ≤ ∏ α ∈ s, max (abv (u α)) (abv (w α))`. -/
private lemma abv_coeff_prod_linear_le_ultra
    {G ι : Type*} [Field G] {abv : G → ℝ} (habv : IsMulPlaceNorm abv)
    (hultra : ∀ x y : G, abv (x + y) ≤ max (abv x) (abv y))
    (s : Finset ι) (u w : ι → G) (j : ℕ) :
    abv ((∏ α ∈ s, (C (u α) * X + C (w α) : G[X])).coeff j) ≤
      ∏ α ∈ s, max (abv (u α)) (abv (w α)) := by
  induction s using Finset.cons_induction generalizing j with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Polynomial.coeff_one]
    split_ifs
    · rw [habv.map_one]
    · rw [habv.map_zero]; exact zero_le_one
  | cons a t hat ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    set P_t : G[X] := ∏ α ∈ t, (C (u α) * X + C (w α))
    set M_a : ℝ := max (abv (u a)) (abv (w a))
    set M_t : ℝ := ∏ α ∈ t, max (abv (u α)) (abv (w α))
    have hMa_nn : 0 ≤ M_a := (habv.nonneg (u a)).trans (le_max_left _ _)
    have hMt_nn : 0 ≤ M_t :=
      Finset.prod_nonneg fun α _ => (habv.nonneg (u α)).trans (le_max_left _ _)
    have hrw_coeff :
        ((C (u a) * X + C (w a)) * P_t).coeff j =
          u a * (X * P_t).coeff j + w a * P_t.coeff j := by
      rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have hXPt : abv ((X * P_t).coeff j) ≤ M_t := by
      cases j with
      | zero =>
        rw [mul_comm X P_t, Polynomial.coeff_mul_X_zero, habv.map_zero]
        exact hMt_nn
      | succ k =>
        rw [mul_comm X P_t, Polynomial.coeff_mul_X]
        exact ih k
    rw [hrw_coeff]
    exact (hultra _ _).trans
      (max_le
        (by rw [habv.map_mul]; exact mul_le_mul (le_max_left _ _) hXPt (habv.nonneg _) hMa_nn)
        (by rw [habv.map_mul]; exact mul_le_mul (le_max_right _ _) (ih j) (habv.nonneg _) hMa_nn))

/-- Expansion of `(binaryFormAct n A F).map φ` into linear factors over `G` when `F.natDegree = n`,
`F.Separable`, and `(F.map φ).Splits`. -/
lemma binaryFormAct_map_eq_prod_linear_roots
    {K G : Type*} [Field K] [CharZero K] [Field G] [Algebra K G]
    {n : ℕ} {F : K[X]} (hF_deg : F.natDegree = n) (hF_sep : F.Separable)
    (hsp : (F.map (algebraMap K G)).Splits) (A : Matrix (Fin 2) (Fin 2) K) :
    let φ := algebraMap K G
    let R := (F.map φ).roots.toFinset
    (binaryFormAct n A F).map φ =
      C (φ (F.coeff n)) *
        ∏ θ ∈ R, (C (φ (A 0 0) - θ * φ (A 0 1)) * X + C (φ (A 1 0) - θ * φ (A 1 1))) := by
  intro φ R
  by_cases hn0 : n = 0
  · subst hn0
    have hR_emp : R = ∅ := by
      apply Finset.card_eq_zero.mp
      have hnodup : (F.map φ).roots.Nodup := Polynomial.nodup_roots hF_sep.map
      rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots,
        F.natDegree_map_eq_of_injective φ.injective, hF_deg]
    rw [hR_emp, Finset.prod_empty, mul_one]
    unfold binaryFormAct
    simp
  have hF0 : F ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hF_deg; exact hn0 hF_deg.symm
  have han : F.coeff n ≠ 0 := by rw [← hF_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hF0
  have hnodup : (F.map φ).roots.Nodup := Polynomial.nodup_roots hF_sep.map
  have hdeg_G : (F.map φ).natDegree = n :=
    (F.natDegree_map_eq_of_injective φ.injective).trans hF_deg
  have hcard_R : R.card = n := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots, hdeg_G]
  have hFG_fact : F.map φ = C (φ (F.coeff n)) * ∏ α ∈ R, (C 1 * X + C (-α)) := by
    let F_mon : K[X] := C ((F.coeff n)⁻¹) * F
    have hmon_G : (F_mon.map φ).Monic := by
      have hm : F_mon.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff,
          Polynomial.natDegree_C_mul (inv_ne_zero han), hF_deg]
        dsimp only [F_mon]; rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ han]
      exact hm.map φ
    have hsp_mon : (F_mon.map φ).Splits := by
      dsimp only [F_mon]; rw [Polynomial.map_mul, Polynomial.map_C]
      exact Polynomial.Splits.mul (Polynomial.Splits.C _) hsp
    have hnd_mon : (F_mon.map φ).roots.Nodup := by
      dsimp only [F_mon]
      rw [Polynomial.map_mul, Polynomial.map_C,
        Polynomial.roots_C_mul _ ((map_ne_zero φ).mpr (inv_ne_zero han))]
      exact hnodup
    have hr_mon : (F_mon.map φ).roots.toFinset = R := by
      dsimp only [F_mon, R]
      rw [Polynomial.map_mul, Polynomial.map_C,
        Polynomial.roots_C_mul _ ((map_ne_zero φ).mpr (inv_ne_zero han))]
    have h1 := hsp_mon.eq_prod_roots_of_monic hmon_G
    have h2 : ((F_mon.map φ).roots.map fun a => X - C a).prod = ∏ α ∈ R, (X - C α) := by
      rw [← hr_mon]
      have hrec : ∀ (s : Multiset G), s.Nodup →
          (s.map fun a => (X - C a : G[X])).prod = ∏ α ∈ s.toFinset, (X - C α) := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          obtain ⟨ha_not, ht_nd⟩ := Multiset.nodup_cons.mp hs
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.toFinset_cons,
            Finset.prod_insert (Multiset.mem_toFinset.not.mpr ha_not), ih ht_nd]
      exact hrec _ hnd_mon
    rw [h2] at h1
    have hFeq : F = C (F.coeff n) * F_mon := by
      dsimp only [F_mon]
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ han, Polynomial.C_1, one_mul]
    have hmap_eq := congrArg (Polynomial.map φ) hFeq
    rw [hmap_eq, Polynomial.map_mul, Polynomial.map_C, h1]
    congr 1
    refine Finset.prod_congr rfl fun α _ => by simp [sub_eq_add_neg]
  rw [binaryFormAct_map, hFG_fact, binaryFormAct_C_mul, ← hcard_R,
    binaryFormAct_finset_prod_linear]
  congr 1
  refine Finset.prod_congr rfl fun θ _ => ?_
  rw [binaryFormAct_linear]
  simp only [Matrix.map_apply, one_mul, neg_mul, ← sub_eq_add_neg]

/-- **Archimedean Julia Coefficient Bound**:
Whenever every normalized Julia root form of the two rows of `A : Matrix (Fin 2) (Fin 2) K` is
bounded by `M_Jul ≥ 0` under an archimedean place norm `abv : G → ℝ`, every coefficient `j : ℕ` of
`binaryFormAct n A F` satisfies
`abv (φ ((binaryFormAct n A F).coeff j)) ≤ 2 ^ n * (abv (φ (binaryFormDiscr n F))) ^ (1 / (2n - 2)) * M_Jul ^ n`. -/
lemma abv_binaryFormAct_coeff_le_of_julia_arch
    {K G : Type*} [Field K] [CharZero K] [Field G] [Algebra K G]
    {abv : G → ℝ} (habv : IsMulPlaceNorm abv)
    (hadd : ∀ x y : G, abv (x + y) ≤ abv x + abv y)
    {n : ℕ} (hn3 : 3 ≤ n) {F : K[X]} (hF_deg : F.natDegree = n)
    (hF_discr : binaryFormDiscr n F ≠ 0) (hsp : (F.map (algebraMap K G)).Splits)
    (A : Matrix (Fin 2) (Fin 2) K) {M_Jul : ℝ} (_hM_nn : 0 ≤ M_Jul)
    (hrow0 : ∀ θ ∈ (F.map (algebraMap K G)).roots.toFinset,
      abv (algebraMap K G (A 0 0) - θ * algebraMap K G (A 0 1)) /
        juliaRootScale abv n F θ ≤ M_Jul)
    (hrow1 : ∀ θ ∈ (F.map (algebraMap K G)).roots.toFinset,
      abv (algebraMap K G (A 1 0) - θ * algebraMap K G (A 1 1)) /
        juliaRootScale abv n F θ ≤ M_Jul)
    (j : ℕ) :
    let φ := algebraMap K G
    abv (φ ((binaryFormAct n A F).coeff j)) ≤
      (2 : ℝ) ^ n *
        (abv (φ (binaryFormDiscr n F))) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) *
        M_Jul ^ n := by
  intro φ
  let R := (F.map φ).roots.toFinset
  have hsep : F.Separable := separable_of_binaryFormDiscr_ne_zero (by omega) hF_deg hF_discr
  have hnodup : (F.map φ).roots.Nodup := Polynomial.nodup_roots hsep.map
  have hcard_R : R.card = n := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots,
      (F.natDegree_map_eq_of_injective φ.injective).trans hF_deg]
  have hlin := binaryFormAct_map_eq_prod_linear_roots hF_deg hsep hsp A
  dsimp only at hlin
  have hcoeff := congrArg (fun p : G[X] => p.coeff j) hlin
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hcoeff
  rw [hcoeff, habv.map_mul]
  have hprod_le := abv_coeff_prod_linear_le_arch habv hadd R
    (fun θ => φ (A 0 0) - θ * φ (A 0 1)) (fun θ => φ (A 1 0) - θ * φ (A 1 1)) j
  rw [hcard_R] at hprod_le
  have hper_θ :
      ∀ θ ∈ R,
        max (abv (φ (A 0 0) - θ * φ (A 0 1))) (abv (φ (A 1 0) - θ * φ (A 1 1))) ≤
          juliaRootScale abv n F θ * M_Jul := by
    intro θ hθ
    have ht_pos : 0 < juliaRootScale abv n F θ :=
      juliaRootScale_pos habv hn3 hF_deg hF_discr hsp hθ
    refine max_le ?_ ?_
    · rw [mul_comm (juliaRootScale abv n F θ) M_Jul]; exact (div_le_iff₀ ht_pos).mp (hrow0 θ hθ)
    · rw [mul_comm (juliaRootScale abv n F θ) M_Jul]; exact (div_le_iff₀ ht_pos).mp (hrow1 θ hθ)
  have hprod_θ :
      (∏ θ ∈ R, max (abv (φ (A 0 0) - θ * φ (A 0 1))) (abv (φ (A 1 0) - θ * φ (A 1 1)))) ≤
        (∏ θ ∈ R, juliaRootScale abv n F θ) * M_Jul ^ n := by
    have h1 :
        (∏ θ ∈ R, max (abv (φ (A 0 0) - θ * φ (A 0 1))) (abv (φ (A 1 0) - θ * φ (A 1 1)))) ≤
          ∏ θ ∈ R, (juliaRootScale abv n F θ * M_Jul) :=
      Finset.prod_le_prod₀
        (fun θ _ => (habv.nonneg _).trans (le_max_left _ _))
        hper_θ
    rwa [Finset.prod_mul_distrib, Finset.prod_const, hcard_R] at h1
  calc
    abv (φ (F.coeff n)) *
        abv ((∏ θ ∈ R, (C (φ (A 0 0) - θ * φ (A 0 1)) * X +
          C (φ (A 1 0) - θ * φ (A 1 1)))).coeff j)
      ≤ abv (φ (F.coeff n)) *
          ((2 : ℝ) ^ n *
            ∏ θ ∈ R, max (abv (φ (A 0 0) - θ * φ (A 0 1))) (abv (φ (A 1 0) - θ * φ (A 1 1)))) :=
        mul_le_mul_of_nonneg_left hprod_le (habv.nonneg _)
    _ ≤ abv (φ (F.coeff n)) *
          ((2 : ℝ) ^ n * ((∏ θ ∈ R, juliaRootScale abv n F θ) * M_Jul ^ n)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hprod_θ (by positivity))
          (habv.nonneg _)
    _ = (2 : ℝ) ^ n * (abv (φ (F.coeff n)) * ∏ θ ∈ R, juliaRootScale abv n F θ) * M_Jul ^ n := by
        ring
    _ = (2 : ℝ) ^ n *
          (abv (φ (binaryFormDiscr n F))) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) * M_Jul ^ n := by
        rw [mul_prod_juliaRootScale_eq habv hn3 hF_deg hF_discr hsp]

/-- **Ultrametric Julia Coefficient Bound**:
Whenever every normalized Julia root form of the two rows of `A : Matrix (Fin 2) (Fin 2) K` is
bounded by `M_Jul ≥ 0` under an ultrametric place norm `abv : G → ℝ`, every coefficient `j : ℕ` of
`binaryFormAct n A F` satisfies
`abv (φ ((binaryFormAct n A F).coeff j)) ≤ (abv (φ (binaryFormDiscr n F))) ^ (1 / (2n - 2)) * M_Jul ^ n`. -/
lemma abv_binaryFormAct_coeff_le_of_julia_ultra
    {K G : Type*} [Field K] [CharZero K] [Field G] [Algebra K G]
    {abv : G → ℝ} (habv : IsMulPlaceNorm abv)
    (hultra : ∀ x y : G, abv (x + y) ≤ max (abv x) (abv y))
    {n : ℕ} (hn3 : 3 ≤ n) {F : K[X]} (hF_deg : F.natDegree = n)
    (hF_discr : binaryFormDiscr n F ≠ 0) (hsp : (F.map (algebraMap K G)).Splits)
    (A : Matrix (Fin 2) (Fin 2) K) {M_Jul : ℝ} (_hM_nn : 0 ≤ M_Jul)
    (hrow0 : ∀ θ ∈ (F.map (algebraMap K G)).roots.toFinset,
      abv (algebraMap K G (A 0 0) - θ * algebraMap K G (A 0 1)) /
        juliaRootScale abv n F θ ≤ M_Jul)
    (hrow1 : ∀ θ ∈ (F.map (algebraMap K G)).roots.toFinset,
      abv (algebraMap K G (A 1 0) - θ * algebraMap K G (A 1 1)) /
        juliaRootScale abv n F θ ≤ M_Jul)
    (j : ℕ) :
    let φ := algebraMap K G
    abv (φ ((binaryFormAct n A F).coeff j)) ≤
      (abv (φ (binaryFormDiscr n F))) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) *
        M_Jul ^ n := by
  intro φ
  let R := (F.map φ).roots.toFinset
  have hsep : F.Separable := separable_of_binaryFormDiscr_ne_zero (by omega) hF_deg hF_discr
  have hnodup : (F.map φ).roots.Nodup := Polynomial.nodup_roots hsep.map
  have hcard_R : R.card = n := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots,
      (F.natDegree_map_eq_of_injective φ.injective).trans hF_deg]
  have hlin := binaryFormAct_map_eq_prod_linear_roots hF_deg hsep hsp A
  dsimp only at hlin
  have hcoeff := congrArg (fun p : G[X] => p.coeff j) hlin
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hcoeff
  rw [hcoeff, habv.map_mul]
  have hprod_le := abv_coeff_prod_linear_le_ultra habv hultra R
    (fun θ => φ (A 0 0) - θ * φ (A 0 1)) (fun θ => φ (A 1 0) - θ * φ (A 1 1)) j
  have hper_θ :
      ∀ θ ∈ R,
        max (abv (φ (A 0 0) - θ * φ (A 0 1))) (abv (φ (A 1 0) - θ * φ (A 1 1))) ≤
          juliaRootScale abv n F θ * M_Jul := by
    intro θ hθ
    have ht_pos : 0 < juliaRootScale abv n F θ :=
      juliaRootScale_pos habv hn3 hF_deg hF_discr hsp hθ
    refine max_le ?_ ?_
    · rw [mul_comm (juliaRootScale abv n F θ) M_Jul]; exact (div_le_iff₀ ht_pos).mp (hrow0 θ hθ)
    · rw [mul_comm (juliaRootScale abv n F θ) M_Jul]; exact (div_le_iff₀ ht_pos).mp (hrow1 θ hθ)
  have hprod_θ :
      (∏ θ ∈ R, max (abv (φ (A 0 0) - θ * φ (A 0 1))) (abv (φ (A 1 0) - θ * φ (A 1 1)))) ≤
        (∏ θ ∈ R, juliaRootScale abv n F θ) * M_Jul ^ n := by
    have h1 :
        (∏ θ ∈ R, max (abv (φ (A 0 0) - θ * φ (A 0 1))) (abv (φ (A 1 0) - θ * φ (A 1 1)))) ≤
          ∏ θ ∈ R, (juliaRootScale abv n F θ * M_Jul) :=
      Finset.prod_le_prod₀
        (fun θ _ => (habv.nonneg _).trans (le_max_left _ _))
        hper_θ
    rwa [Finset.prod_mul_distrib, Finset.prod_const, hcard_R] at h1
  calc
    abv (φ (F.coeff n)) *
        abv ((∏ θ ∈ R, (C (φ (A 0 0) - θ * φ (A 0 1)) * X +
          C (φ (A 1 0) - θ * φ (A 1 1)))).coeff j)
      ≤ abv (φ (F.coeff n)) *
          ((∏ θ ∈ R, juliaRootScale abv n F θ) * M_Jul ^ n) :=
        mul_le_mul_of_nonneg_left (hprod_le.trans hprod_θ) (habv.nonneg _)
    _ = (abv (φ (F.coeff n)) * ∏ θ ∈ R, juliaRootScale abv n F θ) * M_Jul ^ n := by ring
    _ = (abv (φ (binaryFormDiscr n F))) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) * M_Jul ^ n := by
        rw [mul_prod_juliaRootScale_eq habv hn3 hF_deg hF_discr hsp]

/-! ## Section 2: Adelic Voronoi Covering in `mixedSpace K` & Coprime Rank-2 `SL₂(𝓞 K)` Lift -/

private lemma volume_eucl_fundamentalDomain_le_sqrt_discr' {K : Type*} [Field K] [NumberField K] :
    volume
        (ZSpan.fundamentalDomain
          ((mixedEmbedding.latticeBasis K).map
            (mixedEmbedding.euclidean.toMixed K).symm.toLinearEquiv)) ≤
      ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) := by
  let e_to := mixedEmbedding.euclidean.toMixed K
  let b_E := (mixedEmbedding.latticeBasis K).map e_to.symm.toLinearEquiv
  have hpre :
      ZSpan.fundamentalDomain b_E =
        e_to ⁻¹' ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis K) := by
    ext z
    simp only [ZSpan.mem_fundamentalDomain, Set.mem_preimage]
    refine forall_congr' fun i => ?_
    dsimp only [b_E]
    rw [Module.Basis.map_repr, LinearEquiv.trans_apply]
    rfl
  have hmeas_F : MeasurableSet (ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis K)) :=
    ZSpan.fundamentalDomain_measurableSet (mixedEmbedding.latticeBasis K)
  rw [hpre,
    (mixedEmbedding.euclidean.volumePreserving_toMixed K).measure_preimage
      hmeas_F.nullMeasurableSet,
    mixedEmbedding.volume_fundamentalDomain_latticeBasis]
  have hinv_le : ((2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K) ≤ 1 :=
    pow_le_one₀ (by positivity) (ENNReal.inv_le_one.mpr (by norm_num))
  calc
    (2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K * ↑(NNReal.sqrt ‖NumberField.discr K‖₊)
      ≤ 1 * ↑(NNReal.sqrt ‖NumberField.discr K‖₊) := by gcongr
    _ = ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) := by
        rw [one_mul, ← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]

private lemma normAtPlace_le_eucl_norm {K : Type*} [Field K] [NumberField K]
    (z : mixedEmbedding.euclidean.mixedSpace K) (w : InfinitePlace K) :
    mixedEmbedding.normAtPlace w (mixedEmbedding.euclidean.toMixed K z) ≤ ‖z‖ := by
  have hsq : ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 z
  by_cases hw : w.IsReal
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hw]
    have h1 : ‖(mixedEmbedding.euclidean.toMixed K z).1 ⟨w, hw⟩‖ ≤ ‖z.fst‖ :=
      PiLp.norm_apply_le z.fst ⟨w, hw⟩
    have h2 : ‖z.fst‖ ≤ ‖z‖ := by
      nlinarith [hsq, norm_nonneg z, norm_nonneg z.fst, norm_nonneg z.snd, sq_nonneg ‖z.snd‖]
    exact h1.trans h2
  · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [mixedEmbedding.normAtPlace_apply_of_isComplex hwc]
    have h1 : ‖(mixedEmbedding.euclidean.toMixed K z).2 ⟨w, hwc⟩‖ ≤ ‖z.snd‖ :=
      PiLp.norm_apply_le z.snd ⟨w, hwc⟩
    have h2 : ‖z.snd‖ ≤ ‖z‖ := by
      nlinarith [hsq, norm_nonneg z, norm_nonneg z.fst, norm_nonneg z.snd, sq_nonneg ‖z.fst‖]
    exact h1.trans h2

set_option linter.style.haveILetI false in
/-- **Adelic Archimedean Voronoi-Cylinder Nearest-`𝓞 K` Approximation in `mixedSpace K`**:
For every algebraic number field `K` and every archimedean vector
`s_mix : mixedEmbedding.mixedSpace K` (arbitrary real targets at real places and complex targets
at complex places), there exists `q : 𝓞 K` such that at every infinite place `w : InfinitePlace K`,
`mixedEmbedding.normAtPlace w (s_mix - mixedEmbedding K (q : K)) ≤ (4 * [K : ℚ]) ^ [K : ℚ] * √|discr K|`. -/
theorem exists_ringOfIntegers_mixedSpace_approx {K : Type*} [Field K] [NumberField K]
    (s_mix : mixedEmbedding.mixedSpace K) :
    ∃ q : 𝓞 K,
      ∀ w : InfinitePlace K,
        mixedEmbedding.normAtPlace w (s_mix - mixedEmbedding K (q : K)) ≤
          ((4 * Module.finrank ℚ K : ℕ) : ℝ) ^ (Module.finrank ℚ K) *
            Real.sqrt |(NumberField.discr K : ℝ)| := by
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hDK_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]; exact_mod_cast h1
  let B_cov : ℝ := ((4 * d : ℕ) : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)|
  let E := mixedEmbedding.euclidean.mixedSpace K
  let e_to : E ≃L[ℝ] mixedEmbedding.mixedSpace K := mixedEmbedding.euclidean.toMixed K
  have hfin_E : Module.finrank ℝ E = d := mixedEmbedding.euclidean.finrank K
  let b_E : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) ℝ E :=
    (mixedEmbedding.latticeBasis K).map e_to.symm.toLinearEquiv
  let L_sub : Submodule ℤ E := Submodule.span ℤ (Set.range b_E)
  let φ : K → E := fun y => e_to.symm (mixedEmbedding K y)
  have hφ_zero : φ 0 = 0 := by dsimp only [φ]; rw [map_zero, map_zero]
  have hφ_add : ∀ y₁ y₂ : K, φ (y₁ + y₂) = φ y₁ + φ y₂ := fun y₁ y₂ => by
    dsimp only [φ]; rw [map_add, map_add]
  have hφ_sub : ∀ y₁ y₂ : K, φ (y₁ - y₂) = φ y₁ - φ y₂ := fun y₁ y₂ => by
    dsimp only [φ]; rw [map_sub, map_sub]
  have hmem_L_iff : ∀ v, v ∈ L_sub ↔ ∃ q : 𝓞 K, φ (q : K) = v := by
    intro v
    have h1 : v ∈ L_sub ↔ e_to v ∈ Submodule.span ℤ (Set.range (mixedEmbedding.latticeBasis K)) := by
      have hrange :
          Set.range b_E =
            e_to.symm.toLinearMap.restrictScalars ℤ '' Set.range (mixedEmbedding.latticeBasis K) := by
        rw [← Set.range_comp]; rfl
      dsimp only [L_sub]
      rw [hrange, ← Submodule.map_span]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hv; exact ⟨e_to v, hv, e_to.symm_apply_apply v⟩
    rw [h1, mixedEmbedding.mem_span_latticeBasis]
    change (∃ q : 𝓞 K, (mixedEmbedding K) (algebraMap (𝓞 K) K q) = e_to v) ↔
      ∃ q : 𝓞 K, φ (q : K) = v
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q, ?_⟩
      dsimp only [φ]; rw [RingOfIntegers.coe_eq_algebraMap, hq, e_to.symm_apply_apply]
    · rintro ⟨q, rfl⟩
      refine ⟨q, ?_⟩
      dsimp only [φ]; rw [RingOfIntegers.coe_eq_algebraMap, e_to.apply_symm_apply]
  let z₀ : E := e_to.symm s_mix
  let S_ball := Metric.closedBall z₀ ‖z₀‖ ∩ (L_sub : Set E)
  have hS_fin : S_ball.Finite := ZSpan.setFinite_inter b_E Metric.isBounded_closedBall
  have h0_mem : (0 : E) ∈ S_ball := by
    refine ⟨?_, Submodule.zero_mem L_sub⟩
    rw [Metric.mem_closedBall, dist_zero_left]
  let S_fin := hS_fin.toFinset
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    Finset.exists_min_image S_fin (fun v => ‖z₀ - v‖) ⟨0, hS_fin.mem_toFinset.mpr h0_mem⟩
  obtain ⟨q, hq_eq⟩ := (hmem_L_iff v₀).mp (hS_fin.mem_toFinset.mp hv₀_mem).2
  have hmin_all : ∀ m : 𝓞 K, ‖z₀ - v₀‖ ≤ ‖z₀ - φ (m : K)‖ := by
    intro m
    have hmL : φ (m : K) ∈ L_sub := (hmem_L_iff _).mpr ⟨m, rfl⟩
    by_cases hball : φ (m : K) ∈ Metric.closedBall z₀ ‖z₀‖
    · exact hv₀_min (φ (m : K)) (hS_fin.mem_toFinset.mpr ⟨hball, hmL⟩)
    · rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hball
      push Not at hball
      have h0_le : ‖z₀ - v₀‖ ≤ ‖z₀ - 0‖ := hv₀_min 0 (hS_fin.mem_toFinset.mpr h0_mem)
      rw [sub_zero] at h0_le
      linarith
  let u : E := z₀ - φ (q : K)
  have hu_toMixed : e_to u = s_mix - mixedEmbedding K (q : K) := by
    dsimp only [u, z₀, φ]
    rw [map_sub, e_to.apply_symm_apply, e_to.apply_symm_apply]
  let R : ℝ := ‖u‖
  have hR_nn : 0 ≤ R := norm_nonneg u
  by_cases hR_lt1 : R < 1
  · refine ⟨q, fun w => ?_⟩
    have hw_le : mixedEmbedding.normAtPlace w (s_mix - mixedEmbedding K (q : K)) ≤ R := by
      rw [← hu_toMixed]; exact normAtPlace_le_eucl_norm u w
    have hB_cov_ge1 : 1 ≤ B_cov := by
      have h4d : (1 : ℝ) ≤ ((4 * d : ℕ) : ℝ) ^ d :=
        one_le_pow₀ (by exact_mod_cast (show 1 ≤ 4 * d by omega))
      have hsq1 : (1 : ℝ) ≤ Real.sqrt |(NumberField.discr K : ℝ)| := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hDK_ge1
      exact one_le_mul_of_one_le_of_one_le h4d hsq1
    linarith
  push Not at hR_lt1
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_lt1
  have hvoronoi : ∀ m : 𝓞 K, 2 * |inner ℝ u (φ (m : K))| ≤ ‖φ (m : K)‖ ^ 2 := by
    intro m
    have h1 : ‖u‖ ≤ ‖u - φ (m : K)‖ := by
      have hm1 := hmin_all (q + m)
      have hrw : z₀ - φ ((q + m : 𝓞 K) : K) = u - φ (m : K) := by
        push_cast; rw [hφ_add]; dsimp only [u]; abel
      rwa [← hq_eq, hrw] at hm1
    have h2 : ‖u‖ ≤ ‖u + φ (m : K)‖ := by
      have hm2 := hmin_all (q - m)
      have hrw : z₀ - φ ((q - m : 𝓞 K) : K) = u + φ (m : K) := by
        push_cast; rw [hφ_sub]; dsimp only [u]; abel
      rwa [← hq_eq, hrw] at hm2
    have hsq1 : ‖u‖ ^ 2 ≤ ‖u - φ (m : K)‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg u, norm_nonneg (u - φ (m : K))]) h1
    have hsq2 : ‖u‖ ^ 2 ≤ ‖u + φ (m : K)‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg u, norm_nonneg (u + φ (m : K))]) h2
    rw [norm_sub_sq_real u (φ (m : K))] at hsq1
    rw [norm_add_sq_real u (φ (m : K))] at hsq2
    have habs : |inner ℝ u (φ (m : K))| ≤ ‖φ (m : K)‖ ^ 2 / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  let i₀ : Fin d := ⟨0, hd_pos⟩
  let v_dir : Fin d → E := fun _ => R⁻¹ • u
  have horth_singleton : Orthonormal ℝ (({i₀} : Set (Fin d)).domRestrict v_dir) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rcases Set.mem_singleton_iff.mp hi with rfl
    rcases Set.mem_singleton_iff.mp hj with rfl
    simp only [↓reduceIte, Set.domRestrict_apply, v_dir]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    change R⁻¹ * (R⁻¹ * R ^ 2) = 1
    field_simp [hR_pos.ne']
  have hcard_fin : Module.finrank ℝ E = Fintype.card (Fin d) := by
    rw [hfin_E, Fintype.card_fin]
  obtain ⟨e_orth, he_orth_i₀⟩ :=
    horth_singleton.exists_orthonormalBasis_extension_of_card_eq hcard_fin
  have he₀ : e_orth i₀ = R⁻¹ • u := he_orth_i₀ i₀ (Set.mem_singleton i₀)
  let r_box : Fin d → ℝ := fun i => if i = i₀ then R else 1 / (2 * (d : ℝ))
  let Box_pi : Set (Fin d → ℝ) := Set.pi Set.univ fun i : Fin d => Metric.ball (0 : ℝ) (r_box i)
  let coord_lin : E →ₗ[ℝ] (Fin d → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.comp e_orth.repr.toLinearEquiv.toLinearMap
  have hcoord_apply : ∀ z : E, coord_lin z = (e_orth.repr z).ofLp := fun _ => rfl
  let B_cyl : Set E := coord_lin ⁻¹' Box_pi
  have hB_symm : ∀ z ∈ B_cyl, -z ∈ B_cyl := by
    intro z hz
    change coord_lin (-z) ∈ Box_pi
    rw [map_neg]
    intro i _
    have hzi := hz i (Set.mem_univ i)
    simpa [Metric.mem_ball, dist_zero_right] using hzi
  have hB_conv : Convex ℝ B_cyl :=
    (convex_pi fun i _ => convex_ball (0 : ℝ) (r_box i)).linear_preimage coord_lin
  have hB_disjoint :
      ∀ v_L : L_sub.toAddSubgroup, v_L ≠ 0 → ((v_L : L_sub.toAddSubgroup) : E) ∉ B_cyl := by
    intro v_L hv_ne hv_in
    have hvE_ne : (v_L : E) ≠ 0 := fun h0 => hv_ne (Subtype.ext h0)
    obtain ⟨m, hm_eq⟩ := (hmem_L_iff (v_L : E)).mp v_L.2
    change φ (m : K) = (v_L : E) at hm_eq
    have hm_ne : m ≠ 0 := by
      intro h0; apply hvE_ne; rw [← hm_eq, h0, RingOfIntegers.coe_eq_algebraMap, map_zero, hφ_zero]
    obtain ⟨w₀, hw₀_ge1⟩ := exists_infinitePlace_one_le_of_ringOfIntegers_ne_zero hm_ne
    have hnorm_ge1 : (1 : ℝ) ≤ ‖(v_L : E)‖ := by
      rw [← hm_eq]
      exact hw₀_ge1.trans (infinitePlace_le_eucl_mixed_norm (m : K) w₀)
    have hnorm_sq_ge1 : (1 : ℝ) ≤ ‖(v_L : E)‖ ^ 2 := by nlinarith
    let y : Fin d → ℝ := coord_lin (v_L : E)
    have hy_in : ∀ i : Fin d, |y i| < r_box i := by
      intro i
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hv_in i (Set.mem_univ i)
    have hparseval : ‖(v_L : E)‖ ^ 2 = (y i₀) ^ 2 + ∑ i ∈ Finset.univ.erase i₀, (y i) ^ 2 := by
      have h1 : ‖(v_L : E)‖ = ‖e_orth.repr (v_L : E)‖ := (e_orth.repr.norm_map (v_L : E)).symm
      rw [h1, PiLp.norm_sq_eq_of_L2]
      have h2 : (∑ i : Fin d, ‖e_orth.repr (v_L : E) i‖ ^ 2) = ∑ i : Fin d, (y i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by
          dsimp only [y]; rw [hcoord_apply, Real.norm_eq_abs, sq_abs]
      rw [h2]
      exact (Finset.add_sum_erase Finset.univ (fun i : Fin d => (y i) ^ 2)
        (Finset.mem_univ i₀)).symm
    have hy_trans_le : (∑ i ∈ Finset.univ.erase i₀, (y i) ^ 2) ≤ 1 / 4 := by
      have hper : ∀ i ∈ Finset.univ.erase i₀, (y i) ^ 2 ≤ (1 / (2 * (d : ℝ))) ^ 2 := by
        intro i hi
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        have hlt := hy_in i
        dsimp only [r_box] at hlt
        simp only [hne, ↓reduceIte] at hlt
        nlinarith [sq_abs (y i), abs_nonneg (y i)]
      have hsum := (Finset.sum_le_sum hper).trans_eq (Finset.sum_const _)
      rw [nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
        Fintype.card_fin] at hsum
      have hcard_le : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
      have hstep :
          ((d - 1 : ℕ) : ℝ) * (1 / (2 * (d : ℝ))) ^ 2 ≤ (d : ℝ) * (1 / (2 * (d : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
      have hsimpl : (d : ℝ) * (1 / (2 * (d : ℝ))) ^ 2 = 1 / (4 * (d : ℝ)) := by
        field_simp [hd_rpos.ne']; ring
      have h4d : 1 / (4 * (d : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact ((hsum.trans hstep).trans_eq hsimpl).trans h4d
    have hy0_sq_ge : (3 : ℝ) / 4 ≤ (y i₀) ^ 2 := by linarith
    have hy0_gt_half : (1 : ℝ) / 2 < |y i₀| := by
      by_contra hle
      push Not at hle
      have : (y i₀) ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (y i₀)]
      linarith
    have hy0_lt_R : |y i₀| < R := by simpa [r_box] using hy_in i₀
    have hy0_inner : inner ℝ u (v_L : E) = R * y i₀ := by
      have hrep : y i₀ = inner ℝ (e_orth i₀) (v_L : E) := by
        dsimp only [y]; rw [hcoord_apply]; exact e_orth.repr_apply_apply (v_L : E) i₀
      rw [hrep, he₀, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul]
    have hvor_m : 2 * (R * |y i₀|) ≤ (y i₀) ^ 2 + 1 / 4 := by
      have hv1 := hvoronoi m
      rw [hm_eq, hy0_inner, abs_mul, abs_of_nonneg hR_nn] at hv1
      linarith [hparseval, hy_trans_le]
    have hid_alg :
        2 * (R * |y i₀|) - ((y i₀) ^ 2 + 1 / 4) =
          2 * |y i₀| * (R - |y i₀|) + (|y i₀| - 1 / 2) ^ 2 + (|y i₀| - 1 / 2) := by
      rw [← sq_abs (y i₀)]; ring
    have hpos_prod : 0 < 2 * |y i₀| * (R - |y i₀|) :=
      mul_pos (by linarith) (sub_pos.mpr hy0_lt_R)
    linarith [sq_nonneg (|y i₀| - 1 / 2), hy0_gt_half, hvor_m, hid_alg, hpos_prod]
  haveI : Countable (𝓞 K) :=
    (NumberField.RingOfIntegers.basis K).equivFun.injective.countable
  haveI : Countable L_sub.toAddSubgroup :=
    Function.Surjective.countable
      (f := fun q' : 𝓞 K =>
        (⟨φ (q' : K), (hmem_L_iff _).mpr ⟨q', rfl⟩⟩ : L_sub.toAddSubgroup))
      fun v => by
        obtain ⟨q', hq'⟩ := (hmem_L_iff (v : E)).mp v.2
        exact ⟨q', Subtype.ext hq'⟩
  have hvol_le :
      volume B_cyl ≤ volume (ZSpan.fundamentalDomain b_E) * (2 : ℝ≥0∞) ^ (Module.finrank ℝ E) := by
    by_contra hnot_le
    push Not at hnot_le
    obtain ⟨v_L, hv_ne, hv_in⟩ :=
      MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
        (ZSpan.isAddFundamentalDomain' b_E volume) hB_symm hB_conv hnot_le
    exact hB_disjoint v_L hv_ne hv_in
  have hvol_B :
      volume B_cyl = ENNReal.ofReal (2 * R * ((d : ℝ)⁻¹) ^ (d - 1)) := by
    have hmp : MeasurePreserving coord_lin volume volume := by
      change MeasurePreserving ((@WithLp.ofLp 2 (Fin d → ℝ)) ∘ e_orth.repr) volume volume
      exact (PiLp.volume_preserving_ofLp (Fin d)).comp e_orth.measurePreserving_repr
    have hBox_meas : MeasurableSet Box_pi :=
      (isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball).measurableSet
    dsimp only [B_cyl]
    rw [hmp.measure_preimage hBox_meas.nullMeasurableSet]
    dsimp only [Box_pi]
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    have hballs :
        (∏ i : Fin d, volume (Metric.ball (0 : ℝ) (r_box i))) =
          ∏ i : Fin d, ENNReal.ofReal (2 * r_box i) :=
      Finset.prod_congr rfl fun i _ => Real.volume_ball _ _
    rw [hballs, ← ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin d => 2 * r_box i) (Finset.mem_univ i₀)]
    have h0_eq : 2 * r_box i₀ = 2 * R := by simp [r_box]
    have her_eq :
        (∏ i ∈ Finset.univ.erase i₀, (2 * r_box i)) = ((d : ℝ)⁻¹) ^ (d - 1) := by
      have hconst : ∀ i ∈ Finset.univ.erase i₀, 2 * r_box i = (d : ℝ)⁻¹ := by
        intro i hi
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        dsimp only [r_box]; simp only [hne, ↓reduceIte]; field_simp [hd_rpos.ne']
      rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    rw [h0_eq, her_eq]
  have hR_bound : R ≤ B_cov := by
    have hpow2 : ((2 : ℝ≥0∞) ^ (Module.finrank ℝ E)) = ENNReal.ofReal ((2 : ℝ) ^ d) := by
      rw [hfin_E, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    have hrhs_le :
        volume (ZSpan.fundamentalDomain b_E) * (2 : ℝ≥0∞) ^ (Module.finrank ℝ E) ≤
          ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)| * (2 : ℝ) ^ d) := by
      calc
        volume (ZSpan.fundamentalDomain b_E) * (2 : ℝ≥0∞) ^ (Module.finrank ℝ E)
          ≤ ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) *
              ENNReal.ofReal ((2 : ℝ) ^ d) := by
            rw [hpow2]
            gcongr
            exact volume_eucl_fundamentalDomain_le_sqrt_discr' (K := K)
        _ = ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)| * (2 : ℝ) ^ d) := by
            rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    have hcomb := hvol_B.symm.trans_le (hvol_le.trans hrhs_le)
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
    have hd_pow_pos : 0 < ((d : ℝ)) ^ (d - 1) := pow_pos hd_rpos _
    have hmul_d := mul_le_mul_of_nonneg_right hreal hd_pow_pos.le
    have hcancel :
        (2 * R * ((d : ℝ)⁻¹) ^ (d - 1)) * ((d : ℝ)) ^ (d - 1) = 2 * R := by
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hd_rpos.ne', one_pow, mul_one]
    rw [hcancel] at hmul_d
    have hR_le1 : R ≤ (2 : ℝ) ^ d * ((d : ℝ)) ^ (d - 1) * Real.sqrt |(NumberField.discr K : ℝ)| := by
      linarith
    have hfactor_le : (2 : ℝ) ^ d * ((d : ℝ)) ^ (d - 1) ≤ ((4 * d : ℕ) : ℝ) ^ d := by
      have hd_pow_le : ((d : ℝ)) ^ (d - 1) ≤ ((d : ℝ)) ^ d :=
        pow_le_pow_right₀ hd_ge1 (Nat.sub_le d 1)
      calc
        (2 : ℝ) ^ d * ((d : ℝ)) ^ (d - 1)
          ≤ (2 : ℝ) ^ d * ((d : ℝ)) ^ d := by gcongr
        _ = (2 * (d : ℝ)) ^ d := (mul_pow 2 (d : ℝ) d).symm
        _ ≤ ((4 * d : ℕ) : ℝ) ^ d := by
            refine pow_le_pow_left₀ (by positivity) ?_ d
            push_cast; linarith
    exact hR_le1.trans (mul_le_mul_of_nonneg_right hfactor_le (Real.sqrt_nonneg _))
  refine ⟨q, fun w => ?_⟩
  have hw_le : mixedEmbedding.normAtPlace w (s_mix - mixedEmbedding K (q : K)) ≤ R := by
    rw [← hu_toMixed]; exact normAtPlace_le_eucl_norm u w
  exact hw_le.trans hR_bound

private lemma exists_add_eq_one_of_disjoint_places {K : Type*} [Field K] [NumberField K]
    (A B : Finset (FinitePlace K)) (hdisj : Disjoint A B) :
    ∃ d₁ m₁ : 𝓞 K,
      d₁ + m₁ = 1 ∧
      (∀ v ∈ A, d₁ ∈ v.maximalIdeal.asIdeal) ∧
      (∀ v ∈ B, m₁ ∈ v.maximalIdeal.asIdeal) := by
  have hcop :
      IsCoprime
        (∏ v ∈ A, v.maximalIdeal.asIdeal)
        (∏ v ∈ B, v.maximalIdeal.asIdeal) := by
    refine IsCoprime.prod_left fun v₁ hv₁ => IsCoprime.prod_right fun v₂ hv₂ => ?_
    have hne : v₁ ≠ v₂ := fun heq => Finset.disjoint_left.mp hdisj hv₁ (heq ▸ hv₂)
    rw [Ideal.isCoprime_iff_sup_eq]
    refine Ideal.IsMaximal.coprime_of_ne v₁.maximalIdeal.isMaximal v₂.maximalIdeal.isMaximal ?_
    intro heq
    exact hne (NumberField.FinitePlace.maximalIdeal_injective
      (IsDedekindDomain.HeightOneSpectrum.ext_iff.mpr heq))
  obtain ⟨d₁, hd₁_mem, m₁, hm₁_mem, hdm_eq⟩ := Ideal.isCoprime_iff_exists.mp hcop
  refine ⟨d₁, m₁, hdm_eq, fun v hv => ?_, fun v hv => ?_⟩
  · exact (Ideal.prod_le_inf.trans (Finset.inf_le hv)) hd₁_mem
  · exact (Ideal.prod_le_inf.trans (Finset.inf_le hv)) hm₁_mem

/-- For any nonzero ideal `I ≠ ⊥` of `𝓞 K` and any nonzero `δ₁ ∈ I` (`δ₁ ≠ 0`), constructs a
nonzero `δ ∈ I` such that `δ ∉ I * 𝔭.asIdeal` for every maximal ideal `𝔭` containing `I`, while
`w ((Ideal.absNorm I : K) * (δ₁ : K)) ≤ w (δ : K) ≤ 2 * (⌈B_cov⌉₊ + 2) * w ((Ideal.absNorm I : K) * (δ₁ : K))`
at every infinite place `w : InfinitePlace K`. -/
lemma exists_non_square_factor_generator_in_ideal
    {K : Type*} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hI_ne : I ≠ ⊥)
    {δ₁ : 𝓞 K} (hδ₁_mem : δ₁ ∈ I) (hδ₁_ne : δ₁ ≠ 0) :
    let d := Module.finrank ℚ K
    let B_cov : ℝ := ((4 * d : ℕ) : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)|
    let k₀ : ℕ := ⌈B_cov⌉₊ + 2
    ∃ δ : 𝓞 K,
      δ ≠ 0 ∧
      δ ∈ I ∧
      (∀ 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K), I ≤ 𝔭.asIdeal → δ ∉ I * 𝔭.asIdeal) ∧
      (∀ w : InfinitePlace K,
        w ((Ideal.absNorm I : K) * (δ₁ : K)) ≤ w (δ : K) ∧
          w (δ : K) ≤
            (2 * (k₀ : ℝ)) * w ((Ideal.absNorm I : K) * (δ₁ : K))) := by
  intro d B_cov k₀
  have hN_ne : Ideal.absNorm I ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hI_ne
  have hN_K_ne : ((Ideal.absNorm I : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hN_ne
  let S_N : Finset (FinitePlace K) := sUnitSupport ((Ideal.absNorm I : ℕ) : K) hN_K_ne
  let S_I : Finset (FinitePlace K) := S_N.filter fun v => I ≤ v.maximalIdeal.asIdeal
  have hmem_SI_of_le :
      ∀ 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        I ≤ 𝔭.asIdeal → FinitePlace.equivHeightOneSpectrum.symm 𝔭 ∈ S_I := by
    intro 𝔭 hle
    let v := FinitePlace.equivHeightOneSpectrum.symm 𝔭
    have hv_max : v.maximalIdeal = 𝔭 := FinitePlace.equivHeightOneSpectrum.apply_symm_apply 𝔭
    refine Finset.mem_filter.mpr ⟨(mem_sUnitSupport_iff hN_K_ne v).mpr ?_, ?_⟩
    · intro hv1
      have hN_in_I : (Ideal.absNorm I : 𝓞 K) ∈ I := Ideal.absNorm_mem I
      have hN_in_p : (Ideal.absNorm I : 𝓞 K) ∈ v.maximalIdeal.asIdeal := by
        rw [hv_max]; exact hle hN_in_I
      have hlt1 : v (((Ideal.absNorm I : 𝓞 K) : K)) < 1 := by
        rw [← FinitePlace.norm_embedding_eq, NumberField.RingOfIntegers.coe_eq_algebraMap]
        exact (FinitePlace.norm_lt_one_iff_mem K v.maximalIdeal _).mpr hN_in_p
      have hcast : (((Ideal.absNorm I : 𝓞 K) : K)) = ((Ideal.absNorm I : ℕ) : K) := by simp
      rw [hcast] at hlt1
      linarith
    · rw [hv_max]; exact hle
  -- For each `v ∈ S_I`, `I * v.maximalIdeal.asIdeal < I`, so pick `y_v ∈ I \ (I * v.maximalIdeal.asIdeal)`
  have hex_yv : ∀ v ∈ S_I, ∃ y_v : 𝓞 K, y_v ∈ I ∧ y_v ∉ I * v.maximalIdeal.asIdeal := by
    intro v _
    by_contra hall
    push Not at hall
    have hI_le : I ≤ I * v.maximalIdeal.asIdeal := fun x hx => hall x hx
    have hI_eq : I * v.maximalIdeal.asIdeal = I * (1 : Ideal (𝓞 K)) := by
      rw [mul_one]
      exact le_antisymm Ideal.mul_le_left hI_le
    have hp_top : v.maximalIdeal.asIdeal = (1 : Ideal (𝓞 K)) :=
      mul_left_cancel₀ hI_ne hI_eq
    rw [Ideal.one_eq_top] at hp_top
    exact v.maximalIdeal.isPrime.ne_top hp_top
  let y_choice : FinitePlace K → 𝓞 K := fun v =>
    if hv : v ∈ S_I then (hex_yv v hv).choose else 0
  have hy_in_I : ∀ v ∈ S_I, y_choice v ∈ I := fun v hv => by
    simp only [y_choice, hv, ↓reduceDIte]
    exact (hex_yv v hv).choose_spec.1
  have hy_not_Ip : ∀ v ∈ S_I, y_choice v ∉ I * v.maximalIdeal.asIdeal := fun v hv => by
    simp only [y_choice, hv, ↓reduceDIte]
    exact (hex_yv v hv).choose_spec.2
  have hex_ev :
      ∀ v ∈ S_I,
        ∃ e_v : 𝓞 K,
          1 - e_v ∈ v.maximalIdeal.asIdeal ∧
          ∀ u ∈ S_I.erase v, e_v ∈ u.maximalIdeal.asIdeal := by
    intro v hv
    obtain ⟨d_v, e_v, hsum, hdv, hev⟩ :=
      exists_add_eq_one_of_disjoint_places ({v} : Finset (FinitePlace K)) (S_I.erase v)
        (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v S_I))
    refine ⟨e_v, ?_, hev⟩
    have h1 : 1 - e_v = d_v := by linear_combination -hsum
    rw [h1]; exact hdv v (Finset.mem_singleton_self v)
  let e_choice : FinitePlace K → 𝓞 K := fun v =>
    if hv : v ∈ S_I then (hex_ev v hv).choose else 0
  let y : 𝓞 K := ∑ v ∈ S_I, e_choice v * y_choice v
  have hy_mem : y ∈ I :=
    Ideal.sum_mem I fun v hv => Ideal.mul_mem_left I _ (hy_in_I v hv)
  have hy_notMem : ∀ v ∈ S_I, y ∉ I * v.maximalIdeal.asIdeal := by
    intro v hv hy_bad
    have hsplit :
        y = e_choice v * y_choice v + ∑ u ∈ S_I.erase v, e_choice u * y_choice u :=
      (Finset.add_sum_erase S_I (fun u => e_choice u * y_choice u) hv).symm
    have her_in : (∑ u ∈ S_I.erase v, e_choice u * y_choice u) ∈ I * v.maximalIdeal.asIdeal := by
      refine Ideal.sum_mem _ fun u hu => ?_
      have hu_SI : u ∈ S_I := Finset.mem_of_mem_erase hu
      have hv_er_u : v ∈ S_I.erase u :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1.symm, hv⟩
      have heu_in_v : e_choice u ∈ v.maximalIdeal.asIdeal := by
        simp only [e_choice, hu_SI, ↓reduceDIte]
        exact (hex_ev u hu_SI).choose_spec.2 v hv_er_u
      rw [mul_comm (e_choice u) (y_choice u)]
      exact Ideal.mul_mem_mul (hy_in_I u hu_SI) heu_in_v
    have hev_yv_in : e_choice v * y_choice v ∈ I * v.maximalIdeal.asIdeal := by
      have hsub : e_choice v * y_choice v = y - ∑ u ∈ S_I.erase v, e_choice u * y_choice u := by
        rw [hsplit]; ring
      rw [hsub]
      exact Ideal.sub_mem _ hy_bad her_in
    have h1_sub_in : (1 - e_choice v) * y_choice v ∈ I * v.maximalIdeal.asIdeal := by
      have h1_in_v : 1 - e_choice v ∈ v.maximalIdeal.asIdeal := by
        simp only [e_choice, hv, ↓reduceDIte]
        exact (hex_ev v hv).choose_spec.1
      rw [mul_comm (1 - e_choice v) (y_choice v)]
      exact Ideal.mul_mem_mul (hy_in_I v hv) h1_in_v
    have hyv_in : y_choice v ∈ I * v.maximalIdeal.asIdeal := by
      have hrw : y_choice v = e_choice v * y_choice v + (1 - e_choice v) * y_choice v := by ring
      rw [hrw]
      exact Ideal.add_mem _ hev_yv_in h1_sub_in
    exact hy_not_Ip v hv hyv_in
  let M_mod : 𝓞 K := (Ideal.absNorm I : 𝓞 K) * δ₁
  have hM_ne : M_mod ≠ 0 := by
    dsimp only [M_mod]
    have hN_OK_ne : (Ideal.absNorm I : 𝓞 K) ≠ 0 := fun h0 =>
      hN_K_ne (by simpa using congrArg (algebraMap (𝓞 K) K) h0)
    exact mul_ne_zero hN_OK_ne hδ₁_ne
  have hMK_ne : (M_mod : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hM_ne
  have hMK_eq : (M_mod : K) = (Ideal.absNorm I : K) * (δ₁ : K) := by
    dsimp only [M_mod]; push_cast; rfl
  obtain ⟨q, hq_arch⟩ := exists_ringOfIntegers_arch_approx ((y : K) / (M_mod : K))
  let δ : 𝓞 K := y + ((k₀ : 𝓞 K) - q) * M_mod
  have hδ_in_I : δ ∈ I := by
    dsimp only [δ, M_mod]
    exact Ideal.add_mem I hy_mem (Ideal.mul_mem_left I _ (Ideal.mul_mem_left I _ hδ₁_mem))
  have hδ_not_Ip :
      ∀ 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K), I ≤ 𝔭.asIdeal → δ ∉ I * 𝔭.asIdeal := by
    intro 𝔭 hle hδ_bad
    let v := FinitePlace.equivHeightOneSpectrum.symm 𝔭
    have hv_max : v.maximalIdeal = 𝔭 := FinitePlace.equivHeightOneSpectrum.apply_symm_apply 𝔭
    have hv_SI : v ∈ S_I := hmem_SI_of_le 𝔭 hle
    have hM_in_Ip : M_mod ∈ I * 𝔭.asIdeal := by
      dsimp only [M_mod]
      rw [mul_comm (Ideal.absNorm I : 𝓞 K) δ₁]
      exact Ideal.mul_mem_mul hδ₁_mem (hle (Ideal.absNorm_mem I))
    have hy_eq : y = δ - ((k₀ : 𝓞 K) - q) * M_mod := by dsimp only [δ]; ring
    have hy_in_Ip : y ∈ I * v.maximalIdeal.asIdeal := by
      rw [hv_max, hy_eq]
      exact Ideal.sub_mem _ hδ_bad (Ideal.mul_mem_left _ _ hM_in_Ip)
    exact hy_notMem v hv_SI hy_in_Ip
  have hB_cov_nn : 0 ≤ B_cov := by
    dsimp only [B_cov]; positivity
  have hk₀_gt : B_cov + 1 ≤ (k₀ : ℝ) := by
    dsimp only [k₀]
    push_cast
    linarith [Nat.le_ceil B_cov]
  have harch :
      ∀ w : InfinitePlace K,
        w ((Ideal.absNorm I : K) * (δ₁ : K)) ≤ w (δ : K) ∧
          w (δ : K) ≤ (2 * (k₀ : ℝ)) * w ((Ideal.absNorm I : K) * (δ₁ : K)) := by
    intro w
    have hδ_div :
        (δ : K) = (M_mod : K) * ((k₀ : K) + ((y : K) / (M_mod : K) - (q : K))) := by
      dsimp only [δ]
      push_cast
      field_simp [hMK_ne]
      ring
    set r_err : K := (y : K) / (M_mod : K) - (q : K)
    have hr_le : w r_err ≤ B_cov := hq_arch w
    have hwk₀ : w (k₀ : K) = (k₀ : ℝ) := by
      have h1 : ((k₀ : ℕ) : K) = ((k₀ : ℤ) : K) := by norm_cast
      rw [h1, InfinitePlace.map_intCast]
      simp
    have hupper_fac : w ((k₀ : K) + r_err) ≤ 2 * (k₀ : ℝ) := by
      calc
        w ((k₀ : K) + r_err) ≤ w (k₀ : K) + w r_err := w.1.add_le _ _
        _ ≤ (k₀ : ℝ) + B_cov := by rw [hwk₀]; linarith
        _ ≤ 2 * (k₀ : ℝ) := by linarith
    have hlower_fac : (1 : ℝ) ≤ w ((k₀ : K) + r_err) := by
      have htri : w (k₀ : K) ≤ w ((k₀ : K) + r_err) + w (-r_err) := by
        have hrw : (k₀ : K) = ((k₀ : K) + r_err) + (-r_err) := by ring
        conv_lhs => rw [hrw]
        exact w.1.add_le _ _
      have hw_neg : w (-r_err) = w r_err := w.1.map_neg r_err
      rw [hwk₀, hw_neg] at htri
      linarith
    have hM_pos : 0 < w (M_mod : K) := InfinitePlace.pos_iff.mpr hMK_ne
    rw [← hMK_eq, hδ_div, _root_.map_mul]
    refine ⟨?_, ?_⟩
    · calc
        w (M_mod : K) = w (M_mod : K) * 1 := (mul_one _).symm
        _ ≤ w (M_mod : K) * w ((k₀ : K) + r_err) :=
          mul_le_mul_of_nonneg_left hlower_fac hM_pos.le
    · calc
        w (M_mod : K) * w ((k₀ : K) + r_err)
          ≤ w (M_mod : K) * (2 * (k₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hupper_fac hM_pos.le
        _ = (2 * (k₀ : ℝ)) * w (M_mod : K) := mul_comm _ _
  have hδ_ne : δ ≠ 0 := by
    obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
    intro h0
    have h1 := (harch w₀).1
    have hδ0 : w₀ (δ : K) = 0 := by
      rw [h0, NumberField.RingOfIntegers.coe_eq_algebraMap, RingHom.map_zero, _root_.map_zero]
    rw [← hMK_eq, hδ0] at h1
    exact (not_lt_of_ge h1) (InfinitePlace.pos_iff.mpr hMK_ne)
  exact ⟨δ, hδ_ne, hδ_in_I, hδ_not_Ip, harch⟩

/-- Given `a₀, a₁, b₀, b₁, δ : 𝓞 K` with `a₀ * b₁ - a₁ * b₀ = δ`, `δ ≠ 0`, and
`∀ 𝔭 : HeightOneSpectrum (𝓞 K), Ideal.span {a₀, a₁} ≤ 𝔭.asIdeal → δ ∉ Ideal.span {a₀, a₁} * 𝔭.asIdeal`,
constructs `t, v₀, v₁ : 𝓞 K` such that `(a₀ + t * b₀) * v₁ - (a₁ + t * b₁) * v₀ = 1`
(an explicit matrix in `SL₂(𝓞 K)` with first row `(a₀ + t * b₀, a₁ + t * b₁)`) and
`w (δ : K) ≤ w (t : K) ≤ 2 * (⌈B_cov⌉₊ + 2) * w (δ : K)` at every `w : InfinitePlace K`. -/
lemma exists_coprime_column_and_bezout_of_det
    {K : Type*} [Field K] [NumberField K]
    {a₀ a₁ b₀ b₁ δ : 𝓞 K} (hdet : a₀ * b₁ - a₁ * b₀ = δ) (hδ_ne : δ ≠ 0)
    (hδ_nsq : ∀ 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      Ideal.span ({a₀, a₁} : Set (𝓞 K)) ≤ 𝔭.asIdeal →
        δ ∉ Ideal.span ({a₀, a₁} : Set (𝓞 K)) * 𝔭.asIdeal) :
    let d := Module.finrank ℚ K
    let B_cov : ℝ := ((4 * d : ℕ) : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)|
    let k₀ : ℕ := ⌈B_cov⌉₊ + 2
    ∃ t v₀ v₁ : 𝓞 K,
      (a₀ + t * b₀) * v₁ - (a₁ + t * b₁) * v₀ = 1 ∧
      (∀ w : InfinitePlace K,
        w (δ : K) ≤ w (t : K) ∧ w (t : K) ≤ (2 * (k₀ : ℝ)) * w (δ : K)) := by
  intro d B_cov k₀
  let I : Ideal (𝓞 K) := Ideal.span ({a₀, a₁} : Set (𝓞 K))
  have hδK_ne : (δ : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hδ_ne
  let S_δ : Finset (FinitePlace K) := sUnitSupport (δ : K) hδK_ne
  let A_δ : Finset (FinitePlace K) := S_δ.filter fun v => I ≤ v.maximalIdeal.asIdeal
  let B_δ : Finset (FinitePlace K) := S_δ.filter fun v => ¬ (I ≤ v.maximalIdeal.asIdeal)
  have hdisj : Disjoint A_δ B_δ := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    exact (Finset.mem_filter.mp hvB).2 (Finset.mem_filter.mp hvA).2
  obtain ⟨d₁, t₀, hdt_eq, hd₁_mem, ht₀_mem⟩ :=
    exists_add_eq_one_of_disjoint_places A_δ B_δ hdisj
  obtain ⟨q_t, hqt_arch⟩ := exists_ringOfIntegers_arch_approx ((t₀ : K) / (δ : K))
  let t : 𝓞 K := t₀ + ((k₀ : 𝓞 K) - q_t) * δ
  let u₀ : 𝓞 K := a₀ + t * b₀
  let u₁ : 𝓞 K := a₁ + t * b₁
  -- Show `Ideal.span {u₀, u₁} = ⊤` by ruling out any containing maximal ideal `𝔭_max`
  have hspan_top : Ideal.span ({u₀, u₁} : Set (𝓞 K)) = ⊤ := by
    by_contra hne_top
    obtain ⟨𝔪, h𝔪_max, hle_𝔪⟩ := Ideal.exists_le_maximal _ hne_top
    have h𝔪_ne_bot : 𝔪 ≠ ⊥ := by
      intro hbot
      have hu₀_0 : u₀ = 0 :=
        Ideal.mem_bot.mp (hbot ▸ hle_𝔪 (Ideal.subset_span (Set.mem_insert u₀ _)))
      have hu₁_0 : u₁ = 0 :=
        Ideal.mem_bot.mp
          (hbot ▸ hle_𝔪 (Ideal.subset_span (Set.mem_insert_of_mem u₀ (Set.mem_singleton u₁))))
      have hδ0 : δ = 0 := by
        have hid : b₁ * u₀ - b₀ * u₁ = δ := by
          dsimp only [u₀, u₁]; rw [← hdet]; ring
        rw [hu₀_0, hu₁_0, mul_zero, mul_zero, sub_self] at hid
        exact hid.symm
      exact hδ_ne hδ0
    let 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨𝔪, h𝔪_max.isPrime, h𝔪_ne_bot⟩
    let v : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm 𝔭
    have hv_max : v.maximalIdeal = 𝔭 := FinitePlace.equivHeightOneSpectrum.apply_symm_apply 𝔭
    have hv_as : v.maximalIdeal.asIdeal = 𝔪 := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hv_max
    have hu₀_in : u₀ ∈ 𝔪 := hle_𝔪 (Ideal.subset_span (Set.mem_insert u₀ _))
    have hu₁_in : u₁ ∈ 𝔪 :=
      hle_𝔪 (Ideal.subset_span (Set.mem_insert_of_mem u₀ (Set.mem_singleton u₁)))
    have hδ_in_𝔪 : δ ∈ 𝔪 := by
      have hid : b₁ * u₀ - b₀ * u₁ = δ := by dsimp only [u₀, u₁]; rw [← hdet]; ring
      rw [← hid]
      exact Ideal.sub_mem 𝔪 (Ideal.mul_mem_left 𝔪 b₁ hu₀_in) (Ideal.mul_mem_left 𝔪 b₀ hu₁_in)
    have hv_Sδ : v ∈ S_δ := by
      refine (mem_sUnitSupport_iff hδK_ne v).mpr fun hv1 => ?_
      have hlt1 : v (δ : K) < 1 := by
        rw [← FinitePlace.norm_embedding_eq, NumberField.RingOfIntegers.coe_eq_algebraMap]
        exact (FinitePlace.norm_lt_one_iff_mem K v.maximalIdeal δ).mpr (hv_as ▸ hδ_in_𝔪)
      linarith
    by_cases hI_le : I ≤ 𝔪
    · have hv_A : v ∈ A_δ := Finset.mem_filter.mpr ⟨hv_Sδ, hv_as.symm ▸ hI_le⟩
      have h1_sub_t : 1 - t ∈ 𝔪 := by
        have hrw : 1 - t = d₁ - ((k₀ : 𝓞 K) - q_t) * δ := by
          dsimp only [t]
          linear_combination -hdt_eq
        rw [hrw]
        exact Ideal.sub_mem 𝔪 (hv_as ▸ hd₁_mem v hv_A) (Ideal.mul_mem_left 𝔪 _ hδ_in_𝔪)
      have ha₀_in : a₀ ∈ 𝔪 := hI_le (Ideal.subset_span (Set.mem_insert a₀ _))
      have ha₁_in : a₁ ∈ 𝔪 :=
        hI_le (Ideal.subset_span (Set.mem_insert_of_mem a₀ (Set.mem_singleton a₁)))
      have hb₀_in : b₀ ∈ 𝔪 := by
        have hrw : b₀ = (u₀ - a₀) + (1 - t) * b₀ := by dsimp only [u₀]; ring
        rw [hrw]
        exact Ideal.add_mem 𝔪 (Ideal.sub_mem 𝔪 hu₀_in ha₀_in) (Ideal.mul_mem_right b₀ 𝔪 h1_sub_t)
      have hb₁_in : b₁ ∈ 𝔪 := by
        have hrw : b₁ = (u₁ - a₁) + (1 - t) * b₁ := by dsimp only [u₁]; ring
        rw [hrw]
        exact Ideal.add_mem 𝔪 (Ideal.sub_mem 𝔪 hu₁_in ha₁_in) (Ideal.mul_mem_right b₁ 𝔪 h1_sub_t)
      have hδ_in_I𝔪 : δ ∈ I * 𝔭.asIdeal := by
        rw [← hdet]
        have h1 : a₀ * b₁ ∈ I * 𝔪 :=
          Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert a₀ _)) hb₁_in
        have h2 : a₁ * b₀ ∈ I * 𝔪 :=
          Ideal.mul_mem_mul
            (Ideal.subset_span (Set.mem_insert_of_mem a₀ (Set.mem_singleton a₁))) hb₀_in
        exact Ideal.sub_mem (I * 𝔪) h1 h2
      exact hδ_nsq 𝔭 hI_le hδ_in_I𝔪
    · have hv_B : v ∈ B_δ := Finset.mem_filter.mpr ⟨hv_Sδ, fun h => hI_le (hv_as ▸ h)⟩
      have ht_in : t ∈ 𝔪 :=
        Ideal.add_mem 𝔪 (hv_as ▸ ht₀_mem v hv_B) (Ideal.mul_mem_left 𝔪 _ hδ_in_𝔪)
      have ha₀_in : a₀ ∈ 𝔪 := by
        have hrw : a₀ = u₀ - t * b₀ := by dsimp only [u₀]; ring
        rw [hrw]
        exact Ideal.sub_mem 𝔪 hu₀_in (Ideal.mul_mem_right b₀ 𝔪 ht_in)
      have ha₁_in : a₁ ∈ 𝔪 := by
        have hrw : a₁ = u₁ - t * b₁ := by dsimp only [u₁]; ring
        rw [hrw]
        exact Ideal.sub_mem 𝔪 hu₁_in (Ideal.mul_mem_right b₁ 𝔪 ht_in)
      have hI_sub : I ≤ 𝔪 := by
        dsimp only [I]
        rw [Ideal.span_le]
        rintro x (rfl | rfl)
        · exact ha₀_in
        · exact ha₁_in
      exact hI_le hI_sub
  have h1_mem : (1 : 𝓞 K) ∈ Ideal.span ({u₀, u₁} : Set (𝓞 K)) := by
    rw [hspan_top]; exact Submodule.mem_top
  rw [Ideal.mem_span_pair] at h1_mem
  obtain ⟨r₀, r₁, hr_eq⟩ := h1_mem
  have hbez : u₀ * r₀ - u₁ * (-r₁) = 1 := by linear_combination hr_eq
  have hk₀_gt : B_cov + 1 ≤ (k₀ : ℝ) := by
    dsimp only [k₀]; push_cast; linarith [Nat.le_ceil B_cov]
  refine ⟨t, -r₁, r₀, hbez, fun w => ?_⟩
  have ht_div : (t : K) = (δ : K) * ((k₀ : K) + ((t₀ : K) / (δ : K) - (q_t : K))) := by
    dsimp only [t]; push_cast; field_simp [hδK_ne]; ring
  set r_err : K := (t₀ : K) / (δ : K) - (q_t : K)
  have hr_le : w r_err ≤ B_cov := hqt_arch w
  have hwk₀ : w (k₀ : K) = (k₀ : ℝ) := by
    have h1 : ((k₀ : ℕ) : K) = ((k₀ : ℤ) : K) := by norm_cast
    rw [h1, InfinitePlace.map_intCast]; simp
  have hupper_fac : w ((k₀ : K) + r_err) ≤ 2 * (k₀ : ℝ) := by
    calc
      w ((k₀ : K) + r_err) ≤ w (k₀ : K) + w r_err := w.1.add_le _ _
      _ ≤ (k₀ : ℝ) + B_cov := by rw [hwk₀]; linarith
      _ ≤ 2 * (k₀ : ℝ) := by linarith
  have hlower_fac : (1 : ℝ) ≤ w ((k₀ : K) + r_err) := by
    have htri : w (k₀ : K) ≤ w ((k₀ : K) + r_err) + w (-r_err) := by
      have hrw : (k₀ : K) = ((k₀ : K) + r_err) + (-r_err) := by ring
      conv_lhs => rw [hrw]
      exact w.1.add_le _ _
    have hw_neg : w (-r_err) = w r_err := w.1.map_neg r_err
    rw [hwk₀, hw_neg] at htri
    linarith
  have hδw_pos : 0 < w (δ : K) := InfinitePlace.pos_iff.mpr hδK_ne
  rw [ht_div, _root_.map_mul]
  exact ⟨(mul_one (w (δ : K))).symm.le.trans (mul_le_mul_of_nonneg_left hlower_fac hδw_pos.le),
    (mul_le_mul_of_nonneg_left hupper_fac hδw_pos.le).trans_eq (mul_comm _ _)⟩


/-! ## Section 3: Sharp `1 / (n - 2)` Archimedean Julia–Minkowski `SL₂(𝓞 K)` Reduction -/

private def real2x2LinearMap (M : Matrix (Fin 2) (Fin 2) ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (M 0 0 * p.1 + M 0 1 * p.2, M 1 0 * p.1 + M 1 1 * p.2)
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' c p := by ext <;> dsimp <;> ring

private def fin2EquivRealProd : (Fin 2 → ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  map_add' f g := rfl
  map_smul' c f := rfl
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv p := by cases p; rfl

private lemma det_real2x2LinearMap (M : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearMap.det (real2x2LinearMap M) = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := (Pi.basisFun ℝ (Fin 2)).map fin2EquivRealProd
  rw [← LinearMap.det_toMatrix b (real2x2LinearMap M)]
  have hmat : LinearMap.toMatrix b b (real2x2LinearMap M) = M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, b, fin2EquivRealProd, real2x2LinearMap, Pi.basisFun_apply]
  rw [hmat, Matrix.det_fin_two]

private lemma volume_preimage_real_2x2_balls
    (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0)
    {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (_hr₁ : 0 < r₁) :
    volume ((real2x2LinearMap M) ⁻¹' (Metric.ball (0 : ℝ) r₀ ×ˢ Metric.ball (0 : ℝ) r₁)) =
      ENNReal.ofReal (4 * r₀ * r₁ / |M 0 0 * M 1 1 - M 0 1 * M 1 0|) := by
  have hdet' : LinearMap.det (real2x2LinearMap M) ≠ 0 := by
    rwa [det_real2x2LinearMap]
  rw [Measure.volume_eq_prod, Measure.addHaar_preimage_linearMap (volume.prod volume) hdet',
    det_real2x2LinearMap, Measure.prod_prod, Real.volume_ball, Real.volume_ball,
    abs_inv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private def complex2x2RealLinearMap (M : Matrix (Fin 2) (Fin 2) ℂ) : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ) where
  toFun p := (M 0 0 * p.1 + M 0 1 * p.2, M 1 0 * p.1 + M 1 1 * p.2)
  map_add' p q := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (by simp only [Prod.fst_add, Prod.snd_add]; ring)
  map_smul' c p := Prod.ext (Complex.ext (by simp; ring) (by simp; ring))
    (Complex.ext (by simp; ring) (by simp; ring))

private lemma complex2x2RealLinearMap_comp (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (complex2x2RealLinearMap A).comp (complex2x2RealLinearMap B) =
      complex2x2RealLinearMap (A * B) := by
  refine LinearMap.ext fun ⟨z₀, z₁⟩ => ?_
  apply Prod.ext
  · change A 0 0 * (B 0 0 * z₀ + B 0 1 * z₁) + A 0 1 * (B 1 0 * z₀ + B 1 1 * z₁) =
      (A * B) 0 0 * z₀ + (A * B) 0 1 * z₁
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · change A 1 0 * (B 0 0 * z₀ + B 0 1 * z₁) + A 1 1 * (B 1 0 * z₀ + B 1 1 * z₁) =
      (A * B) 1 0 * z₀ + (A * B) 1 1 * z₁
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring

private def fin2SumFin2EquivComplexProd : ((Fin 2 ⊕ Fin 2) → ℝ) ≃ₗ[ℝ] (ℂ × ℂ) where
  toFun f := (⟨f (Sum.inl 0), f (Sum.inl 1)⟩, ⟨f (Sum.inr 0), f (Sum.inr 1)⟩)
  invFun p := Sum.elim ![p.1.re, p.1.im] ![p.2.re, p.2.im]
  map_add' f g := by ext <;> rfl
  map_smul' c f := Prod.ext (Complex.ext (by simp) (by simp)) (Complex.ext (by simp) (by simp))
  left_inv f := by
    ext k
    rcases k with i | i <;> fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rfl

private lemma abs_det_complex2x2RealLinearMap (M : Matrix (Fin 2) (Fin 2) ℂ) :
    |LinearMap.det (complex2x2RealLinearMap M)| =
      ‖M 0 0 * M 1 1 - M 0 1 * M 1 0‖ ^ 2 := by
  let b : Module.Basis (Fin 2 ⊕ Fin 2) ℝ (ℂ × ℂ) :=
    (Pi.basisFun ℝ (Fin 2 ⊕ Fin 2)).map fin2SumFin2EquivComplexProd
  have hupp : ∀ u : ℂ, LinearMap.det (complex2x2RealLinearMap !![1, u; 0, 1]) = 1 := by
    intro u
    rw [← LinearMap.det_toMatrix b (complex2x2RealLinearMap !![1, u; 0, 1])]
    let B₁₂ : Matrix (Fin 2) (Fin 2) ℝ := !![u.re, -u.im; u.im, u.re]
    have hmat :
        LinearMap.toMatrix b b (complex2x2RealLinearMap !![1, u; 0, 1]) =
          Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) B₁₂ 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext r c
      rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [LinearMap.toMatrix_apply, b, fin2SumFin2EquivComplexProd,
          complex2x2RealLinearMap, Pi.basisFun_apply, B₁₂]
    rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hlow : ∀ u : ℂ, LinearMap.det (complex2x2RealLinearMap !![1, 0; u, 1]) = 1 := by
    intro u
    rw [← LinearMap.det_toMatrix b (complex2x2RealLinearMap !![1, 0; u, 1])]
    let B₂₁ : Matrix (Fin 2) (Fin 2) ℝ := !![u.re, -u.im; u.im, u.re]
    have hmat :
        LinearMap.toMatrix b b (complex2x2RealLinearMap !![1, 0; u, 1]) =
          Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 B₂₁ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext r c
      rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [LinearMap.toMatrix_apply, b, fin2SumFin2EquivComplexProd,
          complex2x2RealLinearMap, Pi.basisFun_apply, B₂₁]
    rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hdiag :
      ∀ c₀ c₁ : ℂ,
        LinearMap.det (complex2x2RealLinearMap !![c₀, 0; 0, c₁]) =
          ‖c₀‖ ^ 2 * ‖c₁‖ ^ 2 := by
    intro c₀ c₁
    rw [← LinearMap.det_toMatrix b (complex2x2RealLinearMap !![c₀, 0; 0, c₁])]
    let D₀ : Matrix (Fin 2) (Fin 2) ℝ := !![c₀.re, -c₀.im; c₀.im, c₀.re]
    let D₁ : Matrix (Fin 2) (Fin 2) ℝ := !![c₁.re, -c₁.im; c₁.im, c₁.re]
    have hmat :
        LinearMap.toMatrix b b (complex2x2RealLinearMap !![c₀, 0; 0, c₁]) =
          Matrix.fromBlocks D₀ 0 0 D₁ := by
      ext r c
      rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [LinearMap.toMatrix_apply, b, fin2SumFin2EquivComplexProd,
          complex2x2RealLinearMap, Pi.basisFun_apply, D₀, D₁]
    have hD₀ : D₀.det = ‖c₀‖ ^ 2 := by
      simp [D₀, Matrix.det_fin_two, Complex.sq_norm, Complex.normSq_apply]
    have hD₁ : D₁.det = ‖c₁‖ ^ 2 := by
      simp [D₁, Matrix.det_fin_two, Complex.sq_norm, Complex.normSq_apply]
    rw [hmat, Matrix.det_fromBlocks_zero₁₂, hD₀, hD₁]
  have hcase_nz :
      ∀ N : Matrix (Fin 2) (Fin 2) ℂ, N 0 0 ≠ 0 →
        |LinearMap.det (complex2x2RealLinearMap N)| =
          ‖N 0 0 * N 1 1 - N 0 1 * N 1 0‖ ^ 2 := by
    intro N hN00
    let Δ := N 0 0 * N 1 1 - N 0 1 * N 1 0
    have hfact :
        N = !![1, 0; N 1 0 / N 0 0, 1] * !![N 0 0, 0; 0, Δ / N 0 0] *
          !![1, N 0 1 / N 0 0; 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Δ] <;>
        field_simp [hN00]
      ring
    have hcomp :
        complex2x2RealLinearMap N =
          ((complex2x2RealLinearMap !![1, 0; N 1 0 / N 0 0, 1]).comp
            (complex2x2RealLinearMap !![N 0 0, 0; 0, Δ / N 0 0])).comp
            (complex2x2RealLinearMap !![1, N 0 1 / N 0 0; 0, 1]) := by
      rw [complex2x2RealLinearMap_comp, complex2x2RealLinearMap_comp, ← hfact]
    rw [hcomp, LinearMap.det_comp, LinearMap.det_comp, hlow, hdiag, hupp, one_mul, mul_one,
      norm_div, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hN00)),
      abs_of_nonneg (sq_nonneg _)]
  by_cases h00 : M 0 0 ≠ 0
  · exact hcase_nz M h00
  push Not at h00
  by_cases h01 : M 0 1 = 0
  · have hzero_row :
        complex2x2RealLinearMap M =
          (complex2x2RealLinearMap !![0, 0; 0, (1 : ℂ)]).comp (complex2x2RealLinearMap M) := by
      rw [complex2x2RealLinearMap_comp]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h01]
    have hdet0 : LinearMap.det (complex2x2RealLinearMap M) = 0 := by
      have h1 := congrArg LinearMap.det hzero_row
      rw [LinearMap.det_comp, hdiag 0 1, norm_zero, zero_pow (by norm_num), zero_mul,
        zero_mul] at h1
      exact h1
    rw [hdet0, abs_zero, h00, h01, zero_mul, zero_mul, sub_self, norm_zero, zero_pow (by norm_num)]
  · let S : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    have hS_sq : (complex2x2RealLinearMap S).comp (complex2x2RealLinearMap S) = LinearMap.id := by
      rw [complex2x2RealLinearMap_comp]
      have hSS : S * S = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hSS]
      refine LinearMap.ext fun ⟨z₀, z₁⟩ => ?_
      simp [complex2x2RealLinearMap]
    have habs_S : |LinearMap.det (complex2x2RealLinearMap S)| = 1 := by
      have hsq : (LinearMap.det (complex2x2RealLinearMap S)) ^ 2 = 1 := by
        rw [sq, ← LinearMap.det_comp, hS_sq, LinearMap.det_id]
      have hsq_abs : |LinearMap.det (complex2x2RealLinearMap S)| ^ 2 = 1 ^ 2 := by
        rw [sq_abs, hsq, one_pow]
      exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hsq_abs
    let M' : Matrix (Fin 2) (Fin 2) ℂ := M * S
    have hM'00 : M' 0 0 ≠ 0 := by
      have h : M' 0 0 = M 0 1 := by simp [M', S, Matrix.mul_apply, Fin.sum_univ_two]
      rwa [h]
    have hMS : M' * S = M := by
      dsimp only [M']
      rw [mul_assoc, show S * S = 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two],
        mul_one]
    have hdet_M' := hcase_nz M' hM'00
    have hM'_det : M' 0 0 * M' 1 1 - M' 0 1 * M' 1 0 = -(M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
      simp [M', S, Matrix.mul_apply, Fin.sum_univ_two]
    have hdet_M'_eq :
        |LinearMap.det (complex2x2RealLinearMap M')| =
          ‖M 0 0 * M 1 1 - M 0 1 * M 1 0‖ ^ 2 := by
      rw [hdet_M', hM'_det, norm_neg]
    have hLHS :
        |LinearMap.det (complex2x2RealLinearMap M)| =
          |LinearMap.det (complex2x2RealLinearMap M')| := by
      conv_lhs => rw [← hMS, ← complex2x2RealLinearMap_comp]
      rw [LinearMap.det_comp, abs_mul, habs_S, mul_one]
    exact hLHS.trans hdet_M'_eq

private lemma volume_preimage_complex_2x2_balls
    (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0)
    {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) :
    volume ((complex2x2RealLinearMap M) ⁻¹' (Metric.ball (0 : ℂ) r₀ ×ˢ Metric.ball (0 : ℂ) r₁)) =
      ENNReal.ofReal
        (Real.pi ^ 2 * r₀ ^ 2 * r₁ ^ 2 / ‖M 0 0 * M 1 1 - M 0 1 * M 1 0‖ ^ 2) := by
  have hdet' : LinearMap.det (complex2x2RealLinearMap M) ≠ 0 := by
    intro h0
    have habs := abs_det_complex2x2RealLinearMap M
    rw [h0, abs_zero] at habs
    exact hdet (norm_eq_zero.mp (sq_eq_zero_iff.mp habs.symm))
  rw [Measure.volume_eq_prod, Measure.addHaar_preimage_linearMap (volume.prod volume) hdet',
    abs_inv, abs_det_complex2x2RealLinearMap, Measure.prod_prod, Complex.volume_ball,
    Complex.volume_ball]
  have hpi : (↑NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [hpi, ← ENNReal.ofReal_pow hr₀.le, ← ENNReal.ofReal_pow hr₁.le,
    ← ENNReal.ofReal_mul (sq_nonneg r₀),
    ← ENNReal.ofReal_mul (sq_nonneg r₁),
    ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg r₀) Real.pi_nonneg),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))]
  congr 1
  ring

set_option linter.style.haveILetI false in
/-- Rank-2 Minkowski geometry-of-numbers lattice extraction in `(mixedEmbedding.mixedSpace K)²`
for adelic `2 × 2` real and complex boxes. -/
private lemma exists_ne_zero_ringOfIntegers_pair_of_adelic_2x2_boxes
    {K : Type*} [Field K] [NumberField K]
    (A_R : {w : InfinitePlace K // w.IsReal} → Matrix (Fin 2) (Fin 2) ℝ)
    (r_R : {w : InfinitePlace K // w.IsReal} → Fin 2 → ℝ)
    (A_C : {w : InfinitePlace K // w.IsComplex} → Matrix (Fin 2) (Fin 2) ℂ)
    (r_C : {w : InfinitePlace K // w.IsComplex} → Fin 2 → ℝ)
    (hr_R_pos : ∀ w i, 0 < r_R w i)
    (hr_C_pos : ∀ w i, 0 < r_C w i)
    (hdet_R : ∀ w, A_R w 0 0 * A_R w 1 1 - A_R w 0 1 * A_R w 1 0 ≠ 0)
    (hdet_C : ∀ w, A_C w 0 0 * A_C w 1 1 - A_C w 0 1 * A_C w 1 0 ≠ 0)
    (hvol_gt :
      |(NumberField.discr K : ℝ)| * (4 : ℝ) ^ (Module.finrank ℚ K) <
        (∏ w : {w : InfinitePlace K // w.IsReal},
          (4 * r_R w 0 * r_R w 1 / |A_R w 0 0 * A_R w 1 1 - A_R w 0 1 * A_R w 1 0|)) *
        (∏ w : {w : InfinitePlace K // w.IsComplex},
          (Real.pi ^ 2 * (r_C w 0) ^ 2 * (r_C w 1) ^ 2 /
            ‖A_C w 0 0 * A_C w 1 1 - A_C w 0 1 * A_C w 1 0‖ ^ 2))) :
    ∃ a₀ a₁ : 𝓞 K,
      (a₀ ≠ 0 ∨ a₁ ≠ 0) ∧
      (∀ w : {w : InfinitePlace K // w.IsReal},
        let x₀ := InfinitePlace.embedding_of_isReal w.2 (a₀ : K)
        let x₁ := InfinitePlace.embedding_of_isReal w.2 (a₁ : K)
        |A_R w 0 0 * x₀ + A_R w 0 1 * x₁| < r_R w 0 ∧
        |A_R w 1 0 * x₀ + A_R w 1 1 * x₁| < r_R w 1) ∧
      (∀ w : {w : InfinitePlace K // w.IsComplex},
        let z₀ := w.1.embedding (a₀ : K)
        let z₁ := w.1.embedding (a₁ : K)
        ‖A_C w 0 0 * z₀ + A_C w 0 1 * z₁‖ < r_C w 0 ∧
        ‖A_C w 1 0 * z₀ + A_C w 1 1 * z₁‖ < r_C w 1) := by
  let M₁ := mixedEmbedding.mixedSpace K
  let M₂ := M₁ × M₁
  let d : ℕ := Module.finrank ℚ K
  have hfin_M₂ : Module.finrank ℝ M₂ = 2 * d := by
    dsimp only [M₂, M₁, d]
    rw [Module.finrank_prod, mixedEmbedding.finrank K, two_mul]
  let b₁ := mixedEmbedding.latticeBasis K
  let b₂ := b₁.prod b₁
  have hfund_sub :
      ZSpan.fundamentalDomain b₂ =
        (ZSpan.fundamentalDomain b₁) ×ˢ (ZSpan.fundamentalDomain b₁) := by
    ext ⟨z₀, z₁⟩
    simp only [ZSpan.mem_fundamentalDomain, Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun i => by simpa [b₂, Module.Basis.prod_repr_inl] using h (Sum.inl i),
        fun j => by simpa [b₂, Module.Basis.prod_repr_inr] using h (Sum.inr j)⟩
    · rintro ⟨h₀, h₁⟩ (i | j)
      · simpa [b₂, Module.Basis.prod_repr_inl] using h₀ i
      · simpa [b₂, Module.Basis.prod_repr_inr] using h₁ j
  have hvol_b₁ :
      volume (ZSpan.fundamentalDomain b₁) ≤
        ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) := by
    rw [mixedEmbedding.volume_fundamentalDomain_latticeBasis]
    have hinv_le : ((2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K) ≤ 1 :=
      pow_le_one₀ (by positivity) (ENNReal.inv_le_one.mpr (by norm_num))
    calc
      (2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K * ↑(NNReal.sqrt ‖NumberField.discr K‖₊)
        ≤ 1 * ↑(NNReal.sqrt ‖NumberField.discr K‖₊) := by gcongr
      _ = ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) := by
          rw [one_mul, ← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  have hvol_b₂ :
      volume (ZSpan.fundamentalDomain b₂) ≤
        ENNReal.ofReal |(NumberField.discr K : ℝ)| := by
    rw [hfund_sub, Measure.volume_eq_prod, Measure.prod_prod]
    calc
      volume (ZSpan.fundamentalDomain b₁) * volume (ZSpan.fundamentalDomain b₁)
        ≤ ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) *
            ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) :=
          mul_le_mul' hvol_b₁ hvol_b₁
      _ = ENNReal.ofReal |(NumberField.discr K : ℝ)| := by
          rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (abs_nonneg _)]
  -- Measure-preserving coordinate permutation `M₂ → ({w // IsReal w} → ℝ × ℝ) × ({w // IsComplex w} → ℂ × ℂ)`
  let Y_R := {w : InfinitePlace K // w.IsReal} → ℝ × ℝ
  let Y_C := {w : InfinitePlace K // w.IsComplex} → ℂ × ℂ
  let A_t := {w : InfinitePlace K // w.IsReal} → ℝ
  let B_t := {w : InfinitePlace K // w.IsComplex} → ℂ
  let e1 : (A_t × B_t) × (A_t × B_t) ≃ᵐ A_t × (B_t × (A_t × B_t)) :=
    MeasurableEquiv.prodAssoc
  let e2 : B_t × (A_t × B_t) ≃ᵐ (B_t × A_t) × B_t :=
    MeasurableEquiv.prodAssoc.symm
  let e3 : (B_t × A_t) × B_t ≃ᵐ (A_t × B_t) × B_t :=
    MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl B_t)
  let e4 : (A_t × B_t) × B_t ≃ᵐ A_t × (B_t × B_t) :=
    MeasurableEquiv.prodAssoc
  let e_mid : B_t × (A_t × B_t) ≃ᵐ A_t × (B_t × B_t) := (e2.trans e3).trans e4
  let e5 : A_t × (A_t × (B_t × B_t)) ≃ᵐ (A_t × A_t) × (B_t × B_t) :=
    MeasurableEquiv.prodAssoc.symm
  let e_swap4 : (A_t × B_t) × (A_t × B_t) ≃ᵐ (A_t × A_t) × (B_t × B_t) :=
    (e1.trans ((MeasurableEquiv.refl A_t).prodCongr e_mid)).trans e5
  have hmp_swap4 : MeasurePreserving e_swap4 volume volume := by
    have h1 : MeasurePreserving e1 volume volume := MeasureTheory.volume_preserving_prodAssoc
    have h2 : MeasurePreserving e2 volume volume :=
      (MeasureTheory.volume_preserving_prodAssoc (α₁ := B_t) (β₁ := A_t) (γ₁ := B_t)).symm
    have h3 : MeasurePreserving e3 volume volume :=
      Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)
    have h4 : MeasurePreserving e4 volume volume := MeasureTheory.volume_preserving_prodAssoc
    have hmid : MeasurePreserving e_mid volume volume := (h4.comp h3).comp h2
    have h5 : MeasurePreserving e5 volume volume :=
      (MeasureTheory.volume_preserving_prodAssoc (α₁ := A_t) (β₁ := A_t) (γ₁ := B_t × B_t)).symm
    exact h5.comp (((MeasurePreserving.id volume).prod hmid).comp h1)
  let e_pi : (A_t × A_t) × (B_t × B_t) ≃ᵐ Y_R × Y_C :=
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ {w : InfinitePlace K // w.IsReal}).symm.prodCongr
      (MeasurableEquiv.arrowProdEquivProdArrow ℂ ℂ {w : InfinitePlace K // w.IsComplex}).symm
  have hmp_pi : MeasurePreserving e_pi volume volume :=
    (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ
        {w : InfinitePlace K // w.IsReal}).symm.prod
      (volume_measurePreserving_arrowProdEquivProdArrow ℂ ℂ
        {w : InfinitePlace K // w.IsComplex}).symm
  let e_reorder : M₂ ≃ᵐ Y_R × Y_C := e_swap4.trans e_pi
  have hmp_reorder : MeasurePreserving e_reorder volume volume := hmp_pi.comp hmp_swap4
  have he_apply :
      ∀ z₀ z₁ : M₁,
        e_reorder (z₀, z₁) = (fun w => (z₀.1 w, z₁.1 w), fun w => (z₀.2 w, z₁.2 w)) :=
    fun _ _ => rfl
  let S_R : ∀ _w : {w : InfinitePlace K // w.IsReal}, Set (ℝ × ℝ) := fun w =>
    (real2x2LinearMap (A_R w)) ⁻¹'
      (Metric.ball (0 : ℝ) (r_R w 0) ×ˢ Metric.ball (0 : ℝ) (r_R w 1))
  let S_C : ∀ _w : {w : InfinitePlace K // w.IsComplex}, Set (ℂ × ℂ) := fun w =>
    (complex2x2RealLinearMap (A_C w)) ⁻¹'
      (Metric.ball (0 : ℂ) (r_C w 0) ×ˢ Metric.ball (0 : ℂ) (r_C w 1))
  let Box_YC : Set (Y_R × Y_C) := (Set.pi Set.univ S_R) ×ˢ (Set.pi Set.univ S_C)
  let B_body : Set M₂ := e_reorder ⁻¹' Box_YC
  have hSR_meas : ∀ w, MeasurableSet (S_R w) := fun w =>
    ((Metric.isOpen_ball.prod Metric.isOpen_ball).preimage
      (real2x2LinearMap (A_R w)).continuous_of_finiteDimensional).measurableSet
  have hSC_meas : ∀ w, MeasurableSet (S_C w) := fun w =>
    ((Metric.isOpen_ball.prod Metric.isOpen_ball).preimage
      (complex2x2RealLinearMap (A_C w)).continuous_of_finiteDimensional).measurableSet
  have hBox_meas : MeasurableSet Box_YC :=
    (MeasurableSet.univ_pi hSR_meas).prod (MeasurableSet.univ_pi hSC_meas)
  have hvol_B :
      volume B_body =
        ENNReal.ofReal
          ((∏ w : {w : InfinitePlace K // w.IsReal},
              (4 * r_R w 0 * r_R w 1 / |A_R w 0 0 * A_R w 1 1 - A_R w 0 1 * A_R w 1 0|)) *
            (∏ w : {w : InfinitePlace K // w.IsComplex},
              (Real.pi ^ 2 * (r_C w 0) ^ 2 * (r_C w 1) ^ 2 /
                ‖A_C w 0 0 * A_C w 1 1 - A_C w 0 1 * A_C w 1 0‖ ^ 2))) := by
    dsimp only [B_body]
    rw [hmp_reorder.measure_preimage hBox_meas.nullMeasurableSet]
    dsimp only [Box_YC]
    rw [Measure.volume_eq_prod, Measure.prod_prod, MeasureTheory.volume_pi, Measure.pi_pi,
      MeasureTheory.volume_pi, Measure.pi_pi]
    have hprod_R :
        (∏ w : {w : InfinitePlace K // w.IsReal}, volume (S_R w)) =
          ENNReal.ofReal
            (∏ w : {w : InfinitePlace K // w.IsReal},
              (4 * r_R w 0 * r_R w 1 / |A_R w 0 0 * A_R w 1 1 - A_R w 0 1 * A_R w 1 0|)) := by
      have hper : ∀ w, volume (S_R w) =
          ENNReal.ofReal
            (4 * r_R w 0 * r_R w 1 / |A_R w 0 0 * A_R w 1 1 - A_R w 0 1 * A_R w 1 0|) :=
        fun w => volume_preimage_real_2x2_balls (A_R w) (hdet_R w) (hr_R_pos w 0) (hr_R_pos w 1)
      simp_rw [hper]
      rw [← ENNReal.ofReal_prod_of_nonneg fun w _ =>
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hr_R_pos w 0).le) (hr_R_pos w 1).le)
          (abs_nonneg _)]
    have hprod_C :
        (∏ w : {w : InfinitePlace K // w.IsComplex}, volume (S_C w)) =
          ENNReal.ofReal
            (∏ w : {w : InfinitePlace K // w.IsComplex},
              (Real.pi ^ 2 * (r_C w 0) ^ 2 * (r_C w 1) ^ 2 /
                ‖A_C w 0 0 * A_C w 1 1 - A_C w 0 1 * A_C w 1 0‖ ^ 2)) := by
      have hper : ∀ w, volume (S_C w) =
          ENNReal.ofReal
            (Real.pi ^ 2 * (r_C w 0) ^ 2 * (r_C w 1) ^ 2 /
              ‖A_C w 0 0 * A_C w 1 1 - A_C w 0 1 * A_C w 1 0‖ ^ 2) :=
        fun w => volume_preimage_complex_2x2_balls (A_C w) (hdet_C w) (hr_C_pos w 0) (hr_C_pos w 1)
      simp_rw [hper]
      rw [← ENNReal.ofReal_prod_of_nonneg fun w _ =>
        div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg Real.pi) (sq_nonneg _)) (sq_nonneg _))
          (sq_nonneg _)]
    rw [hprod_R, hprod_C, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun w _ =>
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hr_R_pos w 0).le) (hr_R_pos w 1).le)
        (abs_nonneg _))]
  -- Express `B_body` as a linear preimage so convexity and symmetry are immediate
  let e_lin : M₂ →ₗ[ℝ] Y_R × Y_C :=
    { toFun := fun z => (fun w => (z.1.1 w, z.2.1 w), fun w => (z.1.2 w, z.2.2 w))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hB_eq_lin : B_body = e_lin ⁻¹' Box_YC := rfl
  have hBox_conv : Convex ℝ Box_YC := by
    refine (convex_pi fun w _ => ?_).prod (convex_pi fun w _ => ?_)
    · exact ((convex_ball (0 : ℝ) (r_R w 0)).prod (convex_ball (0 : ℝ) (r_R w 1))).linear_preimage
        (real2x2LinearMap (A_R w))
    · exact ((convex_ball (0 : ℂ) (r_C w 0)).prod (convex_ball (0 : ℂ) (r_C w 1))).linear_preimage
        (complex2x2RealLinearMap (A_C w))
  have hB_conv : Convex ℝ B_body := by
    rw [hB_eq_lin]; exact hBox_conv.linear_preimage e_lin
  have hB_symm : ∀ z ∈ B_body, -z ∈ B_body := by
    intro z hz
    rw [hB_eq_lin, Set.mem_preimage] at hz ⊢
    rw [map_neg]
    refine ⟨fun w _ => ?_, fun w _ => ?_⟩
    · have hw := hz.1 w (Set.mem_univ w)
      dsimp only [S_R] at hw ⊢
      rw [Set.mem_preimage] at hw ⊢
      change real2x2LinearMap (A_R w) (-((e_lin z).1 w)) ∈
        Metric.ball (0 : ℝ) (r_R w 0) ×ˢ Metric.ball (0 : ℝ) (r_R w 1)
      rw [map_neg]
      exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hw.1,
        by simpa [Metric.mem_ball, dist_zero_right] using hw.2⟩
    · have hw := hz.2 w (Set.mem_univ w)
      dsimp only [S_C] at hw ⊢
      rw [Set.mem_preimage] at hw ⊢
      change complex2x2RealLinearMap (A_C w) (-((e_lin z).2 w)) ∈
        Metric.ball (0 : ℂ) (r_C w 0) ×ˢ Metric.ball (0 : ℂ) (r_C w 1)
      rw [map_neg]
      exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hw.1,
        by simpa [Metric.mem_ball, dist_zero_right] using hw.2⟩
  let L₁ : Submodule ℤ M₁ := Submodule.span ℤ (Set.range b₁)
  let L₂ : Submodule ℤ M₂ := Submodule.span ℤ (Set.range b₂)
  have hL₂_eq : L₂ = L₁.prod L₁ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      rcases k with i | j
      · simp only [b₂, Module.Basis.prod_apply]
        exact ⟨Submodule.subset_span (Set.mem_range_self i), Submodule.zero_mem L₁⟩
      · simp only [b₂, Module.Basis.prod_apply]
        exact ⟨Submodule.zero_mem L₁, Submodule.subset_span (Set.mem_range_self j)⟩
    · intro ⟨z₀, z₁⟩ ⟨hz₀, hz₁⟩
      have hinl : (z₀, (0 : M₁)) ∈ L₂ := by
        have h1 : LinearMap.inl ℤ M₁ M₁ z₀ ∈ Submodule.map (LinearMap.inl ℤ M₁ M₁) L₁ :=
          Submodule.mem_map_of_mem hz₀
        rw [Submodule.map_span] at h1
        refine Submodule.span_mono ?_ h1
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨Sum.inl i, by simp [b₂]⟩
      have hinr : ((0 : M₁), z₁) ∈ L₂ := by
        have h1 : LinearMap.inr ℤ M₁ M₁ z₁ ∈ Submodule.map (LinearMap.inr ℤ M₁ M₁) L₁ :=
          Submodule.mem_map_of_mem hz₁
        rw [Submodule.map_span] at h1
        refine Submodule.span_mono ?_ h1
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨Sum.inr j, by simp [b₂]⟩
      have hsum : (z₀, z₁) = (z₀, (0 : M₁)) + ((0 : M₁), z₁) := by ext <;> simp
      rw [hsum]
      exact Submodule.add_mem L₂ hinl hinr
  have hmem_L₂ :
      ∀ z : M₂, z ∈ L₂ ↔
        ∃ a₀ a₁ : 𝓞 K, z = (mixedEmbedding K (a₀ : K), mixedEmbedding K (a₁ : K)) := by
    intro ⟨z₀, z₁⟩
    rw [hL₂_eq, Submodule.mem_prod, mixedEmbedding.mem_span_latticeBasis,
      mixedEmbedding.mem_span_latticeBasis]
    constructor
    · rintro ⟨⟨a₀, ha₀⟩, ⟨a₁, ha₁⟩⟩
      refine ⟨a₀, a₁, ?_⟩
      have h0 : z₀ = mixedEmbedding K (a₀ : K) := by
        rw [RingOfIntegers.coe_eq_algebraMap]; exact ha₀.symm
      have h1 : z₁ = mixedEmbedding K (a₁ : K) := by
        rw [RingOfIntegers.coe_eq_algebraMap]; exact ha₁.symm
      exact Prod.ext h0 h1
    · rintro ⟨a₀, a₁, heq⟩
      have h0 : ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap a₀ = z₀ := by
        change mixedEmbedding K (algebraMap (𝓞 K) K a₀) = z₀
        rw [← RingOfIntegers.coe_eq_algebraMap]; exact (Prod.mk.inj heq).1.symm
      have h1 : ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap a₁ = z₁ := by
        change mixedEmbedding K (algebraMap (𝓞 K) K a₁) = z₁
        rw [← RingOfIntegers.coe_eq_algebraMap]; exact (Prod.mk.inj heq).2.symm
      exact ⟨⟨a₀, h0⟩, ⟨a₁, h1⟩⟩
  haveI : Countable (𝓞 K) :=
    (NumberField.RingOfIntegers.basis K).equivFun.injective.countable
  haveI : Countable L₂.toAddSubgroup :=
    Function.Surjective.countable
      (f := fun p : 𝓞 K × 𝓞 K =>
        (⟨(mixedEmbedding K (p.1 : K), mixedEmbedding K (p.2 : K)),
          (hmem_L₂ _).mpr ⟨p.1, p.2, rfl⟩⟩ : L₂.toAddSubgroup))
      fun v => by
        obtain ⟨a₀, a₁, h⟩ := (hmem_L₂ (v : M₂)).mp v.2
        exact ⟨(a₀, a₁), Subtype.ext h.symm⟩
  have hvol_lt :
      volume (ZSpan.fundamentalDomain b₂) * (2 : ℝ≥0∞) ^ (Module.finrank ℝ M₂) <
        volume B_body := by
    have hpow2 :
        ((2 : ℝ≥0∞) ^ (Module.finrank ℝ M₂)) = ENNReal.ofReal ((4 : ℝ) ^ d) := by
      rw [hfin_M₂, pow_mul, show (2 : ℝ≥0∞) ^ 2 = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_pow (by norm_num)]
    have hlhs_le :
        volume (ZSpan.fundamentalDomain b₂) * (2 : ℝ≥0∞) ^ (Module.finrank ℝ M₂) ≤
          ENNReal.ofReal (|(NumberField.discr K : ℝ)| * (4 : ℝ) ^ d) := by
      rw [hpow2]
      calc
        volume (ZSpan.fundamentalDomain b₂) * ENNReal.ofReal ((4 : ℝ) ^ d)
          ≤ ENNReal.ofReal |(NumberField.discr K : ℝ)| * ENNReal.ofReal ((4 : ℝ) ^ d) := by
            gcongr
        _ = ENNReal.ofReal (|(NumberField.discr K : ℝ)| * (4 : ℝ) ^ d) := by
            rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    refine hlhs_le.trans_lt ?_
    rw [hvol_B]
    refine (ENNReal.ofReal_lt_ofReal_iff ?_).mpr hvol_gt
    exact lt_of_le_of_lt (mul_nonneg (abs_nonneg _) (by positivity)) hvol_gt
  haveI : Countable (InfinitePlace K) := Finite.to_countable
  haveI : SecondCountableTopology M₁ := by
    dsimp only [M₁, mixedEmbedding.mixedSpace]; infer_instance
  haveI : BorelSpace M₁ := by
    dsimp only [M₁, mixedEmbedding.mixedSpace]; infer_instance
  haveI : BorelSpace M₂ := by
    dsimp only [M₂]; infer_instance
  haveI : Measure.IsAddHaarMeasure (volume : Measure M₂) := by
    dsimp only [M₂]
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure volume volume
  obtain ⟨v_L, hv_ne, hv_in⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' b₂ volume) hB_symm hB_conv hvol_lt
  obtain ⟨a₀, a₁, ha_eq⟩ := (hmem_L₂ (v_L : M₂)).mp v_L.2
  have ha_ne : a₀ ≠ 0 ∨ a₁ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hv_ne
    apply Subtype.ext
    rw [ha_eq, hboth.1, hboth.2, RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero]
    rfl
  rw [hB_eq_lin, Set.mem_preimage, ha_eq] at hv_in
  refine ⟨a₀, a₁, ha_ne, fun w => ?_, fun w => ?_⟩
  · have hw := hv_in.1 w (Set.mem_univ w)
    simpa [S_R, e_lin, real2x2LinearMap, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hw
  · have hw := hv_in.2 w (Set.mem_univ w)
    simpa [S_C, e_lin, complex2x2RealLinearMap, Metric.mem_ball, dist_zero_right] using hw

/-- Normalized local `2 × 2` frame length `X_w(x₀, x₁) = max ‖(A_w (x₀, x₁)).1‖ ‖(A_w (x₀, x₁)).2‖ / √D_w`
at an infinite place `w : InfinitePlace K`. -/
private def frameNormAtPlace {K : Type*} [Field K] [NumberField K]
    (A_R : {w : InfinitePlace K // w.IsReal} → Matrix (Fin 2) (Fin 2) ℝ)
    (A_C : {w : InfinitePlace K // w.IsComplex} → Matrix (Fin 2) (Fin 2) ℂ)
    (D_place : InfinitePlace K → ℝ)
    (w : InfinitePlace K) (x₀ x₁ : K) : ℝ :=
  (if hw : w.IsReal then
    let r₀ := InfinitePlace.embedding_of_isReal hw x₀
    let r₁ := InfinitePlace.embedding_of_isReal hw x₁
    let M := A_R ⟨w, hw⟩
    max |M 0 0 * r₀ + M 0 1 * r₁| |M 1 0 * r₀ + M 1 1 * r₁|
  else
    let hwc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    let z₀ := w.embedding x₀
    let z₁ := w.embedding x₁
    let M := A_C ⟨w, hwc⟩
    max ‖M 0 0 * z₀ + M 0 1 * z₁‖ ‖M 1 0 * z₀ + M 1 1 * z₁‖) / Real.sqrt (D_place w)

/-- Adelic Gram–Schmidt Voronoi reduction of `(b₀_raw, b₁_raw) : 𝓞 K × 𝓞 K` modulo a nonzero
`(a₀, a₁) : 𝓞 K × 𝓞 K`: produces `q : 𝓞 K` such that `(b₀, b₁) = (b₀_raw - q * a₀, b₁_raw - q * a₁)`
preserves `a₀ * b₁ - a₁ * b₀ = a₀ * b₁_raw - a₁ * b₀_raw` and satisfies
`X_w(b₀, b₁) ≤ B_cov * X_w(a₀, a₁) + w((a₀ * b₁_raw - a₁ * b₀_raw : K)) / X_w(a₀, a₁)`
at every `w : InfinitePlace K`. -/
private lemma exists_voronoi_gram_schmidt_2x2_reduction
    {K : Type*} [Field K] [NumberField K]
    (A_R : {w : InfinitePlace K // w.IsReal} → Matrix (Fin 2) (Fin 2) ℝ)
    (A_C : {w : InfinitePlace K // w.IsComplex} → Matrix (Fin 2) (Fin 2) ℂ)
    (D_place : InfinitePlace K → ℝ)
    (hD_pos : ∀ w, 0 < D_place w)
    (hdet_R : ∀ w : {w : InfinitePlace K // w.IsReal},
      |A_R w 0 0 * A_R w 1 1 - A_R w 0 1 * A_R w 1 0| = D_place w.1)
    (hdet_C : ∀ w : {w : InfinitePlace K // w.IsComplex},
      ‖A_C w 0 0 * A_C w 1 1 - A_C w 0 1 * A_C w 1 0‖ = D_place w.1)
    {a₀ a₁ : 𝓞 K} (ha_ne : a₀ ≠ 0 ∨ a₁ ≠ 0)
    (b₀_raw b₁_raw : 𝓞 K) :
    let d := Module.finrank ℚ K
    let B_cov : ℝ := ((4 * d : ℕ) : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)|
    let X_w := frameNormAtPlace A_R A_C D_place
    ∃ q : 𝓞 K,
      let b₀ : 𝓞 K := b₀_raw - q * a₀
      let b₁ : 𝓞 K := b₁_raw - q * a₁
      a₀ * b₁ - a₁ * b₀ = a₀ * b₁_raw - a₁ * b₀_raw ∧
      ∀ w : InfinitePlace K,
        X_w w (b₀ : K) (b₁ : K) ≤
          B_cov * X_w w (a₀ : K) (a₁ : K) +
            w (((a₀ * b₁_raw - a₁ * b₀_raw : 𝓞 K) : K)) / X_w w (a₀ : K) (a₁ : K) := by
  intro d B_cov X_w
  let s_mix : mixedEmbedding.mixedSpace K :=
    (fun w =>
      let r_a₀ := InfinitePlace.embedding_of_isReal w.2 (a₀ : K)
      let r_a₁ := InfinitePlace.embedding_of_isReal w.2 (a₁ : K)
      let r_b₀ := InfinitePlace.embedding_of_isReal w.2 (b₀_raw : K)
      let r_b₁ := InfinitePlace.embedding_of_isReal w.2 (b₁_raw : K)
      let M := A_R w
      let u₀ := M 0 0 * r_a₀ + M 0 1 * r_a₁
      let u₁ := M 1 0 * r_a₀ + M 1 1 * r_a₁
      let v₀ := M 0 0 * r_b₀ + M 0 1 * r_b₁
      let v₁ := M 1 0 * r_b₀ + M 1 1 * r_b₁
      if |u₁| ≤ |u₀| then v₀ / u₀ else v₁ / u₁,
     fun w =>
      let z_a₀ := w.1.embedding (a₀ : K)
      let z_a₁ := w.1.embedding (a₁ : K)
      let z_b₀ := w.1.embedding (b₀_raw : K)
      let z_b₁ := w.1.embedding (b₁_raw : K)
      let M := A_C w
      let u₀ := M 0 0 * z_a₀ + M 0 1 * z_a₁
      let u₁ := M 1 0 * z_a₀ + M 1 1 * z_a₁
      let v₀ := M 0 0 * z_b₀ + M 0 1 * z_b₁
      let v₁ := M 1 0 * z_b₀ + M 1 1 * z_b₁
      if ‖u₁‖ ≤ ‖u₀‖ then v₀ / u₀ else v₁ / u₁)
  obtain ⟨q, hq⟩ := exists_ringOfIntegers_mixedSpace_approx s_mix
  refine ⟨q, by ring, fun w => ?_⟩
  let δ : 𝓞 K := a₀ * b₁_raw - a₁ * b₀_raw
  have h6line_normed :
      ∀ {𝔽 : Type} [NormedField 𝔽] {u₀ u₁ v₀ v₁ q_f s_f : 𝔽} {D_w det_val : ℝ},
        0 < D_w →
        0 < max ‖u₀‖ ‖u₁‖ →
        s_f = (if ‖u₁‖ ≤ ‖u₀‖ then v₀ / u₀ else v₁ / u₁) →
        ‖s_f - q_f‖ ≤ B_cov →
        ‖u₀ * v₁ - v₀ * u₁‖ = D_w * det_val →
        max ‖v₀ - q_f * u₀‖ ‖v₁ - q_f * u₁‖ / Real.sqrt D_w ≤
          B_cov * (max ‖u₀‖ ‖u₁‖ / Real.sqrt D_w) +
            det_val / (max ‖u₀‖ ‖u₁‖ / Real.sqrt D_w) := by
    intro 𝔽 _ u₀ u₁ v₀ v₁ q_f s_f D_w det_val hDw_pos hmax_pos hs_def hsq_err hdet_uv
    let w₀ := v₀ - q_f * u₀
    let w₁ := v₁ - q_f * u₁
    have hdet_uw : ‖u₀ * w₁ - w₀ * u₁‖ = D_w * det_val := by
      have hid : u₀ * w₁ - w₀ * u₁ = u₀ * v₁ - v₀ * u₁ := by dsimp only [w₀, w₁]; ring
      rw [hid, hdet_uv]
    have hmax_w :
        max ‖w₀‖ ‖w₁‖ ≤ B_cov * max ‖u₀‖ ‖u₁‖ + (D_w * det_val) / max ‖u₀‖ ‖u₁‖ := by
      by_cases hcmp : ‖u₁‖ ≤ ‖u₀‖
      · have hmax_eq : max ‖u₀‖ ‖u₁‖ = ‖u₀‖ := max_eq_left hcmp
        rw [hmax_eq] at hmax_pos ⊢
        have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp hmax_pos.ne'
        have hs_eq : s_f = v₀ / u₀ := by
          rw [hs_def, ite_eq_left_iff.mpr fun h => (h hcmp).elim]
        have hw₀_eq : w₀ = (s_f - q_f) * u₀ := by
          dsimp only [w₀]; rw [hs_eq]; field_simp [hu₀_ne]
        have hw₀_le : ‖w₀‖ ≤ B_cov * ‖u₀‖ := by
          rw [hw₀_eq, norm_mul]
          exact mul_le_mul_of_nonneg_right hsq_err hmax_pos.le
        have hw₁_le : ‖w₁‖ ≤ B_cov * ‖u₀‖ + (D_w * det_val) / ‖u₀‖ := by
          have hid : u₀ * w₁ = (u₀ * w₁ - w₀ * u₁) + w₀ * u₁ := by ring
          have h1 : ‖u₀‖ * ‖w₁‖ ≤ D_w * det_val + (B_cov * ‖u₀‖) * ‖u₀‖ := by
            calc
              ‖u₀‖ * ‖w₁‖ = ‖u₀ * w₁‖ := (norm_mul u₀ w₁).symm
              _ ≤ ‖u₀ * w₁ - w₀ * u₁‖ + ‖w₀ * u₁‖ := by
                  conv_lhs => rw [hid]
                  exact norm_add_le _ _
              _ = D_w * det_val + ‖w₀‖ * ‖u₁‖ := by rw [hdet_uw, norm_mul]
              _ ≤ D_w * det_val + (B_cov * ‖u₀‖) * ‖u₀‖ :=
                  add_le_add_right
                    (mul_le_mul hw₀_le hcmp (norm_nonneg _) (by positivity)) _
          have h1' : ‖w₁‖ ≤ (D_w * det_val + (B_cov * ‖u₀‖) * ‖u₀‖) / ‖u₀‖ :=
            (le_div_iff₀ hmax_pos).mpr (by linarith [h1])
          refine h1'.trans_eq ?_
          field_simp [hmax_pos.ne']
          ring
        have hdet_nn : 0 ≤ (D_w * det_val) / ‖u₀‖ :=
          div_nonneg (hdet_uw ▸ norm_nonneg _) hmax_pos.le
        exact max_le (hw₀_le.trans (le_add_of_nonneg_right hdet_nn)) hw₁_le
      · push Not at hcmp
        have hmax_eq : max ‖u₀‖ ‖u₁‖ = ‖u₁‖ := max_eq_right hcmp.le
        rw [hmax_eq] at hmax_pos ⊢
        have hu₁_ne : u₁ ≠ 0 := norm_ne_zero_iff.mp hmax_pos.ne'
        have hs_eq : s_f = v₁ / u₁ := by
          rw [hs_def, ite_eq_right_iff.mpr fun h => (not_le_of_gt hcmp h).elim]
        have hw₁_eq : w₁ = (s_f - q_f) * u₁ := by
          dsimp only [w₁]; rw [hs_eq]; field_simp [hu₁_ne]
        have hw₁_le : ‖w₁‖ ≤ B_cov * ‖u₁‖ := by
          rw [hw₁_eq, norm_mul]
          exact mul_le_mul_of_nonneg_right hsq_err hmax_pos.le
        have hw₀_le : ‖w₀‖ ≤ B_cov * ‖u₁‖ + (D_w * det_val) / ‖u₁‖ := by
          have hid : w₀ * u₁ = -(u₀ * w₁ - w₀ * u₁) + u₀ * w₁ := by ring
          have h1 : ‖w₀‖ * ‖u₁‖ ≤ D_w * det_val + ‖u₁‖ * (B_cov * ‖u₁‖) := by
            calc
              ‖w₀‖ * ‖u₁‖ = ‖w₀ * u₁‖ := (norm_mul w₀ u₁).symm
              _ ≤ ‖-(u₀ * w₁ - w₀ * u₁)‖ + ‖u₀ * w₁‖ := by
                  conv_lhs => rw [hid]
                  exact norm_add_le _ _
              _ = D_w * det_val + ‖u₀‖ * ‖w₁‖ := by rw [norm_neg, hdet_uw, norm_mul]
              _ ≤ D_w * det_val + ‖u₁‖ * (B_cov * ‖u₁‖) :=
                  add_le_add_right
                    (mul_le_mul hcmp.le hw₁_le (norm_nonneg _) hmax_pos.le) _
          have h1' : ‖w₀‖ ≤ (D_w * det_val + ‖u₁‖ * (B_cov * ‖u₁‖)) / ‖u₁‖ :=
            (le_div_iff₀ hmax_pos).mpr h1
          refine h1'.trans_eq ?_
          field_simp [hmax_pos.ne']
          ring
        have hdet_nn : 0 ≤ (D_w * det_val) / ‖u₁‖ :=
          div_nonneg (hdet_uw ▸ norm_nonneg _) hmax_pos.le
        exact max_le hw₀_le (hw₁_le.trans (le_add_of_nonneg_right hdet_nn))
    have hsq_pos : 0 < Real.sqrt D_w := Real.sqrt_pos.mpr hDw_pos
    have hdiv := div_le_div_of_nonneg_right hmax_w hsq_pos.le
    refine hdiv.trans_eq ?_
    rw [add_div, mul_div_assoc]
    congr 1
    field_simp [hsq_pos.ne', hmax_pos.ne']
    rw [Real.sq_sqrt hDw_pos.le]
    ring
  have haK_ne : (a₀ : K) ≠ 0 ∨ (a₁ : K) ≠ 0 :=
    ha_ne.imp RingOfIntegers.coe_ne_zero_iff.mpr RingOfIntegers.coe_ne_zero_iff.mpr
  by_cases hw : w.IsReal
  · dsimp only [X_w, frameNormAtPlace]
    simp only [hw, ↓reduceDIte]
    let emb := InfinitePlace.embedding_of_isReal hw
    let M := A_R ⟨w, hw⟩
    let u₀ : ℝ := M 0 0 * emb (a₀ : K) + M 0 1 * emb (a₁ : K)
    let u₁ : ℝ := M 1 0 * emb (a₀ : K) + M 1 1 * emb (a₁ : K)
    let v₀ : ℝ := M 0 0 * emb (b₀_raw : K) + M 0 1 * emb (b₁_raw : K)
    let v₁ : ℝ := M 1 0 * emb (b₀_raw : K) + M 1 1 * emb (b₁_raw : K)
    let q_f : ℝ := emb (q : K)
    have hmax_pos : 0 < max ‖u₀‖ ‖u₁‖ := by
      by_contra hle
      push Not at hle
      have hu₀0 : u₀ = 0 := norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (norm_nonneg _))
      have hu₁0 : u₁ = 0 := norm_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (norm_nonneg _))
      have hdet_ne : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
        intro h0
        have h1 := hdet_R ⟨w, hw⟩
        rw [h0, abs_zero] at h1
        exact (hD_pos w).ne h1
      have hr0 : emb (a₀ : K) = 0 := by
        have hid : (M 0 0 * M 1 1 - M 0 1 * M 1 0) * emb (a₀ : K) =
            M 1 1 * u₀ - M 0 1 * u₁ := by dsimp only [u₀, u₁]; ring
        rw [hu₀0, hu₁0, mul_zero, mul_zero, sub_self] at hid
        exact (mul_eq_zero.mp hid).resolve_left hdet_ne
      have hr1 : emb (a₁ : K) = 0 := by
        have hid : (M 0 0 * M 1 1 - M 0 1 * M 1 0) * emb (a₁ : K) =
            M 0 0 * u₁ - M 1 0 * u₀ := by dsimp only [u₀, u₁]; ring
        rw [hu₀0, hu₁0, mul_zero, mul_zero, sub_self] at hid
        exact (mul_eq_zero.mp hid).resolve_left hdet_ne
      rcases haK_ne with ha₀ | ha₁
      · exact ha₀ (emb.injective (hr0.trans emb.map_zero.symm))
      · exact ha₁ (emb.injective (hr1.trans emb.map_zero.symm))
    have hq_err : ‖s_mix.1 ⟨w, hw⟩ - q_f‖ ≤ B_cov := by
      have h1 := hq w
      rw [mixedEmbedding.normAtPlace_apply_of_isReal hw] at h1
      dsimp only [B_cov, d, q_f, emb]
      exact h1
    have hdet_uv : ‖u₀ * v₁ - v₀ * u₁‖ = D_place w * w (δ : K) := by
      have hid :
          u₀ * v₁ - v₀ * u₁ =
            (M 0 0 * M 1 1 - M 0 1 * M 1 0) * emb (δ : K) := by
        dsimp only [u₀, u₁, v₀, v₁, δ, emb]
        push_cast
        simp only [map_sub, map_mul]
        ring
      rw [hid, norm_mul, Real.norm_eq_abs, hdet_R ⟨w, hw⟩,
        InfinitePlace.norm_embedding_of_isReal hw]
    have hs_eq_R : s_mix.1 ⟨w, hw⟩ = (if ‖u₁‖ ≤ ‖u₀‖ then v₀ / u₀ else v₁ / u₁) := by
      dsimp only [s_mix, u₀, u₁, v₀, v₁, M, emb]
      simp only [Real.norm_eq_abs]
    have hstep := h6line_normed (hD_pos w) hmax_pos hs_eq_R hq_err hdet_uv
    have hrw0 :
        M 0 0 * emb (((b₀_raw - q * a₀ : 𝓞 K) : K)) +
          M 0 1 * emb (((b₁_raw - q * a₁ : 𝓞 K) : K)) = v₀ - q_f * u₀ := by
      dsimp only [v₀, u₀, q_f, emb]; push_cast; simp only [map_sub, map_mul]; ring
    have hrw1 :
        M 1 0 * emb (((b₀_raw - q * a₀ : 𝓞 K) : K)) +
          M 1 1 * emb (((b₁_raw - q * a₁ : 𝓞 K) : K)) = v₁ - q_f * u₁ := by
      dsimp only [v₀, u₀, v₁, u₁, q_f, emb]; push_cast; simp only [map_sub, map_mul]; ring
    simpa only [M, emb, hrw0, hrw1, Real.norm_eq_abs] using hstep
  · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    dsimp only [X_w, frameNormAtPlace]
    simp only [hw, ↓reduceDIte]
    let emb := w.embedding
    let M := A_C ⟨w, hwc⟩
    let u₀ : ℂ := M 0 0 * emb (a₀ : K) + M 0 1 * emb (a₁ : K)
    let u₁ : ℂ := M 1 0 * emb (a₀ : K) + M 1 1 * emb (a₁ : K)
    let v₀ : ℂ := M 0 0 * emb (b₀_raw : K) + M 0 1 * emb (b₁_raw : K)
    let v₁ : ℂ := M 1 0 * emb (b₀_raw : K) + M 1 1 * emb (b₁_raw : K)
    let q_f : ℂ := emb (q : K)
    have hmax_pos : 0 < max ‖u₀‖ ‖u₁‖ := by
      by_contra hle
      push Not at hle
      have hu₀0 : u₀ = 0 := norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (norm_nonneg _))
      have hu₁0 : u₁ = 0 := norm_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (norm_nonneg _))
      have hdet_ne : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
        intro h0
        have h1 := hdet_C ⟨w, hwc⟩
        rw [h0, norm_zero] at h1
        exact (hD_pos w).ne h1
      have hz0 : emb (a₀ : K) = 0 := by
        have hid : (M 0 0 * M 1 1 - M 0 1 * M 1 0) * emb (a₀ : K) =
            M 1 1 * u₀ - M 0 1 * u₁ := by dsimp only [u₀, u₁]; ring
        rw [hu₀0, hu₁0, mul_zero, mul_zero, sub_self] at hid
        exact (mul_eq_zero.mp hid).resolve_left hdet_ne
      have hz1 : emb (a₁ : K) = 0 := by
        have hid : (M 0 0 * M 1 1 - M 0 1 * M 1 0) * emb (a₁ : K) =
            M 0 0 * u₁ - M 1 0 * u₀ := by dsimp only [u₀, u₁]; ring
        rw [hu₀0, hu₁0, mul_zero, mul_zero, sub_self] at hid
        exact (mul_eq_zero.mp hid).resolve_left hdet_ne
      rcases haK_ne with ha₀ | ha₁
      · exact ha₀ (emb.injective (hz0.trans emb.map_zero.symm))
      · exact ha₁ (emb.injective (hz1.trans emb.map_zero.symm))
    have hq_err : ‖s_mix.2 ⟨w, hwc⟩ - q_f‖ ≤ B_cov := by
      have h1 := hq w
      rw [mixedEmbedding.normAtPlace_apply_of_isComplex hwc] at h1
      dsimp only [B_cov, d, q_f, emb]
      exact h1
    have hdet_uv : ‖u₀ * v₁ - v₀ * u₁‖ = D_place w * w (δ : K) := by
      have hid :
          u₀ * v₁ - v₀ * u₁ =
            (M 0 0 * M 1 1 - M 0 1 * M 1 0) * emb (δ : K) := by
        dsimp only [u₀, u₁, v₀, v₁, δ, emb]
        push_cast
        simp only [map_sub, map_mul]
        ring
      rw [hid, norm_mul, hdet_C ⟨w, hwc⟩, InfinitePlace.norm_embedding_eq]
    have hs_eq_C : s_mix.2 ⟨w, hwc⟩ = (if ‖u₁‖ ≤ ‖u₀‖ then v₀ / u₀ else v₁ / u₁) := rfl
    have hstep := h6line_normed (hD_pos w) hmax_pos hs_eq_C hq_err hdet_uv
    have hrw0 :
        M 0 0 * emb (((b₀_raw - q * a₀ : 𝓞 K) : K)) +
          M 0 1 * emb (((b₁_raw - q * a₁ : 𝓞 K) : K)) = v₀ - q_f * u₀ := by
      dsimp only [v₀, u₀, q_f, emb]; push_cast; simp only [map_sub, map_mul]; ring
    have hrw1 :
        M 1 0 * emb (((b₀_raw - q * a₀ : 𝓞 K) : K)) +
          M 1 1 * emb (((b₁_raw - q * a₁ : 𝓞 K) : K)) = v₁ - q_f * u₁ := by
      dsimp only [v₀, u₀, v₁, u₁, q_f, emb]; push_cast; simp only [map_sub, map_mul]; ring
    simpa only [M, emb, hrw0, hrw1] using hstep


private lemma frameNormAtPlace_nonneg {K : Type*} [Field K] [NumberField K]
    (A_R : {w : InfinitePlace K // w.IsReal} → Matrix (Fin 2) (Fin 2) ℝ)
    (A_C : {w : InfinitePlace K // w.IsComplex} → Matrix (Fin 2) (Fin 2) ℂ)
    (D_place : InfinitePlace K → ℝ) (hD_pos : ∀ w, 0 < D_place w)
    (w : InfinitePlace K) (x₀ x₁ : K) :
    0 ≤ frameNormAtPlace A_R A_C D_place w x₀ x₁ := by
  unfold frameNormAtPlace
  refine div_nonneg ?_ (Real.sqrt_pos.mpr (hD_pos w)).le
  split_ifs
  · exact (abs_nonneg _).trans (le_max_left _ _)
  · exact (norm_nonneg _).trans (le_max_left _ _)

private lemma frameNormAtPlace_pos_of_ne_zero {K : Type*} [Field K] [NumberField K]
    (A_R : {w : InfinitePlace K // w.IsReal} → Matrix (Fin 2) (Fin 2) ℝ)
    (A_C : {w : InfinitePlace K // w.IsComplex} → Matrix (Fin 2) (Fin 2) ℂ)
    (D_place : InfinitePlace K → ℝ) (hD_pos : ∀ w, 0 < D_place w)
    (hdet_R : ∀ w : {w : InfinitePlace K // w.IsReal},
      |A_R w 0 0 * A_R w 1 1 - A_R w 0 1 * A_R w 1 0| = D_place w.1)
    (hdet_C : ∀ w : {w : InfinitePlace K // w.IsComplex},
      ‖A_C w 0 0 * A_C w 1 1 - A_C w 0 1 * A_C w 1 0‖ = D_place w.1)
    (w : InfinitePlace K) {x₀ x₁ : K} (hne : x₀ ≠ 0 ∨ x₁ ≠ 0) :
    0 < frameNormAtPlace A_R A_C D_place w x₀ x₁ := by
  unfold frameNormAtPlace
  refine div_pos ?_ (Real.sqrt_pos.mpr (hD_pos w))
  by_cases hw : w.IsReal
  · simp only [hw, ↓reduceDIte]
    let emb := InfinitePlace.embedding_of_isReal hw
    let M := A_R ⟨w, hw⟩
    by_contra hle
    push Not at hle
    have hu₀0 : M 0 0 * emb x₀ + M 0 1 * emb x₁ = 0 :=
      abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _))
    have hu₁0 : M 1 0 * emb x₀ + M 1 1 * emb x₁ = 0 :=
      abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
    have hdet_ne : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
      intro h0; have h1 := hdet_R ⟨w, hw⟩; rw [h0, abs_zero] at h1; exact (hD_pos w).ne h1
    have hr0 : emb x₀ = 0 := by
      have hid : (M 0 0 * M 1 1 - M 0 1 * M 1 0) * emb x₀ =
          M 1 1 * (M 0 0 * emb x₀ + M 0 1 * emb x₁) -
          M 0 1 * (M 1 0 * emb x₀ + M 1 1 * emb x₁) := by ring
      rw [hu₀0, hu₁0, mul_zero, mul_zero, sub_self] at hid
      exact (mul_eq_zero.mp hid).resolve_left hdet_ne
    have hr1 : emb x₁ = 0 := by
      have hid : (M 0 0 * M 1 1 - M 0 1 * M 1 0) * emb x₁ =
          M 0 0 * (M 1 0 * emb x₀ + M 1 1 * emb x₁) -
          M 1 0 * (M 0 0 * emb x₀ + M 0 1 * emb x₁) := by ring
      rw [hu₀0, hu₁0, mul_zero, mul_zero, sub_self] at hid
      exact (mul_eq_zero.mp hid).resolve_left hdet_ne
    rcases hne with h0 | h1
    · exact h0 (emb.injective (hr0.trans emb.map_zero.symm))
    · exact h1 (emb.injective (hr1.trans emb.map_zero.symm))
  · simp only [hw, ↓reduceDIte]
    have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    let emb := w.embedding
    let M := A_C ⟨w, hwc⟩
    by_contra hle
    push Not at hle
    have hu₀0 : M 0 0 * emb x₀ + M 0 1 * emb x₁ = 0 :=
      norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (norm_nonneg _))
    have hu₁0 : M 1 0 * emb x₀ + M 1 1 * emb x₁ = 0 :=
      norm_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (norm_nonneg _))
    have hdet_ne : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
      intro h0; have h1 := hdet_C ⟨w, hwc⟩; rw [h0, norm_zero] at h1; exact (hD_pos w).ne h1
    have hz0 : emb x₀ = 0 := by
      have hid : (M 0 0 * M 1 1 - M 0 1 * M 1 0) * emb x₀ =
          M 1 1 * (M 0 0 * emb x₀ + M 0 1 * emb x₁) -
          M 0 1 * (M 1 0 * emb x₀ + M 1 1 * emb x₁) := by ring
      rw [hu₀0, hu₁0, mul_zero, mul_zero, sub_self] at hid
      exact (mul_eq_zero.mp hid).resolve_left hdet_ne
    have hz1 : emb x₁ = 0 := by
      have hid : (M 0 0 * M 1 1 - M 0 1 * M 1 0) * emb x₁ =
          M 0 0 * (M 1 0 * emb x₀ + M 1 1 * emb x₁) -
          M 1 0 * (M 0 0 * emb x₀ + M 0 1 * emb x₁) := by ring
      rw [hu₀0, hu₁0, mul_zero, mul_zero, sub_self] at hid
      exact (mul_eq_zero.mp hid).resolve_left hdet_ne
    rcases hne with h0 | h1
    · exact h0 (emb.injective (hz0.trans emb.map_zero.symm))
    · exact h1 (emb.injective (hz1.trans emb.map_zero.symm))

private lemma frameNormAtPlace_mul_left {K : Type*} [Field K] [NumberField K]
    (A_R : {w : InfinitePlace K // w.IsReal} → Matrix (Fin 2) (Fin 2) ℝ)
    (A_C : {w : InfinitePlace K // w.IsComplex} → Matrix (Fin 2) (Fin 2) ℂ)
    (D_place : InfinitePlace K → ℝ)
    (w : InfinitePlace K) (u x₀ x₁ : K) :
    frameNormAtPlace A_R A_C D_place w (u * x₀) (u * x₁) =
      w u * frameNormAtPlace A_R A_C D_place w x₀ x₁ := by
  unfold frameNormAtPlace
  rw [← mul_div_assoc]
  congr 1
  by_cases hw : w.IsReal
  · simp only [hw, ↓reduceDIte, map_mul]
    let emb := InfinitePlace.embedding_of_isReal hw
    let M := A_R ⟨w, hw⟩
    have h0 : M 0 0 * (emb u * emb x₀) + M 0 1 * (emb u * emb x₁) =
        emb u * (M 0 0 * emb x₀ + M 0 1 * emb x₁) := by ring
    have h1 : M 1 0 * (emb u * emb x₀) + M 1 1 * (emb u * emb x₁) =
        emb u * (M 1 0 * emb x₀ + M 1 1 * emb x₁) := by ring
    change max |M 0 0 * (emb u * emb x₀) + M 0 1 * (emb u * emb x₁)|
        |M 1 0 * (emb u * emb x₀) + M 1 1 * (emb u * emb x₁)| =
      w u * max |M 0 0 * emb x₀ + M 0 1 * emb x₁| |M 1 0 * emb x₀ + M 1 1 * emb x₁|
    have hw_eq : |emb u| = w u := by
      rw [← Real.norm_eq_abs, InfinitePlace.norm_embedding_of_isReal hw]
    rw [h0, h1, abs_mul, abs_mul, hw_eq, ← mul_max_of_nonneg _ _ (apply_nonneg w u)]
  · simp only [hw, ↓reduceDIte, map_mul]
    have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    let emb := w.embedding
    let M := A_C ⟨w, hwc⟩
    have h0 : M 0 0 * (emb u * emb x₀) + M 0 1 * (emb u * emb x₁) =
        emb u * (M 0 0 * emb x₀ + M 0 1 * emb x₁) := by ring
    have h1 : M 1 0 * (emb u * emb x₀) + M 1 1 * (emb u * emb x₁) =
        emb u * (M 1 0 * emb x₀ + M 1 1 * emb x₁) := by ring
    change max ‖M 0 0 * (emb u * emb x₀) + M 0 1 * (emb u * emb x₁)‖
        ‖M 1 0 * (emb u * emb x₀) + M 1 1 * (emb u * emb x₁)‖ =
      w u * max ‖M 0 0 * emb x₀ + M 0 1 * emb x₁‖ ‖M 1 0 * emb x₀ + M 1 1 * emb x₁‖
    have hw_eq : ‖emb u‖ = w u := InfinitePlace.norm_embedding_eq w u
    rw [h0, h1, norm_mul, norm_mul, hw_eq, ← mul_max_of_nonneg _ _ (apply_nonneg w u)]

private lemma frameNormAtPlace_add_le {K : Type*} [Field K] [NumberField K]
    (A_R : {w : InfinitePlace K // w.IsReal} → Matrix (Fin 2) (Fin 2) ℝ)
    (A_C : {w : InfinitePlace K // w.IsComplex} → Matrix (Fin 2) (Fin 2) ℂ)
    (D_place : InfinitePlace K → ℝ) (hD_pos : ∀ w, 0 < D_place w)
    (w : InfinitePlace K) (x₀ x₁ y₀ y₁ : K) :
    frameNormAtPlace A_R A_C D_place w (x₀ + y₀) (x₁ + y₁) ≤
      frameNormAtPlace A_R A_C D_place w x₀ x₁ +
        frameNormAtPlace A_R A_C D_place w y₀ y₁ := by
  unfold frameNormAtPlace
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_pos.mpr (hD_pos w)).le
  by_cases hw : w.IsReal
  · simp only [hw, ↓reduceDIte, map_add]
    let emb := InfinitePlace.embedding_of_isReal hw
    let M := A_R ⟨w, hw⟩
    have h0 : M 0 0 * (emb x₀ + emb y₀) + M 0 1 * (emb x₁ + emb y₁) =
        (M 0 0 * emb x₀ + M 0 1 * emb x₁) + (M 0 0 * emb y₀ + M 0 1 * emb y₁) := by ring
    have h1 : M 1 0 * (emb x₀ + emb y₀) + M 1 1 * (emb x₁ + emb y₁) =
        (M 1 0 * emb x₀ + M 1 1 * emb x₁) + (M 1 0 * emb y₀ + M 1 1 * emb y₁) := by ring
    change max |M 0 0 * (emb x₀ + emb y₀) + M 0 1 * (emb x₁ + emb y₁)|
        |M 1 0 * (emb x₀ + emb y₀) + M 1 1 * (emb x₁ + emb y₁)| ≤ _
    rw [h0, h1]
    exact max_le
      ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  · simp only [hw, ↓reduceDIte, map_add]
    have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    let emb := w.embedding
    let M := A_C ⟨w, hwc⟩
    have h0 : M 0 0 * (emb x₀ + emb y₀) + M 0 1 * (emb x₁ + emb y₁) =
        (M 0 0 * emb x₀ + M 0 1 * emb x₁) + (M 0 0 * emb y₀ + M 0 1 * emb y₁) := by ring
    have h1 : M 1 0 * (emb x₀ + emb y₀) + M 1 1 * (emb x₁ + emb y₁) =
        (M 1 0 * emb x₀ + M 1 1 * emb x₁) + (M 1 0 * emb y₀ + M 1 1 * emb y₁) := by ring
    change max ‖M 0 0 * (emb x₀ + emb y₀) + M 0 1 * (emb x₁ + emb y₁)‖
        ‖M 1 0 * (emb x₀ + emb y₀) + M 1 1 * (emb x₁ + emb y₁)‖ ≤ _
    rw [h0, h1]
    exact max_le
      ((norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

private lemma det_le_two_mul_frameNormAtPlace {K : Type*} [Field K] [NumberField K]
    (A_R : {w : InfinitePlace K // w.IsReal} → Matrix (Fin 2) (Fin 2) ℝ)
    (A_C : {w : InfinitePlace K // w.IsComplex} → Matrix (Fin 2) (Fin 2) ℂ)
    (D_place : InfinitePlace K → ℝ) (hD_pos : ∀ w, 0 < D_place w)
    (hdet_R : ∀ w : {w : InfinitePlace K // w.IsReal},
      |A_R w 0 0 * A_R w 1 1 - A_R w 0 1 * A_R w 1 0| = D_place w.1)
    (hdet_C : ∀ w : {w : InfinitePlace K // w.IsComplex},
      ‖A_C w 0 0 * A_C w 1 1 - A_C w 0 1 * A_C w 1 0‖ = D_place w.1)
    (w : InfinitePlace K) (x₀ x₁ y₀ y₁ : K) :
    w (x₀ * y₁ - x₁ * y₀) ≤
      2 * frameNormAtPlace A_R A_C D_place w x₀ x₁ *
        frameNormAtPlace A_R A_C D_place w y₀ y₁ := by
  unfold frameNormAtPlace
  have hDw : 0 < D_place w := hD_pos w
  have hsq : Real.sqrt (D_place w) * Real.sqrt (D_place w) = D_place w :=
    Real.mul_self_sqrt hDw.le
  set P_x : ℝ :=
    if hw : w.IsReal then
      let r₀ := InfinitePlace.embedding_of_isReal hw x₀
      let r₁ := InfinitePlace.embedding_of_isReal hw x₁
      let M := A_R ⟨w, hw⟩
      max |M 0 0 * r₀ + M 0 1 * r₁| |M 1 0 * r₀ + M 1 1 * r₁|
    else
      let hwc := InfinitePlace.not_isReal_iff_isComplex.mp hw
      let z₀ := w.embedding x₀
      let z₁ := w.embedding x₁
      let M := A_C ⟨w, hwc⟩
      max ‖M 0 0 * z₀ + M 0 1 * z₁‖ ‖M 1 0 * z₀ + M 1 1 * z₁‖
  set P_y : ℝ :=
    if hw : w.IsReal then
      let r₀ := InfinitePlace.embedding_of_isReal hw y₀
      let r₁ := InfinitePlace.embedding_of_isReal hw y₁
      let M := A_R ⟨w, hw⟩
      max |M 0 0 * r₀ + M 0 1 * r₁| |M 1 0 * r₀ + M 1 1 * r₁|
    else
      let hwc := InfinitePlace.not_isReal_iff_isComplex.mp hw
      let z₀ := w.embedding y₀
      let z₁ := w.embedding y₁
      let M := A_C ⟨w, hwc⟩
      max ‖M 0 0 * z₀ + M 0 1 * z₁‖ ‖M 1 0 * z₀ + M 1 1 * z₁‖
  suffices hmul : D_place w * w (x₀ * y₁ - x₁ * y₀) ≤ 2 * P_x * P_y by
    have hdiv := (le_div_iff₀' hDw).mpr hmul
    refine hdiv.trans_eq ?_
    have hsq_ne : Real.sqrt (D_place w) ≠ 0 := (Real.sqrt_pos.mpr hDw).ne'
    field_simp [hsq_ne, hDw.ne']
    rw [Real.sq_sqrt hDw.le]
  dsimp only [P_x, P_y]
  by_cases hw : w.IsReal
  · simp only [hw, ↓reduceDIte]
    let emb := InfinitePlace.embedding_of_isReal hw
    let M := A_R ⟨w, hw⟩
    let u₀ := M 0 0 * emb x₀ + M 0 1 * emb x₁
    let u₁ := M 1 0 * emb x₀ + M 1 1 * emb x₁
    let v₀ := M 0 0 * emb y₀ + M 0 1 * emb y₁
    let v₁ := M 1 0 * emb y₀ + M 1 1 * emb y₁
    have hid : u₀ * v₁ - u₁ * v₀ = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * emb (x₀ * y₁ - x₁ * y₀) := by
      dsimp only [u₀, u₁, v₀, v₁]; simp only [map_sub, map_mul]; ring
    have hnorm : |u₀ * v₁ - u₁ * v₀| = D_place w * w (x₀ * y₁ - x₁ * y₀) := by
      rw [hid, abs_mul, hdet_R ⟨w, hw⟩, ← Real.norm_eq_abs,
        InfinitePlace.norm_embedding_of_isReal hw]
    rw [← hnorm]
    calc
      |u₀ * v₁ - u₁ * v₀| ≤ |u₀ * v₁| + |u₁ * v₀| := abs_sub _ _
      _ = |u₀| * |v₁| + |u₁| * |v₀| := by rw [abs_mul, abs_mul]
      _ ≤ max |u₀| |u₁| * max |v₀| |v₁| + max |u₀| |u₁| * max |v₀| |v₁| :=
          add_le_add
            (mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _)
              ((abs_nonneg _).trans (le_max_left _ _)))
            (mul_le_mul (le_max_right _ _) (le_max_left _ _) (abs_nonneg _)
              ((abs_nonneg _).trans (le_max_left _ _)))
      _ = 2 * max |u₀| |u₁| * max |v₀| |v₁| := by ring
  · simp only [hw, ↓reduceDIte]
    have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    let emb := w.embedding
    let M := A_C ⟨w, hwc⟩
    let u₀ := M 0 0 * emb x₀ + M 0 1 * emb x₁
    let u₁ := M 1 0 * emb x₀ + M 1 1 * emb x₁
    let v₀ := M 0 0 * emb y₀ + M 0 1 * emb y₁
    let v₁ := M 1 0 * emb y₀ + M 1 1 * emb y₁
    have hid : u₀ * v₁ - u₁ * v₀ = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * emb (x₀ * y₁ - x₁ * y₀) := by
      dsimp only [u₀, u₁, v₀, v₁]; simp only [map_sub, map_mul]; ring
    have hnorm : ‖u₀ * v₁ - u₁ * v₀‖ = D_place w * w (x₀ * y₁ - x₁ * y₀) := by
      rw [hid, norm_mul, hdet_C ⟨w, hwc⟩, InfinitePlace.norm_embedding_eq]
    rw [← hnorm]
    calc
      ‖u₀ * v₁ - u₁ * v₀‖ ≤ ‖u₀ * v₁‖ + ‖u₁ * v₀‖ := norm_sub_le _ _
      _ = ‖u₀‖ * ‖v₁‖ + ‖u₁‖ * ‖v₀‖ := by rw [norm_mul, norm_mul]
      _ ≤ max ‖u₀‖ ‖u₁‖ * max ‖v₀‖ ‖v₁‖ + max ‖u₀‖ ‖u₁‖ * max ‖v₀‖ ‖v₁‖ :=
          add_le_add
            (mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _)
              ((norm_nonneg _).trans (le_max_left _ _)))
            (mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _)
              ((norm_nonneg _).trans (le_max_left _ _)))
      _ = 2 * max ‖u₀‖ ‖u₁‖ * max ‖v₀‖ ‖v₁‖ := by ring

private lemma exp_neg_le_norm_le_exp_of_absoluteLogHeight_le
    {G : Type*} [Field G] [NumberField G]
    (σ : G →+* ℂ) {α : G} (hα : α ≠ 0) {H : ℝ} (hH : absoluteLogHeight α ≤ H) :
    let M : ℝ := (Module.finrank ℚ G : ℝ) * H
    Real.exp (-M) ≤ ‖σ α‖ ∧ ‖σ α‖ ≤ Real.exp M := by
  intro M
  let w_G : InfinitePlace G := InfinitePlace.mk σ
  have hw_eq : ∀ x : G, w_G x = ‖σ x‖ := fun _ => rfl
  have hupper_gen :
      ∀ {β : G}, β ≠ 0 → absoluteLogHeight β ≤ H → w_G β ≤ Real.exp M := by
    intro β hβ hβH
    have hpos : 0 < w_G β := InfinitePlace.pos_iff.mpr hβ
    have hlog_le : Real.log (w_G β) ≤ M := by
      calc
        Real.log (w_G β) ≤ Real.posLog (w_G β) := by
          rw [Real.posLog_def]; exact le_max_right 0 _
        _ = 1 * Real.posLog (w_G β) := (one_mul _).symm
        _ ≤ (w_G.mult : ℝ) * Real.posLog (w_G β) :=
            mul_le_mul_of_nonneg_right InfinitePlace.one_le_mult Real.posLog_nonneg
        _ ≤ ∑ u : InfinitePlace G, (u.mult : ℝ) * Real.posLog (u β) :=
            Finset.single_le_sum
              (f := fun u : InfinitePlace G => (u.mult : ℝ) * Real.posLog (u β))
              (fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
              (Finset.mem_univ w_G)
        _ ≤ Height.logHeight₁ β := by
            rw [NumberField.logHeight₁_eq β]
            exact le_add_of_nonneg_right
              (finsum_nonneg fun _ => Real.posLog_nonneg)
        _ = (Module.finrank ℚ G : ℝ) * absoluteLogHeight β :=
            logHeight₁_eq_finrank_mul_absoluteLogHeight β
        _ ≤ M :=
            mul_le_mul_of_nonneg_left hβH (Nat.cast_nonneg _)
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hlog_le
  have hup := hupper_gen hα hH
  have hinv : w_G (α⁻¹) ≤ Real.exp M :=
    hupper_gen (inv_ne_zero hα) (by rw [absoluteLogHeight_inv]; exact hH)
  rw [map_inv₀] at hinv
  have hpos_α : 0 < w_G α := InfinitePlace.pos_iff.mpr hα
  have hlow : Real.exp (-M) ≤ w_G α := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos M) hpos_α]
    exact hinv
  exact ⟨by simpa [hw_eq] using hlow, by simpa [hw_eq] using hup⟩

set_option linter.style.haveILetI false in
/-- Local `2 × 2` archimedean Julia frames `(A_R, A_C, D_place)` at all infinite places
`w : InfinitePlace K`, interpolating all `n` normalized Julia root linear forms with distortion
at most `6 * exp(3 * [G : ℚ] * H_cr)`. -/
private lemma exists_archimedean_julia_place_frames
    {K G : Type*} [Field K] [NumberField K] [Field G] [NumberField G] [Algebra K G]
    {n : ℕ} (hn4 : 4 ≤ n) {F : K[X]} (hF_deg : F.natDegree = n)
    (hF_discr : binaryFormDiscr n F ≠ 0) (hsp : (F.map (algebraMap K G)).Splits)
    {H_cr : ℝ} (hH_cr_nn : 0 ≤ H_cr)
    (hcr_le : ∀ {θ₁ θ₂ θ₃ θ₄ : G},
      θ₁ ∈ (F.map (algebraMap K G)).roots.toFinset →
      θ₂ ∈ (F.map (algebraMap K G)).roots.toFinset →
      θ₃ ∈ (F.map (algebraMap K G)).roots.toFinset →
      θ₄ ∈ (F.map (algebraMap K G)).roots.toFinset →
      θ₁ ≠ θ₂ → θ₁ ≠ θ₃ → θ₁ ≠ θ₄ → θ₂ ≠ θ₃ → θ₂ ≠ θ₄ → θ₃ ≠ θ₄ →
      absoluteLogHeight (1 - fourRootCrossRatio θ₁ θ₂ θ₃ θ₄) ≤ H_cr) :
    let M_cr : ℝ := (Module.finrank ℚ G : ℝ) * H_cr
    ∃ (σ_place : InfinitePlace K → (G →+* ℂ))
      (A_R : {w : InfinitePlace K // w.IsReal} → Matrix (Fin 2) (Fin 2) ℝ)
      (A_C : {w : InfinitePlace K // w.IsComplex} → Matrix (Fin 2) (Fin 2) ℂ)
      (D_place : InfinitePlace K → ℝ),
      (∀ (w : InfinitePlace K) (x : K), σ_place w (algebraMap K G x) = w.embedding x) ∧
      (∀ w : InfinitePlace K, 0 < D_place w) ∧
      (∀ w : InfinitePlace K,
        (1 / 2) * Real.exp (-M_cr) ≤ D_place w ∧ D_place w ≤ Real.exp M_cr) ∧
      (∀ w : {w : InfinitePlace K // w.IsReal},
        |A_R w 0 0 * A_R w 1 1 - A_R w 0 1 * A_R w 1 0| = D_place w.1) ∧
      (∀ w : {w : InfinitePlace K // w.IsComplex},
        ‖A_C w 0 0 * A_C w 1 1 - A_C w 0 1 * A_C w 1 0‖ = D_place w.1) ∧
      (∀ (w : InfinitePlace K) (x₀ x₁ : K) (θ : G),
        θ ∈ (F.map (algebraMap K G)).roots.toFinset →
        ‖σ_place w (algebraMap K G x₀ - θ * algebraMap K G x₁)‖ /
          juliaRootScale (fun z => ‖σ_place w z‖) n F θ ≤
        6 * Real.exp (3 * M_cr) * frameNormAtPlace A_R A_C D_place w x₀ x₁) := by
  intro M_cr
  have hM_nn : 0 ≤ M_cr := mul_nonneg (Nat.cast_nonneg _) hH_cr_nn
  let φ_G := algebraMap K G
  let R := (F.map φ_G).roots.toFinset
  have hsep : F.Separable := separable_of_binaryFormDiscr_ne_zero (by omega) hF_deg hF_discr
  have hnodup : (F.map φ_G).roots.Nodup := Polynomial.nodup_roots hsep.map
  have hcard_R : R.card = n := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots,
      (F.natDegree_map_eq_of_injective φ_G.injective).trans hF_deg]
  have hR_two : 1 < R.card := by omega
  obtain ⟨θ_def₁, hθ_def₁, θ_def₂, hθ_def₂, hdef12⟩ := Finset.one_lt_card.mp hR_two
  letI : IsScalarTower ℚ K G := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  haveI : FiniteDimensional K G := FiniteDimensional.right ℚ K G
  let lift_emb : ∀ w : InfinitePlace K, {σ : G →+* ℂ // ∀ x : K, σ (φ_G x) = w.embedding x} :=
    fun w => by
      letI : Algebra K ℂ := w.embedding.toAlgebra
      let L : G →ₐ[K] ℂ := IsAlgClosed.lift
      exact ⟨L.toRingHom, fun x => L.commutes x⟩
  let σ_place : InfinitePlace K → (G →+* ℂ) := fun w => (lift_emb w).1
  have hσ_comm : ∀ (w : InfinitePlace K) (x : K), σ_place w (φ_G x) = w.embedding x :=
    fun w x => (lift_emb w).2 x
  have hpair_bounds :
      ∀ (w : InfinitePlace K) {θ₁ θ₂ : G},
        θ₁ ∈ R → θ₂ ∈ R → θ₁ ≠ θ₂ →
          Real.exp (-M_cr) ≤ juliaPairwiseDet (fun z => ‖σ_place w z‖) n F θ₁ θ₂ ∧
            juliaPairwiseDet (fun z => ‖σ_place w z‖) n F θ₁ θ₂ ≤ Real.exp M_cr := by
    intro w θ₁ θ₂ h1 h2 h12
    let abv_w : G → ℝ := fun z => ‖σ_place w z‖
    have habv_w : IsMulPlaceNorm abv_w := IsMulPlaceNorm.of_ringHom_normedField (σ_place w)
    have hid := juliaPairwiseDet_pow_eq_prod_one_sub_crossRatio habv_w hn4 hF_deg hF_discr hsp
      h1 h2 h12
    dsimp only at hid
    let U := (R.erase θ₁).erase θ₂
    have hθ₂_er : θ₂ ∈ R.erase θ₁ := Finset.mem_erase.mpr ⟨h12.symm, h2⟩
    have hcard_U : U.card = n - 2 := by
      dsimp only [U]
      rw [Finset.card_erase_of_mem hθ₂_er, Finset.card_erase_of_mem h1, hcard_R]
      omega
    let E_exp : ℕ := (n - 1) * (n - 2)
    have hE_pos : 0 < E_exp := Nat.mul_pos (by omega) (by omega)
    let K_exp : ℕ := (n - 2) * (n - 3)
    have hK_le_E : K_exp ≤ E_exp := by
      dsimp only [K_exp, E_exp]
      calc
        (n - 2) * (n - 3) ≤ (n - 2) * (n - 1) := Nat.mul_le_mul_left (n - 2) (by omega)
        _ = (n - 1) * (n - 2) := Nat.mul_comm _ _
    have hfactor :
        ∀ θ₃ ∈ U, ∀ θ₄ ∈ U.erase θ₃,
          Real.exp (-M_cr) ≤ abv_w (1 - fourRootCrossRatio θ₁ θ₂ θ₃ θ₄) ∧
            abv_w (1 - fourRootCrossRatio θ₁ θ₂ θ₃ θ₄) ≤ Real.exp M_cr := by
      intro θ₃ h3U θ₄ h4er
      have h4U : θ₄ ∈ U := Finset.mem_of_mem_erase h4er
      have h3R : θ₃ ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h3U)
      have h4R : θ₄ ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h4U)
      have h13 : θ₁ ≠ θ₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h3U)).1.symm
      have h14 : θ₁ ≠ θ₄ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h4U)).1.symm
      have h23 : θ₂ ≠ θ₃ := (Finset.mem_erase.mp h3U).1.symm
      have h24 : θ₂ ≠ θ₄ := (Finset.mem_erase.mp h4U).1.symm
      have h34 : θ₃ ≠ θ₄ := (Finset.mem_erase.mp h4er).1.symm
      have hne0 : 1 - fourRootCrossRatio θ₁ θ₂ θ₃ θ₄ ≠ 0 :=
        sub_ne_zero.mpr (fourRootCrossRatio_ne_one h12 h14 h23 h34).symm
      exact exp_neg_le_norm_le_exp_of_absoluteLogHeight_le (σ_place w) hne0
        (hcr_le h1 h2 h3R h4R h12 h13 h14 h23 h24 h34)
    have hprod_up :
        (∏ θ₃ ∈ U, ∏ θ₄ ∈ U.erase θ₃, abv_w (1 - fourRootCrossRatio θ₁ θ₂ θ₃ θ₄)) ≤
          (Real.exp M_cr) ^ E_exp := by
      have h1_up :
          (∏ θ₃ ∈ U, ∏ θ₄ ∈ U.erase θ₃, abv_w (1 - fourRootCrossRatio θ₁ θ₂ θ₃ θ₄)) ≤
            ∏ θ₃ ∈ U, ∏ _θ₄ ∈ U.erase θ₃, Real.exp M_cr :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
          fun θ₃ h3 => Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            fun θ₄ h4 => (hfactor θ₃ h3 θ₄ h4).2
      have hconst :
          (∏ θ₃ ∈ U, ∏ _θ₄ ∈ U.erase θ₃, Real.exp M_cr) = (Real.exp M_cr) ^ K_exp := by
        have hper : ∀ θ₃ ∈ U, (∏ _θ₄ ∈ U.erase θ₃, Real.exp M_cr) =
            (Real.exp M_cr) ^ (n - 3) := fun θ₃ h3 => by
          rw [Finset.prod_const, Finset.card_erase_of_mem h3, hcard_U,
            show n - 2 - 1 = n - 3 by omega]
        rw [Finset.prod_congr rfl hper, Finset.prod_const, hcard_U, ← pow_mul,
          Nat.mul_comm (n - 3) (n - 2)]
      rw [hconst] at h1_up
      exact h1_up.trans (pow_le_pow_right₀ (Real.one_le_exp hM_nn) hK_le_E)
    have hprod_low :
        (Real.exp (-M_cr)) ^ E_exp ≤
          ∏ θ₃ ∈ U, ∏ θ₄ ∈ U.erase θ₃, abv_w (1 - fourRootCrossRatio θ₁ θ₂ θ₃ θ₄) := by
      have h1_low :
          (∏ θ₃ ∈ U, ∏ _θ₄ ∈ U.erase θ₃, Real.exp (-M_cr)) ≤
            ∏ θ₃ ∈ U, ∏ θ₄ ∈ U.erase θ₃, abv_w (1 - fourRootCrossRatio θ₁ θ₂ θ₃ θ₄) :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
          fun θ₃ h3 => Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
            fun θ₄ h4 => (hfactor θ₃ h3 θ₄ h4).1
      have hconst :
          (∏ θ₃ ∈ U, ∏ _θ₄ ∈ U.erase θ₃, Real.exp (-M_cr)) = (Real.exp (-M_cr)) ^ K_exp := by
        have hper : ∀ θ₃ ∈ U, (∏ _θ₄ ∈ U.erase θ₃, Real.exp (-M_cr)) =
            (Real.exp (-M_cr)) ^ (n - 3) := fun θ₃ h3 => by
          rw [Finset.prod_const, Finset.card_erase_of_mem h3, hcard_U,
            show n - 2 - 1 = n - 3 by omega]
        rw [Finset.prod_congr rfl hper, Finset.prod_const, hcard_U, ← pow_mul,
          Nat.mul_comm (n - 3) (n - 2)]
      rw [hconst] at h1_low
      have hexp_le1 : Real.exp (-M_cr) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact (pow_le_pow_of_le_one (Real.exp_pos _).le hexp_le1 hK_le_E).trans h1_low
    rw [← hid] at hprod_up hprod_low
    have hdet_nn : 0 ≤ juliaPairwiseDet abv_w n F θ₁ θ₂ :=
      div_nonneg (norm_nonneg _)
        (mul_pos (juliaRootScale_pos habv_w (by omega) hF_deg hF_discr hsp h1)
          (juliaRootScale_pos habv_w (by omega) hF_deg hF_discr hsp h2)).le
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      exact (not_lt_of_ge hprod_low) (pow_lt_pow_left₀ hlt hdet_nn hE_pos.ne')
    · by_contra hgt
      push Not at hgt
      exact (not_lt_of_ge hprod_up) (pow_lt_pow_left₀ hgt (Real.exp_pos _).le hE_pos.ne')
  have hreal_conj_root :
      ∀ (w : {w : InfinitePlace K // w.IsReal}) {θ₁ : G},
        θ₁ ∈ R → (σ_place w.1 θ₁).im ≠ 0 →
          ∃ θ₂ ∈ R, θ₁ ≠ θ₂ ∧
            σ_place w.1 θ₂ = starRingEnd ℂ (σ_place w.1 θ₁) ∧
            juliaRootScale (fun z => ‖σ_place w.1 z‖) n F θ₂ =
              juliaRootScale (fun z => ‖σ_place w.1 z‖) n F θ₁ := by
    intro w θ₁ hθ₁ him_ne
    have hw_conj_K : ∀ x : K, starRingEnd ℂ (w.1.embedding x) = w.1.embedding x := by
      intro x
      rw [← InfinitePlace.embedding_of_isReal_apply w.2 x, Complex.conj_ofReal]
    have hpoly_eq : (F.map φ_G).map (σ_place w.1) = F.map w.1.embedding := by
      rw [Polynomial.map_map]
      congr 1
      ext x
      exact hσ_comm w.1 x
    have hF0 : F ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hF_deg; omega
    have hθ₁_root : Polynomial.IsRoot (F.map w.1.embedding) (σ_place w.1 θ₁) := by
      rw [← hpoly_eq]
      have h1 : Polynomial.IsRoot (F.map φ_G) θ₁ :=
        (Polynomial.mem_roots (Polynomial.map_ne_zero hF0)).mp (Multiset.mem_toFinset.mp hθ₁)
      exact h1.map (f := σ_place w.1)
    have hconj_poly : (F.map w.1.embedding).map (starRingEnd ℂ) = F.map w.1.embedding := by
      rw [Polynomial.map_map]
      congr 1
      ext x
      exact hw_conj_K x
    have hconj_root :
        Polynomial.IsRoot ((F.map φ_G).map (σ_place w.1)) (starRingEnd ℂ (σ_place w.1 θ₁)) := by
      rw [hpoly_eq, ← hconj_poly]
      exact hθ₁_root.map (f := starRingEnd ℂ)
    have han : F.coeff n ≠ 0 := by rw [← hF_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hF0
    have hFG_fact : F.map φ_G = C (φ_G (F.coeff n)) * ∏ α ∈ R, (X - C α) := by
      let F_mon : K[X] := C ((F.coeff n)⁻¹) * F
      have hmon_G : (F_mon.map φ_G).Monic := by
        have hm : F_mon.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff,
            Polynomial.natDegree_C_mul (inv_ne_zero han), hF_deg]
          dsimp only [F_mon]; rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ han]
        exact hm.map φ_G
      have hsp_mon : (F_mon.map φ_G).Splits := by
        dsimp only [F_mon]; rw [Polynomial.map_mul, Polynomial.map_C]
        exact Polynomial.Splits.mul (Polynomial.Splits.C _) hsp
      have hnd_mon : (F_mon.map φ_G).roots.Nodup := by
        dsimp only [F_mon]
        rw [Polynomial.map_mul, Polynomial.map_C,
          Polynomial.roots_C_mul _ ((map_ne_zero φ_G).mpr (inv_ne_zero han))]
        exact hnodup
      have hr_mon : (F_mon.map φ_G).roots.toFinset = R := by
        dsimp only [F_mon, R]
        rw [Polynomial.map_mul, Polynomial.map_C,
          Polynomial.roots_C_mul _ ((map_ne_zero φ_G).mpr (inv_ne_zero han))]
      have h1 := hsp_mon.eq_prod_roots_of_monic hmon_G
      have h2 : ((F_mon.map φ_G).roots.map fun a => X - C a).prod = ∏ α ∈ R, (X - C α) := by
        rw [← hr_mon]
        have hrec : ∀ (s : Multiset G), s.Nodup →
            (s.map fun a => (X - C a : G[X])).prod = ∏ α ∈ s.toFinset, (X - C α) := by
          intro s hs
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a t ih =>
            obtain ⟨ha_not, ht_nd⟩ := Multiset.nodup_cons.mp hs
            rw [Multiset.map_cons, Multiset.prod_cons, Multiset.toFinset_cons,
              Finset.prod_insert (Multiset.mem_toFinset.not.mpr ha_not), ih ht_nd]
        exact hrec _ hnd_mon
      rw [h2] at h1
      have hFeq : F = C (F.coeff n) * F_mon := by
        dsimp only [F_mon]
        rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ han, Polynomial.C_1, one_mul]
      have hmap_eq := congrArg (Polynomial.map φ_G) hFeq
      rwa [Polynomial.map_mul, Polynomial.map_C, h1] at hmap_eq
    have hev0 :
        (((F.map φ_G).map (σ_place w.1)).eval (starRingEnd ℂ (σ_place w.1 θ₁))) = 0 :=
      hconj_root
    rw [hFG_fact, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hev0
    have hlead_ne : σ_place w.1 (φ_G (F.coeff n)) ≠ 0 :=
      (map_ne_zero (σ_place w.1)).mpr ((map_ne_zero φ_G).mpr han)
    have hprod0 :
        (∏ x ∈ R,
          ((X - C x : G[X]).map (σ_place w.1)).eval (starRingEnd ℂ (σ_place w.1 θ₁))) = 0 :=
      (mul_eq_zero.mp hev0).resolve_left hlead_ne
    obtain ⟨θ₂, hθ₂, hfac0⟩ := Finset.prod_eq_zero_iff.mp hprod0
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hfac0
    have hσ2 : σ_place w.1 θ₂ = starRingEnd ℂ (σ_place w.1 θ₁) :=
      (sub_eq_zero.mp hfac0).symm
    have h12 : θ₁ ≠ θ₂ := by
      intro heq
      subst heq
      have him2 : (starRingEnd ℂ (σ_place w.1 θ₁)).im = (σ_place w.1 θ₁).im := by
        rw [← hσ2]
      rw [Complex.conj_im] at him2
      exact him_ne (by linarith)
    have hderiv_eq :
        ‖σ_place w.1 ((F.map (algebraMap K G)).derivative.eval θ₂)‖ =
          ‖σ_place w.1 ((F.map (algebraMap K G)).derivative.eval θ₁)‖ := by
      have hm1 :
          σ_place w.1 ((F.map φ_G).derivative.eval θ₂) =
            (F.map w.1.embedding).derivative.eval (σ_place w.1 θ₂) := by
        rw [← Polynomial.eval_map_apply (σ_place w.1), ← Polynomial.derivative_map, hpoly_eq]
      have hm2 :
          σ_place w.1 ((F.map φ_G).derivative.eval θ₁) =
            (F.map w.1.embedding).derivative.eval (σ_place w.1 θ₁) := by
        rw [← Polynomial.eval_map_apply (σ_place w.1), ← Polynomial.derivative_map, hpoly_eq]
      have hconj_deriv :
          (F.map w.1.embedding).derivative.eval (starRingEnd ℂ (σ_place w.1 θ₁)) =
            starRingEnd ℂ ((F.map w.1.embedding).derivative.eval (σ_place w.1 θ₁)) := by
        rw [← Polynomial.eval_map_apply (starRingEnd ℂ), ← Polynomial.derivative_map, hconj_poly]
      dsimp only [φ_G] at hm1 hm2
      rw [hm1, hσ2, hconj_deriv, Complex.norm_conj, ← hm2]
    refine ⟨θ₂, hθ₂, h12, hσ2, ?_⟩
    unfold juliaRootScale
    dsimp only
    rw [hderiv_eq]
  let nonrealRoots : {w : InfinitePlace K // w.IsReal} → Finset G :=
    fun w => R.filter fun θ => (σ_place w.1 θ).im ≠ 0
  let A_R : {w : InfinitePlace K // w.IsReal} → Matrix (Fin 2) (Fin 2) ℝ :=
    fun w =>
      if hnr : (nonrealRoots w).Nonempty then
        let θ₁ := hnr.choose
        let t₁ := juliaRootScale (fun z => ‖σ_place w.1 z‖) n F θ₁
        !![t₁⁻¹, -(σ_place w.1 θ₁).re * t₁⁻¹; 0, -(σ_place w.1 θ₁).im * t₁⁻¹]
      else
        let t₁ := juliaRootScale (fun z => ‖σ_place w.1 z‖) n F θ_def₁
        let t₂ := juliaRootScale (fun z => ‖σ_place w.1 z‖) n F θ_def₂
        !![t₁⁻¹, -(σ_place w.1 θ_def₁).re * t₁⁻¹; t₂⁻¹, -(σ_place w.1 θ_def₂).re * t₂⁻¹]
  let A_C : {w : InfinitePlace K // w.IsComplex} → Matrix (Fin 2) (Fin 2) ℂ :=
    fun w =>
      let t₁ := juliaRootScale (fun z => ‖σ_place w.1 z‖) n F θ_def₁
      let t₂ := juliaRootScale (fun z => ‖σ_place w.1 z‖) n F θ_def₂
      !![((t₁ : ℂ))⁻¹, -σ_place w.1 θ_def₁ * ((t₁ : ℂ))⁻¹;
         ((t₂ : ℂ))⁻¹, -σ_place w.1 θ_def₂ * ((t₂ : ℂ))⁻¹]
  let D_place : InfinitePlace K → ℝ :=
    fun w =>
      if hw : w.IsReal then
        let M := A_R ⟨w, hw⟩
        |M 0 0 * M 1 1 - M 0 1 * M 1 0|
      else
        let hwc := InfinitePlace.not_isReal_iff_isComplex.mp hw
        let M := A_C ⟨w, hwc⟩
        ‖M 0 0 * M 1 1 - M 0 1 * M 1 0‖
  have hdet_R :
      ∀ w : {w : InfinitePlace K // w.IsReal},
        |A_R w 0 0 * A_R w 1 1 - A_R w 0 1 * A_R w 1 0| = D_place w.1 := by
    intro ⟨w, hw⟩
    dsimp only [D_place]
    simp only [hw, ↓reduceDIte]
  have hdet_C :
      ∀ w : {w : InfinitePlace K // w.IsComplex},
        ‖A_C w 0 0 * A_C w 1 1 - A_C w 0 1 * A_C w 1 0‖ = D_place w.1 := by
    intro ⟨w, hwc⟩
    have hw : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hwc
    dsimp only [D_place]
    simp only [hw, ↓reduceDIte]
  -- Helper linking `juliaNormalizedForm_le_of_pair_le_arch` to `6 * exp(3 * M_cr) * X_val`
  have hcramer_finish :
      ∀ (w : InfinitePlace K) {θ₁ θ₂ : G} (h1 : θ₁ ∈ R) (h2 : θ₂ ∈ R) (h12 : θ₁ ≠ θ₂)
        {x₀ x₁ : K} {X_val : ℝ} (hX_nn : 0 ≤ X_val)
        (hform1 : ‖σ_place w (φ_G x₀ - θ₁ * φ_G x₁)‖ /
          juliaRootScale (fun z => ‖σ_place w z‖) n F θ₁ ≤ 2 * Real.exp M_cr * X_val)
        (hform2 : ‖σ_place w (φ_G x₀ - θ₂ * φ_G x₁)‖ /
          juliaRootScale (fun z => ‖σ_place w z‖) n F θ₂ ≤ 2 * Real.exp M_cr * X_val)
        {θ_k : G} (hθ_k : θ_k ∈ R),
        ‖σ_place w (φ_G x₀ - θ_k * φ_G x₁)‖ /
          juliaRootScale (fun z => ‖σ_place w z‖) n F θ_k ≤
        6 * Real.exp (3 * M_cr) * X_val := by
    intro w θ₁ θ₂ h1 h2 h12 x₀ x₁ X_val hX_nn hform1 hform2 θ_k hθ_k
    let abv_w : G → ℝ := fun z => ‖σ_place w z‖
    have habv_w : IsMulPlaceNorm abv_w := IsMulPlaceNorm.of_ringHom_normedField (σ_place w)
    have hadd_w : ∀ x y : G, abv_w (x + y) ≤ abv_w x + abv_w y := fun x y => by
      dsimp only [abv_w]; rw [map_add]; exact norm_add_le _ _
    have hB_nn : 0 ≤ 2 * Real.exp M_cr * X_val := by positivity
    have hraw := juliaNormalizedForm_le_of_pair_le_arch habv_w hadd_w (by omega) hF_deg hF_discr
      hsp h1 h2 h12 hB_nn hform1 hform2 hθ_k
    have hpb12 := hpair_bounds w h1 h2 h12
    have h2k_le : juliaPairwiseDet abv_w n F θ₂ θ_k ≤ Real.exp M_cr := by
      by_cases h2k : θ₂ = θ_k
      · subst h2k
        unfold juliaPairwiseDet
        simp only [sub_self, abv_w, map_zero, norm_zero, zero_div]
        exact (Real.exp_pos M_cr).le
      · exact (hpair_bounds w h2 hθ_k h2k).2
    have h1k_le : juliaPairwiseDet abv_w n F θ₁ θ_k ≤ Real.exp M_cr := by
      by_cases h1k : θ₁ = θ_k
      · subst h1k
        unfold juliaPairwiseDet
        simp only [sub_self, abv_w, map_zero, norm_zero, zero_div]
        exact (Real.exp_pos M_cr).le
      · exact (hpair_bounds w h1 hθ_k h1k).2
    have hdet12_pos : 0 < juliaPairwiseDet abv_w n F θ₁ θ₂ :=
      lt_of_lt_of_le (Real.exp_pos _) hpb12.1
    have hratio_le :
        (juliaPairwiseDet abv_w n F θ₂ θ_k + juliaPairwiseDet abv_w n F θ₁ θ_k) /
          juliaPairwiseDet abv_w n F θ₁ θ₂ + 1 ≤
        3 * Real.exp (2 * M_cr) := by
      have hdiv_le :
          (juliaPairwiseDet abv_w n F θ₂ θ_k + juliaPairwiseDet abv_w n F θ₁ θ_k) /
            juliaPairwiseDet abv_w n F θ₁ θ₂ ≤
          (2 * Real.exp M_cr) / Real.exp (-M_cr) := by
        calc
          (juliaPairwiseDet abv_w n F θ₂ θ_k + juliaPairwiseDet abv_w n F θ₁ θ_k) /
              juliaPairwiseDet abv_w n F θ₁ θ₂
            ≤ (2 * Real.exp M_cr) / juliaPairwiseDet abv_w n F θ₁ θ₂ :=
              div_le_div_of_nonneg_right (by linarith) hdet12_pos.le
          _ ≤ (2 * Real.exp M_cr) / Real.exp (-M_cr) :=
              div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hpb12.1
      have hexp2 : (2 * Real.exp M_cr) / Real.exp (-M_cr) = 2 * Real.exp (2 * M_cr) := by
        rw [Real.exp_neg, div_inv_eq_mul, mul_assoc, ← Real.exp_add, ← two_mul]
      have h1_le_exp2 : (1 : ℝ) ≤ Real.exp (2 * M_cr) :=
        Real.one_le_exp (by linarith)
      linarith
    refine hraw.trans ?_
    calc
      ((juliaPairwiseDet abv_w n F θ₂ θ_k + juliaPairwiseDet abv_w n F θ₁ θ_k) /
          juliaPairwiseDet abv_w n F θ₁ θ₂ + 1) *
        (2 * Real.exp M_cr * X_val)
        ≤ (3 * Real.exp (2 * M_cr)) * (2 * Real.exp M_cr * X_val) :=
          mul_le_mul_of_nonneg_right hratio_le hB_nn
      _ = 6 * (Real.exp (2 * M_cr) * Real.exp M_cr) * X_val := by ring
      _ = 6 * Real.exp (3 * M_cr) * X_val := by
          rw [← Real.exp_add, show 2 * M_cr + M_cr = 3 * M_cr by ring]
  have hD_eval_and_pair :
      ∀ w : InfinitePlace K,
        ((1 / 2) * Real.exp (-M_cr) ≤ D_place w ∧ D_place w ≤ Real.exp M_cr) ∧
        ∀ (x₀ x₁ : K) (θ_k : G), θ_k ∈ R →
          ‖σ_place w (φ_G x₀ - θ_k * φ_G x₁)‖ /
            juliaRootScale (fun z => ‖σ_place w z‖) n F θ_k ≤
          6 * Real.exp (3 * M_cr) * frameNormAtPlace A_R A_C D_place w x₀ x₁ := by
    intro w
    let abv_w : G → ℝ := fun z => ‖σ_place w z‖
    have habv_w : IsMulPlaceNorm abv_w := IsMulPlaceNorm.of_ringHom_normedField (σ_place w)
    by_cases hw : w.IsReal
    · by_cases hnr : (nonrealRoots ⟨w, hw⟩).Nonempty
      · -- Case 1: Real place `w` with a nonreal root `θ₁` and conjugate `θ₂`
        let θ₁ := hnr.choose
        have hθ₁_mem := Finset.mem_filter.mp hnr.choose_spec
        have hθ₁ : θ₁ ∈ R := hθ₁_mem.1
        have him_ne : (σ_place w θ₁).im ≠ 0 := hθ₁_mem.2
        obtain ⟨θ₂, hθ₂, h12, hσ2, ht2_eq⟩ := hreal_conj_root ⟨w, hw⟩ hθ₁ him_ne
        let t₁ := juliaRootScale abv_w n F θ₁
        have ht₁_pos : 0 < t₁ := juliaRootScale_pos habv_w (by omega) hF_deg hF_discr hsp hθ₁
        have hAR_eq :
            A_R ⟨w, hw⟩ =
              !![t₁⁻¹, -(σ_place w θ₁).re * t₁⁻¹; 0, -(σ_place w θ₁).im * t₁⁻¹] := by
          dsimp only [A_R]; simp only [hnr, ↓reduceDIte]; rfl
        have hD_eq : D_place w = (1 / 2) * juliaPairwiseDet abv_w n F θ₁ θ₂ := by
          rw [← hdet_R ⟨w, hw⟩, hAR_eq]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            mul_zero, sub_zero]
          have hdiff_im : ‖σ_place w (θ₁ - θ₂)‖ = 2 * |(σ_place w θ₁).im| := by
            rw [map_sub, hσ2]
            have hsub_c :
                σ_place w θ₁ - starRingEnd ℂ (σ_place w θ₁) =
                  ((2 * (σ_place w θ₁).im : ℝ) : ℂ) * Complex.I := by
              apply Complex.ext <;> simp [two_mul]
            rw [hsub_c, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          unfold juliaPairwiseDet
          change |t₁⁻¹ * (-(σ_place w θ₁).im * t₁⁻¹)| =
            1 / 2 * (‖σ_place w (θ₁ - θ₂)‖ / (t₁ * juliaRootScale abv_w n F θ₂))
          have ht2_eq' : juliaRootScale abv_w n F θ₂ = t₁ := ht2_eq
          rw [ht2_eq', hdiff_im,
            show t₁⁻¹ * (-(σ_place w θ₁).im * t₁⁻¹) = -((σ_place w θ₁).im / (t₁ * t₁)) by ring,
            abs_neg, abs_div, abs_of_pos (mul_pos ht₁_pos ht₁_pos)]
          field_simp [ht₁_pos.ne']
        have hpb12 := hpair_bounds w hθ₁ hθ₂ h12
        have hD_bds : (1 / 2) * Real.exp (-M_cr) ≤ D_place w ∧ D_place w ≤ Real.exp M_cr := by
          rw [hD_eq]
          exact ⟨by linarith [hpb12.1], by linarith [hpb12.2, Real.exp_pos M_cr]⟩
        refine ⟨hD_bds, fun x₀ x₁ θ_k hθ_k => ?_⟩
        have hDw_pos : 0 < D_place w := lt_of_lt_of_le (by positivity) hD_bds.1
        let emb := InfinitePlace.embedding_of_isReal hw
        have hσ_real : ∀ x : K, σ_place w (φ_G x) = (emb x : ℂ) := fun x => by
          rw [hσ_comm w x, ← InfinitePlace.embedding_of_isReal_apply hw x]
        let u₀ : ℝ := (emb x₀ - (σ_place w θ₁).re * emb x₁) * t₁⁻¹
        let u₁ : ℝ := -(σ_place w θ₁).im * emb x₁ * t₁⁻¹
        have hX_eq : max |u₀| |u₁| = Real.sqrt (D_place w) *
            frameNormAtPlace A_R A_C D_place w x₀ x₁ := by
          unfold frameNormAtPlace
          simp only [hw, ↓reduceDIte, hAR_eq, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, zero_mul, zero_add]
          have hr0 : t₁⁻¹ * emb x₀ + -(σ_place w θ₁).re * t₁⁻¹ * emb x₁ = u₀ := by
            dsimp only [u₀]; ring
          have hr1 : -(σ_place w θ₁).im * t₁⁻¹ * emb x₁ = u₁ := by
            dsimp only [u₁]; ring
          rw [hr0, hr1, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hDw_pos).ne']
        have hXw_nn : 0 ≤ frameNormAtPlace A_R A_C D_place w x₀ x₁ := by
          rw [← mul_nonneg_iff_of_pos_left (Real.sqrt_pos.mpr hDw_pos), ← hX_eq]
          exact (abs_nonneg u₀).trans (le_max_left _ _)
        have hz1_re_im :
            (σ_place w (φ_G x₀ - θ₁ * φ_G x₁)).re = u₀ * t₁ ∧
              (σ_place w (φ_G x₀ - θ₁ * φ_G x₁)).im = u₁ * t₁ := by
          rw [map_sub, map_mul, hσ_real x₀, hσ_real x₁]
          dsimp only [u₀, u₁]
          constructor
          · simp [Complex.sub_re, Complex.mul_re]; field_simp [ht₁_pos.ne']
          · simp [Complex.sub_im, Complex.mul_im]; field_simp [ht₁_pos.ne']
        have hsqrt_le : Real.sqrt (D_place w) ≤ Real.exp M_cr := by
          have h1 : Real.sqrt (D_place w) ≤ Real.sqrt ((Real.exp M_cr) ^ 2) :=
            Real.sqrt_le_sqrt (hD_bds.2.trans (by nlinarith [Real.one_le_exp hM_nn]))
          rwa [Real.sqrt_sq (Real.exp_pos M_cr).le] at h1
        have hform1 :
            ‖σ_place w (φ_G x₀ - θ₁ * φ_G x₁)‖ / t₁ ≤
              2 * Real.exp M_cr * frameNormAtPlace A_R A_C D_place w x₀ x₁ := by
          have hnorm_z :
              ‖σ_place w (φ_G x₀ - θ₁ * φ_G x₁)‖ ≤ 2 * max |u₀| |u₁| * t₁ := by
            calc
              ‖σ_place w (φ_G x₀ - θ₁ * φ_G x₁)‖
                ≤ |(σ_place w (φ_G x₀ - θ₁ * φ_G x₁)).re| +
                    |(σ_place w (φ_G x₀ - θ₁ * φ_G x₁)).im| :=
                  Complex.norm_le_abs_re_add_abs_im _
              _ = |u₀| * t₁ + |u₁| * t₁ := by
                  rw [hz1_re_im.1, hz1_re_im.2, abs_mul u₀ t₁, abs_mul u₁ t₁,
                    abs_of_pos ht₁_pos]
              _ ≤ max |u₀| |u₁| * t₁ + max |u₀| |u₁| * t₁ :=
                  add_le_add
                    (mul_le_mul_of_nonneg_right (le_max_left _ _) ht₁_pos.le)
                    (mul_le_mul_of_nonneg_right (le_max_right _ _) ht₁_pos.le)
              _ = 2 * max |u₀| |u₁| * t₁ := by ring
          calc
            ‖σ_place w (φ_G x₀ - θ₁ * φ_G x₁)‖ / t₁
              ≤ 2 * max |u₀| |u₁| := (div_le_iff₀ ht₁_pos).mpr hnorm_z
            _ = 2 * Real.sqrt (D_place w) * frameNormAtPlace A_R A_C D_place w x₀ x₁ := by
                rw [hX_eq]; ring
            _ ≤ 2 * Real.exp M_cr * frameNormAtPlace A_R A_C D_place w x₀ x₁ :=
                mul_le_mul_of_nonneg_right (by linarith) hXw_nn
        have hform2 :
            ‖σ_place w (φ_G x₀ - θ₂ * φ_G x₁)‖ / juliaRootScale abv_w n F θ₂ ≤
              2 * Real.exp M_cr * frameNormAtPlace A_R A_C D_place w x₀ x₁ := by
          have hconj_lin :
              σ_place w (φ_G x₀ - θ₂ * φ_G x₁) =
                starRingEnd ℂ (σ_place w (φ_G x₀ - θ₁ * φ_G x₁)) := by
            rw [map_sub, map_mul, map_sub, map_mul, map_sub, map_mul,
              hσ_real x₀, hσ_real x₁, hσ2, Complex.conj_ofReal, Complex.conj_ofReal]
          rw [ht2_eq, hconj_lin, Complex.norm_conj]
          exact hform1
        exact hcramer_finish w hθ₁ hθ₂ h12 hXw_nn hform1 hform2 hθ_k
      · -- Case 2: Real place `w` where all roots `θ ∈ R` map into `ℝ`
        have hall_real : ∀ θ ∈ R, (σ_place w θ).im = 0 := by
          intro θ hθ
          by_contra him
          exact hnr ⟨θ, Finset.mem_filter.mpr ⟨hθ, him⟩⟩
        let t₁ := juliaRootScale abv_w n F θ_def₁
        let t₂ := juliaRootScale abv_w n F θ_def₂
        have ht₁_pos : 0 < t₁ := juliaRootScale_pos habv_w (by omega) hF_deg hF_discr hsp hθ_def₁
        have ht₂_pos : 0 < t₂ := juliaRootScale_pos habv_w (by omega) hF_deg hF_discr hsp hθ_def₂
        have hAR_eq :
            A_R ⟨w, hw⟩ =
              !![t₁⁻¹, -(σ_place w θ_def₁).re * t₁⁻¹;
                 t₂⁻¹, -(σ_place w θ_def₂).re * t₂⁻¹] := by
          dsimp only [A_R]; simp only [hnr, ↓reduceDIte]; rfl
        have h1_re : σ_place w θ_def₁ = ((σ_place w θ_def₁).re : ℂ) :=
          Complex.ext rfl (hall_real θ_def₁ hθ_def₁)
        have h2_re : σ_place w θ_def₂ = ((σ_place w θ_def₂).re : ℂ) :=
          Complex.ext rfl (hall_real θ_def₂ hθ_def₂)
        have hD_eq : D_place w = juliaPairwiseDet abv_w n F θ_def₁ θ_def₂ := by
          rw [← hdet_R ⟨w, hw⟩, hAR_eq]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hdiff_re :
              ‖σ_place w (θ_def₁ - θ_def₂)‖ =
                |(σ_place w θ_def₁).re - (σ_place w θ_def₂).re| := by
            conv_lhs => rw [map_sub, h1_re, h2_re]
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          unfold juliaPairwiseDet
          change |t₁⁻¹ * (-(σ_place w θ_def₂).re * t₂⁻¹) -
              (-(σ_place w θ_def₁).re * t₁⁻¹) * t₂⁻¹| =
            ‖σ_place w (θ_def₁ - θ_def₂)‖ / (t₁ * t₂)
          rw [hdiff_re,
            show t₁⁻¹ * (-(σ_place w θ_def₂).re * t₂⁻¹) -
                (-(σ_place w θ_def₁).re * t₁⁻¹) * t₂⁻¹ =
              ((σ_place w θ_def₁).re - (σ_place w θ_def₂).re) / (t₁ * t₂) by ring,
            abs_div, abs_of_pos (mul_pos ht₁_pos ht₂_pos)]
        have hpb12 := hpair_bounds w hθ_def₁ hθ_def₂ hdef12
        have hD_bds : (1 / 2) * Real.exp (-M_cr) ≤ D_place w ∧ D_place w ≤ Real.exp M_cr := by
          rw [hD_eq]
          exact ⟨by linarith [hpb12.1, Real.exp_pos (-M_cr)], hpb12.2⟩
        refine ⟨hD_bds, fun x₀ x₁ θ_k hθ_k => ?_⟩
        have hDw_pos : 0 < D_place w := lt_of_lt_of_le (by positivity) hD_bds.1
        let emb := InfinitePlace.embedding_of_isReal hw
        have hσ_real : ∀ x : K, σ_place w (φ_G x) = (emb x : ℂ) := fun x => by
          rw [hσ_comm w x, ← InfinitePlace.embedding_of_isReal_apply hw x]
        let u₀ : ℝ := t₁⁻¹ * emb x₀ + -(σ_place w θ_def₁).re * t₁⁻¹ * emb x₁
        let u₁ : ℝ := t₂⁻¹ * emb x₀ + -(σ_place w θ_def₂).re * t₂⁻¹ * emb x₁
        have hX_eq : max |u₀| |u₁| = Real.sqrt (D_place w) *
            frameNormAtPlace A_R A_C D_place w x₀ x₁ := by
          unfold frameNormAtPlace
          simp only [hw, ↓reduceDIte, hAR_eq, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hDw_pos).ne']
        have hXw_nn : 0 ≤ frameNormAtPlace A_R A_C D_place w x₀ x₁ := by
          rw [← mul_nonneg_iff_of_pos_left (Real.sqrt_pos.mpr hDw_pos), ← hX_eq]
          exact (abs_nonneg u₀).trans (le_max_left _ _)
        have hsqrt_le : Real.sqrt (D_place w) ≤ Real.exp M_cr := by
          have h1 : Real.sqrt (D_place w) ≤ Real.sqrt ((Real.exp M_cr) ^ 2) :=
            Real.sqrt_le_sqrt (hD_bds.2.trans (by nlinarith [Real.one_le_exp hM_nn]))
          rwa [Real.sqrt_sq (Real.exp_pos M_cr).le] at h1
        have hform1 :
            ‖σ_place w (φ_G x₀ - θ_def₁ * φ_G x₁)‖ / t₁ ≤
              2 * Real.exp M_cr * frameNormAtPlace A_R A_C D_place w x₀ x₁ := by
          have heq1 : ‖σ_place w (φ_G x₀ - θ_def₁ * φ_G x₁)‖ / t₁ = |u₀| := by
            rw [map_sub, map_mul, hσ_real x₀, hσ_real x₁, h1_re,
              ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
              ← abs_of_pos ht₁_pos, ← abs_div]
            congr 1; dsimp only [u₀]; field_simp [ht₁_pos.ne']; ring
          rw [heq1]
          calc
            |u₀| ≤ max |u₀| |u₁| := le_max_left _ _
            _ = Real.sqrt (D_place w) * frameNormAtPlace A_R A_C D_place w x₀ x₁ := hX_eq
            _ ≤ 2 * Real.exp M_cr * frameNormAtPlace A_R A_C D_place w x₀ x₁ :=
                mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos M_cr]) hXw_nn
        have hform2 :
            ‖σ_place w (φ_G x₀ - θ_def₂ * φ_G x₁)‖ / t₂ ≤
              2 * Real.exp M_cr * frameNormAtPlace A_R A_C D_place w x₀ x₁ := by
          have heq2 : ‖σ_place w (φ_G x₀ - θ_def₂ * φ_G x₁)‖ / t₂ = |u₁| := by
            rw [map_sub, map_mul, hσ_real x₀, hσ_real x₁, h2_re,
              ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
              ← abs_of_pos ht₂_pos, ← abs_div]
            congr 1; dsimp only [u₁]; field_simp [ht₂_pos.ne']; ring
          rw [heq2]
          calc
            |u₁| ≤ max |u₀| |u₁| := le_max_right _ _
            _ = Real.sqrt (D_place w) * frameNormAtPlace A_R A_C D_place w x₀ x₁ := hX_eq
            _ ≤ 2 * Real.exp M_cr * frameNormAtPlace A_R A_C D_place w x₀ x₁ :=
                mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos M_cr]) hXw_nn
        exact hcramer_finish w hθ_def₁ hθ_def₂ hdef12 hXw_nn hform1 hform2 hθ_k
    · -- Case 3: Complex place `w`
      have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
      let t₁ := juliaRootScale abv_w n F θ_def₁
      let t₂ := juliaRootScale abv_w n F θ_def₂
      have ht₁_pos : 0 < t₁ := juliaRootScale_pos habv_w (by omega) hF_deg hF_discr hsp hθ_def₁
      have ht₂_pos : 0 < t₂ := juliaRootScale_pos habv_w (by omega) hF_deg hF_discr hsp hθ_def₂
      have hD_eq : D_place w = juliaPairwiseDet abv_w n F θ_def₁ θ_def₂ := by
        rw [← hdet_C ⟨w, hwc⟩]
        dsimp only [A_C]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        unfold juliaPairwiseDet
        change ‖((t₁ : ℂ))⁻¹ * (-σ_place w θ_def₂ * ((t₂ : ℂ))⁻¹) -
            (-σ_place w θ_def₁ * ((t₁ : ℂ))⁻¹) * ((t₂ : ℂ))⁻¹‖ =
          ‖σ_place w (θ_def₁ - θ_def₂)‖ / (t₁ * t₂)
        have h1 :
            ((t₁ : ℂ))⁻¹ * (-σ_place w θ_def₂ * ((t₂ : ℂ))⁻¹) -
              (-σ_place w θ_def₁ * ((t₁ : ℂ))⁻¹) * ((t₂ : ℂ))⁻¹ =
            σ_place w (θ_def₁ - θ_def₂) / ((t₁ * t₂ : ℝ) : ℂ) := by
          rw [map_sub, Complex.ofReal_mul]
          have ht1c : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₁_pos.ne'
          have ht2c : (t₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₂_pos.ne'
          field_simp [ht1c, ht2c]
          ring
        rw [h1, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos ht₁_pos ht₂_pos)]
      have hpb12 := hpair_bounds w hθ_def₁ hθ_def₂ hdef12
      have hD_bds : (1 / 2) * Real.exp (-M_cr) ≤ D_place w ∧ D_place w ≤ Real.exp M_cr := by
        rw [hD_eq]
        exact ⟨by linarith [hpb12.1, Real.exp_pos (-M_cr)], hpb12.2⟩
      refine ⟨hD_bds, fun x₀ x₁ θ_k hθ_k => ?_⟩
      have hDw_pos : 0 < D_place w := lt_of_lt_of_le (by positivity) hD_bds.1
      let u₀ : ℂ := ((t₁ : ℂ))⁻¹ * w.embedding x₀ + -σ_place w θ_def₁ * ((t₁ : ℂ))⁻¹ * w.embedding x₁
      let u₁ : ℂ := ((t₂ : ℂ))⁻¹ * w.embedding x₀ + -σ_place w θ_def₂ * ((t₂ : ℂ))⁻¹ * w.embedding x₁
      have hX_eq : max ‖u₀‖ ‖u₁‖ = Real.sqrt (D_place w) *
          frameNormAtPlace A_R A_C D_place w x₀ x₁ := by
        unfold frameNormAtPlace
        simp only [hw, ↓reduceDIte, A_C, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hDw_pos).ne']
      have hXw_nn : 0 ≤ frameNormAtPlace A_R A_C D_place w x₀ x₁ := by
        rw [← mul_nonneg_iff_of_pos_left (Real.sqrt_pos.mpr hDw_pos), ← hX_eq]
        exact (norm_nonneg u₀).trans (le_max_left _ _)
      have hsqrt_le : Real.sqrt (D_place w) ≤ Real.exp M_cr := by
        have h1 : Real.sqrt (D_place w) ≤ Real.sqrt ((Real.exp M_cr) ^ 2) :=
          Real.sqrt_le_sqrt (hD_bds.2.trans (by nlinarith [Real.one_le_exp hM_nn]))
        rwa [Real.sqrt_sq (Real.exp_pos M_cr).le] at h1
      have hform1 :
          ‖σ_place w (φ_G x₀ - θ_def₁ * φ_G x₁)‖ / t₁ ≤
            2 * Real.exp M_cr * frameNormAtPlace A_R A_C D_place w x₀ x₁ := by
        have heq1 : ‖σ_place w (φ_G x₀ - θ_def₁ * φ_G x₁)‖ / t₁ = ‖u₀‖ := by
          have hz :
              u₀ = σ_place w (φ_G x₀ - θ_def₁ * φ_G x₁) / (t₁ : ℂ) := by
            dsimp only [u₀]
            rw [map_sub, map_mul, hσ_comm w x₀, hσ_comm w x₁]
            have ht1c : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₁_pos.ne'
            field_simp [ht1c]; ring
          rw [hz, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₁_pos]
        rw [heq1]
        calc
          ‖u₀‖ ≤ max ‖u₀‖ ‖u₁‖ := le_max_left _ _
          _ = Real.sqrt (D_place w) * frameNormAtPlace A_R A_C D_place w x₀ x₁ := hX_eq
          _ ≤ 2 * Real.exp M_cr * frameNormAtPlace A_R A_C D_place w x₀ x₁ :=
              mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos M_cr]) hXw_nn
      have hform2 :
          ‖σ_place w (φ_G x₀ - θ_def₂ * φ_G x₁)‖ / t₂ ≤
            2 * Real.exp M_cr * frameNormAtPlace A_R A_C D_place w x₀ x₁ := by
        have heq2 : ‖σ_place w (φ_G x₀ - θ_def₂ * φ_G x₁)‖ / t₂ = ‖u₁‖ := by
          have hz :
              u₁ = σ_place w (φ_G x₀ - θ_def₂ * φ_G x₁) / (t₂ : ℂ) := by
            dsimp only [u₁]
            rw [map_sub, map_mul, hσ_comm w x₀, hσ_comm w x₁]
            have ht2c : (t₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₂_pos.ne'
            field_simp [ht2c]; ring
          rw [hz, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₂_pos]
        rw [heq2]
        calc
          ‖u₁‖ ≤ max ‖u₀‖ ‖u₁‖ := le_max_right _ _
          _ = Real.sqrt (D_place w) * frameNormAtPlace A_R A_C D_place w x₀ x₁ := hX_eq
          _ ≤ 2 * Real.exp M_cr * frameNormAtPlace A_R A_C D_place w x₀ x₁ :=
              mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos M_cr]) hXw_nn
      exact hcramer_finish w hθ_def₁ hθ_def₂ hdef12 hXw_nn hform1 hform2 hθ_k
  refine ⟨σ_place, A_R, A_C, D_place, hσ_comm,
    fun w => lt_of_lt_of_le (by positivity) (hD_eval_and_pair w).1.1,
    fun w => (hD_eval_and_pair w).1, hdet_R, hdet_C,
    fun w x₀ x₁ θ hθ => (hD_eval_and_pair w).2 x₀ x₁ θ hθ⟩



set_option maxHeartbeats 600000 in
/-- Helper 1: Isotropic rank-2 Minkowski extraction combined with class-number-free fractional-ideal
balancing, producing `(a_bal₀, a_bal₁) ∈ (𝓞 K)² \ {0}` balanced within `[μ / (3^d √|D_K|), μ)` at ALL
archimedean places while bounding its finite-place gcd excess by `3^d √|D_K|`. -/
private lemma exists_balanced_first_row_of_place_frames
    {K : Type*} [Field K] [NumberField K]
    (A_R : {w : InfinitePlace K // w.IsReal} → Matrix (Fin 2) (Fin 2) ℝ)
    (A_C : {w : InfinitePlace K // w.IsComplex} → Matrix (Fin 2) (Fin 2) ℂ)
    (D_place : InfinitePlace K → ℝ)
    (hD_pos : ∀ w, 0 < D_place w)
    (hdet_R : ∀ w : {w : InfinitePlace K // w.IsReal},
      |A_R w 0 0 * A_R w 1 1 - A_R w 0 1 * A_R w 1 0| = D_place w.1)
    (hdet_C : ∀ w : {w : InfinitePlace K // w.IsComplex},
      ‖A_C w 0 0 * A_C w 1 1 - A_C w 0 1 * A_C w 1 0‖ = D_place w.1) :
    let d : ℕ := Module.finrank ℚ K
    let D_K : ℝ := |(NumberField.discr K : ℝ)|
    let X_w := frameNormAtPlace A_R A_C D_place
    ∃ (a_bal₀ a_bal₁ : 𝓞 K) (μ : ℝ) (S_au : Finset (FinitePlace K)) (m_v : FinitePlace K → ℤ),
      (a_bal₀ ≠ 0 ∨ a_bal₁ ≠ 0) ∧
      0 < μ ∧
      μ ≤ 6 * D_K ∧
      (∀ w : InfinitePlace K,
        μ / ((3 : ℝ) ^ d * Real.sqrt D_K) ≤ X_w w (a_bal₀ : K) (a_bal₁ : K) ∧
          X_w w (a_bal₀ : K) (a_bal₁ : K) < μ) ∧
      (∏ v ∈ S_au, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (m_v v)) ≤
        (3 : ℝ) ^ d * Real.sqrt D_K ∧
      (∀ (c : K),
        c ≠ 0 →
        (∃ b₀ : 𝓞 K, (b₀ : K) = c * (a_bal₀ : K)) →
        (∃ b₁ : 𝓞 K, (b₁ : K) = c * (a_bal₁ : K)) →
        (∀ v ∈ S_au, v c ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (m_v v)) ∧
          (∀ v ∉ S_au, v c ≤ 1)) := by
  intro d D_K X_w
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hDK_ge1 : (1 : ℝ) ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    show (1 : ℝ) ≤ |(NumberField.discr K : ℝ)|
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hDK_pos : 0 < D_K := zero_lt_one.trans_le hDK_ge1
  let R₀ : ℝ := 2 * D_K ^ ((1 : ℝ) / (2 * (d : ℝ)))
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  let r_R : {w : InfinitePlace K // w.IsReal} → Fin 2 → ℝ :=
    fun w _ => R₀ * Real.sqrt (D_place w.1)
  let r_C : {w : InfinitePlace K // w.IsComplex} → Fin 2 → ℝ :=
    fun w _ => R₀ * Real.sqrt (D_place w.1)
  have hdet_R_ne : ∀ w : {w : InfinitePlace K // w.IsReal},
      A_R w 0 0 * A_R w 1 1 - A_R w 0 1 * A_R w 1 0 ≠ 0 := by
    intro w h0
    have h1 := hdet_R w; rw [h0, abs_zero] at h1; exact (hD_pos w.1).ne h1
  have hdet_C_ne : ∀ w : {w : InfinitePlace K // w.IsComplex},
      A_C w 0 0 * A_C w 1 1 - A_C w 0 1 * A_C w 1 0 ≠ 0 := by
    intro w h0
    have h1 := hdet_C w; rw [h0, norm_zero] at h1; exact (hD_pos w.1).ne h1
  have hvol_iso :
      D_K * (4 : ℝ) ^ d <
        (∏ w : {w : InfinitePlace K // w.IsReal},
          (4 * r_R w 0 * r_R w 1 / |A_R w 0 0 * A_R w 1 1 - A_R w 0 1 * A_R w 1 0|)) *
        (∏ w : {w : InfinitePlace K // w.IsComplex},
          (Real.pi ^ 2 * (r_C w 0) ^ 2 * (r_C w 1) ^ 2 /
            ‖A_C w 0 0 * A_C w 1 1 - A_C w 0 1 * A_C w 1 0‖ ^ 2)) := by
    let term_w : InfinitePlace K → ℝ :=
      fun w => (8 : ℝ) ^ w.mult * D_K ^ ((w.mult : ℝ) / (d : ℝ))
    have hper_R :
        ∀ w : {w : InfinitePlace K // w.IsReal},
          term_w w.1 ≤
            4 * r_R w 0 * r_R w 1 / |A_R w 0 0 * A_R w 1 1 - A_R w 0 1 * A_R w 1 0| := by
      intro w
      have hDw : 0 < D_place w.1 := hD_pos w.1
      rw [hdet_R w]
      dsimp only [r_R, term_w]
      rw [w.2.mult_eq_one, pow_one, Nat.cast_one]
      have hsq : Real.sqrt (D_place w.1) * Real.sqrt (D_place w.1) = D_place w.1 :=
        Real.mul_self_sqrt hDw.le
      have hR₀_sq : R₀ ^ 2 = 4 * D_K ^ ((1 : ℝ) / (d : ℝ)) := by
        dsimp only [R₀]
        rw [mul_pow, ← Real.rpow_natCast (D_K ^ _), ← Real.rpow_mul hDK_pos.le]
        norm_num
        ring_nf
      have hrhs :
          4 * (R₀ * Real.sqrt (D_place w.1)) * (R₀ * Real.sqrt (D_place w.1)) / D_place w.1 =
            16 * D_K ^ ((1 : ℝ) / (d : ℝ)) := by
        calc
          4 * (R₀ * Real.sqrt (D_place w.1)) * (R₀ * Real.sqrt (D_place w.1)) / D_place w.1
            = 4 * R₀ ^ 2 * (Real.sqrt (D_place w.1) * Real.sqrt (D_place w.1)) / D_place w.1 := by
              ring
          _ = 4 * R₀ ^ 2 := by rw [hsq, mul_div_cancel_right₀ _ hDw.ne']
          _ = 16 * D_K ^ ((1 : ℝ) / (d : ℝ)) := by rw [hR₀_sq]; ring
      rw [hrhs]
      have hpos_pow : 0 < D_K ^ ((1 : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos hDK_pos _
      linarith
    have hper_C :
        ∀ w : {w : InfinitePlace K // w.IsComplex},
          term_w w.1 ≤
            Real.pi ^ 2 * (r_C w 0) ^ 2 * (r_C w 1) ^ 2 /
              ‖A_C w 0 0 * A_C w 1 1 - A_C w 0 1 * A_C w 1 0‖ ^ 2 := by
      intro w
      have hDw : 0 < D_place w.1 := hD_pos w.1
      rw [hdet_C w]
      dsimp only [r_C, term_w]
      rw [w.2.mult_eq_two]
      have hR₀_4 : R₀ ^ 4 = 16 * D_K ^ (((2 : ℕ) : ℝ) / (d : ℝ)) := by
        dsimp only [R₀]
        rw [mul_pow, ← Real.rpow_natCast (D_K ^ _), ← Real.rpow_mul hDK_pos.le]
        norm_num
        ring_nf
      have hrhs :
          Real.pi ^ 2 * (R₀ * Real.sqrt (D_place w.1)) ^ 2 *
              (R₀ * Real.sqrt (D_place w.1)) ^ 2 / (D_place w.1) ^ 2 =
            Real.pi ^ 2 * 16 * D_K ^ (((2 : ℕ) : ℝ) / (d : ℝ)) := by
        have hsub : (R₀ * Real.sqrt (D_place w.1)) ^ 2 = R₀ ^ 2 * D_place w.1 := by
          rw [mul_pow, Real.sq_sqrt hDw.le]
        rw [hsub]
        calc
          Real.pi ^ 2 * (R₀ ^ 2 * D_place w.1) * (R₀ ^ 2 * D_place w.1) / (D_place w.1) ^ 2
            = Real.pi ^ 2 * R₀ ^ 4 * (D_place w.1) ^ 2 / (D_place w.1) ^ 2 := by ring
          _ = Real.pi ^ 2 * R₀ ^ 4 := mul_div_cancel_right₀ _ (pow_ne_zero 2 hDw.ne')
          _ = Real.pi ^ 2 * 16 * D_K ^ (((2 : ℕ) : ℝ) / (d : ℝ)) := by rw [hR₀_4]; ring
      rw [hrhs]
      have hpi_sq : (9 : ℝ) ≤ Real.pi ^ 2 := by
        have hp3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        nlinarith
      have hpos_pow : 0 < D_K ^ (((2 : ℕ) : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos hDK_pos _
      norm_num
      nlinarith
    have hprod_ge :
        (∏ w : InfinitePlace K, term_w w) ≤
          (∏ w : {w : InfinitePlace K // w.IsReal},
            (4 * r_R w 0 * r_R w 1 / |A_R w 0 0 * A_R w 1 1 - A_R w 0 1 * A_R w 1 0|)) *
          (∏ w : {w : InfinitePlace K // w.IsComplex},
            (Real.pi ^ 2 * (r_C w 0) ^ 2 * (r_C w 1) ^ 2 /
              ‖A_C w 0 0 * A_C w 1 1 - A_C w 0 1 * A_C w 1 0‖ ^ 2)) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (p := fun w : InfinitePlace K => w.IsReal)
        term_w]
      have heq_not :
          (∏ w : {w : InfinitePlace K // ¬ w.IsReal}, term_w w.1) =
            ∏ w : {w : InfinitePlace K // w.IsComplex}, term_w w.1 :=
        Fintype.prod_equiv
          (Equiv.subtypeEquivRight fun _ => InfinitePlace.not_isReal_iff_isComplex)
          _ _ fun _ => rfl
      rw [heq_not]
      exact mul_le_mul
        (Finset.prod_le_prod₀ (fun _ _ => by dsimp only [term_w]; positivity) fun w _ => hper_R w)
        (Finset.prod_le_prod₀ (fun _ _ => by dsimp only [term_w]; positivity) fun w _ => hper_C w)
        (Finset.prod_nonneg fun _ _ => by dsimp only [term_w]; positivity)
        (Finset.prod_nonneg fun w _ =>
          div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by dsimp [r_R]; positivity))
            (by dsimp [r_R]; positivity)) (abs_nonneg _))
    have hprod_eval : (∏ w : InfinitePlace K, term_w w) = D_K * (8 : ℝ) ^ d := by
      dsimp only [term_w]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hsum_m : (∑ w : InfinitePlace K, w.mult) = d := InfinitePlace.sum_mult_eq
      have hprod_DK :
          (∏ w : InfinitePlace K, D_K ^ ((w.mult : ℝ) / (d : ℝ))) = D_K := by
        have hexp :
            ∀ w : InfinitePlace K,
              D_K ^ ((w.mult : ℝ) / (d : ℝ)) =
                Real.exp (Real.log D_K * ((w.mult : ℝ) / (d : ℝ))) :=
          fun _ => Real.rpow_def_of_pos hDK_pos _
        simp_rw [hexp]
        rw [← Real.exp_sum, ← Finset.mul_sum, ← Finset.sum_div]
        have hsum_mr : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (d : ℝ) := by
          exact_mod_cast hsum_m
        rw [hsum_mr, div_self hd_rpos.ne', mul_one, Real.exp_log hDK_pos]
      rw [hsum_m, hprod_DK, mul_comm]
    rw [hprod_eval] at hprod_ge
    have h48 : (4 : ℝ) ^ d < (8 : ℝ) ^ d :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) hd_pos.ne'
    exact (mul_lt_mul_of_pos_left h48 hDK_pos).trans_le hprod_ge
  obtain ⟨a₀, a₁, ha_ne, ha_R, ha_C⟩ :=
    exists_ne_zero_ringOfIntegers_pair_of_adelic_2x2_boxes A_R r_R A_C r_C
      (fun w _ => mul_pos hR₀_pos (Real.sqrt_pos.mpr (hD_pos w.1)))
      (fun w _ => mul_pos hR₀_pos (Real.sqrt_pos.mpr (hD_pos w.1)))
      hdet_R_ne hdet_C_ne hvol_iso
  have haK_ne : (a₀ : K) ≠ 0 ∨ (a₁ : K) ≠ 0 :=
    ha_ne.imp RingOfIntegers.coe_ne_zero_iff.mpr RingOfIntegers.coe_ne_zero_iff.mpr
  have ha_Xw_lt : ∀ w : InfinitePlace K, X_w w (a₀ : K) (a₁ : K) < R₀ := by
    intro w
    dsimp only [X_w, frameNormAtPlace]
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (hD_pos w))]
    by_cases hw : w.IsReal
    · simp only [hw, ↓reduceDIte]
      exact max_lt (ha_R ⟨w, hw⟩).1 (ha_R ⟨w, hw⟩).2
    · simp only [hw, ↓reduceDIte]
      have hwc := InfinitePlace.not_isReal_iff_isComplex.mp hw
      exact max_lt (ha_C ⟨w, hwc⟩).1 (ha_C ⟨w, hwc⟩).2
  have ha_Xw_pos : ∀ w : InfinitePlace K, 0 < X_w w (a₀ : K) (a₁ : K) :=
    fun w => frameNormAtPlace_pos_of_ne_zero A_R A_C D_place hD_pos hdet_R hdet_C w haK_ne
  let S_a : Finset (FinitePlace K) :=
    (if h0 : (a₀ : K) ≠ 0 then sUnitSupport (a₀ : K) h0 else ∅) ∪
      (if h1 : (a₁ : K) ≠ 0 then sUnitSupport (a₁ : K) h1 else ∅)
  let k_v : FinitePlace K → ℤ :=
    fun v =>
      if h0 : (a₀ : K) ≠ 0 then
        if h1 : (a₁ : K) ≠ 0 then min (ordPlace v (a₀ : K)) (ordPlace v (a₁ : K))
        else ordPlace v (a₀ : K)
      else
        if h1 : (a₁ : K) ≠ 0 then ordPlace v (a₁ : K)
        else 0
  have hkv_nonneg : ∀ v : FinitePlace K, 0 ≤ k_v v := by
    intro v
    have h_int : ∀ x : 𝓞 K, (x : K) ≠ 0 → 0 ≤ ordPlace v (x : K) := fun x hx =>
      (finitePlace_le_one_iff_ordPlace_nonneg v hx).mp
        (IsSIntegral.ringOfIntegers_coe ∅ x v (Finset.notMem_empty v))
    dsimp only [k_v]
    split_ifs with h0 h1 h1'
    · exact le_min (h_int a₀ h0) (h_int a₁ h1)
    · exact h_int a₀ h0
    · exact h_int a₁ h1'
    · exact le_rfl
  have hkv_outside : ∀ v : FinitePlace K, v ∉ S_a → k_v v = 0 := by
    intro v hv
    have hv0 : ∀ h0 : (a₀ : K) ≠ 0, ordPlace v (a₀ : K) = 0 := fun h0 => by
      apply ordPlace_eq_zero_of_notMem_sUnitSupport h0
      intro hm; apply hv; dsimp only [S_a]; apply Finset.mem_union_left
      split_ifs; exact hm
    have hv1 : ∀ h1 : (a₁ : K) ≠ 0, ordPlace v (a₁ : K) = 0 := fun h1 => by
      apply ordPlace_eq_zero_of_notMem_sUnitSupport h1
      intro hm; apply hv; dsimp only [S_a]; apply Finset.mem_union_right
      split_ifs; exact hm
    dsimp only [k_v]
    split_ifs with h0 h1 h1'
    · rw [hv0 h0, hv1 h1, min_self]
    · exact hv0 h0
    · exact hv1 h1'
    · rfl
  have hkv_le0 : ∀ v : FinitePlace K, (a₀ : K) ≠ 0 → k_v v ≤ ordPlace v (a₀ : K) := by
    intro v h0
    dsimp only [k_v]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hkv_le1 : ∀ v : FinitePlace K, (a₁ : K) ≠ 0 → k_v v ≤ ordPlace v (a₁ : K) := by
    intro v h1
    dsimp only [k_v]
    split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  let L_norm : ℝ :=
    ∑ v ∈ S_a, ((-k_v v : ℤ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  let S_M : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (X_w w (a₀ : K) (a₁ : K))
  let B_scale : ℝ :=
    Real.log 3 + Real.log D_K / (2 * (d : ℝ)) + (L_norm + S_M) / (d : ℝ)
  obtain ⟨u, hu_ne, hu_in_S, hu_out_S, hu_arch⟩ :=
    exists_minkowski_fractionalIdeal_generator S_a k_v (fun w => X_w w (a₀ : K) (a₁ : K)) ha_Xw_pos
  have hu_ord_all : ∀ v : FinitePlace K, -k_v v ≤ ordPlace v u := by
    intro v
    by_cases hv : v ∈ S_a
    · exact hu_in_S v hv
    · rw [hkv_outside v hv, neg_zero]; exact hu_out_S v hv
  have hua₀_int : ∀ v : FinitePlace K, v (u * (a₀ : K)) ≤ 1 := by
    intro v
    by_cases h0 : (a₀ : K) = 0
    · rw [h0, mul_zero, map_zero]; exact zero_le_one
    · rw [finitePlace_le_one_iff_ordPlace_nonneg v (mul_ne_zero hu_ne h0),
        ordPlace_mul v hu_ne h0]
      linarith [hu_ord_all v, hkv_le0 v h0]
  have hua₁_int : ∀ v : FinitePlace K, v (u * (a₁ : K)) ≤ 1 := by
    intro v
    by_cases h1 : (a₁ : K) = 0
    · rw [h1, mul_zero, map_zero]; exact zero_le_one
    · rw [finitePlace_le_one_iff_ordPlace_nonneg v (mul_ne_zero hu_ne h1),
        ordPlace_mul v hu_ne h1]
      linarith [hu_ord_all v, hkv_le1 v h1]
  obtain ⟨r₀_int, hr₀_int⟩ := exists_ringOfIntegers_of_forall_finitePlace_le_one hua₀_int
  obtain ⟨r₁_int, hr₁_int⟩ := exists_ringOfIntegers_of_forall_finitePlace_le_one hua₁_int
  have ha_bal₀_eq : (r₀_int : K) = u * (a₀ : K) := by
    rw [RingOfIntegers.coe_eq_algebraMap]; exact hr₀_int
  have ha_bal₁_eq : (r₁_int : K) = u * (a₁ : K) := by
    rw [RingOfIntegers.coe_eq_algebraMap]; exact hr₁_int
  have ha_bal_ne : r₀_int ≠ 0 ∨ r₁_int ≠ 0 := by
    rcases haK_ne with h0 | h1
    · left; intro hr; apply mul_ne_zero hu_ne h0; rw [← ha_bal₀_eq, hr]; simp
    · right; intro hr; apply mul_ne_zero hu_ne h1; rw [← ha_bal₁_eq, hr]; simp
  let μ : ℝ := Real.exp B_scale
  have hμ_pos : 0 < μ := Real.exp_pos B_scale
  have ha_bal_Xw_eq : ∀ w : InfinitePlace K,
      X_w w (r₀_int : K) (r₁_int : K) = w u * X_w w (a₀ : K) (a₁ : K) := by
    intro w
    rw [ha_bal₀_eq, ha_bal₁_eq]
    exact frameNormAtPlace_mul_left A_R A_C D_place w u (a₀ : K) (a₁ : K)
  have ha_bal_lt_μ : ∀ w : InfinitePlace K, X_w w (r₀_int : K) (r₁_int : K) < μ := by
    intro w
    rw [ha_bal_Xw_eq w]
    have hlt := hu_arch w
    change w u < Real.exp (B_scale - Real.log (X_w w (a₀ : K) (a₁ : K))) at hlt
    rw [Real.exp_sub, Real.exp_log (ha_Xw_pos w)] at hlt
    exact (lt_div_iff₀ (ha_Xw_pos w)).mp hlt
  have hμ_le : μ ≤ 6 * D_K := by
    have hL_le0 : L_norm ≤ 0 := by
      refine Finset.sum_nonpos fun v _ => ?_
      have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
        Real.log_nonneg (by
          exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
      have hk_neg : ((-k_v v : ℤ) : ℝ) ≤ 0 := by
        exact_mod_cast Int.neg_nonpos_of_nonneg (hkv_nonneg v)
      exact mul_nonpos_of_nonpos_of_nonneg hk_neg hlog_nn
    have hSM_le : S_M ≤ (d : ℝ) * Real.log R₀ := by
      have hper : ∀ w : InfinitePlace K,
          (w.mult : ℝ) * Real.log (X_w w (a₀ : K) (a₁ : K)) ≤
            (w.mult : ℝ) * Real.log R₀ := fun w =>
        mul_le_mul_of_nonneg_left
          (Real.log_le_log (ha_Xw_pos w) (ha_Xw_lt w).le)
          (Nat.cast_nonneg _)
      have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hper w
      rw [← Finset.sum_mul] at hsum
      have hsum_mr : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (d : ℝ) := by
        exact_mod_cast (InfinitePlace.sum_mult_eq (K := K))
      rwa [hsum_mr] at hsum
    have hB_le :
        B_scale ≤ Real.log 3 + Real.log D_K / (2 * (d : ℝ)) + Real.log R₀ := by
      dsimp only [B_scale]
      have hdiv : (L_norm + S_M) / (d : ℝ) ≤ Real.log R₀ := by
        rw [div_le_iff₀ hd_rpos, mul_comm]; linarith
      linarith
    have hexp_rhs :
        Real.exp (Real.log 3 + Real.log D_K / (2 * (d : ℝ)) + Real.log R₀) =
          6 * D_K ^ ((1 : ℝ) / (d : ℝ)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hR₀_pos]
      dsimp only [R₀]
      have hexpD : Real.exp (Real.log D_K / (2 * (d : ℝ))) =
          D_K ^ ((1 : ℝ) / (2 * (d : ℝ))) := by
        rw [Real.rpow_def_of_pos hDK_pos]; ring_nf
      rw [hexpD]
      calc
        3 * D_K ^ ((1 : ℝ) / (2 * (d : ℝ))) * (2 * D_K ^ ((1 : ℝ) / (2 * (d : ℝ))))
          = 6 * (D_K ^ ((1 : ℝ) / (2 * (d : ℝ))) * D_K ^ ((1 : ℝ) / (2 * (d : ℝ)))) := by ring
        _ = 6 * D_K ^ ((1 : ℝ) / (d : ℝ)) := by
            rw [← Real.rpow_add hDK_pos]
            congr 2; field_simp [hd_rpos.ne']; ring
    have hpow_le : D_K ^ ((1 : ℝ) / (d : ℝ)) ≤ D_K := by
      conv_rhs => rw [← Real.rpow_one D_K]
      refine Real.rpow_le_rpow_of_exponent_le hDK_ge1 ?_
      rw [div_le_one hd_rpos]
      exact_mod_cast hd_pos
    calc
      μ ≤ Real.exp (Real.log 3 + Real.log D_K / (2 * (d : ℝ)) + Real.log R₀) :=
          Real.exp_le_exp.mpr hB_le
      _ = 6 * D_K ^ ((1 : ℝ) / (d : ℝ)) := hexp_rhs
      _ ≤ 6 * D_K := by linarith
  let S_au : Finset (FinitePlace K) := S_a ∪ sUnitSupport u hu_ne
  let m_v : FinitePlace K → ℤ := fun v => ordPlace v u + k_v v
  have hmv_nn : ∀ v : FinitePlace K, 0 ≤ m_v v := fun v => by
    dsimp only [m_v]; linarith [hu_ord_all v]
  have hmv_out : ∀ v : FinitePlace K, v ∉ S_au → m_v v = 0 := by
    intro v hv
    have hv_a : v ∉ S_a := fun h => hv (Finset.mem_union_left _ h)
    have hv_u : v ∉ sUnitSupport u hu_ne := fun h => hv (Finset.mem_union_right _ h)
    dsimp only [m_v]
    rw [ordPlace_eq_zero_of_notMem_sUnitSupport hu_ne hv_u, hkv_outside v hv_a, add_zero]
  have hbalance_id :
      (∑ w : InfinitePlace K,
          (w.mult : ℝ) * Real.log (μ / X_w w (r₀_int : K) (r₁_int : K))) +
        (∑ v ∈ S_au,
          (m_v v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
      Real.log ((3 : ℝ) ^ d * Real.sqrt D_K) := by
    have hpf := NumberField.prod_abs_eq_one hu_ne
    have hsupp :
        (fun v : FinitePlace K => v u).mulSupport ⊆ (S_au : Set (FinitePlace K)) := by
      intro v hv
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ ((mem_sUnitSupport_iff hu_ne v).mpr hv))
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hpf
    have hwu_pos : ∀ w : InfinitePlace K, 0 < w u := fun w => InfinitePlace.pos_iff.mpr hu_ne
    have hvu_pos : ∀ v : FinitePlace K, 0 < v u := fun v => FinitePlace.pos_iff.mpr hu_ne
    have hlog_pf := congrArg Real.log hpf
    rw [Real.log_one,
      Real.log_mul (Finset.prod_pos fun w _ => pow_pos (hwu_pos w) _).ne'
        (Finset.prod_pos fun v _ => hvu_pos v).ne',
      Real.log_prod (fun w _ => (pow_pos (hwu_pos w) _).ne'),
      Real.log_prod (fun v _ => (hvu_pos v).ne')] at hlog_pf
    have hinf_pf :
        (∑ w : InfinitePlace K, Real.log (w u ^ w.mult)) =
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w u) :=
      Finset.sum_congr rfl fun w _ => Real.log_pow _ _
    have hfin_pf :
        (∑ v ∈ S_au, Real.log (v u)) =
          -∑ v ∈ S_au,
            (ordPlace v u : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hu_ne, Real.log_zpow]
      push_cast; ring
    rw [hinf_pf, hfin_pf] at hlog_pf
    have hL_ext :
        L_norm =
          -∑ v ∈ S_au, (k_v v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      have hsub :
          (∑ v ∈ S_a, (k_v v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
            ∑ v ∈ S_au, (k_v v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
        Finset.sum_subset Finset.subset_union_left fun v _ hv => by
          rw [hkv_outside v hv, Int.cast_zero, zero_mul]
      dsimp only [L_norm]
      have hneg :
          (∑ v ∈ S_a, ((-k_v v : ℤ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
            -∑ v ∈ S_a, (k_v v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => by push_cast; ring
      rw [hneg, hsub]
    have harch_sum :
        (∑ w : InfinitePlace K,
            (w.mult : ℝ) * Real.log (μ / X_w w (r₀_int : K) (r₁_int : K))) =
          (d : ℝ) * B_scale - S_M - ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w u) := by
      have hper :
          ∀ w : InfinitePlace K,
            (w.mult : ℝ) * Real.log (μ / X_w w (r₀_int : K) (r₁_int : K)) =
              (w.mult : ℝ) * B_scale -
                (w.mult : ℝ) * Real.log (X_w w (a₀ : K) (a₁ : K)) -
                (w.mult : ℝ) * Real.log (w u) := by
        intro w
        have hpos_r : 0 < X_w w (r₀_int : K) (r₁_int : K) := by
          rw [ha_bal_Xw_eq w]; exact mul_pos (hwu_pos w) (ha_Xw_pos w)
        rw [Real.log_div hμ_pos.ne' hpos_r.ne', Real.log_exp B_scale, ha_bal_Xw_eq w,
          Real.log_mul (hwu_pos w).ne' (ha_Xw_pos w).ne']
        ring
      simp_rw [hper]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hsum_mr : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (d : ℝ) := by
        exact_mod_cast (InfinitePlace.sum_mult_eq (K := K))
      rw [hsum_mr]
    have hmv_sum :
        (∑ v ∈ S_au,
            (m_v v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
          (∑ v ∈ S_au,
              (ordPlace v u : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
            (∑ v ∈ S_au,
              (k_v v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by dsimp only [m_v]; push_cast; ring
    have hrhs_log :
        Real.log ((3 : ℝ) ^ d * Real.sqrt D_K) =
          (d : ℝ) * Real.log 3 + Real.log D_K / 2 := by
      rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr hDK_pos).ne', Real.log_pow,
        Real.log_sqrt hDK_pos.le]
    have hB_mul :
        (d : ℝ) * B_scale = (d : ℝ) * Real.log 3 + Real.log D_K / 2 + L_norm + S_M := by
      dsimp only [B_scale]; field_simp [hd_rpos.ne']; ring
    rw [harch_sum, hmv_sum, hrhs_log]
    linarith [hlog_pf, hL_ext, hB_mul]
  have harch_term_nn :
      ∀ w : InfinitePlace K,
        0 ≤ (w.mult : ℝ) * Real.log (μ / X_w w (r₀_int : K) (r₁_int : K)) := by
    intro w
    have hpos_r : 0 < X_w w (r₀_int : K) (r₁_int : K) := by
      rw [ha_bal_Xw_eq w]; exact mul_pos (InfinitePlace.pos_iff.mpr hu_ne) (ha_Xw_pos w)
    exact mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg ((one_le_div hpos_r).mpr (ha_bal_lt_μ w).le))
  have hfin_term_nn :
      ∀ v : FinitePlace K,
        0 ≤ (m_v v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    intro v
    exact mul_nonneg (by exact_mod_cast hmv_nn v)
      (Real.log_nonneg (by
        exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le))
  have ha_bal_ge_μ :
      ∀ w : InfinitePlace K,
        μ / ((3 : ℝ) ^ d * Real.sqrt D_K) ≤ X_w w (r₀_int : K) (r₁_int : K) := by
    intro w
    have hpos_r : 0 < X_w w (r₀_int : K) (r₁_int : K) := by
      rw [ha_bal_Xw_eq w]; exact mul_pos (InfinitePlace.pos_iff.mpr hu_ne) (ha_Xw_pos w)
    have h1_le_ratio : 1 ≤ μ / X_w w (r₀_int : K) (r₁_int : K) :=
      (one_le_div hpos_r).mpr (ha_bal_lt_μ w).le
    have hlog_le :
        Real.log (μ / X_w w (r₀_int : K) (r₁_int : K)) ≤
          Real.log ((3 : ℝ) ^ d * Real.sqrt D_K) := by
      calc
        Real.log (μ / X_w w (r₀_int : K) (r₁_int : K))
          = 1 * Real.log (μ / X_w w (r₀_int : K) (r₁_int : K)) := (one_mul _).symm
        _ ≤ (w.mult : ℝ) * Real.log (μ / X_w w (r₀_int : K) (r₁_int : K)) :=
            mul_le_mul_of_nonneg_right InfinitePlace.one_le_mult (Real.log_nonneg h1_le_ratio)
        _ ≤ ∑ w' : InfinitePlace K,
              (w'.mult : ℝ) * Real.log (μ / X_w w' (r₀_int : K) (r₁_int : K)) :=
            Finset.single_le_sum
              (f := fun w' : InfinitePlace K =>
                (w'.mult : ℝ) * Real.log (μ / X_w w' (r₀_int : K) (r₁_int : K)))
              (fun w' _ => harch_term_nn w') (Finset.mem_univ w)
        _ ≤ Real.log ((3 : ℝ) ^ d * Real.sqrt D_K) := by
            linarith [hbalance_id, Finset.sum_nonneg fun v (_ : v ∈ S_au) => hfin_term_nn v]
    have hratio_le :
        μ / X_w w (r₀_int : K) (r₁_int : K) ≤ (3 : ℝ) ^ d * Real.sqrt D_K := by
      rw [← Real.exp_log (div_pos hμ_pos hpos_r),
        ← Real.exp_log (by positivity : 0 < (3 : ℝ) ^ d * Real.sqrt D_K)]
      exact Real.exp_le_exp.mpr hlog_le
    rw [div_le_iff₀ (by positivity)]
    exact (div_le_iff₀' hpos_r).mp hratio_le
  have hprod_mv_le :
      (∏ v ∈ S_au, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (m_v v)) ≤
        (3 : ℝ) ^ d * Real.sqrt D_K := by
    have hlog_prod :
        Real.log (∏ v ∈ S_au, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (m_v v)) ≤
          Real.log ((3 : ℝ) ^ d * Real.sqrt D_K) := by
      rw [Real.log_prod fun v _ =>
        zpow_ne_zero _ (by
          exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).pos.ne')]
      have hrw :
          (∑ v ∈ S_au, Real.log ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (m_v v))) =
            ∑ v ∈ S_au, (m_v v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
        Finset.sum_congr rfl fun v _ => Real.log_zpow _ _
      rw [hrw]
      linarith [hbalance_id, Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => harch_term_nn w]
    have hprod_pos :
        0 < ∏ v ∈ S_au, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (m_v v) :=
      Finset.prod_pos fun v _ =>
        zpow_pos (by
          exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).pos) _
    rw [← Real.exp_log hprod_pos,
      ← Real.exp_log (by positivity : 0 < (3 : ℝ) ^ d * Real.sqrt D_K)]
    exact Real.exp_le_exp.mpr hlog_prod
  have hcollinear_val :
      ∀ (c : K),
        c ≠ 0 →
        (∃ b₀ : 𝓞 K, (b₀ : K) = c * (r₀_int : K)) →
        (∃ b₁ : 𝓞 K, (b₁ : K) = c * (r₁_int : K)) →
        (∀ v ∈ S_au, v c ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (m_v v)) ∧
          (∀ v ∉ S_au, v c ≤ 1) := by
    intro c hc_ne ⟨b₀, hb₀⟩ ⟨b₁, hb₁⟩
    have hord_c_ge : ∀ v : FinitePlace K, -m_v v ≤ ordPlace v c := by
      intro v
      have h_at_coord :
          ∀ {a_i r_i b_i : 𝓞 K},
            (a_i : K) ≠ 0 →
            (r_i : K) = u * (a_i : K) →
            (b_i : K) = c * (r_i : K) →
            -(ordPlace v u + ordPlace v (a_i : K)) ≤ ordPlace v c := by
        intro a_i r_i b_i hai hri hbi
        have hri_ne : (r_i : K) ≠ 0 := hri ▸ mul_ne_zero hu_ne hai
        have hbi_ne : (b_i : K) ≠ 0 := hbi ▸ mul_ne_zero hc_ne hri_ne
        have hb_nn : 0 ≤ ordPlace v (b_i : K) :=
          (finitePlace_le_one_iff_ordPlace_nonneg v hbi_ne).mp
            (IsSIntegral.ringOfIntegers_coe ∅ b_i v (Finset.notMem_empty v))
        have hord_b : ordPlace v (b_i : K) =
            ordPlace v c + (ordPlace v u + ordPlace v (a_i : K)) := by
          rw [hbi, ordPlace_mul v hc_ne hri_ne, hri, ordPlace_mul v hu_ne hai]
        linarith
      dsimp only [m_v, k_v]
      split_ifs with h0 h1 h1'
      · have hc0 := h_at_coord h0 ha_bal₀_eq hb₀
        have hc1 := h_at_coord h1 ha_bal₁_eq hb₁
        rcases le_total (ordPlace v (a₀ : K)) (ordPlace v (a₁ : K)) with hle | hle
        · rw [min_eq_left hle]; exact hc0
        · rw [min_eq_right hle]; exact hc1
      · exact h_at_coord h0 ha_bal₀_eq hb₀
      · exact h_at_coord h1' ha_bal₁_eq hb₁
      · exact (haK_ne.elim h0 h1').elim
    refine ⟨fun v _ => ?_, fun v hv => ?_⟩
    · rw [finitePlace_eq_absNorm_zpow_neg_ordPlace v hc_ne]
      exact zpow_le_zpow_right₀
        (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
        (by linarith [hord_c_ge v])
    · rw [finitePlace_le_one_iff_ordPlace_nonneg v hc_ne]
      have hm0 := hmv_out v hv
      linarith [hord_c_ge v]
  have ha_bal_bds_all :
      ∀ w : InfinitePlace K,
        μ / ((3 : ℝ) ^ d * Real.sqrt D_K) ≤ X_w w (r₀_int : K) (r₁_int : K) ∧
          X_w w (r₀_int : K) (r₁_int : K) < μ :=
    fun w => ⟨ha_bal_ge_μ w, ha_bal_lt_μ w⟩
  generalize (μ : ℝ) = μ_out at hμ_pos hμ_le ha_bal_bds_all
  generalize (S_au : Finset (FinitePlace K)) = S_out at hprod_mv_le hcollinear_val
  generalize (m_v : FinitePlace K → ℤ) = mv_out at hprod_mv_le hcollinear_val
  exact ⟨r₀_int, r₁_int, μ_out, S_out, mv_out, ha_bal_ne, hμ_pos, hμ_le,
    ha_bal_bds_all, hprod_mv_le, hcollinear_val⟩

set_option maxHeartbeats 600000 in
/-- Helper 2: Full rank-2 geometry-of-numbers `SL₂(𝓞 K)` extraction on adelic `2 × 2` frames
`(A_R, A_C, D_place)`, combining simultaneous anisotropic squeeze (eliminating `μ` from the
determinant norm) with coprime unimodular lifting and two adelic Voronoi Gram–Schmidt steps. -/
private lemma exists_sl2_of_place_frames
    {K : Type*} [Field K] [NumberField K]
    (A_R : {w : InfinitePlace K // w.IsReal} → Matrix (Fin 2) (Fin 2) ℝ)
    (A_C : {w : InfinitePlace K // w.IsComplex} → Matrix (Fin 2) (Fin 2) ℂ)
    (D_place : InfinitePlace K → ℝ)
    (hD_pos : ∀ w, 0 < D_place w)
    (hdet_R : ∀ w : {w : InfinitePlace K // w.IsReal},
      |A_R w 0 0 * A_R w 1 1 - A_R w 0 1 * A_R w 1 0| = D_place w.1)
    (hdet_C : ∀ w : {w : InfinitePlace K // w.IsComplex},
      ‖A_C w 0 0 * A_C w 1 1 - A_C w 0 1 * A_C w 1 0‖ = D_place w.1) :
    let d : ℕ := Module.finrank ℚ K
    let D_K : ℝ := |(NumberField.discr K : ℝ)|
    let X_w := frameNormAtPlace A_R A_C D_place
    ∃ (μ K_lat : ℝ) (a_bal₀ a_bal₁ b₀ b₁ : 𝓞 K)
      (φ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)),
      0 < μ ∧
      1 ≤ K_lat ∧
      Real.log K_lat ≤
        (12 * ((d + 1 : ℕ) : ℝ) ^ 3) *
          (Real.log ((16 * (d + 1) : ℕ) : ℝ) + Real.log D_K + 1) ∧
      (a_bal₀ ≠ 0 ∨ a_bal₁ ≠ 0) ∧
      a_bal₀ * b₁ - a_bal₁ * b₀ ≠ 0 ∧
      (∀ w : InfinitePlace K, X_w w (a_bal₀ : K) (a_bal₁ : K) ≤ μ) ∧
      (∀ w : InfinitePlace K, X_w w (b₀ : K) (b₁ : K) ≤ K_lat * max 1 (μ⁻¹)) ∧
      (∀ w : InfinitePlace K,
        X_w w ((φ.1 0 0 : 𝓞 K) : K) ((φ.1 0 1 : 𝓞 K) : K) ≤ K_lat * max 1 (μ⁻¹)) ∧
      (∀ w : InfinitePlace K,
        X_w w ((φ.1 1 0 : 𝓞 K) : K) ((φ.1 1 1 : 𝓞 K) : K) ≤ K_lat * max 1 (μ⁻¹)) := by
  intro d D_K X_w
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hDK_ge1 : (1 : ℝ) ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    show (1 : ℝ) ≤ |(NumberField.discr K : ℝ)|
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hDK_pos : 0 < D_K := zero_lt_one.trans_le hDK_ge1
  obtain ⟨a_bal₀, a_bal₁, μ, S_au, m_v, ha_bal_ne, hμ_pos, hμ_le, ha_bal_bds, hprod_mv_le, hcollinear_val⟩ :=
    exists_balanced_first_row_of_place_frames A_R A_C D_place hD_pos hdet_R hdet_C
  have ha_balK_ne : (a_bal₀ : K) ≠ 0 ∨ (a_bal₁ : K) ≠ 0 :=
    ha_bal_ne.imp RingOfIntegers.coe_ne_zero_iff.mpr RingOfIntegers.coe_ne_zero_iff.mpr
  let R₀ : ℝ := 2 * D_K ^ ((1 : ℝ) / (2 * (d : ℝ)))
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  let C_sq : ℝ := 2 * (9 : ℝ) ^ d * D_K
  have hC_sq_pos : 0 < C_sq := by dsimp only [C_sq]; positivity
  let A'_R : {w : InfinitePlace K // w.IsReal} → Matrix (Fin 2) (Fin 2) ℝ :=
    fun w =>
      let emb := InfinitePlace.embedding_of_isReal w.2
      let M := A_R w
      let u₀ := M 0 0 * emb (a_bal₀ : K) + M 0 1 * emb (a_bal₁ : K)
      let u₁ := M 1 0 * emb (a_bal₀ : K) + M 1 1 * emb (a_bal₁ : K)
      if |u₁| ≤ |u₀| then !![1, 0; -u₁ / u₀, 1] * M
      else !![0, 1; 1, -u₀ / u₁] * M
  let A'_C : {w : InfinitePlace K // w.IsComplex} → Matrix (Fin 2) (Fin 2) ℂ :=
    fun w =>
      let emb := w.1.embedding
      let M := A_C w
      let u₀ := M 0 0 * emb (a_bal₀ : K) + M 0 1 * emb (a_bal₁ : K)
      let u₁ := M 1 0 * emb (a_bal₀ : K) + M 1 1 * emb (a_bal₁ : K)
      if ‖u₁‖ ≤ ‖u₀‖ then !![1, 0; -u₁ / u₀, 1] * M
      else !![0, 1; 1, -u₀ / u₁] * M
  let r'_R : {w : InfinitePlace K // w.IsReal} → Fin 2 → ℝ :=
    fun w i =>
      if i = 0 then (μ / C_sq) * Real.sqrt (D_place w.1)
      else (R₀ ^ 2 * C_sq / μ) * Real.sqrt (D_place w.1)
  let r'_C : {w : InfinitePlace K // w.IsComplex} → Fin 2 → ℝ :=
    fun w i =>
      if i = 0 then (μ / C_sq) * Real.sqrt (D_place w.1)
      else (R₀ ^ 2 * C_sq / μ) * Real.sqrt (D_place w.1)
  have hdet_A'_R :
      ∀ w : {w : InfinitePlace K // w.IsReal},
        |A'_R w 0 0 * A'_R w 1 1 - A'_R w 0 1 * A'_R w 1 0| = D_place w.1 := by
    have hd1 : ∀ s : ℝ, (!![(1 : ℝ), 0; s, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
      fun s => by rw [Matrix.det_fin_two]; simp
    have hd2 : ∀ s : ℝ, (!![(0 : ℝ), 1; 1, s] : Matrix (Fin 2) (Fin 2) ℝ).det = -1 :=
      fun s => by rw [Matrix.det_fin_two]; simp
    intro w
    rw [← Matrix.det_fin_two (A'_R w)]
    dsimp only [A'_R]
    split_ifs
    · rw [Matrix.det_mul, hd1, one_mul, Matrix.det_fin_two, hdet_R w]
    · rw [Matrix.det_mul, hd2, neg_one_mul, abs_neg, Matrix.det_fin_two, hdet_R w]
  have hdet_A'_C :
      ∀ w : {w : InfinitePlace K // w.IsComplex},
        ‖A'_C w 0 0 * A'_C w 1 1 - A'_C w 0 1 * A'_C w 1 0‖ = D_place w.1 := by
    have hd1 : ∀ s : ℂ, (!![(1 : ℂ), 0; s, 1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
      fun s => by rw [Matrix.det_fin_two]; simp
    have hd2 : ∀ s : ℂ, (!![(0 : ℂ), 1; 1, s] : Matrix (Fin 2) (Fin 2) ℂ).det = -1 :=
      fun s => by rw [Matrix.det_fin_two]; simp
    intro w
    rw [← Matrix.det_fin_two (A'_C w)]
    dsimp only [A'_C]
    split_ifs
    · rw [Matrix.det_mul, hd1, one_mul, Matrix.det_fin_two, hdet_C w]
    · rw [Matrix.det_mul, hd2, neg_one_mul, norm_neg, Matrix.det_fin_two, hdet_C w]
  have hdet_A'_R_ne : ∀ w : {w : InfinitePlace K // w.IsReal},
      A'_R w 0 0 * A'_R w 1 1 - A'_R w 0 1 * A'_R w 1 0 ≠ 0 := by
    intro w h0; have h1 := hdet_A'_R w; rw [h0, abs_zero] at h1; exact (hD_pos w.1).ne h1
  have hdet_A'_C_ne : ∀ w : {w : InfinitePlace K // w.IsComplex},
      A'_C w 0 0 * A'_C w 1 1 - A'_C w 0 1 * A'_C w 1 0 ≠ 0 := by
    intro w h0; have h1 := hdet_A'_C w; rw [h0, norm_zero] at h1; exact (hD_pos w.1).ne h1
  have hr'_R_pos : ∀ w i, 0 < r'_R w i := by
    intro w i; dsimp only [r'_R]
    split_ifs
    · exact mul_pos (div_pos hμ_pos hC_sq_pos) (Real.sqrt_pos.mpr (hD_pos w.1))
    · exact mul_pos (div_pos (mul_pos (pow_pos hR₀_pos 2) hC_sq_pos) hμ_pos)
        (Real.sqrt_pos.mpr (hD_pos w.1))
  have hr'_C_pos : ∀ w i, 0 < r'_C w i := by
    intro w i; dsimp only [r'_C]
    split_ifs
    · exact mul_pos (div_pos hμ_pos hC_sq_pos) (Real.sqrt_pos.mpr (hD_pos w.1))
    · exact mul_pos (div_pos (mul_pos (pow_pos hR₀_pos 2) hC_sq_pos) hμ_pos)
        (Real.sqrt_pos.mpr (hD_pos w.1))
  have hvol_aniso :
      D_K * (4 : ℝ) ^ d <
        (∏ w : {w : InfinitePlace K // w.IsReal},
          (4 * r'_R w 0 * r'_R w 1 / |A'_R w 0 0 * A'_R w 1 1 - A'_R w 0 1 * A'_R w 1 0|)) *
        (∏ w : {w : InfinitePlace K // w.IsComplex},
          (Real.pi ^ 2 * (r'_C w 0) ^ 2 * (r'_C w 1) ^ 2 /
            ‖A'_C w 0 0 * A'_C w 1 1 - A'_C w 0 1 * A'_C w 1 0‖ ^ 2)) := by
    let term_w : InfinitePlace K → ℝ :=
      fun w => (8 : ℝ) ^ w.mult * D_K ^ ((w.mult : ℝ) / (d : ℝ))
    have hper_R :
        ∀ w : {w : InfinitePlace K // w.IsReal},
          term_w w.1 ≤
            4 * r'_R w 0 * r'_R w 1 /
              |A'_R w 0 0 * A'_R w 1 1 - A'_R w 0 1 * A'_R w 1 0| := by
      intro w
      have hDw : 0 < D_place w.1 := hD_pos w.1
      rw [hdet_A'_R w]
      dsimp only [r'_R, term_w]
      simp only [↓reduceIte, show ¬ ((1 : Fin 2) = 0) by decide]
      rw [w.2.mult_eq_one, pow_one, Nat.cast_one]
      have hsq : Real.sqrt (D_place w.1) * Real.sqrt (D_place w.1) = D_place w.1 :=
        Real.mul_self_sqrt hDw.le
      have hR₀_sq : R₀ ^ 2 = 4 * D_K ^ ((1 : ℝ) / (d : ℝ)) := by
        dsimp only [R₀]
        rw [mul_pow, ← Real.rpow_natCast (D_K ^ _), ← Real.rpow_mul hDK_pos.le]
        norm_num; ring_nf
      have hrhs :
          4 * (μ / C_sq * Real.sqrt (D_place w.1)) *
              (R₀ ^ 2 * C_sq / μ * Real.sqrt (D_place w.1)) / D_place w.1 =
            16 * D_K ^ ((1 : ℝ) / (d : ℝ)) := by
        have h1 :
            4 * (μ / C_sq * Real.sqrt (D_place w.1)) *
                (R₀ ^ 2 * C_sq / μ * Real.sqrt (D_place w.1)) =
              4 * R₀ ^ 2 * (Real.sqrt (D_place w.1) * Real.sqrt (D_place w.1)) := by
          field_simp [hμ_pos.ne', hC_sq_pos.ne']
        rw [h1, hsq, mul_div_cancel_right₀ _ hDw.ne', hR₀_sq]; ring
      rw [hrhs]
      have hpos_pow : 0 < D_K ^ ((1 : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos hDK_pos _
      linarith
    have hper_C :
        ∀ w : {w : InfinitePlace K // w.IsComplex},
          term_w w.1 ≤
            Real.pi ^ 2 * (r'_C w 0) ^ 2 * (r'_C w 1) ^ 2 /
              ‖A'_C w 0 0 * A'_C w 1 1 - A'_C w 0 1 * A'_C w 1 0‖ ^ 2 := by
      intro w
      have hDw : 0 < D_place w.1 := hD_pos w.1
      rw [hdet_A'_C w]
      dsimp only [r'_C, term_w]
      simp only [↓reduceIte, show ¬ ((1 : Fin 2) = 0) by decide]
      rw [w.2.mult_eq_two]
      have hR₀_4 : R₀ ^ 4 = 16 * D_K ^ (((2 : ℕ) : ℝ) / (d : ℝ)) := by
        dsimp only [R₀]
        rw [mul_pow, ← Real.rpow_natCast (D_K ^ _), ← Real.rpow_mul hDK_pos.le]
        norm_num; ring_nf
      have hrhs :
          Real.pi ^ 2 * (μ / C_sq * Real.sqrt (D_place w.1)) ^ 2 *
              (R₀ ^ 2 * C_sq / μ * Real.sqrt (D_place w.1)) ^ 2 / (D_place w.1) ^ 2 =
            Real.pi ^ 2 * 16 * D_K ^ (((2 : ℕ) : ℝ) / (d : ℝ)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hDw.le]
        have h1 :
            Real.pi ^ 2 * ((μ / C_sq) ^ 2 * D_place w.1) *
                ((R₀ ^ 2 * C_sq / μ) ^ 2 * D_place w.1) =
              Real.pi ^ 2 * R₀ ^ 4 * (D_place w.1) ^ 2 := by
          field_simp [hμ_pos.ne', hC_sq_pos.ne']
        rw [h1, mul_div_cancel_right₀ _ (pow_ne_zero 2 hDw.ne'), hR₀_4]; ring
      rw [hrhs]
      have hpi_sq : (9 : ℝ) ≤ Real.pi ^ 2 := by
        have hp3 : (3 : ℝ) < Real.pi := Real.pi_gt_three; nlinarith
      have hpos_pow : 0 < D_K ^ (((2 : ℕ) : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos hDK_pos _
      norm_num; nlinarith
    have hprod_ge :
        (∏ w : InfinitePlace K, term_w w) ≤
          (∏ w : {w : InfinitePlace K // w.IsReal},
            (4 * r'_R w 0 * r'_R w 1 / |A'_R w 0 0 * A'_R w 1 1 - A'_R w 0 1 * A'_R w 1 0|)) *
          (∏ w : {w : InfinitePlace K // w.IsComplex},
            (Real.pi ^ 2 * (r'_C w 0) ^ 2 * (r'_C w 1) ^ 2 /
              ‖A'_C w 0 0 * A'_C w 1 1 - A'_C w 0 1 * A'_C w 1 0‖ ^ 2)) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (p := fun w : InfinitePlace K => w.IsReal)
        term_w]
      have heq_not :
          (∏ w : {w : InfinitePlace K // ¬ w.IsReal}, term_w w.1) =
            ∏ w : {w : InfinitePlace K // w.IsComplex}, term_w w.1 :=
        Fintype.prod_equiv
          (Equiv.subtypeEquivRight fun _ => InfinitePlace.not_isReal_iff_isComplex)
          _ _ fun _ => rfl
      rw [heq_not]
      exact mul_le_mul
        (Finset.prod_le_prod₀ (fun _ _ => by dsimp only [term_w]; positivity) fun w _ => hper_R w)
        (Finset.prod_le_prod₀ (fun _ _ => by dsimp only [term_w]; positivity) fun w _ => hper_C w)
        (Finset.prod_nonneg fun _ _ => by dsimp only [term_w]; positivity)
        (Finset.prod_nonneg fun w _ =>
          div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hr'_R_pos w 0).le) (hr'_R_pos w 1).le)
            (abs_nonneg _))
    have hprod_eval : (∏ w : InfinitePlace K, term_w w) = D_K * (8 : ℝ) ^ d := by
      dsimp only [term_w]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hsum_m : (∑ w : InfinitePlace K, w.mult) = d := InfinitePlace.sum_mult_eq
      have hprod_DK :
          (∏ w : InfinitePlace K, D_K ^ ((w.mult : ℝ) / (d : ℝ))) = D_K := by
        have hexp :
            ∀ w : InfinitePlace K,
              D_K ^ ((w.mult : ℝ) / (d : ℝ)) =
                Real.exp (Real.log D_K * ((w.mult : ℝ) / (d : ℝ))) :=
          fun _ => Real.rpow_def_of_pos hDK_pos _
        simp_rw [hexp]
        rw [← Real.exp_sum, ← Finset.mul_sum, ← Finset.sum_div]
        have hsum_mr : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (d : ℝ) := by
          exact_mod_cast hsum_m
        rw [hsum_mr, div_self hd_rpos.ne', mul_one, Real.exp_log hDK_pos]
      rw [hsum_m, hprod_DK, mul_comm]
    rw [hprod_eval] at hprod_ge
    have h48 : (4 : ℝ) ^ d < (8 : ℝ) ^ d :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) hd_pos.ne'
    exact (mul_lt_mul_of_pos_left h48 hDK_pos).trans_le hprod_ge
  obtain ⟨b₀', b₁', hb'_ne, hb'_R, hb'_C⟩ :=
    exists_ne_zero_ringOfIntegers_pair_of_adelic_2x2_boxes A'_R r'_R A'_C r'_C
      hr'_R_pos hr'_C_pos hdet_A'_R_ne hdet_A'_C_ne hvol_aniso
  have hshear_eval :
      ∀ {𝔽 : Type} [NormedField 𝔽] (M : Matrix (Fin 2) (Fin 2) 𝔽) (x₀ x₁ y₀ y₁ : 𝔽),
        let u₀ := M 0 0 * x₀ + M 0 1 * x₁
        let u₁ := M 1 0 * x₀ + M 1 1 * x₁
        let M' :=
          if ‖u₁‖ ≤ ‖u₀‖ then !![1, 0; -u₁ / u₀, 1] * M
          else !![0, 1; 1, -u₀ / u₁] * M
        0 < max ‖u₀‖ ‖u₁‖ →
        (∀ c : 𝔽, y₀ = c * x₀ → y₁ = c * x₁ →
          ‖M' 0 0 * y₀ + M' 0 1 * y₁‖ = ‖c‖ * max ‖u₀‖ ‖u₁‖) ∧
        max ‖u₀‖ ‖u₁‖ * ‖M' 1 0 * y₀ + M' 1 1 * y₁‖ =
          ‖M 0 0 * M 1 1 - M 0 1 * M 1 0‖ * ‖x₀ * y₁ - x₁ * y₀‖ := by
    intro 𝔽 _ M x₀ x₁ y₀ y₁ u₀ u₁ M' hmax_pos
    by_cases hcmp : ‖u₁‖ ≤ ‖u₀‖
    · have hmax_eq : max ‖u₀‖ ‖u₁‖ = ‖u₀‖ := max_eq_left hcmp
      rw [hmax_eq] at hmax_pos ⊢
      have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp hmax_pos.ne'
      have hM' : M' = !![1, 0; -u₁ / u₀, 1] * M := by
        dsimp only [M']; exact ite_eq_left_iff.mpr fun h => (h hcmp).elim
      refine ⟨fun c hy₀ hy₁ => ?_, ?_⟩
      · rw [hM', hy₀, hy₁]
        have hid :
            (!![1, 0; -u₁ / u₀, 1] * M) 0 0 * (c * x₀) +
              (!![1, 0; -u₁ / u₀, 1] * M) 0 1 * (c * x₁) = c * u₀ := by
          dsimp only [u₀]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
        rw [hid, norm_mul]
      · rw [hM']
        have hid :
            u₀ * ((!![1, 0; -u₁ / u₀, 1] * M) 1 0 * y₀ +
              (!![1, 0; -u₁ / u₀, 1] * M) 1 1 * y₁) =
            (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (x₀ * y₁ - x₁ * y₀) := by
          have hstep :
              u₀ * ((!![1, 0; -u₁ / u₀, 1] * M) 1 0 * y₀ +
                (!![1, 0; -u₁ / u₀, 1] * M) 1 1 * y₁) =
              -u₁ * (M 0 0 * y₀ + M 0 1 * y₁) + u₀ * (M 1 0 * y₀ + M 1 1 * y₁) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            field_simp [hu₀_ne]
            ring
          rw [hstep]
          dsimp only [u₀, u₁]
          ring
        rw [← norm_mul, hid, norm_mul]
    · push Not at hcmp
      have hmax_eq : max ‖u₀‖ ‖u₁‖ = ‖u₁‖ := max_eq_right hcmp.le
      rw [hmax_eq] at hmax_pos ⊢
      have hu₁_ne : u₁ ≠ 0 := norm_ne_zero_iff.mp hmax_pos.ne'
      have hM' : M' = !![0, 1; 1, -u₀ / u₁] * M := by
        dsimp only [M']; exact ite_eq_right_iff.mpr fun h => (not_le_of_gt hcmp h).elim
      refine ⟨fun c hy₀ hy₁ => ?_, ?_⟩
      · rw [hM', hy₀, hy₁]
        have hid :
            (!![0, 1; 1, -u₀ / u₁] * M) 0 0 * (c * x₀) +
              (!![0, 1; 1, -u₀ / u₁] * M) 0 1 * (c * x₁) = c * u₁ := by
          dsimp only [u₁]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
        rw [hid, norm_mul]
      · rw [hM']
        have hid :
            u₁ * ((!![0, 1; 1, -u₀ / u₁] * M) 1 0 * y₀ +
              (!![0, 1; 1, -u₀ / u₁] * M) 1 1 * y₁) =
            -((M 0 0 * M 1 1 - M 0 1 * M 1 0) * (x₀ * y₁ - x₁ * y₀)) := by
          have hstep :
              u₁ * ((!![0, 1; 1, -u₀ / u₁] * M) 1 0 * y₀ +
                (!![0, 1; 1, -u₀ / u₁] * M) 1 1 * y₁) =
              u₁ * (M 0 0 * y₀ + M 0 1 * y₁) - u₀ * (M 1 0 * y₀ + M 1 1 * y₁) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            field_simp [hu₁_ne]
            ring
          rw [hstep]
          dsimp only [u₀, u₁]
          ring
        rw [← norm_mul, hid, norm_neg, norm_mul]
  let δ₁ : 𝓞 K := a_bal₀ * b₁' - a_bal₁ * b₀'
  have hδ₁_ne : δ₁ ≠ 0 := by
    intro hδ₁0
    have hdetK : (a_bal₀ : K) * (b₁' : K) - (a_bal₁ : K) * (b₀' : K) = 0 := by
      have h := congrArg (algebraMap (𝓞 K) K) hδ₁0
      simp only [δ₁, map_sub, map_mul, map_zero, ← RingOfIntegers.coe_eq_algebraMap] at h
      exact h
    obtain ⟨c, hc_ne, hc0, hc1⟩ :
        ∃ c : K, c ≠ 0 ∧ (b₀' : K) = c * (a_bal₀ : K) ∧ (b₁' : K) = c * (a_bal₁ : K) := by
      rcases ha_balK_ne with h0 | h1
      · refine ⟨(b₀' : K) / (a_bal₀ : K), ?_, (div_mul_cancel₀ _ h0).symm, ?_⟩
        · intro hc0
          have hb0 : (b₀' : K) = 0 := (div_eq_zero_iff.mp hc0).resolve_right h0
          have hb1 : (b₁' : K) = 0 := by
            apply mul_left_cancel₀ h0; rw [mul_zero]; linear_combination hdetK + (a_bal₁ : K) * hb0
          rcases hb'_ne with hne0 | hne1
          · exact hne0 (Subtype.ext hb0)
          · exact hne1 (Subtype.ext hb1)
        · apply mul_left_cancel₀ h0
          calc
            (a_bal₀ : K) * (b₁' : K) = (a_bal₁ : K) * (b₀' : K) := sub_eq_zero.mp hdetK
            _ = (a_bal₀ : K) * ((b₀' : K) / (a_bal₀ : K) * (a_bal₁ : K)) := by field_simp [h0]
      · refine ⟨(b₁' : K) / (a_bal₁ : K), ?_, ?_, (div_mul_cancel₀ _ h1).symm⟩
        · intro hc0
          have hb1 : (b₁' : K) = 0 := (div_eq_zero_iff.mp hc0).resolve_right h1
          have hb0 : (b₀' : K) = 0 := by
            apply mul_left_cancel₀ h1; rw [mul_zero]; linear_combination -hdetK + (a_bal₀ : K) * hb1
          rcases hb'_ne with hne0 | hne1
          · exact hne0 (Subtype.ext hb0)
          · exact hne1 (Subtype.ext hb1)
        · apply mul_left_cancel₀ h1
          calc
            (a_bal₁ : K) * (b₀' : K) = (a_bal₀ : K) * (b₁' : K) := (sub_eq_zero.mp hdetK).symm
            _ = (a_bal₁ : K) * ((b₁' : K) / (a_bal₁ : K) * (a_bal₀ : K)) := by field_simp [h1]
    have hwc_lt : ∀ w : InfinitePlace K, w c < 1 / (2 * (3 : ℝ) ^ d * Real.sqrt D_K) := by
      intro w
      have hXw_pos : 0 < X_w w (a_bal₀ : K) (a_bal₁ : K) :=
        frameNormAtPlace_pos_of_ne_zero A_R A_C D_place hD_pos hdet_R hdet_C w ha_balK_ne
      have hDw_pos : 0 < D_place w := hD_pos w
      have hwc_Xw : w c * X_w w (a_bal₀ : K) (a_bal₁ : K) < μ / C_sq := by
        by_cases hw : w.IsReal
        · let emb := InfinitePlace.embedding_of_isReal hw
          let M := A_R ⟨w, hw⟩
          have hmax_eq :
              max ‖M 0 0 * emb (a_bal₀ : K) + M 0 1 * emb (a_bal₁ : K)‖
                  ‖M 1 0 * emb (a_bal₀ : K) + M 1 1 * emb (a_bal₁ : K)‖ =
                Real.sqrt (D_place w) * X_w w (a_bal₀ : K) (a_bal₁ : K) := by
            dsimp only [X_w, frameNormAtPlace]
            simp only [hw, ↓reduceDIte, Real.norm_eq_abs]
            exact (mul_div_cancel₀ _ (Real.sqrt_pos.mpr hDw_pos).ne').symm
          have hmax_pos : 0 < max ‖M 0 0 * emb (a_bal₀ : K) + M 0 1 * emb (a_bal₁ : K)‖
              ‖M 1 0 * emb (a_bal₀ : K) + M 1 1 * emb (a_bal₁ : K)‖ := by
            rw [hmax_eq]; exact mul_pos (Real.sqrt_pos.mpr hDw_pos) hXw_pos
          have hsh := (hshear_eval M (emb (a_bal₀ : K)) (emb (a_bal₁ : K))
            (emb (b₀' : K)) (emb (b₁' : K)) hmax_pos).1 (emb c)
            (by rw [hc0, map_mul]) (by rw [hc1, map_mul])
          have hlt0 := (hb'_R ⟨w, hw⟩).1
          dsimp only [r'_R] at hlt0
          simp only [↓reduceIte] at hlt0
          rw [← Real.norm_eq_abs] at hlt0
          have hsh' :
              ‖A'_R ⟨w, hw⟩ 0 0 * emb (b₀' : K) + A'_R ⟨w, hw⟩ 0 1 * emb (b₁' : K)‖ =
                w c * (Real.sqrt (D_place w) * X_w w (a_bal₀ : K) (a_bal₁ : K)) := by
            rw [← InfinitePlace.norm_embedding_of_isReal hw c, ← hmax_eq]
            simpa only [A'_R, M, emb, Real.norm_eq_abs] using hsh
          rw [hsh'] at hlt0
          have h1 : w c * X_w w (a_bal₀ : K) (a_bal₁ : K) * Real.sqrt (D_place w) <
              μ / C_sq * Real.sqrt (D_place w) := by linarith
          exact lt_of_mul_lt_mul_right h1 (Real.sqrt_pos.mpr hDw_pos).le
        · have hwc := InfinitePlace.not_isReal_iff_isComplex.mp hw
          let emb := w.embedding
          let M := A_C ⟨w, hwc⟩
          have hmax_eq :
              max ‖M 0 0 * emb (a_bal₀ : K) + M 0 1 * emb (a_bal₁ : K)‖
                  ‖M 1 0 * emb (a_bal₀ : K) + M 1 1 * emb (a_bal₁ : K)‖ =
                Real.sqrt (D_place w) * X_w w (a_bal₀ : K) (a_bal₁ : K) := by
            dsimp only [X_w, frameNormAtPlace]
            simp only [hw, ↓reduceDIte]
            exact (mul_div_cancel₀ _ (Real.sqrt_pos.mpr hDw_pos).ne').symm
          have hmax_pos : 0 < max ‖M 0 0 * emb (a_bal₀ : K) + M 0 1 * emb (a_bal₁ : K)‖
              ‖M 1 0 * emb (a_bal₀ : K) + M 1 1 * emb (a_bal₁ : K)‖ := by
            rw [hmax_eq]; exact mul_pos (Real.sqrt_pos.mpr hDw_pos) hXw_pos
          have hsh := (hshear_eval M (emb (a_bal₀ : K)) (emb (a_bal₁ : K))
            (emb (b₀' : K)) (emb (b₁' : K)) hmax_pos).1 (emb c)
            (by rw [hc0, map_mul]) (by rw [hc1, map_mul])
          have hlt0 := (hb'_C ⟨w, hwc⟩).1
          dsimp only [r'_C] at hlt0
          simp only [↓reduceIte] at hlt0
          have hsh' :
              ‖A'_C ⟨w, hwc⟩ 0 0 * emb (b₀' : K) + A'_C ⟨w, hwc⟩ 0 1 * emb (b₁' : K)‖ =
                w c * (Real.sqrt (D_place w) * X_w w (a_bal₀ : K) (a_bal₁ : K)) := by
            rw [← InfinitePlace.norm_embedding_eq w c, ← hmax_eq]
            exact hsh
          rw [hsh'] at hlt0
          have h1 : w c * X_w w (a_bal₀ : K) (a_bal₁ : K) * Real.sqrt (D_place w) <
              μ / C_sq * Real.sqrt (D_place w) := by linarith
          exact lt_of_mul_lt_mul_right h1 (Real.sqrt_pos.mpr hDw_pos).le
      have hlow_a := (ha_bal_bds w).1
      have h1 : w c * (μ / ((3 : ℝ) ^ d * Real.sqrt D_K)) < μ / C_sq :=
        (mul_le_mul_of_nonneg_left hlow_a (apply_nonneg w c)).trans_lt hwc_Xw
      have hdiv_lt : w c < (μ / C_sq) / (μ / ((3 : ℝ) ^ d * Real.sqrt D_K)) :=
        (lt_div_iff₀ (by positivity)).mpr h1
      refine hdiv_lt.trans_eq ?_
      dsimp only [C_sq]
      have h9 : (9 : ℝ) ^ d = (3 : ℝ) ^ d * (3 : ℝ) ^ d := by
        rw [← mul_pow]; norm_num
      have hsqD : D_K = Real.sqrt D_K * Real.sqrt D_K :=
        (Real.mul_self_sqrt hDK_pos.le).symm
      have h3_ne : (3 : ℝ) ^ d ≠ 0 := by positivity
      have hsq_ne : Real.sqrt D_K ≠ 0 := (Real.sqrt_pos.mpr hDK_pos).ne'
      rw [h9]
      conv in (2 * ((3 : ℝ) ^ d * (3 : ℝ) ^ d) * D_K) => rw [hsqD]
      field_simp [hμ_pos.ne', h3_ne, hsq_ne]
    obtain ⟨hfin_in, hfin_out⟩ := hcollinear_val c hc_ne ⟨b₀', hc0⟩ ⟨b₁', hc1⟩
    let S_c : Finset (FinitePlace K) := S_au ∪ sUnitSupport c hc_ne
    have hpf := NumberField.prod_abs_eq_one hc_ne
    have hsupp : (fun v : FinitePlace K => v c).mulSupport ⊆ (S_c : Set (FinitePlace K)) :=
      fun v hv => Finset.mem_coe.mpr (Finset.mem_union_right _ ((mem_sUnitSupport_iff hc_ne v).mpr hv))
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hpf
    have hfin_prod_le :
        (∏ v ∈ S_c, v c) ≤ (3 : ℝ) ^ d * Real.sqrt D_K := by
      have hsplit : S_c = S_au ∪ (S_c \ S_au) := by
        ext v; simp only [S_c, Finset.mem_union, Finset.mem_sdiff]; tauto
      rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
      have h1 : (∏ v ∈ S_au, v c) ≤
          ∏ v ∈ S_au, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (m_v v) :=
        Finset.prod_le_prod₀ (fun v _ => apply_nonneg v c) hfin_in
      have h2 : (∏ v ∈ S_c \ S_au, v c) ≤ 1 :=
        Finset.prod_le_one₀ (fun v _ => apply_nonneg v c)
          fun v hv => hfin_out v (Finset.mem_sdiff.mp hv).2
      calc
        (∏ v ∈ S_au, v c) * (∏ v ∈ S_c \ S_au, v c)
          ≤ (∏ v ∈ S_au, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (m_v v)) * 1 :=
            mul_le_mul h1 h2 (Finset.prod_nonneg fun v _ => apply_nonneg v c)
              (Finset.prod_nonneg fun v _ => zpow_nonneg (Nat.cast_nonneg _) _)
        _ ≤ (3 : ℝ) ^ d * Real.sqrt D_K := by rw [mul_one]; exact hprod_mv_le
    have hinf_prod_le :
        (∏ w : InfinitePlace K, w c ^ w.mult) ≤ 1 / (2 * (3 : ℝ) ^ d * Real.sqrt D_K) := by
      let B_inf : ℝ := 1 / (2 * (3 : ℝ) ^ d * Real.sqrt D_K)
      have hB_le1 : B_inf ≤ 1 := by
        dsimp only [B_inf]
        rw [div_le_one (by positivity)]
        have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        have hsq1 : (1 : ℝ) ≤ Real.sqrt D_K := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hDK_ge1
        nlinarith [one_le_mul_of_one_le_of_one_le h3 hsq1]
      have h1 :
          (∏ w : InfinitePlace K, w c ^ w.mult) ≤ ∏ w : InfinitePlace K, B_inf ^ w.mult :=
        Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w c) _)
          fun w _ => pow_le_pow_left₀ (apply_nonneg w c) (hwc_lt w).le _
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq] at h1
      exact h1.trans ((pow_le_pow_of_le_one (by dsimp [B_inf]; positivity) hB_le1 hd_pos).trans_eq
        (pow_one B_inf))
    have hprod_le_half :
        (∏ w : InfinitePlace K, w c ^ w.mult) * (∏ v ∈ S_c, v c) ≤ 1 / 2 := by
      calc
        (∏ w : InfinitePlace K, w c ^ w.mult) * (∏ v ∈ S_c, v c)
          ≤ (1 / (2 * (3 : ℝ) ^ d * Real.sqrt D_K)) * ((3 : ℝ) ^ d * Real.sqrt D_K) :=
            mul_le_mul hinf_prod_le hfin_prod_le
              (Finset.prod_nonneg fun v _ => apply_nonneg v c) (by positivity)
        _ = 1 / 2 := by
            have hpos : (3 : ℝ) ^ d * Real.sqrt D_K ≠ 0 := by positivity
            field_simp [hpos]
    linarith [hpf, hprod_le_half]
  have hw_δ₁_le : ∀ w : InfinitePlace K, w (δ₁ : K) ≤ R₀ ^ 2 * C_sq := by
    intro w
    have hDw_pos : 0 < D_place w := hD_pos w
    have hXw_pos : 0 < X_w w (a_bal₀ : K) (a_bal₁ : K) :=
      frameNormAtPlace_pos_of_ne_zero A_R A_C D_place hD_pos hdet_R hdet_C w ha_balK_ne
    have hXw_lt : X_w w (a_bal₀ : K) (a_bal₁ : K) < μ := (ha_bal_bds w).2
    by_cases hw : w.IsReal
    · let emb := InfinitePlace.embedding_of_isReal hw
      let M := A_R ⟨w, hw⟩
      have hmax_eq :
          max ‖M 0 0 * emb (a_bal₀ : K) + M 0 1 * emb (a_bal₁ : K)‖
              ‖M 1 0 * emb (a_bal₀ : K) + M 1 1 * emb (a_bal₁ : K)‖ =
            Real.sqrt (D_place w) * X_w w (a_bal₀ : K) (a_bal₁ : K) := by
        dsimp only [X_w, frameNormAtPlace]
        simp only [hw, ↓reduceDIte, Real.norm_eq_abs]
        exact (mul_div_cancel₀ _ (Real.sqrt_pos.mpr hDw_pos).ne').symm
      have hmax_pos : 0 < max ‖M 0 0 * emb (a_bal₀ : K) + M 0 1 * emb (a_bal₁ : K)‖
          ‖M 1 0 * emb (a_bal₀ : K) + M 1 1 * emb (a_bal₁ : K)‖ := by
        rw [hmax_eq]; exact mul_pos (Real.sqrt_pos.mpr hDw_pos) hXw_pos
      have hsh2 := (hshear_eval M (emb (a_bal₀ : K)) (emb (a_bal₁ : K))
        (emb (b₀' : K)) (emb (b₁' : K)) hmax_pos).2
      have hlt1 := (hb'_R ⟨w, hw⟩).2
      dsimp only [r'_R] at hlt1
      simp only [show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte] at hlt1
      have hdet_eq :
          D_place w * w (δ₁ : K) =
            (Real.sqrt (D_place w) * X_w w (a_bal₀ : K) (a_bal₁ : K)) *
              |A'_R ⟨w, hw⟩ 1 0 * emb (b₀' : K) + A'_R ⟨w, hw⟩ 1 1 * emb (b₁' : K)| := by
        have hδ_emb : emb (δ₁ : K) = emb (a_bal₀ : K) * emb (b₁' : K) - emb (a_bal₁ : K) * emb (b₀' : K) := by
          dsimp only [δ₁]; push_cast; simp only [map_sub, map_mul]
        have hrw := hsh2.symm
        rw [Real.norm_eq_abs, hdet_R ⟨w, hw⟩, ← hδ_emb,
          InfinitePlace.norm_embedding_of_isReal hw, hmax_eq] at hrw
        simpa only [A'_R, M, emb, Real.norm_eq_abs] using hrw
      have hmul_lt :
          D_place w * w (δ₁ : K) ≤
            (Real.sqrt (D_place w) * μ) * ((R₀ ^ 2 * C_sq / μ) * Real.sqrt (D_place w)) := by
        rw [hdet_eq]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hXw_lt.le (Real.sqrt_pos.mpr hDw_pos).le)
          hlt1.le (abs_nonneg _) (by positivity)
      have hsimpl :
          (Real.sqrt (D_place w) * μ) * ((R₀ ^ 2 * C_sq / μ) * Real.sqrt (D_place w)) =
            D_place w * (R₀ ^ 2 * C_sq) := by
        have hsq := Real.mul_self_sqrt hDw_pos.le
        calc
          (Real.sqrt (D_place w) * μ) * ((R₀ ^ 2 * C_sq / μ) * Real.sqrt (D_place w))
            = (Real.sqrt (D_place w) * Real.sqrt (D_place w)) * (μ * (R₀ ^ 2 * C_sq / μ)) := by
              ring
          _ = D_place w * (R₀ ^ 2 * C_sq) := by
              rw [hsq, mul_div_cancel₀ _ hμ_pos.ne']
      rw [hsimpl] at hmul_lt
      exact le_of_mul_le_mul_left hmul_lt hDw_pos
    · have hwc := InfinitePlace.not_isReal_iff_isComplex.mp hw
      let emb := w.embedding
      let M := A_C ⟨w, hwc⟩
      have hmax_eq :
          max ‖M 0 0 * emb (a_bal₀ : K) + M 0 1 * emb (a_bal₁ : K)‖
              ‖M 1 0 * emb (a_bal₀ : K) + M 1 1 * emb (a_bal₁ : K)‖ =
            Real.sqrt (D_place w) * X_w w (a_bal₀ : K) (a_bal₁ : K) := by
        dsimp only [X_w, frameNormAtPlace]
        simp only [hw, ↓reduceDIte]
        exact (mul_div_cancel₀ _ (Real.sqrt_pos.mpr hDw_pos).ne').symm
      have hmax_pos : 0 < max ‖M 0 0 * emb (a_bal₀ : K) + M 0 1 * emb (a_bal₁ : K)‖
          ‖M 1 0 * emb (a_bal₀ : K) + M 1 1 * emb (a_bal₁ : K)‖ := by
        rw [hmax_eq]; exact mul_pos (Real.sqrt_pos.mpr hDw_pos) hXw_pos
      have hsh2 := (hshear_eval M (emb (a_bal₀ : K)) (emb (a_bal₁ : K))
        (emb (b₀' : K)) (emb (b₁' : K)) hmax_pos).2
      have hlt1 := (hb'_C ⟨w, hwc⟩).2
      dsimp only [r'_C] at hlt1
      simp only [show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte] at hlt1
      have hdet_eq :
          D_place w * w (δ₁ : K) =
            (Real.sqrt (D_place w) * X_w w (a_bal₀ : K) (a_bal₁ : K)) *
              ‖A'_C ⟨w, hwc⟩ 1 0 * emb (b₀' : K) + A'_C ⟨w, hwc⟩ 1 1 * emb (b₁' : K)‖ := by
        have hδ_emb : emb (δ₁ : K) = emb (a_bal₀ : K) * emb (b₁' : K) - emb (a_bal₁ : K) * emb (b₀' : K) := by
          dsimp only [δ₁]; push_cast; simp only [map_sub, map_mul]
        have hrw := hsh2.symm
        rw [hdet_C ⟨w, hwc⟩, ← hδ_emb, InfinitePlace.norm_embedding_eq, hmax_eq] at hrw
        exact hrw
      have hmul_lt :
          D_place w * w (δ₁ : K) ≤
            (Real.sqrt (D_place w) * μ) * ((R₀ ^ 2 * C_sq / μ) * Real.sqrt (D_place w)) := by
        rw [hdet_eq]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hXw_lt.le (Real.sqrt_pos.mpr hDw_pos).le)
          hlt1.le (norm_nonneg _) (by positivity)
      have hsimpl :
          (Real.sqrt (D_place w) * μ) * ((R₀ ^ 2 * C_sq / μ) * Real.sqrt (D_place w)) =
            D_place w * (R₀ ^ 2 * C_sq) := by
        have hsq := Real.mul_self_sqrt hDw_pos.le
        calc
          (Real.sqrt (D_place w) * μ) * ((R₀ ^ 2 * C_sq / μ) * Real.sqrt (D_place w))
            = (Real.sqrt (D_place w) * Real.sqrt (D_place w)) * (μ * (R₀ ^ 2 * C_sq / μ)) := by
              ring
          _ = D_place w * (R₀ ^ 2 * C_sq) := by
              rw [hsq, mul_div_cancel₀ _ hμ_pos.ne']
      rw [hsimpl] at hmul_lt
      exact le_of_mul_le_mul_left hmul_lt hDw_pos
  let B₁ : ℝ := 8 * (9 : ℝ) ^ d * D_K ^ 2
  have hB₁_ge1 : 1 ≤ B₁ := by
    have h9 : (1 : ℝ) ≤ (9 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have hD2 : (1 : ℝ) ≤ D_K ^ 2 := one_le_pow₀ hDK_ge1
    dsimp only [B₁]; nlinarith [one_le_mul_of_one_le_of_one_le h9 hD2]
  have hR₀C_le_B₁ : R₀ ^ 2 * C_sq ≤ B₁ := by
    have hR₀_sq : R₀ ^ 2 = 4 * D_K ^ ((1 : ℝ) / (d : ℝ)) := by
      dsimp only [R₀]
      rw [mul_pow, ← Real.rpow_natCast (D_K ^ _), ← Real.rpow_mul hDK_pos.le]
      norm_num; ring_nf
    have hpow_le : D_K ^ ((1 : ℝ) / (d : ℝ)) ≤ D_K := by
      conv_rhs => rw [← Real.rpow_one D_K]
      refine Real.rpow_le_rpow_of_exponent_le hDK_ge1 ?_
      rw [div_le_one hd_rpos]; exact_mod_cast hd_pos
    rw [hR₀_sq]
    dsimp only [C_sq, B₁]
    have h1 : 4 * D_K ^ ((1 : ℝ) / (d : ℝ)) * (2 * (9 : ℝ) ^ d * D_K) =
        8 * (9 : ℝ) ^ d * D_K * D_K ^ ((1 : ℝ) / (d : ℝ)) := by ring
    rw [h1, show 8 * (9 : ℝ) ^ d * D_K ^ 2 = 8 * (9 : ℝ) ^ d * D_K * D_K by ring]
    exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  let I : Ideal (𝓞 K) := Ideal.span ({a_bal₀, a_bal₁} : Set (𝓞 K))
  have hδ₁_in_I : δ₁ ∈ I := by
    dsimp only [δ₁, I]
    rw [Ideal.mem_span_pair]
    exact ⟨b₁', -b₀', by ring⟩
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    apply hδ₁_ne
    exact Ideal.mem_bot.mp (hbot ▸ hδ₁_in_I)
  have hNorm_I_le : (Ideal.absNorm I : ℝ) ≤ B₁ ^ d := by
    have hdvd : Ideal.absNorm I ∣ Ideal.absNorm (Ideal.span ({δ₁} : Set (𝓞 K))) :=
      Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hδ₁_in_I))
    have hJ_ne : Ideal.span ({δ₁} : Set (𝓞 K)) ≠ ⊥ :=
      Ideal.span_singleton_eq_bot.not.mpr hδ₁_ne
    have hJ_pos : 0 < Ideal.absNorm (Ideal.span ({δ₁} : Set (𝓞 K))) :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ_ne)
    have hnat_le : Ideal.absNorm I ≤ Ideal.absNorm (Ideal.span ({δ₁} : Set (𝓞 K))) :=
      Nat.le_of_dvd hJ_pos hdvd
    have hcast_le : (Ideal.absNorm I : ℝ) ≤
        (Ideal.absNorm (Ideal.span ({δ₁} : Set (𝓞 K))) : ℝ) := by
      exact_mod_cast hnat_le
    rw [Ideal.absNorm_span_singleton] at hcast_le
    have hnorm_eq :
        (((Algebra.norm ℤ δ₁).natAbs : ℕ) : ℝ) = ∏ w : InfinitePlace K, w (δ₁ : K) ^ w.mult := by
      have h1 : (((Algebra.norm ℤ δ₁).natAbs : ℕ) : ℝ) = |(Algebra.norm ℤ δ₁ : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      have h2 : (Algebra.norm ℤ δ₁ : ℝ) = (Algebra.norm ℚ (δ₁ : K) : ℝ) := by
        have hq : (Algebra.norm ℤ δ₁ : ℚ) = Algebra.norm ℚ (δ₁ : K) := Algebra.coe_norm_int δ₁
        exact_mod_cast hq
      have h3 : (∏ w : InfinitePlace K, w (δ₁ : K) ^ w.mult) = |(Algebra.norm ℚ (δ₁ : K) : ℝ)| := by
        have hp := InfinitePlace.prod_eq_abs_norm (δ₁ : K)
        exact_mod_cast hp
      rw [h1, h2, ← h3]
    rw [hnorm_eq] at hcast_le
    have hprod_B₁ : (∏ w : InfinitePlace K, w (δ₁ : K) ^ w.mult) ≤ B₁ ^ d := by
      have h1 : (∏ w : InfinitePlace K, w (δ₁ : K) ^ w.mult) ≤
          ∏ w : InfinitePlace K, B₁ ^ w.mult :=
        Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _)
          fun w _ => pow_le_pow_left₀ (apply_nonneg w _) ((hw_δ₁_le w).trans hR₀C_le_B₁) _
      rwa [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq] at h1
    exact hcast_le.trans hprod_B₁
  let B_cov : ℝ := ((4 * d : ℕ) : ℝ) ^ d * Real.sqrt D_K
  let k₀ : ℕ := ⌈B_cov⌉₊ + 2
  obtain ⟨δ, hδ_ne, hδ_in_I, hδ_nsq, hδ_arch⟩ :=
    exists_non_square_factor_generator_in_ideal hI_ne hδ₁_in_I hδ₁_ne
  let C₃ : ℝ := (2 * (k₀ : ℝ)) * B₁ ^ (d + 1)
  have hB_cov_ge1 : 1 ≤ B_cov := by
    have h1 : (1 : ℝ) ≤ ((4 * d : ℕ) : ℝ) ^ d :=
      one_le_pow₀ (by exact_mod_cast (show 1 ≤ 4 * d by omega))
    have h2 : (1 : ℝ) ≤ Real.sqrt D_K := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hDK_ge1
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hC₃_ge1 : 1 ≤ C₃ := by
    have h1 : (1 : ℝ) ≤ B₁ ^ (d + 1) := one_le_pow₀ hB₁_ge1
    have hk : (3 : ℝ) ≤ (k₀ : ℝ) := by
      dsimp only [k₀]
      have hc : 1 ≤ ⌈B_cov⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
      exact_mod_cast (show 3 ≤ ⌈B_cov⌉₊ + 2 by omega)
    dsimp only [C₃]; nlinarith
  have hw_δ_le : ∀ w : InfinitePlace K, w (δ : K) ≤ C₃ := by
    intro w
    have hup := (hδ_arch w).2
    rw [map_mul] at hup
    have hN_eq : w (Ideal.absNorm I : K) = (Ideal.absNorm I : ℝ) := by
      have h1 : ((Ideal.absNorm I : ℕ) : K) = ((Ideal.absNorm I : ℤ) : K) := by norm_cast
      rw [h1, InfinitePlace.map_intCast]; simp
    rw [hN_eq] at hup
    calc
      w (δ : K) ≤ (2 * (k₀ : ℝ)) * ((Ideal.absNorm I : ℝ) * w (δ₁ : K)) := hup
      _ ≤ (2 * (k₀ : ℝ)) * (B₁ ^ d * B₁) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hNorm_I_le ((hw_δ₁_le w).trans hR₀C_le_B₁)
              (apply_nonneg w _) (pow_nonneg (zero_le_one.trans hB₁_ge1) _))
            (by positivity)
      _ = C₃ := by dsimp only [C₃]; rw [pow_succ]
  have hw_δ_ge : ∀ w : InfinitePlace K, (C₃ ^ d)⁻¹ ≤ w (δ : K) := by
    intro w
    have hnorm_ge1 : (1 : ℝ) ≤ ∏ u : InfinitePlace K, u (δ : K) ^ u.mult := by
      have h1 : (1 : ℤ) ≤ |Algebra.norm ℤ δ| :=
        Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hδ_ne)
      have h2 : (1 : ℝ) ≤ |(Algebra.norm ℚ (δ : K) : ℝ)| := by
        have hq : (Algebra.norm ℤ δ : ℚ) = Algebra.norm ℚ (δ : K) := Algebra.coe_norm_int δ
        have hr : (1 : ℚ) ≤ |Algebra.norm ℚ (δ : K)| := by
          rw [← hq, ← Int.cast_abs]; exact_mod_cast h1
        exact_mod_cast hr
      have hp : (∏ u : InfinitePlace K, u (δ : K) ^ u.mult) = |(Algebra.norm ℚ (δ : K) : ℝ)| := by
        have h := InfinitePlace.prod_eq_abs_norm (δ : K)
        exact_mod_cast h
      rwa [hp]
    rw [← Finset.mul_prod_erase Finset.univ (fun u : InfinitePlace K => u (δ : K) ^ u.mult)
      (Finset.mem_univ w)] at hnorm_ge1
    have her_le :
        (∏ u ∈ Finset.univ.erase w, u (δ : K) ^ u.mult) ≤ C₃ ^ d := by
      have h1 :
          (∏ u ∈ Finset.univ.erase w, u (δ : K) ^ u.mult) ≤
            ∏ u ∈ Finset.univ.erase w, C₃ ^ u.mult :=
        Finset.prod_le_prod₀ (fun u _ => pow_nonneg (apply_nonneg u _) _)
          fun u _ => pow_le_pow_left₀ (apply_nonneg u _) (hw_δ_le u) _
      rw [Finset.prod_pow_eq_pow_sum] at h1
      have hsum_le : ∑ u ∈ Finset.univ.erase w, u.mult ≤ d := by
        dsimp only [d]
        rw [← InfinitePlace.sum_mult_eq (K := K)]
        exact Finset.sum_le_sum_of_subset (Finset.erase_subset w Finset.univ)
      exact h1.trans (pow_le_pow_right₀ hC₃_ge1 hsum_le)
    have hw_pow_ge : (C₃ ^ d)⁻¹ ≤ w (δ : K) ^ w.mult := by
      rw [inv_le_iff_one_le_mul₀' (pow_pos (zero_lt_one.trans_le hC₃_ge1) d), mul_comm (C₃ ^ d)]
      exact hnorm_ge1.trans
        (mul_le_mul_of_nonneg_left her_le (pow_nonneg (apply_nonneg w (δ : K)) w.mult))
    by_cases hle1 : w (δ : K) ≤ 1
    · have hm1 : 1 ≤ w.mult := Nat.pos_of_ne_zero w.mult_ne_zero
      exact hw_pow_ge.trans
        ((pow_le_pow_of_le_one (apply_nonneg w _) hle1 hm1).trans_eq (pow_one _))
    · push Not at hle1
      have hinv_le1 : (C₃ ^ d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hC₃_ge1)
      linarith
  have hδ_pair : δ ∈ Ideal.span ({a_bal₀, a_bal₁} : Set (𝓞 K)) := hδ_in_I
  rw [Ideal.mem_span_pair] at hδ_pair
  obtain ⟨s₀, s₁, hs_eq⟩ := hδ_pair
  let b₀_raw : 𝓞 K := -s₁
  let b₁_raw : 𝓞 K := s₀
  have hdet_raw : a_bal₀ * b₁_raw - a_bal₁ * b₀_raw = δ := by
    dsimp only [b₀_raw, b₁_raw]; linear_combination hs_eq
  obtain ⟨q₁, hdet_b, hb_vor⟩ :=
    exists_voronoi_gram_schmidt_2x2_reduction A_R A_C D_place hD_pos hdet_R hdet_C ha_bal_ne
      b₀_raw b₁_raw
  let b₀ : 𝓞 K := b₀_raw - q₁ * a_bal₀
  let b₁ : 𝓞 K := b₁_raw - q₁ * a_bal₁
  have hdet_ab : a_bal₀ * b₁ - a_bal₁ * b₀ = δ := hdet_b.trans hdet_raw
  let C₄ : ℝ := 6 * D_K * B_cov + C₃ * (3 : ℝ) ^ d * Real.sqrt D_K
  have hC₄_ge1 : 1 ≤ C₄ := by
    dsimp only [C₄]
    nlinarith [one_le_mul_of_one_le_of_one_le hDK_ge1 hB_cov_ge1,
      show (0 : ℝ) ≤ C₃ * (3 : ℝ) ^ d * Real.sqrt D_K by positivity]
  have hb_Xw_le : ∀ w : InfinitePlace K, X_w w (b₀ : K) (b₁ : K) ≤ C₄ * max 1 (μ⁻¹) := by
    intro w
    have hv1 := hb_vor w
    change X_w w (b₀ : K) (b₁ : K) ≤
      B_cov * X_w w (a_bal₀ : K) (a_bal₁ : K) +
        w (((a_bal₀ * b₁_raw - a_bal₁ * b₀_raw : 𝓞 K) : K)) / X_w w (a_bal₀ : K) (a_bal₁ : K) at hv1
    rw [hdet_raw] at hv1
    have ht1 : B_cov * X_w w (a_bal₀ : K) (a_bal₁ : K) ≤ 6 * D_K * B_cov * max 1 (μ⁻¹) := by
      have h1 : B_cov * X_w w (a_bal₀ : K) (a_bal₁ : K) ≤ 6 * D_K * B_cov := by
        have hlt := (ha_bal_bds w).2.le.trans hμ_le
        calc
          B_cov * X_w w (a_bal₀ : K) (a_bal₁ : K) ≤ B_cov * (6 * D_K) :=
            mul_le_mul_of_nonneg_left hlt (zero_le_one.trans hB_cov_ge1)
          _ = 6 * D_K * B_cov := by ring
      exact h1.trans (le_mul_of_one_le_right (by positivity) (le_max_left 1 _))
    have ht2 :
        w (δ : K) / X_w w (a_bal₀ : K) (a_bal₁ : K) ≤
          (C₃ * (3 : ℝ) ^ d * Real.sqrt D_K) * max 1 (μ⁻¹) := by
      have hlow := (ha_bal_bds w).1
      have hdiv_le :
          w (δ : K) / X_w w (a_bal₀ : K) (a_bal₁ : K) ≤
            C₃ / (μ / ((3 : ℝ) ^ d * Real.sqrt D_K)) := by
        calc
          w (δ : K) / X_w w (a_bal₀ : K) (a_bal₁ : K)
            ≤ C₃ / X_w w (a_bal₀ : K) (a_bal₁ : K) :=
              div_le_div_of_nonneg_right (hw_δ_le w)
                (frameNormAtPlace_nonneg A_R A_C D_place hD_pos w _ _)
          _ ≤ C₃ / (μ / ((3 : ℝ) ^ d * Real.sqrt D_K)) :=
              div_le_div_of_nonneg_left (zero_le_one.trans hC₃_ge1) (by positivity) hlow
      have hrw :
          C₃ / (μ / ((3 : ℝ) ^ d * Real.sqrt D_K)) =
            (C₃ * (3 : ℝ) ^ d * Real.sqrt D_K) * μ⁻¹ := by
        field_simp [hμ_pos.ne']
      rw [hrw] at hdiv_le
      exact hdiv_le.trans
        (mul_le_mul_of_nonneg_left (le_max_right 1 _) (by positivity))
    calc
      X_w w (b₀ : K) (b₁ : K)
        ≤ 6 * D_K * B_cov * max 1 (μ⁻¹) +
            (C₃ * (3 : ℝ) ^ d * Real.sqrt D_K) * max 1 (μ⁻¹) :=
          hv1.trans (add_le_add ht1 ht2)
      _ = C₄ * max 1 (μ⁻¹) := by dsimp only [C₄]; ring
  obtain ⟨t, v₀_raw, v₁_raw, hbez_uv, ht_arch⟩ :=
    exists_coprime_column_and_bezout_of_det hdet_ab hδ_ne hδ_nsq
  let u₀ : 𝓞 K := a_bal₀ + t * b₀
  let u₁ : 𝓞 K := a_bal₁ + t * b₁
  have hu_ne : u₀ ≠ 0 ∨ u₁ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hbez' := hbez_uv
    change u₀ * v₁_raw - u₁ * v₀_raw = 1 at hbez'
    rw [hboth.1, hboth.2, zero_mul, zero_mul, sub_self] at hbez'
    exact zero_ne_one hbez'
  let C₅ : ℝ := 6 * D_K + 2 * (k₀ : ℝ) * C₃ * C₄
  have hu_Xw_le : ∀ w : InfinitePlace K, X_w w (u₀ : K) (u₁ : K) ≤ C₅ * max 1 (μ⁻¹) := by
    intro w
    have htri :
        X_w w (u₀ : K) (u₁ : K) ≤
          X_w w (a_bal₀ : K) (a_bal₁ : K) + w (t : K) * X_w w (b₀ : K) (b₁ : K) := by
      have hu0_cast : (u₀ : K) = (a_bal₀ : K) + (t : K) * (b₀ : K) := by dsimp only [u₀]; push_cast; rfl
      have hu1_cast : (u₁ : K) = (a_bal₁ : K) + (t : K) * (b₁ : K) := by dsimp only [u₁]; push_cast; rfl
      rw [hu0_cast, hu1_cast]
      exact (frameNormAtPlace_add_le A_R A_C D_place hD_pos w _ _ _ _).trans_eq
        (congrArg ((X_w w (a_bal₀ : K) (a_bal₁ : K)) + ·)
          (frameNormAtPlace_mul_left A_R A_C D_place w (t : K) (b₀ : K) (b₁ : K)))
    have hwt_le : w (t : K) ≤ 2 * (k₀ : ℝ) * C₃ :=
      ((ht_arch w).2).trans (mul_le_mul_of_nonneg_left (hw_δ_le w) (by positivity))
    have ha_le : X_w w (a_bal₀ : K) (a_bal₁ : K) ≤ 6 * D_K * max 1 (μ⁻¹) :=
      ((ha_bal_bds w).2.le.trans hμ_le).trans
        (le_mul_of_one_le_right (by positivity) (le_max_left 1 _))
    have htb_le :
        w (t : K) * X_w w (b₀ : K) (b₁ : K) ≤
          (2 * (k₀ : ℝ) * C₃ * C₄) * max 1 (μ⁻¹) := by
      calc
        w (t : K) * X_w w (b₀ : K) (b₁ : K)
          ≤ (2 * (k₀ : ℝ) * C₃) * (C₄ * max 1 (μ⁻¹)) :=
            mul_le_mul hwt_le (hb_Xw_le w)
              (frameNormAtPlace_nonneg A_R A_C D_place hD_pos w _ _) (by positivity)
        _ = (2 * (k₀ : ℝ) * C₃ * C₄) * max 1 (μ⁻¹) := by ring
    calc
      X_w w (u₀ : K) (u₁ : K)
        ≤ 6 * D_K * max 1 (μ⁻¹) + (2 * (k₀ : ℝ) * C₃ * C₄) * max 1 (μ⁻¹) :=
          htri.trans (add_le_add ha_le htb_le)
      _ = C₅ * max 1 (μ⁻¹) := by dsimp only [C₅]; ring
  have hu_Xw_ge :
      ∀ w : InfinitePlace K, 1 / (2 * C₃ ^ (2 * d) * μ) ≤ X_w w (u₀ : K) (u₁ : K) := by
    intro w
    have hdet_au : (a_bal₀ : K) * (u₁ : K) - (a_bal₁ : K) * (u₀ : K) = (t : K) * (δ : K) := by
      have hid : a_bal₀ * u₁ - a_bal₁ * u₀ = t * δ := by
        dsimp only [u₀, u₁]; rw [← hdet_ab]; ring
      have hK := congrArg (algebraMap (𝓞 K) K) hid
      simpa only [map_sub, map_mul, ← RingOfIntegers.coe_eq_algebraMap] using hK
    have hdet_ineq :=
      det_le_two_mul_frameNormAtPlace A_R A_C D_place hD_pos hdet_R hdet_C w
        (a_bal₀ : K) (a_bal₁ : K) (u₀ : K) (u₁ : K)
    rw [hdet_au, map_mul] at hdet_ineq
    have hlow_tδ : (C₃ ^ (2 * d))⁻¹ ≤ w (t : K) * w (δ : K) := by
      have h1 : (C₃ ^ d)⁻¹ * (C₃ ^ d)⁻¹ ≤ w (t : K) * w (δ : K) :=
        mul_le_mul ((hw_δ_ge w).trans (ht_arch w).1) (hw_δ_ge w)
          (by positivity) (apply_nonneg w _)
      rwa [← mul_inv, ← pow_add, ← two_mul] at h1
    have hup_au :
        2 * X_w w (a_bal₀ : K) (a_bal₁ : K) * X_w w (u₀ : K) (u₁ : K) ≤
          (2 * μ) * X_w w (u₀ : K) (u₁ : K) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ha_bal_bds w).2.le zero_le_two)
        (frameNormAtPlace_nonneg A_R A_C D_place hD_pos w _ _)
    have hcomb : (C₃ ^ (2 * d))⁻¹ ≤ (2 * μ) * X_w w (u₀ : K) (u₁ : K) :=
      hlow_tδ.trans (hdet_ineq.trans hup_au)
    rw [div_le_iff₀' (by positivity)]
    have h1 : (2 * C₃ ^ (2 * d) * μ) * X_w w (u₀ : K) (u₁ : K) =
        C₃ ^ (2 * d) * ((2 * μ) * X_w w (u₀ : K) (u₁ : K)) := by ring
    rw [h1]
    have hC_pos : 0 < C₃ ^ (2 * d) := pow_pos (zero_lt_one.trans_le hC₃_ge1) _
    calc
      (1 : ℝ) = C₃ ^ (2 * d) * (C₃ ^ (2 * d))⁻¹ := (mul_inv_cancel₀ hC_pos.ne').symm
      _ ≤ C₃ ^ (2 * d) * ((2 * μ) * X_w w (u₀ : K) (u₁ : K)) :=
          mul_le_mul_of_nonneg_left hcomb hC_pos.le
  obtain ⟨q₂, hdet_v, hv_vor⟩ :=
    exists_voronoi_gram_schmidt_2x2_reduction A_R A_C D_place hD_pos hdet_R hdet_C hu_ne
      v₀_raw v₁_raw
  let v₀ : 𝓞 K := v₀_raw - q₂ * u₀
  let v₁ : 𝓞 K := v₁_raw - q₂ * u₁
  have hdet_uv1 : u₀ * v₁ - u₁ * v₀ = 1 := hdet_v.trans hbez_uv
  let φ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K) :=
    ⟨!![u₀, u₁; v₀, v₁], by rw [Matrix.det_fin_two]; exact hdet_uv1⟩
  have hC₅_nn : 0 ≤ C₅ := by
    dsimp only [C₅]
    exact add_nonneg (mul_nonneg (by norm_num) hDK_pos.le)
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg k₀))
        (zero_le_one.trans hC₃_ge1)) (zero_le_one.trans hC₄_ge1))
  have hBC₅_nn : 0 ≤ B_cov * C₅ := mul_nonneg (zero_le_one.trans hB_cov_ge1) hC₅_nn
  have h12C₃_nn : 0 ≤ 12 * D_K * C₃ ^ (2 * d) :=
    mul_nonneg (mul_nonneg (by norm_num) hDK_pos.le)
      (pow_nonneg (zero_le_one.trans hC₃_ge1) _)
  let K_lat : ℝ := B_cov * C₅ + 12 * D_K * C₃ ^ (2 * d) + C₄ + C₅
  have hK_lat_ge1 : 1 ≤ K_lat := by
    dsimp only [K_lat]
    linarith [hC₄_ge1, hBC₅_nn, h12C₃_nn, hC₅_nn]
  have hv_Xw_le : ∀ w : InfinitePlace K, X_w w (v₀ : K) (v₁ : K) ≤ K_lat * max 1 (μ⁻¹) := by
    intro w
    have hv2 := hv_vor w
    change X_w w (v₀ : K) (v₁ : K) ≤
      B_cov * X_w w (u₀ : K) (u₁ : K) +
        w (((u₀ * v₁_raw - u₁ * v₀_raw : 𝓞 K) : K)) / X_w w (u₀ : K) (u₁ : K) at hv2
    have hbez_u : u₀ * v₁_raw - u₁ * v₀_raw = 1 := hbez_uv
    have h1_coe : (((1 : 𝓞 K) : K)) = 1 := rfl
    rw [hbez_u, h1_coe, map_one] at hv2
    have ht1 : B_cov * X_w w (u₀ : K) (u₁ : K) ≤ (B_cov * C₅) * max 1 (μ⁻¹) := by
      calc
        B_cov * X_w w (u₀ : K) (u₁ : K)
          ≤ B_cov * (C₅ * max 1 (μ⁻¹)) :=
            mul_le_mul_of_nonneg_left (hu_Xw_le w) (zero_le_one.trans hB_cov_ge1)
        _ = (B_cov * C₅) * max 1 (μ⁻¹) := by ring
    have ht2 :
        1 / X_w w (u₀ : K) (u₁ : K) ≤ (12 * D_K * C₃ ^ (2 * d)) * max 1 (μ⁻¹) := by
      have hdiv :
          1 / X_w w (u₀ : K) (u₁ : K) ≤ 1 / (1 / (2 * C₃ ^ (2 * d) * μ)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (hu_Xw_ge w)
      rw [one_div_one_div] at hdiv
      have hμ1 : 2 * C₃ ^ (2 * d) * μ ≤ 12 * D_K * C₃ ^ (2 * d) := by
        have hpos : 0 < C₃ ^ (2 * d) := pow_pos (zero_lt_one.trans_le hC₃_ge1) _
        nlinarith [hμ_le]
      exact (hdiv.trans hμ1).trans
        (le_mul_of_one_le_right (by positivity) (le_max_left 1 _))
    have hsum_le :
        X_w w (v₀ : K) (v₁ : K) ≤ (B_cov * C₅ + 12 * D_K * C₃ ^ (2 * d)) * max 1 (μ⁻¹) := by
      calc
        X_w w (v₀ : K) (v₁ : K)
          ≤ (B_cov * C₅) * max 1 (μ⁻¹) + (12 * D_K * C₃ ^ (2 * d)) * max 1 (μ⁻¹) :=
            hv2.trans (add_le_add ht1 ht2)
        _ = (B_cov * C₅ + 12 * D_K * C₃ ^ (2 * d)) * max 1 (μ⁻¹) := by ring
    refine hsum_le.trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (le_max_left 1 _)))
    dsimp only [K_lat]; linarith [hC₄_ge1, hC₅_nn]
  have hlog_K_lat :
      Real.log K_lat ≤
        (12 * ((d + 1 : ℕ) : ℝ) ^ 3) *
          (Real.log ((16 * (d + 1) : ℕ) : ℝ) + Real.log D_K + 1) := by
    let M_base : ℝ := ((16 * (d + 1) : ℕ) : ℝ) ^ (d + 1) * D_K ^ 2
    have hM_ge16 : (16 : ℝ) ≤ M_base := by
      have h1 : (16 : ℝ) ≤ ((16 * (d + 1) : ℕ) : ℝ) ^ 1 := by
        rw [pow_one]; exact_mod_cast (show 16 ≤ 16 * (d + 1) by omega)
      have h2 : ((16 * (d + 1) : ℕ) : ℝ) ^ 1 ≤ ((16 * (d + 1) : ℕ) : ℝ) ^ (d + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ 16 * (d + 1) by omega)) (by omega)
      have hD2 : (1 : ℝ) ≤ D_K ^ 2 := one_le_pow₀ hDK_ge1
      dsimp only [M_base]
      calc
        (16 : ℝ) = 16 * 1 := (mul_one 16).symm
        _ ≤ ((16 * (d + 1) : ℕ) : ℝ) ^ (d + 1) * D_K ^ 2 :=
            mul_le_mul (h1.trans h2) hD2 zero_le_one (by positivity)
    have hM_ge1 : (1 : ℝ) ≤ M_base := by linarith
    have h12D_le_M : 12 * D_K ≤ M_base := by
      dsimp only [M_base]
      have h16 : (16 : ℝ) ≤ ((16 * (d + 1) : ℕ) : ℝ) ^ (d + 1) := by
        have h1' : (16 : ℝ) ≤ ((16 * (d + 1) : ℕ) : ℝ) ^ 1 := by
          rw [pow_one]; exact_mod_cast (show 16 ≤ 16 * (d + 1) by omega)
        exact h1'.trans (pow_le_pow_right₀
          (by exact_mod_cast (show 1 ≤ 16 * (d + 1) by omega)) (by omega))
      have hD : D_K ≤ D_K ^ 2 := by nlinarith [hDK_ge1]
      nlinarith [mul_le_mul h16 hD hDK_pos.le (by positivity)]
    have hB_cov_le_M : B_cov ≤ M_base := by
      dsimp only [B_cov, M_base]
      have h1 : ((4 * d : ℕ) : ℝ) ^ d ≤ ((16 * (d + 1) : ℕ) : ℝ) ^ (d + 1) := by
        have hb : ((4 * d : ℕ) : ℝ) ≤ ((16 * (d + 1) : ℕ) : ℝ) := by
          exact_mod_cast (show 4 * d ≤ 16 * (d + 1) by omega)
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hb d).trans
          (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ 16 * (d + 1) by omega)) (by omega))
      have h2 : Real.sqrt D_K ≤ D_K ^ 2 := by
        have hs1 : Real.sqrt D_K ≤ D_K := by
          have h := Real.sqrt_le_sqrt (show D_K ≤ D_K ^ 2 by nlinarith [hDK_ge1])
          rwa [Real.sqrt_sq hDK_pos.le] at h
        nlinarith [hDK_ge1]
      exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    have h2k₀_le_M : 2 * (k₀ : ℝ) ≤ M_base ^ 2 := by
      dsimp only [k₀]
      have hc : (⌈B_cov⌉₊ : ℝ) ≤ B_cov + 1 :=
        (Nat.ceil_lt_add_one (zero_le_one.trans hB_cov_ge1)).le
      have h1 : 2 * ((⌈B_cov⌉₊ + 2 : ℕ) : ℝ) ≤ 2 * M_base + 6 := by
        push_cast; linarith [hB_cov_le_M]
      nlinarith [hM_ge16]
    have hB₁_le_M : B₁ ≤ M_base := by
      dsimp only [B₁, M_base]
      have h1 : 8 * (9 : ℝ) ^ d ≤ ((16 * (d + 1) : ℕ) : ℝ) ^ (d + 1) := by
        rw [pow_succ']
        have h8 : (8 : ℝ) ≤ ((16 * (d + 1) : ℕ) : ℝ) := by
          exact_mod_cast (show 8 ≤ 16 * (d + 1) by omega)
        have h9 : (9 : ℝ) ^ d ≤ ((16 * (d + 1) : ℕ) : ℝ) ^ d :=
          pow_le_pow_left₀ (by norm_num)
            (by exact_mod_cast (show 9 ≤ 16 * (d + 1) by omega)) d
        exact mul_le_mul h8 h9 (by positivity) (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hC₃_le : C₃ ≤ M_base ^ (d + 3) := by
      dsimp only [C₃]
      calc
        (2 * (k₀ : ℝ)) * B₁ ^ (d + 1)
          ≤ M_base ^ 2 * M_base ^ (d + 1) :=
            mul_le_mul h2k₀_le_M
              (pow_le_pow_left₀ (zero_le_one.trans hB₁_ge1) hB₁_le_M _)
              (by positivity) (by positivity)
        _ = M_base ^ (d + 3) := by rw [← pow_add]; congr 1; omega
    have hC₄_le : C₄ ≤ M_base ^ (d + 5) := by
      have h6D : 6 * D_K * B_cov ≤ M_base ^ 2 := by
        calc
          6 * D_K * B_cov ≤ M_base * M_base :=
            mul_le_mul (by linarith [h12D_le_M]) hB_cov_le_M
              (zero_le_one.trans hB_cov_ge1) (zero_le_one.trans hM_ge1)
          _ = M_base ^ 2 := (sq M_base).symm
      have h3sq : (3 : ℝ) ^ d * Real.sqrt D_K ≤ B_cov := by
        dsimp only [B_cov]
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        exact pow_le_pow_left₀ (by norm_num)
          (by exact_mod_cast (show 3 ≤ 4 * d by omega)) d
      have h2_le : C₃ * (3 : ℝ) ^ d * Real.sqrt D_K ≤ M_base ^ (d + 4) := by
        calc
          C₃ * (3 : ℝ) ^ d * Real.sqrt D_K
            = C₃ * ((3 : ℝ) ^ d * Real.sqrt D_K) := by ring
          _ ≤ M_base ^ (d + 3) * M_base :=
              mul_le_mul hC₃_le (h3sq.trans hB_cov_le_M) (by positivity) (by positivity)
          _ = M_base ^ (d + 4) := (pow_succ M_base (d + 3)).symm
      have h1_le : M_base ^ 2 ≤ M_base ^ (d + 4) := pow_le_pow_right₀ hM_ge1 (by omega)
      have hsum : C₄ ≤ 2 * M_base ^ (d + 4) := by dsimp only [C₄]; linarith
      calc
        C₄ ≤ 2 * M_base ^ (d + 4) := hsum
        _ ≤ M_base * M_base ^ (d + 4) :=
            mul_le_mul_of_nonneg_right (by linarith [hM_ge16]) (by positivity)
        _ = M_base ^ (d + 5) := (pow_succ' M_base (d + 4)).symm
    have hC₅_le : C₅ ≤ M_base ^ (2 * d + 11) := by
      have h6 : 6 * D_K ≤ M_base ^ (2 * d + 10) := by
        have h1 : 6 * D_K ≤ M_base ^ 1 := by rw [pow_one]; linarith [h12D_le_M]
        exact h1.trans (pow_le_pow_right₀ hM_ge1 (by omega))
      have hprod : 2 * (k₀ : ℝ) * C₃ * C₄ ≤ M_base ^ (2 * d + 10) := by
        calc
          2 * (k₀ : ℝ) * C₃ * C₄
            ≤ M_base ^ 2 * M_base ^ (d + 3) * M_base ^ (d + 5) :=
              mul_le_mul
                (mul_le_mul h2k₀_le_M hC₃_le (zero_le_one.trans hC₃_ge1) (by positivity))
                hC₄_le (zero_le_one.trans hC₄_ge1) (by positivity)
          _ = M_base ^ (2 * d + 10) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
      have hsum : C₅ ≤ 2 * M_base ^ (2 * d + 10) := by dsimp only [C₅]; linarith
      calc
        C₅ ≤ 2 * M_base ^ (2 * d + 10) := hsum
        _ ≤ M_base * M_base ^ (2 * d + 10) :=
            mul_le_mul_of_nonneg_right (by linarith [hM_ge16]) (by positivity)
        _ = M_base ^ (2 * d + 11) := (pow_succ' M_base (2 * d + 10)).symm
    let E_top : ℕ := 6 * (d + 1) ^ 2 - 1
    have hE_pos : 1 ≤ 6 * (d + 1) ^ 2 := by nlinarith
    have hE_succ : E_top + 1 = 6 * (d + 1) ^ 2 := by dsimp only [E_top]; omega
    have hK_le_pow : K_lat ≤ M_base ^ (6 * (d + 1) ^ 2) := by
      have ht1 : B_cov * C₅ ≤ M_base ^ E_top := by
        calc
          B_cov * C₅ ≤ M_base * M_base ^ (2 * d + 11) :=
            mul_le_mul hB_cov_le_M hC₅_le hC₅_nn (by positivity)
          _ = M_base ^ (2 * d + 12) := (pow_succ' M_base (2 * d + 11)).symm
          _ ≤ M_base ^ E_top :=
              pow_le_pow_right₀ hM_ge1 (by dsimp only [E_top]; nlinarith [hd_pos])
      have ht2 : 12 * D_K * C₃ ^ (2 * d) ≤ M_base ^ E_top := by
        have hC3p : C₃ ^ (2 * d) ≤ M_base ^ ((d + 3) * (2 * d)) := by
          rw [pow_mul M_base]
          exact pow_le_pow_left₀ (zero_le_one.trans hC₃_ge1) hC₃_le (2 * d)
        calc
          12 * D_K * C₃ ^ (2 * d)
            ≤ M_base * M_base ^ ((d + 3) * (2 * d)) :=
              mul_le_mul h12D_le_M hC3p (by positivity) (by positivity)
          _ = M_base ^ (1 + (d + 3) * (2 * d)) := by
              rw [pow_add, pow_one]
          _ ≤ M_base ^ E_top :=
              pow_le_pow_right₀ hM_ge1 (by dsimp only [E_top]; nlinarith [hd_pos])
      have ht3 : C₄ ≤ M_base ^ E_top :=
        hC₄_le.trans (pow_le_pow_right₀ hM_ge1 (by dsimp only [E_top]; nlinarith [hd_pos]))
      have ht4 : C₅ ≤ M_base ^ E_top :=
        hC₅_le.trans (pow_le_pow_right₀ hM_ge1 (by dsimp only [E_top]; nlinarith [hd_pos]))
      have hsum : K_lat ≤ 4 * M_base ^ E_top := by
        dsimp only [K_lat]; linarith
      calc
        K_lat ≤ 4 * M_base ^ E_top := hsum
        _ ≤ M_base * M_base ^ E_top :=
            mul_le_mul_of_nonneg_right (by linarith [hM_ge16]) (by positivity)
        _ = M_base ^ (E_top + 1) := (pow_succ' M_base E_top).symm
        _ = M_base ^ (6 * (d + 1) ^ 2) := by rw [hE_succ]
    have hlog_M :
        Real.log M_base ≤
          2 * ((d + 1 : ℕ) : ℝ) *
            (Real.log ((16 * (d + 1) : ℕ) : ℝ) + Real.log D_K + 1) := by
      dsimp only [M_base]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_ofNat]
      have hlog16 : 0 ≤ Real.log ((16 * (d + 1) : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ 16 * (d + 1) by omega))
      have hlogD : 0 ≤ Real.log D_K := Real.log_nonneg hDK_ge1
      have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ d + 1 by omega)
      have hm1 : 0 ≤ ((d + 1 : ℕ) : ℝ) * Real.log ((16 * (d + 1) : ℕ) : ℝ) :=
        mul_nonneg (zero_le_one.trans hd1) hlog16
      have hm2 : 2 * Real.log D_K ≤ 2 * ((d + 1 : ℕ) : ℝ) * Real.log D_K := by
        have h : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := hd1
        have hp : 2 * (1 * Real.log D_K) ≤ 2 * (((d + 1 : ℕ) : ℝ) * Real.log D_K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hlogD) zero_le_two
        linarith
      linarith
    calc
      Real.log K_lat
        ≤ Real.log (M_base ^ (6 * (d + 1) ^ 2)) :=
          Real.log_le_log (zero_lt_one.trans_le hK_lat_ge1) hK_le_pow
      _ = ((6 * (d + 1) ^ 2 : ℕ) : ℝ) * Real.log M_base := Real.log_pow _ _
      _ ≤ ((6 * (d + 1) ^ 2 : ℕ) : ℝ) *
            (2 * ((d + 1 : ℕ) : ℝ) *
              (Real.log ((16 * (d + 1) : ℕ) : ℝ) + Real.log D_K + 1)) :=
          mul_le_mul_of_nonneg_left hlog_M (Nat.cast_nonneg _)
      _ = (12 * ((d + 1 : ℕ) : ℝ) ^ 3) *
            (Real.log ((16 * (d + 1) : ℕ) : ℝ) + Real.log D_K + 1) := by
          push_cast; ring
  have hC₄_le_K : C₄ ≤ K_lat := by
    dsimp only [K_lat]; linarith [hBC₅_nn, h12C₃_nn, hC₅_nn]
  have hC₅_le_K : C₅ ≤ K_lat := by
    dsimp only [K_lat]; linarith [hC₄_ge1, hBC₅_nn, h12C₃_nn]
  have hφ0_bd :
      ∀ w : InfinitePlace K,
        X_w w ((φ.1 0 0 : 𝓞 K) : K) ((φ.1 0 1 : 𝓞 K) : K) ≤ K_lat * max 1 (μ⁻¹) := by
    intro w
    have h00 : ((φ.1 0 0 : 𝓞 K) : K) = (u₀ : K) := rfl
    have h01 : ((φ.1 0 1 : 𝓞 K) : K) = (u₁ : K) := rfl
    rw [h00, h01]
    exact (hu_Xw_le w).trans
      (mul_le_mul_of_nonneg_right hC₅_le_K (zero_le_one.trans (le_max_left 1 _)))
  have hφ1_bd :
      ∀ w : InfinitePlace K,
        X_w w ((φ.1 1 0 : 𝓞 K) : K) ((φ.1 1 1 : 𝓞 K) : K) ≤ K_lat * max 1 (μ⁻¹) := by
    intro w
    have h10 : ((φ.1 1 0 : 𝓞 K) : K) = (v₀ : K) := rfl
    have h11 : ((φ.1 1 1 : 𝓞 K) : K) = (v₁ : K) := rfl
    rw [h10, h11]
    exact hv_Xw_le w
  have hb_bd :
      ∀ w : InfinitePlace K, X_w w (b₀ : K) (b₁ : K) ≤ K_lat * max 1 (μ⁻¹) :=
    fun w => (hb_Xw_le w).trans
      (mul_le_mul_of_nonneg_right hC₄_le_K (zero_le_one.trans (le_max_left 1 _)))
  have ha_bd : ∀ w : InfinitePlace K, X_w w (a_bal₀ : K) (a_bal₁ : K) ≤ μ :=
    fun w => (ha_bal_bds w).2.le
  have hdet_ne_out : a_bal₀ * b₁ - a_bal₁ * b₀ ≠ 0 := by
    rw [hdet_ab]; exact hδ_ne
  generalize (K_lat : ℝ) = K_out at hK_lat_ge1 hlog_K_lat hb_bd hφ0_bd hφ1_bd
  generalize (φ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)) = φ_out at hφ0_bd hφ1_bd
  generalize (b₀ : 𝓞 K) = b₀_out at hdet_ne_out hb_bd
  generalize (b₁ : 𝓞 K) = b₁_out at hdet_ne_out hb_bd
  exact ⟨μ, K_out, a_bal₀, a_bal₁, b₀_out, b₁_out, φ_out, hμ_pos, hK_lat_ge1, hlog_K_lat,
    ha_bal_ne, hdet_ne_out, ha_bd, hb_bd, hφ0_bd, hφ1_bd⟩

/-- Exact top, subtop, and vanishing higher-degree coefficient formulas for a finite product of
linear polynomials `∏ α ∈ s, (C (u α) * X + C (v α))`. -/
private lemma coeff_top_and_subtop_prod_linear
    {G ι : Type*} [CommRing G] (s : Finset ι) (u v : ι → G) :
    (∀ k : ℕ, s.card < k →
      (∏ α ∈ s, (C (u α) * X + C (v α) : G[X])).coeff k = 0) ∧
    (∏ α ∈ s, (C (u α) * X + C (v α) : G[X])).coeff s.card = ∏ α ∈ s, u α ∧
    (s.Nonempty →
      (∏ α ∈ s, (C (u α) * X + C (v α) : G[X])).coeff (s.card - 1) =
        ∑ α₀ ∈ s, (v α₀ * ∏ α ∈ s.erase α₀, u α)) := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨fun k hk => ?_, ?_, fun hne => (Finset.not_nonempty_empty hne).elim⟩
    · rw [Finset.prod_empty, Polynomial.coeff_one]
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    · rw [Finset.prod_empty, Finset.prod_empty, Finset.card_empty, Polynomial.coeff_one_zero]
  | cons a t hat ih =>
    obtain ⟨ih_gt, ih_top, ih_sub⟩ := ih
    set P_t : G[X] := ∏ α ∈ t, (C (u α) * X + C (v α))
    have hcoeff_step :
        ∀ j : ℕ,
          ((C (u a) * X + C (v a)) * P_t).coeff j =
            u a * (X * P_t).coeff j + v a * P_t.coeff j := fun j => by
      rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    refine ⟨fun k hk => ?_, ?_, fun _ => ?_⟩
    · rw [Finset.prod_cons, hcoeff_step]
      rw [Finset.card_cons] at hk
      cases k with
      | zero => omega
      | succ m =>
        rw [mul_comm X P_t, Polynomial.coeff_mul_X, ih_gt m (by omega),
          ih_gt (m + 1) (by omega), mul_zero, mul_zero, add_zero]
    · rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons, hcoeff_step,
        mul_comm X P_t, Polynomial.coeff_mul_X, ih_top, ih_gt (t.card + 1) (by omega),
        mul_zero, add_zero]
    · rw [Finset.prod_cons, Finset.card_cons, Nat.add_sub_cancel, hcoeff_step]
      have her_a : (Finset.cons a t hat).erase a = t := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_cons]
        exact ⟨fun ⟨hne, h⟩ => h.resolve_left hne,
          fun hy => ⟨fun h => hat (h ▸ hy), Or.inr hy⟩⟩
      rcases t.eq_empty_or_nonempty with rfl | ht_ne
      · simp [P_t]
      · have ht_pos : 1 ≤ t.card := Finset.Nonempty.card_pos ht_ne
        have hsub_idx : t.card = (t.card - 1) + 1 := by omega
        have hX_term : (X * P_t).coeff t.card = P_t.coeff (t.card - 1) := by
          conv_lhs => rw [hsub_idx]
          rw [mul_comm X P_t, Polynomial.coeff_mul_X]
        rw [hX_term, ih_sub ht_ne, ih_top, Finset.sum_cons, her_a]
        have hsum_t :
            ∑ x ∈ t, v x * (∏ α ∈ (Finset.cons a t hat).erase x, u α) =
              u a * ∑ x ∈ t, v x * (∏ α ∈ t.erase x, u α) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxa : x ≠ a := fun h => hat (h ▸ hx)
          have her_eq : (Finset.cons a t hat).erase x = insert a (t.erase x) := by
            ext y
            simp only [Finset.mem_erase, Finset.mem_cons, Finset.mem_insert]
            constructor
            · rintro ⟨hyx, rfl | hyt⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hyx, hyt⟩
            · rintro (rfl | ⟨hyx, hyt⟩)
              · exact ⟨hxa.symm, Or.inl rfl⟩
              · exact ⟨hyx, Or.inr hyt⟩
          have ha_not : a ∉ t.erase x := fun h => hat (Finset.mem_of_mem_erase h)
          rw [her_eq, Finset.prod_insert ha_not]
          ring
        rw [hsum_t]
        ring

set_option maxHeartbeats 600000 in
/-- **Sharp `1 / (n - 2)` Archimedean Julia–Minkowski `SL₂(𝓞 K)` Reduction**:
For every degree `n ≥ 4` and `[K : ℚ] ≤ d_max`, there exists an explicit constant `C_red > 0`
(free of class number and unit regulator) such that for every number field `K` with `[K : ℚ] ≤ d_max`,
every degree-bounded extension `G / K` (`[G : ℚ] ≤ n! * d_max`) over which a globally `𝓞 K`-integral
polynomial `F : K[X]` (`F.natDegree = n`, `binaryFormDiscr n F ≠ 0`) splits, and every `H_cr ≥ 0`
bounding `absoluteLogHeight (fourRootCrossRatio θ₁ θ₂ θ₃ θ₄) ≤ H_cr` across all distinct 4-tuples
of roots of `F` in `G`, there exists `φ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)` such that
every coefficient `j : ℕ` of `F' := binaryFormAct n (φ.1.map (algebraMap (𝓞 K) K)) F` is
`𝓞 K`-integral and satisfies
`absoluteLogHeight (F'.coeff j) ≤ (1 / ((n : ℝ) - 2)) * absoluteLogHeight (binaryFormDiscr n F) + C_red * (Real.log |(NumberField.discr K : ℝ)| + H_cr + 1)`. -/
theorem exists_sl2_archimedean_julia_reduction
    (n : ℕ) (hn4 : 4 ≤ n) (d_max : ℕ) :
    ∃ C_red : ℝ, 0 < C_red ∧
      ∀ {K G : Type u} [Field K] [NumberField K] [Field G] [NumberField G] [Algebra K G],
        Module.finrank ℚ K ≤ d_max →
        Module.finrank ℚ G ≤ n.factorial * d_max →
        ∀ (F : K[X]),
          F.natDegree = n →
          (∀ j : ℕ, ∀ v : FinitePlace K, v (F.coeff j) ≤ 1) →
          binaryFormDiscr n F ≠ 0 →
          (F.map (algebraMap K G)).Splits →
          ∀ {H_cr : ℝ}, 0 ≤ H_cr →
            (∀ {θ₁ θ₂ θ₃ θ₄ : G},
              θ₁ ∈ (F.map (algebraMap K G)).roots.toFinset →
              θ₂ ∈ (F.map (algebraMap K G)).roots.toFinset →
              θ₃ ∈ (F.map (algebraMap K G)).roots.toFinset →
              θ₄ ∈ (F.map (algebraMap K G)).roots.toFinset →
              θ₁ ≠ θ₂ → θ₁ ≠ θ₃ → θ₁ ≠ θ₄ → θ₂ ≠ θ₃ → θ₂ ≠ θ₄ → θ₃ ≠ θ₄ →
              absoluteLogHeight (fourRootCrossRatio θ₁ θ₂ θ₃ θ₄) ≤ H_cr) →
            ∃ φ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K),
              let F' : K[X] := binaryFormAct n (φ.1.map (algebraMap (𝓞 K) K)) F
              (∀ j : ℕ, ∀ v : FinitePlace K, v (F'.coeff j) ≤ 1) ∧
              (∀ j : ℕ,
                absoluteLogHeight (F'.coeff j) ≤
                  (1 / ((n : ℝ) - 2)) * absoluteLogHeight (binaryFormDiscr n F) +
                    C_red * (Real.log |(NumberField.discr K : ℝ)| + H_cr + 1)) := by
  let C_K_const : ℝ :=
    12 * ((d_max + 1 : ℕ) : ℝ) ^ 3 * (Real.log ((16 * (d_max + 1) : ℕ) : ℝ) + 1)
  let C_red : ℝ :=
    4 * (n : ℝ) *
      (Real.log 12 + Real.log (n : ℝ) +
        3 * ((n.factorial * d_max : ℕ) : ℝ) + C_K_const + 1)
  have hn_r4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have h2n2_pos : (0 : ℝ) < 2 * (n : ℝ) - 2 := by linarith
  have hC_K_nn : 0 ≤ C_K_const := by
    dsimp only [C_K_const]
    exact mul_nonneg (by positivity)
      (add_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 16 * (d_max + 1) by omega)))
        zero_le_one)
  have hC_red_pos : 0 < C_red := by
    dsimp only [C_red]
    have h1 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have h3 : 0 ≤ 3 * ((n.factorial * d_max : ℕ) : ℝ) := by positivity
    nlinarith
  refine ⟨C_red, hC_red_pos, ?_⟩
  intro K G _ _ _ _ _ hK_deg hG_deg F hF_deg hF_int hF_discr hsp H_cr hH_cr_nn hcr_le
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : (1 : ℝ) ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    show (1 : ℝ) ≤ |(NumberField.discr K : ℝ)|
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hlog_DK_nn : 0 ≤ Real.log D_K := Real.log_nonneg hDK_ge1
  let Δ : K := binaryFormDiscr n F
  have hΔ_ne : Δ ≠ 0 := hF_discr
  have hH_Δ_nn : 0 ≤ absoluteLogHeight Δ := by
    have h1 : 0 ≤ Height.logHeight₁ Δ := by
      rw [NumberField.logHeight₁_eq Δ]
      exact add_nonneg
        (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
        (finsum_nonneg fun _ => Real.posLog_nonneg)
    rw [logHeight₁_eq_finrank_mul_absoluteLogHeight] at h1
    exact nonneg_of_mul_nonneg_right h1 hd_rpos
  have hcr_sub :
      ∀ {θ₁ θ₂ θ₃ θ₄ : G},
        θ₁ ∈ (F.map (algebraMap K G)).roots.toFinset →
        θ₂ ∈ (F.map (algebraMap K G)).roots.toFinset →
        θ₃ ∈ (F.map (algebraMap K G)).roots.toFinset →
        θ₄ ∈ (F.map (algebraMap K G)).roots.toFinset →
        θ₁ ≠ θ₂ → θ₁ ≠ θ₃ → θ₁ ≠ θ₄ → θ₂ ≠ θ₃ → θ₂ ≠ θ₄ → θ₃ ≠ θ₄ →
        absoluteLogHeight (1 - fourRootCrossRatio θ₁ θ₂ θ₃ θ₄) ≤ H_cr := by
    intro θ₁ θ₂ θ₃ θ₄ h1 h2 h3 h4 h12 h13 h14 h23 h24 h34
    have heq : 1 - fourRootCrossRatio θ₁ θ₂ θ₃ θ₄ = fourRootCrossRatio θ₁ θ₃ θ₂ θ₄ := by
      rw [one_sub_fourRootCrossRatio h14 h23]
      unfold fourRootCrossRatio
      rfl
    rw [heq]
    exact hcr_le h1 h3 h2 h4 h13 h12 h14 h23.symm h34 h24
  obtain ⟨σ_place, A_R, A_C, D_place, hσ_comm, hD_pos, _, hdet_R, hdet_C, hjul_frame⟩ :=
    exists_archimedean_julia_place_frames hn4 hF_deg hF_discr hsp hH_cr_nn hcr_sub
  obtain ⟨μ, K_lat, a_bal₀, a_bal₁, b₀, b₁, φ, hμ_pos, hK_lat_ge1, hlog_K_lat, ha_bal_ne,
      hδ_ne, ha_X, hb_X, hφ0_X, hφ1_X⟩ :=
    exists_sl2_of_place_frames A_R A_C D_place hD_pos hdet_R hdet_C
  let M_cr : ℝ := (Module.finrank ℚ G : ℝ) * H_cr
  have hM_cr_nn : 0 ≤ M_cr := mul_nonneg (Nat.cast_nonneg _) hH_cr_nn
  have hM_cr_le : M_cr ≤ ((n.factorial * d_max : ℕ) : ℝ) * H_cr :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hG_deg) hH_cr_nn
  let C_J : ℝ := 6 * Real.exp (3 * M_cr)
  have hC_J_ge1 : 1 ≤ C_J := by
    dsimp only [C_J]; linarith [Real.one_le_exp (by linarith : 0 ≤ 3 * M_cr)]
  have hlog_C_J : Real.log C_J = Real.log 6 + 3 * M_cr := by
    dsimp only [C_J]
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hlog_K_lat_le : Real.log K_lat ≤ C_K_const * (Real.log D_K + 1) := by
    have hd_le1 : ((d + 1 : ℕ) : ℝ) ^ 3 ≤ ((d_max + 1 : ℕ) : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.add_le_add_right hK_deg 1) 3
    have hlog16_le :
        Real.log ((16 * (d + 1) : ℕ) : ℝ) ≤ Real.log ((16 * (d_max + 1) : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < 16 * (d + 1) by omega))
        (by exact_mod_cast (show 16 * (d + 1) ≤ 16 * (d_max + 1) by omega))
    have hlog16_nn : 0 ≤ Real.log ((16 * (d_max + 1) : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 16 * (d_max + 1) by omega))
    calc
      Real.log K_lat
        ≤ (12 * ((d + 1 : ℕ) : ℝ) ^ 3) *
            (Real.log ((16 * (d + 1) : ℕ) : ℝ) + Real.log D_K + 1) := hlog_K_lat
      _ ≤ (12 * ((d_max + 1 : ℕ) : ℝ) ^ 3) *
            (Real.log ((16 * (d_max + 1) : ℕ) : ℝ) + Real.log D_K + 1) := by
          have hlog16_d : 0 ≤ Real.log ((16 * (d + 1) : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ 16 * (d + 1) by omega))
          exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ ≤ C_K_const * (Real.log D_K + 1) := by
          dsimp only [C_K_const]
          have hprod :
              Real.log ((16 * (d_max + 1) : ℕ) : ℝ) + Real.log D_K + 1 ≤
                (Real.log ((16 * (d_max + 1) : ℕ) + 1) : ℝ) * 0 +
                  (Real.log ((16 * (d_max + 1) : ℕ) : ℝ) + 1) * (Real.log D_K + 1) := by
            nlinarith [mul_nonneg hlog16_nn hlog_DK_nn]
          rw [mul_zero, zero_add] at hprod
          have hm := mul_le_mul_of_nonneg_left hprod
            (show (0 : ℝ) ≤ 12 * ((d_max + 1 : ℕ) : ℝ) ^ 3 by positivity)
          linarith
  let A_φ : Matrix (Fin 2) (Fin 2) K := φ.1.map (algebraMap (𝓞 K) K)
  let F' : K[X] := binaryFormAct n A_φ F
  have hF'_int : ∀ j : ℕ, ∀ v : FinitePlace K, v (F'.coeff j) ≤ 1 := by
    intro j v
    refine GeneralHyperellipticCurve.finitePlace_binaryFormAct_coeff_le_one (fun r s => ?_) (fun i => hF_int i v) j
    dsimp only [A_φ, Matrix.map_apply]
    rw [← RingOfIntegers.coe_eq_algebraMap]
    exact IsSIntegral.ringOfIntegers_coe ∅ (φ.1 r s) v (Finset.notMem_empty v)
  have hposLog_zero_of_le_one : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → Real.posLog r = 0 := by
    intro r hr0 hr1
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg hr0]
    exact hr1
  have hposLog_le_of_le_mul_rpow :
      ∀ {r A s α : ℝ}, 0 ≤ r → r ≤ A * s ^ α → 1 ≤ A → 0 < s → 0 ≤ α →
        Real.posLog r ≤ Real.log A + α * Real.posLog s := by
    intro r A s α hr0 hrs hA1 hs0 hα0
    let s₁ : ℝ := max 1 s
    have hs₁_ge1 : 1 ≤ s₁ := le_max_left 1 s
    have hs₁_pos : 0 < s₁ := zero_lt_one.trans_le hs₁_ge1
    have hr_le : max 1 r ≤ A * s₁ ^ α :=
      max_le (one_le_mul_of_one_le_of_one_le hA1 (Real.one_le_rpow hs₁_ge1 hα0))
        (hrs.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hs0.le (le_max_right 1 s) hα0) (zero_le_one.trans hA1)))
    rw [Real.posLog_eq_log_max_one hr0, Real.posLog_eq_log_max_one hs0.le]
    have h1 := Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 r)) hr_le
    rwa [Real.log_mul (zero_lt_one.trans_le hA1).ne' (Real.rpow_pos_of_pos hs₁_pos _).ne',
      Real.log_rpow hs₁_pos] at h1
  let φ_G := algebraMap K G
  let R := (F.map φ_G).roots.toFinset
  have hsep : F.Separable := separable_of_binaryFormDiscr_ne_zero (by omega) hF_deg hF_discr
  have hnodup : (F.map φ_G).roots.Nodup := Polynomial.nodup_roots hsep.map
  have hcard_R : R.card = n := by
    dsimp only [R]
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsp.natDegree_eq_card_roots,
      (F.natDegree_map_eq_of_injective φ_G.injective).trans hF_deg]
  have hw_eq_σ : ∀ (w : InfinitePlace K) (x : K), ‖σ_place w (φ_G x)‖ = w x := by
    intro w x
    rw [hσ_comm w x, InfinitePlace.norm_embedding_eq]
  -- Bound `Real.log (max 1 (μ⁻¹))` via the auxiliary non-zero algebraic integer `F_aux.coeff n` or `F_aux.coeff (n - 1)`
  have hlog_max_μ_inv :
      Real.log (max 1 (μ⁻¹)) ≤
        (1 / ((2 * (n : ℝ) - 2) * ((n : ℝ) - 2))) * absoluteLogHeight Δ +
          (1 / ((n : ℝ) - 2)) *
            (Real.log (n : ℝ) + (n : ℝ) * Real.log C_J + Real.log K_lat) := by
    by_cases hμ_ge1 : 1 ≤ μ
    · have hinv_le1 : μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ_ge1
      rw [max_eq_left hinv_le1, Real.log_one]
      have h1 : 0 ≤ (1 / ((2 * (n : ℝ) - 2) * ((n : ℝ) - 2))) * absoluteLogHeight Δ :=
        mul_nonneg (div_nonneg zero_le_one (mul_pos h2n2_pos hn2_pos).le) hH_Δ_nn
      have h2 :
          0 ≤ (1 / ((n : ℝ) - 2)) *
            (Real.log (n : ℝ) + (n : ℝ) * Real.log C_J + Real.log K_lat) :=
        mul_nonneg (div_nonneg zero_le_one hn2_pos.le)
          (add_nonneg
            (add_nonneg (Real.log_nonneg (by linarith))
              (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hC_J_ge1)))
            (Real.log_nonneg hK_lat_ge1))
      linarith
    · push Not at hμ_ge1
      have hinv_ge1 : 1 ≤ μ⁻¹ := one_le_inv₀ hμ_pos |>.mpr hμ_ge1.le
      rw [max_eq_right hinv_ge1, Real.log_inv]
      let A_aux : Matrix (Fin 2) (Fin 2) K :=
        !![(a_bal₀ : K), (a_bal₁ : K); (b₀ : K), (b₁ : K)]
      let F_aux : K[X] := binaryFormAct n A_aux F
      have hF_aux_int : ∀ j : ℕ, ∀ v : FinitePlace K, v (F_aux.coeff j) ≤ 1 := by
        intro j v
        refine GeneralHyperellipticCurve.finitePlace_binaryFormAct_coeff_le_one (fun r s => ?_) (fun i => hF_int i v) j
        fin_cases r <;> fin_cases s <;>
          simpa [A_aux] using IsSIntegral.ringOfIntegers_coe ∅ _ v (Finset.notMem_empty v)
      have hlin_aux := binaryFormAct_map_eq_prod_linear_roots hF_deg hsep hsp A_aux
      dsimp only at hlin_aux
      let L₀ : G → G := fun θ => φ_G (a_bal₀ : K) - θ * φ_G (a_bal₁ : K)
      let L₁ : G → G := fun θ => φ_G (b₀ : K) - θ * φ_G (b₁ : K)
      have hP_aux :
          F_aux.map φ_G = C (φ_G (F.coeff n)) * ∏ θ ∈ R, (C (L₀ θ) * X + C (L₁ θ)) := by
        simpa only [F_aux, A_aux, L₀, L₁, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one] using hlin_aux
      obtain ⟨_, htop_prod, hsub_prod⟩ := coeff_top_and_subtop_prod_linear R L₀ L₁
      have hR_ne : R.Nonempty := Finset.card_pos.mp (by rw [hcard_R]; omega)
      have hcoeff_n :
          φ_G (F_aux.coeff n) = φ_G (F.coeff n) * ∏ θ ∈ R, L₀ θ := by
        have hc := congrArg (fun p : G[X] => p.coeff R.card) hP_aux
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, htop_prod, hcard_R] at hc
        exact hc
      have hcoeff_n1 :
          φ_G (F_aux.coeff (n - 1)) =
            φ_G (F.coeff n) * ∑ θ₀ ∈ R, (L₁ θ₀ * ∏ θ ∈ R.erase θ₀, L₀ θ) := by
        have hc := congrArg (fun p : G[X] => p.coeff (R.card - 1)) hP_aux
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, hsub_prod hR_ne, hcard_R] at hc
        exact hc
      have hF0 : F ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hF_deg; omega
      have hbn_ne : F.coeff n ≠ 0 := by
        rw [← hF_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hF0
      have haux_nz : F_aux.coeff n ≠ 0 ∨ F_aux.coeff (n - 1) ≠ 0 := by
        by_cases hall : ∀ θ ∈ R, L₀ θ ≠ 0
        · left
          intro h0
          apply mul_ne_zero ((map_ne_zero φ_G).mpr hbn_ne) (Finset.prod_ne_zero_iff.mpr hall)
          rw [← hcoeff_n, h0, map_zero]
        · right
          push Not at hall
          obtain ⟨θ₁, hθ₁, hL₀_zero⟩ := hall
          have ha₁_ne : φ_G (a_bal₁ : K) ≠ 0 := by
            intro ha1
            have ha0 : φ_G (a_bal₀ : K) = 0 := by
              dsimp only [L₀] at hL₀_zero; rw [ha1, mul_zero, sub_zero] at hL₀_zero; exact hL₀_zero
            have ha0' : a_bal₀ = 0 :=
              Subtype.ext (φ_G.injective (ha0.trans (map_zero φ_G).symm))
            have ha1' : a_bal₁ = 0 :=
              Subtype.ext (φ_G.injective (ha1.trans (map_zero φ_G).symm))
            rcases ha_bal_ne with hne | hne
            · exact hne ha0'
            · exact hne ha1'
          have hL₀_eq_zero_iff : ∀ θ : G, L₀ θ = 0 ↔ θ = θ₁ := by
            intro θ
            constructor
            · intro hθ0
              apply mul_right_cancel₀ ha₁_ne
              dsimp only [L₀] at hθ0 hL₀_zero
              linear_combination -hθ0 + hL₀_zero
            · rintro rfl; exact hL₀_zero
          have hL₁_ne : L₁ θ₁ ≠ 0 := by
            intro hL1
            have hdet0 :
                φ_G (((a_bal₀ * b₁ - a_bal₁ * b₀ : 𝓞 K) : K)) = 0 := by
              push_cast
              simp only [map_sub, map_mul]
              dsimp only [L₀, L₁] at hL₀_zero hL1
              linear_combination φ_G (b₁ : K) * hL₀_zero - φ_G (a_bal₁ : K) * hL1
            apply hδ_ne
            have hK0 : ((a_bal₀ * b₁ - a_bal₁ * b₀ : 𝓞 K) : K) = 0 :=
              φ_G.injective (hdet0.trans (map_zero φ_G).symm)
            exact Subtype.ext hK0
          have hsum_single :
              (∑ θ₀ ∈ R, (L₁ θ₀ * ∏ θ ∈ R.erase θ₀, L₀ θ)) =
                L₁ θ₁ * ∏ θ ∈ R.erase θ₁, L₀ θ := by
            refine Finset.sum_eq_single θ₁ (fun θ₀ hθ₀ hne => ?_)
              (fun hnot => (hnot hθ₁).elim)
            have hθ₁_er : θ₁ ∈ R.erase θ₀ := Finset.mem_erase.mpr ⟨hne.symm, hθ₁⟩
            rw [← Finset.mul_prod_erase (R.erase θ₀) L₀ hθ₁_er, hL₀_zero, zero_mul, mul_zero]
          have hprod_er_ne : (∏ θ ∈ R.erase θ₁, L₀ θ) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun θ hθ h0 =>
              (Finset.mem_erase.mp hθ).1 ((hL₀_eq_zero_iff θ).mp h0)
          intro h0
          apply mul_ne_zero ((map_ne_zero φ_G).mpr hbn_ne)
            (mul_ne_zero hL₁_ne hprod_er_ne)
          rw [← hsum_single, ← hcoeff_n1, h0, map_zero]
      -- Bound both `w (F_aux.coeff n)` and `w (F_aux.coeff (n - 1))` uniformly at every `w`
      have hw_aux_bound :
          ∀ (w : InfinitePlace K) (c : K),
            (c = F_aux.coeff n ∨ c = F_aux.coeff (n - 1)) →
              w c ≤
                ((n : ℝ) * C_J ^ n * K_lat) *
                  (w Δ) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) *
                  μ ^ (n - 2) := by
        intro w c hc_choice
        let abv_w : G → ℝ := fun z => ‖σ_place w z‖
        have habv_w : IsMulPlaceNorm abv_w :=
          IsMulPlaceNorm.of_ringHom_normedField (σ_place w)
        have hL₀_bd :
            ∀ θ ∈ R, abv_w (L₀ θ) ≤ juliaRootScale abv_w n F θ * (C_J * μ) := by
          intro θ hθ
          have ht_pos : 0 < juliaRootScale abv_w n F θ :=
            juliaRootScale_pos habv_w (by omega) hF_deg hF_discr hsp hθ
          have hj := hjul_frame w (a_bal₀ : K) (a_bal₁ : K) θ hθ
          have hle : abv_w (L₀ θ) / juliaRootScale abv_w n F θ ≤ C_J * μ :=
            hj.trans (mul_le_mul_of_nonneg_left (ha_X w) (zero_le_one.trans hC_J_ge1))
          rw [mul_comm (juliaRootScale abv_w n F θ)]
          exact (div_le_iff₀ ht_pos).mp hle
        have hL₁_bd :
            ∀ θ ∈ R, abv_w (L₁ θ) ≤ juliaRootScale abv_w n F θ * (C_J * K_lat * μ⁻¹) := by
          intro θ hθ
          have ht_pos : 0 < juliaRootScale abv_w n F θ :=
            juliaRootScale_pos habv_w (by omega) hF_deg hF_discr hsp hθ
          have hj := hjul_frame w (b₀ : K) (b₁ : K) θ hθ
          have hX_b :
              frameNormAtPlace A_R A_C D_place w (b₀ : K) (b₁ : K) ≤ K_lat * μ⁻¹ := by
            have hb := hb_X w
            rwa [max_eq_right hinv_ge1] at hb
          have hle : abv_w (L₁ θ) / juliaRootScale abv_w n F θ ≤ C_J * K_lat * μ⁻¹ := by
            calc
              abv_w (L₁ θ) / juliaRootScale abv_w n F θ
                ≤ C_J * frameNormAtPlace A_R A_C D_place w (b₀ : K) (b₁ : K) := hj
              _ ≤ C_J * (K_lat * μ⁻¹) :=
                  mul_le_mul_of_nonneg_left hX_b (zero_le_one.trans hC_J_ge1)
              _ = C_J * K_lat * μ⁻¹ := by ring
          rw [mul_comm (juliaRootScale abv_w n F θ)]
          exact (div_le_iff₀ ht_pos).mp hle
        have hprod_jul :
            abv_w (φ_G (F.coeff n)) * (∏ θ ∈ R, juliaRootScale abv_w n F θ) =
              (w Δ) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) := by
          have hid := mul_prod_juliaRootScale_eq habv_w (by omega) hF_deg hF_discr hsp
          change abv_w (φ_G (F.coeff n)) * (∏ θ ∈ R, juliaRootScale abv_w n F θ) =
            (‖σ_place w (φ_G Δ)‖) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) at hid
          rwa [hw_eq_σ w Δ] at hid
        rcases hc_choice with rfl | rfl
        · rw [← hw_eq_σ w (F_aux.coeff n), hcoeff_n]
          change abv_w (φ_G (F.coeff n) * ∏ θ ∈ R, L₀ θ) ≤ _
          rw [habv_w.map_mul, habv_w.map_prod]
          have h1 :
              (∏ θ ∈ R, abv_w (L₀ θ)) ≤
                (∏ θ ∈ R, juliaRootScale abv_w n F θ) * (C_J ^ n * μ ^ n) := by
            have hp :
                (∏ θ ∈ R, abv_w (L₀ θ)) ≤
                  ∏ θ ∈ R, (juliaRootScale abv_w n F θ * (C_J * μ)) :=
              Finset.prod_le_prod₀ (fun _ _ => habv_w.nonneg _) hL₀_bd
            rwa [Finset.prod_mul_distrib, Finset.prod_const, hcard_R, mul_pow] at hp
          have hμ_pow : μ ^ n ≤ μ ^ (n - 2) :=
            pow_le_pow_of_le_one hμ_pos.le hμ_ge1.le (by omega)
          have hnK_ge1 : (1 : ℝ) ≤ (n : ℝ) * K_lat :=
            one_le_mul_of_one_le_of_one_le (by linarith) hK_lat_ge1
          calc
            abv_w (φ_G (F.coeff n)) * (∏ θ ∈ R, abv_w (L₀ θ))
              ≤ abv_w (φ_G (F.coeff n)) *
                  ((∏ θ ∈ R, juliaRootScale abv_w n F θ) * (C_J ^ n * μ ^ n)) :=
                mul_le_mul_of_nonneg_left h1 (habv_w.nonneg _)
            _ = (abv_w (φ_G (F.coeff n)) * ∏ θ ∈ R, juliaRootScale abv_w n F θ) *
                  C_J ^ n * μ ^ n := by ring
            _ = (w Δ) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) * C_J ^ n * μ ^ n := by rw [hprod_jul]
            _ ≤ ((n : ℝ) * K_lat) *
                  ((w Δ) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) * C_J ^ n * μ ^ (n - 2)) := by
                have hwΔ_nn : 0 ≤ (w Δ) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) :=
                  Real.rpow_nonneg (apply_nonneg w Δ) _
                have hCJ_nn : 0 ≤ C_J ^ n := pow_nonneg (zero_le_one.trans hC_J_ge1) _
                have hstep :
                    (w Δ) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) * C_J ^ n * μ ^ n ≤
                      (w Δ) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) * C_J ^ n * μ ^ (n - 2) :=
                  mul_le_mul_of_nonneg_left hμ_pow (mul_nonneg hwΔ_nn hCJ_nn)
                exact hstep.trans
                  (le_mul_of_one_le_left
                    (mul_nonneg (mul_nonneg hwΔ_nn hCJ_nn) (pow_nonneg hμ_pos.le _)) hnK_ge1)
            _ = ((n : ℝ) * C_J ^ n * K_lat) *
                  (w Δ) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) * μ ^ (n - 2) := by ring
        · rw [← hw_eq_σ w (F_aux.coeff (n - 1)), hcoeff_n1]
          change abv_w (φ_G (F.coeff n) * ∑ θ₀ ∈ R, (L₁ θ₀ * ∏ θ ∈ R.erase θ₀, L₀ θ)) ≤ _
          rw [habv_w.map_mul]
          have hsum_le :
              abv_w (∑ θ₀ ∈ R, (L₁ θ₀ * ∏ θ ∈ R.erase θ₀, L₀ θ)) ≤
                (n : ℝ) * ((∏ θ ∈ R, juliaRootScale abv_w n F θ) *
                  (C_J ^ n * K_lat * μ ^ (n - 2))) := by
            have htri :
                abv_w (∑ θ₀ ∈ R, (L₁ θ₀ * ∏ θ ∈ R.erase θ₀, L₀ θ)) ≤
                  ∑ θ₀ ∈ R, abv_w (L₁ θ₀ * ∏ θ ∈ R.erase θ₀, L₀ θ) := by
              dsimp only [abv_w]
              rw [map_sum]
              exact norm_sum_le R fun θ₀ => σ_place w (L₁ θ₀ * ∏ θ ∈ R.erase θ₀, L₀ θ)
            have hper :
                ∀ θ₀ ∈ R,
                  abv_w (L₁ θ₀ * ∏ θ ∈ R.erase θ₀, L₀ θ) ≤
                    (∏ θ ∈ R, juliaRootScale abv_w n F θ) *
                      (C_J ^ n * K_lat * μ ^ (n - 2)) := by
              intro θ₀ hθ₀
              rw [habv_w.map_mul, habv_w.map_prod]
              have hcard_er : (R.erase θ₀).card = n - 1 := by
                rw [Finset.card_erase_of_mem hθ₀, hcard_R]
              have hp_er :
                  (∏ θ ∈ R.erase θ₀, abv_w (L₀ θ)) ≤
                    (∏ θ ∈ R.erase θ₀, juliaRootScale abv_w n F θ) *
                      (C_J ^ (n - 1) * μ ^ (n - 1)) := by
                have hp :
                    (∏ θ ∈ R.erase θ₀, abv_w (L₀ θ)) ≤
                      ∏ θ ∈ R.erase θ₀, (juliaRootScale abv_w n F θ * (C_J * μ)) :=
                  Finset.prod_le_prod₀ (fun _ _ => habv_w.nonneg _)
                    fun θ hθ => hL₀_bd θ (Finset.mem_of_mem_erase hθ)
                rwa [Finset.prod_mul_distrib, Finset.prod_const, hcard_er, mul_pow] at hp
              have hmul1 :
                  abv_w (L₁ θ₀) * (∏ θ ∈ R.erase θ₀, abv_w (L₀ θ)) ≤
                    (juliaRootScale abv_w n F θ₀ * (C_J * K_lat * μ⁻¹)) *
                      ((∏ θ ∈ R.erase θ₀, juliaRootScale abv_w n F θ) *
                        (C_J ^ (n - 1) * μ ^ (n - 1))) :=
                mul_le_mul (hL₁_bd θ₀ hθ₀) hp_er
                  (Finset.prod_nonneg fun _ _ => habv_w.nonneg _)
                  (mul_nonneg
                    (juliaRootScale_pos habv_w (by omega) hF_deg hF_discr hsp hθ₀).le
                    (mul_nonneg (mul_nonneg (zero_le_one.trans hC_J_ge1)
                      (zero_le_one.trans hK_lat_ge1)) (inv_nonneg.mpr hμ_pos.le)))
              have hjul_split :
                  juliaRootScale abv_w n F θ₀ *
                      (∏ θ ∈ R.erase θ₀, juliaRootScale abv_w n F θ) =
                    ∏ θ ∈ R, juliaRootScale abv_w n F θ :=
                Finset.mul_prod_erase R _ hθ₀
              have hC_pow : C_J * C_J ^ (n - 1) = C_J ^ n := by
                rw [← pow_succ', show n - 1 + 1 = n by omega]
              have hμ_cancel : μ⁻¹ * μ ^ (n - 1) = μ ^ (n - 2) := by
                have hn1 : n - 1 = (n - 2) + 1 := by omega
                rw [hn1, pow_succ', ← mul_assoc, inv_mul_cancel₀ hμ_pos.ne', one_mul]
              refine hmul1.trans_eq ?_
              calc
                (juliaRootScale abv_w n F θ₀ * (C_J * K_lat * μ⁻¹)) *
                    ((∏ θ ∈ R.erase θ₀, juliaRootScale abv_w n F θ) *
                      (C_J ^ (n - 1) * μ ^ (n - 1)))
                  = (juliaRootScale abv_w n F θ₀ *
                        ∏ θ ∈ R.erase θ₀, juliaRootScale abv_w n F θ) *
                      ((C_J * C_J ^ (n - 1)) * K_lat * (μ⁻¹ * μ ^ (n - 1))) := by ring
                _ = (∏ θ ∈ R, juliaRootScale abv_w n F θ) *
                      (C_J ^ n * K_lat * μ ^ (n - 2)) := by
                    rw [hjul_split, hC_pow, hμ_cancel]
            calc
              abv_w (∑ θ₀ ∈ R, (L₁ θ₀ * ∏ θ ∈ R.erase θ₀, L₀ θ))
                ≤ ∑ _θ₀ ∈ R,
                    (∏ θ ∈ R, juliaRootScale abv_w n F θ) *
                      (C_J ^ n * K_lat * μ ^ (n - 2)) :=
                  htri.trans (Finset.sum_le_sum hper)
              _ = (n : ℝ) * ((∏ θ ∈ R, juliaRootScale abv_w n F θ) *
                    (C_J ^ n * K_lat * μ ^ (n - 2))) := by
                  rw [Finset.sum_const, hcard_R, nsmul_eq_mul]
          calc
            abv_w (φ_G (F.coeff n)) *
                abv_w (∑ θ₀ ∈ R, (L₁ θ₀ * ∏ θ ∈ R.erase θ₀, L₀ θ))
              ≤ abv_w (φ_G (F.coeff n)) *
                  ((n : ℝ) * ((∏ θ ∈ R, juliaRootScale abv_w n F θ) *
                    (C_J ^ n * K_lat * μ ^ (n - 2)))) :=
                mul_le_mul_of_nonneg_left hsum_le (habv_w.nonneg _)
            _ = (n : ℝ) * C_J ^ n * K_lat *
                  (abv_w (φ_G (F.coeff n)) * ∏ θ ∈ R, juliaRootScale abv_w n F θ) *
                  μ ^ (n - 2) := by ring
            _ = ((n : ℝ) * C_J ^ n * K_lat) *
                  (w Δ) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) * μ ^ (n - 2) := by
                rw [hprod_jul]
      obtain ⟨c_nz, hc_choice, hc_nz, hc_int⟩ :
          ∃ c : K, (c = F_aux.coeff n ∨ c = F_aux.coeff (n - 1)) ∧ c ≠ 0 ∧
            ∀ v : FinitePlace K, v c ≤ 1 := by
        rcases haux_nz with hn_ne | hn1_ne
        · exact ⟨F_aux.coeff n, Or.inl rfl, hn_ne, fun v => hF_aux_int n v⟩
        · exact ⟨F_aux.coeff (n - 1), Or.inr rfl, hn1_ne, fun v => hF_aux_int (n - 1) v⟩
      have hpf := NumberField.prod_abs_eq_one hc_nz
      have hsupp :
          (fun v : FinitePlace K => v c_nz).mulSupport ⊆
            (sUnitSupport c_nz hc_nz : Set (FinitePlace K)) :=
        fun v hv => (mem_sUnitSupport_iff hc_nz v).mpr hv
      rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hpf
      have hfin_le1 : (∏ v ∈ sUnitSupport c_nz hc_nz, v c_nz) ≤ 1 :=
        Finset.prod_le_one₀ (fun v _ => apply_nonneg v c_nz) (fun v _ => hc_int v)
      have hinf_ge1 : (1 : ℝ) ≤ ∏ w : InfinitePlace K, w c_nz ^ w.mult := by
        have h1 :
            (∏ w : InfinitePlace K, w c_nz ^ w.mult) *
              (∏ v ∈ sUnitSupport c_nz hc_nz, v c_nz) ≤
              (∏ w : InfinitePlace K, w c_nz ^ w.mult) * 1 :=
          mul_le_mul_of_nonneg_left hfin_le1
            (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w c_nz) _)
        linarith [hpf, h1]
      have hlog_sum_nn :
          0 ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w c_nz) := by
        have hlog1 := Real.log_nonneg hinf_ge1
        rw [Real.log_prod fun w _ =>
          pow_ne_zero _ (InfinitePlace.pos_iff.mpr hc_nz).ne'] at hlog1
        refine hlog1.trans_eq ?_
        exact Finset.sum_congr rfl fun w _ => Real.log_pow _ _
      have hper_w_log :
          ∀ w : InfinitePlace K,
            Real.log (w c_nz) ≤
              (Real.log (n : ℝ) + (n : ℝ) * Real.log C_J + Real.log K_lat) +
                (1 / (2 * (n : ℝ) - 2)) * Real.posLog (w Δ) +
                ((n : ℝ) - 2) * Real.log μ := by
        intro w
        have hwc_pos : 0 < w c_nz := InfinitePlace.pos_iff.mpr hc_nz
        have hwΔ_pos : 0 < w Δ := InfinitePlace.pos_iff.mpr hΔ_ne
        have hlog_bd := Real.log_le_log hwc_pos (hw_aux_bound w c_nz hc_choice)
        rw [Real.log_mul (by positivity) (pow_pos hμ_pos _).ne',
          Real.log_mul (by positivity) (Real.rpow_pos_of_pos hwΔ_pos _).ne',
          Real.log_mul (by positivity) (zero_lt_one.trans_le hK_lat_ge1).ne',
          Real.log_mul (by positivity) (pow_pos (zero_lt_one.trans_le hC_J_ge1) _).ne',
          Real.log_pow, Real.log_rpow hwΔ_pos, Real.log_pow,
          Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at hlog_bd
        have hlog_le_pos : Real.log (w Δ) ≤ Real.posLog (w Δ) := by
          rw [Real.posLog_eq_log_max_one hwΔ_pos.le]
          exact Real.log_le_log hwΔ_pos (le_max_right 1 _)
        have hstep :
            (1 / (2 * (n : ℝ) - 2)) * Real.log (w Δ) ≤
              (1 / (2 * (n : ℝ) - 2)) * Real.posLog (w Δ) :=
          mul_le_mul_of_nonneg_left hlog_le_pos (div_nonneg zero_le_one h2n2_pos.le)
        linarith
      have hsum_upper :
          (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w c_nz)) ≤
            (d : ℝ) * (Real.log (n : ℝ) + (n : ℝ) * Real.log C_J + Real.log K_lat) +
              (1 / (2 * (n : ℝ) - 2)) * ((d : ℝ) * absoluteLogHeight Δ) +
              (d : ℝ) * (((n : ℝ) - 2) * Real.log μ) := by
        have hs1 :=
          Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) =>
            mul_le_mul_of_nonneg_left (hper_w_log w) (Nat.cast_nonneg w.mult)
        have hsum_mr : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (d : ℝ) := by
          exact_mod_cast (InfinitePlace.sum_mult_eq (K := K))
        have hΔ_sum :
            (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w Δ)) ≤
              (d : ℝ) * absoluteLogHeight Δ := by
          rw [← logHeight₁_eq_finrank_mul_absoluteLogHeight, NumberField.logHeight₁_eq Δ]
          exact le_add_of_nonneg_right (finsum_nonneg fun _ => Real.posLog_nonneg)
        have hrw :
            (∑ w : InfinitePlace K,
                (w.mult : ℝ) *
                  ((Real.log (n : ℝ) + (n : ℝ) * Real.log C_J + Real.log K_lat) +
                    (1 / (2 * (n : ℝ) - 2)) * Real.posLog (w Δ) +
                    ((n : ℝ) - 2) * Real.log μ)) =
              (d : ℝ) * (Real.log (n : ℝ) + (n : ℝ) * Real.log C_J + Real.log K_lat) +
                (1 / (2 * (n : ℝ) - 2)) *
                  (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w Δ)) +
                (d : ℝ) * (((n : ℝ) - 2) * Real.log μ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          have hmid :
              (∑ x : InfinitePlace K,
                  (x.mult : ℝ) * (1 / (2 * (n : ℝ) - 2) * Real.posLog (x Δ))) =
                1 / (2 * (n : ℝ) - 2) *
                  ∑ x : InfinitePlace K, (x.mult : ℝ) * Real.posLog (x Δ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
          rw [hsum_mr, hmid]
        rw [hrw] at hs1
        have hΔ_mul := mul_le_mul_of_nonneg_left hΔ_sum (div_nonneg zero_le_one h2n2_pos.le)
        linarith
      have hcomb := hlog_sum_nn.trans hsum_upper
      have hd_cancel :
          0 ≤ (Real.log (n : ℝ) + (n : ℝ) * Real.log C_J + Real.log K_lat) +
                (1 / (2 * (n : ℝ) - 2)) * absoluteLogHeight Δ +
                ((n : ℝ) - 2) * Real.log μ := by
        apply nonneg_of_mul_nonneg_right _ hd_rpos
        linarith
      apply le_of_mul_le_mul_left _ hn2_pos
      have hrhs_mul :
          ((n : ℝ) - 2) *
              ((1 / ((2 * (n : ℝ) - 2) * ((n : ℝ) - 2))) * absoluteLogHeight Δ +
                (1 / ((n : ℝ) - 2)) *
                  (Real.log (n : ℝ) + (n : ℝ) * Real.log C_J + Real.log K_lat)) =
            (1 / (2 * (n : ℝ) - 2)) * absoluteLogHeight Δ +
              (Real.log (n : ℝ) + (n : ℝ) * Real.log C_J + Real.log K_lat) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc,
          mul_one_div ((n : ℝ) - 2),
          mul_one_div ((n : ℝ) - 2),
          div_self hn2_pos.ne', one_mul]
        have h1 : ((n : ℝ) - 2) / ((2 * (n : ℝ) - 2) * ((n : ℝ) - 2)) =
            1 / (2 * (n : ℝ) - 2) := by
          rw [mul_comm (2 * (n : ℝ) - 2) ((n : ℝ) - 2),
            div_mul_eq_div_div, div_self hn2_pos.ne']
        rw [h1]
      linarith
  -- Conclude for `φ` and every `j : ℕ`
  refine ⟨φ, hF'_int, fun j => ?_⟩
  let M_φ : ℝ := C_J * K_lat * max 1 (μ⁻¹)
  have hM_φ_ge1 : 1 ≤ M_φ :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hC_J_ge1 hK_lat_ge1)
      (le_max_left 1 _)
  have hw_F'_bd :
      ∀ w : InfinitePlace K,
        w (F'.coeff j) ≤
          ((2 * M_φ) ^ n) * (w Δ) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) := by
    intro w
    let abv_w : G → ℝ := fun z => ‖σ_place w z‖
    have habv_w : IsMulPlaceNorm abv_w :=
      IsMulPlaceNorm.of_ringHom_normedField (σ_place w)
    have hadd_w : ∀ x y : G, abv_w (x + y) ≤ abv_w x + abv_w y := fun x y => by
      dsimp only [abv_w]; rw [map_add]; exact norm_add_le _ _
    have hrow0 :
        ∀ θ ∈ R,
          abv_w (φ_G (A_φ 0 0) - θ * φ_G (A_φ 0 1)) / juliaRootScale abv_w n F θ ≤ M_φ := by
      intro θ hθ
      have hj := hjul_frame w (A_φ 0 0) (A_φ 0 1) θ hθ
      have hX0 :
          frameNormAtPlace A_R A_C D_place w (A_φ 0 0) (A_φ 0 1) ≤
            K_lat * max 1 (μ⁻¹) := by
        simpa only [A_φ, Matrix.map_apply, ← RingOfIntegers.coe_eq_algebraMap] using hφ0_X w
      calc
        abv_w (φ_G (A_φ 0 0) - θ * φ_G (A_φ 0 1)) / juliaRootScale abv_w n F θ
          ≤ C_J * frameNormAtPlace A_R A_C D_place w (A_φ 0 0) (A_φ 0 1) := hj
        _ ≤ C_J * (K_lat * max 1 (μ⁻¹)) :=
            mul_le_mul_of_nonneg_left hX0 (zero_le_one.trans hC_J_ge1)
        _ = M_φ := by dsimp only [M_φ]; ring
    have hrow1 :
        ∀ θ ∈ R,
          abv_w (φ_G (A_φ 1 0) - θ * φ_G (A_φ 1 1)) / juliaRootScale abv_w n F θ ≤ M_φ := by
      intro θ hθ
      have hj := hjul_frame w (A_φ 1 0) (A_φ 1 1) θ hθ
      have hX1 :
          frameNormAtPlace A_R A_C D_place w (A_φ 1 0) (A_φ 1 1) ≤
            K_lat * max 1 (μ⁻¹) := by
        simpa only [A_φ, Matrix.map_apply, ← RingOfIntegers.coe_eq_algebraMap] using hφ1_X w
      calc
        abv_w (φ_G (A_φ 1 0) - θ * φ_G (A_φ 1 1)) / juliaRootScale abv_w n F θ
          ≤ C_J * frameNormAtPlace A_R A_C D_place w (A_φ 1 0) (A_φ 1 1) := hj
        _ ≤ C_J * (K_lat * max 1 (μ⁻¹)) :=
            mul_le_mul_of_nonneg_left hX1 (zero_le_one.trans hC_J_ge1)
        _ = M_φ := by dsimp only [M_φ]; ring
    have hjul_coeff :=
      abv_binaryFormAct_coeff_le_of_julia_arch habv_w hadd_w (by omega) hF_deg hF_discr hsp
        A_φ (zero_le_one.trans hM_φ_ge1) hrow0 hrow1 j
    change ‖σ_place w (φ_G (F'.coeff j))‖ ≤
      (2 : ℝ) ^ n * (‖σ_place w (φ_G Δ)‖) ^ ((1 : ℝ) / (2 * (n : ℝ) - 2)) * M_φ ^ n at hjul_coeff
    rw [hw_eq_σ w (F'.coeff j), hw_eq_σ w Δ] at hjul_coeff
    refine hjul_coeff.trans_eq ?_
    rw [mul_pow 2 M_φ]; ring
  have hheight_step :
      absoluteLogHeight (F'.coeff j) ≤
        (1 / (2 * (n : ℝ) - 2)) * absoluteLogHeight Δ +
          (n : ℝ) * (Real.log 2 + Real.log C_J + Real.log K_lat) +
          (n : ℝ) * Real.log (max 1 (μ⁻¹)) := by
    have h2M_ge1 : 1 ≤ (2 * M_φ) ^ n :=
      one_le_pow₀ (by linarith [hM_φ_ge1])
    have hper_w :
        ∀ w : InfinitePlace K,
          Real.posLog (w (F'.coeff j)) ≤
            Real.log ((2 * M_φ) ^ n) +
              (1 / (2 * (n : ℝ) - 2)) * Real.posLog (w Δ) := fun w =>
      hposLog_le_of_le_mul_rpow (apply_nonneg w _) (hw_F'_bd w) h2M_ge1
        (InfinitePlace.pos_iff.mpr hΔ_ne) (div_nonneg zero_le_one h2n2_pos.le)
    have hfin_zero : (∑ᶠ v : FinitePlace K, Real.posLog (v (F'.coeff j))) = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun v =>
        hposLog_zero_of_le_one (apply_nonneg v _) (hF'_int j v)
    have hd_h :
        (d : ℝ) * absoluteLogHeight (F'.coeff j) =
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (F'.coeff j)) := by
      rw [← logHeight₁_eq_finrank_mul_absoluteLogHeight, NumberField.logHeight₁_eq,
        hfin_zero, add_zero]
    have hsum_le :=
      Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hper_w w) (Nat.cast_nonneg w.mult)
    rw [← hd_h] at hsum_le
    have hsum_mr : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (d : ℝ) := by
      exact_mod_cast (InfinitePlace.sum_mult_eq (K := K))
    have hrw_rhs :
        (∑ w : InfinitePlace K,
            (w.mult : ℝ) *
              (Real.log ((2 * M_φ) ^ n) +
                (1 / (2 * (n : ℝ) - 2)) * Real.posLog (w Δ))) =
          (d : ℝ) * Real.log ((2 * M_φ) ^ n) +
            (1 / (2 * (n : ℝ) - 2)) *
              ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w Δ) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hsum_mr]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrw_rhs] at hsum_le
    have hΔ_sum :
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w Δ)) ≤
          (d : ℝ) * absoluteLogHeight Δ := by
      rw [← logHeight₁_eq_finrank_mul_absoluteLogHeight, NumberField.logHeight₁_eq Δ]
      exact le_add_of_nonneg_right (finsum_nonneg fun _ => Real.posLog_nonneg)
    have hΔ_mul := mul_le_mul_of_nonneg_left hΔ_sum (div_nonneg zero_le_one h2n2_pos.le)
    have hcomb :
        (d : ℝ) * absoluteLogHeight (F'.coeff j) ≤
          (d : ℝ) * Real.log ((2 * M_φ) ^ n) +
            (1 / (2 * (n : ℝ) - 2)) * ((d : ℝ) * absoluteLogHeight Δ) := by
      linarith
    have hdiv_d :
        absoluteLogHeight (F'.coeff j) ≤
          Real.log ((2 * M_φ) ^ n) + (1 / (2 * (n : ℝ) - 2)) * absoluteLogHeight Δ := by
      apply le_of_mul_le_mul_left _ hd_rpos
      linarith
    have hlog_exp :
        Real.log ((2 * M_φ) ^ n) =
          (n : ℝ) * (Real.log 2 + Real.log C_J + Real.log K_lat) +
            (n : ℝ) * Real.log (max 1 (μ⁻¹)) := by
      dsimp only [M_φ]
      rw [Real.log_pow,
        Real.log_mul (by norm_num) (zero_lt_one.trans_le hM_φ_ge1).ne',
        Real.log_mul (by positivity) (zero_lt_one.trans_le (le_max_left 1 _)).ne',
        Real.log_mul (zero_lt_one.trans_le hC_J_ge1).ne'
          (zero_lt_one.trans_le hK_lat_ge1).ne']
      ring
    linarith
  -- Combine `1 / (2n - 2) + n / ((2n - 2)(n - 2)) = 1 / (n - 2)` and bound the additive error by `C_red * (log D_K + H_cr + 1)`
  have hmul_max :
      (n : ℝ) * Real.log (max 1 (μ⁻¹)) ≤
        ((n : ℝ) / ((2 * (n : ℝ) - 2) * ((n : ℝ) - 2))) * absoluteLogHeight Δ +
          ((n : ℝ) / ((n : ℝ) - 2)) *
            (Real.log (n : ℝ) + (n : ℝ) * Real.log C_J + Real.log K_lat) := by
    have hm := mul_le_mul_of_nonneg_left hlog_max_μ_inv (Nat.cast_nonneg n)
    refine hm.trans_eq ?_
    ring
  have hexp_exact :
      1 / (2 * (n : ℝ) - 2) + (n : ℝ) / ((2 * (n : ℝ) - 2) * ((n : ℝ) - 2)) =
        1 / ((n : ℝ) - 2) := by
    apply mul_right_cancel₀ (mul_ne_zero h2n2_pos.ne' hn2_pos.ne')
    rw [add_mul, div_mul_cancel₀ _ (mul_ne_zero h2n2_pos.ne' hn2_pos.ne'),
      one_div_mul_eq_div, mul_div_cancel_left₀ _ h2n2_pos.ne',
      one_div_mul_eq_div, mul_div_cancel_right₀ _ hn2_pos.ne']
    ring
  have hratio_le2 : (n : ℝ) / ((n : ℝ) - 2) ≤ 2 := by
    rw [div_le_iff₀ hn2_pos]; linarith
  have hsum_err_nn :
      0 ≤ Real.log (n : ℝ) + (n : ℝ) * Real.log C_J + Real.log K_lat :=
    add_nonneg
      (add_nonneg (Real.log_nonneg (by linarith))
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hC_J_ge1)))
      (Real.log_nonneg hK_lat_ge1)
  have herr_le :
      (n : ℝ) * (Real.log 2 + Real.log C_J + Real.log K_lat) +
          ((n : ℝ) / ((n : ℝ) - 2)) *
            (Real.log (n : ℝ) + (n : ℝ) * Real.log C_J + Real.log K_lat) ≤
        C_red * (Real.log D_K + H_cr + 1) := by
    have hstep1 :
        ((n : ℝ) / ((n : ℝ) - 2)) *
            (Real.log (n : ℝ) + (n : ℝ) * Real.log C_J + Real.log K_lat) ≤
          2 * (Real.log (n : ℝ) + (n : ℝ) * Real.log C_J + Real.log K_lat) :=
      mul_le_mul_of_nonneg_right hratio_le2 hsum_err_nn
    have hlog6_le12 : Real.log 6 ≤ Real.log 12 :=
      Real.log_le_log (by norm_num) (by norm_num)
    have hlog2_le12 : Real.log 2 ≤ Real.log 12 :=
      Real.log_le_log (by norm_num) (by norm_num)
    have hCJ_bound :
        3 * (n : ℝ) * Real.log C_J ≤
          3 * (n : ℝ) * Real.log 12 +
            (3 * (n : ℝ) * (3 * ((n.factorial * d_max : ℕ) : ℝ))) * H_cr := by
      have h1 : Real.log C_J ≤ Real.log 12 + 3 * ((n.factorial * d_max : ℕ) : ℝ) * H_cr := by
        rw [hlog_C_J]; linarith [hM_cr_le]
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 3 * (n : ℝ) by linarith)
      linarith
    have hK_bound :
        ((n : ℝ) + 2) * Real.log K_lat ≤
          (4 * (n : ℝ) * C_K_const) * (Real.log D_K + 1) := by
      have hn_le : (n : ℝ) + 2 ≤ 4 * (n : ℝ) := by linarith
      have h1 := mul_le_mul_of_nonneg_left hlog_K_lat_le (show (0 : ℝ) ≤ (n : ℝ) + 2 by linarith)
      have h2 : ((n : ℝ) + 2) * (C_K_const * (Real.log D_K + 1)) ≤
          (4 * (n : ℝ)) * (C_K_const * (Real.log D_K + 1)) :=
        mul_le_mul_of_nonneg_right hn_le (mul_nonneg hC_K_nn (by linarith))
      linarith
    have hlog2_n : (n : ℝ) * Real.log 2 ≤ (n : ℝ) * Real.log 12 :=
      mul_le_mul_of_nonneg_left hlog2_le12 (by linarith)
    have hlogn_n : 2 * Real.log (n : ℝ) ≤ 4 * (n : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by linarith))
    have hrhs_expand :
        (4 * (n : ℝ) * Real.log 12 + 4 * (n : ℝ) * Real.log (n : ℝ) + 4 * (n : ℝ) * 1) +
          (4 * (n : ℝ) * (3 * ((n.factorial * d_max : ℕ) : ℝ))) * H_cr +
          (4 * (n : ℝ) * C_K_const) * (Real.log D_K + 1) ≤
        C_red * (Real.log D_K + H_cr + 1) := by
      dsimp only [C_red]
      have ha_nn : 0 ≤ 4 * (n : ℝ) * (Real.log 12 + Real.log (n : ℝ) + 1) :=
        mul_nonneg (by linarith)
          (add_nonneg (add_nonneg (Real.log_nonneg (by norm_num))
            (Real.log_nonneg (by linarith))) zero_le_one)
      have hb_nn : 0 ≤ 4 * (n : ℝ) * (3 * ((n.factorial * d_max : ℕ) : ℝ)) := by positivity
      have hc_nn : 0 ≤ 4 * (n : ℝ) * C_K_const := mul_nonneg (by linarith) hC_K_nn
      have hDK_H_nn : 0 ≤ Real.log D_K + H_cr := add_nonneg hlog_DK_nn hH_cr_nn
      have hDK_1_nn : 0 ≤ Real.log D_K + 1 := by linarith
      have ht1 :
          4 * (n : ℝ) * (Real.log 12 + Real.log (n : ℝ) + 1) * 1 ≤
            4 * (n : ℝ) * (Real.log 12 + Real.log (n : ℝ) + 1) *
              (Real.log D_K + H_cr + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) ha_nn
      have ht2 :
          4 * (n : ℝ) * (3 * ((n.factorial * d_max : ℕ) : ℝ)) * H_cr ≤
            4 * (n : ℝ) * (3 * ((n.factorial * d_max : ℕ) : ℝ)) *
              (Real.log D_K + H_cr + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hb_nn
      have ht3 :
          4 * (n : ℝ) * C_K_const * (Real.log D_K + 1) ≤
            4 * (n : ℝ) * C_K_const * (Real.log D_K + H_cr + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hc_nn
      linarith
    have h34_H :
        (3 * (n : ℝ) * (3 * ((n.factorial * d_max : ℕ) : ℝ))) * H_cr ≤
          (4 * (n : ℝ) * (3 * ((n.factorial * d_max : ℕ) : ℝ))) * H_cr :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hH_cr_nn
    have h4_ge0 : (0 : ℝ) ≤ 4 * (n : ℝ) * 1 := by linarith
    linarith [hstep1, hCJ_bound, hK_bound, hlog2_n, hlogn_n, hrhs_expand, h34_H, h4_ge0]
  calc
    absoluteLogHeight (F'.coeff j)
      ≤ (1 / (2 * (n : ℝ) - 2) + (n : ℝ) / ((2 * (n : ℝ) - 2) * ((n : ℝ) - 2))) *
            absoluteLogHeight Δ +
          ((n : ℝ) * (Real.log 2 + Real.log C_J + Real.log K_lat) +
            ((n : ℝ) / ((n : ℝ) - 2)) *
              (Real.log (n : ℝ) + (n : ℝ) * Real.log C_J + Real.log K_lat)) := by
        linarith [hheight_step, hmul_max]
    _ = (1 / ((n : ℝ) - 2)) * absoluteLogHeight Δ +
          ((n : ℝ) * (Real.log 2 + Real.log C_J + Real.log K_lat) +
            ((n : ℝ) / ((n : ℝ) - 2)) *
              (Real.log (n : ℝ) + (n : ℝ) * Real.log C_J + Real.log K_lat)) := by
        rw [hexp_exact]
    _ ≤ (1 / ((n : ℝ) - 2)) * absoluteLogHeight Δ +
          C_red * (Real.log D_K + H_cr + 1) := by
        linarith [herr_le]

end TruthMines.GeneralHyperellipticShafarevichAndBinaryForms
