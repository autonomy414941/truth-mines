import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import TruthMines.KaryLegendrePairs.Defs

/-!
# Cyclotomic Balance and Kronecker's Theorem for `k`-ary Legendre Pairs

This module formalizes the cyclotomic-integer ring `ℤ[ζ_k] ⊆ ℂ`, Galois-conjugate invariance of
`k`-ary Legendre pairs, **Lemma 3** of Kotsireas, Liu, and Winterhof, *"$k$-ary Legendre pairs"*
(`arXiv:2611.31067v1`, November 2026), and Kronecker's theorem for unit-modulus elements of `ℤ[ζ_k]`:

- `cycloRing k`: the subalgebra `ℤ[primRoot k] ⊆ ℂ`, closed under `star` and integral over `ℤ`.
- `cycloField k`: the cyclotomic subfield `ℚ(primRoot k) ⊆ ℂ`.
- `galois_normSq_le_two`: every `ℚ`-embedding `σ : ℚ(primRoot k) →ₐ[ℚ] ℂ` preserves the balance
  identity `‖σ α‖² + ‖σ β‖² = 2`.
- `normSq_seqSum_cases` (**Lemma 3**): for every `k`-ary Legendre pair `(A, B)`,
  `(|α|², |β|²) ∈ {(0, 2), (1, 1), (2, 0)}`.
- `kronecker_cycloRing`: every `u ∈ ℤ[primRoot k]` with `u * star u = 1` is a root of unity,
  satisfying `u ^ k = 1` when `k` is even and `u ^ (2 * k) = 1` when `k` is odd.
-/

set_option autoImplicit false

namespace TruthMines.KaryLegendrePairs

open scoped BigOperators IntermediateField
open Polynomial

/-! ## Elementary complex norm-squared helpers -/

private lemma mul_star_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_eq_pow_pred_of_pow_eq_one {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ^ k = 1) :
    star z = z ^ (k - 1) := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_pow hk.ne'] at hz
    exact zero_ne_one hz
  have hmul : z * star z = z * z ^ (k - 1) := by
    rw [mul_star_eq_one_of_pow_eq_one hk hz, ← pow_succ', Nat.sub_add_cancel hk, hz]
  exact mul_left_cancel₀ hz0 hmul

/-! ## The cyclotomic integer ring `ℤ[primRoot k]` -/

/-- The cyclotomic integer subring `ℤ[primRoot k] ⊆ ℂ`. -/
noncomputable abbrev cycloRing (k : ℕ) : Subalgebra ℤ ℂ :=
  Algebra.adjoin ℤ ({primRoot k} : Set ℂ)

lemma primRoot_mem_cycloRing (k : ℕ) : primRoot k ∈ cycloRing k :=
  Algebra.subset_adjoin (Set.mem_singleton (primRoot k))

lemma pow_eq_one_mem_cycloRing {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ^ k = 1) :
    z ∈ cycloRing k := by
  rcases (pow_eq_one_iff_exists_primRoot_pow hk z).mp hz with ⟨r, _, rfl⟩
  exact pow_mem (primRoot_mem_cycloRing k) r

lemma seqSum_mem_cycloRing {k ℓ : ℕ} [NeZero ℓ] (hk : 0 < k) {A : ZMod ℓ → ℂ} (hA : IsKary k A) :
    seqSum A ∈ cycloRing k := by
  unfold seqSum
  exact sum_mem fun j _ => pow_eq_one_mem_cycloRing hk (hA j)

lemma star_mem_cycloRing {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ∈ cycloRing k) :
    star z ∈ cycloRing k := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [star_eq_pow_pred_of_pow_eq_one hk (primRoot_pow hk.ne')]
    exact pow_mem (primRoot_mem_cycloRing k) (k - 1)
  | algebraMap r =>
    have hstar : star (algebraMap ℤ ℂ r) = algebraMap ℤ ℂ r := by
      simp
    rw [hstar]
    exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ ihx ihy =>
    rw [star_add]
    exact add_mem ihx ihy
  | mul x y _ _ ihx ihy =>
    rw [star_mul, mul_comm]
    exact mul_mem ihx ihy

lemma isIntegral_primRoot {k : ℕ} (hk : 0 < k) : IsIntegral ℤ (primRoot k) := by
  refine ⟨X ^ k - 1, Polynomial.monic_X_pow_sub_C (1 : ℤ) hk.ne', ?_⟩
  simp [primRoot_pow hk.ne']

lemma isIntegral_of_mem_cycloRing {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ∈ cycloRing k) :
    IsIntegral ℤ z := by
  have hle : cycloRing k ≤ integralClosure ℤ ℂ := by
    refine Algebra.adjoin_le ?_
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact isIntegral_primRoot hk
  exact hle hz

/-! ## The cyclotomic field `ℚ(primRoot k)` and Galois embeddings -/

/-- The cyclotomic subfield `ℚ(primRoot k) ⊆ ℂ`. -/
noncomputable abbrev cycloField (k : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({primRoot k} : Set ℂ)

lemma mem_cycloField_of_mem_cycloRing {k : ℕ} {z : ℂ} (hz : z ∈ cycloRing k) :
    z ∈ cycloField k := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  | algebraMap r =>
    have heq : algebraMap ℤ ℂ r = algebraMap ℚ ℂ (r : ℚ) := by simp
    rw [heq]
    exact (cycloField k).algebraMap_mem (r : ℚ)
  | add x y _ _ ihx ihy =>
    exact add_mem ihx ihy
  | mul x y _ _ ihx ihy =>
    exact mul_mem ihx ihy

private lemma cycloField_toSubalgebra_eq_adjoin {k : ℕ} (hk : 0 < k) :
    (cycloField k).toSubalgebra = Algebra.adjoin ℚ ({primRoot k} : Set ℂ) := by
  have halg : IsAlgebraic ℚ (primRoot k) :=
    ((isIntegral_primRoot hk).tower_top (A := ℚ)).isAlgebraic
  exact IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg

lemma isCyclotomicExtension_cycloField {k : ℕ} (hk : 0 < k) :
    IsCyclotomicExtension {k} ℚ (cycloField k) := by
  have : NeZero k := ⟨hk.ne'⟩
  change IsCyclotomicExtension {k} ℚ (cycloField k).toSubalgebra
  rw [cycloField_toSubalgebra_eq_adjoin hk]
  exact (primRoot_isPrimitiveRoot hk.ne').adjoin_isCyclotomicExtension ℚ

lemma star_mem_cycloField {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ∈ cycloField k) :
    star z ∈ cycloField k := by
  have hz' : z ∈ Algebra.adjoin ℚ ({primRoot k} : Set ℂ) := by
    rw [← cycloField_toSubalgebra_eq_adjoin hk]
    exact hz
  clear hz
  change star z ∈ (cycloField k).toSubalgebra
  rw [cycloField_toSubalgebra_eq_adjoin hk]
  induction hz' using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [star_eq_pow_pred_of_pow_eq_one hk (primRoot_pow hk.ne')]
    exact pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) (k - 1)
  | algebraMap q =>
    have hstar : star (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ q := by
      simp
    rw [hstar]
    exact Subalgebra.algebraMap_mem _ q
  | add x y _ _ ihx ihy =>
    rw [star_add]
    exact add_mem ihx ihy
  | mul x y _ _ ihx ihy =>
    rw [star_mul, mul_comm]
    exact mul_mem ihx ihy

/-- Every `ℚ`-embedding `σ : ℚ(primRoot k) →ₐ[ℚ] ℂ` commutes with complex conjugation. -/
lemma algHom_star_eq_star_algHom {k : ℕ} (hk : 0 < k) (σ : cycloField k →ₐ[ℚ] ℂ)
    (z : cycloField k) :
    σ ⟨star (z : ℂ), star_mem_cycloField hk z.2⟩ = star (σ z) := by
  rcases z with ⟨z, hz⟩
  have hz' : z ∈ Algebra.adjoin ℚ ({primRoot k} : Set ℂ) := by
    rw [← cycloField_toSubalgebra_eq_adjoin hk]
    exact hz
  induction hz' using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    let ζK : cycloField k := ⟨primRoot k, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
    have hζpow : ζK ^ k = 1 := by
      apply Subtype.ext
      simpa [ζK] using primRoot_pow hk.ne'
    have hσpow : (σ ζK) ^ k = 1 := by
      rw [← map_pow, hζpow, map_one]
    have hstarK : (⟨star (primRoot k), star_mem_cycloField hk ζK.2⟩ : cycloField k) =
        ζK ^ (k - 1) := by
      apply Subtype.ext
      simpa [ζK] using star_eq_pow_pred_of_pow_eq_one hk (primRoot_pow hk.ne')
    rw [hstarK, map_pow, star_eq_pow_pred_of_pow_eq_one hk hσpow]
  | algebraMap q =>
    have hqK : (⟨algebraMap ℚ ℂ q, (cycloField k).algebraMap_mem q⟩ : cycloField k) =
        algebraMap ℚ (cycloField k) q := rfl
    have hstarq : star (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ q := by
      simp
    have hsub : (⟨star (algebraMap ℚ ℂ q), star_mem_cycloField hk ((cycloField k).algebraMap_mem q)⟩ :
        cycloField k) = algebraMap ℚ (cycloField k) q := by
      apply Subtype.ext
      exact hstarq
    rw [hsub, hqK, σ.commutes, hstarq]
  | add x y hx hy ihx ihy =>
    have hx' : x ∈ cycloField k := by
      change x ∈ (cycloField k).toSubalgebra
      rwa [cycloField_toSubalgebra_eq_adjoin hk]
    have hy' : y ∈ cycloField k := by
      change y ∈ (cycloField k).toSubalgebra
      rwa [cycloField_toSubalgebra_eq_adjoin hk]
    have h1 : (⟨star (x + y), star_mem_cycloField hk (add_mem hx' hy')⟩ : cycloField k) =
        ⟨star x, star_mem_cycloField hk hx'⟩ + ⟨star y, star_mem_cycloField hk hy'⟩ := by
      apply Subtype.ext
      exact star_add x y
    have h2 : (⟨x + y, add_mem hx' hy'⟩ : cycloField k) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
    rw [h1, h2, map_add, map_add, star_add, ihx hx', ihy hy']
  | mul x y hx hy ihx ihy =>
    have hx' : x ∈ cycloField k := by
      change x ∈ (cycloField k).toSubalgebra
      rwa [cycloField_toSubalgebra_eq_adjoin hk]
    have hy' : y ∈ cycloField k := by
      change y ∈ (cycloField k).toSubalgebra
      rwa [cycloField_toSubalgebra_eq_adjoin hk]
    have h1 : (⟨star (x * y), star_mem_cycloField hk (mul_mem hx' hy')⟩ : cycloField k) =
        ⟨star x, star_mem_cycloField hk hx'⟩ * ⟨star y, star_mem_cycloField hk hy'⟩ := by
      apply Subtype.ext
      simp [star_mul, mul_comm]
    have h2 : (⟨x * y, mul_mem hx' hy'⟩ : cycloField k) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
    rw [h1, h2, map_mul, map_mul, star_mul, mul_comm (star (σ ⟨y, hy'⟩)), ihx hx', ihy hy']

/-- Applying a `ℚ`-embedding `σ : ℚ(primRoot k) →ₐ[ℚ] ℂ` entrywise preserves `k`-ary Legendre pairs. -/
lemma IsKaryLegendrePair.map_algHom {k ℓ : ℕ} [NeZero ℓ] (hk : 0 < k) {A B : ZMod ℓ → ℂ}
    (hLP : IsKaryLegendrePair k A B) (σ : cycloField k →ₐ[ℚ] ℂ) :
    IsKaryLegendrePair k
      (fun j => σ ⟨A j, mem_cycloField_of_mem_cycloRing (pow_eq_one_mem_cycloRing hk (hLP.1 j))⟩)
      (fun j => σ ⟨B j, mem_cycloField_of_mem_cycloRing (pow_eq_one_mem_cycloRing hk (hLP.2.1 j))⟩) := by
  let AK : ZMod ℓ → cycloField k :=
    fun j => ⟨A j, mem_cycloField_of_mem_cycloRing (pow_eq_one_mem_cycloRing hk (hLP.1 j))⟩
  let BK : ZMod ℓ → cycloField k :=
    fun j => ⟨B j, mem_cycloField_of_mem_cycloRing (pow_eq_one_mem_cycloRing hk (hLP.2.1 j))⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [← map_pow]
    have h1 : AK j ^ k = 1 := by
      apply Subtype.ext
      simpa [AK] using hLP.1 j
    rw [h1, map_one]
  · intro j
    rw [← map_pow]
    have h1 : BK j ^ k = 1 := by
      apply Subtype.ext
      simpa [BK] using hLP.2.1 j
    rw [h1, map_one]
  · intro s hs
    have hpafA : paf (fun j => σ (AK j)) s =
        σ (∑ j : ZMod ℓ, AK j * ⟨star (A (j + s)), star_mem_cycloField hk (AK (j + s)).2⟩) := by
      unfold paf
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, algHom_star_eq_star_algHom hk σ (AK (j + s))]
    have hpafB : paf (fun j => σ (BK j)) s =
        σ (∑ j : ZMod ℓ, BK j * ⟨star (B (j + s)), star_mem_cycloField hk (BK (j + s)).2⟩) := by
      unfold paf
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, algHom_star_eq_star_algHom hk σ (BK (j + s))]
    rw [hpafA, hpafB, ← map_add]
    have hsum :
        (∑ j : ZMod ℓ, AK j * ⟨star (A (j + s)), star_mem_cycloField hk (AK (j + s)).2⟩) +
          (∑ j : ZMod ℓ, BK j * ⟨star (B (j + s)), star_mem_cycloField hk (BK (j + s)).2⟩) =
        (-2 : cycloField k) := by
      apply (cycloField k).val.injective
      simp only [map_add, map_sum, map_mul, map_neg, map_ofNat]
      exact hLP.2.2 s hs
    rw [hsum, map_neg, map_ofNat]

/-- Every `ℚ`-embedding `σ : ℚ(primRoot k) →ₐ[ℚ] ℂ` preserves the balance identity
`‖σ α‖² + ‖σ β‖² = 2` for a `k`-ary Legendre pair `(A, B)`. -/
theorem galois_normSq_le_two {k ℓ : ℕ} [NeZero ℓ] (hk : 0 < k) {A B : ZMod ℓ → ℂ}
    (hLP : IsKaryLegendrePair k A B)
    (σ : IntermediateField.adjoin ℚ ({primRoot k} : Set ℂ) →ₐ[ℚ] ℂ) :
    ‖σ ⟨seqSum A, mem_cycloField_of_mem_cycloRing (seqSum_mem_cycloRing hk hLP.1)⟩‖ ^ 2 +
      ‖σ ⟨seqSum B, mem_cycloField_of_mem_cycloRing (seqSum_mem_cycloRing hk hLP.2.1)⟩‖ ^ 2 = 2 := by
  let A' : ZMod ℓ → ℂ :=
    fun j => σ ⟨A j, mem_cycloField_of_mem_cycloRing (pow_eq_one_mem_cycloRing hk (hLP.1 j))⟩
  let B' : ZMod ℓ → ℂ :=
    fun j => σ ⟨B j, mem_cycloField_of_mem_cycloRing (pow_eq_one_mem_cycloRing hk (hLP.2.1 j))⟩
  have hLP' : IsKaryLegendrePair k A' B' := hLP.map_algHom hk σ
  have hsumA : seqSum A' =
      σ ⟨seqSum A, mem_cycloField_of_mem_cycloRing (seqSum_mem_cycloRing hk hLP.1)⟩ := by
    unfold seqSum A'
    rw [← map_sum]
    congr 1
    apply Subtype.ext
    simp
  have hsumB : seqSum B' =
      σ ⟨seqSum B, mem_cycloField_of_mem_cycloRing (seqSum_mem_cycloRing hk hLP.2.1)⟩ := by
    unfold seqSum B'
    rw [← map_sum]
    congr 1
    apply Subtype.ext
    simp
  have hbal := hLP'.sum_normSq_eq_two hk
  rw [hsumA, hsumB, mul_star_eq_ofReal_norm_sq, mul_star_eq_ofReal_norm_sq] at hbal
  exact_mod_cast hbal

/-! ## Lifting roots of minimal polynomials to embeddings of `ℚ(primRoot k)` -/

private lemma isIntegral_cycloField_of_mem_cycloRing {k : ℕ} (hk : 0 < k) {z : ℂ}
    (hz : z ∈ cycloRing k) :
    IsIntegral ℤ (⟨z, mem_cycloField_of_mem_cycloRing hz⟩ : cycloField k) := by
  rcases isIntegral_of_mem_cycloRing hk hz with ⟨p, hpmonic, hp0⟩
  refine ⟨p, hpmonic, ?_⟩
  let ι : cycloField k →ₐ[ℤ] ℂ := (cycloField k).val.restrictScalars ℤ
  apply (cycloField k).val.injective
  rw [map_zero]
  change ι (Polynomial.aeval (⟨z, mem_cycloField_of_mem_cycloRing hz⟩ : cycloField k) p) = 0
  rw [← Polynomial.aeval_algHom_apply]
  exact hp0

/-- Every complex root of `minpoly ℤ y` (for `y ∈ ℤ[primRoot k]`) is the image `σ y` under some
`ℚ`-embedding `σ : ℚ(primRoot k) →ₐ[ℚ] ℂ`. -/
private lemma exists_algHom_eq_of_mem_roots_minpoly_int {k : ℕ} (hk : 0 < k)
    (y : cycloField k) (hy : IsIntegral ℤ y) {r : ℂ}
    (hr : r ∈ ((minpoly ℤ y).map (algebraMap ℤ ℂ)).roots) :
    ∃ σ : cycloField k →ₐ[ℚ] ℂ, σ y = r := by
  have : NeZero k := ⟨hk.ne'⟩
  have : IsCyclotomicExtension {k} ℚ (cycloField k) := isCyclotomicExtension_cycloField hk
  have : IsGalois ℚ (cycloField k) := IsCyclotomicExtension.isGalois {k} ℚ (cycloField k)
  have hyQ : IsIntegral ℚ y := hy.tower_top
  have hminQ : minpoly ℚ y = (minpoly ℤ y).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hy
  have hsplitsK : ((minpoly ℚ y).map (algebraMap ℚ (cycloField k))).Splits :=
    (normal_iff.mp (inferInstance : Normal ℚ (cycloField k)) y).2
  have hmap_comp : ((minpoly ℚ y).map (algebraMap ℚ (cycloField k))).map
      (cycloField k).val.toRingHom = (minpoly ℤ y).map (algebraMap ℤ ℂ) := by
    rw [Polynomial.map_map, hminQ, Polynomial.map_map]
    congr 1
  have hr_map : r ∈ (((minpoly ℚ y).map (algebraMap ℚ (cycloField k))).roots).map
      (cycloField k).val.toRingHom := by
    rw [← hsplitsK.roots_map_of_injective (cycloField k).val.injective, hmap_comp]
    exact hr
  rcases Multiset.mem_map.mp hr_map with ⟨rK, hrK, hrK_eq⟩
  let F : IntermediateField ℚ (cycloField k) :=
    IntermediateField.adjoin ℚ ({y} : Set (cycloField k))
  let φ : F →ₐ[ℚ] cycloField k :=
    (IntermediateField.algHomAdjoinIntegralEquiv ℚ hyQ).symm ⟨rK, hrK⟩
  have hφgen : φ (IntermediateField.AdjoinSimple.gen ℚ y) = rK :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hyQ ⟨rK, hrK⟩
  let τ : cycloField k →ₐ[ℚ] cycloField k := φ.liftNormal (cycloField k)
  refine ⟨(cycloField k).val.comp τ, ?_⟩
  change (cycloField k).val (τ y) = r
  have hyF : y = algebraMap F (cycloField k) (IntermediateField.AdjoinSimple.gen ℚ y) := rfl
  rw [hyF, AlgHom.liftNormal_commutes]
  simpa [hφgen] using hrK_eq

/-! ## Lemma 3 of Kotsireas–Liu–Winterhof (`arXiv:2611.31067v1`) -/

private lemma norm_multiset_prod_complex (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_prod_mem_Icc (s : Multiset ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ x) (h1 : ∀ x ∈ s, x ≤ 1) : 0 ≤ s.prod ∧ s.prod ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    have ha0 : 0 ≤ a := h0 a (Multiset.mem_cons_self a s)
    have ha1 : a ≤ 1 := h1 a (Multiset.mem_cons_self a s)
    obtain ⟨hs0, hs1⟩ := ih (fun x hx => h0 x (Multiset.mem_cons_of_mem hx))
      (fun x hx => h1 x (Multiset.mem_cons_of_mem hx))
    exact ⟨mul_nonneg ha0 hs0, by nlinarith⟩

/-- **Lemma 3** of Kotsireas–Liu–Winterhof (`arXiv:2611.31067v1`):
for any `k`-ary Legendre pair `(A, B)`, the squared moduli `(|α|², |β|²)` lie in
`{(0, 2), (1, 1), (2, 0)}`. -/
theorem normSq_seqSum_cases {k ℓ : ℕ} [NeZero ℓ] (hk : 0 < k) {A B : ZMod ℓ → ℂ}
    (hLP : IsKaryLegendrePair k A B) :
    (seqSum A = 0 ∧ seqSum B * star (seqSum B) = 2) ∨
    (seqSum A * star (seqSum A) = 1 ∧ seqSum B * star (seqSum B) = 1) ∨
    (seqSum A * star (seqSum A) = 2 ∧ seqSum B = 0) := by
  let α : ℂ := seqSum A
  let β : ℂ := seqSum B
  have hbal : α * star α + β * star β = 2 := hLP.sum_normSq_eq_two hk
  have hα_ring : α ∈ cycloRing k := seqSum_mem_cycloRing hk hLP.1
  have hαstar_ring : star α ∈ cycloRing k := star_mem_cycloRing hk hα_ring
  have hx_ring : α * star α ∈ cycloRing k := mul_mem hα_ring hαstar_ring
  have hy_ring : α * star α - 1 ∈ cycloRing k := sub_mem hx_ring (one_mem _)
  by_cases hy0 : α * star α - 1 = 0
  · refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · exact sub_eq_zero.mp hy0
    · have h1 : α * star α = 1 := sub_eq_zero.mp hy0
      linear_combination hbal - h1
  · let y : ℂ := α * star α - 1
    let yK : cycloField k := ⟨y, mem_cycloField_of_mem_cycloRing hy_ring⟩
    have hyK_ne : yK ≠ 0 := by
      intro h
      apply hy0
      exact congrArg Subtype.val h
    have hyK_int : IsIntegral ℤ yK := isIntegral_cycloField_of_mem_cycloRing hk hy_ring
    let P : Polynomial ℤ := minpoly ℤ yK
    let Pℂ : Polynomial ℂ := P.map (algebraMap ℤ ℂ)
    have hP_monic : P.Monic := minpoly.monic hyK_int
    have hPℂ_monic : Pℂ.Monic := hP_monic.map (algebraMap ℤ ℂ)
    have hPℂ_splits : Pℂ.Splits := IsAlgClosed.splits Pℂ
    have hroot_le_one : ∀ r ∈ Pℂ.roots, ‖r‖ ≤ 1 := by
      intro r hr
      rcases exists_algHom_eq_of_mem_roots_minpoly_int hk yK hyK_int hr with ⟨σ, rfl⟩
      let αK : cycloField k := ⟨α, mem_cycloField_of_mem_cycloRing hα_ring⟩
      let βK : cycloField k := ⟨β, mem_cycloField_of_mem_cycloRing (seqSum_mem_cycloRing hk hLP.2.1)⟩
      have hyK_eq : yK = αK * ⟨star α, star_mem_cycloField hk αK.2⟩ - 1 := by
        apply Subtype.ext
        rfl
      have hσy : σ yK = ((‖σ αK‖ ^ 2 - 1 : ℝ) : ℂ) := by
        rw [hyK_eq, map_sub, map_mul, map_one, algHom_star_eq_star_algHom hk σ αK,
            mul_star_eq_ofReal_norm_sq]
        push_cast
        rfl
      have hσbal : ‖σ αK‖ ^ 2 + ‖σ βK‖ ^ 2 = 2 := galois_normSq_le_two hk hLP σ
      have hα_nn : 0 ≤ ‖σ αK‖ ^ 2 := sq_nonneg _
      have hβ_nn : 0 ≤ ‖σ βK‖ ^ 2 := sq_nonneg _
      rw [hσy, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hy_mem_roots : y ∈ Pℂ.roots := by
      rw [Polynomial.mem_roots hPℂ_monic.ne_zero, Polynomial.IsRoot.def,
          Polynomial.eval_map_algebraMap]
      let ι : cycloField k →ₐ[ℤ] ℂ := (cycloField k).val.restrictScalars ℤ
      change Polynomial.aeval (ι yK) P = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hP0_ne : P.coeff 0 ≠ 0 := by
      have hminQ : minpoly ℚ yK = P.map (algebraMap ℤ ℚ) :=
        minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hyK_int
      have hQ0 : (minpoly ℚ yK).coeff 0 ≠ 0 :=
        minpoly.coeff_zero_ne_zero (hyK_int.tower_top (A := ℚ)) hyK_ne
      rw [hminQ, Polynomial.coeff_map] at hQ0
      exact Int.cast_ne_zero.mp hQ0
    have hone_le_c0 : (1 : ℝ) ≤ ‖Pℂ.coeff 0‖ := by
      have hc0 : Pℂ.coeff 0 = (P.coeff 0 : ℂ) := by
        simp [Pℂ]
      rw [hc0, Complex.norm_intCast]
      have habs : (1 : ℤ) ≤ |P.coeff 0| := Int.one_le_abs hP0_ne
      exact_mod_cast habs
    have hprod_eq : ‖Pℂ.coeff 0‖ = (Pℂ.roots.map norm).prod := by
      rw [hPℂ_splits.coeff_zero_eq_prod_roots_of_monic hPℂ_monic,
          norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          norm_multiset_prod_complex]
    have herase_le : ((Pℂ.roots.erase y).map norm).prod ≤ 1 :=
      (multiset_prod_mem_Icc _
        (fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨r, _, rfl⟩
          exact norm_nonneg r)
        (fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
          exact hroot_le_one r (Multiset.mem_of_mem_erase hr))).2
    have hcons : ‖y‖ * ((Pℂ.roots.erase y).map norm).prod = (Pℂ.roots.map norm).prod := by
      conv_rhs => rw [← Multiset.cons_erase hy_mem_roots, Multiset.map_cons, Multiset.prod_cons]
    have hynorm_ge : 1 ≤ ‖y‖ := by
      have h1 : 1 ≤ ‖y‖ * ((Pℂ.roots.erase y).map norm).prod := by
        rw [hcons, ← hprod_eq]
        exact hone_le_c0
      have h2 : ‖y‖ * ((Pℂ.roots.erase y).map norm).prod ≤ ‖y‖ * 1 :=
        mul_le_mul_of_nonneg_left herase_le (norm_nonneg y)
      linarith
    have hynorm_eq : ‖y‖ = 1 := le_antisymm (hroot_le_one y hy_mem_roots) hynorm_ge
    have hy_real : y = ((‖α‖ ^ 2 - 1 : ℝ) : ℂ) := by
      change α * star α - 1 = _
      rw [mul_star_eq_ofReal_norm_sq]
      push_cast
      rfl
    have habs_eq : |‖α‖ ^ 2 - 1| = 1 := by
      rw [hy_real, Complex.norm_real, Real.norm_eq_abs] at hynorm_eq
      exact hynorm_eq
    rcases eq_or_eq_neg_of_abs_eq habs_eq with hpos | hneg
    · -- `‖α‖ ^ 2 = 2`, hence `β = 0`
      have hα2 : α * star α = 2 := by
        rw [mul_star_eq_ofReal_norm_sq]
        have : ‖α‖ ^ 2 = 2 := by linarith
        exact_mod_cast this
      have hβ2 : β * star β = 0 := by linear_combination hbal - hα2
      have hβ0 : β = 0 := by
        rw [mul_star_eq_ofReal_norm_sq] at hβ2
        have hβnorm : ‖β‖ ^ 2 = 0 := by exact_mod_cast hβ2
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hβnorm)
      exact Or.inr (Or.inr ⟨hα2, hβ0⟩)
    · -- `‖α‖ ^ 2 = 0`, hence `α = 0` and `β * star β = 2`
      have hα0 : α = 0 := by
        have hαnorm : ‖α‖ ^ 2 = 0 := by linarith
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hαnorm)
      have hβ2 : β * star β = 2 := by
        have hα2 : α * star α = 0 := by simp [hα0]
        linear_combination hbal - hα2
      exact Or.inl ⟨hα0, hβ2⟩

/-! ## Kronecker's Theorem in `ℤ[primRoot k]` -/

/-- Every coefficient of `∏_{r ∈ s} (X - r)` with `‖r‖ ≤ 1` has norm at most `Nat.choose |s| i`. -/
private lemma norm_coeff_multiset_prod_X_sub_C_le (s : Multiset ℂ)
    (hs : ∀ r ∈ s, ‖r‖ ≤ 1) (i : ℕ) :
    ‖(s.map (fun r : ℂ => X - C r)).prod.coeff i‖ ≤ (Nat.choose s.card i : ℝ) := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, coeff_one]
    cases i with
    | zero => simp
    | succ j => simp
  | cons r s ih =>
    have hr : ‖r‖ ≤ 1 := hs r (Multiset.mem_cons_self r s)
    have hs' : ∀ a ∈ s, ‖a‖ ≤ 1 := fun a ha => hs a (Multiset.mem_cons_of_mem ha)
    let Q : Polynomial ℂ := (s.map (fun a : ℂ => X - C a)).prod
    have hprod : ((r ::ₘ s).map (fun a : ℂ => X - C a)).prod = (X - C r) * Q := by
      simp [Q]
    rw [hprod, sub_mul, coeff_sub, Multiset.card_cons]
    cases i with
    | zero =>
      simp only [mul_coeff_zero, coeff_X_zero, zero_mul, coeff_C_zero, zero_sub, norm_neg,
        norm_mul, Nat.choose_zero_right, Nat.cast_one]
      have hQ0 : ‖Q.coeff 0‖ ≤ 1 := by
        simpa [Q] using ih hs' 0
      calc
        ‖r‖ * ‖Q.coeff 0‖ ≤ 1 * 1 := mul_le_mul hr hQ0 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    | succ j =>
      rw [coeff_X_mul, coeff_C_mul]
      calc
        ‖Q.coeff j - r * Q.coeff (j + 1)‖
            ≤ ‖Q.coeff j‖ + ‖r * Q.coeff (j + 1)‖ := norm_sub_le _ _
        _ = ‖Q.coeff j‖ + ‖r‖ * ‖Q.coeff (j + 1)‖ := by rw [norm_mul]
        _ ≤ (Nat.choose s.card j : ℝ) + 1 * (Nat.choose s.card (j + 1) : ℝ) := by
              gcongr
              · exact ih hs' j
              · exact ih hs' (j + 1)
        _ = (Nat.choose (s.card + 1) (j + 1) : ℝ) := by
              rw [one_mul, Nat.choose_succ_succ]
              push_cast
              ring

/-- **Kronecker's Theorem** for `ℤ[primRoot k]`: any `u ∈ ℤ[primRoot k]` with `u * star u = 1`
is a root of unity, with `u ^ k = 1` if `k` is even and `u ^ (2 * k) = 1` if `k` is odd. -/
theorem kronecker_cycloRing {k : ℕ} (hk : 0 < k) {u : ℂ} (hu : u ∈ cycloRing k)
    (hnorm : u * star u = 1) :
    (Even k → u ^ k = 1) ∧ (Odd k → u ^ (2 * k) = 1) := by
  have : NeZero k := ⟨hk.ne'⟩
  have : IsCyclotomicExtension {k} ℚ (cycloField k) := isCyclotomicExtension_cycloField hk
  have : FiniteDimensional ℚ (cycloField k) :=
    IsCyclotomicExtension.finiteDimensional {k} ℚ (cycloField k)
  have : NumberField (cycloField k) :=
    IsCyclotomicExtension.numberField {k} ℚ (cycloField k)
  let uK : cycloField k := ⟨u, mem_cycloField_of_mem_cycloRing hu⟩
  -- Step 1: Every Galois conjugate of `u` has unit modulus.
  have hσ_unit : ∀ σ : cycloField k →ₐ[ℚ] ℂ, ‖σ uK‖ = 1 := by
    intro σ
    have hmul : σ uK * star (σ uK) = 1 := by
      rw [← algHom_star_eq_star_algHom hk σ uK, ← map_mul]
      have h1 : uK * ⟨star u, star_mem_cycloField hk uK.2⟩ = 1 := by
        apply Subtype.ext
        exact hnorm
      rw [h1, map_one]
    rw [mul_star_eq_ofReal_norm_sq] at hmul
    have hsq : ‖σ uK‖ ^ 2 = 1 := by exact_mod_cast hmul
    nlinarith [norm_nonneg (σ uK)]
  -- Step 2: All minimal polynomials `minpoly ℤ (uK ^ n)` lie in a fixed finite set `S`.
  let d : ℕ := Module.finrank ℚ (cycloField k)
  let S : Set (Polynomial ℤ) :=
    {P : Polynomial ℤ | P.natDegree ≤ d ∧ ∀ i : ℕ, |P.coeff i| ≤ (2 : ℤ) ^ d}
  have hS_fin : S.Finite := by
    let f : Polynomial ℤ → (Fin (d + 1) → ℤ) := fun P i => P.coeff i.1
    have hfin_img : (f '' S).Finite := by
      refine (Set.Finite.pi fun (_ : Fin (d + 1)) =>
        Set.finite_Icc (-(2 : ℤ) ^ d) ((2 : ℤ) ^ d)).subset ?_
      rintro _ ⟨P, hP, rfl⟩ i _
      exact abs_le.mp (hP.2 i.1)
    have hinj : Set.InjOn f S := by
      intro P hP Q hQ hPQ
      ext j
      by_cases hj : j ≤ d
      · exact congrFun hPQ ⟨j, Nat.lt_succ_of_le hj⟩
      · have hj' : d < j := Nat.lt_of_not_ge hj
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP.1 hj'),
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ.1 hj')]
    exact hfin_img.of_finite_image hinj
  have hP_mem_S : ∀ n : ℕ, minpoly ℤ (uK ^ n) ∈ S := by
    intro n
    have hun_ring : u ^ n ∈ cycloRing k := pow_mem hu n
    have hun_int : IsIntegral ℤ (uK ^ n) := by
      have heq : uK ^ n = ⟨u ^ n, mem_cycloField_of_mem_cycloRing hun_ring⟩ := by
        apply Subtype.ext
        rfl
      rw [heq]
      exact isIntegral_cycloField_of_mem_cycloRing hk hun_ring
    let P : Polynomial ℤ := minpoly ℤ (uK ^ n)
    let Pℂ : Polynomial ℂ := P.map (algebraMap ℤ ℂ)
    have hP_monic : P.Monic := minpoly.monic hun_int
    have hPℂ_monic : Pℂ.Monic := hP_monic.map (algebraMap ℤ ℂ)
    have hPℂ_splits : Pℂ.Splits := IsAlgClosed.splits Pℂ
    have hminQ : minpoly ℚ (uK ^ n) = P.map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hun_int
    have hdeg_le : P.natDegree ≤ d := by
      have hdegQ : P.natDegree = (minpoly ℚ (uK ^ n)).natDegree := by
        rw [hminQ, hP_monic.natDegree_map]
      rw [hdegQ, ← IntermediateField.adjoin.finrank (hun_int.tower_top (A := ℚ))]
      exact Submodule.finrank_le
        (IntermediateField.adjoin ℚ ({uK ^ n} : Set (cycloField k))).toSubmodule
    have hroots_le : ∀ r ∈ Pℂ.roots, ‖r‖ ≤ 1 := by
      intro r hr
      rcases exists_algHom_eq_of_mem_roots_minpoly_int hk (uK ^ n) hun_int hr with ⟨σ, rfl⟩
      rw [map_pow, norm_pow, hσ_unit σ, one_pow]
    refine ⟨hdeg_le, fun i => ?_⟩
    have hPℂ_eq : Pℂ = (Pℂ.roots.map (fun r : ℂ => X - C r)).prod :=
      hPℂ_splits.eq_prod_roots_of_monic hPℂ_monic
    have hcard : Pℂ.roots.card = P.natDegree := by
      rw [← hPℂ_splits.natDegree_eq_card_roots, hP_monic.natDegree_map]
    have hbound_real : (|P.coeff i| : ℝ) ≤ (2 : ℝ) ^ d := by
      have h1 : ‖Pℂ.coeff i‖ ≤ (Nat.choose Pℂ.roots.card i : ℝ) := by
        conv_lhs => rw [hPℂ_eq]
        exact norm_coeff_multiset_prod_X_sub_C_le Pℂ.roots hroots_le i
      have h2 : (Nat.choose P.natDegree i : ℝ) ≤ (2 : ℝ) ^ P.natDegree := by
        exact_mod_cast Nat.choose_le_two_pow P.natDegree i
      have h3 : (2 : ℝ) ^ P.natDegree ≤ (2 : ℝ) ^ d :=
        pow_le_pow_right₀ (by norm_num) hdeg_le
      have hc : ‖Pℂ.coeff i‖ = (|P.coeff i| : ℝ) := by
        simp [Pℂ, Complex.norm_intCast]
      rw [← hc]
      exact le_trans h1 (by rw [hcard]; exact le_trans h2 h3)
    exact_mod_cast hbound_real
  -- Step 3: `{u ^ n | n : ℕ}` is finite, so `uK` has finite order.
  have hrange_fin : (Set.range (fun n : ℕ => u ^ n)).Finite := by
    have hU_fin : (⋃ P ∈ S, ((P.map (algebraMap ℤ ℂ)).roots.toFinset : Set ℂ)).Finite :=
      hS_fin.biUnion fun P _ => Finset.finite_toSet _
    refine hU_fin.subset ?_
    rintro _ ⟨n, rfl⟩
    refine Set.mem_biUnion (hP_mem_S n) ?_
    have hun_ring : u ^ n ∈ cycloRing k := pow_mem hu n
    have hun_int : IsIntegral ℤ (uK ^ n) := by
      have heq : uK ^ n = ⟨u ^ n, mem_cycloField_of_mem_cycloRing hun_ring⟩ := by
        apply Subtype.ext
        rfl
      rw [heq]
      exact isIntegral_cycloField_of_mem_cycloRing hk hun_ring
    have hmonic : ((minpoly ℤ (uK ^ n)).map (algebraMap ℤ ℂ)).Monic :=
      (minpoly.monic hun_int).map (algebraMap ℤ ℂ)
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmonic.ne_zero,
        Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    let ι : cycloField k →ₐ[ℤ] ℂ := (cycloField k).val.restrictScalars ℤ
    change Polynomial.aeval (ι (uK ^ n)) (minpoly ℤ (uK ^ n)) = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hfinOrder : IsOfFinOrder uK := by
    have : Finite (Set.range (fun n : ℕ => u ^ n)) := hrange_fin.to_subtype
    obtain ⟨a, b, hab, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨u ^ n, Set.mem_range_self n⟩ :
        Set.range (fun n : ℕ => u ^ n)))
    have heq' : u ^ a = u ^ b := congrArg Subtype.val heq
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, zero_mul] at hnorm
      exact zero_ne_one hnorm
    have hpow_one : ∃ m : ℕ, 0 < m ∧ u ^ m = 1 := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero a hu0)
        rw [← pow_add, Nat.add_sub_of_le hlt.le, heq', mul_one]
      · refine ⟨a - b, Nat.sub_pos_of_lt hgt, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero b hu0)
        rw [← pow_add, Nat.add_sub_of_le hgt.le, ← heq', mul_one]
    rcases hpow_one with ⟨m, hmpos, hm⟩
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hmpos, ?_⟩
    apply Subtype.ext
    simpa [uK] using hm
  -- Step 4: Bound `orderOf uK` using `IsCyclotomicExtension {k} ℚ (cycloField k)`.
  let l : ℕ := orderOf uK
  have hl_pos : 0 < l := orderOf_pos_iff.mpr hfinOrder
  have hl_prim : IsPrimitiveRoot uK l := IsPrimitiveRoot.orderOf uK
  have hl_dvd_2k : l ∣ 2 * k :=
    hl_prim.dvd_of_isCyclotomicExtension k hl_pos.ne'
  have hul : u ^ l = 1 := by
    simpa [uK] using congrArg Subtype.val hl_prim.pow_eq_one
  have hu2k : u ^ (2 * k) = 1 := by
    rcases hl_dvd_2k with ⟨c, hc⟩
    rw [hc, pow_mul, hul, one_pow]
  refine ⟨fun heven => ?_, fun _ => hu2k⟩
  have h2k : 2 ∣ k := even_iff_two_dvd.mp heven
  have hzeta := IsCyclotomicExtension.zeta_spec k ℚ (cycloField k)
  have hlcm_le : (Nat.lcm l k).totient ≤ k.totient := by
    have hkey := IsPrimitiveRoot.lcm_totient_le_finrank hl_prim hzeta
      (Polynomial.cyclotomic.irreducible_rat (Nat.lcm_pos hl_pos hk))
    rwa [IsCyclotomicExtension.finrank (cycloField k)
      (Polynomial.cyclotomic.irreducible_rat hk)] at hkey
  rcases Nat.dvd_lcm_right l k with ⟨r, hr⟩
  have hlcm_dvd_2k : Nat.lcm l k ∣ 2 * k :=
    Nat.lcm_dvd hl_dvd_2k (dvd_mul_left k 2)
  have hr_dvd_2 : r ∣ 2 := by
    rw [hr, mul_comm 2 k] at hlcm_dvd_2k
    exact Nat.dvd_of_mul_dvd_mul_left hk hlcm_dvd_2k
  rcases (Nat.dvd_prime Nat.prime_two).mp hr_dvd_2 with rfl | rfl
  · rw [mul_one] at hr
    have hl_dvd_k : l ∣ k := by
      rw [← hr]
      exact Nat.dvd_lcm_left l k
    rcases hl_dvd_k with ⟨c, hc⟩
    rw [hc, pow_mul, hul, one_pow]
  · have htot : (Nat.lcm l k).totient = 2 * k.totient := by
      rw [hr, mul_comm, Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2k]
    rw [htot] at hlcm_le
    have hpos : 0 < k.totient := Nat.totient_pos.mpr hk
    omega

end TruthMines.KaryLegendrePairs
