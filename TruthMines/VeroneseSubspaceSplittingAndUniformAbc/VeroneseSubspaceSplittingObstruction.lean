import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TruthMines.MultiCenterPadeDeterminantBarriers.SubspaceLocalProductAndGaloisJetBarrier

/-!
# Universal Veronese Subspace Capacity Obstruction and Galois Splitting-Field Necessity

In Alpöge's December 7, 2026 release (`EffectiveSubspace.lean` and `EffectiveRoth.lean`),
`EffectiveSubspaceStatement` operates over an algebraic number field `K` on linear forms
`L : Fin R → Fin r → K` evaluated at projective vectors `x : Fin r → K`, with height threshold
`singleBound r R [K : ℚ] n` scaling polynomially in `[K : ℚ] ^ 7` in the exponent, whereas
`EffectiveRothStatement` operates over `ℚ` on an irreducible polynomial `f ∈ ℤ[X]` of degree `d`
with height threshold `rothExplicitThreshold d n` scaling only polylogarithmically in `d`
(`(log₂(d(n + 1)) + 2) ^ 5` in the exponent).

This module proves that **no single-point rational Veronese reduction**
`veronesePoint K N p q = (q^{N-1}, p q^{N-2}, ..., p^{N-1}) ∈ K^N` of **any** dimension `N ≥ 2`,
over **any** number field `K`, with **any** finite list of `K`-linear forms `L : Fin R → Fin N → K`
and **any** place-dependent frames `fI : InfinitePlace K → Fin N → Fin R` (`T = ∅`), can reach
Roth's approximation exponent `2 + ε` unless `minpoly ℚ α` splits completely into linear factors
over `K` (forcing `[SplittingField(minpoly ℚ α) : ℚ] ∣ [K : ℚ]`, up to `d!` for `S_d`-extensions):

1. **Exact Veronese Projective Height Identity (`affineHeight_veronesePoint_eq`)**:
   For every number field `K`, every `N ≥ 1`, and every coprime pair `(p : ℤ, q : ℕ)` (`0 < q`),
   `infiniteNorm w (veronesePoint K N p q) = (max |p| q) ^ (N - 1)` at every infinite place `w`,
   `finiteNorm v (veronesePoint K N p q) = 1` at every finite place `v`, and
   `affineHeight (veronesePoint K N p q) = (N - 1) * log (max |p| q)`.
2. **Local Minimal-Polynomial Staircase Filtration (`finrank_veroneseJetSubspace_le`,
   `sum_veroneseLocalJetOrder_le_placeCapacity`, `veronese_leftHandSide_archimedean_lower_bound`)**:
   At each infinite place `w` of `K`, let `e_w = localResidualDeg K α w` be the degree of
   `minpoly w.embedding.fieldRange (α : ℂ)`. Separable divisibility in characteristic zero implies
   that the `K`-subspace of forms vanishing at `α` to order `≥ m` at `w` has `K`-dimension at most
   `N - m * e_w`, bounding the total vanishing order of every `K`-linearly independent `N`-frame at
   `w` by `veronesePlaceCapacity K N α w = ∑_{j < N} (j / e_w) ≤ N(N - 1) / (2 * e_w)` and yielding
   an unconditional uniform lower bound
   `c₀ * |α - p / q| ^ (veroneseTotalCapacity K N α) ≤ leftHandSide L ∅ fI fF (veronesePoint K N p q)`
   across all valid frames `fI` and all coprime `(p, q)` near `α`.
3. **Galois Splitting-Field Necessity & Universal Non-Splitting Exponent Barrier
   (`all_localResidualDeg_eq_one_iff_splits`, `splittingField_finrank_dvd_of_all_localResidualDeg_eq_one`,
   `veronese_subspace_non_splitting_exponent_obstruction`)**:
   For every real algebraic `α` (`IsAlgebraic ℚ α`), `(∀ w : InfinitePlace K, localResidualDeg K α w = 1)`
   holds **if and only if** `((minpoly ℚ α).map (algebraMap ℚ K)).Splits` (which forces
   `[SplittingField(minpoly ℚ α) : ℚ] ∣ [K : ℚ]`). Whenever `minpoly ℚ α` does not split completely
   over `K`, at least one infinite place has `e_w ≥ 2`, trapping every single-point Veronese
   `EffectiveSubspaceStatement` invocation at exponent strictly above `2 + 1 / ([K : ℚ] - 1 / 2) > 2`
   uniformly across all `N ≥ 2`, `n : ℕ`, form families `L`, and frames `fI`.
-/

set_option autoImplicit false

namespace TruthMines.VeroneseSubspaceSplittingAndUniformAbc

open scoped Classical Finset BigOperators NumberField Matrix Polynomial IntermediateField
open TruthMines.MultiCenterPadeDeterminantBarriers

/-! ## Section 1: Veronese Curve Embedding, Polynomial Duality, and Projective Height -/

/-- Homogeneous Veronese lift `(q^{N-1}, p q^{N-2}, ..., p^{N-1}) ∈ K^N` of a rational pair
`(p : ℤ, q : ℕ)`. -/
def veronesePoint (K : Type*) [CommRing K] (N : ℕ) (p : ℤ) (q : ℕ) : Fin N → K :=
  fun j => (p : K) ^ (j : ℕ) * (q : K) ^ (N - 1 - (j : ℕ))

/-- Inhomogeneous degree-`(< N)` polynomial `∑_{j < N} l_j X^j ∈ K[X]` dual to a linear form
`l : Fin N → K` along `veronesePoint`. -/
noncomputable def veroneseFormPoly {K : Type*} [Semiring K] {N : ℕ} (l : Fin N → K) : K[X] :=
  ∑ j : Fin N, Polynomial.C (l j) * Polynomial.X ^ (j : ℕ)

lemma coeff_veroneseFormPoly {K : Type*} [Semiring K] {N : ℕ} (l : Fin N → K) (k : ℕ) :
    (veroneseFormPoly l).coeff k = if h : k < N then l ⟨k, h⟩ else 0 := by
  unfold veroneseFormPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hne
      have hval : k ≠ (j : ℕ) := fun heq => hne (Fin.ext heq.symm)
      simp [hval]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hval : k ≠ (j : ℕ) := fun heq => hk (heq ▸ j.isLt)
    simp [hval]

lemma veroneseFormPoly_eq_zero_iff {K : Type*} [Semiring K] {N : ℕ} (l : Fin N → K) :
    veroneseFormPoly l = 0 ↔ l = 0 := by
  constructor
  · intro h
    ext j
    have hc := congr_arg (fun P : K[X] => P.coeff (j : ℕ)) h
    simpa [coeff_veroneseFormPoly, j.isLt] using hc
  · rintro rfl
    ext k
    rw [coeff_veroneseFormPoly, Polynomial.coeff_zero]
    split_ifs <;> rfl

lemma veroneseFormPoly_add {K : Type*} [Semiring K] {N : ℕ} (l₁ l₂ : Fin N → K) :
    veroneseFormPoly (l₁ + l₂) = veroneseFormPoly l₁ + veroneseFormPoly l₂ := by
  ext k
  rw [coeff_veroneseFormPoly, Polynomial.coeff_add, coeff_veroneseFormPoly, coeff_veroneseFormPoly]
  split_ifs <;> simp

lemma veroneseFormPoly_smul {K : Type*} [CommSemiring K] {N : ℕ} (c : K) (l : Fin N → K) :
    veroneseFormPoly (c • l) = Polynomial.C c * veroneseFormPoly l := by
  ext k
  rw [coeff_veroneseFormPoly, Polynomial.coeff_C_mul, coeff_veroneseFormPoly]
  split_ifs <;> simp

lemma natDegree_veroneseFormPoly_le {K : Type*} [Semiring K] {N : ℕ} (hN : 1 ≤ N)
    (l : Fin N → K) :
    (veroneseFormPoly l).natDegree ≤ N - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  have hkN : ¬ k < N := by omega
  simp [coeff_veroneseFormPoly, hkN]

lemma veronesePoint_ne_zero {K : Type*} [Field K] [CharZero K] {N : ℕ} (hN : 1 ≤ N)
    (p : ℤ) {q : ℕ} (hq : 0 < q) :
    veronesePoint K N p q ≠ 0 := by
  intro h
  have h0 := congr_fun h ⟨0, by omega⟩
  simp only [veronesePoint, pow_zero, one_mul, Nat.sub_zero, Pi.zero_apply] at h0
  exact pow_ne_zero (N - 1) (Nat.cast_ne_zero.mpr hq.ne') h0

/-- Evaluating a linear form `l : Fin N → K` on `veronesePoint K N p q` factors as
`q^{N-1} * (veroneseFormPoly l).eval (p / q)`. -/
lemma dotProduct_veronesePoint_eq_pow_mul_eval {K : Type*} [Field K] {N : ℕ} (_ : 1 ≤ N)
    (l : Fin N → K) (p : ℤ) {q : ℕ} (hq : (q : K) ≠ 0) :
    l ⬝ᵥ veronesePoint K N p q =
      (q : K) ^ (N - 1) * (veroneseFormPoly l).eval ((p : K) / (q : K)) := by
  unfold dotProduct veronesePoint veroneseFormPoly
  rw [Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hj : (j : ℕ) ≤ N - 1 := Nat.le_sub_one_of_lt j.isLt
  have hsplit : (q : K) ^ (N - 1) = (q : K) ^ (j : ℕ) * (q : K) ^ (N - 1 - (j : ℕ)) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  rw [div_pow, hsplit]
  have hqj : (q : K) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ hq
  calc
    l j * ((p : K) ^ (j : ℕ) * (q : K) ^ (N - 1 - (j : ℕ)))
      = l j * (q : K) ^ (N - 1 - (j : ℕ)) * ((q : K) ^ (j : ℕ) * ((p : K) ^ (j : ℕ) / (q : K) ^ (j : ℕ))) := by
        rw [mul_div_cancel₀ _ hqj]; ring
    _ = (q : K) ^ (j : ℕ) * (q : K) ^ (N - 1 - (j : ℕ)) *
          (l j * ((p : K) ^ (j : ℕ) / (q : K) ^ (j : ℕ))) := by ring

/-- Exact archimedean sup-norm `(max |p| q) ^ (N - 1)` of `veronesePoint K N p q`. -/
theorem infiniteNorm_veronesePoint_eq {K : Type} [Field K] [NumberField K]
    {N : ℕ} (hN : 1 ≤ N) (w : NumberField.InfinitePlace K) (p : ℤ) {q : ℕ} (hq : 0 < q) :
    infiniteNorm w (veronesePoint K N p q) = (max (p.natAbs : ℝ) (q : ℝ)) ^ (N - 1) := by
  set M : ℝ := max (p.natAbs : ℝ) (q : ℝ)
  have hp : w (p : K) = (p.natAbs : ℝ) := by
    rw [← NumberField.InfinitePlace.norm_embedding_eq w (p : K), map_intCast, Complex.norm_intCast]
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hq_val : w (q : K) = (q : ℝ) := by
    rw [← NumberField.InfinitePlace.norm_embedding_eq w (q : K), map_natCast, Complex.norm_natCast]
  have hp_le : (p.natAbs : ℝ) ≤ M := le_max_left _ _
  have hq_le : (q : ℝ) ≤ M := le_max_right _ _
  have hM_nn : 0 ≤ M := le_trans (by positivity) hq_le
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  unfold infiniteNorm
  apply le_antisymm
  · refine ciSup_le fun j => ?_
    have hj : (j : ℕ) ≤ N - 1 := Nat.le_sub_one_of_lt j.isLt
    simp only [veronesePoint, map_mul, map_pow, hp, hq_val]
    calc
      (p.natAbs : ℝ) ^ (j : ℕ) * (q : ℝ) ^ (N - 1 - (j : ℕ))
        ≤ M ^ (j : ℕ) * M ^ (N - 1 - (j : ℕ)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hp_le _)
            (pow_le_pow_left₀ (by positivity) hq_le _) (by positivity) (pow_nonneg hM_nn _)
      _ = M ^ (N - 1) := by rw [← pow_add, Nat.add_sub_of_le hj]
  · rcases le_total (p.natAbs : ℝ) (q : ℝ) with hpq | hqp
    · have hM_eq : M = (q : ℝ) := max_eq_right hpq
      rw [hM_eq]
      refine Finite.le_ciSup_of_le ⟨0, by omega⟩ ?_
      simp [veronesePoint, hq_val]
    · have hM_eq : M = (p.natAbs : ℝ) := max_eq_left hqp
      rw [hM_eq]
      refine Finite.le_ciSup_of_le ⟨N - 1, by omega⟩ ?_
      simp [veronesePoint, hp]

/-- Exact non-archimedean sup-norm `1` of `veronesePoint K N p q` for coprime `(p, q)`. -/
theorem finiteNorm_veronesePoint_eq_one {K : Type} [Field K] [NumberField K]
    {N : ℕ} (hN : 1 ≤ N) (v : NumberField.FinitePlace K)
    {p : ℤ} {q : ℕ} (_ : 0 < q) (hcop : Nat.Coprime p.natAbs q) :
    finiteNorm v (veronesePoint K N p q) = 1 := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hnat_le : ∀ k : ℕ, v (k : K) ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (NumberField.FinitePlace.add_le v (k : K) 1).trans (max_le ih (by simp))
  have hint_le : ∀ m : ℤ, v (m : K) ≤ 1 := by
    intro m
    rcases Int.natAbs_eq m with hm | hm
    · rw [hm, Int.cast_natCast]; exact hnat_le m.natAbs
    · rw [hm, Int.cast_neg, Int.cast_natCast, map_neg_eq_map]; exact hnat_le m.natAbs
  unfold finiteNorm
  apply le_antisymm
  · refine ciSup_le fun j => ?_
    simp only [veronesePoint, map_mul, map_pow]
    calc
      v (p : K) ^ (j : ℕ) * v (q : K) ^ (N - 1 - (j : ℕ))
        ≤ 1 ^ (j : ℕ) * 1 ^ (N - 1 - (j : ℕ)) :=
          mul_le_mul (pow_le_pow_left₀ (apply_nonneg v _) (hint_le p) _)
            (pow_le_pow_left₀ (apply_nonneg v _) (hnat_le q) _) (by positivity) (by positivity)
      _ = 1 := by simp
  · have hcop_pow : Nat.Coprime (p ^ (N - 1)).natAbs (q ^ (N - 1)) := by
      rw [Int.natAbs_pow]
      exact hcop.pow (N - 1) (N - 1)
    have hgcd : Int.gcd (p ^ (N - 1)) ((q ^ (N - 1) : ℕ) : ℤ) = 1 := by
      simpa [Int.gcd] using hcop_pow
    have hbez :
        p ^ (N - 1) * Int.gcdA (p ^ (N - 1)) ((q ^ (N - 1) : ℕ) : ℤ) +
          ((q ^ (N - 1) : ℕ) : ℤ) * Int.gcdB (p ^ (N - 1)) ((q ^ (N - 1) : ℕ) : ℤ) = 1 := by
      have h1 := Int.gcd_eq_gcd_ab (p ^ (N - 1)) ((q ^ (N - 1) : ℕ) : ℤ)
      rw [hgcd] at h1
      exact_mod_cast h1.symm
    let a : ℤ := Int.gcdA (p ^ (N - 1)) ((q ^ (N - 1) : ℕ) : ℤ)
    let b : ℤ := Int.gcdB (p ^ (N - 1)) ((q ^ (N - 1) : ℕ) : ℤ)
    have hbezK : (p : K) ^ (N - 1) * (a : K) + (q : K) ^ (N - 1) * (b : K) = 1 := by
      have hc := congr_arg (Int.cast : ℤ → K) hbez
      push_cast at hc
      exact hc
    have h1_le :
        (1 : ℝ) ≤ max (v ((p : K) ^ (N - 1) * (a : K))) (v ((q : K) ^ (N - 1) * (b : K))) := by
      calc
        (1 : ℝ) = v 1 := (map_one v.val).symm
        _ = v ((p : K) ^ (N - 1) * (a : K) + (q : K) ^ (N - 1) * (b : K)) := by rw [hbezK]
        _ ≤ max _ _ := NumberField.FinitePlace.add_le v _ _
    refine h1_le.trans (max_le ?_ ?_)
    · rw [map_mul]
      calc
        v ((p : K) ^ (N - 1)) * v (a : K)
          ≤ v ((p : K) ^ (N - 1)) * 1 := mul_le_mul_of_nonneg_left (hint_le a) (apply_nonneg v _)
        _ = v ((p : K) ^ (N - 1)) := mul_one _
        _ ≤ ⨆ j : Fin N, v (veronesePoint K N p q j) :=
          Finite.le_ciSup_of_le ⟨N - 1, by omega⟩ (by simp [veronesePoint])
    · rw [map_mul]
      calc
        v ((q : K) ^ (N - 1)) * v (b : K)
          ≤ v ((q : K) ^ (N - 1)) * 1 := mul_le_mul_of_nonneg_left (hint_le b) (apply_nonneg v _)
        _ = v ((q : K) ^ (N - 1)) := mul_one _
        _ ≤ ⨆ j : Fin N, v (veronesePoint K N p q j) :=
          Finite.le_ciSup_of_le ⟨0, by omega⟩ (by simp [veronesePoint])

/-- Exact projective `affineHeight` identity
`affineHeight (veronesePoint K N p q) = (N - 1) * log (max |p| q)` for coprime `(p, q)`. -/
theorem affineHeight_veronesePoint_eq {K : Type} [Field K] [NumberField K]
    {N : ℕ} (hN : 1 ≤ N) {p : ℤ} {q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q) :
    affineHeight (veronesePoint K N p q) =
      ((N - 1 : ℕ) : ℝ) * Real.log (max (p.natAbs : ℝ) (q : ℝ)) := by
  have hrel :
      relativeLogHeight (veronesePoint K N p q) =
        ((max (p.natAbs : ℝ) (q : ℝ)) ^ (N - 1)) ^ (Module.finrank ℚ K) := by
    unfold relativeLogHeight
    simp only [infiniteNorm_veronesePoint_eq hN _ p hq,
      finiteNorm_veronesePoint_eq_one hN _ hq hcop, finprod_one, mul_one]
    rw [Finset.prod_pow_eq_pow_sum, ← NumberField.totalWeight_eq_sum_mult,
      NumberField.totalWeight_eq_finrank]
  have hfin_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  unfold affineHeight
  rw [hrel, Real.log_pow, Real.log_pow, mul_div_cancel_left₀ _ hfin_pos.ne']

/-! ## Section 2: Local Minimal-Polynomial Staircase Filtration and Capacity Lower Bound -/

/-- The canonical minimal polynomial of `(α : ℂ)` over `K` when `ℂ` is viewed as a `K`-algebra via
`w.embedding : K →+* ℂ`. -/
noncomputable def localMinpoly (K : Type) [Field K] [NumberField K] (α : ℝ)
    (w : NumberField.InfinitePlace K) : K[X] :=
  let : Algebra K ℂ := w.embedding.toAlgebra
  minpoly K (α : ℂ)

/-- Local residual degree `e_w = deg_K minpoly_{K, w}(α) ∈ {1, ..., [ℚ(α) : ℚ]}` of `α ∈ ℝ` at an
infinite place `w` of `K`. -/
noncomputable def localResidualDeg (K : Type) [Field K] [NumberField K] (α : ℝ)
    (w : NumberField.InfinitePlace K) : ℕ :=
  (localMinpoly K α w).natDegree

/-- Vanishing multiplicity at `(α : ℂ)` of `(veroneseFormPoly l).map w.embedding`. -/
noncomputable def veroneseLocalJetOrder {K : Type} [Field K] [NumberField K] {N : ℕ}
    (α : ℝ) (w : NumberField.InfinitePlace K) (l : Fin N → K) : ℕ :=
  ((veroneseFormPoly l).map w.embedding).rootMultiplicity (α : ℂ)

/-- Maximum total vanishing order `∑_{j=0}^{N-1} ⌊j / e_w⌋` of any `K`-linearly independent
`N`-tuple of Veronese forms at an infinite place `w`. -/
noncomputable def veronesePlaceCapacity (K : Type) [Field K] [NumberField K] (N : ℕ) (α : ℝ)
    (w : NumberField.InfinitePlace K) : ℕ :=
  ∑ j ∈ Finset.range N, (j / localResidualDeg K α w)

/-- Weighted global Veronese vanishing capacity `∑_w w.mult * veronesePlaceCapacity K N α w` across
all infinite places of `K`. -/
noncomputable def veroneseTotalCapacity (K : Type) [Field K] [NumberField K] (N : ℕ) (α : ℝ) : ℕ :=
  ∑ w : NumberField.InfinitePlace K, w.mult * veronesePlaceCapacity K N α w

lemma ringHom_comp_algebraMap_rat_eq {K : Type*} [Field K] [CharZero K] (σ : K →+* ℂ) :
    σ.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := by
  ext r
  simp

lemma aeval_complex_ofReal_rat_poly (f : ℚ[X]) (α : ℝ) :
    Polynomial.aeval (α : ℂ) f = ((Polynomial.aeval α f : ℝ) : ℂ) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial n a =>
    simp [Polynomial.aeval_monomial]

lemma local_isIntegral_and_dvd_map_minpoly (K : Type) [Field K] [NumberField K]
    {α : ℝ} (hα : IsAlgebraic ℚ α) (w : NumberField.InfinitePlace K) :
    let : Algebra K ℂ := w.embedding.toAlgebra
    IsIntegral K (α : ℂ) ∧
      localMinpoly K α w ∣ (minpoly ℚ α).map (algebraMap ℚ K) := by
  let : Algebra K ℂ := w.embedding.toAlgebra
  have hα_int : IsIntegral ℚ α := hα.isIntegral
  have hf_monic : ((minpoly ℚ α).map (algebraMap ℚ K)).Monic :=
    (minpoly.monic hα_int).map (algebraMap ℚ K)
  have hf_eval :
      Polynomial.aeval (R := K) (α : ℂ)
        ((minpoly ℚ α).map (algebraMap ℚ K)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    change Polynomial.eval₂ (w.embedding.comp (algebraMap ℚ K)) (α : ℂ) (minpoly ℚ α) = 0
    rw [ringHom_comp_algebraMap_rat_eq w.embedding,
      ← Polynomial.aeval_def, aeval_complex_ofReal_rat_poly, minpoly.aeval ℚ α,
      Complex.ofReal_zero]
  have hint : IsIntegral K (α : ℂ) := ⟨(minpoly ℚ α).map (algebraMap ℚ K), hf_monic, hf_eval⟩
  exact ⟨hint, minpoly.dvd K (α : ℂ) hf_eval⟩

lemma localResidualDeg_pos_and_le (K : Type) [Field K] [NumberField K]
    {α : ℝ} (hα : IsAlgebraic ℚ α) (w : NumberField.InfinitePlace K) :
    1 ≤ localResidualDeg K α w ∧
      localResidualDeg K α w ≤ (minpoly ℚ α).natDegree := by
  let : Algebra K ℂ := w.embedding.toAlgebra
  obtain ⟨hint, hdvd⟩ := local_isIntegral_and_dvd_map_minpoly K hα w
  have hpos : 0 < localResidualDeg K α w := by
    unfold localResidualDeg localMinpoly
    exact minpoly.natDegree_pos hint
  have hmonic : ((minpoly ℚ α).map (algebraMap ℚ K)).Monic :=
    (minpoly.monic hα.isIntegral).map (algebraMap ℚ K)
  have hle : localResidualDeg K α w ≤ ((minpoly ℚ α).map (algebraMap ℚ K)).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hmonic.ne_zero
  exact ⟨Nat.succ_le_of_lt hpos, hle.trans Polynomial.natDegree_map_le⟩

lemma localMinpoly_pow_dvd_iff_rootMultiplicity (K : Type) [Field K] [NumberField K]
    {α : ℝ} (hα : IsAlgebraic ℚ α) (w : NumberField.InfinitePlace K) (m : ℕ) (P : K[X]) :
    (localMinpoly K α w) ^ m ∣ P ↔
      P = 0 ∨ m ≤ (P.map w.embedding).rootMultiplicity (α : ℂ) := by
  let : Algebra K ℂ := w.embedding.toAlgebra
  obtain ⟨hint, _⟩ := local_isIntegral_and_dvd_map_minpoly K hα w
  set g : K[X] := localMinpoly K α w
  have hg_irr : Irreducible g := minpoly.irreducible hint
  have hg_ne : g ≠ 0 := hg_irr.ne_zero
  have hg_map_ne : g.map w.embedding ≠ 0 := Polynomial.map_ne_zero hg_ne
  have hg_sep : (g.map w.embedding).Separable := hg_irr.separable.map
  have hg_root : (g.map w.embedding).IsRoot (α : ℂ) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    exact minpoly.aeval K (α : ℂ)
  have hg_mult_one : (g.map w.embedding).rootMultiplicity (α : ℂ) = 1 := by
    have hle1 : (g.map w.embedding).rootMultiplicity (α : ℂ) ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ (g.map w.embedding).rootMultiplicity (α : ℂ) := by omega
      have hdvd2 : (Polynomial.X - Polynomial.C (α : ℂ)) ^ 2 ∣ g.map w.embedding :=
        (pow_dvd_pow _ h2).trans (Polynomial.pow_rootMultiplicity_dvd _ (α : ℂ))
      rcases hdvd2 with ⟨q, hq⟩
      have hdvd_g : Polynomial.X - Polynomial.C (α : ℂ) ∣ g.map w.embedding :=
        ⟨(Polynomial.X - Polynomial.C (α : ℂ)) * q, by rw [hq]; ring⟩
      have hdvd_dg :
          Polynomial.X - Polynomial.C (α : ℂ) ∣ Polynomial.derivative (g.map w.embedding) := by
        rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
        refine ⟨Polynomial.C 2 * q +
          (Polynomial.X - Polynomial.C (α : ℂ)) * Polynomial.derivative q, ?_⟩
        norm_num
        ring
      have hu : IsUnit (Polynomial.X - Polynomial.C (α : ℂ)) :=
        hg_sep.isUnit_of_dvd' hdvd_g hdvd_dg
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at hdeg0
      omega
    have hpos : 0 < (g.map w.embedding).rootMultiplicity (α : ℂ) :=
      (Polynomial.rootMultiplicity_pos hg_map_ne).mpr hg_root
    omega
  constructor
  · rintro ⟨Q, rfl⟩
    by_cases hQ : Q = 0
    · exact Or.inl (by simp [hQ])
    · right
      have hgm_mult : ((g ^ m).map w.embedding).rootMultiplicity (α : ℂ) = m := by
        induction m with
        | zero =>
          simp only [pow_zero, Polynomial.map_one]
          exact Polynomial.rootMultiplicity_eq_zero (by simp)
        | succ k ih =>
          rw [pow_succ, Polynomial.map_mul,
            Polynomial.rootMultiplicity_mul
              (mul_ne_zero (Polynomial.map_ne_zero (pow_ne_zero k hg_ne)) hg_map_ne),
            ih, hg_mult_one]
      have hmul :
          (((g ^ m) * Q).map w.embedding).rootMultiplicity (α : ℂ) =
            ((g ^ m).map w.embedding).rootMultiplicity (α : ℂ) +
              (Q.map w.embedding).rootMultiplicity (α : ℂ) := by
        rw [Polynomial.map_mul]
        exact Polynomial.rootMultiplicity_mul
          (mul_ne_zero (Polynomial.map_ne_zero (pow_ne_zero m hg_ne)) (Polynomial.map_ne_zero hQ))
      rw [hmul, hgm_mult]
      exact Nat.le_add_right m _
  · revert P
    induction m with
    | zero =>
      intro P _
      simp
    | succ k ih =>
      intro P hP
      rcases hP with rfl | hmult
      · exact dvd_zero _
      · by_cases hP0 : P = 0
        · subst hP0; exact dvd_zero _
        · have hP_map_ne : P.map w.embedding ≠ 0 := Polynomial.map_ne_zero hP0
          have hpos : 0 < (P.map w.embedding).rootMultiplicity (α : ℂ) := by omega
          have hroot : (P.map w.embedding).IsRoot (α : ℂ) :=
            (Polynomial.rootMultiplicity_pos hP_map_ne).mp hpos
          have haeval : @Polynomial.aeval K ℂ _ _ w.embedding.toAlgebra (α : ℂ) P = 0 := by
            rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hroot
            exact hroot
          have hg_dvd : g ∣ P := minpoly.dvd K (α : ℂ) haeval
          rcases hg_dvd with ⟨Q, rfl⟩
          have hQ0 : Q ≠ 0 := right_ne_zero_of_mul hP0
          have hmul :
              ((g * Q).map w.embedding).rootMultiplicity (α : ℂ) =
                (g.map w.embedding).rootMultiplicity (α : ℂ) +
                  (Q.map w.embedding).rootMultiplicity (α : ℂ) := by
            rw [Polynomial.map_mul]
            exact Polynomial.rootMultiplicity_mul (mul_ne_zero hg_map_ne (Polynomial.map_ne_zero hQ0))
          rw [hmul, hg_mult_one] at hmult
          have hQ_dvd : g ^ k ∣ Q := ih Q (Or.inr (by omega))
          rw [pow_succ']
          exact mul_dvd_mul_left g hQ_dvd

/-- `K`-linear subspace of forms `l : Fin N → K` whose polynomial `veroneseFormPoly l` is divisible
by `(localMinpoly K α w) ^ m` (equivalently, vanishes at `(α : ℂ)` under `w` to order `≥ m`). -/
noncomputable def veroneseJetSubspace (K : Type) [Field K] [NumberField K] (N : ℕ) (α : ℝ)
    (w : NumberField.InfinitePlace K) (m : ℕ) : Submodule K (Fin N → K) where
  carrier := {l : Fin N → K | (localMinpoly K α w) ^ m ∣ veroneseFormPoly l}
  zero_mem' := by
    change (localMinpoly K α w) ^ m ∣ veroneseFormPoly (0 : Fin N → K)
    rw [(veroneseFormPoly_eq_zero_iff 0).mpr rfl]
    exact dvd_zero _
  add_mem' := by
    intro l₁ l₂ h₁ h₂
    change (localMinpoly K α w) ^ m ∣ veroneseFormPoly (l₁ + l₂)
    rw [veroneseFormPoly_add]
    exact dvd_add h₁ h₂
  smul_mem' := by
    intro c l hl
    change (localMinpoly K α w) ^ m ∣ veroneseFormPoly (c • l)
    rw [veroneseFormPoly_smul]
    exact dvd_mul_of_dvd_right hl _

/-- **Staircase Subspace Dimension Bound**:
At every infinite place `w` of `K`, the `K`-subspace `veroneseJetSubspace K N α w m` has
`K`-dimension at most `N - m * localResidualDeg K α w`. -/
theorem finrank_veroneseJetSubspace_le (K : Type) [Field K] [NumberField K] (N : ℕ)
    {α : ℝ} (hα : IsAlgebraic ℚ α) (w : NumberField.InfinitePlace K) (m : ℕ) :
    Module.finrank K (veroneseJetSubspace K N α w m) ≤ N - m * localResidualDeg K α w := by
  let : Algebra K ℂ := w.embedding.toAlgebra
  obtain ⟨hint, _⟩ := local_isIntegral_and_dvd_map_minpoly K hα w
  set e : ℕ := localResidualDeg K α w
  set g : K[X] := localMinpoly K α w
  have hg_monic : g.Monic := minpoly.monic hint
  have hg_deg : (g ^ m).natDegree = m * e := by
    rw [hg_monic.natDegree_pow]; rfl
  let projTop : veroneseJetSubspace K N α w m →ₗ[K] (Fin (N - m * e) → K) :=
    { toFun := fun l i => l.1 ⟨m * e + (i : ℕ), by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective projTop := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro l hl
    rw [LinearMap.mem_ker] at hl
    apply Subtype.ext
    change l.1 = 0
    rw [← veroneseFormPoly_eq_zero_iff]
    by_contra hP_ne
    have hdeg_ge : m * e ≤ (veroneseFormPoly l.1).natDegree := by
      rw [← hg_deg]
      exact Polynomial.natDegree_le_of_dvd l.2 hP_ne
    have hdeg_lt : (veroneseFormPoly l.1).natDegree < N := by
      by_cases hN0 : N = 0
      · subst hN0
        have : l.1 = 0 := Subsingleton.elim _ _
        exact False.elim (hP_ne ((veroneseFormPoly_eq_zero_iff l.1).mpr this))
      · have hle := natDegree_veroneseFormPoly_le (Nat.pos_of_ne_zero hN0) l.1
        omega
    let idx : Fin (N - m * e) := ⟨(veroneseFormPoly l.1).natDegree - m * e, by omega⟩
    have hcoeff_zero : (veroneseFormPoly l.1).coeff (veroneseFormPoly l.1).natDegree = 0 := by
      rw [coeff_veroneseFormPoly]
      simp only [hdeg_lt, ↓reduceDIte]
      have hidx := congr_fun hl idx
      dsimp only [projTop, LinearMap.coe_mk, AddHom.coe_mk, idx] at hidx
      convert hidx using 2
      ext
      dsimp
      omega
    exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne hcoeff_zero
  calc
    Module.finrank K (veroneseJetSubspace K N α w m)
      ≤ Module.finrank K (Fin (N - m * e) → K) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = N - m * e := by simp

/-- Exact combinatorial staircase identity
`∑_{m=1}^{N-1} (N - m * e) = ∑_{j=0}^{N-1} (j / e)` for all `N ≥ 1` and `e ≥ 1`. -/
lemma sum_sub_mul_eq_sum_div {N e : ℕ} (hN : 1 ≤ N) (he : 1 ≤ e) :
    ∑ m ∈ Finset.Icc 1 (N - 1), (N - m * e) = ∑ j ∈ Finset.range N, (j / e) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = k + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  clear hN
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [Nat.add_sub_cancel]
    have hsplit :
        ∑ m ∈ Finset.Icc 1 (k + 1), (k + 2 - m * e) =
          (∑ m ∈ Finset.Icc 1 k, (k + 2 - m * e)) + (k + 2 - (k + 1) * e) := by
      have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
      have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hins, Finset.sum_insert hmem, add_comm]
    rw [hsplit]
    have hstep :
        ∀ m ∈ Finset.Icc 1 k,
          k + 2 - m * e = (k + 1 - m * e) + if m * e ≤ k + 1 then 1 else 0 := by
      intro m _
      split_ifs <;> omega
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, add_assoc]
    congr 1
    have htail :
        k + 2 - (k + 1) * e = if (k + 1) * e ≤ k + 1 then 1 else 0 := by
      rcases eq_or_lt_of_le he with rfl | hgt
      · simp
      · have hmul : k + 2 ≤ (k + 1) * e := by nlinarith
        have hnot : ¬ (k + 1) * e ≤ k + 1 := by omega
        simp only [hnot, ↓reduceIte]
        omega
    rw [htail]
    have hcomb :
        (∑ x ∈ Finset.Icc 1 k, if x * e ≤ k + 1 then 1 else 0) +
          (if (k + 1) * e ≤ k + 1 then 1 else 0) =
        ∑ x ∈ Finset.Icc 1 (k + 1), if x * e ≤ k + 1 then 1 else 0 := by
      have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
      have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hins, Finset.sum_insert hmem, add_comm]
    rw [hcomb, ← Finset.card_filter]
    have hfilt :
        (Finset.Icc 1 (k + 1)).filter (fun x => x * e ≤ k + 1) =
          Finset.Icc 1 ((k + 1) / e) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, _⟩, hxe⟩
        exact ⟨h1, (Nat.le_div_iff_mul_le (by omega)).mpr hxe⟩
      · rintro ⟨h1, hxdiv⟩
        have hxe : x * e ≤ k + 1 := (Nat.le_div_iff_mul_le (by omega)).mp hxdiv
        have hxle : x ≤ k + 1 := le_trans (Nat.le_mul_of_pos_right x (by omega)) hxe
        exact ⟨⟨h1, hxle⟩, hxe⟩
    rw [hfilt, Nat.card_Icc]
    exact Nat.add_sub_cancel _ 1

/-- Real upper bound `(veronesePlaceCapacity K N α w : ℝ) ≤ N * (N - 1) / (2 * e_w)`. -/
lemma veronesePlaceCapacity_cast_le (K : Type) [Field K] [NumberField K] {N : ℕ} (hN : 1 ≤ N)
    {α : ℝ} (hα : IsAlgebraic ℚ α) (w : NumberField.InfinitePlace K) :
    (veronesePlaceCapacity K N α w : ℝ) ≤
      (N : ℝ) * ((N : ℝ) - 1) / (2 * (localResidualDeg K α w : ℝ)) := by
  set e : ℕ := localResidualDeg K α w
  have he : 1 ≤ e := (localResidualDeg_pos_and_le K hα w).1
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one he)
  have hmul :
      (e : ℝ) * (veronesePlaceCapacity K N α w : ℝ) ≤ ∑ j ∈ Finset.range N, (j : ℝ) := by
    unfold veronesePlaceCapacity
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    exact_mod_cast Nat.mul_div_le j e
  have hsum_range :
      ∑ j ∈ Finset.range N, (j : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    have hnat : 2 * ∑ j ∈ Finset.range N, j = N * (N - 1) := by
      rw [Finset.sum_range_id, Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd]
    have hcast : (2 : ℝ) * ∑ j ∈ Finset.range N, (j : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
      have hc := congr_arg (Nat.cast : ℕ → ℝ) hnat
      push_cast at hc
      rw [Nat.cast_sub hN] at hc
      simpa using hc
    linarith
  rw [hsum_range] at hmul
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Frame Vanishing-Order Sum Theorem**:
For every `K`-linearly independent `N`-tuple of forms `b : Fin N → (Fin N → K)` (`1 ≤ N`), the sum
of vanishing multiplicities at `(α : ℂ)` under `w` is at most `veronesePlaceCapacity K N α w`. -/
theorem sum_veroneseLocalJetOrder_le_placeCapacity (K : Type) [Field K] [NumberField K]
    {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : IsAlgebraic ℚ α)
    (w : NumberField.InfinitePlace K) {b : Fin N → (Fin N → K)}
    (hb : LinearIndependent K b) :
    ∑ i : Fin N, veroneseLocalJetOrder α w (b i) ≤ veronesePlaceCapacity K N α w := by
  have hb_ne : ∀ i : Fin N, b i ≠ 0 := fun i => hb.ne_zero i
  have hP_ne : ∀ i : Fin N, (veroneseFormPoly (b i)).map w.embedding ≠ 0 := by
    intro i
    exact Polynomial.map_ne_zero (mt (veroneseFormPoly_eq_zero_iff (b i)).mp (hb_ne i))
  have hord_le : ∀ i : Fin N, veroneseLocalJetOrder α w (b i) ≤ N - 1 := by
    intro i
    unfold veroneseLocalJetOrder
    set P_i : ℂ[X] := (veroneseFormPoly (b i)).map w.embedding
    have hdvd_pow : (Polynomial.X - Polynomial.C (α : ℂ)) ^ (P_i.rootMultiplicity (α : ℂ)) ∣ P_i :=
      Polynomial.pow_rootMultiplicity_dvd P_i (α : ℂ)
    have hdeg_pow :
        ((Polynomial.X - Polynomial.C (α : ℂ)) ^ (P_i.rootMultiplicity (α : ℂ))).natDegree =
          P_i.rootMultiplicity (α : ℂ) := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    calc
      P_i.rootMultiplicity (α : ℂ)
        = ((Polynomial.X - Polynomial.C (α : ℂ)) ^ (P_i.rootMultiplicity (α : ℂ))).natDegree :=
          hdeg_pow.symm
      _ ≤ P_i.natDegree := Polynomial.natDegree_le_of_dvd hdvd_pow (hP_ne i)
      _ ≤ (veroneseFormPoly (b i)).natDegree := Polynomial.natDegree_map_le
      _ ≤ N - 1 := natDegree_veroneseFormPoly_le hN (b i)
  have hlayer :
      ∀ i : Fin N,
        veroneseLocalJetOrder α w (b i) =
          ∑ m ∈ Finset.Icc 1 (N - 1),
            if m ≤ veroneseLocalJetOrder α w (b i) then 1 else 0 := by
    intro i
    set k := veroneseLocalJetOrder α w (b i)
    have hk : k ≤ N - 1 := hord_le i
    rw [← Finset.card_filter]
    have hfilt : (Finset.Icc 1 (N - 1)).filter (fun m => m ≤ k) = Finset.Icc 1 k := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  calc
    ∑ i : Fin N, veroneseLocalJetOrder α w (b i)
      = ∑ i : Fin N, ∑ m ∈ Finset.Icc 1 (N - 1),
          if m ≤ veroneseLocalJetOrder α w (b i) then 1 else 0 :=
        Finset.sum_congr rfl fun i _ => hlayer i
    _ = ∑ m ∈ Finset.Icc 1 (N - 1), ∑ i : Fin N,
          if m ≤ veroneseLocalJetOrder α w (b i) then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ m ∈ Finset.Icc 1 (N - 1), (N - m * localResidualDeg K α w) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [← Finset.card_filter]
        set S : Finset (Fin N) :=
          Finset.univ.filter (fun i : Fin N => m ≤ veroneseLocalJetOrder α w (b i))
        have hmem_sub : ∀ i : S, b i.1 ∈ veroneseJetSubspace K N α w m := by
          intro i
          have hi : m ≤ veroneseLocalJetOrder α w (b i.1) := (Finset.mem_filter.mp i.2).2
          exact (localMinpoly_pow_dvd_iff_rootMultiplicity K hα w m
            (veroneseFormPoly (b i.1))).mpr (Or.inr hi)
        let b_sub : S → veroneseJetSubspace K N α w m := fun i => ⟨b i.1, hmem_sub i⟩
        have hb_sub : LinearIndependent K b_sub := by
          have hcomp : (Submodule.subtype (veroneseJetSubspace K N α w m)) ∘ b_sub =
              b ∘ Subtype.val := rfl
          exact LinearIndependent.of_comp (Submodule.subtype _)
            (hcomp.symm ▸ hb.comp Subtype.val Subtype.val_injective)
        have hcard_le : Fintype.card S ≤ Module.finrank K (veroneseJetSubspace K N α w m) :=
          hb_sub.fintype_card_le_finrank
        rw [Fintype.card_coe] at hcard_le
        exact hcard_le.trans (finrank_veroneseJetSubspace_le K N hα w m)
    _ = veronesePlaceCapacity K N α w := by
        unfold veronesePlaceCapacity
        exact sum_sub_mul_eq_sum_div hN (localResidualDeg_pos_and_le K hα w).1

/-- Elementary algebraic lower bound on `‖P.eval ζ‖` near `(α : ℂ)` of exact order
`P.rootMultiplicity (α : ℂ)` for any nonzero polynomial `P ∈ ℂ[X]`. -/
lemma exists_poly_norm_lower_bound_near_point {P : ℂ[X]} (hP : P ≠ 0) (α : ℝ) :
    ∃ δ c : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < c ∧
      ∀ z : ℝ, |α - z| ≤ δ →
        c * |α - z| ^ (P.rootMultiplicity (α : ℂ)) ≤ ‖P.eval (z : ℂ)‖ := by
  set k : ℕ := P.rootMultiplicity (α : ℂ)
  obtain ⟨Q, hPQ⟩ := Polynomial.pow_rootMultiplicity_dvd P (α : ℂ)
  have hQ_ne : Q ≠ 0 := by
    intro h0; apply hP; rw [hPQ, h0, mul_zero]
  have hQ_eval_ne : Q.eval (α : ℂ) ≠ 0 := by
    intro hroot
    have hdvdQ : Polynomial.X - Polynomial.C (α : ℂ) ∣ Q :=
      Polynomial.dvd_iff_isRoot.mpr hroot
    rcases hdvdQ with ⟨Q₁, rfl⟩
    have hdvd_succ : (Polynomial.X - Polynomial.C (α : ℂ)) ^ (k + 1) ∣ P := by
      refine ⟨Q₁, ?_⟩
      rw [hPQ, pow_succ]
      ring
    have hle_k : k + 1 ≤ k := (Polynomial.le_rootMultiplicity_iff hP).mpr hdvd_succ
    omega
  have hsub_root : (Q - Polynomial.C (Q.eval (α : ℂ))).IsRoot (α : ℂ) := by
    simp [Polynomial.IsRoot.def]
  obtain ⟨R, hQR⟩ := Polynomial.dvd_iff_isRoot.mpr hsub_root
  have hQ_decomp : Q = Polynomial.C (Q.eval (α : ℂ)) + (Polynomial.X - Polynomial.C (α : ℂ)) * R := by
    calc
      Q = Polynomial.C (Q.eval (α : ℂ)) + (Q - Polynomial.C (Q.eval (α : ℂ))) := by ring
      _ = Polynomial.C (Q.eval (α : ℂ)) + (Polynomial.X - Polynomial.C (α : ℂ)) * R := by rw [hQR]
  let B : ℝ := |α| + 1
  have hB_pos : 0 < B := by dsimp only [B]; linarith [abs_nonneg α]
  let M_R : ℝ := ∑ i ∈ R.support, ‖R.coeff i‖ * B ^ i
  have hMR_nn : 0 ≤ M_R :=
    Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg hB_pos.le _)
  have hQ_pos : 0 < ‖Q.eval (α : ℂ)‖ := norm_pos_iff.mpr hQ_eval_ne
  let δ : ℝ := min (1 / 2) (‖Q.eval (α : ℂ)‖ / (2 * (M_R + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, ‖Q.eval (α : ℂ)‖ / 2, hδ_pos, min_le_left _ _, by positivity, ?_⟩
  intro z hz
  have hz_le_half : |α - z| ≤ 1 / 2 := hz.trans (min_le_left _ _)
  have hz_norm_le_B : ‖(z : ℂ)‖ ≤ B := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have : |z| ≤ |α| + |α - z| := by
      calc
        |z| = |α - (α - z)| := by ring_nf
        _ ≤ |α| + |α - z| := abs_sub _ _
    dsimp only [B]
    linarith
  have hR_le : ‖R.eval (z : ℂ)‖ ≤ M_R := by
    rw [Polynomial.eval_eq_sum]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_norm_le_B i) (norm_nonneg _)
  have hdiff_norm : ‖(z : ℂ) - (α : ℂ)‖ = |α - z| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have hrem_le : ‖((z : ℂ) - (α : ℂ)) * R.eval (z : ℂ)‖ ≤ ‖Q.eval (α : ℂ)‖ / 2 := by
    rw [norm_mul, hdiff_norm]
    have hδ_bound : δ ≤ ‖Q.eval (α : ℂ)‖ / (2 * (M_R + 1)) := min_le_right _ _
    calc
      |α - z| * ‖R.eval (z : ℂ)‖
        ≤ δ * M_R := mul_le_mul hz hR_le (norm_nonneg _) hδ_pos.le
      _ ≤ (‖Q.eval (α : ℂ)‖ / (2 * (M_R + 1))) * (M_R + 1) :=
          mul_le_mul hδ_bound (by linarith) hMR_nn (by positivity)
      _ = ‖Q.eval (α : ℂ)‖ / 2 := by
          have hne : M_R + 1 ≠ 0 := by positivity
          field_simp [hne]
  have hQ_lower : ‖Q.eval (α : ℂ)‖ / 2 ≤ ‖Q.eval (z : ℂ)‖ := by
    have hQ_eval :
        Q.eval (z : ℂ) = Q.eval (α : ℂ) + ((z : ℂ) - (α : ℂ)) * R.eval (z : ℂ) := by
      conv_lhs => rw [hQ_decomp]
      simp
    have htri :
        ‖Q.eval (α : ℂ)‖ ≤
          ‖Q.eval (z : ℂ)‖ + ‖-((z : ℂ) - (α : ℂ)) * R.eval (z : ℂ)‖ := by
      have h1 : Q.eval (α : ℂ) = Q.eval (z : ℂ) + (-((z : ℂ) - (α : ℂ)) * R.eval (z : ℂ)) := by
        rw [hQ_eval]; ring
      conv_lhs => rw [h1]
      exact norm_add_le _ _
    rw [neg_mul, norm_neg] at htri
    linarith
  have hP_eval :
      ‖P.eval (z : ℂ)‖ = |α - z| ^ k * ‖Q.eval (z : ℂ)‖ := by
    conv_lhs => rw [hPQ]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, norm_mul, norm_pow, hdiff_norm]
    rfl
  rw [hP_eval, mul_comm]
  exact mul_le_mul_of_nonneg_left hQ_lower (pow_nonneg (abs_nonneg _) _)

/-- **Universal Archimedean Veronese `leftHandSide` Lower Bound**:
For any number field `K`, any real algebraic `α` (`IsAlgebraic ℚ α`), any Veronese dimension
`N ≥ 1`, and any finite family of linear forms `L : Fin R → Fin N → K`, there exist positive
constants `δ₀ > 0` (`δ₀ ≤ 1 / 2`) and `c₀ > 0` depending only on `(K, N, α, L)` such that for
**every** frame pair `(fI, fF)` satisfying `Frames L ∅ fI fF` and **every** coprime `(p : ℤ, q : ℕ)`
(`0 < q`) with `|α - p / q| ≤ δ₀`,
`c₀ * |α - p / q| ^ (veroneseTotalCapacity K N α) ≤ leftHandSide L ∅ fI fF (veronesePoint K N p q)`. -/
theorem veronese_leftHandSide_archimedean_lower_bound
    (K : Type) [Field K] [NumberField K] {N : ℕ} (hN : 1 ≤ N) (R : ℕ)
    {α : ℝ} (hα : IsAlgebraic ℚ α) (L : Fin R → Fin N → K) :
    ∃ δ₀ c₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧ 0 < c₀ ∧
      ∀ (fI : NumberField.InfinitePlace K → Fin N → Fin R)
        (fF : NumberField.FinitePlace K → Fin N → Fin R),
        Frames L ∅ fI fF →
        ∀ {p : ℤ} {q : ℕ}, 0 < q → Nat.Coprime p.natAbs q →
          |α - (p : ℝ) / (q : ℝ)| ≤ δ₀ →
          c₀ * |α - (p : ℝ) / (q : ℝ)| ^ (veroneseTotalCapacity K N α) ≤
            leftHandSide L ∅ fI fF (veronesePoint K N p q) := by
  by_cases hR_pos : 0 < R
  · have : Nonempty (Fin R) := ⟨⟨0, hR_pos⟩⟩
    have hα1_pos : (0 : ℝ) < |α| + 1 := by linarith [abs_nonneg α]
    -- Uniform δ_pair and c_pair across the finite set of pairs (w, r) with L r ≠ 0
    let pairSpec (wr : NumberField.InfinitePlace K × Fin R) : ℝ × ℝ :=
      if h : L wr.2 ≠ 0 then
        let hP : ((veroneseFormPoly (L wr.2)).map wr.1.embedding) ≠ 0 :=
          Polynomial.map_ne_zero (mt (veroneseFormPoly_eq_zero_iff (L wr.2)).mp h)
        (Classical.choose (exists_poly_norm_lower_bound_near_point hP α),
          Classical.choose (Classical.choose_spec (exists_poly_norm_lower_bound_near_point hP α)))
      else (1 / 2, 1)
    have hpair_pos : ∀ wr : NumberField.InfinitePlace K × Fin R,
        0 < (pairSpec wr).1 ∧ (pairSpec wr).1 ≤ 1 / 2 ∧ 0 < (pairSpec wr).2 := by
      intro wr
      dsimp only [pairSpec]
      split_ifs with h
      · set hP : ((veroneseFormPoly (L wr.2)).map wr.1.embedding) ≠ 0 :=
          Polynomial.map_ne_zero (mt (veroneseFormPoly_eq_zero_iff (L wr.2)).mp h)
        have hspec :=
          Classical.choose_spec (Classical.choose_spec (exists_poly_norm_lower_bound_near_point hP α))
        exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
      · norm_num
    have hpair_bound :
        ∀ (w : NumberField.InfinitePlace K) (r : Fin R), L r ≠ 0 →
          ∀ z : ℝ, |α - z| ≤ (pairSpec (w, r)).1 →
            (pairSpec (w, r)).2 * |α - z| ^ (veroneseLocalJetOrder α w (L r)) ≤
              ‖((veroneseFormPoly (L r)).map w.embedding).eval (z : ℂ)‖ := by
      intro w r hr z hz
      have hdif :
          pairSpec (w, r) =
            (let hP : ((veroneseFormPoly (L r)).map w.embedding) ≠ 0 :=
              Polynomial.map_ne_zero (mt (veroneseFormPoly_eq_zero_iff (L r)).mp hr)
             (Classical.choose (exists_poly_norm_lower_bound_near_point hP α),
              Classical.choose (Classical.choose_spec (exists_poly_norm_lower_bound_near_point hP α)))) :=
        dite_eq_left_of_eq_true (eq_true hr)
      set hP : ((veroneseFormPoly (L r)).map w.embedding) ≠ 0 :=
        Polynomial.map_ne_zero (mt (veroneseFormPoly_eq_zero_iff (L r)).mp hr)
      have hspec :=
        Classical.choose_spec (Classical.choose_spec (exists_poly_norm_lower_bound_near_point hP α))
      have hz' : |α - z| ≤ Classical.choose (exists_poly_norm_lower_bound_near_point hP α) := by
        rwa [hdif] at hz
      have hc_eq :
          (pairSpec (w, r)).2 =
            Classical.choose (Classical.choose_spec (exists_poly_norm_lower_bound_near_point hP α)) := by
        rw [hdif]
      rw [hc_eq]
      exact hspec.2.2.2 z hz'
    -- Take minimum δ₀ and c_min across Finset.univ on InfinitePlace K × Fin R
    let δ₀ : ℝ :=
      (Finset.univ : Finset (NumberField.InfinitePlace K × Fin R)).inf'
        Finset.univ_nonempty (fun wr => (pairSpec wr).1)
    have hδ₀_pos_and_le : 0 < δ₀ ∧ δ₀ ≤ 1 / 2 := by
      dsimp only [δ₀]
      constructor
      · rw [Finset.lt_inf'_iff]
        intro wr _
        exact (hpair_pos wr).1
      · obtain ⟨wr₀, hwr₀⟩ :=
          (Finset.univ_nonempty : (Finset.univ : Finset (NumberField.InfinitePlace K × Fin R)).Nonempty)
        exact (Finset.inf'_le _ hwr₀).trans (hpair_pos wr₀).2.1
    let c_min : ℝ :=
      (Finset.univ : Finset (NumberField.InfinitePlace K × Fin R)).inf'
        Finset.univ_nonempty (fun wr => min 1 (pairSpec wr).2)
    have hc_min_pos : 0 < c_min := by
      dsimp only [c_min]
      rw [Finset.lt_inf'_iff]
      intro wr _
      exact lt_min zero_lt_one (hpair_pos wr).2.2
    let c_scale : ℝ := c_min * ((|α| + 1)⁻¹) ^ (N - 1)
    have hc_scale_pos : 0 < c_scale := mul_pos hc_min_pos (pow_pos (inv_pos.mpr hα1_pos) _)
    let c₀ : ℝ := c_scale ^ (N * Module.finrank ℚ K)
    refine ⟨δ₀, c₀, hδ₀_pos_and_le.1, hδ₀_pos_and_le.2, pow_pos hc_scale_pos _, ?_⟩
    intro fI fF hFrames p q hq hcop hdist
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hqK_ne : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    set M : ℝ := max (p.natAbs : ℝ) (q : ℝ)
    have hM_le : M ≤ (q : ℝ) * (|α| + 1) := by
      have hdist_half : |α - (p : ℝ) / (q : ℝ)| ≤ 1 / 2 := hdist.trans hδ₀_pos_and_le.2
      have hpq_le : |(p : ℝ) / (q : ℝ)| ≤ |α| + 1 / 2 := by
        calc
          |(p : ℝ) / (q : ℝ)| = |α - (α - (p : ℝ) / (q : ℝ))| := by ring_nf
          _ ≤ |α| + |α - (p : ℝ) / (q : ℝ)| := abs_sub _ _
          _ ≤ |α| + 1 / 2 := by linarith
      have hp_abs : (p.natAbs : ℝ) ≤ (q : ℝ) * (|α| + 1) := by
        have hp_eq : (p.natAbs : ℝ) = |(p : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [hp_eq]
        rw [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos] at hpq_le
        nlinarith
      refine max_le hp_abs ?_
      have h1_le : (1 : ℝ) ≤ |α| + 1 := by linarith [abs_nonneg α]
      nlinarith
    have hq_div_M : (|α| + 1)⁻¹ ≤ (q : ℝ) / M := by
      have hM_pos : 0 < M := lt_of_lt_of_le hq_pos (le_max_right _ _)
      rw [inv_le_comm₀ hα1_pos (div_pos hq_pos hM_pos), inv_div]
      rwa [div_le_iff₀ hq_pos, mul_comm]
    -- Pointwise place lower bound
    have hplace :
        ∀ w : NumberField.InfinitePlace K,
          (c_scale ^ N * |α - (p : ℝ) / (q : ℝ)| ^ (veronesePlaceCapacity K N α w)) ≤
            ∏ i : Fin N,
              w (L (fI w i) ⬝ᵥ veronesePoint K N p q) /
                infiniteNorm w (veronesePoint K N p q) := by
      intro w
      have hlin : LinearIndependent K (fun i : Fin N => L (fI w i)) := hFrames.1 w
      have hfactor :
          ∀ i : Fin N,
            c_scale * |α - (p : ℝ) / (q : ℝ)| ^ (veroneseLocalJetOrder α w (L (fI w i))) ≤
              w (L (fI w i) ⬝ᵥ veronesePoint K N p q) /
                infiniteNorm w (veronesePoint K N p q) := by
        intro i
        set r := fI w i
        have hr_ne : L r ≠ 0 := hlin.ne_zero i
        have hdist_wr : |α - (p : ℝ) / (q : ℝ)| ≤ (pairSpec (w, r)).1 :=
          hdist.trans (Finset.inf'_le _ (Finset.mem_univ (w, r)))
        have hc_wr : c_min ≤ (pairSpec (w, r)).2 :=
          (Finset.inf'_le _ (Finset.mem_univ (w, r))).trans (min_le_right _ _)
        have hpoly_val := hpair_bound w r hr_ne ((p : ℝ) / (q : ℝ)) hdist_wr
        have hw_eval :
            w (L r ⬝ᵥ veronesePoint K N p q) =
              (q : ℝ) ^ (N - 1) *
                ‖((veroneseFormPoly (L r)).map w.embedding).eval (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)‖ := by
          rw [dotProduct_veronesePoint_eq_pow_mul_eval hN (L r) p hqK_ne, map_mul, map_pow]
          have hq_w : w (q : K) = (q : ℝ) := by
            rw [← NumberField.InfinitePlace.norm_embedding_eq w (q : K), map_natCast,
              Complex.norm_natCast]
          rw [hq_w]
          congr 1
          rw [← NumberField.InfinitePlace.norm_embedding_eq w _]
          congr 1
          have hemb_eval :
              ∀ (P : K[X]) (x : K), w.embedding (P.eval x) = (P.map w.embedding).eval (w.embedding x) := by
            intro P x
            induction P using Polynomial.induction_on' with
            | add P₁ P₂ ih₁ ih₂ =>
              rw [Polynomial.eval_add, map_add, Polynomial.map_add, Polynomial.eval_add, ih₁, ih₂]
            | monomial k a =>
              rw [Polynomial.eval_monomial, map_mul, map_pow, Polynomial.map_monomial,
                Polynomial.eval_monomial]
          rw [hemb_eval]
          congr 1
          rw [map_div₀, map_intCast, map_natCast]
          push_cast
          rfl
        rw [hw_eval, infiniteNorm_veronesePoint_eq hN w p hq, mul_div_right_comm, ← div_pow]
        have hratio_pow : ((|α| + 1)⁻¹) ^ (N - 1) ≤ ((q : ℝ) / M) ^ (N - 1) :=
          pow_le_pow_left₀ (inv_nonneg.mpr hα1_pos.le) hq_div_M (N - 1)
        have hM_pos : 0 < M := lt_of_lt_of_le hq_pos (le_max_right _ _)
        calc
          c_scale * |α - (p : ℝ) / (q : ℝ)| ^ (veroneseLocalJetOrder α w (L r))
            = ((|α| + 1)⁻¹) ^ (N - 1) *
                (c_min * |α - (p : ℝ) / (q : ℝ)| ^ (veroneseLocalJetOrder α w (L r))) := by
              dsimp only [c_scale]; ring
          _ ≤ ((q : ℝ) / M) ^ (N - 1) *
                ((pairSpec (w, r)).2 * |α - (p : ℝ) / (q : ℝ)| ^ (veroneseLocalJetOrder α w (L r))) := by
              refine mul_le_mul hratio_pow
                (mul_le_mul_of_nonneg_right hc_wr (pow_nonneg (abs_nonneg _) _))
                (by positivity) (pow_nonneg (div_nonneg hq_pos.le hM_pos.le) _)
          _ ≤ ((q : ℝ) / M) ^ (N - 1) *
                ‖((veroneseFormPoly (L r)).map w.embedding).eval (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)‖ :=
              mul_le_mul_of_nonneg_left hpoly_val (pow_nonneg (div_nonneg hq_pos.le hM_pos.le) _)
      have hprod_le :
          (∏ i : Fin N,
              (c_scale * |α - (p : ℝ) / (q : ℝ)| ^ (veroneseLocalJetOrder α w (L (fI w i))))) ≤
            ∏ i : Fin N,
              w (L (fI w i) ⬝ᵥ veronesePoint K N p q) /
                infiniteNorm w (veronesePoint K N p q) := by
        refine Finset.prod_le_prod₀
          (fun i _ => mul_nonneg hc_scale_pos.le (pow_nonneg (abs_nonneg _) _))
          (fun i _ => hfactor i)
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum] at hprod_le
      refine le_trans ?_ hprod_le
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc_scale_pos.le _)
      have hsum_le :
          ∑ i : Fin N, veroneseLocalJetOrder α w (L (fI w i)) ≤ veronesePlaceCapacity K N α w :=
        sum_veroneseLocalJetOrder_le_placeCapacity K hN hα w hlin
      have hdist_le1 : |α - (p : ℝ) / (q : ℝ)| ≤ 1 :=
        (hdist.trans hδ₀_pos_and_le.2).trans (by norm_num)
      by_cases hd0 : |α - (p : ℝ) / (q : ℝ)| = 0
      · rw [hd0]
        rcases Nat.eq_zero_or_pos (veronesePlaceCapacity K N α w) with hcap0 | hcap_pos
        · have hsum0 : ∑ i : Fin N, veroneseLocalJetOrder α w (L (fI w i)) = 0 := by omega
          rw [hcap0, hsum0, pow_zero]
        · rw [zero_pow hcap_pos.ne']
          exact pow_nonneg (le_refl 0) _
      · exact pow_le_pow_of_le_one (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd0)).le hdist_le1 hsum_le
    -- Assemble across all infinite places of K
    unfold leftHandSide
    simp only [Finset.prod_empty, mul_one]
    have hplace_pow :
        ∀ w : NumberField.InfinitePlace K,
          (c_scale ^ (N * w.mult) *
              |α - (p : ℝ) / (q : ℝ)| ^ (w.mult * veronesePlaceCapacity K N α w)) ≤
            (∏ i : Fin N,
              (w (L (fI w i) ⬝ᵥ veronesePoint K N p q) /
                infiniteNorm w (veronesePoint K N p q)) ^ w.mult) := by
      intro w
      rw [Finset.prod_pow]
      have hw_pow :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hc_scale_pos.le _) (pow_nonneg (abs_nonneg _) _))
          (hplace w) w.mult
      rwa [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (veronesePlaceCapacity K N α w) w.mult] at hw_pow
    have hall :=
      Finset.prod_le_prod₀ (s := Finset.univ)
        (fun w _ => mul_nonneg (pow_nonneg hc_scale_pos.le _) (pow_nonneg (abs_nonneg _) _))
        (fun w _ => hplace_pow w)
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hall
    have hN_sum :
        ∑ w : NumberField.InfinitePlace K, N * w.mult = N * Module.finrank ℚ K := by
      rw [← Finset.mul_sum, ← NumberField.totalWeight_eq_sum_mult,
        NumberField.totalWeight_eq_finrank]
    rw [hN_sum] at hall
    exact hall
  · refine ⟨1 / 2, 1, by norm_num, le_refl _, zero_lt_one, ?_⟩
    intro fI _ _
    obtain ⟨w₀⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K))
    exact False.elim (hR_pos (Fin.pos (fI w₀ ⟨0, by omega⟩)))

/-! ## Section 3: Galois Splitting-Field Necessity and Non-Splitting Exponent Barrier -/

/-- At an infinite place `w` of `K`, `localResidualDeg K α w = 1` holds if and only if `(α : ℂ)`
lies in the image of `w.embedding : K →+* ℂ`. -/
lemma localResidualDeg_eq_one_iff_mem_range (K : Type) [Field K] [NumberField K]
    {α : ℝ} (hα : IsAlgebraic ℚ α) (w : NumberField.InfinitePlace K) :
    localResidualDeg K α w = 1 ↔ (α : ℂ) ∈ Set.range w.embedding := by
  let : Algebra K ℂ := w.embedding.toAlgebra
  obtain ⟨hint, _⟩ := local_isIntegral_and_dvd_map_minpoly K hα w
  set g : K[X] := localMinpoly K α w
  have hg_monic : g.Monic := minpoly.monic hint
  constructor
  · intro hdeg1
    have hg_deg : g.natDegree = 1 := hdeg1
    have hg_eq : g = Polynomial.X + Polynomial.C (g.coeff 0) := by
      ext n
      rcases n with _ | _ | n
      · simp
      · change g.coeff 1 = (Polynomial.X + Polynomial.C (g.coeff 0)).coeff 1
        rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero]
        rw [← hg_deg]
        exact hg_monic.leadingCoeff
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp [Polynomial.coeff_X]
    have haeval : Polynomial.aeval (R := K) (α : ℂ) g = 0 :=
      minpoly.aeval K (α : ℂ)
    rw [hg_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haeval
    refine ⟨-g.coeff 0, ?_⟩
    rw [map_neg]
    have h1 : (α : ℂ) + w.embedding (g.coeff 0) = 0 := haeval
    linear_combination -h1
  · rintro ⟨x, hx⟩
    have haeval :
        Polynomial.aeval (R := K) (α : ℂ)
          (Polynomial.X - Polynomial.C x) = 0 := by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      change (α : ℂ) - w.embedding x = 0
      rw [hx, sub_self]
    have hdvd : g ∣ Polynomial.X - Polynomial.C x := minpoly.dvd K (α : ℂ) haeval
    have hle : g.natDegree ≤ (Polynomial.X - Polynomial.C x).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_sub_C_ne_zero x)
    rw [Polynomial.natDegree_X_sub_C] at hle
    have hge : 1 ≤ g.natDegree := (localResidualDeg_pos_and_le K hα w).1
    unfold localResidualDeg
    change g.natDegree = 1
    omega

private lemma finiteDimensional_adjoin_finset_of_isIntegral (S : Finset ℂ)
    (hS : ∀ z ∈ S, IsIntegral ℚ z) :
    FiniteDimensional ℚ ↥(IntermediateField.adjoin ℚ (S : Set ℂ)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, IntermediateField.adjoin_empty]
    infer_instance
  | @insert a s _ ih =>
    have hs : ∀ z ∈ s, IsIntegral ℚ z := fun z hz => hS z (Finset.mem_insert_of_mem hz)
    have ha_int : IsIntegral ℚ a := hS a (Finset.mem_insert_self a s)
    have : FiniteDimensional ℚ ↥(IntermediateField.adjoin ℚ (s : Set ℂ)) := ih hs
    let E₀ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (s : Set ℂ)
    have ha_E₀ : IsIntegral ↥E₀ a := IsIntegral.tower_top ha_int
    have : FiniteDimensional ↥E₀ ↥E₀⟮a⟯ := IntermediateField.adjoin.finiteDimensional ha_E₀
    have : IsScalarTower ℚ ↥E₀ ↥E₀⟮a⟯ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hfin : FiniteDimensional ℚ ↥E₀⟮a⟯ := Module.Finite.trans ↥E₀ ↥E₀⟮a⟯
    have heq :
        IntermediateField.adjoin ℚ ((insert a s : Finset ℂ) : Set ℂ) =
          (E₀⟮a⟯).restrictScalars ℚ := by
      rw [Finset.coe_insert, Set.insert_eq, Set.union_comm,
        ← IntermediateField.adjoin_adjoin_left]
    rw [heq]
    exact hfin

/-- **Galois Splitting-Field Necessity Theorem**:
For every number field `K` (`[Field K] [NumberField K]`) and every real algebraic number `α ∈ ℝ`
(`IsAlgebraic ℚ α`), all infinite places `w` of `K` have `localResidualDeg K α w = 1` **if and only
if** `minpoly ℚ α` splits completely into linear factors over `K`
(`((minpoly ℚ α).map (algebraMap ℚ K)).Splits`). -/
theorem all_localResidualDeg_eq_one_iff_splits (K : Type) [Field K] [NumberField K]
    {α : ℝ} (hα : IsAlgebraic ℚ α) :
    (∀ w : NumberField.InfinitePlace K, localResidualDeg K α w = 1) ↔
      ((minpoly ℚ α).map (algebraMap ℚ K)).Splits := by
  set f : ℚ[X] := minpoly ℚ α
  have hf_irr : Irreducible f := minpoly.irreducible hα.isIntegral
  have hf_monic : f.Monic := minpoly.monic hα.isIntegral
  set f_K : K[X] := f.map (algebraMap ℚ K)
  constructor
  · intro hall
    -- Step 1: (α : ℂ) lies in Set.range σ for EVERY complex embedding σ : K →+* ℂ
    have hall_emb : ∀ σ : K →+* ℂ, (α : ℂ) ∈ Set.range σ := by
      intro σ
      let w := NumberField.InfinitePlace.mk σ
      obtain ⟨x, hx⟩ := (localResidualDeg_eq_one_iff_mem_range K hα w).mp (hall w)
      rcases NumberField.InfinitePlace.embedding_mk_eq σ with hEq | hConj
      · exact ⟨x, by rwa [hEq] at hx⟩
      · refine ⟨x, ?_⟩
        rw [hConj] at hx
        have hconj : star (σ x) = (α : ℂ) := hx
        have h1 := congr_arg star hconj
        simpa using h1
    -- Step 2: Fix one embedding σ₀ : K →+* ℂ and show every complex root β of f lies in σ₀.range
    let σ₀ : K →+* ℂ := (Classical.arbitrary (NumberField.InfinitePlace K)).embedding
    have hfK_map : f_K.map σ₀ = f.map (algebraMap ℚ ℂ) := by
      dsimp only [f_K]
      rw [Polynomial.map_map, ringHom_comp_algebraMap_rat_eq σ₀]
    refine Polynomial.Splits.of_splits_map_of_injective σ₀.injective
      (by rw [hfK_map]; exact IsAlgClosed.splits _) ?_
    intro β hβ_mem
    rw [hfK_map] at hβ_mem
    have hβ_root : Polynomial.aeval β f = 0 := by
      have hr := (Polynomial.mem_roots ((hf_monic.map (algebraMap ℚ ℂ)).ne_zero)).mp hβ_mem
      rwa [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hr
    have hα_root : Polynomial.aeval (α : ℂ) f = 0 := by
      rw [aeval_complex_ofReal_rat_poly, minpoly.aeval ℚ α, Complex.ofReal_zero]
    have hmin_β : f = minpoly ℚ β :=
      minpoly.eq_of_irreducible_of_monic hf_irr hβ_root hf_monic
    have hβ_int : IsIntegral ℚ β := ⟨f, hf_monic, hβ_root⟩
    have heval_α : Polynomial.eval₂ (algebraMap ℚ ℂ) (α : ℂ) (minpoly ℚ β) = 0 := by
      rw [← hmin_β, ← Polynomial.aeval_def, hα_root]
    let e_β : AdjoinRoot (minpoly ℚ β) ≃ₐ[ℚ] ↥ℚ⟮β⟯ :=
      IntermediateField.adjoinRootEquivAdjoin ℚ hβ_int
    have he_β_symm :
        e_β.symm ⟨β, IntermediateField.mem_adjoin_simple_self ℚ β⟩ =
          AdjoinRoot.root (minpoly ℚ β) := by
      have h1 : e_β (AdjoinRoot.root (minpoly ℚ β)) =
          ⟨β, IntermediateField.mem_adjoin_simple_self ℚ β⟩ :=
        IntermediateField.adjoinRootEquivAdjoin_apply_root ℚ hβ_int
      rw [← h1, AlgEquiv.symm_apply_apply]
    let lift_α : AdjoinRoot (minpoly ℚ β) →+* ℂ :=
      AdjoinRoot.lift (algebraMap ℚ ℂ) (α : ℂ) heval_α
    let φ₀ : ↥ℚ⟮β⟯ →+* ℂ := lift_α.comp (e_β.symm : ↥ℚ⟮β⟯ →+* AdjoinRoot (minpoly ℚ β))
    have hφ₀_β : φ₀ ⟨β, IntermediateField.mem_adjoin_simple_self ℚ β⟩ = (α : ℂ) := by
      change lift_α (e_β.symm ⟨β, IntermediateField.mem_adjoin_simple_self ℚ β⟩) = (α : ℂ)
      rw [he_β_symm, AdjoinRoot.lift_root]
    -- Build finite extension F = ℚ(S_fin) ⊆ ℂ containing σ₀(K) and β
    let b_K : Module.Basis (Fin (Module.finrank ℚ K)) ℚ K := Module.finBasis ℚ K
    let S_fin : Finset ℂ := insert β (Finset.univ.image (fun i => σ₀ (b_K i)))
    have hS_int : ∀ z ∈ S_fin, IsIntegral ℚ z := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hmem
      · exact hβ_int
      · rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
        let σ₀_alg : K →ₐ[ℚ] ℂ :=
          { σ₀ with commutes' := fun r => congr_fun (congr_arg DFunLike.coe (ringHom_comp_algebraMap_rat_eq σ₀)) r }
        exact IsIntegral.map σ₀_alg (Algebra.IsIntegral.isIntegral (b_K i))
    let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (S_fin : Set ℂ)
    have : FiniteDimensional ℚ ↥F := finiteDimensional_adjoin_finset_of_isIntegral S_fin hS_int
    have hβ_in_F : β ∈ F :=
      IntermediateField.subset_adjoin ℚ (S_fin : Set ℂ) (Finset.mem_insert_self β _)
    have hQβ_le_F : ℚ⟮β⟯ ≤ F := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact hβ_in_F
    let inc : ↥ℚ⟮β⟯ →ₐ[ℚ] ↥F := IntermediateField.inclusion hQβ_le_F
    let : Algebra ↥ℚ⟮β⟯ ↥F := inc.toRingHom.toAlgebra
    have : IsScalarTower ℚ ↥ℚ⟮β⟯ ↥F := IsScalarTower.of_algebraMap_eq fun r => rfl
    have : FiniteDimensional ↥ℚ⟮β⟯ ↥F := Module.Finite.of_restrictScalars_finite ℚ ↥ℚ⟮β⟯ ↥F
    let : Algebra ↥ℚ⟮β⟯ ℂ := φ₀.toAlgebra
    have hne_ψ : Nonempty (↥F →ₐ[↥ℚ⟮β⟯] ℂ) :=
      IntermediateField.nonempty_algHom_of_adjoin_splits
        (fun x _ => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩)
        (IntermediateField.adjoin_univ ↥ℚ⟮β⟯ ↥F)
    let ψ : ↥F →ₐ[↥ℚ⟮β⟯] ℂ := Classical.choice hne_ψ
    have hσ₀_mem_F : ∀ x : K, σ₀ x ∈ F := by
      intro x
      have hx_sum : x = ∑ i, (b_K.repr x i) • b_K i := (b_K.sum_repr x).symm
      rw [hx_sum, map_sum]
      refine Subring.sum_mem F.toSubring fun i _ => ?_
      rw [Algebra.smul_def, map_mul]
      refine Subring.mul_mem F.toSubring ?_ ?_
      · have hrat : σ₀ (algebraMap ℚ K (b_K.repr x i)) = algebraMap ℚ ℂ (b_K.repr x i) :=
          congr_fun (congr_arg DFunLike.coe (ringHom_comp_algebraMap_rat_eq σ₀)) (b_K.repr x i)
        rw [hrat]
        exact F.algebraMap_mem (b_K.repr x i)
      · exact IntermediateField.subset_adjoin ℚ (S_fin : Set ℂ)
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    let σ₀_to_F : K →+* ↥F := σ₀.codRestrict F.toSubring hσ₀_mem_F
    let σ₁ : K →+* ℂ := ψ.toRingHom.comp σ₀_to_F
    obtain ⟨x, hx⟩ := hall_emb σ₁
    have hψ_β : ψ ⟨β, hβ_in_F⟩ = (α : ℂ) := by
      have hinc : inc ⟨β, IntermediateField.mem_adjoin_simple_self ℚ β⟩ = ⟨β, hβ_in_F⟩ := rfl
      rw [← hinc]
      exact (ψ.commutes ⟨β, IntermediateField.mem_adjoin_simple_self ℚ β⟩).trans hφ₀_β
    have hψ_eq : ψ (σ₀_to_F x) = ψ ⟨β, hβ_in_F⟩ := hx.trans hψ_β.symm
    have hsub_eq : σ₀_to_F x = ⟨β, hβ_in_F⟩ := ψ.toRingHom.injective hψ_eq
    exact ⟨x, congr_arg Subtype.val hsub_eq⟩
  · intro hsplits w
    rw [localResidualDeg_eq_one_iff_mem_range K hα w]
    have hroots_map :
        (f_K.map w.embedding).roots = f_K.roots.map w.embedding :=
      Polynomial.Splits.roots_map_of_injective hsplits w.embedding.injective
    have hfK_map : f_K.map w.embedding = f.map (algebraMap ℚ ℂ) := by
      dsimp only [f_K]
      rw [Polynomial.map_map, ringHom_comp_algebraMap_rat_eq w.embedding]
    have hα_mem : (α : ℂ) ∈ (f_K.map w.embedding).roots := by
      rw [hfK_map, Polynomial.mem_roots ((hf_monic.map (algebraMap ℚ ℂ)).ne_zero),
        Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def,
        aeval_complex_ofReal_rat_poly, minpoly.aeval ℚ α, Complex.ofReal_zero]
    rw [hroots_map] at hα_mem
    rcases Multiset.mem_map.mp hα_mem with ⟨x, _, hx⟩
    exact ⟨x, hx⟩

/-- **Splitting-Field Degree Divisibility Corollary**:
Whenever `∀ w : InfinitePlace K, localResidualDeg K α w = 1`, the Galois splitting-field degree
`[SplittingField(minpoly ℚ α) : ℚ]` divides `[K : ℚ]` (in particular
`[SplittingField(minpoly ℚ α) : ℚ] ≤ [K : ℚ]`). -/
theorem splittingField_finrank_dvd_of_all_localResidualDeg_eq_one
    (K : Type) [Field K] [NumberField K] {α : ℝ} (hα : IsAlgebraic ℚ α)
    (hall : ∀ w : NumberField.InfinitePlace K, localResidualDeg K α w = 1) :
    Module.finrank ℚ (minpoly ℚ α).SplittingField ∣ Module.finrank ℚ K ∧
      Module.finrank ℚ (minpoly ℚ α).SplittingField ≤ Module.finrank ℚ K := by
  have hsplits : ((minpoly ℚ α).map (algebraMap ℚ K)).Splits :=
    (all_localResidualDeg_eq_one_iff_splits K hα).mp hall
  let j : (minpoly ℚ α).SplittingField →ₐ[ℚ] K :=
    Polynomial.SplittingField.lift (minpoly ℚ α) hsplits
  let : Algebra (minpoly ℚ α).SplittingField K := j.toRingHom.toAlgebra
  have : IsScalarTower ℚ (minpoly ℚ α).SplittingField K :=
    IsScalarTower.of_algebraMap_eq fun r => j.commutes r |>.symm
  have : FiniteDimensional (minpoly ℚ α).SplittingField K :=
    Module.Finite.of_restrictScalars_finite ℚ (minpoly ℚ α).SplittingField K
  have hmul :
      Module.finrank ℚ (minpoly ℚ α).SplittingField *
        Module.finrank (minpoly ℚ α).SplittingField K = Module.finrank ℚ K :=
    Module.finrank_mul_finrank ℚ (minpoly ℚ α).SplittingField K
  have hdvd : Module.finrank ℚ (minpoly ℚ α).SplittingField ∣ Module.finrank ℚ K :=
    ⟨Module.finrank (minpoly ℚ α).SplittingField K, hmul.symm⟩
  exact ⟨hdvd, Nat.le_of_dvd (Module.finrank_pos (R := ℚ) (M := K)) hdvd⟩

/-- **Strict Veronese Capacity Drop Over Non-Splitting Number Fields**:
Whenever `minpoly ℚ α` does not split completely over `K`, `veroneseTotalCapacity K N α` drops strictly
below `N * (N - 1) / 2 * [K : ℚ]` to at most `(N * (N - 1) / 2) * ([K : ℚ] - 1 / 2)`. -/
theorem veroneseTotalCapacity_le_of_not_splits
    (K : Type) [Field K] [NumberField K] {N : ℕ} (hN : 1 ≤ N)
    {α : ℝ} (hα : IsAlgebraic ℚ α)
    (hnot : ¬ ((minpoly ℚ α).map (algebraMap ℚ K)).Splits) :
    (veroneseTotalCapacity K N α : ℝ) ≤
      ((N : ℝ) * ((N : ℝ) - 1) / 2) * ((Module.finrank ℚ K : ℝ) - 1 / 2) := by
  have hnot_all : ¬ ∀ w : NumberField.InfinitePlace K, localResidualDeg K α w = 1 :=
    mt (all_localResidualDeg_eq_one_iff_splits K hα).mp hnot
  push Not at hnot_all
  obtain ⟨w₀, hw₀_ne1⟩ := hnot_all
  have hw₀_ge2 : 2 ≤ localResidualDeg K α w₀ := by
    have hge1 := (localResidualDeg_pos_and_le K hα w₀).1
    omega
  have hterm_le :
      ∀ w : NumberField.InfinitePlace K,
        (w.mult : ℝ) * (veronesePlaceCapacity K N α w : ℝ) ≤
          ((N : ℝ) * ((N : ℝ) - 1) / 2) *
            if w = w₀ then (w.mult : ℝ) / 2 else (w.mult : ℝ) := by
    intro w
    have hcap := veronesePlaceCapacity_cast_le K hN hα w
    have hNN_nn : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    split_ifs with hw
    · subst hw
      have he2 : (2 : ℝ) ≤ (localResidualDeg K α w : ℝ) := by exact_mod_cast hw₀_ge2
      have hdiv :
          (N : ℝ) * ((N : ℝ) - 1) / (2 * (localResidualDeg K α w : ℝ)) ≤
            ((N : ℝ) * ((N : ℝ) - 1) / 2) / 2 := by
        rw [div_div]
        exact div_le_div_of_nonneg_left (by nlinarith) (by norm_num) (by linarith)
      calc
        (w.mult : ℝ) * (veronesePlaceCapacity K N α w : ℝ)
          ≤ (w.mult : ℝ) * (((N : ℝ) * ((N : ℝ) - 1) / 2) / 2) :=
            mul_le_mul_of_nonneg_left (hcap.trans hdiv) (Nat.cast_nonneg _)
        _ = ((N : ℝ) * ((N : ℝ) - 1) / 2) * ((w.mult : ℝ) / 2) := by ring
    · have he1 : (1 : ℝ) ≤ (localResidualDeg K α w : ℝ) := by
        exact_mod_cast (localResidualDeg_pos_and_le K hα w).1
      have hdiv :
          (N : ℝ) * ((N : ℝ) - 1) / (2 * (localResidualDeg K α w : ℝ)) ≤
            (N : ℝ) * ((N : ℝ) - 1) / 2 := by
        exact div_le_div_of_nonneg_left (by nlinarith) (by norm_num) (by linarith)
      calc
        (w.mult : ℝ) * (veronesePlaceCapacity K N α w : ℝ)
          ≤ (w.mult : ℝ) * ((N : ℝ) * ((N : ℝ) - 1) / 2) :=
            mul_le_mul_of_nonneg_left (hcap.trans hdiv) (Nat.cast_nonneg _)
        _ = ((N : ℝ) * ((N : ℝ) - 1) / 2) * (w.mult : ℝ) := by ring
  unfold veroneseTotalCapacity
  push_cast
  calc
    (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * (veronesePlaceCapacity K N α w : ℝ))
      ≤ ∑ w : NumberField.InfinitePlace K,
          ((N : ℝ) * ((N : ℝ) - 1) / 2) *
            (if w = w₀ then (w.mult : ℝ) / 2 else (w.mult : ℝ)) :=
        Finset.sum_le_sum fun w _ => hterm_le w
    _ = ((N : ℝ) * ((N : ℝ) - 1) / 2) *
          ∑ w : NumberField.InfinitePlace K,
            (if w = w₀ then (w.mult : ℝ) / 2 else (w.mult : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ ((N : ℝ) * ((N : ℝ) - 1) / 2) * ((Module.finrank ℚ K : ℝ) - 1 / 2) := by
        refine mul_le_mul_of_nonneg_left ?_ ?_
        · have hsum_mult :
              (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ)) = (Module.finrank ℚ K : ℝ) := by
            exact_mod_cast (NumberField.InfinitePlace.sum_mult_eq (K := K))
          have hw₀_mult_ge1 : (1 : ℝ) ≤ (w₀.mult : ℝ) := by
            exact_mod_cast (NumberField.InfinitePlace.mult_pos (w := w₀))
          have hdiff :
              (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ)) -
                (∑ w : NumberField.InfinitePlace K,
                  if w = w₀ then (w.mult : ℝ) / 2 else (w.mult : ℝ)) =
              (w₀.mult : ℝ) / 2 := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single w₀]
            · simp; ring
            · intro w _ hne; simp [hne]
            · intro hnot_mem; exact absurd (Finset.mem_univ w₀) hnot_mem
          linarith
        · have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          nlinarith

/-- **Universal All-Dimension Non-Splitting Veronese Subspace Exponent Obstruction**:
Let `K` be any algebraic number field and `α ∈ ℝ` any real algebraic number (`IsAlgebraic ℚ α`)
whose minimal polynomial `minpoly ℚ α` does **not** split completely over `K`. Then for **every**
Veronese dimension `N ≥ 2`, **every** form count `R`, **every** accuracy parameter `n : ℕ`, and
**every** form list `L : Fin R → Fin N → K`, there exist positive constants `δ₀ > 0` and `C_low > 0`
such that for **every** valid frame pair `(fI, fF)` (`Frames L ∅ fI fF`) and **every** coprime
`(p : ℤ, q : ℕ)` (`0 < q`, `|α - p / q| ≤ δ₀`), satisfying the `EffectiveSubspaceStatement` decay
inequality along `veronesePoint K N p q` forces the strictly-greater-than-`2` approximation bound
`|α - p / q| ≤ C_low * (max |p| q) ^ (-(2 + 1 / ([K : ℚ] - 1 / 2)))`. -/
theorem veronese_subspace_non_splitting_exponent_obstruction
    (K : Type) [Field K] [NumberField K] {N : ℕ} (hN : 2 ≤ N) (R n : ℕ)
    {α : ℝ} (hα : IsAlgebraic ℚ α)
    (hnot : ¬ ((minpoly ℚ α).map (algebraMap ℚ K)).Splits)
    (L : Fin R → Fin N → K) :
    ∃ δ₀ C_low : ℝ, 0 < δ₀ ∧ 0 < C_low ∧
      ∀ (fI : NumberField.InfinitePlace K → Fin N → Fin R)
        (fF : NumberField.FinitePlace K → Fin N → Fin R),
        Frames L ∅ fI fF →
        ∀ {p : ℤ} {q : ℕ}, 0 < q → Nat.Coprime p.natAbs q →
          |α - (p : ℝ) / (q : ℝ)| ≤ δ₀ →
          leftHandSide L ∅ fI fF (veronesePoint K N p q) ≤
            Real.exp (-((N : ℝ) + 1 / ((n : ℝ) + 1)) * (Module.finrank ℚ K : ℝ) *
              affineHeight (veronesePoint K N p q)) →
          |α - (p : ℝ) / (q : ℝ)| ≤
            C_low * (max (p.natAbs : ℝ) (q : ℝ)) ^
              (-(2 + 1 / ((Module.finrank ℚ K : ℝ) - 1 / 2))) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨δ₀, c₀, hδ₀_pos, hδ₀_half, hc₀_pos, hlower⟩ :=
    veronese_leftHandSide_archimedean_lower_bound K hN1 R hα L
  set dK : ℝ := (Module.finrank ℚ K : ℝ)
  have hdK_ge1 : 1 ≤ dK :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := K))
  have hdK_sub_pos : 0 < dK - 1 / 2 := by linarith
  set μ_bar : ℝ := 2 + 1 / (dK - 1 / 2)
  set Ω_max : ℝ := ((N : ℝ) * ((N : ℝ) - 1) / 2) * (dK - 1 / 2)
  have hμΩ : μ_bar * Ω_max = (N : ℝ) * ((N : ℝ) - 1) * dK := by
    calc
      μ_bar * Ω_max
        = ((N : ℝ) * ((N : ℝ) - 1) / 2) *
            (2 * (dK - 1 / 2) + (dK - 1 / 2) / (dK - 1 / 2)) := by
          dsimp only [μ_bar, Ω_max]; ring
      _ = ((N : ℝ) * ((N : ℝ) - 1) / 2) * (2 * (dK - 1 / 2) + 1) := by
          rw [div_self hdK_sub_pos.ne']
      _ = (N : ℝ) * ((N : ℝ) - 1) * dK := by ring
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNN_pos : 0 < (N : ℝ) * ((N : ℝ) - 1) / 2 := by nlinarith
  have hΩ_max_pos : 0 < Ω_max := mul_pos hNN_pos hdK_sub_pos
  let C_low : ℝ := (c₀⁻¹) ^ (1 / Ω_max) + 1
  refine ⟨δ₀, C_low, hδ₀_pos, by positivity, ?_⟩
  intro fI fF hFrames p q hq hcop hdist hdecay
  by_cases hd_zero : |α - (p : ℝ) / (q : ℝ)| = 0
  · rw [hd_zero]
    positivity
  have hd_pos : 0 < |α - (p : ℝ) / (q : ℝ)| :=
    lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd_zero)
  have hd_le1 : |α - (p : ℝ) / (q : ℝ)| ≤ 1 :=
    (hdist.trans hδ₀_half).trans (by norm_num)
  have hcap_le : (veroneseTotalCapacity K N α : ℝ) ≤ Ω_max :=
    veroneseTotalCapacity_le_of_not_splits K hN1 hα hnot
  have hpow_mono :
      |α - (p : ℝ) / (q : ℝ)| ^ Ω_max ≤
        |α - (p : ℝ) / (q : ℝ)| ^ (veroneseTotalCapacity K N α) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le1 hcap_le
  have hchain :
      c₀ * |α - (p : ℝ) / (q : ℝ)| ^ Ω_max ≤
        Real.exp (-((N : ℝ) + 1 / ((n : ℝ) + 1)) * dK *
          affineHeight (veronesePoint K N p q)) :=
    (mul_le_mul_of_nonneg_left hpow_mono hc₀_pos.le).trans
      ((hlower fI fF hFrames hq hcop hdist).trans hdecay)
  set M : ℝ := max (p.natAbs : ℝ) (q : ℝ)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hM_ge1 : 1 ≤ M := le_trans hq_ge1 (le_max_right _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  rw [affineHeight_veronesePoint_eq hN1 hq hcop] at hchain
  have hN_sub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN1, Nat.cast_one]
  rw [hN_sub] at hchain
  have hexp_le :
      Real.exp (-((N : ℝ) + 1 / ((n : ℝ) + 1)) * dK * (((N : ℝ) - 1) * Real.log M)) ≤
        Real.exp (-(N : ℝ) * ((N : ℝ) - 1) * dK * Real.log M) := by
    apply Real.exp_le_exp.mpr
    have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM_ge1
    have h1n_nn : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    have hfactor_nn : 0 ≤ dK * (((N : ℝ) - 1) * Real.log M) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) hlogM_nn)
    have hterm_nn : 0 ≤ (1 / ((n : ℝ) + 1)) * (dK * (((N : ℝ) - 1) * Real.log M)) :=
      mul_nonneg h1n_nn hfactor_nn
    linarith
  have hchain2 :
      |α - (p : ℝ) / (q : ℝ)| ^ Ω_max ≤
        c₀⁻¹ * M ^ (-(N : ℝ) * ((N : ℝ) - 1) * dK) := by
    have h1 := hchain.trans hexp_le
    rw [le_inv_mul_iff₀ hc₀_pos]
    refine h1.trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos hM_pos]
    congr 1
    ring
  have hrpow :=
    Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hchain2 (by positivity : 0 ≤ 1 / Ω_max)
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hΩ_max_pos.ne', Real.rpow_one,
    Real.mul_rpow (inv_nonneg.mpr hc₀_pos.le) (Real.rpow_nonneg hM_pos.le _),
    ← Real.rpow_mul hM_pos.le] at hrpow
  have hexp_eq :
      (-(N : ℝ) * ((N : ℝ) - 1) * dK) * (1 / Ω_max) = -μ_bar := by
    have hneg : -(N : ℝ) * ((N : ℝ) - 1) * dK = -(μ_bar * Ω_max) := by linarith [hμΩ]
    rw [hneg, neg_mul, mul_assoc, mul_one_div_cancel hΩ_max_pos.ne', mul_one]
  rw [hexp_eq] at hrpow
  refine hrpow.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hM_pos.le _)
  dsimp only [C_low]
  linarith

end TruthMines.VeroneseSubspaceSplittingAndUniformAbc
