import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.ProductFormula
import TruthMines.EffectiveRidoutSubspaceAndJetReductions.RidoutToRothAndSUnitApproximation

/-!
# Galois-Orbit Splitting-Field Reduction from `EffectiveSubspace` to `EffectiveRidout`

In Levent Alpöge's December 7, 2026 release of 41 Lean 4 statement files (`EffectiveSubspace.lean`
and `EffectiveRidout.lean`), `EffectiveSubspace.Statement` formulates an effective number-field
Schlickewei Subspace Theorem with the single-exponential threshold `singleBound`, whereas
`EffectiveRidout.Statement` formulates an effective `p`-adic Roth–Ridout inequality across all
degrees `2 ≤ d` with the height-3 exponential tower `ridoutExplicit`.

This module proves the unconditional Galois-orbit splitting-field reduction
**`EffectiveSubspaceStatement → EffectiveRidoutStatement`** together with a single-exponential-in-`t`
strengthening **`EffectiveSubspaceStatement → RidoutWith subspaceRidoutBound`**:

1. **Product-Formula Valuation & Prime-Norm Identities Above Rational Primes
   (`prod_primesAbove_finset`, `sum_log_absNorm_primesAbove_finset`)**:
   Using only the non-Archimedean triangle inequality, Bézout coprimality, and the number-field
   product formula `NumberField.prod_abs_eq_one`, proves that for any number field `K` of degree
   `D = Module.finrank ℚ K`, any finite set `S` of rational primes, and `T_S = primesAboveFinset K S`:
   `∏ v ∈ T_S, (v (x : K) * v (y : K)) = (∏ l ∈ S, |x|_l |y|_l) ^ D` and
   `∑ v ∈ T_S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ D * logSum S`.
2. **Exact Projective Height of Coprime Rational Points & Their Hyperplanes
   (`affineHeight_coprime_intPair`, `affineHeight_orthogonal_eq_of_coprime`)**:
   For coprime nonzero integers `(x, y)` (`0 < y`), `affineHeight ![(x : K), (y : K)] = Real.log (max |x| y)`,
   and every nonzero orthogonal vector `u : Fin 2 → K` (`u ⬝ᵥ ![(x : K), (y : K)] = 0`) satisfies
   `affineHeight u = Real.log (max |x| y)`. Consequently, above the `singleBound` height threshold,
   the `EffectiveSubspace` exceptional hyperplane bound `affineHeight u ≤ 144 * (1 + listHeight L)`
   is automatically violated with zero finite search.
3. **Splitting-Field Degree, Integral-Monomial Discriminant Bound, and Conjugate Alignment
   (`splittingField_finrank_le_pow_self`, `splittingField_log_abs_discr_le`,
   `listHeight_ridoutForms_le`, `exists_root_image_eq_real_root`)**:
   In `E = (f.map (Int.castRingHom ℚ)).SplittingField` (`f.natDegree = d ≥ 2`), integral monomials
   `∏ j, ((f.leadingCoeff : E) * r_j) ^ (ν j)` span `E` over `ℚ`, yielding `[E : ℚ] ≤ d ^ d`,
   `Real.log |(NumberField.discr E : ℝ)| ≤ 4 * d ^ (d + 2) * (1 + Real.log (coefficientNorm f))`,
   `listHeight L ≤ 2 * Real.log (coefficientNorm f)`, and conjugate root matching
   `∃ j : Fin d, w.embedding (r_j) = (α : ℂ)` at every infinite place `w : InfinitePlace E`
   Simultaneously!
4. **Tightened Single-Exponential-in-`t` Schedule & Alpöge Tower Dominance
   (`effectiveSubspace_implies_ridoutWith_subspaceBound`, `subspaceRidoutBound_le_ridoutExplicit`,
   `effectiveSubspace_implies_effectiveRidout`)**:
   Proves `EffectiveSubspaceStatement → RidoutWith subspaceRidoutBound` (collapsing the `t`-dependence
   from `ridoutExplicit`'s doubly-exponential exponent `(2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)` to
   polynomial-in-`t` exponent `(2 * t + 2) ^ 6 * (Nat.log 2 ... + 1) ^ 7`), proves
   `subspaceRidoutBound d t ≤ ridoutExplicit d t` for all `2 ≤ d` and `t : ℕ`, and concludes
   `EffectiveSubspaceStatement → EffectiveRidoutStatement`.
-/

set_option autoImplicit false

namespace TruthMines.EffectiveRidoutSubspaceAndJetReductions

open scoped BigOperators Classical Matrix Polynomial
open NumberField

/-! ## Section 1: Verbatim `EffectiveSubspace` Definitions (`EffectiveSubspace.lean`) -/

section SubspaceDefs

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-- Verbatim `infiniteNorm` (`EffectiveSubspace.lean`, 2026-12-07). -/
noncomputable def infiniteNorm (w : InfinitePlace K) (x : Fin n → K) : ℝ :=
  ⨆ i : Fin n, w (x i)

/-- Verbatim `finiteNorm` (`EffectiveSubspace.lean`, 2026-12-07). -/
noncomputable def finiteNorm (v : FinitePlace K) (x : Fin n → K) : ℝ :=
  ⨆ i : Fin n, v (x i)

/-- Verbatim `relativeLogHeight` (`EffectiveSubspace.lean`, 2026-12-07). -/
noncomputable def relativeLogHeight (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x

/-- Verbatim `affineHeight` (`EffectiveSubspace.lean`, 2026-12-07). -/
noncomputable def affineHeight (x : Fin n → K) : ℝ :=
  Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)

/-- Verbatim `formHeight` (`EffectiveSubspace.lean`, 2026-12-07). -/
noncomputable def formHeight (l : Fin n → K) : ℝ :=
  affineHeight (Fin.cons 1 l : Fin (n + 1) → K)

/-- Verbatim `listHeight` (`EffectiveSubspace.lean`, 2026-12-07). -/
noncomputable def listHeight {R : ℕ} (L : Fin R → Fin n → K) : ℝ :=
  ⨆ r : Fin R, formHeight (L r)

/-- Verbatim `leftHandSide` (`EffectiveSubspace.lean`, 2026-12-07). -/
noncomputable def leftHandSide {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R)
    (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, ∏ i : Fin n, (w (L (fI w i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin n, v (L (fF v i) ⬝ᵥ x) / finiteNorm v x

/-- Verbatim `Frames` (`EffectiveSubspace.lean`, 2026-12-07). -/
def Frames {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (fI w i)) ∧
    ∀ v ∈ T, LinearIndependent K fun i => L (fF v i)

end SubspaceDefs

/-- Verbatim `singleBound` (`EffectiveSubspace.lean`, 2026-12-07). -/
def singleBound (n R d t : ℕ) : ℕ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) *
    ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))

/-- Verbatim `EffectiveSubspace.Statement` (`EffectiveSubspace.lean`, 2026-12-07). -/
def EffectiveSubspaceStatement : Prop :=
  ∀ (r R n : ℕ) (K : Type) [Field K] [NumberField K]
    (L : Fin R → Fin r → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin r → Fin R) (fF : FinitePlace K → Fin r → Fin R)
    (_hr : 2 ≤ r) (_hF : Frames L T fI fF) (x : Fin r → K) (_hx : x ≠ 0)
    (_hle : leftHandSide L T fI fF x ≤
      Real.exp (-((r : ℝ) + 1 / ((n : ℝ) + 1)) * (Module.finrank ℚ K : ℝ) * affineHeight x))
    (_hlt : (singleBound r R (Module.finrank ℚ K) n : ℝ) *
      (1 + listHeight L + Real.log |(NumberField.discr K : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) < affineHeight x),
    ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧
      affineHeight y ≤ (4 : ℝ) ^ r * ((r : ℝ) + 1) ^ 2 * (1 + listHeight L)

/-! ## Section 2: Non-Archimedean & Archimedean Identities Above Rational Primes -/

section PlacesAbovePrimes

variable {K : Type} [Field K] [NumberField K]

theorem finitePlace_natCast_le_one (v : FinitePlace K) (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    push_cast
    exact (FinitePlace.add_le v (m : K) 1).trans (max_le ih (by simp))

theorem finitePlace_intCast_le_one (v : FinitePlace K) (z : ℤ) : v (z : K) ≤ 1 := by
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, Int.cast_natCast]
    exact finitePlace_natCast_le_one v n
  | negSucc n =>
    have hCast : (((n : ℤ) + 1 : ℤ) : K) = ((n + 1 : ℕ) : K) := by push_cast; rfl
    rw [Int.negSucc_eq, Int.cast_neg, hCast, map_neg_eq_map]
    exact finitePlace_natCast_le_one v (n + 1)

theorem finitePlace_le_one_of_isIntegral (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) :
    v x ≤ 1 := by
  let xO : 𝓞 K := ⟨x, hx⟩
  have hEq : x = (xO : K) := rfl
  rw [hEq, ← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal xO

theorem finitePlace_max_eq_one_of_isCoprime (v : FinitePlace K) {a b : ℤ}
    (hcop : IsCoprime a b) :
    max (v (a : K)) (v (b : K)) = 1 := by
  apply le_antisymm
  · exact max_le (finitePlace_intCast_le_one v a) (finitePlace_intCast_le_one v b)
  · rcases hcop with ⟨u, w, huw⟩
    have h1 : (1 : K) = (u : K) * (a : K) + (w : K) * (b : K) := by
      exact_mod_cast huw.symm
    have hv1 : (1 : ℝ) = v ((u : K) * (a : K) + (w : K) * (b : K)) := by
      rw [← h1, map_one]
    rw [hv1]
    refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      calc
        v (u : K) * v (a : K) ≤ 1 * v (a : K) :=
          mul_le_mul_of_nonneg_right (finitePlace_intCast_le_one v u) (apply_nonneg v _)
        _ = v (a : K) := one_mul _
        _ ≤ max (v (a : K)) (v (b : K)) := le_max_left _ _
    · rw [map_mul]
      calc
        v (w : K) * v (b : K) ≤ 1 * v (b : K) :=
          mul_le_mul_of_nonneg_right (finitePlace_intCast_le_one v w) (apply_nonneg v _)
        _ = v (b : K) := one_mul _
        _ ≤ max (v (a : K)) (v (b : K)) := le_max_right _ _

omit [NumberField K] in
theorem infinitePlace_natCast (w : InfinitePlace K) (n : ℕ) : w (n : K) = (n : ℝ) := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField K] in
theorem infinitePlace_intCast (w : InfinitePlace K) (z : ℤ) : w (z : K) = |(z : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

/-- The finite set of finite places of `K` dividing a rational prime `l` (else `∅`). -/
noncomputable def primesAbove (K : Type) [Field K] [NumberField K] (l : ℕ) :
    Finset (FinitePlace K) :=
  if hl : l.Prime then
    (show (Function.mulSupport fun w : FinitePlace K => w (l : K)).Finite from
      FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.mpr hl.ne_zero : (l : K) ≠ 0)).toFinset
  else ∅

theorem mem_primesAbove_iff {l : ℕ} (hl : l.Prime) (v : FinitePlace K) :
    v ∈ primesAbove K l ↔ v (l : K) < 1 := by
  unfold primesAbove
  split_ifs
  rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
  exact ⟨fun hne => lt_of_le_of_ne (finitePlace_natCast_le_one v l) hne, ne_of_lt⟩

theorem disjoint_primesAbove {l₁ l₂ : ℕ} (hl₁ : l₁.Prime) (hl₂ : l₂.Prime) (hne : l₁ ≠ l₂) :
    Disjoint (primesAbove K l₁) (primesAbove K l₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_primesAbove_iff hl₁] at hv₁
  rw [mem_primesAbove_iff hl₂] at hv₂
  have hcopNat : Nat.Coprime l₁ l₂ :=
    (hl₁.coprime_iff_not_dvd).mpr fun hdvd => hne ((Nat.prime_dvd_prime_iff_eq hl₁ hl₂).mp hdvd)
  have hcopInt : IsCoprime (l₁ : ℤ) (l₂ : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcopNat)
  have hmax := finitePlace_max_eq_one_of_isCoprime v (K := K) hcopInt
  push_cast at hmax
  have hlt : max (v (l₁ : K)) (v (l₂ : K)) < 1 := max_lt hv₁ hv₂
  linarith

theorem prod_primesAbove_prime {l : ℕ} (hl : l.Prime) :
    (∏ v ∈ primesAbove K l, v (l : K)) = ((l : ℝ) ^ Module.finrank ℚ K)⁻¹ := by
  have hl_ne : (l : K) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
  have hProdFormula := NumberField.prod_abs_eq_one hl_ne
  have hInf : (∏ w : InfinitePlace K, w (l : K) ^ w.mult) = (l : ℝ) ^ Module.finrank ℚ K := by
    have hEach : ∀ w : InfinitePlace K, w (l : K) ^ w.mult = (l : ℝ) ^ w.mult := by
      intro w
      rw [infinitePlace_natCast]
    simp_rw [hEach, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hFin : (∏ᶠ v : FinitePlace K, v (l : K)) = ∏ v ∈ primesAbove K l, v (l : K) := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    rw [Function.mem_mulSupport] at hv
    exact (mem_primesAbove_iff hl v).mpr (lt_of_le_of_ne (finitePlace_natCast_le_one v l) hv)
  rw [hInf, hFin] at hProdFormula
  have hl_pow_ne : ((l : ℝ) ^ Module.finrank ℚ K) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hl.ne_zero)
  exact eq_inv_of_mul_eq_one_right hProdFormula

theorem prod_primesAbove_int {l : ℕ} (hl : l.Prime) {m : ℤ} (hm : m ≠ 0) :
    (∏ v ∈ primesAbove K l, v (m : K)) =
      (((padicNorm l (m : ℚ) : ℚ) : ℝ)) ^ Module.finrank ℚ K := by
  set n : ℕ := m.natAbs
  have hn_ne : n ≠ 0 := Int.natAbs_ne_zero.mpr hm
  set a : ℕ := n.factorization l
  set q : ℕ := n / l ^ a
  have hdvd : l ^ a ∣ n := Nat.ordProj_dvd n l
  have hnq : l ^ a * q = n := Nat.mul_div_cancel' hdvd
  have hnotdvd : ¬ (l ∣ q) := Nat.not_dvd_ordCompl hl hn_ne
  have hcopNat : Nat.Coprime l q := hl.coprime_iff_not_dvd.mpr hnotdvd
  have hcopInt : IsCoprime (l : ℤ) (q : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcopNat)
  have hEach : ∀ v ∈ primesAbove K l, v (m : K) = v (l : K) ^ a := by
    intro v hv
    have hvl : v (l : K) < 1 := (mem_primesAbove_iff hl v).mp hv
    have hmax := finitePlace_max_eq_one_of_isCoprime v (K := K) hcopInt
    push_cast at hmax
    have hvq : v (q : K) = 1 := by
      rcases max_cases (v (l : K)) (v (q : K)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hvm_nat : v (m : K) = v (n : K) := by
      dsimp only [n]
      cases m with
      | ofNat k =>
        rw [Int.ofNat_eq_natCast, Int.natAbs_natCast, Int.cast_natCast]
      | negSucc k =>
        have hk1 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
        rw [Int.negSucc_eq, hk1, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast,
          map_neg_eq_map]
    rw [hvm_nat, ← hnq]
    push_cast
    rw [map_mul, map_pow, hvq, mul_one]
  rw [Finset.prod_congr rfl hEach, Finset.prod_pow, prod_primesAbove_prime hl]
  have hPadic : (((padicNorm l (m : ℚ) : ℚ) : ℝ)) = ((l : ℝ) ^ a)⁻¹ := by
    have : Fact l.Prime := ⟨hl⟩
    have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
    rw [padicNorm.eq_zpow_of_nonzero hmQ]
    have hVal : padicValRat l (m : ℚ) = (a : ℤ) := by
      rw [padicValRat.of_int, padicValInt, ← Nat.factorization_def n hl]
    rw [hVal, zpow_neg, zpow_natCast]
    push_cast
    rfl
  rw [hPadic, inv_pow, ← pow_mul, mul_comm, pow_mul, inv_pow]

/-- Union of all finite places of `K` above primes `l ∈ S`. -/
noncomputable def primesAboveFinset (K : Type) [Field K] [NumberField K] (S : Finset ℕ) :
    Finset (FinitePlace K) :=
  S.biUnion (primesAbove K)

theorem prod_primesAbove_finset {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime)
    {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (∏ v ∈ primesAboveFinset K S, (v (x : K) * v (y : K))) =
      (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) ^
        Module.finrank ℚ K := by
  dsimp only [primesAboveFinset]
  have hPairDisj : (S : Set ℕ).PairwiseDisjoint (primesAbove K) := by
    intro l₁ hl₁ l₂ hl₂ hne
    exact disjoint_primesAbove (hS l₁ hl₁) (hS l₂ hl₂) hne
  rw [Finset.prod_biUnion hPairDisj]
  calc
    (∏ l ∈ S, ∏ v ∈ primesAbove K l, (v (x : K) * v (y : K)))
      = ∏ l ∈ S, ((∏ v ∈ primesAbove K l, v (x : K)) * (∏ v ∈ primesAbove K l, v (y : K))) := by
        refine Finset.prod_congr rfl fun _ _ => Finset.prod_mul_distrib
    _ = ∏ l ∈ S,
          ((((padicNorm l (x : ℚ) : ℚ) : ℝ)) ^ Module.finrank ℚ K *
            (((padicNorm l (y : ℚ) : ℚ) : ℝ)) ^ Module.finrank ℚ K) := by
        refine Finset.prod_congr rfl fun l hl => ?_
        rw [prod_primesAbove_int (hS l hl) hx, prod_primesAbove_int (hS l hl) hy]
    _ = ∏ l ∈ S, (((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) ^ Module.finrank ℚ K := by
        refine Finset.prod_congr rfl fun _ _ => ?_
        rw [← mul_pow]
        push_cast
        rfl
    _ = (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) ^ Module.finrank ℚ K :=
        Finset.prod_pow _ _ _

theorem sum_log_absNorm_primesAbove_prime {l : ℕ} (hl : l.Prime) :
    (∑ v ∈ primesAbove K l, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
      (Module.finrank ℚ K : ℝ) * Real.log (l : ℝ) := by
  have hEach : ∀ v ∈ primesAbove K l,
      (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ (v (l : K))⁻¹ := by
    intro v hv
    have hvl_lt : v (l : K) < 1 := (mem_primesAbove_iff hl v).mp hv
    have hvl_pos : 0 < v (l : K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hl.ne_zero)
    let xO : 𝓞 K := (l : 𝓞 K)
    have hxO_ne : xO ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
    have hMulEq := FinitePlace.apply_mul_absNorm_pow_eq_one v hxO_ne
    have hCastEq : ((xO : K)) = (l : K) := by simp [xO]
    rw [hCastEq] at hMulEq
    set e : ℕ := multiplicity v.maximalIdeal.asIdeal (Ideal.span {xO})
    have he_pos : 1 ≤ e := by
      by_contra h0
      have he0 : e = 0 := by omega
      rw [he0, pow_zero, mul_one] at hMulEq
      linarith
    have hNormNe0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, zero_pow (by omega), mul_zero] at hMulEq
      norm_num at hMulEq
    have hNormGe1 : (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hNormNe0
    have hPowGe : (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
        (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ e := by
      simpa using pow_le_pow_right₀ hNormGe1 he_pos
    have hInvEq : (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ e = (v (l : K))⁻¹ :=
      eq_inv_of_mul_eq_one_right hMulEq
    exact hPowGe.trans_eq hInvEq
  have hProdPos : ∀ v ∈ primesAbove K l,
      0 < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    intro v hv
    let xO : 𝓞 K := (l : 𝓞 K)
    have hxO_ne : xO ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
    have hMulEq := FinitePlace.apply_mul_absNorm_pow_eq_one v hxO_ne
    have hvl_lt : v (l : K) < 1 := (mem_primesAbove_iff hl v).mp hv
    have hCastEq : ((xO : K)) = (l : K) := by simp [xO]
    rw [hCastEq] at hMulEq
    have hNormNe0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
      intro h0
      by_cases he0 : multiplicity v.maximalIdeal.asIdeal (Ideal.span {xO}) = 0
      · rw [he0, pow_zero, mul_one] at hMulEq; linarith
      · rw [h0, Nat.cast_zero, zero_pow he0, mul_zero] at hMulEq; norm_num at hMulEq
    exact_mod_cast Nat.pos_of_ne_zero hNormNe0
  have hProdLe :
      (∏ v ∈ primesAbove K l, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        (l : ℝ) ^ Module.finrank ℚ K := by
    calc
      (∏ v ∈ primesAbove K l, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        ≤ ∏ v ∈ primesAbove K l, (v (l : K))⁻¹ := by
          gcongr with v hv
          exact hEach v hv
      _ = (∏ v ∈ primesAbove K l, v (l : K))⁻¹ := by rw [Finset.prod_inv_distrib]
      _ = (l : ℝ) ^ Module.finrank ℚ K := by
          rw [prod_primesAbove_prime hl, inv_inv]
  have hAllPos : 0 < ∏ v ∈ primesAbove K l, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    Finset.prod_pos hProdPos
  rw [← Real.log_prod (fun v hv => (hProdPos v hv).ne'), ← Real.log_pow]
  exact Real.log_le_log hAllPos hProdLe

theorem sum_log_absNorm_primesAbove_finset {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime) :
    (∑ v ∈ primesAboveFinset K S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
      (Module.finrank ℚ K : ℝ) * logSum S := by
  dsimp only [primesAboveFinset, logSum]
  have hPairDisj : (S : Set ℕ).PairwiseDisjoint (primesAbove K) := by
    intro l₁ hl₁ l₂ hl₂ hne
    exact disjoint_primesAbove (hS l₁ hl₁) (hS l₂ hl₂) hne
  rw [Finset.sum_biUnion hPairDisj, Finset.mul_sum]
  exact Finset.sum_le_sum fun l hl => sum_log_absNorm_primesAbove_prime (hS l hl)

end PlacesAbovePrimes

/-! ## Section 3: Exact Projective Height of Coprime Rational Points and Orthogonal Hyperplanes -/

section ProjectiveHeights

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem infiniteNorm_pair (w : InfinitePlace K) (a b : K) :
    infiniteNorm w ![a, b] = max (w a) (w b) := by
  dsimp only [infiniteNorm]
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le
      (le_ciSup (Finite.bddAbove_range (fun i : Fin 2 => w (![a, b] i))) 0)
      (le_ciSup (Finite.bddAbove_range (fun i : Fin 2 => w (![a, b] i))) 1)

theorem finiteNorm_pair (v : FinitePlace K) (a b : K) :
    finiteNorm v ![a, b] = max (v a) (v b) := by
  dsimp only [finiteNorm]
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le
      (le_ciSup (Finite.bddAbove_range (fun i : Fin 2 => v (![a, b] i))) 0)
      (le_ciSup (Finite.bddAbove_range (fun i : Fin 2 => v (![a, b] i))) 1)

omit [NumberField K] in
theorem infiniteNorm_pos_of_ne_zero {r : ℕ} (w : InfinitePlace K) {z : Fin r → K} (hz : z ≠ 0) :
    0 < infiniteNorm w z := by
  have hne : ∃ i : Fin r, z i ≠ 0 := Function.ne_iff.mp hz
  rcases hne with ⟨i, hi⟩
  have : Nonempty (Fin r) := ⟨i⟩
  exact (InfinitePlace.pos_iff.mpr hi).trans_le
    (le_ciSup (Finite.bddAbove_range (fun j : Fin r => w (z j))) i)

theorem finiteNorm_pos_of_ne_zero {r : ℕ} (v : FinitePlace K) {z : Fin r → K} (hz : z ≠ 0) :
    0 < finiteNorm v z := by
  have hne : ∃ i : Fin r, z i ≠ 0 := Function.ne_iff.mp hz
  rcases hne with ⟨i, hi⟩
  have : Nonempty (Fin r) := ⟨i⟩
  exact (FinitePlace.pos_iff.mpr hi).trans_le
    (le_ciSup (Finite.bddAbove_range (fun j : Fin r => v (z j))) i)

theorem hasFiniteMulSupport_finiteNorm {r : ℕ} {z : Fin r → K} (hz : z ≠ 0) :
    (fun v : FinitePlace K => finiteNorm v z).HasFiniteMulSupport := by
  have hne : ∃ i₀ : Fin r, z i₀ ≠ 0 := Function.ne_iff.mp hz
  rcases hne with ⟨i₀, _⟩
  have : Nonempty (Fin r) := ⟨i₀⟩
  let S_supp : Set (FinitePlace K) :=
    ⋃ (i : Fin r) (_hi : z i ≠ 0), Function.mulSupport (fun v : FinitePlace K => v (z i))
  have hFin : S_supp.Finite :=
    Set.finite_iUnion fun i => Set.finite_iUnion fun hi => FinitePlace.hasFiniteMulSupport hi
  refine hFin.subset fun v hv => ?_
  rw [Function.mem_mulSupport] at hv
  by_contra hNot
  have hAllEq : ∀ i : Fin r, z i ≠ 0 → v (z i) = 1 := by
    intro i hi
    by_contra hne1
    exact hNot (Set.mem_iUnion₂.mpr ⟨i, hi, hne1⟩)
  have hNorm1 : finiteNorm v z = 1 := by
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      by_cases hi : z i = 0
      · simp [hi]
      · rw [hAllEq i hi]
    · rcases Function.ne_iff.mp hz with ⟨j, hj⟩
      exact (hAllEq j hj).symm.le.trans
        (le_ciSup (Finite.bddAbove_range (fun k : Fin r => v (z k))) j)
  exact hv hNorm1

/-- **Projective Scale Invariance of `affineHeight`**:
By the product formula `NumberField.prod_abs_eq_one`, scaling a nonzero vector `z : Fin r → K`
by `c ∈ Kˣ` leaves `relativeLogHeight` and `affineHeight` unchanged. -/
theorem affineHeight_smul_eq {r : ℕ} {c : K} (hc : c ≠ 0) {z : Fin r → K} (hz : z ≠ 0) :
    affineHeight (c • z) = affineHeight z := by
  have hne : ∃ i₀ : Fin r, z i₀ ≠ 0 := Function.ne_iff.mp hz
  rcases hne with ⟨i₀, _⟩
  have : Nonempty (Fin r) := ⟨i₀⟩
  suffices hRel : relativeLogHeight (c • z) = relativeLogHeight z by
    simp only [affineHeight, hRel]
  dsimp only [relativeLogHeight]
  have hInfEach : ∀ w : InfinitePlace K,
      infiniteNorm w (c • z) ^ w.mult = (w c ^ w.mult) * (infiniteNorm w z ^ w.mult) := by
    intro w
    have hNorm : infiniteNorm w (c • z) = w c * infiniteNorm w z := by
      dsimp only [infiniteNorm, Pi.smul_apply, smul_eq_mul]
      simp_rw [map_mul]
      exact (Real.mul_iSup_of_nonneg (apply_nonneg w c) _).symm
    rw [hNorm, mul_pow]
  have hFinEach : ∀ v : FinitePlace K,
      finiteNorm v (c • z) = v c * finiteNorm v z := by
    intro v
    dsimp only [finiteNorm, Pi.smul_apply, smul_eq_mul]
    simp_rw [map_mul]
    exact (Real.mul_iSup_of_nonneg (apply_nonneg v c) _).symm
  simp_rw [hInfEach, Finset.prod_mul_distrib, hFinEach]
  rw [finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hc) (hasFiniteMulSupport_finiteNorm hz)]
  have hPF := NumberField.prod_abs_eq_one hc
  calc
    ((∏ x : InfinitePlace K, x c ^ x.mult) * ∏ x : InfinitePlace K, infiniteNorm x z ^ x.mult) *
        ((∏ᶠ v : FinitePlace K, v c) * ∏ᶠ v : FinitePlace K, finiteNorm v z)
      = ((∏ x : InfinitePlace K, x c ^ x.mult) * ∏ᶠ v : FinitePlace K, v c) *
          ((∏ x : InfinitePlace K, infiniteNorm x z ^ x.mult) *
            ∏ᶠ v : FinitePlace K, finiteNorm v z) := by ring
    _ = 1 * ((∏ x : InfinitePlace K, infiniteNorm x z ^ x.mult) *
          ∏ᶠ v : FinitePlace K, finiteNorm v z) := by rw [hPF]
    _ = (∏ x : InfinitePlace K, infiniteNorm x z ^ x.mult) *
          ∏ᶠ v : FinitePlace K, finiteNorm v z := one_mul _

/-- **Exact Height of a Coprime Integer Pair**:
For coprime `x, y : ℤ` (`x ≠ 0 ∨ y ≠ 0`), `affineHeight ![(x : K), (y : K)] = Real.log (max |x| |y|)`. -/
theorem affineHeight_coprime_intPair {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) (hcop : IsCoprime x y) :
    affineHeight ![(x : K), (y : K)] = Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
  have hM_pos : 0 < max |(x : ℝ)| |(y : ℝ)| := by
    rcases hxy with hx | hy
    · exact (abs_pos.mpr (Int.cast_ne_zero.mpr hx)).trans_le (le_max_left _ _)
    · exact (abs_pos.mpr (Int.cast_ne_zero.mpr hy)).trans_le (le_max_right _ _)
  have hFin1 : (∏ᶠ v : FinitePlace K, finiteNorm v ![(x : K), (y : K)]) = 1 := by
    refine finprod_eq_one_of_forall_eq_one fun v => ?_
    rw [finiteNorm_pair]
    exact finitePlace_max_eq_one_of_isCoprime v hcop
  have hInf : (∏ w : InfinitePlace K, infiniteNorm w ![(x : K), (y : K)] ^ w.mult) =
      (max |(x : ℝ)| |(y : ℝ)|) ^ Module.finrank ℚ K := by
    have hEach : ∀ w : InfinitePlace K,
        infiniteNorm w ![(x : K), (y : K)] ^ w.mult = (max |(x : ℝ)| |(y : ℝ)|) ^ w.mult := by
      intro w
      rw [infiniteNorm_pair, infinitePlace_intCast, infinitePlace_intCast]
    simp_rw [hEach, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  dsimp only [affineHeight, relativeLogHeight]
  rw [hFin1, mul_one, hInf, Real.log_pow]
  have hD_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  exact mul_div_cancel_left₀ _ hD_pos.ne'

/-- **Exact Height of Any Orthogonal Hyperplane to a Coprime Integer Point in Dimension `2`**:
If `x ≠ 0`, `0 < y`, `IsCoprime x y`, and `u : Fin 2 → K` satisfies `u ≠ 0` and
`u ⬝ᵥ ![(x : K), (y : K)] = 0`, then `affineHeight u = Real.log (max |(x : ℝ)| (y : ℝ))`. -/
theorem affineHeight_orthogonal_eq_of_coprime {x y : ℤ} (_hx : x ≠ 0) (hy : 0 < y)
    (hcop : IsCoprime x y) {u : Fin 2 → K} (hu : u ≠ 0)
    (horth : u ⬝ᵥ ![(x : K), (y : K)] = 0) :
    affineHeight u = Real.log (max |(x : ℝ)| (y : ℝ)) := by
  have hyK_ne : (y : K) ≠ 0 := Int.cast_ne_zero.mpr hy.ne'
  have hDot : u 0 * (x : K) + u 1 * (y : K) = 0 := by
    have h1 := horth
    dsimp only [dotProduct] at h1
    rw [Fin.sum_univ_two] at h1
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using h1
  have hu1 : u 1 = -(u 0 * (x : K)) / (y : K) :=
    eq_div_of_mul_eq hyK_ne (eq_neg_of_add_eq_zero_right hDot)
  have hu0_ne : u 0 ≠ 0 := by
    intro h0
    apply hu
    ext i
    fin_cases i
    · exact h0
    · simp [hu1, h0]
  let c : K := u 0 / (y : K)
  have hc_ne : c ≠ 0 := div_ne_zero hu0_ne hyK_ne
  let z : Fin 2 → K := ![(y : K), -(x : K)]
  have hz_ne : z ≠ 0 := fun h0 => hyK_ne (by simpa [z] using congrFun h0 0)
  have hu_eq : u = c • z := by
    ext i
    fin_cases i
    · dsimp only [c, z, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      exact (div_mul_cancel₀ (u 0) hyK_ne).symm
    · change u 1 = (u 0 / (y : K)) * -(x : K)
      rw [hu1]
      ring
  have hcop' : IsCoprime y (-x) := hcop.symm.neg_right
  have hz_cast : z = ![(y : K), ((-x : ℤ) : K)] := by
    ext i; fin_cases i <;> simp [z]
  rw [hu_eq, affineHeight_smul_eq hc_ne hz_ne, hz_cast,
    affineHeight_coprime_intPair (Or.inl hy.ne') hcop']
  push_cast
  rw [abs_neg, abs_of_pos (by exact_mod_cast hy : (0 : ℝ) < (y : ℝ)), max_comm]

theorem formHeight_basis_zero : formHeight (![1, 0] : Fin 2 → K) = 0 := by
  let v3 : Fin 3 → K := Fin.cons 1 (![1, 0] : Fin 2 → K)
  have hInf1 : ∀ w : InfinitePlace K, infiniteNorm w v3 = 1 := by
    intro w
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      fin_cases i <;> simp [v3]
    · have h0 : (1 : ℝ) = w (v3 0) := by simp [v3]
      rw [h0]
      exact le_ciSup (Finite.bddAbove_range (fun i : Fin 3 => w (v3 i))) 0
  have hFin1 : ∀ v : FinitePlace K, finiteNorm v v3 = 1 := by
    intro v
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      fin_cases i <;> simp [v3]
    · have h0 : (1 : ℝ) = v (v3 0) := by simp [v3]
      rw [h0]
      exact le_ciSup (Finite.bddAbove_range (fun i : Fin 3 => v (v3 i))) 0
  have hRel1 : relativeLogHeight v3 = 1 := by
    unfold relativeLogHeight
    simp only [hInf1, one_pow, Finset.prod_const_one, one_mul]
    exact finprod_eq_one_of_forall_eq_one hFin1
  change affineHeight v3 = 0
  rw [affineHeight, hRel1, Real.log_one, zero_div]

theorem formHeight_basis_one : formHeight (![0, 1] : Fin 2 → K) = 0 := by
  let v3 : Fin 3 → K := Fin.cons 1 (![0, 1] : Fin 2 → K)
  have hInf1 : ∀ w : InfinitePlace K, infiniteNorm w v3 = 1 := by
    intro w
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      fin_cases i <;> simp [v3]
    · have h0 : (1 : ℝ) = w (v3 0) := by simp [v3]
      rw [h0]
      exact le_ciSup (Finite.bddAbove_range (fun i : Fin 3 => w (v3 i))) 0
  have hFin1 : ∀ v : FinitePlace K, finiteNorm v v3 = 1 := by
    intro v
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      fin_cases i <;> simp [v3]
    · have h0 : (1 : ℝ) = v (v3 0) := by simp [v3]
      rw [h0]
      exact le_ciSup (Finite.bddAbove_range (fun i : Fin 3 => v (v3 i))) 0
  have hRel1 : relativeLogHeight v3 = 1 := by
    unfold relativeLogHeight
    simp only [hInf1, one_pow, Finset.prod_const_one, one_mul]
    exact finprod_eq_one_of_forall_eq_one hFin1
  change affineHeight v3 = 0
  rw [affineHeight, hRel1, Real.log_one, zero_div]

end ProjectiveHeights

/-! ## Section 4: Splitting-Field Degree, Discriminant Bound, Form Height, and Root Matching -/

section SplittingFieldEstimates

/-- Linear forms `L : Fin (d + 2) → Fin 2 → E` for the Ridout-to-Subspace reduction:
`L 0 = ![1, 0]`, `L 1 = ![0, 1]`, and `L (j + 2) = ![1, -rE j]` (`j : Fin d`). -/
noncomputable def ridoutForms {d : ℕ} {E : Type} [Field E] (rE : Fin d → E)
    (k : Fin (d + 2)) : Fin 2 → E :=
  if _hk0 : k.1 = 0 then ![1, 0]
  else if _hk1 : k.1 = 1 then ![0, 1]
  else ![1, -rE ⟨k.1 - 2, by omega⟩]

/-- Enumeration `Fin d ≃ fQ.rootSet fQ.SplittingField` for irreducible `f ∈ ℤ[X]` of degree `d`. -/
noncomputable def splittingFieldRootEquiv {d : ℕ} {f : ℤ[X]} (hdf : f.natDegree = d)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) :
    Fin d ≃ ((f.map (Int.castRingHom ℚ)).rootSet (f.map (Int.castRingHom ℚ)).SplittingField) := by
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  have hfQ_deg : fQ.natDegree = d :=
    (Polynomial.natDegree_map_eq_of_injective Int.cast_injective f).trans hdf
  have hCard : Fintype.card (fQ.rootSet fQ.SplittingField) = d :=
    (Polynomial.card_rootSet_eq_natDegree hf.separable (Polynomial.SplittingField.splits fQ)).trans
      hfQ_deg
  exact (Fintype.equivFinOfCardEq hCard).symm

theorem aeval_int_eq_zero_of_mem_rootSet {f : ℤ[X]} {L : Type} [Field L] [Algebra ℚ L]
    {r : L} (hr : r ∈ (f.map (Int.castRingHom ℚ)).rootSet L) :
    Polynomial.aeval r f = 0 := by
  have hr0 : Polynomial.aeval r (f.map (Int.castRingHom ℚ)) = 0 :=
    (Polynomial.mem_rootSet.mp hr).2
  have hMap : (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ L) = f.map (algebraMap ℤ L) := by
    rw [Polynomial.map_map]
    ext z; simp
  rwa [Polynomial.aeval_def, ← Polynomial.eval_map, hMap, Polynomial.eval_map,
    ← Polynomial.aeval_def] at hr0

/-- At every infinite place `w` of `E = fQ.SplittingField`, `w.embedding` sends one of the `d`
enumerated roots `rE j` (`j : Fin d`) to `(α : ℂ)`. -/
theorem exists_root_image_eq_real_root {d : ℕ} {f : ℤ[X]} (hdf : f.natDegree = d)
    (hf : Irreducible (f.map (Int.castRingHom ℚ)))
    {α : ℝ} (hα : Polynomial.aeval α f = 0)
    (w : InfinitePlace (f.map (Int.castRingHom ℚ)).SplittingField) :
    let eRoot := splittingFieldRootEquiv hdf hf
    ∃ j : Fin d, w.embedding (eRoot j).1 = (α : ℂ) := by
  intro eRoot
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  let E := fQ.SplittingField
  let φ : E →+* ℂ := w.embedding
  have hfQ_ne : fQ ≠ 0 := hf.ne_zero
  have hfQ_deg : fQ.natDegree = d :=
    (Polynomial.natDegree_map_eq_of_injective Int.cast_injective f).trans hdf
  have hCardC : Fintype.card (fQ.rootSet ℂ) = d :=
    (Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits (fQ.map (algebraMap ℚ ℂ)))).trans
      hfQ_deg
  let g : Fin d → fQ.rootSet ℂ := fun j =>
    ⟨φ (eRoot j).1, Polynomial.mem_rootSet.mpr ⟨hfQ_ne, by
      have hr := (Polynomial.mem_rootSet.mp (eRoot j).2).2
      let φAlg : E →ₐ[ℚ] ℂ := φ.toRatAlgHom
      have hEval : Polynomial.aeval (φAlg (eRoot j).1) fQ = φAlg (Polynomial.aeval (eRoot j).1 fQ) :=
        Polynomial.aeval_algHom_apply φAlg (eRoot j).1 fQ
      change Polynomial.aeval (φAlg (eRoot j).1) fQ = 0
      rw [hEval, hr, map_zero]⟩⟩
  have hg_inj : Function.Injective g := by
    intro j₁ j₂ hEq
    have hφ : φ (eRoot j₁).1 = φ (eRoot j₂).1 := congrArg Subtype.val hEq
    exact eRoot.injective (Subtype.ext (φ.injective hφ))
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by rw [Fintype.card_fin, hCardC]⟩
  have hαC_mem : (α : ℂ) ∈ fQ.rootSet ℂ := by
    refine Polynomial.mem_rootSet.mpr ⟨hfQ_ne, ?_⟩
    have hαZ : Polynomial.aeval (α : ℂ) f = 0 := by
      let ofR : ℝ →ₐ[ℤ] ℂ := (Algebra.ofId ℝ ℂ).restrictScalars ℤ
      have h1 : Polynomial.aeval (ofR α) f = ofR (Polynomial.aeval α f) :=
        Polynomial.aeval_algHom_apply ofR α f
      change Polynomial.aeval (ofR α) f = 0
      rw [h1, hα, map_zero]
    dsimp only [fQ]
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.aeval_map_algebraMap ℚ (α : ℂ) f]
    exact hαZ
  obtain ⟨j, hj⟩ := hg_bij.2 ⟨(α : ℂ), hαC_mem⟩
  exact ⟨j, congrArg Subtype.val hj⟩

/-- Height bound `listHeight (ridoutForms rE) ≤ 2 * Real.log (coefficientNorm f)` on the splitting
field `E = fQ.SplittingField`. -/
theorem listHeight_ridoutForms_le {d : ℕ} (hd : 2 ≤ d) {f : ℤ[X]} (hdf : f.natDegree = d)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) :
    let E := (f.map (Int.castRingHom ℚ)).SplittingField
    letI : NumberField E := {}
    let eRoot := splittingFieldRootEquiv hdf hf
    listHeight (K := E) (ridoutForms (fun j => (eRoot j).1)) ≤
      2 * Real.log (coefficientNorm f) := by
  let E := (f.map (Int.castRingHom ℚ)).SplittingField
  have : NumberField E := {}
  let eRoot := splittingFieldRootEquiv hdf hf
  have hd' : 2 ≤ f.natDegree := hdf ▸ hd
  have hH_ge2 : 2 ≤ coefficientNorm f := two_le_coefficientNorm hd' hf
  have hH_pos : 0 < coefficientNorm f := by linarith
  have hLogH_nn : 0 ≤ Real.log (coefficientNorm f) := Real.log_nonneg (by linarith)
  have : Nonempty (Fin (d + 2)) := ⟨⟨0, by omega⟩⟩
  refine ciSup_le fun k => ?_
  dsimp only [ridoutForms]
  have hD_pos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := E)
  split_ifs with hk0 hk1
  · rw [formHeight_basis_zero (K := E)]; positivity
  · rw [formHeight_basis_one (K := E)]; positivity
  · -- L k = ![1, -rE j]
    dsimp only [formHeight]
    set j : Fin d := ⟨k.1 - 2, by omega⟩
    set r : E := (eRoot j).1
    set z : Fin 3 → E := Fin.cons 1 ![1, -r]
    have hz_ne : z ≠ 0 := fun h0 => (one_ne_zero : (1 : E) ≠ 0) (by simpa [z] using congrFun h0 (0 : Fin 3))
    have hr_root : Polynomial.aeval r f = 0 := aeval_int_eq_zero_of_mem_rootSet (eRoot j).2
    -- Infinite places: infiniteNorm w z ≤ coefficientNorm f
    have hInfLe : ∀ w : InfinitePlace E, infiniteNorm w z ≤ coefficientNorm f := by
      intro w
      refine ciSup_le fun i => ?_
      fin_cases i
      · simp [z]; linarith
      · simp [z]; linarith
      · change w (-r) ≤ coefficientNorm f
        rw [← InfinitePlace.norm_embedding_eq, map_neg, norm_neg]
        have hw_root : Polynomial.aeval (w.embedding r) f = 0 := by
          let φZ : E →ₐ[ℤ] ℂ := w.embedding.toIntAlgHom
          have h1 : Polynomial.aeval (φZ r) f = φZ (Polynomial.aeval r f) :=
            Polynomial.aeval_algHom_apply φZ r f
          change Polynomial.aeval (φZ r) f = 0
          rw [h1, hr_root, map_zero]
        exact norm_complex_root_le_coefficientNorm hd' hf hw_root
    have hInfProdLe :
        (∏ w : InfinitePlace E, infiniteNorm w z ^ w.mult) ≤
          (coefficientNorm f) ^ Module.finrank ℚ E := by
      calc
        (∏ w : InfinitePlace E, infiniteNorm w z ^ w.mult)
          ≤ ∏ w : InfinitePlace E, (coefficientNorm f) ^ w.mult :=
            Finset.prod_le_prod₀
              (fun w _ => pow_nonneg (infiniteNorm_pos_of_ne_zero w hz_ne).le _)
              (fun w _ => pow_le_pow_left₀ (infiniteNorm_pos_of_ne_zero w hz_ne).le (hInfLe w) _)
        _ = (coefficientNorm f) ^ Module.finrank ℚ E := by
            rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    -- Finite places: a_d * r is integral over ℤ, so v r ≤ (v a_d)⁻¹ and finiteNorm v z ≤ (v a_d)⁻¹
    let ad : ℤ := f.leadingCoeff
    have hf_ne : f ≠ 0 := fun h0 => by simp [h0] at hd'
    have had_ne : ad ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    have hadE_ne : (ad : E) ≠ 0 := Int.cast_ne_zero.mpr had_ne
    have hInt : IsIntegral ℤ ((ad : E) * r) := by
      simpa [ad, zsmul_eq_mul] using isIntegral_leadingCoeff_smul f r hr_root
    have hFinLe : ∀ v : FinitePlace E, finiteNorm v z ≤ (v (ad : E))⁻¹ := by
      intro v
      have hv_ad_pos : 0 < v (ad : E) := FinitePlace.pos_iff.mpr hadE_ne
      have hv_ad_le1 : v (ad : E) ≤ 1 := finitePlace_intCast_le_one v ad
      have h1_le_inv : 1 ≤ (v (ad : E))⁻¹ := one_le_inv₀ hv_ad_pos |>.mpr hv_ad_le1
      refine ciSup_le fun i => ?_
      fin_cases i
      · simpa [z] using h1_le_inv
      · simpa [z] using h1_le_inv
      · change v (-r) ≤ (v (ad : E))⁻¹
        rw [map_neg_eq_map]
        have hMulLe1 : v (ad : E) * v r ≤ 1 := by
          rw [← map_mul]
          exact finitePlace_le_one_of_isIntegral v hInt
        exact ((le_div_iff₀' hv_ad_pos).mpr hMulLe1).trans_eq (one_div _)
    -- Bound ∏ᶠ v, finiteNorm v z ≤ ∏ᶠ v, (v ad)⁻¹ = |ad| ^ D ≤ H ^ D
    let S_z : Finset (FinitePlace E) :=
      Set.Finite.toFinset (s := Function.mulSupport fun v : FinitePlace E => finiteNorm v z)
        (hasFiniteMulSupport_finiteNorm hz_ne)
    let S_ad : Finset (FinitePlace E) :=
      Set.Finite.toFinset (s := Function.mulSupport fun v : FinitePlace E => v (ad : E))
        (FinitePlace.hasFiniteMulSupport hadE_ne)
    let S_fin : Finset (FinitePlace E) := S_z ∪ S_ad
    have hFinProdZ : (∏ᶠ v : FinitePlace E, finiteNorm v z) = ∏ v ∈ S_fin, finiteNorm v z :=
      finprod_eq_prod_of_mulSupport_subset _ (fun v hv =>
        Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hv))
    have hFinProdAd : (∏ᶠ v : FinitePlace E, v (ad : E)) = ∏ v ∈ S_fin, v (ad : E) :=
      finprod_eq_prod_of_mulSupport_subset _ (fun v hv =>
        Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hv))
    have hPF_ad := NumberField.prod_abs_eq_one hadE_ne
    have hInfAd : (∏ w : InfinitePlace E, w (ad : E) ^ w.mult) =
        |(ad : ℝ)| ^ Module.finrank ℚ E := by
      have hEach : ∀ w : InfinitePlace E, w (ad : E) ^ w.mult = |(ad : ℝ)| ^ w.mult := fun w => by
        rw [infinitePlace_intCast]
      simp_rw [hEach, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    rw [hInfAd, hFinProdAd] at hPF_ad
    have hProdAdInv : (∏ v ∈ S_fin, (v (ad : E))⁻¹) = |(ad : ℝ)| ^ Module.finrank ℚ E := by
      have hProdNe : (∏ v ∈ S_fin, v (ad : E)) ≠ 0 :=
        (Finset.prod_pos fun v _ => FinitePlace.pos_iff.mpr hadE_ne).ne'
      rw [Finset.prod_inv_distrib]
      field_simp [hProdNe]
      linarith [hPF_ad]
    have had_le_H : |(ad : ℝ)| ≤ coefficientNorm f := by
      dsimp only [ad, coefficientNorm, Polynomial.leadingCoeff]
      exact Finset.single_le_sum (f := fun i => |(f.coeff i : ℝ)|) (fun i _ => abs_nonneg _)
        (Polynomial.mem_support_iff.mpr had_ne)
    have hFinProdLe :
        (∏ᶠ v : FinitePlace E, finiteNorm v z) ≤ (coefficientNorm f) ^ Module.finrank ℚ E := by
      rw [hFinProdZ]
      calc
        (∏ v ∈ S_fin, finiteNorm v z)
          ≤ ∏ v ∈ S_fin, (v (ad : E))⁻¹ :=
            Finset.prod_le_prod₀
              (fun v _ => (finiteNorm_pos_of_ne_zero v hz_ne).le)
              (fun v _ => hFinLe v)
        _ = |(ad : ℝ)| ^ Module.finrank ℚ E := hProdAdInv
        _ ≤ (coefficientNorm f) ^ Module.finrank ℚ E :=
            pow_le_pow_left₀ (abs_nonneg _) had_le_H _
    have hRelPos : 0 < relativeLogHeight z :=
      mul_pos (Finset.prod_pos fun w _ => pow_pos (infiniteNorm_pos_of_ne_zero w hz_ne) _)
        (by
          rw [hFinProdZ]
          exact Finset.prod_pos fun v _ => finiteNorm_pos_of_ne_zero v hz_ne)
    have hRelLe : relativeLogHeight z ≤ ((coefficientNorm f) ^ 2) ^ Module.finrank ℚ E := by
      dsimp only [relativeLogHeight]
      calc
        (∏ w : InfinitePlace E, infiniteNorm w z ^ w.mult) * (∏ᶠ v : FinitePlace E, finiteNorm v z)
          ≤ (coefficientNorm f) ^ Module.finrank ℚ E * (coefficientNorm f) ^ Module.finrank ℚ E :=
            mul_le_mul hInfProdLe hFinProdLe
              (by rw [hFinProdZ]; exact Finset.prod_nonneg fun v _ => (finiteNorm_pos_of_ne_zero v hz_ne).le)
              (pow_nonneg hH_pos.le _)
        _ = ((coefficientNorm f) ^ 2) ^ Module.finrank ℚ E := by
            rw [← mul_pow, sq]
    dsimp only [affineHeight]
    rw [div_le_iff₀ hD_pos]
    calc
      Real.log (relativeLogHeight z)
        ≤ Real.log (((coefficientNorm f) ^ 2) ^ Module.finrank ℚ E) :=
          Real.log_le_log hRelPos hRelLe
      _ = 2 * Real.log (coefficientNorm f) * (Module.finrank ℚ E : ℝ) := by
          rw [Real.log_pow, Real.log_pow]
          push_cast
          ring

/-- Integral monomial family `μ ν = ∏ j : Fin d, ((f.leadingCoeff : E) * rE j) ^ (ν j).1`
spanning `E = fQ.SplittingField` over `ℚ`. -/
noncomputable def splittingMonomial {d : ℕ} {f : ℤ[X]} (hdf : f.natDegree = d)
    (hf : Irreducible (f.map (Int.castRingHom ℚ)))
    (ν : Fin d → Fin d) : (f.map (Int.castRingHom ℚ)).SplittingField :=
  let eRoot := splittingFieldRootEquiv hdf hf
  ∏ j : Fin d, ((f.leadingCoeff : (f.map (Int.castRingHom ℚ)).SplittingField) * (eRoot j).1) ^ (ν j).1

theorem splittingMonomial_isIntegral {d : ℕ} {f : ℤ[X]} (hdf : f.natDegree = d)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (ν : Fin d → Fin d) :
    IsIntegral ℤ (splittingMonomial hdf hf ν) := by
  dsimp only [splittingMonomial]
  refine Subalgebra.prod_mem (integralClosure ℤ _) fun j _ =>
    Subalgebra.pow_mem (integralClosure ℤ _) ?_ _
  have hr : Polynomial.aeval ((splittingFieldRootEquiv hdf hf) j).1 f = 0 :=
    aeval_int_eq_zero_of_mem_rootSet ((splittingFieldRootEquiv hdf hf) j).2
  simpa [mem_integralClosure_iff, zsmul_eq_mul] using isIntegral_leadingCoeff_smul f _ hr

theorem splittingMonomial_norm_embedding_le {d : ℕ} (hd : 2 ≤ d) {f : ℤ[X]} (hdf : f.natDegree = d)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (ν : Fin d → Fin d)
    (σ : (f.map (Int.castRingHom ℚ)).SplittingField →+* ℂ) :
    ‖σ (splittingMonomial hdf hf ν)‖ ≤ (coefficientNorm f) ^ (2 * d ^ 2) := by
  have hd' : 2 ≤ f.natDegree := hdf ▸ hd
  have hH_ge2 : 2 ≤ coefficientNorm f := two_le_coefficientNorm hd' hf
  have hH_ge1 : 1 ≤ coefficientNorm f := by linarith
  have hH2_ge1 : 1 ≤ (coefficientNorm f) ^ 2 := by nlinarith
  dsimp only [splittingMonomial]
  rw [map_prod, norm_prod]
  have hEach : ∀ j : Fin d,
      ‖σ (((f.leadingCoeff : (f.map (Int.castRingHom ℚ)).SplittingField) *
        ((splittingFieldRootEquiv hdf hf) j).1) ^ (ν j).1)‖ ≤
        ((coefficientNorm f) ^ 2) ^ d := by
    intro j
    rw [map_pow, norm_pow, map_mul, norm_mul, map_intCast, Complex.norm_intCast]
    have hf_ne : f ≠ 0 := fun h0 => by simp [h0] at hd'
    have had_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    have had_le : |(f.leadingCoeff : ℝ)| ≤ coefficientNorm f := by
      dsimp only [coefficientNorm, Polynomial.leadingCoeff]
      exact Finset.single_le_sum (f := fun i => |(f.coeff i : ℝ)|) (fun i _ => abs_nonneg _)
        (Polynomial.mem_support_iff.mpr had_ne)
    have hr_root : Polynomial.aeval ((splittingFieldRootEquiv hdf hf) j).1 f = 0 :=
      aeval_int_eq_zero_of_mem_rootSet ((splittingFieldRootEquiv hdf hf) j).2
    have hσ_root : Polynomial.aeval (σ ((splittingFieldRootEquiv hdf hf) j).1) f = 0 := by
      let φZ := σ.toIntAlgHom
      let rj := ((splittingFieldRootEquiv hdf hf) j).1
      have h1 : Polynomial.aeval (φZ rj) f = φZ (Polynomial.aeval rj f) :=
        Polynomial.aeval_algHom_apply φZ rj f
      change Polynomial.aeval (φZ rj) f = 0
      rw [h1, hr_root, map_zero]
    have hr_le : ‖σ ((splittingFieldRootEquiv hdf hf) j).1‖ ≤ coefficientNorm f :=
      norm_complex_root_le_coefficientNorm hd' hf hσ_root
    have hProdLe : |(f.leadingCoeff : ℝ)| * ‖σ ((splittingFieldRootEquiv hdf hf) j).1‖ ≤
        (coefficientNorm f) ^ 2 := by
      rw [sq]
      exact mul_le_mul had_le hr_le (norm_nonneg _) (by linarith)
    calc
      (|(f.leadingCoeff : ℝ)| * ‖σ ((splittingFieldRootEquiv hdf hf) j).1‖) ^ (ν j).1
        ≤ ((coefficientNorm f) ^ 2) ^ (ν j).1 :=
          pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hProdLe _
      _ ≤ ((coefficientNorm f) ^ 2) ^ d :=
          pow_le_pow_right₀ hH2_ge1 (ν j).2.le
  calc
    (∏ j : Fin d,
        ‖σ (((f.leadingCoeff : (f.map (Int.castRingHom ℚ)).SplittingField) *
          ((splittingFieldRootEquiv hdf hf) j).1) ^ (ν j).1)‖)
      ≤ ∏ _j : Fin d, ((coefficientNorm f) ^ 2) ^ d := by
        gcongr with j
        exact hEach j
    _ = (coefficientNorm f) ^ (2 * d ^ 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul]
        ring_nf

/-- `Submodule.span ℚ (Set.range (splittingMonomial hdf hf)) = ⊤`. -/
theorem span_splittingMonomial_eq_top {d : ℕ} (hd : 2 ≤ d) {f : ℤ[X]} (hdf : f.natDegree = d)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) :
    Submodule.span ℚ (Set.range (splittingMonomial hdf hf)) = ⊤ := by
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  let E := fQ.SplittingField
  let eRoot := splittingFieldRootEquiv hdf hf
  let W : Submodule ℚ E := Submodule.span ℚ (Set.range (splittingMonomial hdf hf))
  have hd_pos : 0 < d := by omega
  have h1_mem : (1 : E) ∈ W := by
    refine Submodule.subset_span ⟨fun _ => ⟨0, hd_pos⟩, ?_⟩
    simp [splittingMonomial]
  have hd' : 2 ≤ f.natDegree := hdf ▸ hd
  have hf_ne : f ≠ 0 := fun h0 => by simp [h0] at hd'
  have had_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  -- Key step: multiplying any monomial μ ν by (a_d : E) * r_j stays in W!
  have hMulMem : ∀ (j₀ : Fin d) (z : E), z ∈ W →
      ((f.leadingCoeff : E) * (eRoot j₀).1) * z ∈ W := by
    intro j₀ z hz
    let mulLeft : E →ₗ[ℚ] E := LinearMap.mulLeft ℚ ((f.leadingCoeff : E) * (eRoot j₀).1)
    change z ∈ W.comap mulLeft
    refine (Submodule.span_le.mpr ?_) hz
    rintro _ ⟨ν, rfl⟩
    change ((f.leadingCoeff : E) * (eRoot j₀).1) * splittingMonomial hdf hf ν ∈ W
    set β : Fin d → E := fun j => (f.leadingCoeff : E) * (eRoot j).1
    have hSplitProd :
        splittingMonomial hdf hf ν =
          (β j₀) ^ (ν j₀).1 * ∏ j ∈ Finset.univ.erase j₀, (β j) ^ (ν j).1 := by
      dsimp only [splittingMonomial, β]
      exact (Finset.mul_prod_erase Finset.univ (fun j => (β j) ^ (ν j).1) (Finset.mem_univ j₀)).symm
    rw [hSplitProd, ← mul_assoc, ← pow_succ']
    by_cases hlt : (ν j₀).1 + 1 < d
    · let ν' : Fin d → Fin d := Function.update ν j₀ ⟨(ν j₀).1 + 1, hlt⟩
      have hEq :
          (β j₀) ^ ((ν j₀).1 + 1) * (∏ j ∈ Finset.univ.erase j₀, (β j) ^ (ν j).1) =
            splittingMonomial hdf hf ν' := by
        dsimp only [splittingMonomial, β]
        rw [← Finset.mul_prod_erase Finset.univ (fun j => (β j) ^ (ν' j).1) (Finset.mem_univ j₀)]
        congr 1
        · simp [ν', β]
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hj_ne : j ≠ j₀ := Finset.ne_of_mem_erase hj
          simp [ν', hj_ne, β]
      rw [hEq]
      exact Submodule.subset_span ⟨ν', rfl⟩
    · -- (ν j₀).1 + 1 = d: express (β j₀) ^ d as a ℚ-linear combination of (β j₀) ^ k (k < d)
      have hEqD : (ν j₀).1 + 1 = d := by omega
      rw [hEqD]
      have hr_root : Polynomial.aeval (eRoot j₀).1 f = 0 :=
        aeval_int_eq_zero_of_mem_rootSet (eRoot j₀).2
      have hSum0 : ∑ k ∈ Finset.range (d + 1), (f.coeff k : E) * ((eRoot j₀).1) ^ k = 0 := by
        have h := hr_root
        rw [Polynomial.aeval_eq_sum_range' (by omega : f.natDegree < d + 1)] at h
        simpa only [Algebra.smul_def, eq_intCast] using h
      rw [Finset.sum_range_succ] at hSum0
      have hLeadEq : (f.coeff d : E) * ((eRoot j₀).1) ^ d =
          -(∑ k ∈ Finset.range d, (f.coeff k : E) * ((eRoot j₀).1) ^ k) :=
        eq_neg_of_add_eq_zero_right hSum0
      have hCoeffD : f.coeff d = f.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hdf]
      rw [hCoeffD] at hLeadEq
      -- Multiply both sides by (f.leadingCoeff : E) ^ (d - 1)
      have hBetaD :
          (β j₀) ^ d =
            ∑ k ∈ Finset.range d,
              ((-(f.coeff k * f.leadingCoeff ^ (d - 1 - k)) : ℤ) : ℚ) • (β j₀) ^ k := by
        dsimp only [β]
        calc
          ((f.leadingCoeff : E) * (eRoot j₀).1) ^ d
            = (f.leadingCoeff : E) ^ (d - 1) * ((f.leadingCoeff : E) * ((eRoot j₀).1) ^ d) := by
                rw [mul_pow]
                have hpowd : (f.leadingCoeff : E) ^ d =
                    (f.leadingCoeff : E) ^ (d - 1) * (f.leadingCoeff : E) := by
                  rw [← pow_succ]; congr 1; omega
                rw [hpowd]; ring
          _ = (f.leadingCoeff : E) ^ (d - 1) *
                (-(∑ k ∈ Finset.range d, (f.coeff k : E) * ((eRoot j₀).1) ^ k)) := by
                rw [hLeadEq]
          _ = ∑ k ∈ Finset.range d,
                -((f.leadingCoeff : E) ^ (d - 1) * ((f.coeff k : E) * ((eRoot j₀).1) ^ k)) := by
                rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
          _ = ∑ k ∈ Finset.range d,
                ((-(f.coeff k * f.leadingCoeff ^ (d - 1 - k)) : ℤ) : ℚ) •
                  ((f.leadingCoeff : E) * (eRoot j₀).1) ^ k := by
                refine Finset.sum_congr rfl fun k hk => ?_
                have hk_lt : k < d := Finset.mem_range.mp hk
                have hpow_ad : (f.leadingCoeff : E) ^ (d - 1) =
                    (f.leadingCoeff : E) ^ (d - 1 - k) * (f.leadingCoeff : E) ^ k := by
                  rw [← pow_add]; congr 1; omega
                rw [Algebra.smul_def, map_intCast, mul_pow, hpow_ad]
                push_cast
                ring
      rw [hBetaD, Finset.sum_mul]
      refine Submodule.sum_mem W fun k hk => ?_
      rw [smul_mul_assoc]
      refine W.smul_mem _ ?_
      have hk_lt : k < d := Finset.mem_range.mp hk
      let ν' : Fin d → Fin d := Function.update ν j₀ ⟨k, hk_lt⟩
      have hEq :
          (β j₀) ^ k * (∏ j ∈ Finset.univ.erase j₀, (β j) ^ (ν j).1) =
            splittingMonomial hdf hf ν' := by
        dsimp only [splittingMonomial, β]
        rw [← Finset.mul_prod_erase Finset.univ (fun j => (β j) ^ (ν' j).1) (Finset.mem_univ j₀)]
        congr 1
        · simp [ν', β]
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hj_ne : j ≠ j₀ := Finset.ne_of_mem_erase hj
          simp [ν', hj_ne, β]
      rw [hEq]
      exact Submodule.subset_span ⟨ν', rfl⟩
  -- Hence multiplying by r_j = (a_d : ℚ)⁻¹ • ((a_d : E) * r_j) also preserves W!
  have hMulRoot : ∀ (j₀ : Fin d) (z : E), z ∈ W → (eRoot j₀).1 * z ∈ W := by
    intro j₀ z hz
    have hadE_ne : (f.leadingCoeff : E) ≠ 0 := Int.cast_ne_zero.mpr had_ne
    have hEq : (eRoot j₀).1 * z =
        ((f.leadingCoeff : ℚ)⁻¹) • (((f.leadingCoeff : E) * (eRoot j₀).1) * z) := by
      rw [Algebra.smul_def, map_inv₀, map_intCast]
      field_simp [hadE_ne]
    rw [hEq]
    exact W.smul_mem _ (hMulMem j₀ z hz)
  -- Moreover W * W ⊆ W (since every monomial is a product of β j's), making W a Subalgebra ℚ E!
  have hMulClosed : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := by
    intro x hx
    let mulRightW : Submodule ℚ E :=
      { carrier := {t : E | ∀ y ∈ W, t * y ∈ W}
        add_mem' := fun {a b} ha hb y hy => by rw [add_mul]; exact W.add_mem (ha y hy) (hb y hy)
        zero_mem' := fun y _ => by simp
        smul_mem' := fun c {a} ha y hy => by rw [smul_mul_assoc]; exact W.smul_mem c (ha y hy) }
    change x ∈ mulRightW
    refine (Submodule.span_le.mpr ?_) hx
    rintro _ ⟨ν, rfl⟩ y hy
    dsimp only [splittingMonomial]
    -- Induction over Finset.univ on ∏ j ∈ s, (β j) ^ (ν j).1 * y ∈ W
    suffices hFinset : ∀ (s : Finset (Fin d)),
        (∏ j ∈ s, ((f.leadingCoeff : E) * (eRoot j).1) ^ (ν j).1) * y ∈ W from hFinset Finset.univ
    intro s
    refine Finset.induction_on s (by simpa using hy) ?_
    intro j s hjs ih
    rw [Finset.prod_insert hjs, mul_assoc]
    -- Induction on exponent m : ℕ
    suffices hPow : ∀ (m : ℕ) (w : E), w ∈ W →
        ((f.leadingCoeff : E) * (eRoot j).1) ^ m * w ∈ W from hPow (ν j).1 _ ih
    intro m
    induction m with
    | zero => intro w hw; simpa using hw
    | succ m ihm =>
      intro w hw
      rw [pow_succ', mul_assoc]
      exact hMulMem j _ (ihm w hw)
  let A : Subalgebra ℚ E :=
    { W with
      one_mem' := h1_mem
      mul_mem' := fun {a b} ha hb => hMulClosed a ha b hb
      algebraMap_mem' := fun q => by
        have hq : algebraMap ℚ E q = q • (1 : E) := by rw [Algebra.smul_def, mul_one]
        rw [hq]
        exact W.smul_mem q h1_mem }
  have hRootsInA : fQ.rootSet E ⊆ (A : Set E) := by
    intro r hr
    let j₀ : Fin d := eRoot.symm ⟨r, hr⟩
    have hj₀ : (eRoot j₀).1 = r := congrArg Subtype.val (eRoot.apply_symm_apply ⟨r, hr⟩)
    rw [← hj₀, ← mul_one (eRoot j₀).1]
    exact hMulRoot j₀ 1 h1_mem
  have hAdjoinLe : Algebra.adjoin ℚ (fQ.rootSet E) ≤ A := Algebra.adjoin_le hRootsInA
  rw [Polynomial.SplittingField.adjoin_rootSet fQ] at hAdjoinLe
  have hTop : A = ⊤ := top_unique hAdjoinLe
  exact congrArg Subalgebra.toSubmodule hTop

/-- `[fQ.SplittingField : ℚ] ≤ d ^ d` for irreducible `f ∈ ℤ[X]` of degree `d ≥ 2`. -/
theorem splittingField_finrank_le_pow_self {d : ℕ} (hd : 2 ≤ d) {f : ℤ[X]} (hdf : f.natDegree = d)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) :
    Module.finrank ℚ (f.map (Int.castRingHom ℚ)).SplittingField ≤ d ^ d := by
  have hSpan := span_splittingMonomial_eq_top hd hdf hf
  calc
    Module.finrank ℚ (f.map (Int.castRingHom ℚ)).SplittingField
      ≤ Fintype.card (Fin d → Fin d) := finrank_le_of_span_eq_top hSpan
    _ = d ^ d := by simp

/-- Explicit splitting-field discriminant bound
`Real.log |(NumberField.discr E : ℝ)| ≤ 4 * d ^ (d + 2) * (1 + Real.log (coefficientNorm f))`. -/
theorem splittingField_log_abs_discr_le {d : ℕ} (hd : 2 ≤ d) {f : ℤ[X]} (hdf : f.natDegree = d)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) :
    let E := (f.map (Int.castRingHom ℚ)).SplittingField
    letI : NumberField E := {}
    Real.log |(NumberField.discr E : ℝ)| ≤
      4 * (d : ℝ) ^ (d + 2) * (1 + Real.log (coefficientNorm f)) := by
  let E := (f.map (Int.castRingHom ℚ)).SplittingField
  have : NumberField E := {}
  have hd' : 2 ≤ f.natDegree := hdf ▸ hd
  have hH_ge2 : 2 ≤ coefficientNorm f := two_le_coefficientNorm hd' hf
  have hH_pos : 0 < coefficientNorm f := by linarith
  have hLogH_nn : 0 ≤ Real.log (coefficientNorm f) := Real.log_nonneg (by linarith)
  -- Extract a ℚ-basis of E from Set.range (splittingMonomial hdf hf)
  have hSpan := span_splittingMonomial_eq_top hd hdf hf
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent ℚ (Set.range (splittingMonomial hdf hf))
  rw [hSpan] at hs_span
  have : Finite s := Set.Finite.to_subtype ((Set.finite_range _).subset hs_sub)
  cases nonempty_fintype s
  let b : Module.Basis s ℚ E := Module.Basis.mk hs_li (by rw [Subtype.range_coe, hs_span])
  have hb_mem : ∀ i : s, (b i : E) ∈ Set.range (splittingMonomial hdf hf) := fun i => by
    simpa [b] using hs_sub i.2
  have hb_int : ∀ i : s, IsIntegral ℤ (b i) := by
    intro i
    rcases hb_mem i with ⟨ν, hν⟩
    rw [← hν]
    exact splittingMonomial_isIntegral hdf hf ν
  -- Compare |NumberField.discr E| ≤ |Algebra.discr ℚ b|
  let b₀ := NumberField.integralBasis E
  let e₀ := b₀.indexEquiv b
  let b₀' : Module.Basis s ℚ E := b₀.reindex e₀
  have hDiscrB0' : Algebra.discr ℚ b₀' = (NumberField.discr E : ℚ) := by
    rw [Module.Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr E]
  have hDiscrRel : Algebra.discr ℚ b = (b₀'.toMatrix b).det ^ 2 * (NumberField.discr E : ℚ) := by
    conv_lhs => rw [← b₀'.toMatrix_map_vecMul b]
    rw [Algebra.discr_of_matrix_vecMul, hDiscrB0']
  have hMatInt : ∀ i j : s, IsIntegral ℤ ((b₀'.toMatrix b) i j) := by
    intro i j
    rw [Module.Basis.toMatrix_apply, Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply]
    let xO : 𝓞 E := ⟨b j, hb_int j⟩
    have hxO : (algebraMap (𝓞 E) E xO) = b j := rfl
    rw [← hxO, NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  have hDetInt : IsIntegral ℤ ((b₀'.toMatrix b).det) := IsIntegral.det fun i j => hMatInt i j
  obtain ⟨rZ, hrZ⟩ := IsIntegrallyClosed.isIntegral_iff.mp hDetInt
  have hDiscrB_ne : Algebra.discr ℚ b ≠ 0 := Algebra.discr_not_zero_of_basis ℚ b
  have hrZ_ne : rZ ≠ 0 := by
    intro h0
    apply hDiscrB_ne
    rw [hDiscrRel, ← hrZ, h0, map_zero, zero_pow (by norm_num), zero_mul]
  have hrZ_sq_ge1 : (1 : ℝ) ≤ (rZ : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ rZ ^ 2 := by
      have hpos : 0 < rZ ^ 2 := sq_pos_of_ne_zero hrZ_ne
      omega
    exact_mod_cast h1
  have hAbsDiscrLe : |(NumberField.discr E : ℝ)| ≤ |((Algebra.discr ℚ b : ℚ) : ℝ)| := by
    have hCast : ((Algebra.discr ℚ b : ℚ) : ℝ) = (rZ : ℝ) ^ 2 * (NumberField.discr E : ℝ) := by
      rw [hDiscrRel, ← hrZ]
      push_cast
      rfl
    rw [hCast, abs_mul, abs_of_nonneg (sq_nonneg (rZ : ℝ))]
    exact le_mul_of_one_le_left (abs_nonneg _) hrZ_sq_ge1
  -- Bound |Algebra.discr ℚ b| via embeddingsMatrixReindex into ℂ
  set D : ℕ := Module.finrank ℚ E
  have hD_pos : 1 ≤ D := Module.finrank_pos (R := ℚ) (M := E)
  have hD_le : D ≤ d ^ d := splittingField_finrank_le_pow_self hd hdf hf
  have hCardS : Fintype.card s = D := (Module.finrank_eq_card_basis b).symm
  let eEmb : s ≃ (E →ₐ[ℚ] ℂ) :=
    Fintype.equivOfCardEq (hCardS.trans (AlgHom.card ℚ E ℂ).symm)
  have hDetC : (algebraMap ℚ ℂ) (Algebra.discr ℚ b) =
      (Algebra.embeddingsMatrixReindex ℚ ℂ b eEmb).det ^ 2 :=
    Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b eEmb
  set B : ℝ := (coefficientNorm f) ^ (2 * d ^ 2)
  have hB_ge1 : 1 ≤ B := one_le_pow₀ (by linarith)
  let M : Matrix s s ℂ := Algebra.embeddingsMatrixReindex ℚ ℂ b eEmb
  have hEntryLe : ∀ i j : s, ‖M i j‖ ≤ B := by
    intro i j
    dsimp only [M, Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.coe_refl, id_eq, Equiv.symm_symm, Algebra.embeddingsMatrix_apply]
    rcases hb_mem i with ⟨ν, hν⟩
    change ‖((eEmb j).toRingHom) (b i)‖ ≤ B
    rw [← hν]
    exact splittingMonomial_norm_embedding_le hd hdf hf ν (eEmb j).toRingHom
  have hDetNormLe : ‖M.det‖ ≤ ((D : ℝ) * B) ^ D := by
    rw [Matrix.det_apply]
    calc
      ‖∑ σ : Equiv.Perm s, Equiv.Perm.sign σ • ∏ i : s, M (σ i) i‖
        ≤ ∑ σ : Equiv.Perm s, ‖Equiv.Perm.sign σ • ∏ i : s, M (σ i) i‖ := norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm s, B ^ D := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hSign : ‖Equiv.Perm.sign σ • ∏ i : s, M (σ i) i‖ = ‖∏ i : s, M (σ i) i‖ := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
            · simp [h1]
            · simp [hm1]
          rw [hSign, norm_prod]
          calc
            (∏ i : s, ‖M (σ i) i‖) ≤ ∏ _i : s, B := by
              gcongr with i
              exact hEntryLe (σ i) i
            _ = B ^ D := by rw [Finset.prod_const, Finset.card_univ, hCardS]
      _ = (Nat.factorial D : ℝ) * B ^ D := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, hCardS, nsmul_eq_mul]
      _ ≤ (D : ℝ) ^ D * B ^ D := by
          gcongr
          exact_mod_cast Nat.factorial_le_pow D
      _ = ((D : ℝ) * B) ^ D := (mul_pow _ _ _).symm
  have hDiscrNormLe : |((Algebra.discr ℚ b : ℚ) : ℝ)| ≤ ((D : ℝ) * B) ^ (2 * D) := by
    have hNormEq : |((Algebra.discr ℚ b : ℚ) : ℝ)| = ‖(algebraMap ℚ ℂ) (Algebra.discr ℚ b)‖ := by
      rw [eq_ratCast, Complex.norm_ratCast]
    rw [hNormEq, hDetC, norm_pow]
    calc
      ‖M.det‖ ^ 2 ≤ (((D : ℝ) * B) ^ D) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hDetNormLe 2
      _ = ((D : ℝ) * B) ^ (2 * D) := by rw [← pow_mul, mul_comm D 2]
  have hDiscrPos : 0 < |(NumberField.discr E : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero E))
  have hDB_pos : 0 < (D : ℝ) * B := mul_pos (by exact_mod_cast hD_pos) (by linarith)
  have hLogLe1 :
      Real.log |(NumberField.discr E : ℝ)| ≤ (2 * D : ℕ) * (Real.log (D : ℝ) + Real.log B) := by
    calc
      Real.log |(NumberField.discr E : ℝ)|
        ≤ Real.log (((D : ℝ) * B) ^ (2 * D)) :=
          Real.log_le_log hDiscrPos (hAbsDiscrLe.trans hDiscrNormLe)
      _ = (2 * D : ℕ) * (Real.log (D : ℝ) + Real.log B) := by
          rw [Real.log_pow, Real.log_mul (by exact_mod_cast (by omega : D ≠ 0)) (by linarith)]
  have hLogD_le : Real.log (D : ℝ) ≤ (d : ℝ) ^ 2 := by
    have hd_pos_R : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hLog_d : Real.log (d : ℝ) ≤ (d : ℝ) :=
      (Real.log_le_sub_one_of_pos hd_pos_R).trans (by linarith)
    calc
      Real.log (D : ℝ) ≤ Real.log ((d ^ d : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hD_pos) (by exact_mod_cast hD_le)
      _ = (d : ℝ) * Real.log (d : ℝ) := by push_cast; rw [Real.log_pow]
      _ ≤ (d : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hLog_d hd_pos_R.le
      _ = (d : ℝ) ^ 2 := (sq _).symm
  have hLogB_eq : Real.log B = 2 * (d : ℝ) ^ 2 * Real.log (coefficientNorm f) := by
    dsimp only [B]
    rw [Real.log_pow]
    push_cast
    ring
  have hDR_le : (D : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast hD_le
  calc
    Real.log |(NumberField.discr E : ℝ)|
      ≤ (2 * (D : ℝ)) * ((d : ℝ) ^ 2 + 2 * (d : ℝ) ^ 2 * Real.log (coefficientNorm f)) := by
        calc
          Real.log |(NumberField.discr E : ℝ)|
            ≤ (2 * D : ℕ) * (Real.log (D : ℝ) + Real.log B) := hLogLe1
          _ ≤ (2 * (D : ℝ)) * ((d : ℝ) ^ 2 + 2 * (d : ℝ) ^ 2 * Real.log (coefficientNorm f)) := by
              push_cast
              gcongr
              exact hLogB_eq.le
    _ ≤ (2 * (d : ℝ) ^ d) * (2 * (d : ℝ) ^ 2 * (1 + Real.log (coefficientNorm f))) := by
        refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
        have hd2_nn : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg _
        nlinarith
    _ = 4 * (d : ℝ) ^ (d + 2) * (1 + Real.log (coefficientNorm f)) := by
        rw [pow_add]
        ring

end SplittingFieldEstimates

/-! ## Section 5: Unconditional Deduction `EffectiveSubspaceStatement → EffectiveRidoutStatement` -/

/-- Elementary `p`-adic product lower bound over any finite set of primes `S`:
for every `m : ℤ` (`m ≠ 0`), `(|(m : ℝ)|)⁻¹ ≤ ∏ l ∈ S, |m|_l`. -/
theorem inv_abs_le_prod_padicNorm {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime)
    {m : ℤ} (hm : m ≠ 0) :
    (|(m : ℝ)|)⁻¹ ≤ ∏ l ∈ S, ((padicNorm l (m : ℚ) : ℚ) : ℝ) := by
  set n : ℕ := m.natAbs
  have hn_ne : n ≠ 0 := Int.natAbs_ne_zero.mpr hm
  have hEach : ∀ l ∈ S, ((padicNorm l (m : ℚ) : ℚ) : ℝ) = ((l : ℝ) ^ (n.factorization l))⁻¹ := by
    intro l hl
    have : Fact l.Prime := ⟨hS l hl⟩
    have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
    rw [padicNorm.eq_zpow_of_nonzero hmQ, padicValRat.of_int, padicValInt,
      ← Nat.factorization_def n (hS l hl), zpow_neg, zpow_natCast]
    push_cast
    rfl
  rw [Finset.prod_congr rfl hEach, Finset.prod_inv_distrib]
  have hProdNatLe : (∏ l ∈ S, l ^ (n.factorization l)) ≤ n := by
    let U : Finset ℕ := S ∪ n.primeFactors
    have hSubU : S ⊆ U := Finset.subset_union_left
    have hSubPF : n.primeFactors ⊆ U := Finset.subset_union_right
    have hU_eq : (∏ l ∈ U, l ^ (n.factorization l)) = n := by
      have h1 : (∏ l ∈ U, l ^ (n.factorization l)) =
          ∏ l ∈ n.primeFactors, l ^ (n.factorization l) := by
        symm
        refine Finset.prod_subset hSubPF fun l _ hlNot => ?_
        have h0 : n.factorization l = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        rw [h0, pow_zero]
      rw [h1]
      exact (Nat.prod_factorization_eq_prod_primeFactors (fun p k => p ^ k)).symm.trans
        (Nat.prod_factorization_pow_eq_self hn_ne)
    refine (Finset.prod_le_prod_of_subset_of_one_le hSubU fun l _ _ => ?_).trans_eq hU_eq
    by_cases h0 : n.factorization l = 0
    · simp [h0]
    · have hsupp : l ∈ n.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h0
      exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hsupp).pos
  have hCastLe : (∏ l ∈ S, (l : ℝ) ^ (n.factorization l)) ≤ |(m : ℝ)| := by
    have hn_abs : (n : ℝ) = |(m : ℝ)| := by
      dsimp only [n]
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← hn_abs]
    exact_mod_cast hProdNatLe
  have hProdPos : 0 < ∏ l ∈ S, (l : ℝ) ^ (n.factorization l) :=
    Finset.prod_pos fun l hl => pow_pos (Nat.cast_pos.mpr (hS l hl).pos) _
  exact inv_anti₀ hProdPos hCastLe

/-- Single-exponential-in-`t` Ridout threshold induced by `EffectiveSubspace.singleBound`
over the splitting field (`r = 2`, `R = d + 2`, `[E : ℚ] ≤ d ^ d`, `n = 2 * t + 1`). -/
def subspaceRidoutBound (d t : ℕ) : ℕ :=
  singleBound 2 (d + 2) (d ^ d) (2 * t + 1) * (4 * d ^ (d + 2) + 12 * (t + 1) + 16)

theorem singleBound_mono_degree {r R d₁ d₂ n : ℕ} (hd : d₁ ≤ d₂) :
    singleBound r R d₁ n ≤ singleBound r R d₂ n := by
  dsimp only [singleBound]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  refine Nat.mul_le_mul_left _ ?_
  refine Nat.mul_le_mul ?_ ?_
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 7)
  · refine Nat.pow_le_pow_left ?_ 7
    exact Nat.add_le_add_right
      (Nat.log_mono_right (Nat.mul_le_mul_right _ (by omega))) 1

theorem one_hundred_forty_four_lt_singleBound (d D n : ℕ) :
    (144 : ℝ) < (singleBound 2 (d + 2) D n : ℝ) := by
  have hExpGe : 16 ≤ (16 * (2 + (d + 2) + 1)) ^ (3 * 2 + 70) *
      ((D + 1) ^ 7 * (n + 1) ^ 6 * (Nat.log 2 ((D + 1) * (n + 1)) + 1) ^ 7) := by
    have h1 : 16 ≤ (16 * (2 + (d + 2) + 1)) ^ (3 * 2 + 70) := by
      calc
        16 ≤ 16 * (2 + (d + 2) + 1) := Nat.le_mul_of_pos_right 16 (by omega)
        _ ≤ (16 * (2 + (d + 2) + 1)) ^ (3 * 2 + 70) := Nat.le_self_pow (by omega) _
    have h2 : 0 < (D + 1) ^ 7 * (n + 1) ^ 6 * (Nat.log 2 ((D + 1) * (n + 1)) + 1) ^ 7 := by
      positivity
    exact h1.trans (Nat.le_mul_of_pos_right _ h2)
  have hNat : 144 < singleBound 2 (d + 2) D n := by
    dsimp only [singleBound]
    calc
      144 < 2 ^ 16 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hExpGe
  exact_mod_cast hNat

/-- **Tightened Single-Exponential-in-`t` Deduction from `EffectiveSubspaceStatement`**:
`EffectiveSubspaceStatement` unconditionally implies `RidoutWith subspaceRidoutBound`. -/
theorem effectiveSubspace_implies_ridoutWith_subspaceBound
    (hSub : EffectiveSubspaceStatement) :
    RidoutWith subspaceRidoutBound := by
  intro d t hd f hdf hf α hα S hS x y hx hy hcop hThresh
  have hd' : 2 ≤ f.natDegree := hdf ▸ hd
  have hH_ge2 : 2 ≤ coefficientNorm f := two_le_coefficientNorm hd' hf
  have hLogH_nn : 0 ≤ Real.log (coefficientNorm f) := Real.log_nonneg (by linarith)
  have hLogS_nn : 0 ≤ logSum S :=
    Finset.sum_nonneg fun l hl => Real.log_nonneg (by exact_mod_cast (hS l hl).one_lt.le)
  have hBaseGe1 : 1 ≤ 1 + Real.log (coefficientNorm f) + logSum S := by linarith
  have hyR_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hyR_ge1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  -- Note subspaceRidoutBound d t ≥ 12 * (t + 1)
  have hC_ge12 : (12 * ((t : ℝ) + 1)) ≤ (subspaceRidoutBound d t : ℝ) := by
    have hSB : 1 ≤ singleBound 2 (d + 2) (d ^ d) (2 * t + 1) :=
      Nat.one_le_pow _ _ (by norm_num)
    have hNat : 12 * (t + 1) ≤ subspaceRidoutBound d t := by
      dsimp only [subspaceRidoutBound]
      calc
        12 * (t + 1) ≤ 1 * (4 * d ^ (d + 2) + 12 * (t + 1) + 16) := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ hSB
    exact_mod_cast hNat
  have hLogY_ge12 : 12 * ((t : ℝ) + 1) * (1 + Real.log (coefficientNorm f) + logSum S) ≤
      Real.log (y : ℝ) :=
    (mul_le_mul_of_nonneg_right hC_ge12 (by linarith)).trans hThresh
  -- Case split: far numerator |x| ≥ 2 * (|α| + 1) * y vs near numerator |x| < 2 * (|α| + 1) * y
  by_cases hFar : 2 * (|α| + 1) * (y : ℝ) ≤ |(x : ℝ)|
  · -- Far numerator: elementary Archimedean + p-adic lower bound without invoking Subspace
    have hx_abs_pos : 0 < |(x : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hx)
    have hArchGe : |(x : ℝ)| / (2 * (y : ℝ)) ≤ |α - (x : ℝ) / (y : ℝ)| := by
      have hTri : |(x : ℝ) / (y : ℝ)| - |α| ≤ |(x : ℝ) / (y : ℝ) - α| :=
        abs_sub_abs_le_abs_sub _ _
      rw [abs_div, abs_of_pos hyR_pos, abs_sub_comm] at hTri
      have hDivGe : |α| + 1 ≤ |(x : ℝ)| / (2 * (y : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hHalf : |(x : ℝ)| / (y : ℝ) = 2 * (|(x : ℝ)| / (2 * (y : ℝ))) := by ring
      linarith
    have hPadicSplit :
        (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) =
          (∏ l ∈ S, ((padicNorm l (x : ℚ) : ℚ) : ℝ)) *
            (∏ l ∈ S, ((padicNorm l (y : ℚ) : ℚ) : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun _ _ => by push_cast; rfl
    have hPadicGe :
        (|(x : ℝ)|)⁻¹ * ((y : ℝ))⁻¹ ≤
          ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) := by
      rw [hPadicSplit]
      have hy_abs : |(y : ℝ)| = (y : ℝ) := abs_of_pos hyR_pos
      have hxInv := inv_abs_le_prod_padicNorm hS hx
      have hyInv := inv_abs_le_prod_padicNorm hS hy.ne'
      rw [hy_abs] at hyInv
      exact mul_le_mul hxInv hyInv (inv_nonneg.mpr hyR_pos.le)
        (Finset.prod_nonneg fun l _ => by exact_mod_cast padicNorm.nonneg (x : ℚ))
    have hProdGe :
        (1 / 2 : ℝ) * (y : ℝ) ^ (-(2 : ℝ)) ≤
          |α - (x : ℝ) / (y : ℝ)| *
            ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) := by
      have hEq : (|(x : ℝ)| / (2 * (y : ℝ))) * ((|(x : ℝ)|)⁻¹ * ((y : ℝ))⁻¹) =
          (1 / 2 : ℝ) * (y : ℝ) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg hyR_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hx_abs_pos.ne', hyR_pos.ne']
      rw [← hEq]
      exact mul_le_mul hArchGe hPadicGe (by positivity) (abs_nonneg _)
    -- Show (y : ℝ) ^ (-2 - 1 / (t + 1)) < (1 / 2) * (y : ℝ) ^ (-2)
    have hLog2_lt : ((t : ℝ) + 1) * Real.log 2 < Real.log (y : ℝ) := by
      have hLog2_le1 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have h1 : ((t : ℝ) + 1) * Real.log 2 ≤ ((t : ℝ) + 1) * 1 :=
        mul_le_mul_of_nonneg_left hLog2_le1 (by positivity)
      have h2 : ((t : ℝ) + 1) * 1 <
          12 * ((t : ℝ) + 1) * (1 + Real.log (coefficientNorm f) + logSum S) := by
        nlinarith
      linarith
    have hHalfGt : (y : ℝ) ^ (-(1 / ((t : ℝ) + 1))) < (1 / 2 : ℝ) := by
      have ht_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hDivLt : Real.log 2 < Real.log (y : ℝ) / ((t : ℝ) + 1) :=
        (lt_div_iff₀ ht_pos).mpr (by linarith)
      have hNegLt : -(Real.log (y : ℝ) / ((t : ℝ) + 1)) < -Real.log 2 := neg_lt_neg hDivLt
      have hExp := Real.exp_lt_exp.mpr hNegLt
      have hExp2 : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
      rw [hExp2] at hExp
      have hRpowEq : (y : ℝ) ^ (-(1 / ((t : ℝ) + 1))) =
          Real.exp (-(Real.log (y : ℝ) / ((t : ℝ) + 1))) := by
        rw [Real.rpow_def_of_pos hyR_pos]
        congr 1
        ring
      rwa [hRpowEq]
    have hSplitPow : (y : ℝ) ^ (-2 - 1 / ((t : ℝ) + 1)) =
        (y : ℝ) ^ (-(1 / ((t : ℝ) + 1))) * (y : ℝ) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hyR_pos]
      congr 1
      ring
    rw [hSplitPow]
    exact (mul_lt_mul_of_pos_right hHalfGt (Real.rpow_pos_of_pos hyR_pos _)).trans_le hProdGe
  · -- Near numerator: |(x : ℝ)| < 2 * (|α| + 1) * y ≤ 4 * H * y; apply EffectiveSubspaceStatement!
    have hNear : |(x : ℝ)| < 2 * (|α| + 1) * (y : ℝ) := lt_of_not_ge hFar
    have hα_le_H : |α| ≤ coefficientNorm f := abs_root_le_coefficientNorm hd' hf hα
    have hMaxLe : max |(x : ℝ)| (y : ℝ) ≤ 4 * coefficientNorm f * (y : ℝ) := by
      refine max_le ?_ (by nlinarith)
      nlinarith
    by_contra hNotGt
    have hFail :
        |α - (x : ℝ) / (y : ℝ)| *
            ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) ≤
          (y : ℝ) ^ (-2 - 1 / ((t : ℝ) + 1)) :=
      le_of_not_gt hNotGt
    -- Construct the splitting field E = fQ.SplittingField and Subspace setup
    let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
    let E := fQ.SplittingField
    have : NumberField E := {}
    let eRoot := splittingFieldRootEquiv hdf hf
    let rE : Fin d → E := fun j => (eRoot j).1
    let L : Fin (d + 2) → Fin 2 → E := ridoutForms rE
    let T_S : Finset (FinitePlace E) := primesAboveFinset E S
    -- Frame at finite places: fF v = ![0, 1] -> L 0 = ![1, 0], L 1 = ![0, 1]
    let fF : FinitePlace E → Fin 2 → Fin (d + 2) := fun _ => ![⟨0, by omega⟩, ⟨1, by omega⟩]
    -- Frame at infinite places: fI w = ![1, j_w + 2] where w.embedding (rE j_w) = (α : ℂ)
    let jOf : InfinitePlace E → Fin d := fun w =>
      Classical.choose (exists_root_image_eq_real_root hdf hf hα w)
    have hjOf_spec : ∀ w : InfinitePlace E, w.embedding (rE (jOf w)) = (α : ℂ) := fun w =>
      Classical.choose_spec (exists_root_image_eq_real_root hdf hf hα w)
    let fI : InfinitePlace E → Fin 2 → Fin (d + 2) := fun w =>
      ![⟨1, by omega⟩, ⟨(jOf w).1 + 2, by omega⟩]
    -- Verify Frames L T_S fI fF
    have hFrames : Frames L T_S fI fF := by
      refine ⟨fun w => ?_, fun v _ => ?_⟩
      · rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hsum : g 0 • L (fI w 0) + g 1 • L (fI w 1) = 0 := by
          simpa [Fin.sum_univ_two] using hg
        have hL0 : L (fI w 0) = ![0, 1] := by
          dsimp only [L, fI, ridoutForms, Matrix.cons_val_zero]
          simp
        have hL1 : L (fI w 1) = ![1, -rE (jOf w)] := by
          dsimp only [L, fI, ridoutForms, Matrix.cons_val_one, Matrix.head_cons]
          have hne1 : (jOf w).1 + 2 ≠ 1 := by omega
          simp [hne1]
        rw [hL0, hL1] at hsum
        have hc1 : g 1 = 0 := by simpa using congrFun hsum 0
        have hc0 : g 0 = 0 := by
          have hAt1 := congrFun hsum 1
          simp [hc1] at hAt1
          exact hAt1
        fin_cases i
        · exact hc0
        · exact hc1
      · rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hsum : g 0 • L (fF v 0) + g 1 • L (fF v 1) = 0 := by
          simpa [Fin.sum_univ_two] using hg
        have hL0 : L (fF v 0) = ![1, 0] := by
          dsimp only [L, fF, ridoutForms, Matrix.cons_val_zero]; simp
        have hL1 : L (fF v 1) = ![0, 1] := by
          dsimp only [L, fF, ridoutForms, Matrix.cons_val_one, Matrix.head_cons]; simp
        rw [hL0, hL1] at hsum
        fin_cases i
        · simpa using congrFun hsum 0
        · simpa using congrFun hsum 1
    let xE : Fin 2 → E := ![(x : E), (y : E)]
    have hxE_ne : xE ≠ 0 := fun h0 =>
      (Int.cast_ne_zero.mpr hy.ne' : (y : E) ≠ 0) (by simpa [xE] using congrFun h0 1)
    set D : ℕ := Module.finrank ℚ E
    have hD_pos : 1 ≤ D := Module.finrank_pos (R := ℚ) (M := E)
    have hD_le : D ≤ d ^ d := splittingField_finrank_le_pow_self hd hdf hf
    set M_xy : ℝ := max |(x : ℝ)| (y : ℝ)
    have hM_ge_y : (y : ℝ) ≤ M_xy := le_max_right _ _
    have hM_pos : 0 < M_xy := hyR_pos.trans_le hM_ge_y
    have hHeightX : affineHeight xE = Real.log M_xy := by
      dsimp only [xE, M_xy]
      rw [affineHeight_coprime_intPair (Or.inl hx) hcop, abs_of_pos hyR_pos]
    -- Bound leftHandSide L T_S fI fF xE ≤ (|α - x/y| * ∏_S |x|_l |y|_l) ^ D
    have hInfFactor : ∀ w : InfinitePlace E,
        (∏ i : Fin 2, (w (L (fI w i) ⬝ᵥ xE) / infiniteNorm w xE) ^ w.mult) ≤
          |α - (x : ℝ) / (y : ℝ)| ^ w.mult := by
      intro w
      rw [Fin.prod_univ_two, ← mul_pow]
      refine pow_le_pow_left₀
        (mul_nonneg (div_nonneg (apply_nonneg w _) (infiniteNorm_pos_of_ne_zero w hxE_ne).le)
          (div_nonneg (apply_nonneg w _) (infiniteNorm_pos_of_ne_zero w hxE_ne).le)) ?_ _
      have hNormW : infiniteNorm w xE = M_xy := by
        dsimp only [xE, M_xy]
        rw [infiniteNorm_pair, infinitePlace_intCast, infinitePlace_intCast, abs_of_pos hyR_pos]
      have hL0 : L (fI w 0) = ![0, 1] := by
        dsimp only [L, fI, ridoutForms, Matrix.cons_val_zero]; simp
      have hL1 : L (fI w 1) = ![1, -rE (jOf w)] := by
        dsimp only [L, fI, ridoutForms, Matrix.cons_val_one, Matrix.head_cons]
        have hne1 : (jOf w).1 + 2 ≠ 1 := by omega
        simp [hne1]
      have hDot0 : w (L (fI w 0) ⬝ᵥ xE) = (y : ℝ) := by
        rw [hL0]
        have hd0 : (![0, 1] : Fin 2 → E) ⬝ᵥ xE = (y : E) := by
          simp [xE, dotProduct, Fin.sum_univ_two]
        rw [hd0, infinitePlace_intCast, abs_of_pos hyR_pos]
      have hDot1 : w (L (fI w 1) ⬝ᵥ xE) = (y : ℝ) * |α - (x : ℝ) / (y : ℝ)| := by
        rw [hL1]
        have hd1 : (![1, -rE (jOf w)] : Fin 2 → E) ⬝ᵥ xE = (x : E) - rE (jOf w) * (y : E) := by
          simp [xE, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]; ring
        rw [hd1, ← InfinitePlace.norm_embedding_eq, map_sub, map_mul, map_intCast, map_intCast,
          hjOf_spec w]
        have hCastC : ((x : ℂ) - (α : ℂ) * (y : ℂ)) = (((x : ℝ) - α * (y : ℝ) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hCastC, Complex.norm_real, Real.norm_eq_abs]
        have hEqR : (x : ℝ) - α * (y : ℝ) = -(y : ℝ) * (α - (x : ℝ) / (y : ℝ)) := by
          field_simp [hyR_pos.ne']; ring
        rw [hEqR, abs_mul, abs_neg, abs_of_pos hyR_pos]
      rw [hNormW, hDot0, hDot1]
      have hRatioLe1 : ((y : ℝ) / M_xy) * ((y : ℝ) / M_xy) ≤ 1 := by
        have h1 : (y : ℝ) / M_xy ≤ 1 := (div_le_one hM_pos).mpr hM_ge_y
        have h0 : 0 ≤ (y : ℝ) / M_xy := div_nonneg hyR_pos.le hM_pos.le
        nlinarith
      calc
        ((y : ℝ) / M_xy) * (((y : ℝ) * |α - (x : ℝ) / (y : ℝ)|) / M_xy)
          = (((y : ℝ) / M_xy) * ((y : ℝ) / M_xy)) * |α - (x : ℝ) / (y : ℝ)| := by ring
        _ ≤ 1 * |α - (x : ℝ) / (y : ℝ)| :=
            mul_le_mul_of_nonneg_right hRatioLe1 (abs_nonneg _)
        _ = |α - (x : ℝ) / (y : ℝ)| := one_mul _
    have hInfProdLe :
        (∏ w : InfinitePlace E, ∏ i : Fin 2, (w (L (fI w i) ⬝ᵥ xE) / infiniteNorm w xE) ^ w.mult) ≤
          |α - (x : ℝ) / (y : ℝ)| ^ D := by
      calc
        (∏ w : InfinitePlace E, ∏ i : Fin 2, (w (L (fI w i) ⬝ᵥ xE) / infiniteNorm w xE) ^ w.mult)
          ≤ ∏ w : InfinitePlace E, |α - (x : ℝ) / (y : ℝ)| ^ w.mult :=
            Finset.prod_le_prod₀
              (fun w _ => Finset.prod_nonneg fun i _ =>
                pow_nonneg (div_nonneg (apply_nonneg w _) (infiniteNorm_pos_of_ne_zero w hxE_ne).le) _)
              (fun w _ => hInfFactor w)
        _ = |α - (x : ℝ) / (y : ℝ)| ^ D := by
            rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    have hFinProdEq :
        (∏ v ∈ T_S, ∏ i : Fin 2, v (L (fF v i) ⬝ᵥ xE) / finiteNorm v xE) =
          (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) ^ D := by
      have hEach : ∀ v ∈ T_S,
          (∏ i : Fin 2, v (L (fF v i) ⬝ᵥ xE) / finiteNorm v xE) = v (x : E) * v (y : E) := by
        intro v _
        rw [Fin.prod_univ_two]
        have hNorm1 : finiteNorm v xE = 1 := by
          dsimp only [xE]
          rw [finiteNorm_pair]
          exact finitePlace_max_eq_one_of_isCoprime v hcop
        have hL0 : L (fF v 0) ⬝ᵥ xE = (x : E) := by
          dsimp only [L, fF, ridoutForms, xE]
          simp [dotProduct, Fin.sum_univ_two]
        have hL1 : L (fF v 1) ⬝ᵥ xE = (y : E) := by
          dsimp only [L, fF, ridoutForms, xE]
          simp [dotProduct, Fin.sum_univ_two]
        rw [hNorm1, hL0, hL1, div_one, div_one]
      rw [Finset.prod_congr rfl hEach]
      exact prod_primesAbove_finset hS hx hy.ne'
    have hLhsLe :
        leftHandSide L T_S fI fF xE ≤ ((y : ℝ) ^ (-2 - 1 / ((t : ℝ) + 1))) ^ D := by
      dsimp only [leftHandSide]
      rw [hFinProdEq]
      have hPadicPos : 0 ≤ (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) ^ D :=
        pow_nonneg (Finset.prod_nonneg fun l _ =>
          by exact_mod_cast mul_nonneg (padicNorm.nonneg (x : ℚ)) (padicNorm.nonneg (y : ℚ))) _
      calc
        (∏ w : InfinitePlace E, ∏ i : Fin 2, (w (L (fI w i) ⬝ᵥ xE) / infiniteNorm w xE) ^ w.mult) *
            (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) ^ D
          ≤ |α - (x : ℝ) / (y : ℝ)| ^ D *
              (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) ^ D :=
            mul_le_mul_of_nonneg_right hInfProdLe hPadicPos
        _ = (|α - (x : ℝ) / (y : ℝ)| *
              ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) ^ D :=
            (mul_pow _ _ _).symm
        _ ≤ ((y : ℝ) ^ (-2 - 1 / ((t : ℝ) + 1))) ^ D :=
            pow_le_pow_left₀
              (mul_nonneg (abs_nonneg _)
                (Finset.prod_nonneg fun l _ =>
                  by exact_mod_cast mul_nonneg (padicNorm.nonneg (x : ℚ)) (padicNorm.nonneg (y : ℚ))))
              hFail D
    -- Show ((y : ℝ) ^ (-2 - 1 / (t + 1))) ^ D ≤ Real.exp (-(2 + 1 / ((2*t+1) + 1)) * D * log M_xy)
    have hSubExp :
        leftHandSide L T_S fI fF xE ≤
          Real.exp (-((2 : ℝ) + 1 / (((2 * t + 1 : ℕ) : ℝ) + 1)) * (D : ℝ) * affineHeight xE) := by
      rw [hHeightX]
      have hLog4H : Real.log (4 * coefficientNorm f) ≤
          2 * (1 + Real.log (coefficientNorm f) + logSum S) := by
        have hLog4 : Real.log 4 ≤ 2 := by
          have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [h4, Real.log_pow]
          have hLog2 : Real.log 2 ≤ 1 := by
            have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          push_cast
          linarith
        rw [Real.log_mul (by norm_num) (by linarith)]
        linarith
      have h6Log4H : 6 * ((t : ℝ) + 1) * Real.log (4 * coefficientNorm f) ≤ Real.log (y : ℝ) := by
        calc
          6 * ((t : ℝ) + 1) * Real.log (4 * coefficientNorm f)
            ≤ 6 * ((t : ℝ) + 1) * (2 * (1 + Real.log (coefficientNorm f) + logSum S)) :=
              mul_le_mul_of_nonneg_left hLog4H (by positivity)
          _ = 12 * ((t : ℝ) + 1) * (1 + Real.log (coefficientNorm f) + logSum S) := by ring
          _ ≤ Real.log (y : ℝ) := hLogY_ge12
      set η : ℝ := 1 / (2 * ((t : ℝ) + 1))
      have hη_pos : 0 < η := by dsimp only [η]; positivity
      have hη_le : η ≤ 1 / 2 := by
        dsimp only [η]
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hLogM_le : ((2 : ℝ) + η) * Real.log M_xy ≤ ((2 : ℝ) + 2 * η) * Real.log (y : ℝ) := by
        have hLogMax : Real.log M_xy ≤ Real.log (4 * coefficientNorm f) + Real.log (y : ℝ) := by
          calc
            Real.log M_xy ≤ Real.log (4 * coefficientNorm f * (y : ℝ)) :=
              Real.log_le_log hM_pos hMaxLe
            _ = Real.log (4 * coefficientNorm f) + Real.log (y : ℝ) :=
              Real.log_mul (by linarith) hyR_pos.ne'
        have h2η_le3 : (2 : ℝ) + η ≤ 3 := by linarith
        have hLog4H_nn : 0 ≤ Real.log (4 * coefficientNorm f) :=
          Real.log_nonneg (by linarith)
        have hTerm : ((2 : ℝ) + η) * Real.log (4 * coefficientNorm f) ≤ η * Real.log (y : ℝ) := by
          have h1 : ((2 : ℝ) + η) * Real.log (4 * coefficientNorm f) ≤
              3 * Real.log (4 * coefficientNorm f) :=
            mul_le_mul_of_nonneg_right h2η_le3 hLog4H_nn
          have h2 : 3 * Real.log (4 * coefficientNorm f) ≤ η * Real.log (y : ℝ) := by
            dsimp only [η]
            rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
            linarith
          exact h1.trans h2
        calc
          ((2 : ℝ) + η) * Real.log M_xy
            ≤ ((2 : ℝ) + η) * (Real.log (4 * coefficientNorm f) + Real.log (y : ℝ)) :=
              mul_le_mul_of_nonneg_left hLogMax (by linarith)
          _ = ((2 : ℝ) + η) * Real.log (4 * coefficientNorm f) + ((2 : ℝ) + η) * Real.log (y : ℝ) :=
              mul_add _ _ _
          _ ≤ η * Real.log (y : ℝ) + ((2 : ℝ) + η) * Real.log (y : ℝ) := by
              linarith [hTerm]
          _ = ((2 : ℝ) + 2 * η) * Real.log (y : ℝ) := by ring
      have hRhsEq1 : ((y : ℝ) ^ (-2 - 1 / ((t : ℝ) + 1))) ^ D =
          Real.exp (-((2 : ℝ) + 2 * η) * (D : ℝ) * Real.log (y : ℝ)) := by
        rw [Real.rpow_def_of_pos hyR_pos, ← Real.exp_nat_mul]
        congr 1
        dsimp only [η]
        have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
        field_simp [ht1]
        ring
      have hRhsEq2 :
          Real.exp (-((2 : ℝ) + 1 / (((2 * t + 1 : ℕ) : ℝ) + 1)) * (D : ℝ) * Real.log M_xy) =
            Real.exp (-((2 : ℝ) + η) * (D : ℝ) * Real.log M_xy) := by
        congr 1
        dsimp only [η]
        push_cast
        have hEqDen : 2 * (t : ℝ) + 1 + 1 = 2 * ((t : ℝ) + 1) := by ring
        rw [hEqDen]
      rw [hRhsEq2]
      refine hLhsLe.trans ?_
      rw [hRhsEq1]
      refine Real.exp_le_exp.mpr ?_
      have hD_nn : (0 : ℝ) ≤ (D : ℝ) := by positivity
      have hMulD := mul_le_mul_of_nonneg_right hLogM_le hD_nn
      linarith
    -- Verify height threshold hlt
    have hListLe : listHeight L ≤ 2 * Real.log (coefficientNorm f) :=
      listHeight_ridoutForms_le hd hdf hf
    have hDiscrLe : Real.log |(NumberField.discr E : ℝ)| ≤
        4 * (d : ℝ) ^ (d + 2) * (1 + Real.log (coefficientNorm f)) :=
      splittingField_log_abs_discr_le hd hdf hf
    have hPrimeSumLe :
        (∑ v ∈ T_S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          (d ^ d : ℝ) * logSum S := by
      calc
        (∑ v ∈ T_S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
          ≤ (D : ℝ) * logSum S := sum_log_absNorm_primesAbove_finset hS
        _ ≤ (d ^ d : ℝ) * logSum S :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hD_le) hLogS_nn
    have hParenLe :
        1 + listHeight L + Real.log |(NumberField.discr E : ℝ)| +
            (∑ v ∈ T_S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) <
          ((4 * d ^ (d + 2) + 12 * (t + 1) + 16 : ℕ) : ℝ) *
            (1 + Real.log (coefficientNorm f) + logSum S) := by
      have hd_pow_le : (d : ℝ) ^ d ≤ 4 * (d : ℝ) ^ (d + 2) := by
        have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hd2_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
        rw [pow_add]
        have hd_d_nn : (0 : ℝ) ≤ (d : ℝ) ^ d := pow_nonneg (by positivity) d
        nlinarith
      push_cast
      nlinarith
    have hSB_mono : (singleBound 2 (d + 2) D (2 * t + 1) : ℝ) ≤
        (singleBound 2 (d + 2) (d ^ d) (2 * t + 1) : ℝ) := by
      exact_mod_cast singleBound_mono_degree hD_le
    have hSB_pos : (0 : ℝ) < (singleBound 2 (d + 2) (d ^ d) (2 * t + 1) : ℝ) := by
      exact_mod_cast (Nat.pow_pos (by norm_num : 0 < 2) :
        0 < singleBound 2 (d + 2) (d ^ d) (2 * t + 1))
    have hList_nn : 0 ≤ listHeight L := by
      let k0 : Fin (d + 2) := ⟨0, by omega⟩
      have h0 : formHeight (L k0) = 0 := by
        dsimp only [L, ridoutForms, k0]
        simp only [↓reduceDIte]
        exact formHeight_basis_zero (K := E)
      rw [← h0]
      exact le_ciSup (Finite.bddAbove_range (fun k : Fin (d + 2) => formHeight (L k))) k0
    have hDiscr_nn : 0 ≤ Real.log |(NumberField.discr E : ℝ)| := by
      refine Real.log_nonneg ?_
      have h1 : (1 : ℤ) ≤ |NumberField.discr E| :=
        Int.one_le_abs (NumberField.discr_ne_zero E)
      rw [← Int.cast_abs]
      exact_mod_cast h1
    have hSum_nn : 0 ≤ ∑ v ∈ T_S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      refine Finset.sum_nonneg fun v _ => ?_
      rcases Nat.eq_zero_or_pos (Ideal.absNorm v.maximalIdeal.asIdeal) with h0 | hp
      · simp [h0]
      · have hp1 : 1 ≤ Ideal.absNorm v.maximalIdeal.asIdeal := hp
        exact Real.log_nonneg (by exact_mod_cast hp1)
    have hParenPos : 0 < 1 + listHeight L + Real.log |(NumberField.discr E : ℝ)| +
        (∑ v ∈ T_S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
      linarith only [hList_nn, hDiscr_nn, hSum_nn]
    have hHlt :
        (singleBound 2 (d + 2) D (2 * t + 1) : ℝ) *
            (1 + listHeight L + Real.log |(NumberField.discr E : ℝ)| +
              ∑ v ∈ T_S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) <
          affineHeight xE := by
      calc
        (singleBound 2 (d + 2) D (2 * t + 1) : ℝ) *
            (1 + listHeight L + Real.log |(NumberField.discr E : ℝ)| +
              ∑ v ∈ T_S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
          ≤ (singleBound 2 (d + 2) (d ^ d) (2 * t + 1) : ℝ) *
              (1 + listHeight L + Real.log |(NumberField.discr E : ℝ)| +
                ∑ v ∈ T_S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) :=
            mul_le_mul_of_nonneg_right hSB_mono hParenPos.le
        _ < (singleBound 2 (d + 2) (d ^ d) (2 * t + 1) : ℝ) *
              (((4 * d ^ (d + 2) + 12 * (t + 1) + 16 : ℕ) : ℝ) *
                (1 + Real.log (coefficientNorm f) + logSum S)) :=
            mul_lt_mul_of_pos_left hParenLe hSB_pos
        _ = (subspaceRidoutBound d t : ℝ) * (1 + Real.log (coefficientNorm f) + logSum S) := by
            dsimp only [subspaceRidoutBound]; push_cast; ring
        _ ≤ Real.log (y : ℝ) := hThresh
        _ ≤ Real.log M_xy := Real.log_le_log hyR_pos hM_ge_y
        _ = affineHeight xE := hHeightX.symm
    -- Invoke EffectiveSubspaceStatement!
    obtain ⟨u, hu_ne, hu_orth, hu_height⟩ :=
      hSub 2 (d + 2) (2 * t + 1) E L T_S fI fF (by norm_num) hFrames xE hxE_ne hSubExp hHlt
    -- Orthogonal hyperplane height equals affineHeight xE, contradicting hu_height < hHlt!
    have hu_eq_x : affineHeight u = affineHeight xE := by
      rw [hHeightX]
      exact affineHeight_orthogonal_eq_of_coprime hx hy hcop hu_ne hu_orth
    have h144 : (4 : ℝ) ^ (2 : ℕ) * (((2 : ℕ) : ℝ) + 1) ^ 2 = 144 := by norm_num
    rw [hu_eq_x, h144] at hu_height
    have h144_lt : (144 : ℝ) < (singleBound 2 (d + 2) D (2 * t + 1) : ℝ) :=
      one_hundred_forty_four_lt_singleBound d D (2 * t + 1)
    have hContradict : affineHeight xE < affineHeight xE :=
      calc
        affineHeight xE ≤ 144 * (1 + listHeight L) := hu_height
        _ < (singleBound 2 (d + 2) D (2 * t + 1) : ℝ) * (1 + listHeight L) :=
            mul_lt_mul_of_pos_right h144_lt (by linarith only [hList_nn])
        _ ≤ (singleBound 2 (d + 2) D (2 * t + 1) : ℝ) *
              (1 + listHeight L + Real.log |(NumberField.discr E : ℝ)| +
                ∑ v ∈ T_S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hDiscr_nn, hSum_nn])
              (by linarith only [h144_lt])
        _ < affineHeight xE := hHlt
    exact lt_irrefl _ hContradict

/-- Dominance of Alpöge's height-3 tower `ridoutExplicit d t` over the single-exponential-in-`t`
schedule `subspaceRidoutBound d t` for all `2 ≤ d` and `t : ℕ`. -/
private lemma pow_le_pow_add_two_pow {B A E k : ℕ} (hB : 0 < B) (hk : k ≠ 0) (hAE : A ≤ E) :
    B ^ A ≤ (B ^ E + 2) ^ k :=
  ((Nat.pow_le_pow_right hB hAE).trans (Nat.le_add_right (B ^ E) 2)).trans
    (Nat.le_self_pow hk (B ^ E + 2))

theorem subspaceRidoutBound_le_ridoutExplicit {d : ℕ} (hd : 2 ≤ d) (t : ℕ) :
    subspaceRidoutBound d t ≤ ridoutExplicit d t := by
  unfold subspaceRidoutBound singleBound ridoutExplicit
  have hB_ge4 : 4 ≤ d + t + 2 := by omega
  -- 1. Bound (16 * (2 + (d + 2) + 1)) ^ (3 * 2 + 70) ≤ (d + t + 2) ^ 380
  have h16 : 16 * (2 + (d + 2) + 1) ≤ (d + t + 2) ^ 5 := by
    have h1 : 2 + (d + 2) + 1 ≤ 2 * (d + t + 2) := by omega
    have h2 : 32 ≤ (d + t + 2) ^ 4 :=
      calc
        32 ≤ 4 ^ 4 := by decide
        _ ≤ (d + t + 2) ^ 4 := Nat.pow_le_pow_left hB_ge4 4
    calc
      16 * (2 + (d + 2) + 1) ≤ 16 * (2 * (d + t + 2)) := Nat.mul_le_mul_left 16 h1
      _ = 32 * (d + t + 2) := by ring
      _ ≤ (d + t + 2) ^ 4 * (d + t + 2) := Nat.mul_le_mul_right _ h2
      _ = (d + t + 2) ^ 5 := (pow_succ _ 4).symm
  have hFactor1 : (16 * (2 + (d + 2) + 1)) ^ (3 * 2 + 70) ≤ (d + t + 2) ^ 380 := by
    calc
      (16 * (2 + (d + 2) + 1)) ^ (3 * 2 + 70)
        ≤ ((d + t + 2) ^ 5) ^ (3 * 2 + 70) := Nat.pow_le_pow_left h16 _
      _ = (d + t + 2) ^ 380 := by rw [← pow_mul]
  -- 2. Bound (d ^ d + 1) ^ 7 ≤ (d + t + 2) ^ (7 * d)
  have hdd1 : d ^ d + 1 ≤ (d + t + 2) ^ d := by
    have hpow : d ^ d + 1 ≤ (d + 1) ^ d := by
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
      rw [pow_succ, pow_succ]
      have hle : (m + 1) ^ m ≤ (m + 1 + 1) ^ m := Nat.pow_le_pow_left (by omega) m
      have hge1 : 1 ≤ (m + 1 + 1) ^ m := Nat.one_le_pow m _ (by omega)
      calc
        (m + 1) ^ m * (m + 1) + 1
          ≤ (m + 1 + 1) ^ m * (m + 1) + (m + 1 + 1) ^ m :=
            Nat.add_le_add (Nat.mul_le_mul_right (m + 1) hle) hge1
        _ = (m + 1 + 1) ^ m * (m + 1 + 1) := by ring
    exact hpow.trans (Nat.pow_le_pow_left (by omega) d)
  have hFactor2 : (d ^ d + 1) ^ 7 ≤ (d + t + 2) ^ (7 * d) := by
    calc
      (d ^ d + 1) ^ 7 ≤ ((d + t + 2) ^ d) ^ 7 := Nat.pow_le_pow_left hdd1 7
      _ = (d + t + 2) ^ (7 * d) := by rw [← pow_mul, mul_comm]
  -- 3. Bound (2 * t + 1 + 1) ^ 6 ≤ (d + t + 2) ^ 12
  have h2t2 : 2 * t + 1 + 1 ≤ (d + t + 2) ^ 2 := by
    have h1 : 2 * t + 1 + 1 ≤ 2 * (d + t + 2) := by omega
    have h2 : 2 * (d + t + 2) ≤ (d + t + 2) * (d + t + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    exact h1.trans (h2.trans_eq (sq _).symm)
  have hFactor3 : (2 * t + 1 + 1) ^ 6 ≤ (d + t + 2) ^ 12 := by
    calc
      (2 * t + 1 + 1) ^ 6 ≤ ((d + t + 2) ^ 2) ^ 6 := Nat.pow_le_pow_left h2t2 6
      _ = (d + t + 2) ^ 12 := by rw [← pow_mul]
  -- 4. Bound (Nat.log 2 ((d ^ d + 1) * (2 * t + 1 + 1)) + 1) ^ 7 ≤ (d + t + 2) ^ (7 * d + 14)
  have hLogTerm : Nat.log 2 ((d ^ d + 1) * (2 * t + 1 + 1)) + 1 ≤ (d + t + 2) ^ (d + 2) := by
    have hPos : 0 < (d ^ d + 1) * (2 * t + 1 + 1) :=
      Nat.mul_pos (by omega) (by omega)
    have hLogLt : Nat.log 2 ((d ^ d + 1) * (2 * t + 1 + 1)) <
        (d ^ d + 1) * (2 * t + 1 + 1) :=
      Nat.log_lt_self 2 hPos.ne'
    calc
      Nat.log 2 ((d ^ d + 1) * (2 * t + 1 + 1)) + 1
        ≤ (d ^ d + 1) * (2 * t + 1 + 1) := hLogLt
      _ ≤ (d + t + 2) ^ d * (d + t + 2) ^ 2 := Nat.mul_le_mul hdd1 h2t2
      _ = (d + t + 2) ^ (d + 2) := (pow_add _ d 2).symm
  have hFactor4 : (Nat.log 2 ((d ^ d + 1) * (2 * t + 1 + 1)) + 1) ^ 7 ≤
      (d + t + 2) ^ (7 * d + 14) := by
    calc
      (Nat.log 2 ((d ^ d + 1) * (2 * t + 1 + 1)) + 1) ^ 7
        ≤ ((d + t + 2) ^ (d + 2)) ^ 7 := Nat.pow_le_pow_left hLogTerm 7
      _ = (d + t + 2) ^ (7 * d + 14) := by
          rw [← pow_mul]; congr 1; omega
  -- 5. Bound multiplier 4 * d ^ (d + 2) + 12 * (t + 1) + 16 ≤ 2 ^ ((d + t + 2) ^ (d + 4))
  have hMultLe : 4 * d ^ (d + 2) + 12 * (t + 1) + 16 ≤ (d + t + 2) ^ (d + 4) := by
    have hdB : d ^ (d + 2) ≤ (d + t + 2) ^ (d + 2) :=
      Nat.pow_le_pow_left (by omega) (d + 2)
    have h12t : 12 * (t + 1) + 16 ≤ 12 * (d + t + 2) ^ (d + 2) := by
      have hB_le_pow : d + t + 2 ≤ (d + t + 2) ^ (d + 2) :=
        Nat.le_self_pow (by omega) _
      have htB : 12 * (t + 1) + 16 ≤ 12 * (d + t + 2) := by omega
      exact htB.trans (Nat.mul_le_mul_left 12 hB_le_pow)
    have h16_B2 : 16 ≤ (d + t + 2) ^ 2 :=
      calc
        16 = 4 ^ 2 := by decide
        _ ≤ (d + t + 2) ^ 2 := Nat.pow_le_pow_left hB_ge4 2
    calc
      4 * d ^ (d + 2) + 12 * (t + 1) + 16
        = 4 * d ^ (d + 2) + (12 * (t + 1) + 16) := add_assoc _ _ _
      _ ≤ 4 * (d + t + 2) ^ (d + 2) + 12 * (d + t + 2) ^ (d + 2) :=
          Nat.add_le_add (Nat.mul_le_mul_left 4 hdB) h12t
      _ = 16 * (d + t + 2) ^ (d + 2) := by ring
      _ ≤ (d + t + 2) ^ 2 * (d + t + 2) ^ (d + 2) := Nat.mul_le_mul_right _ h16_B2
      _ = (d + t + 2) ^ (d + 4) := by rw [← pow_add]; congr 1; omega
  have hMultPow2 : 4 * d ^ (d + 2) + 12 * (t + 1) + 16 ≤ 2 ^ ((d + t + 2) ^ (d + 4)) :=
    hMultLe.trans Nat.lt_two_pow_self.le
  -- 6. Combine exponents into (d + t + 2) ^ (15 * d + 410)
  have hExpSubLe :
      (16 * (2 + (d + 2) + 1)) ^ (3 * 2 + 70) *
        ((d ^ d + 1) ^ 7 * (2 * t + 1 + 1) ^ 6 *
          (Nat.log 2 ((d ^ d + 1) * (2 * t + 1 + 1)) + 1) ^ 7) +
        (d + t + 2) ^ (d + 4) ≤
      (d + t + 2) ^ (15 * d + 410) := by
    have hProdExp :
        (16 * (2 + (d + 2) + 1)) ^ (3 * 2 + 70) *
          ((d ^ d + 1) ^ 7 * (2 * t + 1 + 1) ^ 6 *
            (Nat.log 2 ((d ^ d + 1) * (2 * t + 1 + 1)) + 1) ^ 7) ≤
        (d + t + 2) ^ (14 * d + 406) := by
      calc
        _ ≤ (d + t + 2) ^ 380 *
              ((d + t + 2) ^ (7 * d) * (d + t + 2) ^ 12 * (d + t + 2) ^ (7 * d + 14)) :=
          Nat.mul_le_mul hFactor1 (Nat.mul_le_mul (Nat.mul_le_mul hFactor2 hFactor3) hFactor4)
        _ = (d + t + 2) ^ (14 * d + 406) := by
            simp only [← pow_add]; congr 1; omega
    have hSub1 : (d + t + 2) ^ (14 * d + 406) ≤ (d + t + 2) ^ (15 * d + 409) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hSub2 : (d + t + 2) ^ (d + 4) ≤ (d + t + 2) ^ (15 * d + 409) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc
      _ ≤ (d + t + 2) ^ (14 * d + 406) + (d + t + 2) ^ (d + 4) :=
          Nat.add_le_add_right hProdExp _
      _ ≤ (d + t + 2) ^ (15 * d + 409) + (d + t + 2) ^ (15 * d + 409) :=
          Nat.add_le_add hSub1 hSub2
      _ = 2 * (d + t + 2) ^ (15 * d + 409) := (two_mul _).symm
      _ ≤ (d + t + 2) * (d + t + 2) ^ (15 * d + 409) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (d + t + 2) ^ (15 * d + 410) := (pow_succ' _ _).symm
  -- 7. Bound 15 * d + 410 ≤ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) with zero nlinarith
  have hTowerExp : 15 * d + 410 ≤ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) := by
    have hCube : 512 ≤ (2 * d + 4) ^ 3 :=
      calc
        512 = 8 ^ 3 := by decide
        _ ≤ (2 * d + 4) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h4Pow : 15 * d + 410 ≤ (2 * d + 4) ^ 4 :=
      calc
        15 * d + 410 ≤ 512 * (2 * d + 4) := by omega
        _ ≤ (2 * d + 4) ^ 3 * (2 * d + 4) := Nat.mul_le_mul_right _ hCube
        _ = (2 * d + 4) ^ 4 := (pow_succ _ 3).symm
    have h4Exp : 4 ≤ 24 * (t + 1) ^ 2 + 2 := by
      have ht1 : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow 2 (t + 1) (by omega)
      omega
    exact h4Pow.trans (Nat.pow_le_pow_right (by omega) h4Exp)
  have hFinalExp :
      (d + t + 2) ^ (15 * d + 410) ≤
        ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000 :=
    pow_le_pow_add_two_pow (Nat.succ_pos (d + t + 1)) (Nat.succ_ne_zero 15999) hTowerExp
  refine (Nat.mul_le_mul_left _ hMultPow2).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right Nat.zero_lt_two (hExpSubLe.trans hFinalExp)

/-- **Main Splitting-Field Deduction (`EffectiveSubspace.Statement → EffectiveRidout.Statement`)**:
Alpöge's `EffectiveSubspace.Statement` unconditionally implies Alpöge's `EffectiveRidout.Statement`
across all degrees `2 ≤ d` and approximation parameters `t : ℕ`, with Alpöge's exact constant
schedules `singleBound` and `ridoutExplicit`. -/
theorem effectiveSubspace_implies_effectiveRidout
    (hSub : EffectiveSubspaceStatement) :
    EffectiveRidoutStatement := by
  have hTight := effectiveSubspace_implies_ridoutWith_subspaceBound hSub
  intro d t hd f hdf hf α hα S hS x y hx hy hcop hThresh
  have hH_ge2 : 2 ≤ coefficientNorm f := two_le_coefficientNorm (hdf ▸ hd) hf
  have hLogH_nn : 0 ≤ Real.log (coefficientNorm f) := Real.log_nonneg (by linarith)
  have hLogS_nn : 0 ≤ logSum S :=
    Finset.sum_nonneg fun l hl => Real.log_nonneg (by exact_mod_cast (hS l hl).one_lt.le)
  have hMono : (subspaceRidoutBound d t : ℝ) ≤ (ridoutExplicit d t : ℝ) := by
    exact_mod_cast subspaceRidoutBound_le_ridoutExplicit hd t
  have hThreshTight :
      (subspaceRidoutBound d t : ℝ) * (1 + Real.log (coefficientNorm f) + logSum S) ≤
        Real.log (y : ℝ) :=
    (mul_le_mul_of_nonneg_right hMono (by linarith)).trans hThresh
  exact hTight d t hd f hdf hf α hα S hS x y hx hy hcop hThreshTight

end TruthMines.EffectiveRidoutSubspaceAndJetReductions
