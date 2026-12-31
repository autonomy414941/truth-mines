/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Collatz–Wielandt Theory and Perron Eigenvectors for Irreducible Nonnegative Matrices

This module develops Wielandt's variational compactness approach to the Perron–Frobenius theory of
irreducible nonnegative real matrices, building directly on Mathlib's `Matrix.IsIrreducible`.

## Main definitions and theorems

* `collatzWielandt`: The lower Collatz–Wielandt functional
  `r(x) = sup {t : ℝ | ∀ i, t * x i ≤ (A *ᵥ x) i}` on nonnegative nonzero vectors.
* `perronRoot`: The Perron root `ρ(A) = sup_{x ≥ 0, x ≠ 0} collatzWielandt A x`.
* `pow_one_add_pos_of_isIrreducible`: For an irreducible matrix `A : Matrix n n ℝ`, every entry of
  `(1 + A) ^ Fintype.card n` is strictly positive.
* `exists_pos_eigenvector_of_isIrreducible`, `exists_pos_left_eigenvector_of_isIrreducible`:
  Existence of strictly positive right and left eigenvectors for `perronRoot A > 0`.
* `perronRoot_pos_of_isIrreducible`, `perronRoot_transpose`: Positivity and transpose invariance of
  the Perron root.
* `perronRoot_le_of_mulVec_le_smul`, `perronRoot_lt_of_mulVec_le_smul_ne`,
  `le_perronRoot_of_smul_le_mulVec`, `lt_perronRoot_of_smul_le_mulVec_ne`:
  Sub- and super-eigenvector bounds (weak and strict).
* `collatzWielandt_minmax`: The Collatz–Wielandt min-max characterization of `perronRoot A`.
* `eq_perronRoot_and_pos_smul_of_nonneg_eigenvector`: Uniqueness of nonnegative eigenvectors up to
  positive scaling, with automatic strict positivity.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Chapter 8, Theorem 8.4.4.
* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer (2006),
  Chapter 1, Theorem 1.1 and §1.5.
-/

@[expose] public section

set_option autoImplicit false

open Matrix

namespace TruthMines.Core.LinearAlgebra.PerronFrobenius

section IrreduciblePositivity

variable {n : Type*}

private lemma exists_crossing_edge {A : Matrix n n ℝ} (P : n → Prop) {i j : n}
    (hstart : P i) (hend : ¬ P j) (p : @Quiver.Path n A.toQuiver i j) :
    ∃ u v : n, P u ∧ ¬ P v ∧ 0 < A u v := by
  let _ : Quiver n := A.toQuiver
  induction p with
  | nil => exact absurd hstart hend
  | @cons b c q e ih =>
    by_cases hb : P b
    · exact ⟨b, c, hb, hend, e.down⟩
    · exact ih hb

/-- Every row of an irreducible matrix has a strictly positive entry (valid even for `1 × 1`
matrices, since Mathlib's `Matrix.IsIrreducible` requires positive-length cycles). -/
lemma exists_pos_entry_in_row {A : Matrix n n ℝ} (hA : A.IsIrreducible) (i : n) :
    ∃ j : n, 0 < A i j := by
  obtain ⟨p, hp⟩ := hA.transpose.connected i i
  cases p with
  | nil => simp at hp
  | @cons b _ q e =>
    exact ⟨b, by simpa [Matrix.transpose_apply] using e.down⟩

/-- Every entry of `1 + A` is nonnegative for a nonnegative matrix `A`. -/
lemma one_add_nonneg [DecidableEq n] {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (i j : n) :
    0 ≤ (1 + A) i j := by
  rw [add_apply]
  by_cases hij : i = j
  · subst hij; simp only [one_apply_eq]; linarith [hA i i]
  · simp only [one_apply_ne hij, zero_add]; exact hA i j

private lemma pow_one_add_mono_step [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (i j : n) :
    ((1 + A) ^ k) i j ≤ ((1 + A) ^ (k + 1)) i j := by
  rw [pow_succ, mul_apply]
  have hterm : ∀ l ∈ (Finset.univ : Finset n), 0 ≤ ((1 + A) ^ k) i l * (1 + A) l j :=
    fun l _ => mul_nonneg (pow_apply_nonneg (one_add_nonneg hA) k i l) (one_add_nonneg hA l j)
  have hle : ((1 + A) ^ k) i j * (1 + A) j j ≤ ∑ l, ((1 + A) ^ k) i l * (1 + A) l j :=
    Finset.single_le_sum hterm (Finset.mem_univ j)
  have hdiag : (1 : ℝ) ≤ (1 + A) j j := by
    simp only [add_apply, one_apply_eq]; linarith [hA j j]
  have hpow : 0 ≤ ((1 + A) ^ k) i j := pow_apply_nonneg (one_add_nonneg hA) k i j
  nlinarith

private lemma pow_one_add_pos_of_pos_mul [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {k : ℕ} {i u v : n}
    (hku : 0 < ((1 + A) ^ k) i u) (huv : 0 < A u v) :
    0 < ((1 + A) ^ (k + 1)) i v := by
  rw [pow_succ, mul_apply]
  have hterm : ∀ l ∈ (Finset.univ : Finset n), 0 ≤ ((1 + A) ^ k) i l * (1 + A) l v :=
    fun l _ => mul_nonneg (pow_apply_nonneg (one_add_nonneg hA) k i l) (one_add_nonneg hA l v)
  have h1Av : 0 < (1 + A) u v := by
    rw [add_apply]
    by_cases huv_eq : u = v
    · subst huv_eq; simp only [one_apply_eq]; linarith
    · simp only [one_apply_ne huv_eq, zero_add]; exact huv
  exact lt_of_lt_of_le (mul_pos hku h1Av) (Finset.single_le_sum hterm (Finset.mem_univ u))

/-- For an irreducible nonnegative matrix `A : Matrix n n ℝ`, every entry of
`(1 + A) ^ Fintype.card n` is strictly positive. -/
theorem pow_one_add_pos_of_isIrreducible [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsIrreducible) (i j : n) :
    0 < ((1 + A) ^ Fintype.card n) i j := by
  classical
  let S : ℕ → Finset n := fun k => Finset.univ.filter (fun l => 0 < ((1 + A) ^ k) i l)
  have hS0 : i ∈ S 0 := by simp [S]
  have hS_mono : ∀ k, S k ⊆ S (k + 1) := by
    intro k l hl
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact lt_of_lt_of_le hl (pow_one_add_mono_step hA.nonneg k i l)
  have hS_grow : ∀ k, S k ≠ Finset.univ → (S k).card + 1 ≤ (S (k + 1)).card := by
    intro k hne
    have hex : ∃ l : n, l ∉ S k := by
      by_contra hall
      push Not at hall
      exact hne (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨l, hl⟩ := hex
    have hi_in : i ∈ S k := by
      clear hne l hl
      induction k with
      | zero => exact hS0
      | succ m ih => exact hS_mono m ih
    obtain ⟨p, _⟩ := hA.connected i l
    obtain ⟨u, v, hu, hv, huv⟩ :=
      exists_crossing_edge (A := A) (fun x => x ∈ S k) hi_in hl p
    have hu_pos : 0 < ((1 + A) ^ k) i u := by
      simpa [S] using hu
    have hv_in : v ∈ S (k + 1) := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact pow_one_add_pos_of_pos_mul hA.nonneg hu_pos huv
    have hss : S k ⊂ S (k + 1) := Finset.ssubset_iff_of_subset (hS_mono k) |>.mpr ⟨v, hv_in, hv⟩
    exact Finset.card_lt_card hss
  have hcard : ∀ k, min (k + 1) (Fintype.card n) ≤ (S k).card := by
    intro k
    induction k with
    | zero =>
      have h1 : 1 ≤ (S 0).card := Finset.one_le_card.mpr ⟨i, hS0⟩
      exact le_trans (min_le_left _ _) h1
    | succ m ih =>
      by_cases hfull : S m = Finset.univ
      · have hfull' : S (m + 1) = Finset.univ :=
          Finset.eq_univ_iff_forall.mpr fun x =>
            hS_mono m (by rw [hfull]; exact Finset.mem_univ x)
        rw [hfull', Finset.card_univ]
        exact min_le_right _ _
      · have hgrow := hS_grow m hfull
        have hlt : (S m).card < Fintype.card n := by
          rw [← Finset.card_univ]
          exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hfull)
        have hm : m + 1 ≤ (S m).card := by
          rcases le_or_gt (m + 1) (Fintype.card n) with hle | hgt
          · simpa [min_eq_left hle] using ih
          · rw [min_eq_right (le_of_lt hgt)] at ih
            omega
        have hle1 : m + 2 ≤ (S (m + 1)).card := by omega
        exact le_trans (min_le_left _ _) hle1
  have hN : Fintype.card n ≤ (S (Fintype.card n)).card := by
    have := hcard (Fintype.card n)
    rwa [min_eq_right (Nat.le_succ _)] at this
  have huniv : S (Fintype.card n) = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hN)
  have hj : j ∈ S (Fintype.card n) := by rw [huniv]; exact Finset.mem_univ j
  simpa [S] using hj

/-- A matrix with strictly positive entries maps every nonzero nonnegative vector to a strictly
positive vector. -/
lemma mulVec_pos_of_pos_entries [Fintype n] {M : Matrix n n ℝ} (hM : ∀ i j, 0 < M i j)
    {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0) (i : n) :
    0 < (M *ᵥ x) i := by
  have hex : ∃ j, 0 < x j := by
    by_contra hall
    push Not at hall
    apply hx0
    ext j
    exact le_antisymm (hall j) (hx j)
  obtain ⟨j, hj⟩ := hex
  rw [mulVec, dotProduct]
  have hterm : ∀ l ∈ (Finset.univ : Finset n), 0 ≤ M i l * x l :=
    fun l _ => mul_nonneg (le_of_lt (hM i l)) (hx l)
  exact lt_of_lt_of_le (mul_pos (hM i j) hj) (Finset.single_le_sum hterm (Finset.mem_univ j))

/-- A nonnegative matrix preserves entrywise inequalities on vectors. -/
lemma mulVec_mono_of_nonneg [Fintype n] {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {x y : n → ℝ} (hxy : ∀ i, x i ≤ y i) (i : n) :
    (M *ᵥ x) i ≤ (M *ᵥ y) i := by
  simp only [mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (hM i j)

/-- A nonnegative matrix preserves nonnegativity of vectors. -/
lemma mulVec_nonneg_of_nonneg [Fintype n] {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) (i : n) :
    0 ≤ (M *ᵥ x) i := by
  simp only [mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hM i j) (hx j)

/-- Every nonzero nonnegative sub-eigenvector `A *ᵥ x ≤ μ • x` of an irreducible matrix `A` is
strictly positive. -/
theorem pos_of_mulVec_le_smul [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0) {μ : ℝ} (hμ : ∀ i, (A *ᵥ x) i ≤ μ * x i)
    (i : n) :
    0 < x i := by
  have hμ_nonneg : 0 ≤ μ := by
    have hex : ∃ j, 0 < x j := by
      by_contra hall
      push Not at hall
      exact hx0 (funext fun j => le_antisymm (hall j) (hx j))
    obtain ⟨j, hj⟩ := hex
    have hAxj : 0 ≤ (A *ᵥ x) j := mulVec_nonneg_of_nonneg hA.nonneg hx j
    nlinarith [hμ j]
  have hstep : ∀ k : ℕ, ∀ j : n, (((1 + A) ^ k) *ᵥ x) j ≤ (1 + μ) ^ k * x j := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ m ih =>
      intro j
      rw [pow_succ', ← mulVec_mulVec]
      have h1 : ((1 + A) *ᵥ (((1 + A) ^ m) *ᵥ x)) j ≤ ((1 + A) *ᵥ ((1 + μ) ^ m • x)) j :=
        mulVec_mono_of_nonneg (one_add_nonneg hA.nonneg) ih j
      have h2 : ((1 + A) *ᵥ x) j ≤ (1 + μ) * x j := by
        rw [add_mulVec, one_mulVec, Pi.add_apply]
        linarith [hμ j]
      have hpow_nonneg : 0 ≤ (1 + μ) ^ m := by positivity
      calc ((1 + A) *ᵥ (((1 + A) ^ m) *ᵥ x)) j
          ≤ ((1 + A) *ᵥ ((1 + μ) ^ m • x)) j := h1
        _ = (1 + μ) ^ m * ((1 + A) *ᵥ x) j := by rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
        _ ≤ (1 + μ) ^ m * ((1 + μ) * x j) := mul_le_mul_of_nonneg_left h2 hpow_nonneg
        _ = (1 + μ) ^ (m + 1) * x j := by ring
  have hpos : 0 < (((1 + A) ^ Fintype.card n) *ᵥ x) i :=
    mulVec_pos_of_pos_entries (pow_one_add_pos_of_isIrreducible hA) hx hx0 i
  have hle := hstep (Fintype.card n) i
  have hbase : 0 < (1 + μ) ^ Fintype.card n := by positivity
  nlinarith

end IrreduciblePositivity

section CollatzWielandtFunctional

variable {n : Type*} [Fintype n]

/-- The lower Collatz–Wielandt functional `r(x) = sup {t : ℝ | ∀ i, t * x i ≤ (A *ᵥ x) i}` for a
matrix `A : Matrix n n ℝ` and vector `x : n → ℝ`. For `x > 0` it equals
`min_i (A *ᵥ x) i / x i`. -/
noncomputable def collatzWielandt (A : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  sSup {t : ℝ | ∀ i, t * x i ≤ (A *ᵥ x) i}

/-- The Perron root of a matrix `A : Matrix n n ℝ`, defined as the supremum of the Collatz–Wielandt
functional over all nonzero nonnegative vectors `{x : n → ℝ | (∀ i, 0 ≤ x i) ∧ x ≠ 0}`.
This matches the spectral radius for all nonnegative matrices (including reducible ones) and agrees
with the supremum over strictly positive vectors when `A` is irreducible. -/
noncomputable def perronRoot (A : Matrix n n ℝ) : ℝ :=
  sSup (collatzWielandt A '' {x : n → ℝ | (∀ i, 0 ≤ x i) ∧ x ≠ 0})

private lemma collatzWielandt_set_nonempty {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    {t : ℝ | ∀ i, t * x i ≤ (A *ᵥ x) i}.Nonempty :=
  ⟨0, fun i => by simp [mulVec_nonneg_of_nonneg hA hx i]⟩

private lemma collatzWielandt_set_bddAbove {A : Matrix n n ℝ}
    {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0) :
    BddAbove {t : ℝ | ∀ i, t * x i ≤ (A *ᵥ x) i} := by
  have hex : ∃ j, 0 < x j := by
    by_contra hall
    push Not at hall
    exact hx0 (funext fun j => le_antisymm (hall j) (hx j))
  obtain ⟨j, hj⟩ := hex
  refine ⟨(A *ᵥ x) j / x j, fun t ht => ?_⟩
  exact (le_div_iff₀ hj).mpr (ht j)

/-- For nonnegative `A` and nonzero nonnegative `x`, `collatzWielandt A x` achieves the defining
inequality `r(x) * x i ≤ (A *ᵥ x) i` for every `i`. -/
lemma collatzWielandt_mul_le {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) (i : n) :
    collatzWielandt A x * x i ≤ (A *ᵥ x) i := by
  by_cases hxi : x i = 0
  · simp [hxi, mulVec_nonneg_of_nonneg hA hx i]
  · have hpos : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hxi)
    rw [← le_div_iff₀ hpos]
    exact csSup_le (collatzWielandt_set_nonempty hA hx) fun t ht => (le_div_iff₀ hpos).mpr (ht i)

/-- Any `t` satisfying `t * x i ≤ (A *ᵥ x) i` for all `i` is bounded above by
`collatzWielandt A x`. -/
lemma le_collatzWielandt {A : Matrix n n ℝ}
    {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0) {t : ℝ} (ht : ∀ i, t * x i ≤ (A *ᵥ x) i) :
    t ≤ collatzWielandt A x :=
  le_csSup (collatzWielandt_set_bddAbove hx hx0) ht

/-- `collatzWielandt A x` is invariant under positive scalar multiplication of `x`. -/
lemma collatzWielandt_smul {A : Matrix n n ℝ} {x : n → ℝ} {c : ℝ} (hc : 0 < c) :
    collatzWielandt A (c • x) = collatzWielandt A x := by
  unfold collatzWielandt
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro h i
    have hi := h i
    nlinarith
  · intro h i
    have hi := h i
    nlinarith

/-- On strictly positive vectors `x > 0`, `collatzWielandt A x` equals the finite minimum
`min_i (A *ᵥ x) i / x i`. -/
lemma collatzWielandt_eq_inf' [Nonempty n] {A : Matrix n n ℝ}
    {x : n → ℝ} (hx : ∀ i, 0 < x i) :
    collatzWielandt A x = Finset.univ.inf' Finset.univ_nonempty (fun i => (A *ᵥ x) i / x i) := by
  set m := Finset.univ.inf' Finset.univ_nonempty (fun i => (A *ᵥ x) i / x i)
  have hm_mem : m ∈ {t : ℝ | ∀ i, t * x i ≤ (A *ᵥ x) i} := by
    intro i
    exact (le_div_iff₀ (hx i)).mp
      (Finset.inf'_le (f := fun i => (A *ᵥ x) i / x i) (Finset.mem_univ i))
  have hm_ub : ∀ t ∈ {t : ℝ | ∀ i, t * x i ≤ (A *ᵥ x) i}, t ≤ m := by
    intro t ht
    refine Finset.le_inf' Finset.univ_nonempty _ fun i _ => ?_
    exact (le_div_iff₀ (hx i)).mpr (ht i)
  exact le_antisymm (csSup_le ⟨m, hm_mem⟩ hm_ub) (le_csSup ⟨m, hm_ub⟩ hm_mem)

/-- `collatzWielandt A` is continuous on the open positive orthant `{x | ∀ i, 0 < x i}`. -/
lemma continuousOn_collatzWielandt [Nonempty n] (A : Matrix n n ℝ) :
    ContinuousOn (collatzWielandt A) {x : n → ℝ | ∀ i, 0 < x i} := by
  have hcongr : Set.EqOn (collatzWielandt A)
      (fun x => Finset.univ.inf' Finset.univ_nonempty (fun i => (A *ᵥ x) i / x i))
      {x : n → ℝ | ∀ i, 0 < x i} :=
    fun x hx => collatzWielandt_eq_inf' hx
  refine ContinuousOn.congr ?_ hcongr
  have hfin : ∀ s : Finset n, ∀ hs : s.Nonempty,
      ContinuousOn (fun x : n → ℝ => s.inf' hs (fun i => (A *ᵥ x) i / x i))
        {x : n → ℝ | ∀ i, 0 < x i} := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      simp only [Finset.inf'_singleton]
      have hnum : Continuous (fun x : n → ℝ => (A *ᵥ x) a) := by
        simp only [mulVec, dotProduct]
        exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
      exact hnum.continuousOn.div (continuous_apply a).continuousOn
        fun x hx => ne_of_gt (hx a)
    | cons a t ha ht ih =>
      have hnum : Continuous (fun x : n → ℝ => (A *ᵥ x) a) := by
        simp only [mulVec, dotProduct]
        exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
      have hmin : ContinuousOn
          (fun x : n → ℝ => min ((A *ᵥ x) a / x a) (t.inf' ht (fun i => (A *ᵥ x) i / x i)))
          {x : n → ℝ | ∀ i, 0 < x i} :=
        have hdiv : ContinuousOn (fun x : n → ℝ => (A *ᵥ x) a / x a) {x : n → ℝ | ∀ i, 0 < x i} :=
          hnum.continuousOn.div (continuous_apply a).continuousOn fun x hx => ne_of_gt (hx a)
        ContinuousOn.inf hdiv ih
      refine hmin.congr fun x _ => ?_
      exact Finset.inf'_cons (f := fun i => (A *ᵥ x) i / x i) ht
  exact hfin Finset.univ Finset.univ_nonempty

end CollatzWielandtFunctional

section WielandtExistence

variable {n : Type*} [Fintype n]

private def unitSimplex (n : Type*) [Fintype n] : Set (n → ℝ) :=
  {x : n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

private lemma unitSimplex_nonempty [Nonempty n] : (unitSimplex n).Nonempty := by
  refine ⟨fun _ => (Fintype.card n : ℝ)⁻¹, ?_, ?_⟩
  · intro i; positivity
  · simp [Fintype.card_ne_zero]

private lemma unitSimplex_isCompact : IsCompact (unitSimplex n) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : n => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : unitSimplex n ⊆ Set.pi Set.univ fun _ : n => Set.Icc (0 : ℝ) 1 := by
    intro x ⟨hnn, hsum⟩ i _
    refine ⟨hnn i, ?_⟩
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  have hclosed : IsClosed (unitSimplex n) := by
    have h1 : IsClosed {x : n → ℝ | ∀ i, 0 ≤ x i} := by
      have : {x : n → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : n, {x : n → ℝ | 0 ≤ x i} := by
        ext x; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : n → ℝ | ∑ i, x i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  exact hbox.of_isClosed_subset hclosed hsub

private lemma mulVec_continuous (M : Matrix n n ℝ) : Continuous (fun x : n → ℝ => M *ᵥ x) := by
  refine continuous_pi fun i => ?_
  simp only [mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

private lemma commute_pow_one_add [DecidableEq n] (A : Matrix n n ℝ) (k : ℕ) :
    A * (1 + A) ^ k = (1 + A) ^ k * A := by
  have h1 : Commute A (1 + A) := by
    unfold Commute SemiconjBy
    rw [mul_add, add_mul, mul_one, one_mul]
  exact h1.pow_right k

/-- Wielandt's existence theorem: an irreducible nonnegative matrix `A` has a strictly positive
right eigenvector `v > 0` with eigenvalue `ρ > 0` maximizing `collatzWielandt A` over all nonzero
nonnegative vectors. -/
private lemma wielandt_exists_pos_eigenvector [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    ∃ ρ : ℝ, ∃ v : n → ℝ, 0 < ρ ∧ (∀ i, 0 < v i) ∧ A *ᵥ v = ρ • v ∧
      ∀ x : n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → collatzWielandt A x ≤ ρ := by
  let B : Matrix n n ℝ := (1 + A) ^ Fintype.card n
  have hB_pos : ∀ i j, 0 < B i j := pow_one_add_pos_of_isIrreducible hA
  have hB_nonneg : ∀ i j, 0 ≤ B i j := fun i j => le_of_lt (hB_pos i j)
  have hAB : A * B = B * A := commute_pow_one_add A (Fintype.card n)
  let K : Set (n → ℝ) := (fun x => B *ᵥ x) '' unitSimplex n
  have hK_compact : IsCompact K := unitSimplex_isCompact.image (mulVec_continuous B)
  have hK_nonempty : K.Nonempty := unitSimplex_nonempty.image _
  have hK_pos : K ⊆ {y : n → ℝ | ∀ i, 0 < y i} := by
    rintro y ⟨x, ⟨hx_nn, hx_sum⟩, rfl⟩ i
    have hx0 : x ≠ 0 := by
      intro h0; simp [h0] at hx_sum
    exact mulVec_pos_of_pos_entries hB_pos hx_nn hx0 i
  have hcont : ContinuousOn (collatzWielandt A) K :=
    (continuousOn_collatzWielandt A).mono hK_pos
  obtain ⟨v, hvK, hv_max⟩ := hK_compact.exists_isMaxOn hK_nonempty hcont
  have hv_pos : ∀ i, 0 < v i := hK_pos hvK
  have hv_nn : ∀ i, 0 ≤ v i := fun i => le_of_lt (hv_pos i)
  have hv0 : v ≠ 0 := by
    intro h0
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have := hv_pos i₀
    simp [h0] at this
  set ρ := collatzWielandt A v
  have hmax_all : ∀ x : n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → collatzWielandt A x ≤ ρ := by
    intro x hx_nn hx0
    have hex : ∃ j, 0 < x j := by
      by_contra hall
      push Not at hall
      exact hx0 (funext fun j => le_antisymm (hall j) (hx_nn j))
    obtain ⟨j, hj⟩ := hex
    have hsum_pos : 0 < ∑ i, x i :=
      lt_of_lt_of_le hj (Finset.single_le_sum (fun i _ => hx_nn i) (Finset.mem_univ j))
    let c := (∑ i, x i)⁻¹
    have hc : 0 < c := inv_pos.mpr hsum_pos
    let x' := c • x
    have hx'_mem : x' ∈ unitSimplex n := by
      refine ⟨fun i => mul_nonneg (le_of_lt hc) (hx_nn i), ?_⟩
      simp only [x', Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, c]
      exact inv_mul_cancel₀ (ne_of_gt hsum_pos)
    have hx'_nn : ∀ i, 0 ≤ x' i := hx'_mem.1
    have hx'0 : x' ≠ 0 := by
      intro h0
      have := hx'_mem.2
      simp [h0] at this
    let y := B *ᵥ x'
    have hyK : y ∈ K := ⟨x', hx'_mem, rfl⟩
    have hy_pos : ∀ i, 0 < y i := hK_pos hyK
    have hy_nn : ∀ i, 0 ≤ y i := fun i => le_of_lt (hy_pos i)
    have hy0 : y ≠ 0 := by
      intro h0; obtain ⟨i₀⟩ := ‹Nonempty n›; have := hy_pos i₀; simp [h0] at this
    have hle_y : collatzWielandt A x' ≤ collatzWielandt A y := by
      refine le_collatzWielandt hy_nn hy0 fun i => ?_
      have h1 : ∀ l, (collatzWielandt A x' • x') l ≤ (A *ᵥ x') l :=
        collatzWielandt_mul_le hA.nonneg hx'_nn
      have h2 := mulVec_mono_of_nonneg hB_nonneg h1 i
      have h3 : (B *ᵥ (collatzWielandt A x' • x')) i = collatzWielandt A x' * y i := by
        rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have h4 : (B *ᵥ (A *ᵥ x')) i = (A *ᵥ y) i := by
        rw [mulVec_mulVec, ← hAB, ← mulVec_mulVec]
      linarith
    calc collatzWielandt A x
        = collatzWielandt A x' := (collatzWielandt_smul hc).symm
      _ ≤ collatzWielandt A y := hle_y
      _ ≤ ρ := hv_max hyK
  have hρ_pos : 0 < ρ := by
    let u : n → ℝ := fun _ => 1
    have hu_pos : ∀ i, 0 < u i := fun _ => zero_lt_one
    have hu_nn : ∀ i, 0 ≤ u i := fun _ => zero_le_one
    have hu0 : u ≠ 0 := by
      intro h0; obtain ⟨i₀⟩ := ‹Nonempty n›; have := congrFun h0 i₀; norm_num [u] at this
    have hAu_pos : ∀ i, 0 < (A *ᵥ u) i := by
      intro i
      obtain ⟨j, hj⟩ := exists_pos_entry_in_row hA i
      rw [mulVec, dotProduct]
      have hterm : ∀ l ∈ (Finset.univ : Finset n), 0 ≤ A i l * u l :=
        fun l _ => mul_nonneg (hA.nonneg i l) zero_le_one
      exact lt_of_lt_of_le (by simpa [u] using hj)
        (Finset.single_le_sum hterm (Finset.mem_univ j))
    have hcw_pos : 0 < collatzWielandt A u := by
      rw [collatzWielandt_eq_inf' hu_pos]
      exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => by simpa [u] using hAu_pos i
    exact lt_of_lt_of_le hcw_pos (hmax_all u hu_nn hu0)
  have heig : A *ᵥ v = ρ • v := by
    have hle : ∀ i, ρ * v i ≤ (A *ᵥ v) i := collatzWielandt_mul_le hA.nonneg hv_nn
    by_contra hne
    let z : n → ℝ := A *ᵥ v - ρ • v
    have hz_nn : ∀ i, 0 ≤ z i := fun i => sub_nonneg.mpr (hle i)
    have hz0 : z ≠ 0 := sub_ne_zero.mpr hne
    have hBz_pos : ∀ i, 0 < (B *ᵥ z) i := mulVec_pos_of_pos_entries hB_pos hz_nn hz0
    let w : n → ℝ := B *ᵥ v
    have hw_pos : ∀ i, 0 < w i := mulVec_pos_of_pos_entries hB_pos hv_nn hv0
    have hw_nn : ∀ i, 0 ≤ w i := fun i => le_of_lt (hw_pos i)
    have hw0 : w ≠ 0 := by
      intro h0; obtain ⟨i₀⟩ := ‹Nonempty n›; have := hw_pos i₀; simp [h0] at this
    have hAw : ∀ i, ρ * w i < (A *ᵥ w) i := by
      intro i
      have hsub : (B *ᵥ z) i = (A *ᵥ w) i - ρ * w i := by
        simp only [z, w, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          mulVec_mulVec, ← hAB]
      linarith [hBz_pos i]
    have hlt : ρ < collatzWielandt A w := by
      rw [collatzWielandt_eq_inf' hw_pos]
      exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ =>
        (lt_div_iff₀ (hw_pos i)).mpr (hAw i)
    linarith [hmax_all w hw_nn hw0]
  exact ⟨ρ, v, hρ_pos, hv_pos, heig, hmax_all⟩

/-- For an irreducible nonnegative matrix `A`, `perronRoot A` is strictly positive and admits a
strictly positive right eigenvector `v > 0` with `A *ᵥ v = perronRoot A • v`. -/
theorem exists_pos_eigenvector_of_isIrreducible [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    ∃ v : n → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = perronRoot A • v := by
  obtain ⟨ρ, v, _, hv_pos, heig, hmax⟩ := wielandt_exists_pos_eigenvector hA
  have hcw_v : collatzWielandt A v = ρ := by
    rw [collatzWielandt_eq_inf' hv_pos]
    have hfun : (fun i => (A *ᵥ v) i / v i) = fun _ => ρ := by
      ext i
      rw [heig, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ ρ (ne_of_gt (hv_pos i))]
    rw [hfun, Finset.inf'_const]
  have hρ_eq : perronRoot A = ρ := by
    unfold perronRoot
    have hv0 : v ≠ 0 := by
      intro h0; obtain ⟨i₀⟩ := ‹Nonempty n›; have := hv_pos i₀; simp [h0] at this
    have hmem : ρ ∈ collatzWielandt A '' {x : n → ℝ | (∀ i, 0 ≤ x i) ∧ x ≠ 0} :=
      ⟨v, ⟨fun i => le_of_lt (hv_pos i), hv0⟩, hcw_v⟩
    have hub : ∀ r ∈ collatzWielandt A '' {x : n → ℝ | (∀ i, 0 ≤ x i) ∧ x ≠ 0}, r ≤ ρ := by
      rintro r ⟨x, ⟨hx_nn, hx0⟩, rfl⟩
      exact hmax x hx_nn hx0
    exact le_antisymm (csSup_le ⟨ρ, hmem⟩ hub) (le_csSup ⟨ρ, hub⟩ hmem)
  exact ⟨v, hv_pos, hρ_eq.symm ▸ heig⟩

/-- The Perron root of an irreducible nonnegative matrix is strictly positive. -/
theorem perronRoot_pos_of_isIrreducible [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    0 < perronRoot A := by
  obtain ⟨v, hv_pos, heig⟩ := exists_pos_eigenvector_of_isIrreducible hA
  obtain ⟨i₀⟩ := ‹Nonempty n›
  obtain ⟨j, hj⟩ := exists_pos_entry_in_row hA i₀
  have hAv_pos : 0 < (A *ᵥ v) i₀ := by
    rw [mulVec, dotProduct]
    have hterm : ∀ l ∈ (Finset.univ : Finset n), 0 ≤ A i₀ l * v l :=
      fun l _ => mul_nonneg (hA.nonneg i₀ l) (le_of_lt (hv_pos l))
    exact lt_of_lt_of_le (mul_pos hj (hv_pos j)) (Finset.single_le_sum hterm (Finset.mem_univ j))
  rw [heig, Pi.smul_apply, smul_eq_mul] at hAv_pos
  exact pos_of_mul_pos_left hAv_pos (le_of_lt (hv_pos i₀))

/-- The Perron root of an irreducible matrix is invariant under transposition. -/
theorem perronRoot_transpose [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    perronRoot Aᵀ = perronRoot A := by
  obtain ⟨v, hv_pos, hv_eig⟩ := exists_pos_eigenvector_of_isIrreducible hA
  obtain ⟨w, hw_pos, hw_eig⟩ := exists_pos_eigenvector_of_isIrreducible hA.transpose
  have hdot_pos : 0 < w ⬝ᵥ v := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    rw [dotProduct]
    exact lt_of_lt_of_le (mul_pos (hw_pos i₀) (hv_pos i₀))
      (Finset.single_le_sum (fun i _ => mul_nonneg (le_of_lt (hw_pos i)) (le_of_lt (hv_pos i)))
        (Finset.mem_univ i₀))
  have heq : perronRoot Aᵀ * (w ⬝ᵥ v) = perronRoot A * (w ⬝ᵥ v) := by
    calc perronRoot Aᵀ * (w ⬝ᵥ v)
        = (perronRoot Aᵀ • w) ⬝ᵥ v := by rw [smul_dotProduct, smul_eq_mul]
      _ = (Aᵀ *ᵥ w) ⬝ᵥ v := by rw [hw_eig]
      _ = (w ᵥ* A) ⬝ᵥ v := by rw [mulVec_transpose]
      _ = w ⬝ᵥ (A *ᵥ v) := by rw [dotProduct_mulVec]
      _ = w ⬝ᵥ (perronRoot A • v) := by rw [hv_eig]
      _ = perronRoot A * (w ⬝ᵥ v) := by rw [dotProduct_smul, smul_eq_mul]
  exact mul_right_cancel₀ (ne_of_gt hdot_pos) heq

/-- Existence of a strictly positive left Perron eigenvector `w > 0` satisfying
`w ᵥ* A = perronRoot A • w`. -/
theorem exists_pos_left_eigenvector_of_isIrreducible [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    ∃ w : n → ℝ, (∀ i, 0 < w i) ∧ w ᵥ* A = perronRoot A • w := by
  obtain ⟨w, hw_pos, hw_eig⟩ := exists_pos_eigenvector_of_isIrreducible hA.transpose
  rw [mulVec_transpose, perronRoot_transpose hA] at hw_eig
  exact ⟨w, hw_pos, hw_eig⟩

end WielandtExistence

section SubSuperBoundsAndMinMax

variable {n : Type*} [Fintype n]

private lemma dotProduct_pos_of_pos_of_nonneg_ne_zero {w x : n → ℝ}
    (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0) :
    0 < w ⬝ᵥ x := by
  have hex : ∃ j, 0 < x j := by
    by_contra hall
    push Not at hall
    exact hx0 (funext fun j => le_antisymm (hall j) (hx j))
  obtain ⟨j, hj⟩ := hex
  rw [dotProduct]
  exact lt_of_lt_of_le (mul_pos (hw j) hj)
    (Finset.single_le_sum (fun i _ => mul_nonneg (le_of_lt (hw i)) (hx i)) (Finset.mem_univ j))

variable [DecidableEq n] [Nonempty n]

/-- Sub-eigenvector upper bound: if `A` is irreducible, `x ≥ 0` is nonzero, and `A *ᵥ x ≤ μ • x`,
then `perronRoot A ≤ μ`. -/
theorem perronRoot_le_of_mulVec_le_smul {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0) {μ : ℝ} (hμ : ∀ i, (A *ᵥ x) i ≤ μ * x i) :
    perronRoot A ≤ μ := by
  obtain ⟨w, hw_pos, hw_eig⟩ := exists_pos_left_eigenvector_of_isIrreducible hA
  have hwx : 0 < w ⬝ᵥ x := dotProduct_pos_of_pos_of_nonneg_ne_zero hw_pos hx hx0
  have hle : perronRoot A * (w ⬝ᵥ x) ≤ μ * (w ⬝ᵥ x) := by
    calc perronRoot A * (w ⬝ᵥ x)
        = (perronRoot A • w) ⬝ᵥ x := by rw [smul_dotProduct, smul_eq_mul]
      _ = (w ᵥ* A) ⬝ᵥ x := by rw [hw_eig]
      _ = w ⬝ᵥ (A *ᵥ x) := by rw [dotProduct_mulVec]
      _ ≤ w ⬝ᵥ (μ • x) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hμ i) (le_of_lt (hw_pos i))
      _ = μ * (w ⬝ᵥ x) := by rw [dotProduct_smul, smul_eq_mul]
  exact le_of_mul_le_mul_right hle hwx

/-- Strict sub-eigenvector upper bound: if `A` is irreducible, `x ≥ 0` is nonzero,
`A *ᵥ x ≤ μ • x`, and `A *ᵥ x ≠ μ • x`, then `perronRoot A < μ`. -/
theorem perronRoot_lt_of_mulVec_le_smul_ne {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0) {μ : ℝ}
    (hμ : ∀ i, (A *ᵥ x) i ≤ μ * x i) (hne : A *ᵥ x ≠ μ • x) :
    perronRoot A < μ := by
  obtain ⟨w, hw_pos, hw_eig⟩ := exists_pos_left_eigenvector_of_isIrreducible hA
  have hwx : 0 < w ⬝ᵥ x := dotProduct_pos_of_pos_of_nonneg_ne_zero hw_pos hx hx0
  have hex : ∃ j, (A *ᵥ x) j < μ * x j := by
    by_contra hall
    push Not at hall
    exact hne (funext fun j => le_antisymm (hμ j) (hall j))
  obtain ⟨j, hj⟩ := hex
  have hlt : perronRoot A * (w ⬝ᵥ x) < μ * (w ⬝ᵥ x) := by
    calc perronRoot A * (w ⬝ᵥ x)
        = (perronRoot A • w) ⬝ᵥ x := by rw [smul_dotProduct, smul_eq_mul]
      _ = (w ᵥ* A) ⬝ᵥ x := by rw [hw_eig]
      _ = w ⬝ᵥ (A *ᵥ x) := by rw [dotProduct_mulVec]
      _ < w ⬝ᵥ (μ • x) := Finset.sum_lt_sum
          (fun i _ => mul_le_mul_of_nonneg_left (hμ i) (le_of_lt (hw_pos i)))
          ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hj (hw_pos j)⟩
      _ = μ * (w ⬝ᵥ x) := by rw [dotProduct_smul, smul_eq_mul]
  exact lt_of_mul_lt_mul_right hlt (le_of_lt hwx)

/-- Super-eigenvector lower bound: if `A` is irreducible, `x ≥ 0` is nonzero, and
`μ • x ≤ A *ᵥ x`, then `μ ≤ perronRoot A`. -/
theorem le_perronRoot_of_smul_le_mulVec {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0) {μ : ℝ} (hμ : ∀ i, μ * x i ≤ (A *ᵥ x) i) :
    μ ≤ perronRoot A := by
  obtain ⟨w, hw_pos, hw_eig⟩ := exists_pos_left_eigenvector_of_isIrreducible hA
  have hwx : 0 < w ⬝ᵥ x := dotProduct_pos_of_pos_of_nonneg_ne_zero hw_pos hx hx0
  have hle : μ * (w ⬝ᵥ x) ≤ perronRoot A * (w ⬝ᵥ x) := by
    calc μ * (w ⬝ᵥ x)
        = w ⬝ᵥ (μ • x) := by rw [dotProduct_smul, smul_eq_mul]
      _ ≤ w ⬝ᵥ (A *ᵥ x) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hμ i) (le_of_lt (hw_pos i))
      _ = (w ᵥ* A) ⬝ᵥ x := by rw [dotProduct_mulVec]
      _ = (perronRoot A • w) ⬝ᵥ x := by rw [hw_eig]
      _ = perronRoot A * (w ⬝ᵥ x) := by rw [smul_dotProduct, smul_eq_mul]
  exact le_of_mul_le_mul_right hle hwx

/-- Strict super-eigenvector lower bound: if `A` is irreducible, `x ≥ 0` is nonzero,
`μ • x ≤ A *ᵥ x`, and `μ • x ≠ A *ᵥ x`, then `μ < perronRoot A`. -/
theorem lt_perronRoot_of_smul_le_mulVec_ne {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0) {μ : ℝ}
    (hμ : ∀ i, μ * x i ≤ (A *ᵥ x) i) (hne : μ • x ≠ A *ᵥ x) :
    μ < perronRoot A := by
  obtain ⟨w, hw_pos, hw_eig⟩ := exists_pos_left_eigenvector_of_isIrreducible hA
  have hwx : 0 < w ⬝ᵥ x := dotProduct_pos_of_pos_of_nonneg_ne_zero hw_pos hx hx0
  have hex : ∃ j, μ * x j < (A *ᵥ x) j := by
    by_contra hall
    push Not at hall
    exact hne (funext fun j => le_antisymm (hμ j) (hall j))
  obtain ⟨j, hj⟩ := hex
  have hlt : μ * (w ⬝ᵥ x) < perronRoot A * (w ⬝ᵥ x) := by
    calc μ * (w ⬝ᵥ x)
        = w ⬝ᵥ (μ • x) := by rw [dotProduct_smul, smul_eq_mul]
      _ < w ⬝ᵥ (A *ᵥ x) := Finset.sum_lt_sum
          (fun i _ => mul_le_mul_of_nonneg_left (hμ i) (le_of_lt (hw_pos i)))
          ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hj (hw_pos j)⟩
      _ = (w ᵥ* A) ⬝ᵥ x := by rw [dotProduct_mulVec]
      _ = (perronRoot A • w) ⬝ᵥ x := by rw [hw_eig]
      _ = perronRoot A * (w ⬝ᵥ x) := by rw [smul_dotProduct, smul_eq_mul]
  exact lt_of_mul_lt_mul_right hlt (le_of_lt hwx)

/-- Collatz–Wielandt sandwich inequality: for every strictly positive vector `x > 0`,
`min_i (A *ᵥ x) i / x i ≤ perronRoot A ≤ max_i (A *ᵥ x) i / x i`. -/
theorem collatzWielandt_bounds {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    {x : n → ℝ} (hx : ∀ i, 0 < x i) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => (A *ᵥ x) i / x i) ≤ perronRoot A ∧
      perronRoot A ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => (A *ᵥ x) i / x i) := by
  have hx_nn : ∀ i, 0 ≤ x i := fun i => le_of_lt (hx i)
  have hx0 : x ≠ 0 := by
    intro h0; obtain ⟨i₀⟩ := ‹Nonempty n›; have := hx i₀; simp [h0] at this
  constructor
  · refine le_perronRoot_of_smul_le_mulVec hA hx_nn hx0 fun i => ?_
    exact (le_div_iff₀ (hx i)).mp
      (Finset.inf'_le (f := fun j => (A *ᵥ x) j / x j) (Finset.mem_univ i))
  · refine perronRoot_le_of_mulVec_le_smul hA hx_nn hx0 fun i => ?_
    exact (div_le_iff₀ (hx i)).mp
      (Finset.le_sup' (f := fun j => (A *ᵥ x) j / x j) (Finset.mem_univ i))

/-- The **Collatz–Wielandt Min-Max Theorem** for an irreducible nonnegative matrix `A`:
`perronRoot A` equals both `sup_{x > 0} min_i (A *ᵥ x) i / x i` and
`inf_{x > 0} max_i (A *ᵥ x) i / x i` (with both extrema attained at the Perron eigenvector). -/
theorem collatzWielandt_minmax {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    perronRoot A =
        sSup ((fun x : n → ℝ => Finset.univ.inf' Finset.univ_nonempty (fun i => (A *ᵥ x) i / x i)) ''
          {x : n → ℝ | ∀ i, 0 < x i}) ∧
      perronRoot A =
        sInf ((fun x : n → ℝ => Finset.univ.sup' Finset.univ_nonempty (fun i => (A *ᵥ x) i / x i)) ''
          {x : n → ℝ | ∀ i, 0 < x i}) := by
  obtain ⟨v, hv_pos, hv_eig⟩ := exists_pos_eigenvector_of_isIrreducible hA
  have hrat_v : (fun i => (A *ᵥ v) i / v i) = fun _ => perronRoot A := by
    ext i
    rw [hv_eig, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (ne_of_gt (hv_pos i))]
  constructor
  · have hmem : perronRoot A ∈
        (fun x : n → ℝ => Finset.univ.inf' Finset.univ_nonempty (fun i => (A *ᵥ x) i / x i)) ''
          {x : n → ℝ | ∀ i, 0 < x i} :=
      ⟨v, hv_pos, by dsimp only; rw [hrat_v, Finset.inf'_const]⟩
    have hub : ∀ r ∈
        (fun x : n → ℝ => Finset.univ.inf' Finset.univ_nonempty (fun i => (A *ᵥ x) i / x i)) ''
          {x : n → ℝ | ∀ i, 0 < x i}, r ≤ perronRoot A := by
      rintro r ⟨x, hx_pos, rfl⟩
      exact (collatzWielandt_bounds hA hx_pos).1
    exact le_antisymm (le_csSup ⟨perronRoot A, hub⟩ hmem) (csSup_le ⟨perronRoot A, hmem⟩ hub)
  · have hmem : perronRoot A ∈
        (fun x : n → ℝ => Finset.univ.sup' Finset.univ_nonempty (fun i => (A *ᵥ x) i / x i)) ''
          {x : n → ℝ | ∀ i, 0 < x i} :=
      ⟨v, hv_pos, by dsimp only; rw [hrat_v, Finset.sup'_const]⟩
    have hlb : ∀ r ∈
        (fun x : n → ℝ => Finset.univ.sup' Finset.univ_nonempty (fun i => (A *ᵥ x) i / x i)) ''
          {x : n → ℝ | ∀ i, 0 < x i}, perronRoot A ≤ r := by
      rintro r ⟨x, hx_pos, rfl⟩
      exact (collatzWielandt_bounds hA hx_pos).2
    exact le_antisymm (le_csInf ⟨perronRoot A, hmem⟩ hlb) (csInf_le ⟨perronRoot A, hlb⟩ hmem)

/-- Every real eigenvector of an irreducible matrix `A` for the Perron root `perronRoot A` is a
scalar multiple of any fixed strictly positive Perron eigenvector `v`. -/
theorem eq_smul_of_mulVec_eq_perronRoot {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    {v : n → ℝ} (hv_pos : ∀ i, 0 < v i) (hv_eig : A *ᵥ v = perronRoot A • v)
    {x : n → ℝ} (hx_eig : A *ᵥ x = perronRoot A • x) :
    ∃ c : ℝ, x = c • v := by
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i => x i / v i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => x i / v i)
  let y : n → ℝ := x - c • v
  have hy_nn : ∀ i, 0 ≤ y i := by
    intro i
    have hle : c ≤ x i / v i := Finset.inf'_le (f := fun j => x j / v j) (Finset.mem_univ i)
    have := (le_div_iff₀ (hv_pos i)).mp hle
    simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hy_i₀ : y i₀ = 0 := by
    simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c, hi₀]
    rw [div_mul_cancel₀ _ (ne_of_gt (hv_pos i₀)), sub_self]
  have hy_eig : A *ᵥ y = perronRoot A • y := by
    dsimp only [y]
    rw [mulVec_sub, mulVec_smul, hx_eig, hv_eig, smul_sub, smul_comm]
  have hy0 : y = 0 := by
    by_contra hne
    have hpos := pos_of_mulVec_le_smul hA hy_nn hne
      (fun i => le_of_eq (by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hy_eig i)) i₀
    linarith
  exact ⟨c, sub_eq_zero.mp hy0⟩

/-- **Uniqueness of nonnegative eigenvectors**: for an irreducible matrix `A` and any strictly
positive Perron eigenvector `v`, every nonzero nonnegative eigenvector `x` of `A` (`A *ᵥ x = μ • x`)
has eigenvalue `μ = perronRoot A`, is a positive scalar multiple of `v`, and is therefore strictly
positive. -/
theorem eq_perronRoot_and_pos_smul_of_nonneg_eigenvector {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    {v : n → ℝ} (hv_pos : ∀ i, 0 < v i) (hv_eig : A *ᵥ v = perronRoot A • v)
    {x : n → ℝ} (hx_nn : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0) {μ : ℝ} (hx_eig : A *ᵥ x = μ • x) :
    μ = perronRoot A ∧ (∃ c : ℝ, 0 < c ∧ x = c • v) ∧ (∀ i, 0 < x i) := by
  have hμ_ge : perronRoot A ≤ μ :=
    perronRoot_le_of_mulVec_le_smul hA hx_nn hx0
      (fun i => le_of_eq (by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hx_eig i))
  have hμ_le : μ ≤ perronRoot A :=
    le_perronRoot_of_smul_le_mulVec hA hx_nn hx0
      (fun i => le_of_eq (by simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hx_eig i).symm))
  have hμ : μ = perronRoot A := le_antisymm hμ_le hμ_ge
  rw [hμ] at hx_eig
  obtain ⟨c, rfl⟩ := eq_smul_of_mulVec_eq_perronRoot hA hv_pos hv_eig hx_eig
  have hc_pos : 0 < c := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · obtain ⟨i₀⟩ := ‹Nonempty n›
      have h1 := hx_nn i₀
      have h2 : c * v i₀ < 0 := mul_neg_of_neg_of_pos hlt (hv_pos i₀)
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      linarith
    · exact hx0 (zero_smul ℝ v)
  exact ⟨hμ, ⟨c, hc_pos, rfl⟩, fun i => mul_pos hc_pos (hv_pos i)⟩

end SubSuperBoundsAndMinMax

end TruthMines.Core.LinearAlgebra.PerronFrobenius
