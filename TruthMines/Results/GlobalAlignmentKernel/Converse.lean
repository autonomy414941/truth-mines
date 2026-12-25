module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Positivity
public import TruthMines.Results.GlobalAlignmentKernel.PositiveDefinite

/-!
# Converse (2 → 3) and Complete PSD Characterization of the Global Alignment Kernel

This module proves the converse implication **(2 → 3)** — if `globalAlignmentKernel k` is positive
semidefinite on all constant words `constWord x m` (mixing arbitrary lengths in the same Gram
matrix), then `geomTransform k` is positive semidefinite on `α` — and assembles the complete
three-way equivalence theorem `globalAlignmentKernel_psd_equiv`.

The proof of **(2 → 3)** is completely elementary and avoids complex analysis or Hilbert-space
abstractions:
1. Using the discrete-derivative / hockey-stick algebra of binomial coefficients, finite linear
   combinations of `ℓ ↦ Nat.choose ℓ a` (`IsBinomComb`) are closed under pointwise multiplication
   and contain `1` and the truncated binomial expansion
   `truncBinom δ D ℓ = ∑_{j ≤ D} (-δ)^j C(ℓ, j)`.
2. Hypothesis (2) combined with Equation (2) (`hasSum_constWord`) yields Equation (3):
   `0 ≤ ∑' ℓ, (f ℓ)^2 * B ℓ` for every `IsBinomComb f`, where
   `B ℓ = ∑ i, ∑ j, c i * c j * h(x i, x j)^(ℓ + 1)`.
3. Choosing `δ = min (1 / 2) ((1 - r) / (4 * r))`, `β = 1 - δ`, so `(1 + δ)^2 * r < 1`, we prove
   by induction on `m : ℕ` that `0 ≤ ∑' ℓ, (f ℓ)^2 * β^(2 * m * ℓ) * B ℓ` for every `IsBinomComb f`,
   passing to the limit `D → ∞` on `f * truncBinom δ D` via dominated tail bounds.
4. Taking `f = 1` and sending `m → ∞` kills all `ℓ ≥ 1` terms and yields `0 ≤ B 0`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Filter Topology

namespace TruthMines.Results.GlobalAlignmentKernel

/-! ### Algebra of finite binomial combinations -/

/-- Hockey-stick identity: `∑_{j < ℓ} C(j, k) = C(ℓ, k + 1)`. -/
private lemma sum_range_choose_real (k ℓ : ℕ) :
    (∑ j ∈ Finset.range ℓ, (Nat.choose j k : ℝ)) = (Nat.choose ℓ (k + 1) : ℝ) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    ring

/-- Polynomial upper bound `C(ℓ, a) ≤ (ℓ + 1)^a` for all `ℓ, a : ℕ`. -/
private lemma nat_choose_le_succ_pow : ∀ (ℓ a : ℕ), Nat.choose ℓ a ≤ (ℓ + 1) ^ a
  | 0, 0 => by simp
  | 0, a + 1 => by simp
  | ℓ + 1, 0 => by simp
  | ℓ + 1, a + 1 => by
    rw [Nat.choose_succ_succ]
    have h1 := nat_choose_le_succ_pow ℓ a
    have h2 := nat_choose_le_succ_pow ℓ (a + 1)
    calc Nat.choose ℓ a + Nat.choose ℓ (a + 1)
        ≤ (ℓ + 1) ^ a + (ℓ + 1) ^ (a + 1) := Nat.add_le_add h1 h2
      _ = (ℓ + 2) * (ℓ + 1) ^ a := by rw [pow_succ']; ring
      _ ≤ (ℓ + 2) * (ℓ + 2) ^ a :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) a)
      _ = (ℓ + 2) ^ (a + 1) := by rw [pow_succ']

/-- Product of two binomial coefficients is a finite linear combination of binomial coefficients
of degree at most `a + b`. -/
private lemma choose_mul_choose_eq_sum :
    ∀ s a b : ℕ, a + b = s →
      ∃ c : ℕ → ℝ, ∀ ℓ : ℕ,
        (Nat.choose ℓ a : ℝ) * (Nat.choose ℓ b : ℝ) =
          ∑ k ∈ Finset.range (a + b + 1), c k * (Nat.choose ℓ k : ℝ) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b hab
    cases a with
    | zero =>
      refine ⟨fun k ↦ if k = b then 1 else 0, fun ℓ ↦ ?_⟩
      simp [Finset.mem_range]
    | succ a =>
      cases b with
      | zero =>
        refine ⟨fun k ↦ if k = a + 1 then 1 else 0, fun ℓ ↦ ?_⟩
        simp [Finset.mem_range]
      | succ b =>
        obtain ⟨c1, hc1⟩ := ih (a + (b + 1)) (by omega) a (b + 1) rfl
        obtain ⟨c2, hc2⟩ := ih ((a + 1) + b) (by omega) (a + 1) b rfl
        obtain ⟨c3, hc3⟩ := ih (a + b) (by omega) a b rfl
        let d : ℕ → ℝ := fun k ↦
          (if k ≤ a + b + 1 then c1 k else 0) +
          (if k ≤ a + b + 1 then c2 k else 0) +
          (if k ≤ a + b then c3 k else 0)
        have hstep : ∀ j : ℕ,
            (Nat.choose (j + 1) (a + 1) : ℝ) * (Nat.choose (j + 1) (b + 1) : ℝ) -
            (Nat.choose j (a + 1) : ℝ) * (Nat.choose j (b + 1) : ℝ) =
            ∑ k ∈ Finset.range (a + b + 2), d k * (Nat.choose j k : ℝ) := by
          intro j
          have hdiff :
              (Nat.choose (j + 1) (a + 1) : ℝ) * (Nat.choose (j + 1) (b + 1) : ℝ) -
              (Nat.choose j (a + 1) : ℝ) * (Nat.choose j (b + 1) : ℝ) =
              (Nat.choose j a : ℝ) * (Nat.choose j (b + 1) : ℝ) +
              (Nat.choose j (a + 1) : ℝ) * (Nat.choose j b : ℝ) +
              (Nat.choose j a : ℝ) * (Nat.choose j b : ℝ) := by
            rw [Nat.choose_succ_succ j a, Nat.choose_succ_succ j b]
            push_cast
            ring
          rw [hdiff, hc1 j, hc2 j, hc3 j]
          have heq1 : (∑ k ∈ Finset.range (a + (b + 1) + 1), c1 k * (Nat.choose j k : ℝ)) =
              ∑ k ∈ Finset.range (a + b + 2),
                (if k ≤ a + b + 1 then c1 k else 0) * (Nat.choose j k : ℝ) := by
            have hr : a + (b + 1) + 1 = a + b + 2 := by omega
            rw [hr]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk' : k ≤ a + b + 1 := by simp only [Finset.mem_range] at hk; omega
            simp [hk']
          have heq2 : (∑ k ∈ Finset.range (a + 1 + b + 1), c2 k * (Nat.choose j k : ℝ)) =
              ∑ k ∈ Finset.range (a + b + 2),
                (if k ≤ a + b + 1 then c2 k else 0) * (Nat.choose j k : ℝ) := by
            have hr : a + 1 + b + 1 = a + b + 2 := by omega
            rw [hr]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk' : k ≤ a + b + 1 := by simp only [Finset.mem_range] at hk; omega
            simp [hk']
          have heq3 : (∑ k ∈ Finset.range (a + b + 1), c3 k * (Nat.choose j k : ℝ)) =
              ∑ k ∈ Finset.range (a + b + 2),
                (if k ≤ a + b then c3 k else 0) * (Nat.choose j k : ℝ) := by
            symm
            rw [Finset.sum_range_succ]
            have hlast : (if a + b + 1 ≤ a + b then c3 (a + b + 1) else 0) *
                (Nat.choose j (a + b + 1) : ℝ) = 0 := by simp
            rw [hlast, add_zero]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk' : k ≤ a + b := by simp only [Finset.mem_range] at hk; omega
            simp [hk']
          rw [heq1, heq2, heq3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [d]; ring
        refine ⟨fun k ↦ match k with | 0 => 0 | k + 1 => d k, fun ℓ ↦ ?_⟩
        have htele : (Nat.choose ℓ (a + 1) : ℝ) * (Nat.choose ℓ (b + 1) : ℝ) =
            ∑ j ∈ Finset.range ℓ,
              ((Nat.choose (j + 1) (a + 1) : ℝ) * (Nat.choose (j + 1) (b + 1) : ℝ) -
               (Nat.choose j (a + 1) : ℝ) * (Nat.choose j (b + 1) : ℝ)) := by
          induction ℓ with
          | zero => simp
          | succ ℓ ihℓ =>
            rw [Finset.sum_range_succ, ← ihℓ]
            ring
        rw [htele]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        have hr : a + 1 + (b + 1) + 1 = (a + b + 2) + 1 := by omega
        conv_rhs => rw [hr, Finset.sum_range_succ']
        simp only [zero_mul, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum, sum_range_choose_real]

/-- Predicate that a sequence `f : ℕ → ℝ` is a finite linear combination of binomial coefficients
`ℓ ↦ C(ℓ, a)`. -/
private def IsBinomComb (f : ℕ → ℝ) : Prop :=
  ∃ (d : ℕ) (b : ℕ → ℝ), ∀ ℓ : ℕ, f ℓ = ∑ a ∈ Finset.range (d + 1), b a * (Nat.choose ℓ a : ℝ)

private lemma isBinomComb_one : IsBinomComb (fun _ ↦ 1) :=
  ⟨0, fun _ ↦ 1, fun ℓ ↦ by simp⟩

private lemma isBinomComb_mul {f g : ℕ → ℝ} (hf : IsBinomComb f) (hg : IsBinomComb g) :
    IsBinomComb (fun ℓ ↦ f ℓ * g ℓ) := by
  rcases hf with ⟨df, bf, hbf⟩
  rcases hg with ⟨dg, bg, hbg⟩
  have hprod : ∀ a b : ℕ, ∃ c : ℕ → ℝ, ∀ ℓ : ℕ,
      (Nat.choose ℓ a : ℝ) * (Nat.choose ℓ b : ℝ) =
        ∑ k ∈ Finset.range (a + b + 1), c k * (Nat.choose ℓ k : ℝ) :=
    fun a b ↦ choose_mul_choose_eq_sum (a + b) a b rfl
  choose C hC using hprod
  refine ⟨df + dg, fun k ↦
    ∑ a ∈ Finset.range (df + 1), ∑ b ∈ Finset.range (dg + 1),
      bf a * bg b * (if k ≤ a + b then C a b k else 0), fun ℓ ↦ ?_⟩
  dsimp only
  rw [hbf ℓ, hbg ℓ, Finset.sum_mul]
  have h1 : ∀ a ∈ Finset.range (df + 1),
      (bf a * (Nat.choose ℓ a : ℝ)) * (∑ b ∈ Finset.range (dg + 1), bg b * (Nat.choose ℓ b : ℝ)) =
      ∑ b ∈ Finset.range (dg + 1), ∑ k ∈ Finset.range (df + dg + 1),
        (bf a * bg b * (if k ≤ a + b then C a b k else 0)) * (Nat.choose ℓ k : ℝ) := by
    intro a ha
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have ha' : a ≤ df := by simp only [Finset.mem_range] at ha; omega
    have hb' : b ≤ dg := by simp only [Finset.mem_range] at hb; omega
    have hext : (Nat.choose ℓ a : ℝ) * (Nat.choose ℓ b : ℝ) =
        ∑ k ∈ Finset.range (df + dg + 1),
          (if k ≤ a + b then C a b k else 0) * (Nat.choose ℓ k : ℝ) := by
      rw [hC a b ℓ]
      calc (∑ k ∈ Finset.range (a + b + 1), C a b k * (Nat.choose ℓ k : ℝ))
          = ∑ k ∈ Finset.range (a + b + 1),
              (if k ≤ a + b then C a b k else 0) * (Nat.choose ℓ k : ℝ) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hle : k ≤ a + b := by simp only [Finset.mem_range] at hk; omega
            simp [hle]
        _ = ∑ k ∈ Finset.range (df + dg + 1),
              (if k ≤ a + b then C a b k else 0) * (Nat.choose ℓ k : ℝ) := by
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
            have hgt : ¬ k ≤ a + b := by simp only [Finset.mem_range] at hk; omega
            simp [hgt]
    calc (bf a * (Nat.choose ℓ a : ℝ)) * (bg b * (Nat.choose ℓ b : ℝ))
        = (bf a * bg b) * ((Nat.choose ℓ a : ℝ) * (Nat.choose ℓ b : ℝ)) := by ring
      _ = (bf a * bg b) * ∑ k ∈ Finset.range (df + dg + 1),
            (if k ≤ a + b then C a b k else 0) * (Nat.choose ℓ k : ℝ) := by rw [hext]
      _ = ∑ k ∈ Finset.range (df + dg + 1),
            (bf a * bg b * (if k ≤ a + b then C a b k else 0)) * (Nat.choose ℓ k : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_congr rfl h1]
  have hswap1 :
      (∑ a ∈ Finset.range (df + 1), ∑ b ∈ Finset.range (dg + 1),
        ∑ k ∈ Finset.range (df + dg + 1),
          (bf a * bg b * (if k ≤ a + b then C a b k else 0)) * (Nat.choose ℓ k : ℝ)) =
      ∑ k ∈ Finset.range (df + dg + 1), ∑ a ∈ Finset.range (df + 1), ∑ b ∈ Finset.range (dg + 1),
        (bf a * bg b * (if k ≤ a + b then C a b k else 0)) * (Nat.choose ℓ k : ℝ) := by
    calc _ = ∑ a ∈ Finset.range (df + 1), ∑ k ∈ Finset.range (df + dg + 1),
               ∑ b ∈ Finset.range (dg + 1),
                 (bf a * bg b * (if k ≤ a + b then C a b k else 0)) * (Nat.choose ℓ k : ℝ) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul]

/-- Every `IsBinomComb f` obeys a polynomial bound `|f ℓ| ≤ K * (ℓ + 1)^d`. -/
private lemma isBinomComb_poly_bound {f : ℕ → ℝ} (hf : IsBinomComb f) :
    ∃ (d : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ ℓ : ℕ, |f ℓ| ≤ K * ((ℓ : ℝ) + 1) ^ d := by
  rcases hf with ⟨d, b, hb⟩
  refine ⟨d, ∑ a ∈ Finset.range (d + 1), |b a|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun ℓ ↦ ?_⟩
  rw [hb ℓ, Finset.sum_mul]
  calc |∑ a ∈ Finset.range (d + 1), b a * (Nat.choose ℓ a : ℝ)|
      ≤ ∑ a ∈ Finset.range (d + 1), |b a * (Nat.choose ℓ a : ℝ)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ a ∈ Finset.range (d + 1), |b a| * ((ℓ : ℝ) + 1) ^ d := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have ha' : a ≤ d := by simp only [Finset.mem_range] at ha; omega
        rw [abs_mul, abs_of_nonneg (a := (Nat.choose ℓ a : ℝ)) (Nat.cast_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h1 : (Nat.choose ℓ a : ℝ) ≤ ((ℓ : ℝ) + 1) ^ a := by
          exact_mod_cast nat_choose_le_succ_pow ℓ a
        have h2 : ((ℓ : ℝ) + 1) ^ a ≤ ((ℓ : ℝ) + 1) ^ d :=
          pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]) ha'
        exact le_trans h1 h2

/-! ### Truncated binomial expansion `truncBinom δ D` -/

/-- Truncated binomial series `∑_{j ≤ D} (-δ)^j C(ℓ, j)` approximating `(1 - δ)^ℓ`. -/
private def truncBinom (δ : ℝ) (D ℓ : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (D + 1), (-δ) ^ j * (Nat.choose ℓ j : ℝ)

private lemma isBinomComb_truncBinom (δ : ℝ) (D : ℕ) : IsBinomComb (truncBinom δ D) :=
  ⟨D, fun j ↦ (-δ) ^ j, fun _ ↦ rfl⟩

private lemma truncBinom_eq_pow_of_le (δ : ℝ) {D ℓ : ℕ} (hℓ : ℓ ≤ D) :
    truncBinom δ D ℓ = (1 - δ) ^ ℓ := by
  unfold truncBinom
  have hsub : (∑ j ∈ Finset.range (ℓ + 1), (-δ) ^ j * (Nat.choose ℓ j : ℝ)) =
      ∑ j ∈ Finset.range (D + 1), (-δ) ^ j * (Nat.choose ℓ j : ℝ) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_
    have hgt : ℓ < j := by simp only [Finset.mem_range] at hj; omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  rw [← hsub]
  have hbin := add_pow (-δ) (1 : ℝ) ℓ
  have h1 : (-δ + 1 : ℝ) = 1 - δ := by ring
  rw [h1] at hbin
  rw [hbin]
  refine Finset.sum_congr rfl fun j _ ↦ by simp

private lemma abs_truncBinom_le {δ : ℝ} (hδ : 0 ≤ δ) (D ℓ : ℕ) :
    |truncBinom δ D ℓ| ≤ (1 + δ) ^ ℓ := by
  unfold truncBinom
  calc |∑ j ∈ Finset.range (D + 1), (-δ) ^ j * (Nat.choose ℓ j : ℝ)|
      ≤ ∑ j ∈ Finset.range (D + 1), |(-δ) ^ j * (Nat.choose ℓ j : ℝ)| :=
        Finset.abs_sum_le_sum_abs ..
    _ = ∑ j ∈ Finset.range (D + 1), δ ^ j * (Nat.choose ℓ j : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg hδ, abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ∑ j ∈ Finset.range (max D ℓ + 1), δ ^ j * (Nat.choose ℓ j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ ↦ mul_nonneg (pow_nonneg hδ _) (Nat.cast_nonneg _))
    _ = ∑ j ∈ Finset.range (ℓ + 1), δ ^ j * (Nat.choose ℓ j : ℝ) := by
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_).symm
        have hgt : ℓ < j := by simp only [Finset.mem_range] at hj; omega
        simp [Nat.choose_eq_zero_of_lt hgt]
    _ = (1 + δ) ^ ℓ := by
        have hbin := add_pow δ (1 : ℝ) ℓ
        have h1 : (δ + 1 : ℝ) = 1 + δ := by ring
        rw [h1] at hbin
        rw [hbin]
        refine Finset.sum_congr rfl fun j _ ↦ by simp

/-! ### Summability and tail-vanishing helpers -/

private lemma summable_succ_pow_mul_geom {d : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun ℓ : ℕ ↦ ((ℓ : ℝ) + 1) ^ (2 * d) * q ^ ℓ) := by
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · refine summable_of_ne_finset_zero (s := {0}) fun ℓ hℓ ↦ ?_
    have hne : ℓ ≠ 0 := by simpa using hℓ
    simp [zero_pow hne]
  · have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
    have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ (2 * d) * q ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one (2 * d) hnorm
    have hshift : Summable (fun ℓ : ℕ ↦ ((ℓ + 1 : ℕ) : ℝ) ^ (2 * d) * q ^ (ℓ + 1)) :=
      (summable_nat_add_iff 1).mpr hbase
    have hscaled := hshift.mul_left q⁻¹
    refine hscaled.congr fun ℓ ↦ ?_
    have hqne : q ≠ 0 := ne_of_gt hqpos
    push_cast
    rw [pow_succ]
    calc q⁻¹ * (((ℓ : ℝ) + 1) ^ (2 * d) * (q ^ ℓ * q))
        = (q⁻¹ * q) * (((ℓ : ℝ) + 1) ^ (2 * d) * q ^ ℓ) := by ring
      _ = ((ℓ : ℝ) + 1) ^ (2 * d) * q ^ ℓ := by rw [inv_mul_cancel₀ hqne, one_mul]

private lemma tsum_ite_ge_eq_sub {U : ℕ → ℝ} (hU : Summable U) (M : ℕ) :
    (∑' ℓ : ℕ, if ℓ < M then (0 : ℝ) else U ℓ) =
      (∑' ℓ : ℕ, U ℓ) - ∑ ℓ ∈ Finset.range M, U ℓ := by
  have hfin : HasSum (fun ℓ : ℕ ↦ if ℓ < M then U ℓ else 0) (∑ ℓ ∈ Finset.range M, U ℓ) := by
    have hsum_eq : ∑ ℓ ∈ Finset.range M, (if ℓ < M then U ℓ else 0) =
        ∑ ℓ ∈ Finset.range M, U ℓ :=
      Finset.sum_congr rfl fun ℓ hℓ ↦ by simp [Finset.mem_range.mp hℓ]
    rw [← hsum_eq]
    exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ ↦ by simp [Finset.mem_range.not.mp hℓ]
  have hsum_tail : Summable (fun ℓ : ℕ ↦ if ℓ < M then (0 : ℝ) else U ℓ) := by
    have hsub := hU.sub hfin.summable
    refine hsub.congr fun ℓ ↦ ?_
    by_cases h : ℓ < M <;> simp [h]
  have hadd : (∑' ℓ : ℕ, if ℓ < M then U ℓ else 0) +
      (∑' ℓ : ℕ, if ℓ < M then (0 : ℝ) else U ℓ) = ∑' ℓ : ℕ, U ℓ := by
    rw [← hfin.summable.tsum_add hsum_tail]
    congr 1
    funext ℓ
    by_cases h : ℓ < M <;> simp [h]
  rw [hfin.tsum_eq] at hadd
  linarith

/-! ### Converse **(2 → 3)** and Complete Equivalence Theorem -/

/-- **(2 → 3)**: If `globalAlignmentKernel k` is PSD on all constant words (mixing lengths), then
the geometric-divisibility transform `geomTransform k` is PSD on `α`. -/
theorem isKernelPSD_geomTransform_of_constWord
    {α : Type*} {k : α → α → ℝ} (hk : IsLocalKernel k)
    (hconst : IsKernelPSD (fun p q : α × ℕ ↦
      globalAlignmentKernel k (constWord p.1 p.2) (constWord q.1 q.2))) :
    IsKernelPSD (geomTransform k) := by
  refine ⟨geomTransform_symm hk, fun N x c ↦ ?_⟩
  cases N with
  | zero => simp
  | succ N =>
    let h := geomTransform k
    let B : ℕ → ℝ := fun ℓ ↦
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), c i * c j * (h (x i) (x j)) ^ (ℓ + 1)
    -- Uniform entrywise upper bound `r = (1 + max_{i,j} h(x_i, x_j)) / 2 ∈ [1/2, 1)`.
    let pairs : Finset (Fin (N + 1) × Fin (N + 1)) := Finset.univ
    have hpairs_ne : pairs.Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
    let M : ℝ := pairs.sup' hpairs_ne (fun p ↦ h (x p.1) (x p.2))
    have hM_ge : ∀ i j : Fin (N + 1), h (x i) (x j) ≤ M :=
      fun i j ↦ Finset.le_sup' (f := fun p : Fin (N + 1) × Fin (N + 1) ↦ h (x p.1) (x p.2))
        (Finset.mem_univ (i, j))
    have hM_nn : 0 ≤ M := le_trans (geomTransform_nonneg hk (x 0) (x 0)) (hM_ge 0 0)
    have hM_lt : M < 1 := by
      rw [Finset.sup'_lt_iff]
      intro p _
      exact geomTransform_lt_one hk (x p.1) (x p.2)
    let r : ℝ := (1 + M) / 2
    have hr_half : (1 / 2 : ℝ) ≤ r := by dsimp only [r]; linarith
    have hr_pos : 0 < r := by linarith
    have hr_lt : r < 1 := by dsimp only [r]; linarith
    have hh_le_r : ∀ i j : Fin (N + 1), h (x i) (x j) ≤ r := fun i j ↦ by
      have := hM_ge i j; dsimp only [r]; linarith
    let C : ℝ := (∑ i : Fin (N + 1), |c i|) ^ 2
    have hC_nn : 0 ≤ C := sq_nonneg _
    have hB_bound : ∀ ℓ : ℕ, |B ℓ| ≤ C * r ^ ℓ := by
      intro ℓ
      dsimp only [B, C]
      calc |∑ i : Fin (N + 1), ∑ j : Fin (N + 1), c i * c j * (h (x i) (x j)) ^ (ℓ + 1)|
          ≤ ∑ i : Fin (N + 1), |∑ j : Fin (N + 1), c i * c j * (h (x i) (x j)) ^ (ℓ + 1)| :=
            Finset.abs_sum_le_sum_abs ..
        _ ≤ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), |c i * c j * (h (x i) (x j)) ^ (ℓ + 1)| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs ..
        _ ≤ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (|c i| * |c j|) * r ^ ℓ := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (geomTransform_nonneg hk _ _)]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            have h1 : (h (x i) (x j)) ^ (ℓ + 1) ≤ r ^ (ℓ + 1) :=
              pow_le_pow_left₀ (geomTransform_nonneg hk _ _) (hh_le_r i j) _
            have h2 : r ^ (ℓ + 1) ≤ r ^ ℓ := by
              rw [pow_succ]
              nlinarith [pow_nonneg (le_of_lt hr_pos) ℓ]
            exact le_trans h1 h2
        _ = (∑ i : Fin (N + 1), |c i|) ^ 2 * r ^ ℓ := by
            rw [sq, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
    -- Step 1 (Equation 3): `0 ≤ ∑' ℓ, (f ℓ)^2 * B ℓ` for every `IsBinomComb f`.
    have heq3 : ∀ f : ℕ → ℝ, IsBinomComb f → 0 ≤ ∑' ℓ : ℕ, (f ℓ) ^ 2 * B ℓ := by
      intro f ⟨d, b, hb⟩
      let idx := Fin (N + 1) × Fin (d + 1)
      let e : idx ≃ Fin (Fintype.card idx) := Fintype.equivFin idx
      have hquad_nn : 0 ≤ ∑ p : idx, ∑ q : idx,
          (c p.1 * b p.2.val) * (c q.1 * b q.2.val) *
            globalAlignmentKernel k (constWord (x p.1) p.2.val) (constWord (x q.1) q.2.val) := by
        have h0 := hconst.2 (Fintype.card idx)
          (fun t ↦ (x (e.symm t).1, (e.symm t).2.val))
          (fun t ↦ c (e.symm t).1 * b (e.symm t).2.val)
        have hsum_eq :
            (∑ t : Fin (Fintype.card idx), ∑ s : Fin (Fintype.card idx),
              (c (e.symm t).1 * b (e.symm t).2.val) * (c (e.symm s).1 * b (e.symm s).2.val) *
                globalAlignmentKernel k (constWord (x (e.symm t).1) (e.symm t).2.val)
                  (constWord (x (e.symm s).1) (e.symm s).2.val)) =
            ∑ p : idx, ∑ q : idx,
              (c p.1 * b p.2.val) * (c q.1 * b q.2.val) *
                globalAlignmentKernel k (constWord (x p.1) p.2.val) (constWord (x q.1) q.2.val) := by
          rw [← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Equiv.sum_comp e]
          simp
        rw [← hsum_eq]
        exact h0
      have hhas : HasSum
          (fun ℓ : ℕ ↦ ∑ p : idx, ∑ q : idx,
            (c p.1 * b p.2.val) * (c q.1 * b q.2.val) *
              ((Nat.choose ℓ p.2.val : ℝ) * (Nat.choose ℓ q.2.val : ℝ) *
                (h (x p.1) (x q.1)) ^ (ℓ + 1)))
          (∑ p : idx, ∑ q : idx,
            (c p.1 * b p.2.val) * (c q.1 * b q.2.val) *
              globalAlignmentKernel k (constWord (x p.1) p.2.val) (constWord (x q.1) q.2.val)) := by
        refine hasSum_sum fun p _ ↦ hasSum_sum fun q _ ↦ ?_
        exact (hasSum_constWord hk (x p.1) (x q.1) p.2.val q.2.val).mul_left _
      have hterm_eq : ∀ ℓ : ℕ,
          (∑ p : idx, ∑ q : idx,
            (c p.1 * b p.2.val) * (c q.1 * b q.2.val) *
              ((Nat.choose ℓ p.2.val : ℝ) * (Nat.choose ℓ q.2.val : ℝ) *
                (h (x p.1) (x q.1)) ^ (ℓ + 1))) =
          (f ℓ) ^ 2 * B ℓ := by
        intro ℓ
        have hf_fin : (∑ a : Fin (d + 1), b a.val * (Nat.choose ℓ a.val : ℝ)) = f ℓ := by
          rw [hb ℓ, Fin.sum_univ_eq_sum_range (fun a ↦ b a * (Nat.choose ℓ a : ℝ))]
        dsimp only [idx]
        simp_rw [Fintype.sum_prod_type]
        calc (∑ i : Fin (N + 1), ∑ a : Fin (d + 1), ∑ j : Fin (N + 1), ∑ a' : Fin (d + 1),
                (c i * b a.val) * (c j * b a'.val) *
                  ((Nat.choose ℓ a.val : ℝ) * (Nat.choose ℓ a'.val : ℝ) *
                    (h (x i) (x j)) ^ (ℓ + 1)))
            = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
                ∑ a : Fin (d + 1), ∑ a' : Fin (d + 1),
                  (b a.val * (Nat.choose ℓ a.val : ℝ)) * (b a'.val * (Nat.choose ℓ a'.val : ℝ)) *
                    (c i * c j * (h (x i) (x j)) ^ (ℓ + 1)) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦
                  Finset.sum_congr rfl fun a' _ ↦ by ring
          _ = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
                (f ℓ) ^ 2 * (c i * c j * (h (x i) (x j)) ^ (ℓ + 1)) := by
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                have hinner : (∑ a : Fin (d + 1), ∑ a' : Fin (d + 1),
                    (b a.val * (Nat.choose ℓ a.val : ℝ)) * (b a'.val * (Nat.choose ℓ a'.val : ℝ)) *
                      (c i * c j * (h (x i) (x j)) ^ (ℓ + 1))) =
                    (∑ a : Fin (d + 1), (b a.val * (Nat.choose ℓ a.val : ℝ)) *
                      (∑ a' : Fin (d + 1), b a'.val * (Nat.choose ℓ a'.val : ℝ))) *
                      (c i * c j * (h (x i) (x j)) ^ (ℓ + 1)) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
                rw [hinner, hf_fin, ← Finset.sum_mul, hf_fin, sq]
          _ = (f ℓ) ^ 2 * B ℓ := by
                dsimp only [B]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
      have hhas' : HasSum (fun ℓ : ℕ ↦ (f ℓ) ^ 2 * B ℓ) _ :=
        hhas.congr_fun fun ℓ ↦ (hterm_eq ℓ).symm
      rw [hhas'.tsum_eq]
      exact hquad_nn
    -- Step 2: Geometric damping parameter `δ`, `β = 1 - δ`, and contracted radius `ρ = (1+δ)^2 r < 1`.
    let δ : ℝ := min (1 / 2) ((1 - r) / (4 * r))
    have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by linarith))
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_ratio : δ ≤ (1 - r) / (4 * r) := min_le_right _ _
    let β : ℝ := 1 - δ
    have hβ_pos : 0 < β := by dsimp only [β]; linarith
    have hβ_lt_one : β < 1 := by dsimp only [β]; linarith
    let ρ : ℝ := (1 + δ) ^ 2 * r
    have hρ_nn : 0 ≤ ρ := mul_nonneg (sq_nonneg _) (le_of_lt hr_pos)
    have hρ_lt_one : ρ < 1 := by
      have h1 : 4 * r * δ ≤ 1 - r := by
        have h4r : 0 < 4 * r := by linarith
        have := (le_div_iff₀ h4r).mp hδ_le_ratio
        linarith
      have h2 : δ ^ 2 ≤ δ / 2 := by nlinarith
      have h3 : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith
      dsimp only [ρ]
      nlinarith
    -- Helper: summability of `(f ℓ)^2 * β^(2*m*ℓ) * B ℓ` for any `IsBinomComb f` and `m : ℕ`.
    have hsumm_term : ∀ (m : ℕ) (f : ℕ → ℝ), IsBinomComb f →
        Summable (fun ℓ : ℕ ↦ (f ℓ) ^ 2 * β ^ (2 * m * ℓ) * B ℓ) := by
      intro m f hf
      obtain ⟨d, K, hK_nn, hK⟩ := isBinomComb_poly_bound hf
      have hdom : Summable (fun ℓ : ℕ ↦ (K ^ 2 * C) * (((ℓ : ℝ) + 1) ^ (2 * d) * r ^ ℓ)) :=
        (summable_succ_pow_mul_geom (le_of_lt hr_pos) hr_lt).mul_left (K ^ 2 * C)
      refine Summable.of_norm_bounded hdom fun ℓ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (pow_nonneg (le_of_lt hβ_pos) _)]
      have hf2 : (f ℓ) ^ 2 ≤ K ^ 2 * ((ℓ : ℝ) + 1) ^ (2 * d) := by
        have h1 := hK ℓ
        have hsq : |f ℓ| ^ 2 ≤ (K * ((ℓ : ℝ) + 1) ^ d) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, mul_pow, ← pow_mul, mul_comm d 2] at hsq
        exact hsq
      have hβ_le : β ^ (2 * m * ℓ) ≤ 1 := pow_le_one₀ (le_of_lt hβ_pos) (le_of_lt hβ_lt_one)
      have hB := hB_bound ℓ
      calc (f ℓ) ^ 2 * β ^ (2 * m * ℓ) * |B ℓ|
          ≤ (K ^ 2 * ((ℓ : ℝ) + 1) ^ (2 * d)) * 1 * (C * r ^ ℓ) := by
            have h12 : (f ℓ) ^ 2 * β ^ (2 * m * ℓ) ≤ (K ^ 2 * ((ℓ : ℝ) + 1) ^ (2 * d)) * 1 :=
              mul_le_mul hf2 hβ_le (pow_nonneg (le_of_lt hβ_pos) _)
                (mul_nonneg (sq_nonneg _) (pow_nonneg (by positivity) _))
            exact mul_le_mul h12 hB (abs_nonneg _)
              (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by positivity) _)) zero_le_one)
        _ = (K ^ 2 * C) * (((ℓ : ℝ) + 1) ^ (2 * d) * r ^ ℓ) := by ring
    -- Step 3: Inductive damping `∀ m f, IsBinomComb f → 0 ≤ ∑' ℓ, (f ℓ)^2 * β^(2*m*ℓ) * B ℓ`.
    have hind : ∀ m : ℕ, ∀ f : ℕ → ℝ, IsBinomComb f →
        0 ≤ ∑' ℓ : ℕ, (f ℓ) ^ 2 * β ^ (2 * m * ℓ) * B ℓ := by
      intro m
      induction m with
      | zero =>
        intro f hf
        simpa using heq3 f hf
      | succ m ih =>
        intro f hf
        obtain ⟨d, K, hK_nn, hK⟩ := isBinomComb_poly_bound hf
        let T : ℝ := ∑' ℓ : ℕ, (f ℓ) ^ 2 * β ^ (2 * (m + 1) * ℓ) * B ℓ
        let U : ℕ → ℝ := fun ℓ ↦ (2 * K ^ 2 * C) * (((ℓ : ℝ) + 1) ^ (2 * d) * ρ ^ ℓ)
        have hU_nn : ∀ ℓ : ℕ, 0 ≤ U ℓ := fun ℓ ↦ by
          dsimp only [U]
          exact mul_nonneg (by positivity)
            (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg hρ_nn _))
        have hU_summ : Summable U :=
          (summable_succ_pow_mul_geom hρ_nn hρ_lt_one).mul_left (2 * K ^ 2 * C)
        have hle_tail : ∀ D : ℕ, 0 ≤ T + ((∑' ℓ, U ℓ) - ∑ ℓ ∈ Finset.range (D + 1), U ℓ) := by
          intro D
          let gD : ℕ → ℝ := fun ℓ ↦ f ℓ * truncBinom δ D ℓ
          have hgD : IsBinomComb gD := isBinomComb_mul hf (isBinomComb_truncBinom δ D)
          have hSD_nn : 0 ≤ ∑' ℓ : ℕ, (gD ℓ) ^ 2 * β ^ (2 * m * ℓ) * B ℓ := ih gD hgD
          have hsumm_gD := hsumm_term m gD hgD
          have hsumm_T := hsumm_term (m + 1) f hf
          let diff : ℕ → ℝ := fun ℓ ↦
            (gD ℓ) ^ 2 * β ^ (2 * m * ℓ) * B ℓ - (f ℓ) ^ 2 * β ^ (2 * (m + 1) * ℓ) * B ℓ
          have hdiff_eq : (∑' ℓ : ℕ, (gD ℓ) ^ 2 * β ^ (2 * m * ℓ) * B ℓ) - T = ∑' ℓ, diff ℓ :=
            (hsumm_gD.tsum_sub hsumm_T).symm
          have htail_summ : Summable (fun ℓ : ℕ ↦ if ℓ < D + 1 then (0 : ℝ) else U ℓ) := by
            have hfin : Summable (fun ℓ : ℕ ↦ if ℓ < D + 1 then U ℓ else 0) := by
              refine summable_of_ne_finset_zero (s := Finset.range (D + 1)) fun ℓ hℓ ↦ ?_
              have hge : ¬ ℓ < D + 1 := by simpa [Finset.mem_range] using hℓ
              simp [hge]
            refine (hU_summ.sub hfin).congr fun ℓ ↦ ?_
            by_cases h : ℓ < D + 1 <;> simp [h]
          have hdiff_le : ∀ ℓ : ℕ, diff ℓ ≤ (if ℓ < D + 1 then (0 : ℝ) else U ℓ) := by
            intro ℓ
            by_cases hlt : ℓ < D + 1
            · have hℓD : ℓ ≤ D := by omega
              have htr : truncBinom δ D ℓ = β ^ ℓ := truncBinom_eq_pow_of_le δ hℓD
              have hzero : diff ℓ = 0 := by
                dsimp only [diff, gD]
                rw [htr, mul_pow, ← pow_mul]
                have hpow : β ^ (ℓ * 2) * β ^ (2 * m * ℓ) = β ^ (2 * (m + 1) * ℓ) := by
                  rw [← pow_add]
                  congr 1
                  ring
                calc (f ℓ) ^ 2 * β ^ (ℓ * 2) * β ^ (2 * m * ℓ) * B ℓ -
                      (f ℓ) ^ 2 * β ^ (2 * (m + 1) * ℓ) * B ℓ
                    = (f ℓ) ^ 2 * (β ^ (ℓ * 2) * β ^ (2 * m * ℓ)) * B ℓ -
                      (f ℓ) ^ 2 * β ^ (2 * (m + 1) * ℓ) * B ℓ := by ring
                  _ = 0 := by rw [hpow]; ring
              simp [hlt, hzero]
            · simp only [hlt, ↓reduceIte]
              refine le_trans (le_abs_self _) ?_
              dsimp only [diff, gD, U]
              have hfac : (f ℓ * truncBinom δ D ℓ) ^ 2 * β ^ (2 * m * ℓ) * B ℓ -
                  (f ℓ) ^ 2 * β ^ (2 * (m + 1) * ℓ) * B ℓ =
                  (f ℓ) ^ 2 * β ^ (2 * m * ℓ) *
                    ((truncBinom δ D ℓ) ^ 2 - β ^ (2 * ℓ)) * B ℓ := by
                have hexp : 2 * (m + 1) * ℓ = 2 * m * ℓ + 2 * ℓ := by ring
                rw [hexp, pow_add]
                ring
              rw [hfac, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
                abs_of_nonneg (pow_nonneg (le_of_lt hβ_pos) _)]
              have hf2 : (f ℓ) ^ 2 ≤ K ^ 2 * ((ℓ : ℝ) + 1) ^ (2 * d) := by
                have hsq : |f ℓ| ^ 2 ≤ (K * ((ℓ : ℝ) + 1) ^ d) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) (hK ℓ) 2
                rw [sq_abs, mul_pow, ← pow_mul, mul_comm d 2] at hsq
                exact hsq
              have hβ_le : β ^ (2 * m * ℓ) ≤ 1 :=
                pow_le_one₀ (le_of_lt hβ_pos) (le_of_lt hβ_lt_one)
              have htr2 : |(truncBinom δ D ℓ) ^ 2 - β ^ (2 * ℓ)| ≤ 2 * ((1 + δ) ^ 2) ^ ℓ := by
                have h1 : (truncBinom δ D ℓ) ^ 2 ≤ ((1 + δ) ^ 2) ^ ℓ := by
                  have habs := abs_truncBinom_le (le_of_lt hδ_pos) D ℓ
                  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
                  rw [sq_abs, ← pow_mul, mul_comm ℓ 2, pow_mul] at hsq
                  exact hsq
                have h2 : β ^ (2 * ℓ) ≤ ((1 + δ) ^ 2) ^ ℓ := by
                  rw [pow_mul]
                  refine pow_le_pow_left₀ (sq_nonneg _) ?_ ℓ
                  have hβ_le_1pd : β ≤ 1 + δ := by dsimp only [β]; linarith
                  exact pow_le_pow_left₀ (le_of_lt hβ_pos) hβ_le_1pd 2
                calc |(truncBinom δ D ℓ) ^ 2 - β ^ (2 * ℓ)|
                    ≤ |(truncBinom δ D ℓ) ^ 2| + |β ^ (2 * ℓ)| := abs_sub _ _
                  _ = (truncBinom δ D ℓ) ^ 2 + β ^ (2 * ℓ) := by
                      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (pow_nonneg (le_of_lt hβ_pos) _)]
                  _ ≤ ((1 + δ) ^ 2) ^ ℓ + ((1 + δ) ^ 2) ^ ℓ := add_le_add h1 h2
                  _ = 2 * ((1 + δ) ^ 2) ^ ℓ := by ring
              have hB := hB_bound ℓ
              have h12 : (f ℓ) ^ 2 * β ^ (2 * m * ℓ) ≤ K ^ 2 * ((ℓ : ℝ) + 1) ^ (2 * d) := by
                have := mul_le_mul hf2 hβ_le (pow_nonneg (le_of_lt hβ_pos) _)
                  (mul_nonneg (sq_nonneg _) (pow_nonneg (by positivity) _))
                simpa using this
              have h123 : (f ℓ) ^ 2 * β ^ (2 * m * ℓ) * |(truncBinom δ D ℓ) ^ 2 - β ^ (2 * ℓ)| ≤
                  (K ^ 2 * ((ℓ : ℝ) + 1) ^ (2 * d)) * (2 * ((1 + δ) ^ 2) ^ ℓ) :=
                mul_le_mul h12 htr2 (abs_nonneg _)
                  (mul_nonneg (sq_nonneg _) (pow_nonneg (by positivity) _))
              have h1234 := mul_le_mul h123 hB (abs_nonneg _)
                (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by positivity) _))
                  (mul_nonneg zero_le_two (pow_nonneg (sq_nonneg _) _)))
              refine le_trans h1234 (le_of_eq ?_)
              have hρ_pow : ((1 + δ) ^ 2) ^ ℓ * r ^ ℓ = ρ ^ ℓ := by
                dsimp only [ρ]; rw [← mul_pow]
              calc (K ^ 2 * ((ℓ : ℝ) + 1) ^ (2 * d)) * (2 * ((1 + δ) ^ 2) ^ ℓ) * (C * r ^ ℓ)
                  = (2 * K ^ 2 * C) * (((ℓ : ℝ) + 1) ^ (2 * d) * (((1 + δ) ^ 2) ^ ℓ * r ^ ℓ)) := by
                    ring
                _ = (2 * K ^ 2 * C) * (((ℓ : ℝ) + 1) ^ (2 * d) * ρ ^ ℓ) := by rw [hρ_pow]
          have htsum_le : (∑' ℓ, diff ℓ) ≤ ∑' ℓ : ℕ, (if ℓ < D + 1 then (0 : ℝ) else U ℓ) :=
            (hsumm_gD.sub hsumm_T).tsum_le_tsum hdiff_le htail_summ
          rw [tsum_ite_ge_eq_sub hU_summ (D + 1)] at htsum_le
          linarith
        have htend : Tendsto (fun D : ℕ ↦ T + ((∑' ℓ, U ℓ) - ∑ ℓ ∈ Finset.range (D + 1), U ℓ))
            atTop (nhds (T + ((∑' ℓ, U ℓ) - ∑' ℓ, U ℓ))) := by
          have hpart : Tendsto (fun D : ℕ ↦ ∑ ℓ ∈ Finset.range (D + 1), U ℓ)
              atTop (nhds (∑' ℓ, U ℓ)) :=
            (hU_summ.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
          exact tendsto_const_nhds.add (tendsto_const_nhds.sub hpart)
        have hlim : Tendsto (fun D : ℕ ↦ T + ((∑' ℓ, U ℓ) - ∑ ℓ ∈ Finset.range (D + 1), U ℓ))
            atTop (nhds T) := by
          simpa using htend
        exact ge_of_tendsto hlim (Eventually.of_forall hle_tail)
    -- Step 4: Specialize to `f = 1` and let `m → ∞` to isolate `B 0 ≥ 0`.
    have hB0_bound : ∀ m : ℕ, 0 ≤ B 0 + (β ^ 2) ^ m * (C * (1 - r)⁻¹) := by
      intro m
      have hm := hind m (fun _ ↦ 1) isBinomComb_one
      have hsumm := hsumm_term m (fun _ ↦ 1) isBinomComb_one
      have hsplit : (∑' ℓ : ℕ, (1 : ℝ) ^ 2 * β ^ (2 * m * ℓ) * B ℓ) =
          B 0 + ∑' ℓ : ℕ, β ^ (2 * m * (ℓ + 1)) * B (ℓ + 1) := by
        rw [hsumm.tsum_eq_zero_add]
        simp only [one_pow, one_mul, mul_zero, pow_zero]
      rw [hsplit] at hm
      have htail_summ : Summable (fun ℓ : ℕ ↦ β ^ (2 * m * (ℓ + 1)) * B (ℓ + 1)) := by
        have hshift := (summable_nat_add_iff 1).mpr hsumm
        simpa using hshift
      have hgeom : HasSum (fun ℓ : ℕ ↦ (β ^ 2) ^ m * (C * r ^ ℓ))
          ((β ^ 2) ^ m * (C * (1 - r)⁻¹)) :=
        ((hasSum_geometric_of_lt_one (le_of_lt hr_pos) hr_lt).mul_left C).mul_left _
      have htail_le : (∑' ℓ : ℕ, β ^ (2 * m * (ℓ + 1)) * B (ℓ + 1)) ≤
          (β ^ 2) ^ m * (C * (1 - r)⁻¹) := by
        rw [← hgeom.tsum_eq]
        refine htail_summ.tsum_le_tsum (fun ℓ ↦ ?_) hgeom.summable
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hβ_pos) _)]
        have hpow_le : β ^ (2 * m * (ℓ + 1)) ≤ (β ^ 2) ^ m := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one (le_of_lt hβ_pos) (le_of_lt hβ_lt_one)
            (Nat.le_mul_of_pos_right _ (Nat.succ_pos ℓ))
        have hB_le : |B (ℓ + 1)| ≤ C * r ^ ℓ := by
          refine le_trans (hB_bound (ℓ + 1)) ?_
          refine mul_le_mul_of_nonneg_left ?_ hC_nn
          rw [pow_succ]
          nlinarith [pow_nonneg (le_of_lt hr_pos) ℓ]
        exact mul_le_mul hpow_le hB_le (abs_nonneg _) (pow_nonneg (sq_nonneg _) _)
      linarith
    have hβ2_lt : β ^ 2 < 1 := by nlinarith
    have htend0 : Tendsto (fun m : ℕ ↦ B 0 + (β ^ 2) ^ m * (C * (1 - r)⁻¹))
        atTop (nhds (B 0)) := by
      have hpow0 : Tendsto (fun m : ℕ ↦ (β ^ 2) ^ m) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hβ2_lt
      simpa using tendsto_const_nhds.add (hpow0.mul_const (C * (1 - r)⁻¹))
    have hB0_nn : 0 ≤ B 0 := ge_of_tendsto htend0 (Eventually.of_forall hB0_bound)
    simpa [B, h] using hB0_nn

/-- **Complete Characterization Theorem**: For any alphabet `α` and any symmetric nonnegative local
kernel `k : α → α → ℝ`, the following three conditions are equivalent:
1. `globalAlignmentKernel k` is PSD on all nonempty words `NonemptyWord α`;
2. `globalAlignmentKernel k` is PSD on all constant words `constWord x m` (mixing arbitrary lengths
   in the same Gram matrix);
3. the geometric-divisibility transform `geomTransform k x y = k x y / (1 + k x y)` is PSD on `α`. -/
theorem globalAlignmentKernel_psd_equiv_aux {α : Type*} {k : α → α → ℝ} (hk : IsLocalKernel k) :
    (IsKernelPSD (globalAlignmentKernel k) ↔
      IsKernelPSD (fun p q : α × ℕ ↦
        globalAlignmentKernel k (constWord p.1 p.2) (constWord q.1 q.2))) ∧
    (IsKernelPSD (fun p q : α × ℕ ↦
        globalAlignmentKernel k (constWord p.1 p.2) (constWord q.1 q.2)) ↔
      IsKernelPSD (geomTransform k)) :=
  ⟨⟨isKernelPSD_constWord_of_globalAlignmentKernel,
    fun h ↦ isKernelPSD_globalAlignmentKernel_of_geomTransform hk
      (isKernelPSD_geomTransform_of_constWord hk h)⟩,
   ⟨isKernelPSD_geomTransform_of_constWord hk,
    fun h ↦ isKernelPSD_constWord_of_globalAlignmentKernel
      (isKernelPSD_globalAlignmentKernel_of_geomTransform hk h)⟩⟩

/-- Direct equivalence between PSD of the global alignment kernel on all nonempty words and
geometric divisibility (`IsKernelPSD (geomTransform k)`). -/
theorem isKernelPSD_globalAlignmentKernel_iff_geomTransform_aux
    {α : Type*} {k : α → α → ℝ} (hk : IsLocalKernel k) :
    IsKernelPSD (globalAlignmentKernel k) ↔ IsKernelPSD (geomTransform k) :=
  (globalAlignmentKernel_psd_equiv_aux hk).1.trans (globalAlignmentKernel_psd_equiv_aux hk).2

end TruthMines.Results.GlobalAlignmentKernel
