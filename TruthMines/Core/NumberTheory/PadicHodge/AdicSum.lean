module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Convergent series for the adic topology of an ideal

Let `I` be an ideal of a commutative ring `R`. A sequence `b` in `R` tends to `0` for the `I`-adic
topology if, for every `m`, almost all terms are in `I ^ m` (`IsAdicNull I b`). An element `x` is
the sum of `b` if, for every `m`, almost all partial sums are congruent to `x` modulo `I ^ m`
(`HasAdicSum I b x`).

* `IsAdicNull.exists_hasAdicSum`: if `R` is `I`-adically complete, a sequence which tends to `0` has
  a sum.
* `HasAdicSum.unique`: if `R` is `I`-adically separated, the sum is unique.
* `HasAdicSum.mul`: the product of two sums is the sum of the Cauchy product.

The ideal is explicit, and no topology on `R` is chosen, because the ring `B_dR⁺` and its subrings
are used with several adic topologies at the same time.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Finset Filter

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- The sequence `b` tends to `0` for the `I`-adic topology. -/
def IsAdicNull (b : ℕ → R) : Prop := ∀ m, ∀ᶠ n in atTop, b n ∈ I ^ m

/-- The partial sums of `b` tend to `x` for the `I`-adic topology. -/
def HasAdicSum (b : ℕ → R) (x : R) : Prop :=
  ∀ m, ∀ᶠ n in atTop, x - ∑ k ∈ range n, b k ∈ I ^ m

variable {I} {b c : ℕ → R} {x y : R}

theorem IsAdicNull.add (hb : IsAdicNull I b) (hc : IsAdicNull I c) :
    IsAdicNull I fun n ↦ b n + c n := fun m ↦ by
  filter_upwards [hb m, hc m] with n h1 h2 using add_mem h1 h2

theorem IsAdicNull.sub (hb : IsAdicNull I b) (hc : IsAdicNull I c) :
    IsAdicNull I fun n ↦ b n - c n := fun m ↦ by
  filter_upwards [hb m, hc m] with n h1 h2 using sub_mem h1 h2

theorem isAdicNull_single (n : ℕ) (a : R) : IsAdicNull I (Pi.single n a) := fun m ↦
  (eventually_gt_atTop n).mono fun k hk ↦ by
    rw [Pi.single_eq_of_ne hk.ne']
    exact zero_mem _

theorem IsAdicNull.mul_left (hb : IsAdicNull I b) (c : ℕ → R) :
    IsAdicNull I fun n ↦ c n * b n := fun m ↦
  (hb m).mono fun _ h ↦ Ideal.mul_mem_left _ _ h

theorem IsAdicNull.of_forall_mem_pow (hb : ∀ n, b n ∈ I ^ n) : IsAdicNull I b := fun m ↦
  (eventually_ge_atTop m).mono fun n hn ↦ Ideal.pow_le_pow_right hn (hb n)

theorem IsAdicNull.map {S : Type*} [CommRing S] {J : Ideal S} (hb : IsAdicNull I b) (f : R →+* S)
    (hf : I ≤ J.comap f) : IsAdicNull J fun n ↦ f (b n) := fun m ↦
  (hb m).mono fun _ h ↦ ((Ideal.pow_right_mono hf m).trans (Ideal.le_comap_pow f m)) h

/-- The Cauchy product of two sequences which tend to `0` tends to `0`, also if its terms are
multiplied by any coefficients. -/
theorem IsAdicNull.sum_antidiagonal (hb : IsAdicNull I b) (hc : IsAdicNull I c) (e : ℕ → ℕ → R) :
    IsAdicNull I fun n ↦ ∑ ij ∈ antidiagonal n, e ij.1 ij.2 * (b ij.1 * c ij.2) := fun m ↦ by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hb m)
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (hc m)
  filter_upwards [eventually_ge_atTop (N + N')] with n hn
  refine _root_.sum_mem fun ij hij ↦ Ideal.mul_mem_left _ _ ?_
  rw [mem_antidiagonal] at hij
  rcases le_or_gt N ij.1 with h | h
  · exact Ideal.mul_mem_right _ _ (hN _ h)
  · exact Ideal.mul_mem_left _ _ (hN' _ (by lia))

/-- If all the terms from `n` on are in `I ^ m`, then `x` is congruent modulo `I ^ m` to the sum of
the first `n` terms. -/
theorem HasAdicSum.sub_sum_range_mem (hx : HasAdicSum I b x) {m n : ℕ}
    (hb : ∀ k ≥ n, b k ∈ I ^ m) : x - ∑ k ∈ range n, b k ∈ I ^ m := by
  obtain ⟨N, h1, hN⟩ := ((hx m).and (eventually_ge_atTop n)).exists
  have h2 : ∑ k ∈ Ico n N, b k ∈ I ^ m := _root_.sum_mem fun k hk ↦ hb k (mem_Ico.1 hk).1
  rw [← sum_range_add_sum_Ico _ hN, ← sub_sub] at h1
  simpa using add_mem h1 h2

theorem HasAdicSum.unique [IsHausdorff I R] (hx : HasAdicSum I b x) (hy : HasAdicSum I b y) :
    x = y := by
  refine sub_eq_zero.1 (IsHausdorff.haus (I := I) inferInstance _ fun m ↦ ?_)
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero]
  obtain ⟨N, h1, h2⟩ := ((hx m).and (hy m)).exists
  simpa using sub_mem h1 h2

/-- In an `I`-adically complete ring a sequence which tends to `0` has a sum. -/
theorem IsAdicNull.exists_hasAdicSum [IsPrecomplete I R] (hb : IsAdicNull I b) :
    ∃ x, HasAdicSum I b x := by
  choose N hN using fun m ↦ eventually_atTop.1 (hb m)
  -- a monotone choice of the ranks
  let M (m : ℕ) : ℕ := (range (m + 1)).sup N
  have hM {m n : ℕ} (hmn : m ≤ n) : M m ≤ M n := sup_mono (range_mono (by lia))
  have hNM (m : ℕ) : N m ≤ M m := le_sup (f := N) (mem_range.2 m.lt_succ_self)
  have key {m n n' : ℕ} (h : M m ≤ n) (h' : n ≤ n') :
      ∑ k ∈ range n', b k - ∑ k ∈ range n, b k ∈ I ^ m := by
    rw [← sum_range_add_sum_Ico _ h', add_sub_cancel_left]
    exact _root_.sum_mem fun k hk ↦ hN m k ((hNM m).trans (h.trans (mem_Ico.1 hk).1))
  obtain ⟨x, hx⟩ := IsPrecomplete.prec (I := I) (M := R) inferInstance
    (f := fun m ↦ ∑ k ∈ range (M m), b k) fun {m n} hmn ↦ by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_sub]
      exact neg_mem (key le_rfl (hM hmn))
  refine ⟨x, fun m ↦ (eventually_ge_atTop (M m)).mono fun n hn ↦ ?_⟩
  have h1 := hx m
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
  rw [← neg_sub]
  simpa using neg_mem (add_mem h1 (key le_rfl hn))

theorem HasAdicSum.add (hx : HasAdicSum I b x) (hy : HasAdicSum I c y) :
    HasAdicSum I (fun n ↦ b n + c n) (x + y) := fun m ↦ by
  filter_upwards [hx m, hy m] with n h1 h2
  rw [sum_add_distrib, add_sub_add_comm]
  exact add_mem h1 h2

theorem HasAdicSum.mul_left (hx : HasAdicSum I b x) (a : R) :
    HasAdicSum I (fun n ↦ a * b n) (a * x) := fun m ↦
  (hx m).mono fun n h ↦ by
    rw [← mul_sum, ← mul_sub]
    exact Ideal.mul_mem_left _ _ h

theorem HasAdicSum.map {S : Type*} [CommRing S] {J : Ideal S} (hx : HasAdicSum I b x)
    (f : R →+* S) (hf : I ≤ J.comap f) : HasAdicSum J (fun n ↦ f (b n)) (f x) := fun m ↦
  (hx m).mono fun n h ↦ by
    rw [← map_sum, ← map_sub]
    exact ((Ideal.pow_right_mono hf m).trans (Ideal.le_comap_pow f m)) h

/-- A sequence with finitely many nonzero terms has a sum. -/
theorem hasAdicSum_of_forall_eq_zero {n : ℕ} (hb : ∀ k ≥ n, b k = 0) :
    HasAdicSum I b (∑ k ∈ range n, b k) := fun m ↦
  (eventually_ge_atTop n).mono fun n' hn' ↦ by
    rw [← sum_range_add_sum_Ico _ hn', sum_eq_zero fun k hk ↦ hb k (mem_Ico.1 hk).1, add_zero,
      sub_self]
    exact zero_mem _

/-- **The Cauchy product.** If `b` and `c` tend to `0` and have the sums `x` and `y`, then `x y` is
the sum of the sequence `∑_{i + j = n} b_i c_j`. -/
theorem HasAdicSum.mul (hb : IsAdicNull I b) (hc : IsAdicNull I c) (hx : HasAdicSum I b x)
    (hy : HasAdicSum I c y) :
    HasAdicSum I (fun n ↦ ∑ ij ∈ antidiagonal n, b ij.1 * c ij.2) (x * y) := fun m ↦ by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hb m)
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (hc m)
  filter_upwards [eventually_ge_atTop (N + N')] with n hn
  have h1 := hx.sub_sum_range_mem (n := n) fun k hk ↦ hN k (by lia)
  have h2 := hy.sub_sum_range_mem (n := n) fun k hk ↦ hN' k (by lia)
  have h3 : ∑ k ∈ range n, ∑ ij ∈ antidiagonal k, b ij.1 * c ij.2 =
      ∑ i ∈ range n, ∑ j ∈ range (n - i), b i * c j := by
    rw [← sum_range_diag_flip n fun i j ↦ b i * c j]
    exact sum_congr rfl fun k _ ↦ Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ b i * c j) k
  have h4 : (∑ i ∈ range n, b i) * (∑ j ∈ range n, c j) -
      ∑ i ∈ range n, ∑ j ∈ range (n - i), b i * c j ∈ I ^ m := by
    rw [sum_mul, ← sum_sub_distrib]
    refine _root_.sum_mem fun i _ ↦ ?_
    rw [← mul_sum, ← mul_sub, ← sum_range_add_sum_Ico _ (n.sub_le i), add_sub_cancel_left, mul_sum]
    refine _root_.sum_mem fun j hj ↦ ?_
    rcases le_or_gt N i with h | h
    · exact Ideal.mul_mem_right _ _ (hN _ h)
    · exact Ideal.mul_mem_left _ _ (hN' _ (by have := (mem_Ico.1 hj).1; lia))
  rw [h3]
  have h5 := add_mem (add_mem (Ideal.mul_mem_right y _ h1)
    (Ideal.mul_mem_left _ (∑ i ∈ range n, b i) h2)) h4
  convert h5 using 1
  ring

end TruthMines.Core.NumberTheory.PadicHodge
