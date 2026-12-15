module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Positive Sum-Free Sets (`A`-Sequences) and Erdős's Reciprocal Sum Constants

A subset `A ⊆ ℕ` of positive integers (or strictly increasing sequence `1 ≤ a₁ < a₂ < ⋯`) is a
**sum-free sequence** (also called an **`A`-sequence**, Erdős 1962; Levine and O'Sullivan 1977;
Abbott 1987; Finch *Mathematical Constants* §2.20; Guy *Unsolved Problems in Number Theory* §E28;
Chen 2013; Wu 2014; Yang 2015) if no element of `A` is the sum of two or more distinct elements
of `A`.

Erdős (1962) asked for the maximum possible reciprocal sum
`R = sup_A ∑_{a ∈ A} 1 / a` (`sumFreeReciprocalConstant`), together with its restricted variant
`R_{a₁ ≥ 2}` (`sumFreeReciprocalConstantGe2`) over sum-free sets with minimum element at least `2`.

This module defines `IsPositiveSumFreeSet`, `IsPositiveSumFreeSetGe2`, `IsPositiveSumFreeFinset`,
`IsSumFreeSequence`, `setReciprocalSum`, `finsetReciprocalSum`, `seqReciprocalSum`,
`sumFreeReciprocalConstant`, and `sumFreeReciprocalConstantGe2`, proves the equivalence between
unrestricted and distinct-other subset-sum avoidance on `ℕ⁺`, bridges `StrictMono` sequences to
their range sets, and establishes the geometric progression witnesses `{2^k}` (`∑ 1/2^k = 2`) and
`{2^(k+1)}` (`∑ 1/2^(k+1) = 1`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.SumFreeSequenceReciprocalSum

/-- A subset `A ⊆ ℕ` is a **positive sum-free set** (`A`-sequence) if every element is at least `1`
and no subset `S ⊆ A` of cardinality at least `2` sums to an element of `A`. -/
def IsPositiveSumFreeSet (A : Set ℕ) : Prop :=
  (∀ x ∈ A, 1 ≤ x) ∧
  ∀ S : Finset ℕ, (S : Set ℕ) ⊆ A → 2 ≤ S.card → S.sum id ∉ A

/-- A positive sum-free set whose elements are all at least `2` (`a₁ ≥ 2`). -/
def IsPositiveSumFreeSetGe2 (A : Set ℕ) : Prop :=
  IsPositiveSumFreeSet A ∧ ∀ x ∈ A, 2 ≤ x

/-- Finite-set specialization of `IsPositiveSumFreeSet`. -/
def IsPositiveSumFreeFinset (F : Finset ℕ) : Prop :=
  IsPositiveSumFreeSet (F : Set ℕ)

/-- Finite-set specialization of `IsPositiveSumFreeSetGe2`. -/
def IsPositiveSumFreeFinsetGe2 (F : Finset ℕ) : Prop :=
  IsPositiveSumFreeSetGe2 (F : Set ℕ)

/-- Sequence formulation of an infinite sum-free sequence `1 ≤ a₀ < a₁ < ⋯`: strictly increasing
positive integers such that no two or more distinct terms sum to another term. -/
def IsSumFreeSequence (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧
  (∀ i, 1 ≤ a i) ∧
  ∀ I : Finset ℕ, 2 ≤ I.card → ∀ k, (∑ i ∈ I, a i) ≠ a k

/-- Reciprocal sum `∑'_{x ∈ A} 1 / x` of a subset `A ⊆ ℕ`. -/
noncomputable def setReciprocalSum (A : Set ℕ) : ℝ :=
  ∑' x : A, (1 : ℝ) / (x.1 : ℝ)

/-- Finite reciprocal sum `∑_{x ∈ F} 1 / x` of a `Finset ℕ`. -/
noncomputable def finsetReciprocalSum (F : Finset ℕ) : ℝ :=
  ∑ x ∈ F, (1 : ℝ) / (x : ℝ)

/-- Infinite sequence reciprocal sum `∑'_{i : ℕ} 1 / a_i`. -/
noncomputable def seqReciprocalSum (a : ℕ → ℕ) : ℝ :=
  ∑' i : ℕ, (1 : ℝ) / (a i : ℝ)

/-- **Erdős's Sum-Free Sequence Reciprocal Sum Constant** `R`: the supremum of `∑'_{x ∈ A} 1 / x`
over all positive sum-free sets `A ⊆ ℕ⁺`. -/
noncomputable def sumFreeReciprocalConstant : ℝ :=
  sSup { r : ℝ | ∃ A : Set ℕ, IsPositiveSumFreeSet A ∧ r = setReciprocalSum A }

/-- **Restricted Sum-Free Sequence Reciprocal Sum Constant** `R_{a₁ ≥ 2}`: the supremum of
`∑'_{x ∈ A} 1 / x` over all positive sum-free sets `A ⊆ ℕ` with `∀ x ∈ A, 2 ≤ x`. -/
noncomputable def sumFreeReciprocalConstantGe2 : ℝ :=
  sSup { r : ℝ | ∃ A : Set ℕ, IsPositiveSumFreeSetGe2 A ∧ r = setReciprocalSum A }

/-- On `ℕ⁺`, forbidding subsets `S ⊆ A` of size `≥ 2` from summing into `A` is equivalent to
forbidding every `x ∈ A` from being a sum of `≥ 2` distinct *other* elements `S ⊆ A \ {x}`. -/
theorem isPositiveSumFreeSet_iff_distinct_other (A : Set ℕ) :
    IsPositiveSumFreeSet A ↔
      (∀ x ∈ A, 1 ≤ x) ∧
      ∀ x ∈ A, ∀ S : Finset ℕ, (S : Set ℕ) ⊆ A \ {x} → 2 ≤ S.card → S.sum id ≠ x := by
  constructor
  · rintro ⟨hpos, hsf⟩
    refine ⟨hpos, fun x hx S hsub hcard heq => hsf S ?_ hcard (heq.symm ▸ hx)⟩
    exact fun y hy => (hsub hy).1
  · rintro ⟨hpos, hother⟩
    refine ⟨hpos, fun S hsub hcard hmem => ?_⟩
    set x := S.sum id
    have hxnot : x ∉ S := by
      intro hxS
      have hcard_er : 1 ≤ (S.erase x).card := by
        have := Finset.card_erase_of_mem hxS
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase x).card)
      have hyA : y ∈ A := hsub (Finset.mem_of_mem_erase hy)
      have hy1 : 1 ≤ y := hpos y hyA
      have hle : y ≤ (S.erase x).sum id :=
        Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hy
      have hsplit : x + (S.erase x).sum id = x := Finset.add_sum_erase S id hxS
      omega
    have hsub_diff : (S : Set ℕ) ⊆ A \ {x} := by
      intro y hy
      refine ⟨hsub hy, ?_⟩
      simp only [Set.mem_singleton_iff]
      rintro rfl
      exact hxnot hy
    exact hother x hmem S hsub_diff hcard rfl

/-- Any subset of a positive sum-free set is a positive sum-free set. -/
theorem IsPositiveSumFreeSet.mono {A B : Set ℕ} (hB : IsPositiveSumFreeSet B) (hAB : A ⊆ B) :
    IsPositiveSumFreeSet A :=
  ⟨fun x hx => hB.1 x (hAB hx),
   fun S hS hc hmem => hB.2 S (Set.Subset.trans hS hAB) hc (hAB hmem)⟩

/-- Any finite subset of a positive sum-free set is a positive sum-free `Finset`. -/
theorem IsPositiveSumFreeSet.finset_subset {A : Set ℕ} (hA : IsPositiveSumFreeSet A)
    {F : Finset ℕ} (hF : (F : Set ℕ) ⊆ A) : IsPositiveSumFreeFinset F :=
  hA.mono hF

/-- Any finite subset of an `a₁ ≥ 2` sum-free set is an `a₁ ≥ 2` sum-free `Finset`. -/
theorem IsPositiveSumFreeSetGe2.finset_subset {A : Set ℕ} (hA : IsPositiveSumFreeSetGe2 A)
    {F : Finset ℕ} (hF : (F : Set ℕ) ⊆ A) : IsPositiveSumFreeFinsetGe2 F :=
  ⟨hA.1.mono hF, fun x hx => hA.2 x (hF hx)⟩

/-- The range of any strictly increasing infinite sum-free sequence is a positive sum-free set. -/
theorem IsSumFreeSequence.isPositiveSumFreeSet_range {a : ℕ → ℕ} (ha : IsSumFreeSequence a) :
    IsPositiveSumFreeSet (Set.range a) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ha.2.1 i
  · intro S hS hcard hmem
    rcases hmem with ⟨k, hk⟩
    classical
    let idx : ℕ → ℕ := fun x => if h : x ∈ (Set.range a) then Classical.choose h else 0
    have hidx : ∀ x ∈ S, a (idx x) = x := by
      intro x hx
      have hxr : x ∈ Set.range a := hS hx
      simp only [idx, hxr, ↓reduceDIte]
      exact Classical.choose_spec hxr
    have hinj : Set.InjOn idx (S : Set ℕ) := by
      intro x hx y hy hxy
      rw [← hidx x hx, ← hidx y hy, hxy]
    have hcard_img : 2 ≤ (S.image idx).card := by
      rw [Finset.card_image_of_injOn hinj]
      exact hcard
    have hsum_img : ∑ i ∈ S.image idx, a i = S.sum id := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun x hx => hidx x hx
    exact ha.2.2 (S.image idx) hcard_img k (hsum_img.trans hk.symm)

/-- If an infinite sum-free sequence satisfies `2 ≤ a 0`, its range lies in `{x | 2 ≤ x}`. -/
theorem IsSumFreeSequence.isPositiveSumFreeSetGe2_range {a : ℕ → ℕ}
    (ha : IsSumFreeSequence a) (ha0 : 2 ≤ a 0) :
    IsPositiveSumFreeSetGe2 (Set.range a) := by
  refine ⟨ha.isPositiveSumFreeSet_range, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact le_trans ha0 (ha.1.monotone (Nat.zero_le i))

/-- For a strictly increasing sequence `a`, its sequence reciprocal sum equals the set reciprocal
sum of its range. -/
theorem IsSumFreeSequence.seqReciprocalSum_eq_setReciprocalSum_range {a : ℕ → ℕ}
    (ha : IsSumFreeSequence a) :
    seqReciprocalSum a = setReciprocalSum (Set.range a) := by
  unfold seqReciprocalSum setReciprocalSum
  simpa [Equiv.ofInjective_apply] using
    ((Equiv.ofInjective a ha.1.injective).tsum_eq
      (fun x : Set.range a => (1 : ℝ) / (x.1 : ℝ)))

private theorem sum_range_two_pow_add_one :
    ∀ m : ℕ, (∑ i ∈ Finset.range m, 2 ^ i) + 1 = 2 ^ m
  | 0 => rfl
  | m + 1 => by
    rw [Finset.sum_range_succ]
    have ih := sum_range_two_pow_add_one m
    omega

/-- The powers-of-two sequence `a_k = 2^k` (`1, 2, 4, 8, …`) is sum-free. -/
theorem isSumFreeSequence_two_pow : IsSumFreeSequence (fun k : ℕ => 2 ^ k) := by
  refine ⟨fun i j hij => Nat.pow_lt_pow_right (by omega : 1 < 2) hij,
          fun i => Nat.one_le_two_pow, ?_⟩
  intro I hcard k hsum
  dsimp only at hsum
  have hne : I.Nonempty := Finset.card_pos.mp (by omega : 0 < I.card)
  let m := I.max' hne
  have hmI : m ∈ I := Finset.max'_mem I hne
  have her_pos : 0 < (I.erase m).card := by
    have := Finset.card_erase_of_mem hmI
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp her_pos
  have hj_pow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hrest_pos : 1 ≤ ∑ i ∈ I.erase m, 2 ^ i :=
    le_trans hj_pow (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj)
  have hsub_range : I.erase m ⊆ Finset.range m := by
    intro i hi
    rw [Finset.mem_range]
    have hle : i ≤ m := Finset.le_max' I i (Finset.mem_of_mem_erase hi)
    have hne_m : i ≠ m := (Finset.mem_erase.mp hi).1
    omega
  have hrest_lt : (∑ i ∈ I.erase m, 2 ^ i) < 2 ^ m := by
    have hle := Finset.sum_le_sum_of_subset (f := fun i => 2 ^ i) hsub_range
    have hrg := sum_range_two_pow_add_one m
    omega
  have hsplit : 2 ^ m + (∑ i ∈ I.erase m, 2 ^ i) = ∑ i ∈ I, 2 ^ i :=
    Finset.add_sum_erase I (fun i => 2 ^ i) hmI
  have hlt_low : 2 ^ m < 2 ^ k := by omega
  have hlt_high : 2 ^ k < 2 ^ (m + 1) := by
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega
  have hmk : m < k := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt_low
  have hkm : k < m + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt_high
  omega

/-- The shifted powers-of-two sequence `a_k = 2^(k + 1)` (`2, 4, 8, 16, …`) is sum-free with `a₀ = 2`. -/
theorem isSumFreeSequence_two_pow_succ : IsSumFreeSequence (fun k : ℕ => 2 ^ (k + 1)) := by
  refine ⟨fun i j hij => Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega),
          fun _ => Nat.one_le_two_pow, ?_⟩
  intro I hcard k hsum
  dsimp only at hsum
  have hinj : Set.InjOn (fun i : ℕ => i + 1) (I : Set ℕ) := fun _ _ _ _ h => Nat.succ.inj h
  have hcard' : 2 ≤ (I.image (fun i => i + 1)).card := by
    rw [Finset.card_image_of_injOn hinj]
    exact hcard
  have hsum' : (∑ i ∈ I.image (fun i => i + 1), 2 ^ i) = 2 ^ (k + 1) := by
    rw [Finset.sum_image hinj]
    exact hsum
  exact isSumFreeSequence_two_pow.2.2 (I.image (fun i => i + 1)) hcard' (k + 1) hsum'

/-- The geometric progression `{2^k | k : ℕ}` has reciprocal sum equal to `2`. -/
theorem seqReciprocalSum_two_pow : seqReciprocalSum (fun k : ℕ => 2 ^ k) = 2 := by
  unfold seqReciprocalSum
  have hcongr : (fun k : ℕ => (1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) = fun k : ℕ => ((1 : ℝ) / 2) ^ k := by
    ext k
    push_cast
    rw [one_div_pow]
  rw [hcongr, tsum_geometric_two]

/-- The shifted geometric progression `{2^(k+1) | k : ℕ}` has reciprocal sum equal to `1`. -/
theorem seqReciprocalSum_two_pow_succ : seqReciprocalSum (fun k : ℕ => 2 ^ (k + 1)) = 1 := by
  unfold seqReciprocalSum
  have hcongr :
      (fun k : ℕ => (1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) =
      fun k : ℕ => ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ k := by
    ext k
    push_cast
    rw [pow_succ', ← one_div_mul_one_div, one_div_pow]
  rw [hcongr, tsum_mul_left, tsum_geometric_two]
  norm_num

end TruthMines.SumFreeSequenceReciprocalSum
