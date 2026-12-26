module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring
public import TruthMines.Results.ParitySeparatedPartitions.Defs

/-!
# Bounded and Set-Restricted Partitions: Shared Elementary and Combinatorial Engine

Provides the reusable infrastructure supporting all four conjectured inequalities
in Conjectures 10.1 and 10.3 of Alanazi–Kalita–Mahanta–Saikia (`arXiv:2611.38934v1`):

1. **Set-restricted and bounded partition counts**: `partsInFinset`, `partCountSet`,
   `boundedPartCount`, insertion recurrences, monotonicity, disjoint-union convolution,
   and exact largest-part decompositions.
2. **Telescoping polynomial bounds**: elementary upper and lower polynomial bounds on
   `partCountSet` and `boundedPartCount` via pure-`ℕ` telescoping inequalities.
3. **Shifted-bucket domination lemmas**: `sum_bounded_le_shifted_2` and
   `sum_bounded_le_shifted_3` bounding weighted sums of `boundedPartCount L (m - E i)`
   by a single shifted bounded partition count.
4. **Gap-coordinate / conjugation engine**: `sortedListEquiv`, `decVecEquivGapVec`,
   `gapVecEquivBoundedPart`, `gapEquiv`, `gapShiftEquiv`, and the identity
   `noOnePartCount_eq_sum_bounded`.
5. **Fast `O(N)` kernel-reducible DP**: two-list FIFO sliding-window DP `dpAddPartList`
   and `dpPartsList` with exact correctness theorem `dpList_getElem_eq_partCountSet`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ParitySeparatedPartitions

open scoped BigOperators

/-! ### Section 1: Set-Restricted and Bounded Partitions -/

/-- Finset of partitions of `n` whose parts all lie in `S`. -/
def partsInFinset (S : Finset ℕ) (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (fun p => ∀ i ∈ p.parts, i ∈ S)

/-- Number of partitions of `n` whose parts all lie in `S`. -/
def partCountSet (S : Finset ℕ) (n : ℕ) : ℕ :=
  (partsInFinset S n).card

/-- Number of partitions of `n` with all parts at most `K`. -/
def boundedPartCount (K n : ℕ) : ℕ :=
  partCountSet (Finset.Icc 1 K) n

theorem partCountSet_empty (n : ℕ) :
    partCountSet ∅ n = if n = 0 then 1 else 0 := by
  unfold partCountSet partsInFinset
  split_ifs with hn
  · subst hn
    have hfilt : (Finset.univ.filter fun p : Nat.Partition 0 => ∀ i ∈ p.parts, i ∈ (∅ : Finset ℕ)) =
        Finset.univ := by
      ext p
      simp
    rw [hfilt, Finset.card_univ]
    exact Fintype.card_unique
  · have hfilt : (Finset.univ.filter fun p : Nat.Partition n => ∀ i ∈ p.parts, i ∈ (∅ : Finset ℕ)) =
        ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        imp_false, iff_false, not_forall, not_not]
      have hne : p.parts ≠ 0 := by
        intro h0
        have hsum := p.parts_sum
        rw [h0, Multiset.sum_zero] at hsum
        exact hn hsum.symm
      exact Multiset.exists_mem_of_ne_zero hne
    rw [hfilt, Finset.card_empty]

theorem boundedPartCount_eq_partCount {K n : ℕ} (h : n ≤ K) :
    boundedPartCount K n = partCount n := by
  unfold boundedPartCount partCountSet partsInFinset partCount
  have hfilt :
      (Finset.univ.filter fun p : Nat.Partition n => ∀ i ∈ p.parts, i ∈ Finset.Icc 1 K) =
        Finset.univ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, iff_true]
    intro i hi
    exact ⟨p.parts_pos hi, (Nat.Partition.le_of_mem_parts hi).trans h⟩
  rw [hfilt, Finset.card_univ]

theorem partCountSet_insert_step {S : Finset ℕ} {a : ℕ} (ha0 : 0 < a) (haS : a ∉ S) (n : ℕ) :
    partCountSet (insert a S) n =
      partCountSet S n + if a ≤ n then partCountSet (insert a S) (n - a) else 0 := by
  unfold partCountSet
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := partsInFinset (insert a S) n) (p := fun p => a ∉ p.parts)
  rw [← hsplit]
  congr 1
  · congr 1
    ext p
    simp only [Finset.mem_filter, partsInFinset, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hmem, hna⟩ i hi
      rcases hmem i hi with rfl | hiS
      · exact (hna hi).elim
      · exact hiS
    · intro hmem
      refine ⟨fun i hi => Or.inr (hmem i hi), fun ha => haS (hmem a ha)⟩
  · split_ifs with han
    · refine Finset.card_bij
        (fun p hp =>
          Nat.Partition.partitionWithPartEquiv ha0 han
            ⟨p, of_not_not (Finset.mem_filter.mp hp).2⟩)
        ?hi ?inj ?surj
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, _⟩
        simp only [partsInFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          Nat.Partition.partitionWithPartEquiv_apply_parts] at hpS ⊢
        intro i hi
        exact hpS i (Multiset.erase_subset a p.parts hi)
      · intro p₁ hp₁ p₂ hp₂ h
        have heq := (Nat.Partition.partitionWithPartEquiv ha0 han).injective h
        exact congrArg Subtype.val heq
      · intro q hq
        let r := (Nat.Partition.partitionWithPartEquiv ha0 han).symm q
        refine ⟨r.1, ?_, by simp [r]⟩
        rw [Finset.mem_filter]
        refine ⟨?_, not_not.mpr r.2⟩
        simp only [partsInFinset, Finset.mem_filter, Finset.mem_univ, true_and, r,
          Nat.Partition.partitionWithPartEquiv_symm_apply_parts] at hq ⊢
        intro i hi
        rcases Multiset.mem_cons.mp hi with rfl | hiq
        · exact Finset.mem_insert_self i S
        · exact hq i hiq
    · suffices h : ((partsInFinset (insert a S) n).filter fun p => ¬ a ∉ p.parts) = ∅ by
        rw [h, Finset.card_empty]
      ext p
      simp only [Finset.mem_filter, not_not, Finset.notMem_empty, iff_false, not_and]
      intro _ ha
      exact han (Nat.Partition.le_of_mem_parts ha)

theorem partCountSet_insert_sum {S : Finset ℕ} {a : ℕ} (ha0 : 0 < a) (haS : a ∉ S) (n : ℕ) :
    partCountSet (insert a S) n =
      ∑ j ∈ Finset.range (n / a + 1), partCountSet S (n - j * a) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [partCountSet_insert_step ha0 haS n]
    by_cases han : a ≤ n
    · rw [ite_eq_left han]
      have hlt : n - a < n := by omega
      have hdiv : n / a = (n - a) / a + 1 := by
        have h1 : n - a + a = n := Nat.sub_add_cancel han
        conv_lhs => rw [← h1]
        rw [Nat.add_div_right _ ha0]
      rw [hdiv, Finset.sum_range_succ']
      simp only [zero_mul, Nat.sub_zero, add_comm (partCountSet S n)]
      rw [ih (n - a) hlt]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have : (j + 1) * a = a + j * a := by ring
      rw [this, ← Nat.sub_sub]
    · rw [ite_eq_right han]
      have hdiv0 : n / a = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv0]

theorem partCountSet_mono_set {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) (n : ℕ) :
    partCountSet S₁ n ≤ partCountSet S₂ n := by
  unfold partCountSet partsInFinset
  refine Finset.card_le_card ?_
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  intro i hi
  exact h (hp i hi)

theorem partCountSet_mono_n {S : Finset ℕ} (h1 : 1 ∈ S) {m n : ℕ} (hmn : m ≤ n) :
    partCountSet S m ≤ partCountSet S n := by
  unfold partCountSet
  refine Finset.card_le_card_of_injOn
    (fun p =>
      { parts := Multiset.replicate (n - m) 1 + p.parts
        parts_pos := by
          intro i hi
          rcases Multiset.mem_add.mp hi with hrep | hp
          · rw [Multiset.mem_replicate] at hrep
            omega
          · exact p.parts_pos hp
        parts_sum := by
          rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, p.parts_sum]
          omega })
    ?maps ?inj
  · intro p hp
    simp only [Finset.mem_coe, partsInFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro i hi
    rcases Multiset.mem_add.mp hi with hrep | hip
    · rw [Multiset.mem_replicate] at hrep
      rw [hrep.2]
      exact h1
    · exact hp i hip
  · intro p₁ _ p₂ _ h
    have hparts : Multiset.replicate (n - m) 1 + p₁.parts =
        Multiset.replicate (n - m) 1 + p₂.parts := congrArg Nat.Partition.parts h
    exact Nat.Partition.ext (add_left_cancel hparts)

theorem boundedPartCount_mono_K {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) (n : ℕ) :
    boundedPartCount K₁ n ≤ boundedPartCount K₂ n :=
  partCountSet_mono_set (Finset.Icc_subset_Icc_right h) n

theorem boundedPartCount_mono_n {K : ℕ} (hK : 1 ≤ K) {m n : ℕ} (hmn : m ≤ n) :
    boundedPartCount K m ≤ boundedPartCount K n :=
  partCountSet_mono_n (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩) hmn

theorem partCount_mono {m n : ℕ} (hmn : m ≤ n) :
    partCount m ≤ partCount n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hm : m = 0 := by omega
    subst hm
    exact le_rfl
  · rw [← boundedPartCount_eq_partCount hmn, ← boundedPartCount_eq_partCount (le_refl n)]
    exact boundedPartCount_mono_n hn hmn

theorem partCountSet_convolution {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂) (n : ℕ) :
    partCountSet (S₁ ∪ S₂) n =
      ∑ k ∈ Finset.range (n + 1), partCountSet S₁ k * partCountSet S₂ (n - k) := by
  unfold partCountSet
  have hcard :
      ∑ k ∈ Finset.range (n + 1),
        (partsInFinset S₁ k).card * (partsInFinset S₂ (n - k)).card =
      ((Finset.range (n + 1)).sigma fun k =>
        partsInFinset S₁ k ×ˢ partsInFinset S₂ (n - k)).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_product]
  rw [hcard]
  refine Finset.card_bij
    (fun p hp =>
      let m₁ := p.parts.filter (· ∈ S₁)
      let m₂ := p.parts.filter (· ∈ S₂)
      have hsplit : m₁ + m₂ = p.parts := by
        have hEq : m₂ = p.parts.filter (fun x => ¬ x ∈ S₁) := by
          refine Multiset.filter_congr fun x hx => ?_
          have hxU : x ∈ S₁ ∪ S₂ := (Finset.mem_filter.mp hp).2 x hx
          rcases Finset.mem_union.mp hxU with hx1 | hx2
          · simp [hx1, Finset.disjoint_left.mp hdisj hx1]
          · simp [hx2, Finset.disjoint_right.mp hdisj hx2]
        rw [hEq]
        exact Multiset.filter_add_not (· ∈ S₁) p.parts
      have hsum : m₁.sum + m₂.sum = n := by
        rw [← Multiset.sum_add, hsplit, p.parts_sum]
      ⟨m₁.sum,
        ({ parts := m₁
           parts_pos := fun hi => p.parts_pos (Multiset.mem_of_mem_filter hi)
           parts_sum := rfl },
         { parts := m₂
           parts_pos := fun hi => p.parts_pos (Multiset.mem_of_mem_filter hi)
           parts_sum := by omega })⟩)
    ?hi ?inj ?surj
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, partsInFinset,
      Finset.mem_filter, Finset.mem_univ, true_and]
    have hle : (p.parts.filter (· ∈ S₁)).sum ≤ n := by
      have h := congrArg Multiset.sum (Multiset.filter_add_not (· ∈ S₁) p.parts)
      rw [Multiset.sum_add, p.parts_sum] at h
      omega
    refine ⟨by omega, ?_, ?_⟩
    · intro i hi
      exact (Multiset.mem_filter.mp hi).2
    · intro i hi
      exact (Multiset.mem_filter.mp hi).2
  · intro p₁ hp₁ p₂ hp₂ h
    have h1 : (p₁.parts.filter (· ∈ S₁)) = (p₂.parts.filter (· ∈ S₁)) := by
      have hfst := congrArg Sigma.fst h
      have hsnd := congrArg (fun x : Σ k, Nat.Partition k × Nat.Partition (n - k) => x.2.1.parts) h
      simpa using hsnd
    have h2 : (p₁.parts.filter (· ∈ S₂)) = (p₂.parts.filter (· ∈ S₂)) := by
      have hsnd := congrArg (fun x : Σ k, Nat.Partition k × Nat.Partition (n - k) => x.2.2.parts) h
      simpa using hsnd
    have hsplitOf : ∀ p ∈ partsInFinset (S₁ ∪ S₂) n,
        p.parts.filter (· ∈ S₁) + p.parts.filter (· ∈ S₂) = p.parts := by
      intro p hp
      have hEq : p.parts.filter (· ∈ S₂) = p.parts.filter (fun x => ¬ x ∈ S₁) := by
        refine Multiset.filter_congr fun x hx => ?_
        have hxU : x ∈ S₁ ∪ S₂ := (Finset.mem_filter.mp hp).2 x hx
        rcases Finset.mem_union.mp hxU with hx1 | hx2
        · simp [hx1, Finset.disjoint_left.mp hdisj hx1]
        · simp [hx2, Finset.disjoint_right.mp hdisj hx2]
      rw [hEq]
      exact Multiset.filter_add_not (· ∈ S₁) p.parts
    apply Nat.Partition.ext
    rw [← hsplitOf p₁ hp₁, ← hsplitOf p₂ hp₂, h1, h2]
  · rintro ⟨k, p₁, p₂⟩ hmem
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, partsInFinset,
      Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨hk, hp₁, hp₂⟩
    let p : Nat.Partition n :=
      { parts := p₁.parts + p₂.parts
        parts_pos := by
          intro i hi
          rcases Multiset.mem_add.mp hi with hi1 | hi2
          · exact p₁.parts_pos hi1
          · exact p₂.parts_pos hi2
        parts_sum := by
          rw [Multiset.sum_add, p₁.parts_sum, p₂.parts_sum]
          omega }
    have hp_mem : p ∈ partsInFinset (S₁ ∪ S₂) n := by
      simp only [partsInFinset, Finset.mem_filter, Finset.mem_univ, true_and, p]
      intro i hi
      rcases Multiset.mem_add.mp hi with hi1 | hi2
      · exact Finset.mem_union_left S₂ (hp₁ i hi1)
      · exact Finset.mem_union_right S₁ (hp₂ i hi2)
    have hf1 : p.parts.filter (· ∈ S₁) = p₁.parts := by
      simp only [p, Multiset.filter_add]
      have h1 : p₁.parts.filter (· ∈ S₁) = p₁.parts :=
        Multiset.filter_eq_self.mpr fun i hi => hp₁ i hi
      have h2 : p₂.parts.filter (· ∈ S₁) = 0 :=
        Multiset.filter_eq_nil.mpr fun i hi => Finset.disjoint_right.mp hdisj (hp₂ i hi)
      rw [h1, h2, add_zero]
    have hf2 : p.parts.filter (· ∈ S₂) = p₂.parts := by
      simp only [p, Multiset.filter_add]
      have h1 : p₁.parts.filter (· ∈ S₂) = 0 :=
        Multiset.filter_eq_nil.mpr fun i hi => Finset.disjoint_left.mp hdisj (hp₁ i hi)
      have h2 : p₂.parts.filter (· ∈ S₂) = p₂.parts :=
        Multiset.filter_eq_self.mpr fun i hi => hp₂ i hi
      rw [h1, h2, zero_add]
    refine ⟨p, hp_mem, ?_⟩
    have hsum1 : (p.parts.filter (· ∈ S₁)).sum = k := by rw [hf1, p₁.parts_sum]
    have hsigma :
        ∀ {k₁ k₂ : ℕ} {a₁ : Nat.Partition k₁} {b₁ : Nat.Partition (n - k₁)}
          {a₂ : Nat.Partition k₂} {b₂ : Nat.Partition (n - k₂)},
          k₁ = k₂ → a₁.parts = a₂.parts → b₁.parts = b₂.parts →
          (⟨k₁, (a₁, b₁)⟩ : Σ k, Nat.Partition k × Nat.Partition (n - k)) = ⟨k₂, (a₂, b₂)⟩ := by
      intro k₁ k₂ a₁ b₁ a₂ b₂ hk ha hb
      subst hk
      exact congrArg (Sigma.mk k₁) (Prod.ext (Nat.Partition.ext ha) (Nat.Partition.ext hb))
    exact hsigma hsum1 hf1 hf2

theorem boundedPartCount_eq_sum_maxPart (K n : ℕ) :
    boundedPartCount K n =
      (if n = 0 then 1 else 0) +
        ∑ M ∈ Finset.Icc 1 K, if M ≤ n then boundedPartCount M (n - M) else 0 := by
  induction K with
  | zero =>
    unfold boundedPartCount
    have hIcc : Finset.Icc 1 0 = ∅ := by simp
    rw [hIcc, partCountSet_empty, Finset.sum_empty, add_zero]
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : K + 1 ∉ Finset.Icc 1 K := by simp
    have hstep :
        boundedPartCount (K + 1) n =
          boundedPartCount K n +
            if K + 1 ≤ n then boundedPartCount (K + 1) (n - (K + 1)) else 0 := by
      unfold boundedPartCount
      rw [hIcc, partCountSet_insert_step (Nat.succ_pos K) hnotmem n, ← hIcc]
    rw [hstep, ih, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le K)), add_assoc]

theorem partCount_eq_sum_maxPart (n : ℕ) :
    partCount n =
      (if n = 0 then 1 else 0) + ∑ M ∈ Finset.Icc 1 n, boundedPartCount M (n - M) := by
  rw [← boundedPartCount_eq_partCount (le_refl n), boundedPartCount_eq_sum_maxPart n n]
  congr 1
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [ite_eq_left (Finset.mem_Icc.mp hM).2]

theorem partCount_eq_bounded_add_tail (K n : ℕ) :
    partCount n =
      boundedPartCount K n + ∑ M ∈ Finset.Icc (K + 1) n, boundedPartCount M (n - M) := by
  by_cases h : n ≤ K
  · have hIcc : Finset.Icc (K + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty, add_zero, boundedPartCount_eq_partCount h]
  · have hKn : K < n := by omega
    rw [partCount_eq_sum_maxPart n, boundedPartCount_eq_sum_maxPart K n, add_assoc]
    congr 1
    have hle :
        (∑ M ∈ Finset.Icc 1 K, if M ≤ n then boundedPartCount M (n - M) else 0) =
          ∑ M ∈ Finset.Icc 1 K, boundedPartCount M (n - M) := by
      refine Finset.sum_congr rfl fun M hM => ?_
      have hMK : M ≤ K := (Finset.mem_Icc.mp hM).2
      rw [ite_eq_left (by omega)]
    rw [hle]
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) n) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    have hunion : Finset.Icc 1 K ∪ Finset.Icc (K + 1) n = Finset.Icc 1 n := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    rw [← Finset.sum_union hdisj, hunion]

/-! ### Section 2: Telescoping Polynomial Bounds -/

private theorem add_pow_succ_le (d a u : ℕ) :
    (u + a) ^ (d + 1) ≤ (d + 1) * a * (u + a) ^ d + u ^ (d + 1) := by
  induction d with
  | zero =>
    simp
    omega
  | succ d ih =>
    have h1 : (u + a) ^ (d + 2) = (u + a) * (u + a) ^ (d + 1) := by ring
    rw [h1]
    have h2 : (u + a) * (u + a) ^ (d + 1) ≤
        (u + a) * ((d + 1) * a * (u + a) ^ d + u ^ (d + 1)) :=
      Nat.mul_le_mul_left (u + a) ih
    have hpow : u ^ (d + 1) ≤ (u + a) ^ (d + 1) :=
      Nat.pow_le_pow_left (Nat.le_add_right u a) (d + 1)
    have h3 : a * u ^ (d + 1) ≤ a * (u + a) ^ (d + 1) :=
      Nat.mul_le_mul_left a hpow
    calc
      (u + a) * (u + a) ^ (d + 1)
          ≤ (u + a) * ((d + 1) * a * (u + a) ^ d + u ^ (d + 1)) := h2
      _ = (d + 1) * a * (u + a) ^ (d + 1) + u ^ (d + 2) + a * u ^ (d + 1) := by ring
      _ ≤ (d + 1) * a * (u + a) ^ (d + 1) + u ^ (d + 2) + a * (u + a) ^ (d + 1) := by omega
      _ = (d + 2) * a * (u + a) ^ (d + 1) + u ^ (d + 2) := by ring

private theorem pow_succ_le_sum_mul_pow (d : ℕ) {a : ℕ} (ha : 0 < a) (r : ℕ) :
    r ^ (d + 1) ≤ ∑ j ∈ Finset.range (r / a + 1), (d + 1) * a * (r - j * a) ^ d := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases har : a ≤ r
    · have hlt : r - a < r := by omega
      have hdiv : r / a = (r - a) / a + 1 := by
        have h1 : r - a + a = r := Nat.sub_add_cancel har
        conv_lhs => rw [← h1]
        rw [Nat.add_div_right _ ha]
      rw [hdiv, Finset.sum_range_succ']
      simp only [zero_mul, Nat.sub_zero]
      have hshift :
          (∑ x ∈ Finset.range ((r - a) / a + 1), (d + 1) * a * (r - (x + 1) * a) ^ d) =
            ∑ x ∈ Finset.range ((r - a) / a + 1), (d + 1) * a * ((r - a) - x * a) ^ d := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have : (x + 1) * a = a + x * a := by ring
        rw [this, ← Nat.sub_sub]
      rw [hshift]
      have hih := ih (r - a) hlt
      have hstep : r ^ (d + 1) ≤ (d + 1) * a * r ^ d + (r - a) ^ (d + 1) := by
        have hEq : r - a + a = r := Nat.sub_add_cancel har
        have := add_pow_succ_le d a (r - a)
        rwa [hEq] at this
      omega
    · have hdiv0 : r / a = 0 := Nat.div_eq_of_lt (by omega)
      simp only [hdiv0, zero_add, Finset.range_one, Finset.sum_singleton, zero_mul, Nat.sub_zero]
      have hra : r ≤ a := by omega
      have h1 : r ^ (d + 1) = r * r ^ d := by ring
      rw [h1]
      have h2 : r * r ^ d ≤ a * r ^ d := Nat.mul_le_mul_right _ hra
      have h3 : a * r ^ d ≤ (d + 1) * a * r ^ d := by
        have : 1 * (a * r ^ d) ≤ (d + 1) * (a * r ^ d) :=
          Nat.mul_le_mul_right _ (Nat.succ_pos d)
        simpa [mul_assoc] using this
      omega

private theorem mul_pow_add_pow_le_add_pow (d a b : ℕ) :
    (d + 1) * a * b ^ d + b ^ (d + 1) ≤ (b + a) ^ (d + 1) := by
  induction d with
  | zero =>
    simp
    omega
  | succ d ih =>
    have h1 : (b + a) ^ (d + 2) = (b + a) * (b + a) ^ (d + 1) := by ring
    have h2 : (b + a) * ((d + 1) * a * b ^ d + b ^ (d + 1)) ≤
        (b + a) * (b + a) ^ (d + 1) :=
      Nat.mul_le_mul_left (b + a) ih
    have h3 :
        (b + a) * ((d + 1) * a * b ^ d + b ^ (d + 1)) =
          ((d + 2) * a * b ^ (d + 1) + b ^ (d + 2)) + (d + 1) * a * a * b ^ d := by
      ring
    calc
      (d + 1 + 1) * a * b ^ (d + 1) + b ^ (d + 1 + 1)
          = (d + 2) * a * b ^ (d + 1) + b ^ (d + 2) := rfl
      _ ≤ ((d + 2) * a * b ^ (d + 1) + b ^ (d + 2)) + (d + 1) * a * a * b ^ d :=
          Nat.le_add_right _ _
      _ = (b + a) * ((d + 1) * a * b ^ d + b ^ (d + 1)) := h3.symm
      _ ≤ (b + a) * (b + a) ^ (d + 1) := h2
      _ = (b + a) ^ (d + 1 + 1) := h1.symm

private theorem sum_mul_pow_le_pow_succ (d : ℕ) {a : ℕ} (ha : 0 < a) (c r : ℕ) :
    (∑ j ∈ Finset.range (r / a + 1), (d + 1) * a * (r - j * a + c) ^ d) ≤
      (r + c + a) ^ (d + 1) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases har : a ≤ r
    · have hlt : r - a < r := by omega
      have hdiv : r / a = (r - a) / a + 1 := by
        have h1 : r - a + a = r := Nat.sub_add_cancel har
        conv_lhs => rw [← h1]
        rw [Nat.add_div_right _ ha]
      rw [hdiv, Finset.sum_range_succ']
      simp only [zero_mul, Nat.sub_zero]
      have hshift :
          (∑ x ∈ Finset.range ((r - a) / a + 1), (d + 1) * a * (r - (x + 1) * a + c) ^ d) =
            ∑ x ∈ Finset.range ((r - a) / a + 1), (d + 1) * a * ((r - a) - x * a + c) ^ d := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have : (x + 1) * a = a + x * a := by ring
        rw [this, ← Nat.sub_sub]
      rw [hshift]
      have hih := ih (r - a) hlt
      have hcancel : r - a + c + a = r + c := by omega
      rw [hcancel] at hih
      have hstep := mul_pow_add_pow_le_add_pow d a (r + c)
      omega
    · have hdiv0 : r / a = 0 := Nat.div_eq_of_lt (by omega)
      simp only [hdiv0, zero_add, Finset.range_one, Finset.sum_singleton, zero_mul, Nat.sub_zero]
      have hstep := mul_pow_add_pow_le_add_pow d a (r + c)
      omega

/-- General telescoping polynomial lower bound relative to any base part set `B ⊆ B ∪ T`
that represents every integer `≥ M₀`. -/
theorem partCountSet_telescoping_lb_of_base {B T : Finset ℕ} {M₀ : ℕ}
    (hdisj : Disjoint B T) (hpos : ∀ a ∈ T, 0 < a)
    (hB : ∀ m, M₀ ≤ m → 1 ≤ partCountSet B m)
    (hT : T.Nonempty) (n : ℕ) :
    (n - M₀) ^ T.card ≤
      T.card.factorial * (∏ a ∈ T, a) * partCountSet (B ∪ T) n := by
  induction T using Finset.induction_on generalizing n with
  | empty =>
    simp at hT
  | insert a T haT ih =>
    have haB : a ∉ B := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a T)
    have ha0 : 0 < a := hpos a (Finset.mem_insert_self a T)
    have haBT : a ∉ B ∪ T := by
      simp [haB, haT]
    have hdisjT : Disjoint B T :=
      Finset.disjoint_of_subset_right (Finset.subset_insert a T) hdisj
    have hposT : ∀ x ∈ T, 0 < x := fun x hx => hpos x (Finset.mem_insert_of_mem hx)
    have hunion : B ∪ insert a T = insert a (B ∪ T) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [hunion, Finset.card_insert_of_notMem haT, Finset.prod_insert haT]
    by_cases hMn : M₀ ≤ n
    · set r := n - M₀
      have hrle : r ≤ n := Nat.sub_le n M₀
      have hqle : r / a ≤ n / a := Nat.div_le_div_right hrle
      have hsum_step := partCountSet_insert_sum (S := B ∪ T) ha0 haBT n
      rw [hsum_step]
      have hsub :
          (∑ j ∈ Finset.range (r / a + 1), partCountSet (B ∪ T) (n - j * a)) ≤
            ∑ j ∈ Finset.range (n / a + 1), partCountSet (B ∪ T) (n - j * a) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hqle))
      have htele := pow_succ_le_sum_mul_pow T.card ha0 r
      calc
        r ^ (T.card + 1)
            ≤ ∑ j ∈ Finset.range (r / a + 1), (T.card + 1) * a * (r - j * a) ^ T.card := htele
        _ ≤ ∑ j ∈ Finset.range (r / a + 1),
              (T.card + 1) * a * (T.card.factorial * (∏ x ∈ T, x) * partCountSet (B ∪ T) (n - j * a)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            refine Nat.mul_le_mul_left ((T.card + 1) * a) ?_
            have hja : j * a ≤ r := by
              have hjlt : j ≤ r / a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              calc
                j * a ≤ (r / a) * a := Nat.mul_le_mul_right a hjlt
                _ ≤ r := Nat.div_mul_le_self r a
            have hsubEq : n - j * a - M₀ = r - j * a := by omega
            by_cases hTe : T = ∅
            · subst hTe
              simp only [Finset.card_empty, pow_zero, Nat.factorial_zero, Finset.prod_empty,
                mul_one, one_mul, Finset.union_empty]
              exact hB (n - j * a) (by omega)
            · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
              have := ih hdisjT hposT hTne (n - j * a)
              rwa [hsubEq] at this
        _ = (T.card + 1).factorial * (a * ∏ x ∈ T, x) *
              ∑ j ∈ Finset.range (r / a + 1), partCountSet (B ∪ T) (n - j * a) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Nat.factorial_succ]
            ring
        _ ≤ (T.card + 1).factorial * (a * ∏ x ∈ T, x) *
              ∑ j ∈ Finset.range (n / a + 1), partCountSet (B ∪ T) (n - j * a) :=
            Nat.mul_le_mul_left _ hsub
    · have hzero : n - M₀ = 0 := by omega
      rw [hzero, zero_pow (Nat.succ_ne_zero T.card)]
      exact Nat.zero_le _

/-- Helper: `{1}` has exactly `1` partition for every `n : ℕ`. -/
theorem partCountSet_singleton_one (n : ℕ) : partCountSet {1} n = 1 := by
  have h1 : ({1} : Finset ℕ) = insert 1 ∅ := rfl
  rw [h1, partCountSet_insert_sum (a := 1) Nat.one_pos (Finset.notMem_empty 1) n]
  simp only [Nat.div_one, mul_one, partCountSet_empty]
  rw [Finset.sum_eq_single n]
  · simp
  · intro j hj hne
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : n - j ≠ 0 := by omega
    simp [hsub]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

/-- Helper: any singleton `{a}` with `0 < a` has at most `1` partition of `n`. -/
theorem partCountSet_singleton_le_one {a : ℕ} (ha : 0 < a) (n : ℕ) :
    partCountSet {a} n ≤ 1 := by
  unfold partCountSet
  refine Finset.card_le_one.mpr ?_
  intro p₁ hp₁ p₂ hp₂
  simp only [partsInFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hp₁ hp₂
  have hrep1 : p₁.parts = Multiset.replicate p₁.parts.card a :=
    Multiset.eq_replicate_card.mpr hp₁
  have hrep2 : p₂.parts = Multiset.replicate p₂.parts.card a :=
    Multiset.eq_replicate_card.mpr hp₂
  have hsum1 : p₁.parts.card * a = n := by
    have := congrArg Multiset.sum hrep1
    rw [p₁.parts_sum, Multiset.sum_replicate, smul_eq_mul] at this
    exact this.symm
  have hsum2 : p₂.parts.card * a = n := by
    have := congrArg Multiset.sum hrep2
    rw [p₂.parts_sum, Multiset.sum_replicate, smul_eq_mul] at this
    exact this.symm
  have hcard : p₁.parts.card = p₂.parts.card :=
    Nat.eq_of_mul_eq_mul_right ha (hsum1.trans hsum2.symm)
  exact Nat.Partition.ext (by rw [hrep1, hrep2, hcard])

/-- Telescoping polynomial lower bound for any finite set `S` of positive integers containing `1`.
Note: `1 ∈ S` is required because for `S = {2}` and `n = 1`, `partCountSet {2} 1 = 0 < 1 = 1^0`;
for sets not containing `1`, use `partCountSet_telescoping_lb_of_base`. -/
theorem partCountSet_telescoping_lb {S : Finset ℕ} (h1 : 1 ∈ S) (hpos : ∀ a ∈ S, 0 < a) (n : ℕ) :
    n ^ (S.card - 1) ≤ (S.card - 1).factorial * (∏ a ∈ S, a) * partCountSet S n := by
  set T := S.erase 1
  have hdisj : Disjoint ({1} : Finset ℕ) T := by
    simp [T]
  have hunion : {1} ∪ T = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, T]
    by_cases hx : x = 1
    · subst hx
      simp [h1]
    · simp [hx]
  have hcard : T.card = S.card - 1 := Finset.card_erase_of_mem h1
  have hprod : ∏ a ∈ S, a = ∏ a ∈ T, a := by
    rw [← Finset.mul_prod_erase S (fun a => a) h1, one_mul]
  by_cases hTe : T = ∅
  · have hS1 : S = {1} := by
      rw [← hunion, hTe, Finset.union_empty]
    subst hS1
    simp [partCountSet_singleton_one]
  · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
    have hposT : ∀ a ∈ T, 0 < a := fun a ha => hpos a (Finset.mem_of_mem_erase ha)
    have hbase : ∀ m, 0 ≤ m → 1 ≤ partCountSet {1} m := fun m _ => by
      rw [partCountSet_singleton_one]
    have hres := partCountSet_telescoping_lb_of_base hdisj hposT hbase hTne n
    simpa [hunion, hcard, hprod] using hres

/-- Telescoping polynomial upper bound for any finite set `S` of positive integers with a chosen
base element `a₀ ∈ S`. -/
theorem partCountSet_telescoping_ub_of_mem {S : Finset ℕ} {a₀ : ℕ}
    (ha₀ : a₀ ∈ S) (hpos : ∀ a ∈ S, 0 < a) (n : ℕ) :
    (S.card - 1).factorial * (∏ a ∈ S.erase a₀, a) * partCountSet S n ≤
      (n + ∑ a ∈ S.erase a₀, a) ^ (S.card - 1) := by
  set T := S.erase a₀
  have hdisj : Disjoint ({a₀} : Finset ℕ) T := by simp [T]
  have hunion : {a₀} ∪ T = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, T]
    by_cases hx : x = a₀
    · subst hx
      simp [ha₀]
    · simp [hx]
  have hcard : T.card = S.card - 1 := Finset.card_erase_of_mem ha₀
  have ha₀pos : 0 < a₀ := hpos a₀ ha₀
  have hposT : ∀ a ∈ T, 0 < a := fun a ha => hpos a (Finset.mem_of_mem_erase ha)
  rw [← hunion]
  have hcard_u : ({a₀} ∪ T).card - 1 = T.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    omega
  rw [hcard_u]
  clear_value T
  clear hcard_u hunion hcard ha₀ hpos S
  induction T using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.card_empty, Nat.factorial_zero, Finset.prod_empty, mul_one, one_mul,
      Finset.union_empty, Finset.sum_empty, add_zero, pow_zero]
    exact partCountSet_singleton_le_one ha₀pos n
  | insert a T haT ih =>
    have ha0 : 0 < a := hposT a (Finset.mem_insert_self a T)
    have ha_ne : a ≠ a₀ := by
      have := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a T)
      simpa using this
    have haU : a ∉ {a₀} ∪ T := by
      simp [ha_ne, haT]
    have hdisjT : Disjoint ({a₀} : Finset ℕ) T :=
      Finset.disjoint_of_subset_right (Finset.subset_insert a T) hdisj
    have hposT' : ∀ x ∈ T, 0 < x := fun x hx => hposT x (Finset.mem_insert_of_mem hx)
    have hunion' : {a₀} ∪ insert a T = insert a ({a₀} ∪ T) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [hunion', Finset.card_insert_of_notMem haT, Finset.prod_insert haT, Finset.sum_insert haT,
      partCountSet_insert_sum ha0 haU n]
    calc
      (T.card + 1).factorial * (a * ∏ x ∈ T, x) *
          ∑ j ∈ Finset.range (n / a + 1), partCountSet ({a₀} ∪ T) (n - j * a)
          = ∑ j ∈ Finset.range (n / a + 1),
              (T.card + 1) * a *
                (T.card.factorial * (∏ x ∈ T, x) * partCountSet ({a₀} ∪ T) (n - j * a)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Nat.factorial_succ]
            ring
      _ ≤ ∑ j ∈ Finset.range (n / a + 1),
            (T.card + 1) * a * (n - j * a + ∑ x ∈ T, x) ^ T.card := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact Nat.mul_le_mul_left _ (ih (n - j * a) hdisjT hposT')
      _ ≤ (n + ∑ x ∈ T, x + a) ^ (T.card + 1) :=
          sum_mul_pow_le_pow_succ T.card ha0 (∑ x ∈ T, x) n
      _ = (n + (a + ∑ x ∈ T, x)) ^ (T.card + 1) := by
          congr 1
          omega

/-- Telescoping polynomial upper bound for any finite set `S` of positive integers containing `1`. -/
theorem partCountSet_telescoping_ub {S : Finset ℕ} (h1 : 1 ∈ S) (hpos : ∀ a ∈ S, 0 < a) (n : ℕ) :
    (S.card - 1).factorial * (∏ a ∈ S, a) * partCountSet S n ≤
      (n + ∑ a ∈ S, a) ^ (S.card - 1) := by
  have hprod : ∏ a ∈ S, a = ∏ a ∈ S.erase 1, a := by
    rw [← Finset.mul_prod_erase S (fun a => a) h1, one_mul]
  have hsum : ∑ a ∈ S.erase 1, a ≤ ∑ a ∈ S, a :=
    Finset.sum_le_sum_of_subset (Finset.erase_subset 1 S)
  rw [hprod]
  exact (partCountSet_telescoping_ub_of_mem h1 hpos n).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_left hsum n) _)

private theorem prod_Icc_one_eq_factorial (K : ℕ) :
    ∏ a ∈ Finset.Icc 1 K, a = K.factorial := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le K)), ih, Nat.factorial_succ,
      mul_comm]

private theorem sum_Icc_one_eq_tri (K : ℕ) :
    ∑ a ∈ Finset.Icc 1 K, a = K * (K + 1) / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le K)), ih]
    have h2 : 2 ∣ K * (K + 1) := Nat.even_mul_succ_self K |>.two_dvd
    have hmul : 2 * (K * (K + 1) / 2 + (K + 1)) = (K + 1) * (K + 2) := by
      calc
        2 * (K * (K + 1) / 2 + (K + 1)) = 2 * (K * (K + 1) / 2) + 2 * (K + 1) := by ring
        _ = K * (K + 1) + 2 * (K + 1) := by rw [Nat.mul_div_cancel' h2]
        _ = (K + 1) * (K + 2) := by ring
    exact Nat.eq_div_of_mul_eq_right (by decide) hmul

theorem boundedPartCount_telescoping_lb {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    n ^ (K - 1) ≤ (K - 1).factorial * K.factorial * boundedPartCount K n := by
  have h1 : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
  have hpos : ∀ a ∈ Finset.Icc 1 K, 0 < a := fun a ha => (Finset.mem_Icc.mp ha).1
  have hcard : (Finset.Icc 1 K).card = K := by simp
  have hres := partCountSet_telescoping_lb h1 hpos n
  simpa [boundedPartCount, hcard, prod_Icc_one_eq_factorial] using hres

theorem boundedPartCount_telescoping_ub {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    (K - 1).factorial * K.factorial * boundedPartCount K n ≤
      (n + K * (K + 1) / 2) ^ (K - 1) := by
  have h1 : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
  have hpos : ∀ a ∈ Finset.Icc 1 K, 0 < a := fun a ha => (Finset.mem_Icc.mp ha).1
  have hcard : (Finset.Icc 1 K).card = K := by simp
  have hres := partCountSet_telescoping_ub h1 hpos n
  simpa [boundedPartCount, hcard, prod_Icc_one_eq_factorial, sum_Icc_one_eq_tri] using hres

/-! ### Section 3: Generic Shifted-Bucket Domination Lemmas -/

theorem sum_bounded_le_shifted_2 {L m : ℕ} (hL : 1 ≤ L) {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (E : ι → ℕ) (f : ι → ℕ × ℕ)
    (hf_inj : Set.InjOn f I) (hf_b : ∀ i ∈ I, 1 ≤ (f i).2)
    (hf_le : ∀ i ∈ I, (f i).1 * (L + 1) + (f i).2 * (L + 2) ≤ E i) :
    (∑ i ∈ I, if E i ≤ m then boundedPartCount L (m - E i) else 0) ≤
      if L + 2 ≤ m then boundedPartCount (L + 2) (m - (L + 2)) else 0 := by
  by_cases hm : L + 2 ≤ m
  · rw [ite_eq_left hm]
    set M := m - (L + 2)
    set I' := I.filter (fun i => E i ≤ m)
    have hsum_filter :
        (∑ i ∈ I, if E i ≤ m then boundedPartCount L (m - E i) else 0) =
          ∑ i ∈ I', boundedPartCount L (m - E i) := by
      rw [Finset.sum_filter]
    rw [hsum_filter]
    let w : ι → ℕ := fun i => (f i).1 * (L + 1) + ((f i).2 - 1) * (L + 2)
    have hw_le : ∀ i ∈ I', w i ≤ M ∧ m - E i ≤ M - w i := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiI, hEm⟩
      have hb := hf_b i hiI
      have hle := hf_le i hiI
      have hmul : ((f i).2 - 1) * (L + 2) + (L + 2) = (f i).2 * (L + 2) := by
        calc
          ((f i).2 - 1) * (L + 2) + (L + 2) = ((f i).2 - 1 + 1) * (L + 2) := by ring
          _ = (f i).2 * (L + 2) := by rw [Nat.sub_add_cancel hb]
      dsimp only [w, M]
      omega
    have hmono :
        (∑ i ∈ I', boundedPartCount L (m - E i)) ≤
          ∑ i ∈ I', boundedPartCount L (M - w i) :=
      Finset.sum_le_sum fun i hi => boundedPartCount_mono_n hL (hw_le i hi).2
    refine hmono.trans ?_
    unfold boundedPartCount partCountSet
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn
      (fun x : Σ i : ι, Nat.Partition (M - w i) =>
        let i := x.1
        let p := x.2
        if h : i ∈ I' then
          { parts := p.parts + Multiset.replicate (f i).1 (L + 1) +
              Multiset.replicate ((f i).2 - 1) (L + 2)
            parts_pos := by
              intro y hy
              rcases Multiset.mem_add.mp hy with hy12 | hy3
              · rcases Multiset.mem_add.mp hy12 with hy1 | hy2
                · exact p.parts_pos hy1
                · rw [Multiset.mem_replicate] at hy2
                  omega
              · rw [Multiset.mem_replicate] at hy3
                omega
            parts_sum := by
              have hwi := (hw_le i h).1
              rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate,
                Multiset.sum_replicate, smul_eq_mul, smul_eq_mul, p.parts_sum]
              dsimp only [w, i] at hwi ⊢
              omega }
        else default)
      ?maps ?inj
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_sigma, partsInFinset, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx ⊢
      rcases hx with ⟨hi', hp⟩
      rw [dite_eq_left hi']
      intro y hy
      rcases Multiset.mem_add.mp hy with hy12 | hy3
      · rcases Multiset.mem_add.mp hy12 with hy1 | hy2
        · have hyL := Finset.mem_Icc.mp (hp y hy1)
          exact Finset.mem_Icc.mpr ⟨hyL.1, by omega⟩
        · rw [Multiset.mem_replicate] at hy2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rw [Multiset.mem_replicate] at hy3
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rintro ⟨i₁, p₁⟩ hx₁ ⟨i₂, p₂⟩ hx₂ hEq
      simp only [Finset.mem_coe, Finset.mem_sigma, partsInFinset, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx₁ hx₂
      rcases hx₁ with ⟨hi₁, hp₁⟩
      rcases hx₂ with ⟨hi₂, hp₂⟩
      dsimp only at hEq
      rw [dite_eq_left hi₁, dite_eq_left hi₂] at hEq
      have hparts :
          p₁.parts + Multiset.replicate (f i₁).1 (L + 1) +
            Multiset.replicate ((f i₁).2 - 1) (L + 2) =
          p₂.parts + Multiset.replicate (f i₂).1 (L + 1) +
            Multiset.replicate ((f i₂).2 - 1) (L + 2) :=
        congrArg Nat.Partition.parts hEq
      have hp1_c1 : p₁.parts.count (L + 1) = 0 :=
        Multiset.count_eq_zero.mpr fun h => by
          have := Finset.mem_Icc.mp (hp₁ (L + 1) h); omega
      have hp2_c1 : p₂.parts.count (L + 1) = 0 :=
        Multiset.count_eq_zero.mpr fun h => by
          have := Finset.mem_Icc.mp (hp₂ (L + 1) h); omega
      have hp1_c2 : p₁.parts.count (L + 2) = 0 :=
        Multiset.count_eq_zero.mpr fun h => by
          have := Finset.mem_Icc.mp (hp₁ (L + 2) h); omega
      have hp2_c2 : p₂.parts.count (L + 2) = 0 :=
        Multiset.count_eq_zero.mpr fun h => by
          have := Finset.mem_Icc.mp (hp₂ (L + 2) h); omega
      have hc1 : (f i₁).1 = (f i₂).1 := by
        have h := congrArg (Multiset.count (L + 1)) hparts
        simp [Multiset.count_add, Multiset.count_replicate, hp1_c1, hp2_c1] at h
        exact h
      have hc2 : (f i₁).2 - 1 = (f i₂).2 - 1 := by
        have h := congrArg (Multiset.count (L + 2)) hparts
        simp [Multiset.count_add, Multiset.count_replicate, hp1_c2, hp2_c2] at h
        exact h
      have hi₁I : i₁ ∈ I := (Finset.mem_filter.mp hi₁).1
      have hi₂I : i₂ ∈ I := (Finset.mem_filter.mp hi₂).1
      have hb1 := hf_b i₁ hi₁I
      have hb2 := hf_b i₂ hi₂I
      have hfEq : f i₁ = f i₂ := Prod.ext hc1 (by omega)
      have hiEq : i₁ = i₂ := hf_inj hi₁I hi₂I hfEq
      subst hiEq
      have hpEq : p₁ = p₂ :=
        Nat.Partition.ext (add_right_cancel (add_right_cancel hparts))
      subst hpEq
      rfl
  · rw [ite_eq_right hm]
    have hzero : ∀ i ∈ I, ¬ E i ≤ m := by
      intro i hi hEm
      have hb := hf_b i hi
      have hle := hf_le i hi
      have hmul : L + 2 ≤ (f i).2 * (L + 2) := by
        calc
          L + 2 = 1 * (L + 2) := (one_mul _).symm
          _ ≤ (f i).2 * (L + 2) := Nat.mul_le_mul_right _ hb
      omega
    have hsum0 : (∑ i ∈ I, if E i ≤ m then boundedPartCount L (m - E i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [ite_eq_right (hzero i hi)]
    omega

theorem sum_bounded_le_shifted_3 {L m : ℕ} (hL : 1 ≤ L) {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (E : ι → ℕ) (f : ι → ℕ × ℕ × ℕ)
    (hf_inj : Set.InjOn f I) (hf_c : ∀ i ∈ I, 1 ≤ (f i).2.2)
    (hf_le : ∀ i ∈ I, (f i).1 * (L + 1) + (f i).2.1 * (L + 2) + (f i).2.2 * (L + 3) ≤ E i) :
    (∑ i ∈ I, if E i ≤ m then boundedPartCount L (m - E i) else 0) ≤
      if L + 3 ≤ m then boundedPartCount (L + 3) (m - (L + 3)) else 0 := by
  by_cases hm : L + 3 ≤ m
  · rw [ite_eq_left hm]
    set M := m - (L + 3)
    set I' := I.filter (fun i => E i ≤ m)
    have hsum_filter :
        (∑ i ∈ I, if E i ≤ m then boundedPartCount L (m - E i) else 0) =
          ∑ i ∈ I', boundedPartCount L (m - E i) := by
      rw [Finset.sum_filter]
    rw [hsum_filter]
    let w : ι → ℕ :=
      fun i => (f i).1 * (L + 1) + (f i).2.1 * (L + 2) + ((f i).2.2 - 1) * (L + 3)
    have hw_le : ∀ i ∈ I', w i ≤ M ∧ m - E i ≤ M - w i := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiI, hEm⟩
      have hc := hf_c i hiI
      have hle := hf_le i hiI
      have hmul : ((f i).2.2 - 1) * (L + 3) + (L + 3) = (f i).2.2 * (L + 3) := by
        calc
          ((f i).2.2 - 1) * (L + 3) + (L + 3) = ((f i).2.2 - 1 + 1) * (L + 3) := by ring
          _ = (f i).2.2 * (L + 3) := by rw [Nat.sub_add_cancel hc]
      dsimp only [w, M]
      omega
    have hmono :
        (∑ i ∈ I', boundedPartCount L (m - E i)) ≤
          ∑ i ∈ I', boundedPartCount L (M - w i) :=
      Finset.sum_le_sum fun i hi => boundedPartCount_mono_n hL (hw_le i hi).2
    refine hmono.trans ?_
    unfold boundedPartCount partCountSet
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn
      (fun x : Σ i : ι, Nat.Partition (M - w i) =>
        let i := x.1
        let p := x.2
        if h : i ∈ I' then
          { parts := p.parts + Multiset.replicate (f i).1 (L + 1) +
              Multiset.replicate (f i).2.1 (L + 2) +
              Multiset.replicate ((f i).2.2 - 1) (L + 3)
            parts_pos := by
              intro y hy
              rcases Multiset.mem_add.mp hy with hy123 | hy4
              · rcases Multiset.mem_add.mp hy123 with hy12 | hy3
                · rcases Multiset.mem_add.mp hy12 with hy1 | hy2
                  · exact p.parts_pos hy1
                  · rw [Multiset.mem_replicate] at hy2
                    omega
                · rw [Multiset.mem_replicate] at hy3
                  omega
              · rw [Multiset.mem_replicate] at hy4
                omega
            parts_sum := by
              have hwi := (hw_le i h).1
              rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_add,
                Multiset.sum_replicate, Multiset.sum_replicate, Multiset.sum_replicate,
                smul_eq_mul, smul_eq_mul, smul_eq_mul, p.parts_sum]
              dsimp only [w, i] at hwi ⊢
              omega }
        else default)
      ?maps ?inj
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_sigma, partsInFinset, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx ⊢
      rcases hx with ⟨hi', hp⟩
      rw [dite_eq_left hi']
      intro y hy
      rcases Multiset.mem_add.mp hy with hy123 | hy4
      · rcases Multiset.mem_add.mp hy123 with hy12 | hy3
        · rcases Multiset.mem_add.mp hy12 with hy1 | hy2
          · have hyL := Finset.mem_Icc.mp (hp y hy1)
            exact Finset.mem_Icc.mpr ⟨hyL.1, by omega⟩
          · rw [Multiset.mem_replicate] at hy2
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · rw [Multiset.mem_replicate] at hy3
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rw [Multiset.mem_replicate] at hy4
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rintro ⟨i₁, p₁⟩ hx₁ ⟨i₂, p₂⟩ hx₂ hEq
      simp only [Finset.mem_coe, Finset.mem_sigma, partsInFinset, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx₁ hx₂
      rcases hx₁ with ⟨hi₁, hp₁⟩
      rcases hx₂ with ⟨hi₂, hp₂⟩
      dsimp only at hEq
      rw [dite_eq_left hi₁, dite_eq_left hi₂] at hEq
      have hparts :
          p₁.parts + Multiset.replicate (f i₁).1 (L + 1) +
            Multiset.replicate (f i₁).2.1 (L + 2) +
            Multiset.replicate ((f i₁).2.2 - 1) (L + 3) =
          p₂.parts + Multiset.replicate (f i₂).1 (L + 1) +
            Multiset.replicate (f i₂).2.1 (L + 2) +
            Multiset.replicate ((f i₂).2.2 - 1) (L + 3) :=
        congrArg Nat.Partition.parts hEq
      have hzero_p : ∀ {m' : ℕ} {p : Nat.Partition m'} {k : ℕ},
          (∀ y ∈ p.parts, y ∈ Finset.Icc 1 L) → L < k → p.parts.count k = 0 := by
        intro m' p k hp hk
        exact Multiset.count_eq_zero.mpr fun h => by
          have := Finset.mem_Icc.mp (hp k h); omega
      have hc1 : (f i₁).1 = (f i₂).1 := by
        have h := congrArg (Multiset.count (L + 1)) hparts
        simp [Multiset.count_add, Multiset.count_replicate,
          hzero_p hp₁ (by omega : L < L + 1), hzero_p hp₂ (by omega : L < L + 1)] at h
        exact h
      have hc2 : (f i₁).2.1 = (f i₂).2.1 := by
        have h := congrArg (Multiset.count (L + 2)) hparts
        simp [Multiset.count_add, Multiset.count_replicate,
          hzero_p hp₁ (by omega : L < L + 2), hzero_p hp₂ (by omega : L < L + 2)] at h
        exact h
      have hc3 : (f i₁).2.2 - 1 = (f i₂).2.2 - 1 := by
        have h := congrArg (Multiset.count (L + 3)) hparts
        simp [Multiset.count_add, Multiset.count_replicate,
          hzero_p hp₁ (by omega : L < L + 3), hzero_p hp₂ (by omega : L < L + 3)] at h
        exact h
      have hi₁I : i₁ ∈ I := (Finset.mem_filter.mp hi₁).1
      have hi₂I : i₂ ∈ I := (Finset.mem_filter.mp hi₂).1
      have hc1' := hf_c i₁ hi₁I
      have hc2' := hf_c i₂ hi₂I
      have hfEq : f i₁ = f i₂ := Prod.ext hc1 (Prod.ext hc2 (by omega))
      have hiEq : i₁ = i₂ := hf_inj hi₁I hi₂I hfEq
      subst hiEq
      have hpEq : p₁ = p₂ :=
        Nat.Partition.ext (add_right_cancel (add_right_cancel (add_right_cancel hparts)))
      subst hpEq
      rfl
  · rw [ite_eq_right hm]
    have hzero : ∀ i ∈ I, ¬ E i ≤ m := by
      intro i hi hEm
      have hc := hf_c i hi
      have hle := hf_le i hi
      have hmul : L + 3 ≤ (f i).2.2 * (L + 3) := by
        calc
          L + 3 = 1 * (L + 3) := (one_mul _).symm
          _ ≤ (f i).2.2 * (L + 3) := Nat.mul_le_mul_right _ hc
      omega
    have hsum0 : (∑ i ∈ I, if E i ≤ m then boundedPartCount L (m - E i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [ite_eq_right (hzero i hi)]
    omega

/-! ### Section 4: Gap-Coordinate and Conjugation Engine -/

private theorem antitone_of_step_le {L : ℕ} {v : Fin L → ℕ}
    (hv : ∀ i : Fin L, (hi : i.1 + 1 < L) → v ⟨i.1 + 1, hi⟩ ≤ v i) :
    Antitone v := by
  intro i j hij
  have haux : ∀ d (a : ℕ) (ha : a + d < L), v ⟨a + d, ha⟩ ≤ v ⟨a, by omega⟩ := by
    intro d
    induction d with
    | zero => intro a ha; exact le_rfl
    | succ d ih =>
      intro a ha
      have h1 : v ⟨a + d + 1, ha⟩ ≤ v ⟨a + d, by omega⟩ := hv ⟨a + d, by omega⟩ ha
      have h2 : v ⟨a + d, by omega⟩ ≤ v ⟨a, by omega⟩ := ih a (by omega)
      exact h1.trans h2
  have h1 : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
  have h2 : (⟨i.1, i.2⟩ : Fin L) = i := Fin.ext rfl
  have hres := haux (j.1 - i.1) i.1 (by omega)
  rwa [h1, h2] at hres

private theorem strictAnti_of_step_lt {L : ℕ} {v : Fin L → ℕ}
    (hv : ∀ i : Fin L, (hi : i.1 + 1 < L) → v ⟨i.1 + 1, hi⟩ < v i) :
    StrictAnti v := by
  intro i j hij
  have haux : ∀ d (a : ℕ) (ha : a + (d + 1) < L), v ⟨a + (d + 1), ha⟩ < v ⟨a, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro a ha
      exact hv ⟨a, by omega⟩ ha
    | succ d ih =>
      intro a ha
      have h1 : v ⟨a + (d + 1) + 1, ha⟩ < v ⟨a + (d + 1), by omega⟩ :=
        hv ⟨a + (d + 1), by omega⟩ ha
      have h2 : v ⟨a + (d + 1), by omega⟩ < v ⟨a, by omega⟩ := ih a (by omega)
      exact h1.trans h2
  have h1 : (⟨i.1 + (j.1 - i.1 - 1 + 1), by omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
  have h2 : (⟨i.1, i.2⟩ : Fin L) = i := Fin.ext rfl
  have hres := haux (j.1 - i.1 - 1) i.1 (by omega)
  rwa [h1, h2] at hres

/-- Exact equivalence between multisets of cardinality `L` and weakly decreasing vectors
`v : Fin L → ℕ`, obtained by sorting in descending order. -/
def sortedListEquiv (L : ℕ) :
    {s : Multiset ℕ // s.card = L} ≃
      {v : Fin L → ℕ // ∀ i : Fin L, (hi : i.1 + 1 < L) → v ⟨i.1 + 1, hi⟩ ≤ v i} where
  toFun s :=
    ⟨fun i => (s.1.sort (· ≥ ·))[i.1]'(by rw [Multiset.length_sort, s.2]; exact i.2),
     by
       intro i hi
       have hpair : (s.1.sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort s.1 (· ≥ ·)
       have hget := List.pairwise_iff_getElem.mp hpair i.1 (i.1 + 1)
         (by rw [Multiset.length_sort, s.2]; exact i.2)
         (by rw [Multiset.length_sort, s.2]; exact hi)
         (Nat.lt_succ_self i.1)
       exact hget⟩
  invFun v :=
    ⟨(List.ofFn v.1 : Multiset ℕ), by simp⟩
  left_inv s := by
    apply Subtype.ext
    dsimp only
    have hl : List.ofFn
        (fun i : Fin L => (s.1.sort (· ≥ ·))[i.1]'(by rw [Multiset.length_sort, s.2]; exact i.2)) =
        s.1.sort (· ≥ ·) := by
      refine List.ext_getElem (by rw [List.length_ofFn, Multiset.length_sort, s.2]) fun n h1 h2 => ?_
      simp
    rw [hl, Multiset.sort_eq]
  right_inv v := by
    apply Subtype.ext
    have hanti : Antitone v.1 := antitone_of_step_le v.2
    have hpair_ofFn : (List.ofFn v.1).Pairwise (· ≥ ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn]
      exact hanti (Nat.le_of_lt hij)
    have hperm : ((List.ofFn v.1 : Multiset ℕ).sort (· ≥ ·)).Perm (List.ofFn v.1) := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    have hsort : (List.ofFn v.1 : Multiset ℕ).sort (· ≥ ·) = List.ofFn v.1 :=
      hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
        (Multiset.pairwise_sort _ _) hpair_ofFn
    funext i
    simp [hsort]

theorem sortedListEquiv_symm_val (L : ℕ)
    (v : {v : Fin L → ℕ // ∀ i : Fin L, (hi : i.1 + 1 < L) → v ⟨i.1 + 1, hi⟩ ≤ v i}) :
    ((sortedListEquiv L).symm v).1 = (List.ofFn v.1 : Multiset ℕ) := rfl

theorem sortedListEquiv_antitone (L : ℕ) (s : {s : Multiset ℕ // s.card = L}) :
    Antitone (sortedListEquiv L s).1 :=
  antitone_of_step_le (sortedListEquiv L s).2

theorem sortedListEquiv_sum (L : ℕ) (s : {s : Multiset ℕ // s.card = L}) :
    (∑ i : Fin L, (sortedListEquiv L s).1 i) = s.1.sum := by
  have h : (List.ofFn (sortedListEquiv L s).1 : Multiset ℕ) = s.1 :=
    congrArg Subtype.val ((sortedListEquiv L).left_inv s)
  have hsum := congrArg Multiset.sum h
  simpa [List.sum_ofFn] using hsum

theorem sortedListEquiv_mem (L : ℕ) (s : {s : Multiset ℕ // s.card = L}) (x : ℕ) :
    x ∈ s.1 ↔ ∃ i : Fin L, (sortedListEquiv L s).1 i = x := by
  have h : (List.ofFn (sortedListEquiv L s).1 : Multiset ℕ) = s.1 :=
    congrArg Subtype.val ((sortedListEquiv L).left_inv s)
  rw [← h, Multiset.mem_coe, List.mem_ofFn]

theorem sortedListEquiv_nodup_iff (L : ℕ) (s : {s : Multiset ℕ // s.card = L}) :
    s.1.Nodup ↔
      ∀ i : Fin L, (hi : i.1 + 1 < L) →
        (sortedListEquiv L s).1 ⟨i.1 + 1, hi⟩ < (sortedListEquiv L s).1 i := by
  have h : (List.ofFn (sortedListEquiv L s).1 : Multiset ℕ) = s.1 :=
    congrArg Subtype.val ((sortedListEquiv L).left_inv s)
  rw [← h, Multiset.coe_nodup, List.nodup_ofFn]
  constructor
  · intro hinj i hi
    have hle := (sortedListEquiv L s).2 i hi
    have hne : (sortedListEquiv L s).1 ⟨i.1 + 1, hi⟩ ≠ (sortedListEquiv L s).1 i := by
      intro heq
      have := hinj heq
      have hval := congrArg Fin.val this
      dsimp at hval
      omega
    omega
  · intro hlt
    exact (strictAnti_of_step_lt hlt).injective

theorem sortedListEquiv_all_ge_iff (L : ℕ) (s : {s : Multiset ℕ // s.card = L}) (c : ℕ) :
    (∀ x ∈ s.1, c ≤ x) ↔ ∀ i : Fin L, c ≤ (sortedListEquiv L s).1 i := by
  constructor
  · intro h i
    exact h _ ((sortedListEquiv_mem L s _).mpr ⟨i, rfl⟩)
  · intro h x hx
    rcases (sortedListEquiv_mem L s x).mp hx with ⟨i, rfl⟩
    exact h i

theorem sortedListEquiv_all_le_iff (L : ℕ) (s : {s : Multiset ℕ // s.card = L}) (c : ℕ) :
    (∀ x ∈ s.1, x ≤ c) ↔ ∀ i : Fin L, (sortedListEquiv L s).1 i ≤ c := by
  constructor
  · intro h i
    exact h _ ((sortedListEquiv_mem L s _).mpr ⟨i, rfl⟩)
  · intro h x hx
    rcases (sortedListEquiv_mem L s x).mp hx with ⟨i, rfl⟩
    exact h i

/-- Helper: cardinality of `{i : Fin L | i ≤ j}` is `j.1 + 1`. -/
private theorem card_filter_le_fin {L : ℕ} (j : Fin L) :
    (Finset.univ.filter (fun i : Fin L => i ≤ j)).card = j.1 + 1 := by
  rw [← Finset.card_range (j.1 + 1)]
  refine Finset.card_bij (fun i _ => i.1) ?hi ?inj ?surj
  · intro i hi
    have hij : i.1 ≤ j.1 := (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro k hk
    have hklt : k < j.1 + 1 := Finset.mem_range.mp hk
    refine ⟨⟨k, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega

/-- Helper: double-sum identity relating suffix-summed entries `v i = ∑ j ≥ i, g j`
to weighted gap sums `∑ j, (j + 1) * g j`. -/
private theorem sum_suffix_eq_sum_weighted {L : ℕ} (g : Fin L → ℕ) :
    (∑ i : Fin L, ∑ j ∈ Finset.univ.filter (fun j : Fin L => i ≤ j), g j) =
      ∑ j : Fin L, (j.1 + 1) * g j := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, card_filter_le_fin j]

/-- Helper: step relation for suffix sums `v i = g i + v (i + 1)`. -/
private theorem suffix_sum_step {L : ℕ} (g : Fin L → ℕ) (i : Fin L) (hi : i.1 + 1 < L) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin L => i ≤ j), g j) =
      g i + ∑ j ∈ Finset.univ.filter (fun j : Fin L => ⟨i.1 + 1, hi⟩ ≤ j), g j := by
  have hset :
      Finset.univ.filter (fun j : Fin L => i ≤ j) =
        insert i (Finset.univ.filter (fun j : Fin L => ⟨i.1 + 1, hi⟩ ≤ j)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.ext_iff]
    omega
  have hni : i ∉ Finset.univ.filter (fun j : Fin L => ⟨i.1 + 1, hi⟩ ≤ j) := by
    simp [Fin.le_def]
  rw [hset, Finset.sum_insert hni]

/-- Helper: last-index suffix sum equals `g i`. -/
private theorem suffix_sum_last {L : ℕ} (g : Fin L → ℕ) (i : Fin L) (hi : ¬ i.1 + 1 < L) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin L => i ≤ j), g j) = g i := by
  have hset : Finset.univ.filter (fun j : Fin L => i ≤ j) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
      Fin.ext_iff]
    omega
  rw [hset, Finset.sum_singleton]

/-- Exact equivalence between weakly decreasing `Fin L → ℕ` vectors of sum `m`
and gap vectors `g : Fin L → ℕ` with `∑ j, (j + 1) * g j = m`. -/
def decVecEquivGapVec (L m : ℕ) :
    {v : Fin L → ℕ // (∀ i : Fin L, (hi : i.1 + 1 < L) → v ⟨i.1 + 1, hi⟩ ≤ v i) ∧
      (∑ i : Fin L, v i) = m} ≃
    {g : Fin L → ℕ // (∑ j : Fin L, (j.1 + 1) * g j) = m} where
  toFun v :=
    let g : Fin L → ℕ := fun j => if h : j.1 + 1 < L then v.1 j - v.1 ⟨j.1 + 1, h⟩ else v.1 j
    have hrec : ∀ i : Fin L, (∑ j ∈ Finset.univ.filter (fun j : Fin L => i ≤ j), g j) = v.1 i := by
      have haux : ∀ d (i : Fin L), L - 1 - i.1 = d →
          (∑ j ∈ Finset.univ.filter (fun j : Fin L => i ≤ j), g j) = v.1 i := by
        intro d
        induction d with
        | zero =>
          intro i hd
          have hlast : ¬ i.1 + 1 < L := by omega
          rw [suffix_sum_last g i hlast]
          simp [g, hlast]
        | succ d ih =>
          intro i hd
          have hlt : i.1 + 1 < L := by omega
          rw [suffix_sum_step g i hlt]
          have hih := ih ⟨i.1 + 1, hlt⟩ (by dsimp; omega)
          rw [hih]
          have hle := v.2.1 i hlt
          simp only [g, dite_eq_left hlt]
          omega
      intro i
      exact haux (L - 1 - i.1) i rfl
    ⟨g, by
      rw [← sum_suffix_eq_sum_weighted g]
      simp_rw [hrec]
      exact v.2.2⟩
  invFun g :=
    ⟨fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin L => i ≤ j), g.1 j,
     ⟨fun i hi => by
        dsimp only
        rw [suffix_sum_step g.1 i hi]
        exact Nat.le_add_left _ _,
      by
        rw [sum_suffix_eq_sum_weighted g.1]
        exact g.2⟩⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    dsimp only
    let g : Fin L → ℕ := fun j => if h : j.1 + 1 < L then v.1 j - v.1 ⟨j.1 + 1, h⟩ else v.1 j
    have haux : ∀ d (k : Fin L), L - 1 - k.1 = d →
        (∑ j ∈ Finset.univ.filter (fun j : Fin L => k ≤ j), g j) = v.1 k := by
      intro d
      induction d with
      | zero =>
        intro k hd
        have hlast : ¬ k.1 + 1 < L := by omega
        rw [suffix_sum_last g k hlast]
        simp [g, hlast]
      | succ d ih =>
        intro k hd
        have hlt : k.1 + 1 < L := by omega
        rw [suffix_sum_step g k hlt]
        have hih := ih ⟨k.1 + 1, hlt⟩ (by dsimp; omega)
        rw [hih]
        have hle := v.2.1 k hlt
        simp only [g, dite_eq_left hlt]
        omega
    exact haux (L - 1 - i.1) i rfl
  right_inv g := by
    apply Subtype.ext
    funext j
    dsimp only
    split_ifs with h
    · rw [suffix_sum_step g.1 j h]
      omega
    · exact suffix_sum_last g.1 j h

/-- Exact equivalence between gap vectors `g : Fin L → ℕ` with `∑ j, (j + 1) * g j = m`
and partitions of `m` with all parts at most `L`. -/
def gapVecEquivBoundedPart (L m : ℕ) :
    {g : Fin L → ℕ // (∑ j : Fin L, (j.1 + 1) * g j) = m} ≃
    {p : Nat.Partition m // ∀ x ∈ p.parts, x ≤ L} where
  toFun g :=
    ⟨{ parts := ∑ j : Fin L, Multiset.replicate (g.1 j) (j.1 + 1)
       parts_pos := by
         intro x hx
         rcases Multiset.mem_sum.mp hx with ⟨j, _, hxj⟩
         rw [Multiset.mem_replicate] at hxj
         omega
       parts_sum := by
         have hsum :
             (∑ j : Fin L, Multiset.replicate (g.1 j) (j.1 + 1)).sum =
               ∑ j : Fin L, (Multiset.replicate (g.1 j) (j.1 + 1)).sum :=
           map_sum Multiset.sumAddMonoidHom _ _
         rw [hsum]
         simp only [Multiset.sum_replicate, smul_eq_mul]
         exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans g.2 },
     by
       intro x hx
       dsimp only at hx
       rcases Multiset.mem_sum.mp hx with ⟨j, _, hxj⟩
       rw [Multiset.mem_replicate] at hxj
       omega⟩
  invFun p :=
    ⟨fun j => p.1.parts.count (j.1 + 1), by
      have hsub : p.1.parts.toFinset ⊆ Finset.Icc 1 L := by
        intro x hx
        have hxp : x ∈ p.1.parts := Multiset.mem_toFinset.mp hx
        exact Finset.mem_Icc.mpr ⟨p.1.parts_pos hxp, p.2 x hxp⟩
      have hsumIcc : ∑ x ∈ Finset.Icc 1 L, p.1.parts.count x * x = m := by
        have h1 : ∑ x ∈ p.1.parts.toFinset, p.1.parts.count x * x =
            ∑ x ∈ Finset.Icc 1 L, p.1.parts.count x * x := by
          refine Finset.sum_subset hsub fun x _ hx => ?_
          have hnot : x ∉ p.1.parts := fun h => hx (Multiset.mem_toFinset.mpr h)
          simp [Multiset.count_eq_zero.mpr hnot]
        rw [← h1]
        simp_rw [← smul_eq_mul]
        rw [← Finset.sum_multiset_count]
        exact p.1.parts_sum
      refine Eq.trans ?_ hsumIcc
      refine Finset.sum_bij (fun j _ => j.1 + 1) ?hi ?inj ?surj ?eq
      · intro j _
        exact Finset.mem_Icc.mpr ⟨Nat.succ_pos j.1, j.2⟩
      · intro j₁ _ j₂ _ h
        exact Fin.ext (by omega)
      · intro x hx
        rcases Finset.mem_Icc.mp hx with ⟨hx1, hxL⟩
        exact ⟨⟨x - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro j _
        exact mul_comm _ _⟩
  left_inv g := by
    apply Subtype.ext
    funext k
    dsimp only
    have hcount :
        (∑ j : Fin L, Multiset.replicate (g.1 j) (j.1 + 1)).count (k.1 + 1) =
          ∑ j : Fin L, (Multiset.replicate (g.1 j) (j.1 + 1)).count (k.1 + 1) :=
      map_sum (Multiset.countAddMonoidHom (k.1 + 1)) _ _
    rw [hcount]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have hne : j.1 + 1 ≠ k.1 + 1 := fun h => hjk (Fin.ext (by omega))
      rw [Multiset.count_replicate, ite_eq_right hne]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  right_inv p := by
    apply Subtype.ext
    apply Nat.Partition.ext
    ext x
    dsimp only
    have hcount :
        (∑ j : Fin L, Multiset.replicate (p.1.parts.count (j.1 + 1)) (j.1 + 1)).count x =
          ∑ j : Fin L, (Multiset.replicate (p.1.parts.count (j.1 + 1)) (j.1 + 1)).count x :=
      map_sum (Multiset.countAddMonoidHom x) _ _
    rw [hcount]
    by_cases hx : 1 ≤ x ∧ x ≤ L
    · let k : Fin L := ⟨x - 1, by omega⟩
      rw [Finset.sum_eq_single k]
      · have hkEq : k.1 + 1 = x := by dsimp [k]; omega
        simp [hkEq]
      · intro j _ hjk
        have hne : j.1 + 1 ≠ x := fun h => hjk (Fin.ext (by dsimp [k]; omega))
        rw [Multiset.count_replicate, ite_eq_right hne]
      · intro hk
        exact (hk (Finset.mem_univ k)).elim
    · have hnot : x ∉ p.1.parts := by
        intro hmem
        exact hx ⟨p.1.parts_pos hmem, p.2 x hmem⟩
      rw [Multiset.count_eq_zero.mpr hnot]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : j.1 + 1 ≠ x := by omega
      rw [Multiset.count_replicate, ite_eq_right hne]

/-- Conjugation / gap-coordinate equivalence between weakly decreasing length-`L` vectors
of sum `m` and partitions of `m` with all parts at most `L`. -/
def gapEquiv (L m : ℕ) :
    {v : Fin L → ℕ // (∀ i : Fin L, (hi : i.1 + 1 < L) → v ⟨i.1 + 1, hi⟩ ≤ v i) ∧
      (∑ i : Fin L, v i) = m} ≃
    {p : Nat.Partition m // ∀ x ∈ p.parts, x ≤ L} :=
  (decVecEquivGapVec L m).trans (gapVecEquivBoundedPart L m)

/-- Subtracting a minimum gap vector `gmin` shifts gap vectors of weight `m` bijectively
onto unconstrained gap vectors of weight `m - ∑ j, (j + 1) * gmin j`. -/
def gapShiftEquiv (L m : ℕ) (gmin : Fin L → ℕ)
    (hE : (∑ j : Fin L, (j.1 + 1) * gmin j) ≤ m) :
    {g : Fin L → ℕ // (∀ j : Fin L, gmin j ≤ g j) ∧ (∑ j : Fin L, (j.1 + 1) * g j) = m} ≃
    {g : Fin L → ℕ // (∑ j : Fin L, (j.1 + 1) * g j) = m - ∑ j : Fin L, (j.1 + 1) * gmin j} where
  toFun g :=
    ⟨fun j => g.1 j - gmin j, by
      have hadd :
          (∑ j : Fin L, (j.1 + 1) * (g.1 j - gmin j)) + (∑ j : Fin L, (j.1 + 1) * gmin j) = m := by
        rw [← Finset.sum_add_distrib]
        refine Eq.trans ?_ g.2.2
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_add, Nat.sub_add_cancel (g.2.1 j)]
      dsimp only
      omega⟩
  invFun g' :=
    ⟨fun j => g'.1 j + gmin j,
     ⟨fun j => Nat.le_add_left _ _, by
        have hadd :
            (∑ j : Fin L, (j.1 + 1) * (g'.1 j + gmin j)) =
              (∑ j : Fin L, (j.1 + 1) * g'.1 j) + (∑ j : Fin L, (j.1 + 1) * gmin j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => mul_add _ _ _
        rw [hadd, g'.2]
        omega⟩⟩
  left_inv g := by
    apply Subtype.ext
    funext j
    exact Nat.sub_add_cancel (g.2.1 j)
  right_inv g' := by
    apply Subtype.ext
    funext j
    exact Nat.add_sub_cancel _ _

theorem card_boundedSubtype_eq (L m : ℕ) :
    Fintype.card {p : Nat.Partition m // ∀ x ∈ p.parts, x ≤ L} = boundedPartCount L m := by
  unfold boundedPartCount partCountSet partsInFinset
  rw [Fintype.card_subtype]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
  exact ⟨fun h x hx => ⟨p.parts_pos hx, h x hx⟩, fun h x hx => (h x hx).2⟩

/-- Exact length decomposition of partitions without `1`s via `sortedListEquiv` and `gapEquiv`:
for `n ≥ 1`, `noOnePartCount n = ∑ L ∈ Icc 1 n, if 2 * L ≤ n then boundedPartCount L (n - 2 * L) else 0`. -/
theorem noOnePartCount_eq_sum_bounded (n : ℕ) (hn : 1 ≤ n) :
    noOnePartCount n =
      ∑ L ∈ Finset.Icc 1 n, if 2 * L ≤ n then boundedPartCount L (n - 2 * L) else 0 := by
  unfold noOnePartCount
  have hmaps : ∀ p ∈ noOneParts n, p.parts.card ∈ Finset.Icc 1 n := by
    intro p hp
    have hne : p.parts ≠ 0 := by
      intro h0
      have hsum := p.parts_sum
      rw [h0, Multiset.sum_zero] at hsum
      omega
    have hpos : 1 ≤ p.parts.card :=
      Nat.one_le_iff_ne_zero.mpr (fun hc => hne (Multiset.card_eq_zero.mp hc))
    have hle : p.parts.card ≤ n := by
      have h1 : ∀ x ∈ p.parts, 1 ≤ x := fun x hx => p.parts_pos hx
      have := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) h1
      simpa [p.parts_sum] using this
    exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun L _ => ?_
  by_cases h2L : 2 * L ≤ n
  · rw [ite_eq_left h2L, ← card_boundedSubtype_eq L (n - 2 * L)]
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine
      (Equiv.ofBijective
        (fun p : {p // p ∈ (noOneParts n).filter fun p => p.parts.card = L} =>
          let v := sortedListEquiv L ⟨p.1.parts, (Finset.mem_filter.mp p.2).2⟩
          have hv2 : ∀ i : Fin L, 2 ≤ v.1 i := by
            rw [← sortedListEquiv_all_ge_iff]
            intro x hx
            have hpos := p.1.parts_pos hx
            have hno1 : 1 ∉ p.1.parts := (Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).2
            have hne1 : x ≠ 1 := fun h => hno1 (h ▸ hx)
            omega
          have hsum_v : ∑ i : Fin L, v.1 i = n := by
            simpa using (sortedListEquiv_sum L ⟨p.1.parts, (Finset.mem_filter.mp p.2).2⟩).trans
              p.1.parts_sum
          gapEquiv L (n - 2 * L)
            ⟨fun i => v.1 i - 2,
             ⟨fun i hi => Nat.sub_le_sub_right (v.2 i hi) 2, by
                have hadd : (∑ i : Fin L, (v.1 i - 2)) + ∑ _i : Fin L, 2 = n := by
                  rw [← Finset.sum_add_distrib, ← hsum_v]
                  refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hv2 i)
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
                dsimp only
                omega⟩⟩)
        ⟨?inj, ?surj⟩)
    · intro p₁ p₂ h
      have hvec := (gapEquiv L (n - 2 * L)).injective h
      have hval := congrArg Subtype.val hvec
      have hv_eq :
          (sortedListEquiv L ⟨p₁.1.parts, (Finset.mem_filter.mp p₁.2).2⟩) =
            (sortedListEquiv L ⟨p₂.1.parts, (Finset.mem_filter.mp p₂.2).2⟩) := by
        apply Subtype.ext
        funext i
        have hi := congrFun hval i
        have hge : ∀ p : {p // p ∈ (noOneParts n).filter fun p => p.parts.card = L},
            2 ≤ (sortedListEquiv L ⟨p.1.parts, (Finset.mem_filter.mp p.2).2⟩).1 i := by
          intro p
          refine (sortedListEquiv_all_ge_iff L _ 2).mp (fun x hx => ?_) i
          have hpos := p.1.parts_pos hx
          have hno1 : 1 ∉ p.1.parts := (Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).2
          have hne1 : x ≠ 1 := fun h => hno1 (h ▸ hx)
          omega
        have h1 := hge p₁
        have h2 := hge p₂
        dsimp only at hi
        omega
      have hs := (sortedListEquiv L).injective hv_eq
      exact Subtype.ext (Nat.Partition.ext (congrArg Subtype.val hs))
    · intro q
      let u := (gapEquiv L (n - 2 * L)).symm q
      let v : {v : Fin L → ℕ // ∀ i : Fin L, (hi : i.1 + 1 < L) → v ⟨i.1 + 1, hi⟩ ≤ v i} :=
        ⟨fun i => u.1 i + 2, fun i hi => Nat.add_le_add_right (u.2.1 i hi) 2⟩
      let s := (sortedListEquiv L).symm v
      have hmem_s : ∀ x ∈ s.1, 2 ≤ x := by
        rw [sortedListEquiv_all_ge_iff]
        intro i
        have hEq : (sortedListEquiv L s).1 = v.1 := by
          simp [s]
        rw [hEq]
        exact Nat.le_add_left 2 (u.1 i)
      have hsum_s : s.1.sum = n := by
        rw [← sortedListEquiv_sum L s]
        have hEq : (sortedListEquiv L s).1 = v.1 := by simp [s]
        rw [hEq]
        simp only [v, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, u.2.2]
        omega
      let p : Nat.Partition n :=
        { parts := s.1
          parts_pos := fun hx => lt_of_lt_of_le (by omega) (hmem_s _ hx)
          parts_sum := hsum_s }
      have hp_mem : p ∈ (noOneParts n).filter fun p => p.parts.card = L := by
        rw [Finset.mem_filter]
        refine ⟨?_, s.2⟩
        simp only [noOneParts, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h1
        have := hmem_s 1 h1
        omega
      refine ⟨⟨p, hp_mem⟩, ?_⟩
      dsimp only
      conv_rhs => rw [← (gapEquiv L (n - 2 * L)).apply_symm_apply q]
      congr 1
      apply Subtype.ext
      funext i
      dsimp only
      have hs_eq : (⟨p.parts, (Finset.mem_filter.mp hp_mem).2⟩ : {s : Multiset ℕ // s.card = L}) = s :=
        Subtype.ext rfl
      rw [hs_eq]
      have hEq : (sortedListEquiv L s).1 = v.1 := by simp [s]
      rw [hEq]
      exact Nat.add_sub_cancel (u.1 i) 2
  · rw [ite_eq_right h2L]
    suffices h : ((noOneParts n).filter fun p => p.parts.card = L) = ∅ by
      rw [h, Finset.card_empty]
    ext p
    simp only [Finset.mem_filter, noOneParts, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and]
    intro hno1 hcard
    have h2 : ∀ x ∈ p.parts, 2 ≤ x := by
      intro x hx
      have hpos := p.parts_pos hx
      have hne1 : x ≠ 1 := fun h => hno1 (h ▸ hx)
      omega
    have hle := Multiset.card_nsmul_le_sum (s := p.parts) (a := 2) h2
    rw [hcard, smul_eq_mul, p.parts_sum] at hle
    omega

/-! ### Section 5: Fast `O(N)` Kernel-Reducible DP for `partCountSet` -/

/-- Auxiliary `O(N)` sliding-window loop using a two-list FIFO queue `(front, back)`
representing the previous `a` computed values. -/
def dpAddPartListGo : List ℕ → List ℕ → List ℕ → List ℕ
  | [], _, _ => []
  | x :: xs, old :: front, back =>
      let v := x + old
      v :: dpAddPartListGo xs front (v :: back)
  | x :: xs, [], back =>
      match back.reverse with
      | [] => []
      | old :: front =>
          let v := x + old
          v :: dpAddPartListGo xs front [v]

/-- Add one part size `a` to a DP table `xs` in `O(xs.length)` kernel steps. -/
def dpAddPartList (a : ℕ) (xs : List ℕ) : List ℕ :=
  if a = 0 then xs
  else dpAddPartListGo xs (List.replicate a 0) []

/-- Initial DP table `[1, 0, ..., 0]` of length `N + 1`, matching `partCountSet ∅`. -/
def dpInitList (N : ℕ) : List ℕ :=
  1 :: List.replicate N 0

/-- Compute the table `[partCountSet parts.toFinset 0, ..., partCountSet parts.toFinset N]`. -/
def dpPartsList (parts : List ℕ) (N : ℕ) : List ℕ :=
  parts.foldl (fun acc a => dpAddPartList a acc) (dpInitList N)

/-- Compute the table `[boundedPartCount K 0, ..., boundedPartCount K N]`. -/
def dpBoundedList (K N : ℕ) : List ℕ :=
  dpPartsList (List.range' 1 K) N

private theorem dpAddPartListGo_eq (a : ℕ) (ha : 0 < a) (f g : ℕ → ℕ)
    (hg : ∀ i, g i = f i + if a ≤ i then g (i - a) else 0) :
    ∀ (xs front back : List ℕ) (k : ℕ),
      xs = List.ofFn (fun j : Fin xs.length => f (k + j.1)) →
      front ++ back.reverse =
        List.ofFn (fun j : Fin a =>
          if a ≤ k + j.1 then g (k + j.1 - a) else 0) →
      dpAddPartListGo xs front back =
        List.ofFn (fun j : Fin xs.length => g (k + j.1)) := by
  intro xs
  induction xs with
  | nil =>
    intro front back k _ _
    simp [dpAddPartListGo]
  | cons x xs ih =>
    intro front back k hxs hq
    have hx_eq : x = f k := by
      have h0 := congrArg (fun l => l[0]?) hxs
      simpa using h0
    have hxs_tail : xs = List.ofFn (fun j : Fin xs.length => f (k + 1 + j.1)) := by
      refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
      have hget := congrArg (fun l => l[j + 1]?) hxs
      have hjlt : j + 1 < (x :: xs).length := by simpa using Nat.succ_lt_succ hj1
      simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hj1,
        List.getElem?_ofFn, hjlt, ↓reduceDIte, Option.some.injEq] at hget
      rw [hget, List.getElem_ofFn]
      congr 1
      dsimp only
      omega
    have hstep :
        ∀ (old : ℕ) (rest front' back' : List ℕ),
          old :: rest =
            List.ofFn (fun j : Fin a =>
              if a ≤ k + j.1 then g (k + j.1 - a) else 0) →
          front' ++ back'.reverse = rest ++ [x + old] →
          (x + old) :: dpAddPartListGo xs front' back' =
            List.ofFn (fun j : Fin (x :: xs).length => g (k + j.1)) := by
      intro old rest front' back' hW hq'
      have hold : old = if a ≤ k then g (k - a) else 0 := by
        have h0 := congrArg (fun l => l[0]?) hW
        simpa [ha] using h0
      have hv : x + old = g k := by
        rw [hx_eq, hold, hg k]
      have hrest_len : rest.length = a - 1 := by
        have hlen := congrArg List.length hW
        simp only [List.length_cons, List.length_ofFn] at hlen
        omega
      have hq_next :
          front' ++ back'.reverse =
            List.ofFn (fun j : Fin a =>
              if a ≤ (k + 1) + j.1 then g ((k + 1) + j.1 - a) else 0) := by
        rw [hq']
        refine List.ext_getElem (by simp [hrest_len]; omega) fun j hj1 hj2 => ?_
        simp only [List.length_ofFn] at hj2
        simp only [List.getElem_ofFn]
        by_cases hj : j < rest.length
        · rw [List.getElem_append_left hj]
          have hj1a : j + 1 < a := by omega
          have hget := congrArg (fun l => l[j + 1]?) hW
          simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hj,
            List.getElem?_ofFn, hj1a, ↓reduceDIte, Option.some.injEq] at hget
          rw [hget]
          have hidx : k + (j + 1) = k + 1 + j := by omega
          rw [hidx]
        · have hjEq : j = a - 1 := by omega
          rw [List.getElem_append_right (by omega)]
          have hidx0 : j - rest.length = 0 := by omega
          simp only [hidx0, List.getElem_singleton, hv]
          have hge : a ≤ k + 1 + j := by omega
          have hsub : k + 1 + j - a = k := by omega
          rw [ite_eq_left hge, hsub]
      rw [hv, ih front' back' (k + 1) hxs_tail hq_next]
      refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
      cases j with
      | zero => simp
      | succ j' =>
        simp only [List.getElem_cons_succ, List.getElem_ofFn]
        congr 1
        omega
    cases front with
    | cons old front' =>
      dsimp only [dpAddPartListGo]
      exact hstep old (front' ++ back.reverse) front' ((x + old) :: back)
        (by simpa using hq) (by simp)
    | nil =>
      dsimp only [dpAddPartListGo]
      cases hbr : back.reverse with
      | nil =>
        exfalso
        rw [List.nil_append, hbr] at hq
        have hlen := congrArg List.length hq
        simp at hlen
        omega
      | cons old front' =>
        dsimp only
        rw [List.nil_append, hbr] at hq
        exact hstep old front' front' [x + old] hq (by simp)

private theorem dpAddPartList_eq {a N : ℕ} (ha : 0 < a) (f g : ℕ → ℕ)
    (hg : ∀ i, g i = f i + if a ≤ i then g (i - a) else 0) :
    dpAddPartList a (List.ofFn (fun j : Fin (N + 1) => f j.1)) =
      List.ofFn (fun j : Fin (N + 1) => g j.1) := by
  unfold dpAddPartList
  rw [ite_eq_right (Nat.ne_of_gt ha)]
  have hxs :
      List.ofFn (fun j : Fin (N + 1) => f j.1) =
        List.ofFn (fun j : Fin (List.ofFn (fun j : Fin (N + 1) => f j.1)).length =>
          f (0 + j.1)) := by
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    simp
  have hq :
      List.replicate a 0 ++ ([] : List ℕ).reverse =
        List.ofFn (fun j : Fin a =>
          if a ≤ 0 + j.1 then g (0 + j.1 - a) else 0) := by
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    simp only [List.length_ofFn] at hj2
    simp [Nat.not_le.mpr hj2]
  have hres := dpAddPartListGo_eq a ha f g hg
    (List.ofFn (fun j : Fin (N + 1) => f j.1)) (List.replicate a 0) [] 0 hxs hq
  refine hres.trans ?_
  refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
  simp

private theorem foldl_dpAddPartList_eq (parts : List ℕ) (S : Finset ℕ) (N : ℕ)
    (hnodup : parts.Nodup) (hpos : ∀ a ∈ parts, 0 < a) (hdisj : ∀ a ∈ parts, a ∉ S) :
    parts.foldl (fun acc a => dpAddPartList a acc)
        (List.ofFn (fun j : Fin (N + 1) => partCountSet S j.1)) =
      List.ofFn (fun j : Fin (N + 1) => partCountSet (parts.toFinset ∪ S) j.1) := by
  induction parts generalizing S with
  | nil =>
    simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨ha_rest, hnodup_rest⟩
    have ha0 : 0 < a := hpos a (List.mem_cons_self ..)
    have haS : a ∉ S := hdisj a (List.mem_cons_self ..)
    have hstep :
        dpAddPartList a (List.ofFn (fun j : Fin (N + 1) => partCountSet S j.1)) =
          List.ofFn (fun j : Fin (N + 1) => partCountSet (insert a S) j.1) :=
      dpAddPartList_eq ha0 (partCountSet S) (partCountSet (insert a S))
        (partCountSet_insert_step ha0 haS)
    simp only [List.foldl_cons, hstep]
    have hpos_rest : ∀ b ∈ rest, 0 < b := fun b hb => hpos b (List.mem_cons_of_mem a hb)
    have hdisj_rest : ∀ b ∈ rest, b ∉ insert a S := by
      intro b hb
      rw [Finset.mem_insert]
      rintro (rfl | hbS)
      · exact ha_rest hb
      · exact hdisj b (List.mem_cons_of_mem a hb) hbS
    rw [ih (insert a S) hnodup_rest hpos_rest hdisj_rest]
    have hunion : rest.toFinset ∪ insert a S = (a :: rest).toFinset ∪ S := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
    rw [hunion]

theorem dpPartsList_eq_ofFn {parts : List ℕ} (hnodup : parts.Nodup)
    (hpos : ∀ a ∈ parts, 0 < a) (N : ℕ) :
    dpPartsList parts N =
      List.ofFn (fun j : Fin (N + 1) => partCountSet parts.toFinset j.1) := by
  unfold dpPartsList dpInitList
  have hinit : 1 :: List.replicate N 0 =
      List.ofFn (fun j : Fin (N + 1) => partCountSet ∅ j.1) := by
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    simp only [List.getElem_ofFn, partCountSet_empty]
    cases j with
    | zero => simp
    | succ k => simp
  rw [hinit]
  have hfold := foldl_dpAddPartList_eq parts ∅ N hnodup hpos (fun _ _ => Finset.notMem_empty _)
  simpa using hfold

theorem dpPartsList_length {parts : List ℕ} (hnodup : parts.Nodup)
    (hpos : ∀ a ∈ parts, 0 < a) (N : ℕ) :
    (dpPartsList parts N).length = N + 1 := by
  rw [dpPartsList_eq_ofFn hnodup hpos N, List.length_ofFn]

theorem dpList_getElem_eq_partCountSet {parts : List ℕ} (hnodup : parts.Nodup)
    (hpos : ∀ a ∈ parts, 0 < a) {N n : ℕ} (hn : n ≤ N) :
    (dpPartsList parts N)[n]! = partCountSet parts.toFinset n := by
  rw [dpPartsList_eq_ofFn hnodup hpos N]
  have hlt : n < (List.ofFn (fun j : Fin (N + 1) => partCountSet parts.toFinset j.1)).length := by
    simp
    omega
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_ofFn]

theorem dpBoundedList_getElem_eq_boundedPartCount (K : ℕ) {N n : ℕ} (hn : n ≤ N) :
    (dpBoundedList K N)[n]! = boundedPartCount K n := by
  unfold dpBoundedList boundedPartCount
  have hnodup : (List.range' 1 K).Nodup := List.nodup_range'
  have hpos : ∀ a ∈ List.range' 1 K, 0 < a := by
    intro a ha
    rw [List.mem_range'] at ha
    omega
  have htoFinset : (List.range' 1 K).toFinset = Finset.Icc 1 K := by
    ext a
    simp only [List.mem_toFinset, List.mem_range', Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · rintro ⟨h1, hK⟩
      exact ⟨a - 1, by omega, by omega⟩
  rw [dpList_getElem_eq_partCountSet hnodup hpos hn, htoFinset]

end TruthMines.Results.ParitySeparatedPartitions
