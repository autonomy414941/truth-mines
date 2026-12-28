module

public import TruthMines.Results.SumFreeSequenceReciprocalSum.SumFreeDefs

/-!
# Difference-Clique and Universal Prefix-Chain Growth Bounds for Sum-Free Sequences

Establishes the pure-`ℕ` combinatorial growth inequalities on the sorted enumeration
`1 ≤ x₁ < x₂ < ⋯ < x_N` of any finite positive sum-free set `F : Finset ℕ`:

1. **Prefix Subset-Sum Gap & Difference Avoidance**:
   - Any integer `y > x_k` expressible as a non-empty subset sum of `{x₁, …, x_k}` cannot belong
     to `F` (`gap_not_mem_of_nonemptyPrefixSum`).
   - For `k + 1 ≤ j₁ < j₂ ≤ N`, `x_{j₂} - x_{j₁}` cannot be a non-empty subset sum of
     `{x₁, …, x_k}` (`tail_diff_not_nonemptyPrefixSum`).
2. **`Σ(P_k)`-Difference Clique Growth (`clique_growth_bound`)**:
   If `D : Finset ℕ` satisfies `∀ d ∈ D, d ≤ cspan` and every positive difference `d₂ - d₁`
   (`d₁ < d₂` in `D`) is a non-empty subset sum of `{x₁, …, x_k}`, then for every
   `k + 1 ≤ n ≤ N`,
   `D.card * n + x_{k + 1} ≤ x_n + D.card * k + cspan + 1`.
3. **Universal Prefix-Chain Growth (`two_mul_le_nthElem_add_two` & `prefix_chain_growth_bound`)**:
   Instantiating `D` with the `k + 1` prefix sums `0 = s₀ < s₁ < ⋯ < s_k` yields `2 * n ≤ x_n + 2`
   for all `1 ≤ n ≤ N` and `(k + 1) * n ≤ x_n + (k - 1) * bHi + k * (k + 3) / 2` whenever
   `x_k ≤ bHi` and `k + 1 ≤ n ≤ N`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.SumFreeSequenceReciprocalSum

/-- Strictly increasing positive sum-free list `x₁ < x₂ < ⋯ < x_N`. -/
structure IsSortedSumFreeList (xs : List ℕ) : Prop where
  pos : ∀ x ∈ xs, 1 ≤ x
  sorted : xs.Pairwise (· < ·)
  sumFree : ∀ S : Finset ℕ, (∀ y ∈ S, y ∈ xs) → 2 ≤ S.card → S.sum id ∉ xs

/-- 1-indexed element `x_n` (`1 ≤ n ≤ xs.length`), defaulting to `0` out of range. -/
def nthElem (xs : List ℕ) (n : ℕ) : ℕ :=
  xs.getD (n - 1) 0

/-- `s` is the sum of a non-empty `Finset` of elements appearing in `P`. -/
def NonemptyPrefixSum (P : List ℕ) (s : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ y ∈ S, y ∈ P) ∧ S.Nonempty ∧ S.sum id = s

private theorem pairwise_lt_of_le_of_nodup :
    ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | _ :: _, List.Pairwise.cons hrel htl, List.Pairwise.cons hne hnd =>
    List.Pairwise.cons
      (fun y hy => Nat.lt_of_le_of_ne (hrel y hy) (hne y hy))
      (pairwise_lt_of_le_of_nodup htl hnd)

/-- Sorting any `IsPositiveSumFreeFinset F` yields an `IsSortedSumFreeList`. -/
theorem finset_sort_isSortedSumFreeList {F : Finset ℕ} (hF : IsPositiveSumFreeFinset F) :
    IsSortedSumFreeList (F.sort (· ≤ ·)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact hF.1 x ((Finset.mem_sort (· ≤ ·)).mp hx)
  · exact pairwise_lt_of_le_of_nodup (F.pairwise_sort (· ≤ ·)) (F.sort_nodup (· ≤ ·))
  · intro S hS hcard hmem
    have hSF : (S : Set ℕ) ⊆ (F : Set ℕ) := fun y hy =>
      (Finset.mem_sort (· ≤ ·)).mp (hS y hy)
    exact hF.2 S hSF hcard ((Finset.mem_sort (· ≤ ·)).mp hmem)

/-- `finsetReciprocalSum F` agrees with summing `1 / x` along `F.sort (· ≤ ·)`. -/
theorem finsetReciprocalSum_eq_sort_sum (F : Finset ℕ) :
    finsetReciprocalSum F = ((F.sort (· ≤ ·)).map (fun x : ℕ => (1 : ℝ) / (x : ℝ))).sum := by
  unfold finsetReciprocalSum
  rw [← Finset.sum_map_toList F (fun x : ℕ => (1 : ℝ) / (x : ℝ))]
  exact ((F.sort_perm_toList (· ≤ ·)).map (fun x : ℕ => (1 : ℝ) / (x : ℝ))).sum_eq.symm

theorem nthElem_eq_getElem {xs : List ℕ} {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ xs.length) :
    nthElem xs n = xs[n - 1]'(by omega) := by
  unfold nthElem
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

theorem nthElem_mem {xs : List ℕ} {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ xs.length) :
    nthElem xs n ∈ xs := by
  rw [nthElem_eq_getElem h1 hn]
  exact List.getElem_mem (by omega)

theorem nthElem_pos {xs : List ℕ} (hxs : IsSortedSumFreeList xs) {n : ℕ}
    (h1 : 1 ≤ n) (hn : n ≤ xs.length) : 1 ≤ nthElem xs n :=
  hxs.pos _ (nthElem_mem h1 hn)

theorem nthElem_strictMono {xs : List ℕ} (hxs : IsSortedSumFreeList xs) {m n : ℕ}
    (hm1 : 1 ≤ m) (hmn : m < n) (hn : n ≤ xs.length) :
    nthElem xs m < nthElem xs n := by
  rw [nthElem_eq_getElem hm1 (by omega), nthElem_eq_getElem (by omega) hn]
  exact (List.pairwise_iff_getElem.mp hxs.sorted) (m - 1) (n - 1) (by omega) (by omega) (by omega)

theorem nthElem_add_diff_le {xs : List ℕ} (hxs : IsSortedSumFreeList xs) {m n : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hn : n ≤ xs.length) :
    nthElem xs m + (n - m) ≤ nthElem xs n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  have hsub : m + d - m = d := by omega
  rw [hsub]
  induction d with
  | zero => simp
  | succ d ih =>
    have hadd : m + (d + 1) = m + d + 1 := by omega
    rw [hadd]
    have hlt := nthElem_strictMono hxs (m := m + d) (n := m + d + 1) (by omega) (by omega)
      (by omega)
    have hprev := ih (by omega) (by omega)
    omega

theorem mem_take_le_nthElem {xs : List ℕ} (hxs : IsSortedSumFreeList xs) {k y : ℕ}
    (hk : k ≤ xs.length) (hy : y ∈ xs.take k) :
    y ≤ nthElem xs k := by
  rw [List.mem_iff_getElem] at hy
  rcases hy with ⟨i, hi, rfl⟩
  rw [List.length_take] at hi
  have hik : i < k := lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hget : (xs.take k)[i] = xs[i]'(by omega) := List.getElem_take
  rw [hget]
  have heq : xs[i]'(by omega) = nthElem xs (i + 1) := by
    rw [nthElem_eq_getElem (by omega) (by omega)]
    simp
  rw [heq]
  have hstep := nthElem_add_diff_le hxs (m := i + 1) (n := k) (by omega) (by omega) hk
  omega

/-- Any `y > x_k` that is a non-empty subset sum of `xs.take k` cannot belong to `xs`. -/
theorem gap_not_mem_of_nonemptyPrefixSum {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {k y : ℕ} (_hk1 : 1 ≤ k) (hk : k ≤ xs.length)
    (hgt : nthElem xs k < y) (hsum : NonemptyPrefixSum (xs.take k) y) :
    y ∉ xs := by
  rcases hsum with ⟨S, hSP, hSne, hSsum⟩
  have hSxs : ∀ z ∈ S, z ∈ xs := fun z hz => List.mem_of_mem_take (hSP z hz)
  have hcard2 : 2 ≤ S.card := by
    by_contra hlt2
    have hcard1 : S.card = 1 := by
      have hpos := Finset.Nonempty.card_pos hSne
      omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨z, rfl⟩
    simp only [Finset.sum_singleton, id_eq] at hSsum
    have hzle : z ≤ nthElem xs k := mem_take_le_nthElem hxs hk (hSP z (Finset.mem_singleton_self z))
    omega
  rw [← hSsum]
  exact hxs.sumFree S hSxs hcard2

/-- For `k + 1 ≤ j₁ < j₂ ≤ xs.length`, `x_{j₁} + s ≠ x_{j₂}` for every `NonemptyPrefixSum` `s`
of `xs.take k`. -/
theorem tail_diff_not_nonemptyPrefixSum {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {k j₁ j₂ s : ℕ} (hk1 : 1 ≤ k) (hkj : k + 1 ≤ j₁) (hjj : j₁ < j₂) (hj₂ : j₂ ≤ xs.length)
    (hsum : NonemptyPrefixSum (xs.take k) s) :
    nthElem xs j₁ + s ≠ nthElem xs j₂ := by
  rcases hsum with ⟨S, hSP, hSne, hSsum⟩
  intro heq
  let u := nthElem xs j₁
  have hunot : u ∉ S := by
    intro huS
    have hule : u ≤ nthElem xs k := mem_take_le_nthElem hxs (by omega) (hSP u huS)
    have hugt : nthElem xs k < u := nthElem_strictMono hxs hk1 (by omega) (by omega)
    omega
  let S' := insert u S
  have hS'xs : ∀ z ∈ S', z ∈ xs := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzS
    · exact nthElem_mem (by omega) (by omega)
    · exact List.mem_of_mem_take (hSP z hzS)
  have hS'card : 2 ≤ S'.card := by
    rw [Finset.card_insert_of_notMem hunot]
    have := Finset.Nonempty.card_pos hSne
    omega
  have hS'sum : S'.sum id = nthElem xs j₂ := by
    rw [Finset.sum_insert hunot, id_eq, hSsum]
    exact heq
  exact hxs.sumFree S' hS'xs hS'card (hS'sum.symm ▸ nthElem_mem (by omega) hj₂)

/-- **`Σ(P_k)`-Difference Clique Growth Theorem**:
If `D : Finset ℕ` has `∀ d ∈ D, d ≤ cspan` and every positive difference `d₂ - d₁` (`d₁ < d₂` in `D`)
is a non-empty subset sum of `xs.take k`, then for all `k + 1 ≤ n ≤ xs.length`,
`D.card * n + x_{k + 1} ≤ x_n + D.card * k + cspan + 1`. -/
theorem clique_growth_bound {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {k n cspan : ℕ} {D : Finset ℕ}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) (hn : n ≤ xs.length)
    (hDspan : ∀ d ∈ D, d ≤ cspan)
    (hDdiff : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ < d₂ → NonemptyPrefixSum (xs.take k) (d₂ - d₁)) :
    D.card * n + nthElem xs (k + 1) ≤ nthElem xs n + D.card * k + cspan + 1 := by
  by_cases hDempty : D.card = 0
  · rw [hDempty]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    have hle := nthElem_add_diff_le hxs (m := k + 1) (n := n) (by omega) hkn hn
    omega
  · let J := Finset.Icc (k + 1) n
    let f : ℕ × ℕ → ℕ := fun p => nthElem xs p.1 + p.2
    have hinj : Set.InjOn f ((J ×ˢ D : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨j₁, d₁⟩ hp₁ ⟨j₂, d₂⟩ hp₂ hfeq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, J] at hp₁ hp₂
      dsimp only [f] at hfeq
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · have hxj : nthElem xs j₁ < nthElem xs j₂ :=
          nthElem_strictMono hxs (by omega) hlt (by omega)
        have hdd : d₂ < d₁ := by omega
        have heq : nthElem xs j₁ + (d₁ - d₂) = nthElem xs j₂ := by omega
        exact False.elim (tail_diff_not_nonemptyPrefixSum hxs hk1 hp₁.1.1 hlt
          (le_trans hp₂.1.2 hn) (hDdiff d₂ hp₂.2 d₁ hp₁.2 hdd) heq)
      · exact Prod.ext rfl (by omega)
      · have hxj : nthElem xs j₂ < nthElem xs j₁ :=
          nthElem_strictMono hxs (by omega) hgt (by omega)
        have hdd : d₁ < d₂ := by omega
        have heq : nthElem xs j₂ + (d₂ - d₁) = nthElem xs j₁ := by omega
        exact False.elim (tail_diff_not_nonemptyPrefixSum hxs hk1 hp₂.1.1 hgt
          (le_trans hp₁.1.2 hn) (hDdiff d₁ hp₁.2 d₂ hp₂.2 hdd) heq)
    let T := Finset.Icc (nthElem xs (k + 1)) (nthElem xs n + cspan)
    have himg : (J ×ˢ D).image f ⊆ T := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨⟨j, d⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨hj, hd⟩
      rcases Finset.mem_Icc.mp hj with ⟨hjlo, hjhi⟩
      rw [Finset.mem_Icc]
      have hlo := nthElem_add_diff_le hxs (m := k + 1) (n := j) (by omega) hjlo (by omega)
      have hhi := nthElem_add_diff_le hxs (m := j) (n := n) (by omega) hjhi hn
      have hdle := hDspan d hd
      dsimp only [f]
      omega
    have hcard_prod : ((J ×ˢ D).image f).card = (n - k) * D.card := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, Nat.card_Icc]
      have : n + 1 - (k + 1) = n - k := by omega
      rw [this]
    have hcard_T : T.card = nthElem xs n + cspan + 1 - nthElem xs (k + 1) := by
      rw [Nat.card_Icc]
    have hle_card : (n - k) * D.card ≤ nthElem xs n + cspan + 1 - nthElem xs (k + 1) := by
      rw [← hcard_prod, ← hcard_T]
      exact Finset.card_le_card himg
    have hxle : nthElem xs (k + 1) ≤ nthElem xs n := by
      have := nthElem_add_diff_le hxs (m := k + 1) (n := n) (by omega) hkn hn
      omega
    have hmul : D.card * n = D.card * k + (n - k) * D.card := by
      rw [Nat.mul_comm (n - k) D.card, ← Nat.mul_add, Nat.add_sub_of_le (by omega : k ≤ n)]
    omega

/-- Prefix sum `s_r = ∑_{i = 1}^r x_i` (`0 ≤ r ≤ xs.length`). -/
def prefixSumNat (xs : List ℕ) (r : ℕ) : ℕ :=
  (xs.take r).sum

private theorem prefixSumNat_succ {xs : List ℕ} {r : ℕ} (hr : r < xs.length) :
    prefixSumNat xs (r + 1) = prefixSumNat xs r + nthElem xs (r + 1) := by
  unfold prefixSumNat
  rw [List.take_succ_eq_append_getElem hr, List.sum_append, List.sum_singleton,
      nthElem_eq_getElem (by omega) (by omega)]
  simp

private theorem prefixSumNat_strictMono {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {r₁ r₂ : ℕ} (h12 : r₁ < r₂) (hr₂ : r₂ ≤ xs.length) :
    prefixSumNat xs r₁ < prefixSumNat xs r₂ := by
  obtain ⟨d, rfl⟩ : ∃ d, r₂ = r₁ + (d + 1) := ⟨r₂ - r₁ - 1, by omega⟩
  induction d with
  | zero =>
    rw [Nat.add_zero, prefixSumNat_succ (by omega)]
    have hpos := nthElem_pos hxs (n := r₁ + 1) (by omega) hr₂
    omega
  | succ d ih =>
    have hstep : r₁ + (d + 1 + 1) = (r₁ + (d + 1)) + 1 := by omega
    rw [hstep, prefixSumNat_succ (by omega)]
    have hprev := ih (by omega) (by omega)
    have hpos := nthElem_pos hxs (n := r₁ + (d + 1) + 1) (by omega) hr₂
    omega

private theorem prefixSumNat_diff_nonemptyPrefixSum {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {k r₁ r₂ : ℕ} (h12 : r₁ < r₂) (hr₂k : r₂ ≤ k) (hk : k ≤ xs.length) :
    NonemptyPrefixSum (xs.take k) (prefixSumNat xs r₂ - prefixSumNat xs r₁) := by
  let I := Finset.Icc (r₁ + 1) r₂
  let S := I.image (nthElem xs)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    rw [nthElem_eq_getElem (by omega) (by omega)]
    have hget : xs[j - 1]'(by omega) = (xs.take k)[j - 1]'(by rw [List.length_take]; omega) :=
      List.getElem_take.symm
    rw [hget]
    exact List.getElem_mem _
  · refine ⟨nthElem xs (r₁ + 1), Finset.mem_image.mpr ⟨r₁ + 1, ?_, rfl⟩⟩
    rw [Finset.mem_Icc]
    omega
  · have hinj : Set.InjOn (nthElem xs) (I : Set ℕ) := by
      intro a ha b hb hab
      rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
      rcases Finset.mem_Icc.mp hb with ⟨hb1, hb2⟩
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact False.elim ((ne_of_lt (nthElem_strictMono hxs (by omega) hlt (by omega))) hab)
      · rfl
      · exact False.elim ((ne_of_gt (nthElem_strictMono hxs (by omega) hgt (by omega))) hab)
    rw [Finset.sum_image hinj]
    dsimp only [id_eq]
    have htele : ∀ m, r₁ ≤ m → m ≤ k →
        prefixSumNat xs r₁ + (∑ j ∈ Finset.Icc (r₁ + 1) m, nthElem xs j) = prefixSumNat xs m := by
      intro m hm1 hmk
      obtain ⟨d, rfl⟩ : ∃ d, m = r₁ + d := ⟨m - r₁, by omega⟩
      induction d with
      | zero =>
        have hempty : Finset.Icc (r₁ + 1) (r₁ + 0) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hempty]
        simp
      | succ d ih =>
        have hprev := ih (by omega) (by omega)
        have hIcc : insert (r₁ + d + 1) (Finset.Icc (r₁ + 1) (r₁ + d)) =
            Finset.Icc (r₁ + 1) (r₁ + (d + 1)) := by
          ext u
          simp only [Finset.mem_insert, Finset.mem_Icc]
          omega
        have hnot : r₁ + d + 1 ∉ Finset.Icc (r₁ + 1) (r₁ + d) := by
          rw [Finset.mem_Icc]; omega
        rw [← hIcc, Finset.sum_insert hnot]
        have hstep : r₁ + (d + 1) = (r₁ + d) + 1 := by omega
        rw [hstep, prefixSumNat_succ (by omega)]
        omega
    have ht := htele r₂ (by omega) hr₂k
    dsimp only [I]
    omega

/-- Instantiating `clique_growth_bound` with the `k + 1` prefix sums `s₀ < s₁ < ⋯ < s_k` gives
`(k + 1) * n + x_{k + 1} ≤ x_n + (k + 1) * k + s_k + 1`. -/
theorem prefix_sums_clique_bound {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) (hn : n ≤ xs.length) :
    (k + 1) * n + nthElem xs (k + 1) ≤
      nthElem xs n + (k + 1) * k + prefixSumNat xs k + 1 := by
  let R := Finset.range (k + 1)
  let D := R.image (prefixSumNat xs)
  have hinj : Set.InjOn (prefixSumNat xs) (R : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact False.elim ((ne_of_lt (prefixSumNat_strictMono hxs hlt (by omega))) heq)
    · rfl
    · exact False.elim ((ne_of_gt (prefixSumNat_strictMono hxs hgt (by omega))) heq)
  have hcard : D.card = k + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hspan : ∀ d ∈ D, d ≤ prefixSumNat xs k := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨r, hr, rfl⟩
    rw [Finset.mem_range] at hr
    rcases eq_or_lt_of_le (by omega : r ≤ k) with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (prefixSumNat_strictMono hxs hlt (by omega))
  have hdiff : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ < d₂ → NonemptyPrefixSum (xs.take k) (d₂ - d₁) := by
    intro d₁ hd₁ d₂ hd₂ hlt
    rcases Finset.mem_image.mp hd₁ with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp hd₂ with ⟨r₂, hr₂, rfl⟩
    rw [Finset.mem_range] at hr₁ hr₂
    have hrlt : r₁ < r₂ := by
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hgt
      · omega
      · have := prefixSumNat_strictMono hxs hgt (by omega : r₁ ≤ xs.length)
        omega
    exact prefixSumNat_diff_nonemptyPrefixSum hxs hrlt (by omega) (by omega)
  have hcg := clique_growth_bound hxs hk1 hkn hn hspan hdiff
  simpa [hcard] using hcg

/-- **Universal `2 n - 2` Baseline Bound**: for every `1 ≤ n ≤ xs.length`, `2 * n ≤ x_n + 2`. -/
theorem two_mul_le_nthElem_add_two {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ xs.length) :
    2 * n ≤ nthElem xs n + 2 := by
  rcases eq_or_lt_of_le hn1 with rfl | hgt1
  · have h1 := nthElem_pos hxs (n := 1) le_rfl hn
    omega
  · have hcg := prefix_sums_clique_bound hxs (k := 1) (n := n) le_rfl (by omega) hn
    simp only [Nat.reduceAdd, Nat.mul_one] at hcg
    have hp1 : prefixSumNat xs 1 = nthElem xs 1 := by
      have h0 := prefixSumNat_succ (xs := xs) (r := 0) (by omega)
      simp only [Nat.zero_add] at h0
      have hz : prefixSumNat xs 0 = 0 := rfl
      omega
    have hx12 : nthElem xs 1 < nthElem xs 2 := nthElem_strictMono hxs le_rfl (by omega) (by omega)
    omega

private theorem two_mul_prefixSumNat_pred_le {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ xs.length) :
    2 * prefixSumNat xs (k - 1) + k * (k - 1) ≤ 2 * (k - 1) * nthElem xs k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    change 2 * 0 + 1 * 0 ≤ 2 * 0 * nthElem xs 1
    omega
  | succ m ih =>
    have hprev := ih (by omega) (by omega)
    rw [prefixSumNat_succ (by omega : m < xs.length)]
    have hlt : nthElem xs (m + 1) + 1 ≤ nthElem xs (m + 1 + 1) :=
      nthElem_strictMono hxs (by omega) (by omega) hk
    -- 2 * s_m + (m+1)*m ≤ 2 * m * x_{m+1} ≤ 2 * m * (x_{m+2} - 1), and 2 * x_{m+1} ≤ 2 * (x_{m+2} - 1)
    have hmul1 : 2 * m * nthElem xs (m + 1) + 2 * m ≤ 2 * m * nthElem xs (m + 1 + 1) := by
      have := Nat.mul_le_mul_left (2 * m) hlt
      linarith
    linarith

/-- **Universal Prefix-Chain Growth Theorem**:
Whenever `1 ≤ k`, `k + 1 ≤ n ≤ xs.length`, and `x_k ≤ bHi`,
`(k + 1) * n ≤ x_n + (k - 1) * bHi + k * (k + 3) / 2`. -/
theorem prefix_chain_growth_bound {xs : List ℕ} (hxs : IsSortedSumFreeList xs)
    {k n bHi : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) (hn : n ≤ xs.length)
    (hhi : nthElem xs k ≤ bHi) :
    (k + 1) * n ≤ nthElem xs n + (k - 1) * bHi + (k * (k + 3)) / 2 := by
  have hcg := prefix_sums_clique_bound hxs hk1 hkn hn
  have hsk : prefixSumNat xs k = prefixSumNat xs (k - 1) + nthElem xs k := by
    have heq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [heq]
    rw [prefixSumNat_succ (by omega)]
    rw [← heq]
  have hxk_lt : nthElem xs k + 1 ≤ nthElem xs (k + 1) :=
    nthElem_strictMono hxs hk1 (by omega) (by omega)
  have hsum_bd := two_mul_prefixSumNat_pred_le hxs hk1 (by omega)
  have hb_mul : 2 * (k - 1) * nthElem xs k ≤ 2 * (k - 1) * bHi :=
    Nat.mul_le_mul_left (2 * (k - 1)) hhi
  have heven : Even (k * (k + 3)) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨m * (m + m + 3), ?_⟩; ring
    · refine ⟨(2 * m + 1) * (m + 2), ?_⟩; ring
  rcases heven with ⟨q, hq⟩
  have hdiv : (k * (k + 3)) / 2 = q := by omega
  rw [hdiv]
  have h2cg : 2 * ((k + 1) * n + nthElem xs (k + 1)) ≤
      2 * (nthElem xs n + (k + 1) * k + prefixSumNat xs k + 1) :=
    Nat.mul_le_mul_left 2 hcg
  have halg : 2 * (k + 1) * k + 2 * (k - 1) * bHi =
      k * (k - 1) + 2 * (k - 1) * bHi + k * (k + 3) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  linarith

end TruthMines.SumFreeSequenceReciprocalSum
