module

public import TruthMines.Results.BeyondEndoscopyCentralBoundary.CyclotomicPolys
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Universal Open Unit-Disk Core Zeros for All Symmetric-Power Degrees `k ≥ 7`

Establishes that for every symmetric-power degree `k ≥ 7`, the classical `SL₂`-invariant Hilbert
series `hankelModeSeries k 0 X` (`a = 0`) possesses at least one zero `X₀` strictly inside the
punctured open unit disk `0 < ‖X₀‖ < 1`:
1. **Hermite Reciprocity**: `symWeightMultiplicity k d m = symWeightMultiplicity d k m` and
   `clebschGordanMultiplicity k d a = clebschGordanMultiplicity d k a` for all `k, d, a, m`, via
   cumulative tail-sum histogram conjugation.
2. **Molien Reciprocity & Newton Logarithmic Power-Sum Obstruction**: If `hankelModeSeries k 0` had
   no zero in `{0 < ‖X‖ < 1}`, then all complex roots of `modeNumList k 0` would lie on the unit
   circle `‖z‖ = 1` with total multiplicity at most `univDenomDeg k - (k + 1)`, forcing every
   Newton logarithmic coefficient `c_N(R_{k, 0})` (`N ≥ 1`) to satisfy
   `|c_N(R_{k, 0})| ≤ 2 * univDenomDeg k - (k + 1)`.
3. **All-Degree Contradiction (`k ≥ 7`)**: Proved computationally via certified power-series
   division and Hermite reciprocity for `7 ≤ k ≤ 243` (including `k = 8` at `N = 42`), and
   analytically via Shioda's `R_{8, 0}` five-fold iterated geometric-series lower bound for all
   `k ≥ 244`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BeyondEndoscopyCentralBoundary

open Complex Metric Set Filter Topology
open scoped BigOperators Classical Polynomial

/-! ## Section 1: Hermite Reciprocity (`Sym^d(Sym^k ℂ²) ≅ Sym^k(Sym^d ℂ²)`) -/

/-- Upper tail sum `U_n(t) = ∑_{i ≥ t} n_i` of a multi-index `n : Fin (k + 1) → ℕ`. -/
def hermiteUpperSum (k : ℕ) (n : Fin (k + 1) → ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => t ≤ i.val), n i

/-- Hermite conjugate multi-index `n' : Fin (d + 1) → ℕ`, counting how many thresholds
`r ∈ Fin k` have tail sum `∑_{i > r} n_i = j`. -/
def hermiteConj (k d : ℕ) (n : Fin (k + 1) → ℕ) (j : Fin (d + 1)) : ℕ :=
  (Finset.univ.filter (fun r : Fin k => hermiteUpperSum k n (r.val + 1) = j.val)).card

private lemma hermiteUpperSum_zero (k : ℕ) (n : Fin (k + 1) → ℕ) :
    hermiteUpperSum k n 0 = ∑ i : Fin (k + 1), n i := by
  unfold hermiteUpperSum
  have hflt : Finset.univ.filter (fun i : Fin (k + 1) => 0 ≤ i.val) = Finset.univ := by
    ext i; simp
  rw [hflt]

private lemma hermiteUpperSum_succ_end (k : ℕ) (n : Fin (k + 1) → ℕ) :
    hermiteUpperSum k n (k + 1) = 0 := by
  unfold hermiteUpperSum
  have hflt : Finset.univ.filter (fun i : Fin (k + 1) => k + 1 ≤ i.val) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact Nat.not_le_of_gt i.isLt
  rw [hflt, Finset.sum_empty]

private lemma hermiteUpperSum_anti (k : ℕ) (n : Fin (k + 1) → ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    hermiteUpperSum k n t₂ ≤ hermiteUpperSum k n t₁ := by
  unfold hermiteUpperSum
  refine Finset.sum_le_sum_of_subset fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact h.trans hi

private lemma hermiteUpperSum_step (k : ℕ) (n : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    hermiteUpperSum k n i.val = n i + hermiteUpperSum k n (i.val + 1) := by
  unfold hermiteUpperSum
  have hsplit : Finset.univ.filter (fun l : Fin (k + 1) => i.val ≤ l.val) =
      insert i (Finset.univ.filter (fun l : Fin (k + 1) => i.val + 1 ≤ l.val)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : i ∉ Finset.univ.filter (fun l : Fin (k + 1) => i.val + 1 ≤ l.val) := by
    simp
  rw [hsplit, Finset.sum_insert hnot]

private lemma hermiteConj_sum {k d : ℕ} {n : Fin (k + 1) → ℕ}
    (hd : ∑ i : Fin (k + 1), n i = d) :
    ∑ j : Fin (d + 1), hermiteConj k d n j = k := by
  unfold hermiteConj
  have hbound : ∀ r : Fin k, hermiteUpperSum k n (r.val + 1) < d + 1 := fun r => by
    have hle : hermiteUpperSum k n (r.val + 1) ≤ d := by
      rw [← hd, ← hermiteUpperSum_zero]
      exact hermiteUpperSum_anti k n (Nat.zero_le _)
    omega
  let f : Fin k → Fin (d + 1) := fun r => ⟨hermiteUpperSum k n (r.val + 1), hbound r⟩
  have hcard : ∑ j : Fin (d + 1),
      (Finset.univ.filter (fun r : Fin k => f r = j)).card = (Finset.univ : Finset (Fin k)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext r; simp
    · intro j₁ _ j₂ _ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      exact hne (hr₁.symm.trans hr₂)
  simpa [f, Fin.ext_iff] using hcard

private lemma hermiteConj_weighted_sum {k d : ℕ} {n : Fin (k + 1) → ℕ}
    (hd : ∑ i : Fin (k + 1), n i = d) :
    ∑ j : Fin (d + 1), j.val * hermiteConj k d n j =
      ∑ i : Fin (k + 1), i.val * n i := by
  unfold hermiteConj
  have hbound : ∀ r : Fin k, hermiteUpperSum k n (r.val + 1) < d + 1 := fun r => by
    have hle : hermiteUpperSum k n (r.val + 1) ≤ d := by
      rw [← hd, ← hermiteUpperSum_zero]
      exact hermiteUpperSum_anti k n (Nat.zero_le _)
    omega
  let f : Fin k → Fin (d + 1) := fun r => ⟨hermiteUpperSum k n (r.val + 1), hbound r⟩
  have h1 : ∑ j : Fin (d + 1), j.val *
        (Finset.univ.filter (fun r : Fin k => hermiteUpperSum k n (r.val + 1) = j.val)).card =
      ∑ r : Fin k, hermiteUpperSum k n (r.val + 1) := by
    calc ∑ j : Fin (d + 1), j.val *
            (Finset.univ.filter (fun r : Fin k => f r = j)).card
        = ∑ j : Fin (d + 1), ∑ r ∈ Finset.univ.filter (fun r : Fin k => f r = j), (f r).val := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_congr rfl (fun r hr => by
            have := (Finset.mem_filter.mp hr).2; rw [this]),
            Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ r : Fin k, (f r).val := by
          rw [← Finset.sum_biUnion]
          · congr 1; ext r; simp
          · intro j₁ _ j₂ _ hne
            dsimp [Function.onFun]; rw [Finset.disjoint_left]
            intro r hr₁ hr₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
            exact hne (hr₁.symm.trans hr₂)
  rw [h1]
  unfold hermiteUpperSum
  calc ∑ r : Fin k, ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => r.val + 1 ≤ i.val), n i
      = ∑ r : Fin k, ∑ i : Fin (k + 1), (if r.val < i.val then n i else 0) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => by
          by_cases h : r.val < i.val
          · have h1 : r.val + 1 ≤ i.val := h
            simp [h, h1]
          · have h1 : ¬ (r.val + 1 ≤ i.val) := by omega
            simp [h, h1]
    _ = ∑ i : Fin (k + 1), ∑ r : Fin k, (if r.val < i.val then n i else 0) := Finset.sum_comm
    _ = ∑ i : Fin (k + 1), i.val * n i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1
        have hbij : (Finset.univ.filter (fun r : Fin k => r.val < i.val)).card =
            (Finset.range i.val).card := by
          refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
          · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
          · intro r₁ _ r₂ _ h; exact Fin.ext h
          · intro m hm
            rw [Finset.mem_range] at hm
            have hi : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
            exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
        rw [hbij, Finset.card_range]

private lemma hermiteConj_torusWeight {k d : ℕ} {n : Fin (k + 1) → ℕ}
    (hd : ∑ i : Fin (k + 1), n i = d) :
    ∑ j : Fin (d + 1), (hermiteConj k d n j : ℤ) * torusWeight d j =
      ∑ i : Fin (k + 1), (n i : ℤ) * torusWeight k i := by
  have hsum_n : (∑ i : Fin (k + 1), (n i : ℤ)) = (d : ℤ) := by exact_mod_cast hd
  have hsum_c : (∑ j : Fin (d + 1), (hermiteConj k d n j : ℤ)) = (k : ℤ) := by
    exact_mod_cast hermiteConj_sum hd
  have hw : (∑ j : Fin (d + 1), (j.val : ℤ) * (hermiteConj k d n j : ℤ)) =
      ∑ i : Fin (k + 1), (i.val : ℤ) * (n i : ℤ) := by
    exact_mod_cast hermiteConj_weighted_sum hd
  have hexpand : ∀ (M : ℕ) (g : Fin (M + 1) → ℕ),
      ∑ l : Fin (M + 1), (g l : ℤ) * torusWeight M l =
        2 * (∑ l : Fin (M + 1), (l.val : ℤ) * (g l : ℤ)) -
          (M : ℤ) * (∑ l : Fin (M + 1), (g l : ℤ)) := by
    intro M g
    unfold torusWeight
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hexpand d (hermiteConj k d n), hexpand k n, hw, hsum_c, hsum_n, mul_comm (k : ℤ) (d : ℤ)]

private lemma hermiteConj_involutive {k d : ℕ} {n : Fin (k + 1) → ℕ}
    (hd : ∑ i : Fin (k + 1), n i = d) :
    hermiteConj d k (hermiteConj k d n) = n := by
  have hbound : ∀ r : Fin k, hermiteUpperSum k n (r.val + 1) < d + 1 := fun r => by
    have hle : hermiteUpperSum k n (r.val + 1) ≤ d := by
      rw [← hd, ← hermiteUpperSum_zero]
      exact hermiteUpperSum_anti k n (Nat.zero_le _)
    omega
  let f : Fin k → Fin (d + 1) := fun r => ⟨hermiteUpperSum k n (r.val + 1), hbound r⟩
  have htail_dual : ∀ s : Fin d,
      hermiteUpperSum d (hermiteConj k d n) (s.val + 1) =
        (Finset.univ.filter (fun r : Fin k => s.val < (f r).val)).card := by
    intro s
    unfold hermiteUpperSum hermiteConj
    have hpartition :
        Finset.univ.filter (fun r : Fin k => s.val < (f r).val) =
          (Finset.univ.filter (fun j : Fin (d + 1) => s.val + 1 ≤ j.val)).biUnion
            (fun j => Finset.univ.filter (fun r : Fin k => f r = j)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hr; exact ⟨f r, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩; omega
    have hdisj : Set.PairwiseDisjoint
        ↑(Finset.univ.filter (fun j : Fin (d + 1) => s.val + 1 ≤ j.val))
        (fun j => Finset.univ.filter (fun r : Fin k => f r = j)) := by
      intro j₁ _ j₂ _ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      exact hne (hr₁.symm.trans hr₂)
    rw [hpartition, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
  ext i
  nth_rw 1 [hermiteConj]
  have hflt_eq : Finset.univ.filter
        (fun r : Fin d => hermiteUpperSum d (hermiteConj k d n) (r.val + 1) = i.val) =
      Finset.univ.filter
        (fun s : Fin d => (Finset.univ.filter (fun r : Fin k => s.val < (f r).val)).card = i.val) := by
    refine Finset.filter_congr fun s _ => ?_
    rw [htail_dual s]
  rw [hflt_eq]
  have hiff : ∀ s : Fin d,
      (Finset.univ.filter (fun r : Fin k => s.val < (f r).val)).card = i.val ↔
        hermiteUpperSum k n (i.val + 1) ≤ s.val ∧ s.val < hermiteUpperSum k n i.val := by
    intro s
    set S := Finset.univ.filter (fun r : Fin k => s.val < (f r).val)
    set I_lt := Finset.univ.filter (fun r : Fin k => r.val < i.val)
    have hI_card : I_lt.card = i.val := by
      have hi : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
      refine (Finset.card_bij (fun r _ => r.val)
        (fun r hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
        (fun r₁ _ r₂ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
        (Finset.card_range i.val)
    constructor
    · intro hcard
      constructor
      · by_contra! hlt
        have hi_lt_k : i.val < k := by
          by_contra! hge
          have heq : i.val = k := by have := i.isLt; omega
          rw [heq, hermiteUpperSum_succ_end] at hlt
          omega
        let r₀ : Fin k := ⟨i.val, hi_lt_k⟩
        have hsub : I_lt ⊆ S := by
          intro r hr
          have hr_lt : r.val < i.val := (Finset.mem_filter.mp hr).2
          have hge_u : hermiteUpperSum k n (i.val + 1) ≤ (f r).val :=
            hermiteUpperSum_anti k n (by omega)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.trans_le hge_u⟩
        have hr₀_mem : r₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hr₀_not : r₀ ∉ I_lt := by simp [I_lt, r₀]
        have hlt_card : I_lt.card < S.card :=
          Finset.card_lt_card ⟨hsub, fun hss => hr₀_not (hss hr₀_mem)⟩
        omega
      · by_contra! hge
        have hi_pos : 0 < i.val := by
          by_contra! h0
          have hi0 : i.val = 0 := by omega
          rw [hi0, hermiteUpperSum_zero, hd] at hge
          exact absurd s.isLt (not_lt.mpr hge)
        let r₁ : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩
        have hsub : S ⊆ I_lt.erase r₁ := by
          intro r hr
          have hs_lt : s.val < hermiteUpperSum k n (r.val + 1) := (Finset.mem_filter.mp hr).2
          have hnot : ¬ (i.val ≤ r.val + 1) := by
            intro hle
            have := hermiteUpperSum_anti k n hle
            omega
          have hr_lt : r.val < i.val - 1 := by omega
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
          intro heq
          have : r.val = i.val - 1 := congrArg Fin.val heq
          omega
        have hr₁_mem : r₁ ∈ I_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [r₁]; omega⟩
        have hle_card : S.card ≤ (I_lt.erase r₁).card := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hr₁_mem] at hle_card
        omega
    · rintro ⟨hlo, hhi⟩
      have hEq : S = I_lt := by
        ext r
        simp only [S, I_lt, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hs_lt
          by_contra! hge
          have := hermiteUpperSum_anti k n (show i.val + 1 ≤ r.val + 1 by omega)
          dsimp [f] at hs_lt
          omega
        · intro hr_lt
          have := hermiteUpperSum_anti k n (show r.val + 1 ≤ i.val by omega)
          dsimp [f]
          omega
      rw [hEq, hI_card]
  have hEq_flt :
      (Finset.univ.filter fun s : Fin d =>
        (Finset.univ.filter (fun r : Fin k => s.val < (f r).val)).card = i.val).card =
      (Finset.Ico (hermiteUpperSum k n (i.val + 1)) (hermiteUpperSum k n i.val)).card := by
    refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_Ico]
      exact (hiff s).mp (Finset.mem_filter.mp hs).2
    · intro s₁ _ s₂ _ h; exact Fin.ext h
    · intro m hm
      rw [Finset.mem_Ico] at hm
      have hhi_le : hermiteUpperSum k n i.val ≤ d := by
        rw [← hd, ← hermiteUpperSum_zero]
        exact hermiteUpperSum_anti k n (Nat.zero_le _)
      refine ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hiff ⟨m, by omega⟩).mpr hm⟩, rfl⟩
  rw [hEq_flt, Nat.card_Ico]
  have hstep := hermiteUpperSum_step k n i
  omega

/-- **Hermite Reciprocity for `SL₂` Torus Weight Multiplicities**:
`dim(Sym^d(Sym^k ℂ²))_m = dim(Sym^k(Sym^d ℂ²))_m` for all `k, d : ℕ` and `m : ℤ`. -/
theorem symWeightMultiplicity_comm (k d : ℕ) (m : ℤ) :
    symWeightMultiplicity k d m = symWeightMultiplicity d k m := by
  rw [symWeightMultiplicity_eq_card_filter, symWeightMultiplicity_eq_card_filter]
  refine Finset.card_bij (fun n _ => hermiteConj k d n) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, mem_degreeTuples_iff] at hn ⊢
    exact ⟨hermiteConj_sum hn.1, by rw [hermiteConj_torusWeight hn.1, hn.2]⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    have hd₁ : ∑ i, n₁ i = d := mem_degreeTuples_iff.mp (Finset.mem_filter.mp hn₁).1
    have hd₂ : ∑ i, n₂ i = d := mem_degreeTuples_iff.mp (Finset.mem_filter.mp hn₂).1
    rw [← hermiteConj_involutive hd₁, ← hermiteConj_involutive hd₂, heq]
  · intro n' hn'
    simp only [Finset.mem_filter, mem_degreeTuples_iff] at hn'
    refine ⟨hermiteConj d k n', ?_, hermiteConj_involutive hn'.1⟩
    simp only [Finset.mem_filter, mem_degreeTuples_iff]
    exact ⟨hermiteConj_sum hn'.1, by rw [hermiteConj_torusWeight hn'.1, hn'.2]⟩

/-- **Hermite Reciprocity for Clebsch–Gordan Multiplicities**:
`mult_{Sym^{2a}}(Sym^d(Sym^k ℂ²)) = mult_{Sym^{2a}}(Sym^k(Sym^d ℂ²))` for all `k, d, a : ℕ`. -/
theorem clebschGordanMultiplicity_comm (k d a : ℕ) :
    clebschGordanMultiplicity k d a = clebschGordanMultiplicity d k a := by
  unfold clebschGordanMultiplicity
  rw [symWeightMultiplicity_comm k d, symWeightMultiplicity_comm k d]

/-! ## Section 2: Power-Series Truncation, Unit-Circle Polynomial Factorization, and Newton Bounds -/

/-- `Polynomial ℂ` realization of a `List ℤ` polynomial. -/
noncomputable def toPoly : List ℤ → Polynomial ℂ
  | [] => 0
  | c :: cs => Polynomial.C (c : ℂ) + Polynomial.X * toPoly cs

lemma eval_toPoly : ∀ (p : List ℤ) (z : ℂ), (toPoly p).eval z = evalList p z
  | [], _ => by simp [toPoly, evalList]
  | c :: cs, z => by simp [toPoly, evalList, eval_toPoly cs z]

/-- Every complex polynomial `P` with `P(0) = 1` whose complex roots all lie on the unit circle
factors identically as `∏_{u ∈ L} (1 - u X)` with `∀ u ∈ L, ‖u‖ = 1`. -/
private lemma exists_unit_list_prod_of_eval_zero_one :
    ∀ (N : ℕ) (P : Polynomial ℂ), P.natDegree ≤ N → P.eval 0 = 1 →
      (∀ z : ℂ, P.eval z = 0 → ‖z‖ = 1) →
      ∃ L : List ℂ, (∀ u ∈ L, ‖u‖ = 1) ∧
        P = (L.map fun u => (1 : Polynomial ℂ) - Polynomial.C u * Polynomial.X).prod
  | 0, P, hdeg, hP0, _ => by
    have h0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hc : P.coeff 0 = 1 := by
      have := hP0; rw [hC, Polynomial.eval_C] at this; exact this
    refine ⟨[], by simp, ?_⟩
    rw [hC, hc]; simp
  | N + 1, P, hdeg, hP0, hroots => by
    by_cases hle : P.natDegree ≤ N
    · exact exists_unit_list_prod_of_eval_zero_one N P hle hP0 hroots
    · have hP_ne : P ≠ 0 := by intro h; subst h; simp at hP0
      have hdeg_pos : 0 < P.natDegree := by omega
      have hdeg_ne : P.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hP_ne]
        exact_mod_cast hdeg_pos.ne'
      obtain ⟨r, hr_root⟩ := IsAlgClosed.exists_root P hdeg_ne
      have hr_eval : P.eval r = 0 := hr_root
      have hr_norm : ‖r‖ = 1 := hroots r hr_eval
      have hr_ne : r ≠ 0 := by intro h; subst h; simp at hr_norm
      obtain ⟨Q, hQ_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hr_root
      let Q₁ : Polynomial ℂ := Polynomial.C (-r) * Q
      let lin : Polynomial ℂ := 1 - Polynomial.C (r⁻¹) * Polynomial.X
      have hP_fact : P = lin * Q₁ := by
        rw [hQ_eq]
        dsimp [lin, Q₁]
        have hlin : Polynomial.X - Polynomial.C r =
            (1 - Polynomial.C (r⁻¹) * Polynomial.X) * Polynomial.C (-r) := by
          calc Polynomial.X - Polynomial.C r
              = Polynomial.C (1 : ℂ) * Polynomial.X - Polynomial.C r := by simp
            _ = Polynomial.C (r⁻¹ * r) * Polynomial.X - Polynomial.C r := by
                  rw [inv_mul_cancel₀ hr_ne]
            _ = (1 - Polynomial.C (r⁻¹) * Polynomial.X) * Polynomial.C (-r) := by
                  simp only [Polynomial.C_mul, Polynomial.C_neg]; ring
        rw [hlin, mul_assoc]
      have hQ₁_zero : Q₁.eval 0 = 1 := by
        have := congrArg (Polynomial.eval 0) hP_fact
        simpa [hP0, lin] using this.symm
      have hQ₁_ne : Q₁ ≠ 0 := by intro h; rw [h] at hQ₁_zero; simp at hQ₁_zero
      have hlin_deg : lin.natDegree = 1 := by
        refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_)
          (Polynomial.le_natDegree_of_ne_zero (n := 1) ?_)
        · dsimp [lin]
          rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
            Polynomial.coeff_X]
          have h1 : ¬ (m = 0) := by omega
          have h2 : ¬ (1 = m) := by omega
          simp [h1, h2]
        · dsimp [lin]
          rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
            Polynomial.coeff_X]
          simp [hr_ne]
      have hlin_ne : lin ≠ 0 := by intro h; rw [h] at hlin_deg; simp at hlin_deg
      have hQ₁_deg : Q₁.natDegree ≤ N := by
        have hmul_deg := Polynomial.natDegree_mul hlin_ne hQ₁_ne
        rw [← hP_fact, hlin_deg] at hmul_deg
        omega
      have hQ₁_roots : ∀ z : ℂ, Q₁.eval z = 0 → ‖z‖ = 1 := by
        intro z hz
        apply hroots z
        rw [hP_fact, Polynomial.eval_mul, hz, mul_zero]
      obtain ⟨L₁, hL₁_norm, hQ₁_prod⟩ :=
        exists_unit_list_prod_of_eval_zero_one N Q₁ hQ₁_deg hQ₁_zero hQ₁_roots
      refine ⟨r⁻¹ :: L₁, ?_, ?_⟩
      · intro u hu
        rw [List.mem_cons] at hu
        rcases hu with rfl | hu
        · simp [hr_norm]
        · exact hL₁_norm u hu
      · simp only [List.map_cons, List.prod_cons]
        rw [hP_fact, hQ₁_prod]

set_option maxHeartbeats 400000 in
/-- If an analytic power series `∑' n, a_n X^n` satisfies `‖∑' n, a_n X^n‖ ≤ C * ‖X‖^{N + 1}`
for all `‖X‖ ≤ 1 / 2`, then `a_n = 0` for every `n ≤ N`. -/
private lemma coeff_eq_zero_of_tsum_bound {a : ℕ → ℂ}
    (hsum : ∀ X : ℂ, ‖X‖ ≤ 1 / 2 → Summable (fun n : ℕ => a n * X ^ n))
    {C : ℝ} {N : ℕ}
    (hbound : ∀ X : ℂ, ‖X‖ ≤ 1 / 2 → ‖∑' n : ℕ, a n * X ^ n‖ ≤ C * ‖X‖ ^ (N + 1)) :
    ∀ n ≤ N, a n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_contra hne
    have hsplit : ∀ X : ℂ, 0 < ‖X‖ → ‖X‖ ≤ 1 / 2 →
        a n + X * (∑' k : ℕ, a (k + n + 1) * X ^ k) =
          (∑' m : ℕ, a m * X ^ m) / X ^ n := by
      intro X hXpos hXle
      have hs := hsum X hXle
      have h1 := hs.sum_add_tsum_nat_add (n + 1)
      have hpref : ∑ m ∈ Finset.range (n + 1), a m * X ^ m = a n * X ^ n := by
        rw [Finset.sum_range_succ]
        have hzero : ∑ m ∈ Finset.range n, a m * X ^ m = 0 :=
          Finset.sum_eq_zero fun m hm => by
            have hm_lt : m < n := Finset.mem_range.mp hm
            rw [ih m hm_lt (hm_lt.le.trans hn), zero_mul]
        rw [hzero, zero_add]
      rw [hpref] at h1
      have htail : (∑' k : ℕ, a (k + (n + 1)) * X ^ (k + (n + 1))) =
          X ^ n * (X * ∑' k : ℕ, a (k + n + 1) * X ^ k) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
        congr 1; ext k
        have hk1 : k + (n + 1) = k + n + 1 := by omega
        have hpow : X ^ (k + n + 1) = X ^ n * (X * X ^ k) := by
          rw [pow_add, pow_add, pow_one]; ring
        rw [hk1, hpow]; ring
      rw [htail] at h1
      have hXn : X ^ n ≠ 0 := pow_ne_zero n (norm_pos_iff.mp hXpos)
      rw [eq_div_iff hXn]
      linear_combination h1
    have htail_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ X : ℂ, ‖X‖ ≤ 1 / 2 →
        ‖∑' k : ℕ, a (k + n + 1) * X ^ k‖ ≤ M := by
      have hs_half : Summable (fun m : ℕ => ‖a m‖ * (1 / 2 : ℝ) ^ m) := by
        have hs_c := hsum (1 / 2 : ℂ) (by norm_num)
        refine hs_c.norm.congr fun m => ?_
        rw [norm_mul, norm_pow]; norm_num
      have hs_shift : Summable (fun k : ℕ => ‖a (k + (n + 1))‖ * (1 / 2 : ℝ) ^ (k + (n + 1))) :=
        (summable_nat_add_iff (n + 1)).mpr hs_half
      have hs_scaled : Summable (fun k : ℕ => ‖a (k + n + 1)‖ * (1 / 2 : ℝ) ^ k) := by
        have h' := hs_shift.mul_left ((2 : ℝ) ^ (n + 1))
        refine h'.congr fun k => ?_
        have hk1 : k + (n + 1) = k + n + 1 := by omega
        have hpow : (1 / 2 : ℝ) ^ (k + n + 1) = (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ k := by
          rw [show k + n + 1 = (n + 1) + k by omega, pow_add]
        have hcancel : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) = 1 := by
          rw [← mul_pow]; norm_num
        rw [hk1, hpow]
        calc (2 : ℝ) ^ (n + 1) * (‖a (k + n + 1)‖ * ((1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ k))
            = ((2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1)) *
                (‖a (k + n + 1)‖ * (1 / 2 : ℝ) ^ k) := by ring
          _ = ‖a (k + n + 1)‖ * (1 / 2 : ℝ) ^ k := by rw [hcancel, one_mul]
      refine ⟨∑' k : ℕ, ‖a (k + n + 1)‖ * (1 / 2 : ℝ) ^ k,
        tsum_nonneg (fun k => by positivity), fun X hXle => ?_⟩
      have hle_term : ∀ k : ℕ, ‖a (k + n + 1) * X ^ k‖ ≤ ‖a (k + n + 1)‖ * (1 / 2 : ℝ) ^ k :=
        fun k => by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg X) hXle k) (norm_nonneg _)
      have hs_X : Summable (fun k : ℕ => ‖a (k + n + 1) * X ^ k‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_term hs_scaled
      exact (norm_tsum_le_tsum_norm hs_X).trans (hs_X.tsum_le_tsum hle_term hs_scaled)
    obtain ⟨M, hM0, hM⟩ := htail_bdd
    set C' : ℝ := max C 0
    have hC'0 : 0 ≤ C' := le_max_right _ _
    have ha_pos : 0 < ‖a n‖ := norm_pos_iff.mpr hne
    let r : ℝ := min (1 / 2) (‖a n‖ / (2 * (M + C' + 1)))
    have hr_pos : 0 < r := by
      refine lt_min (by norm_num) (div_pos ha_pos ?_)
      linarith
    have hr_half : r ≤ 1 / 2 := min_le_left _ _
    have hr_small : r * (M + C') ≤ ‖a n‖ / 2 := by
      have h1 : r ≤ ‖a n‖ / (2 * (M + C' + 1)) := min_le_right _ _
      have hden : 0 < 2 * (M + C' + 1) := by linarith
      have h2 : r * (2 * (M + C' + 1)) ≤ ‖a n‖ := (le_div_iff₀ hden).mp h1
      nlinarith
    let X : ℂ := (r : ℂ)
    have hX_norm : ‖X‖ = r := by simp [X, abs_of_pos hr_pos]
    have hX_pos : 0 < ‖X‖ := by linarith
    have hX_le : ‖X‖ ≤ 1 / 2 := by linarith
    have heq := hsplit X hX_pos hX_le
    have hquot : ‖(∑' m : ℕ, a m * X ^ m) / X ^ n‖ ≤ C' * r := by
      rw [norm_div, norm_pow, hX_norm]
      have hb : ‖∑' m : ℕ, a m * X ^ m‖ ≤ C' * r ^ (N + 1) := by
        have := hbound X hX_le
        rw [hX_norm] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
      have hr_pow : r ^ (N + 1) ≤ r ^ n * r := by
        have hsub : r ^ (N + 1) = r ^ (n + 1) * r ^ (N - n) := by
          rw [← pow_add]; congr 1; omega
        have hle1 : r ^ (N - n) ≤ 1 := pow_le_one₀ hr_pos.le (by linarith)
        calc r ^ (N + 1) = r ^ (n + 1) * r ^ (N - n) := hsub
          _ ≤ r ^ (n + 1) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
          _ = r ^ n * r := by rw [mul_one, pow_succ]
      have hdiv : (C' * (r ^ n * r)) / r ^ n = C' * r := by
        have hrn : r ^ n ≠ 0 := pow_ne_zero n hr_pos.ne'
        field_simp [hrn]
      calc ‖∑' m : ℕ, a m * X ^ m‖ / r ^ n
          ≤ (C' * r ^ (N + 1)) / r ^ n :=
            div_le_div_of_nonneg_right hb (by positivity)
        _ ≤ (C' * (r ^ n * r)) / r ^ n :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_pow hC'0) (by positivity)
        _ = C' * r := hdiv
    have htri : ‖a n‖ ≤ r * M + C' * r := by
      have h1 : a n = (∑' m : ℕ, a m * X ^ m) / X ^ n -
          X * (∑' k : ℕ, a (k + n + 1) * X ^ k) := by linear_combination heq
      calc ‖a n‖
          ≤ ‖(∑' m : ℕ, a m * X ^ m) / X ^ n‖ +
              ‖X * (∑' k : ℕ, a (k + n + 1) * X ^ k)‖ := by
            rw [h1]; exact norm_sub_le _ _
        _ ≤ C' * r + r * M := by
            refine add_le_add hquot ?_
            rw [norm_mul, hX_norm]
            exact mul_le_mul_of_nonneg_left (hM X hX_le) hr_pos.le
        _ = r * M + C' * r := add_comm _ _
    linarith

/-- Structural prefix list `[c_0, c_1, ..., c_N]` of Newton logarithmic power sums. -/
def newtonLogSeq (r : ℕ → ℤ) : ℕ → List ℤ
  | 0 => [0]
  | M + 1 =>
    let prev := newtonLogSeq r M
    let s := ((List.range M).map fun m => coeffList prev (m + 1) * r (M - m)).sum
    prev ++ [((M + 1 : ℕ) : ℤ) * r (M + 1) - s]

/-- Newton logarithmic power-sum sequence `c_N` defined structurally via `newtonLogSeq`. -/
def newtonLogCoeff (r : ℕ → ℤ) (N : ℕ) : ℤ :=
  coeffList (newtonLogSeq r N) N

/-- Computable `List ℤ` version `[c_0, ..., c_N]` from `[r_0, ..., r_N]`. -/
def newtonLogList (rList : List ℤ) (N : ℕ) : List ℤ :=
  newtonLogSeq (coeffList rList) N

private lemma coeffList_append_singleton (L : List ℤ) (x : ℤ) (idx : ℕ) :
    coeffList (L ++ [x]) idx =
      if idx < L.length then coeffList L idx
      else if idx = L.length then x else 0 := by
  induction L generalizing idx with
  | nil =>
    cases idx <;> simp [coeffList]
  | cons c cs ih =>
    cases idx with
    | zero => simp [coeffList]
    | succ idx =>
      simp only [List.cons_append, coeffList, List.length_cons, Nat.succ_lt_succ_iff,
        Nat.succ.injEq]
      exact ih idx

private lemma list_sum_map_range (M : ℕ) (g : ℕ → ℤ) :
    ((List.range M).map g).sum = ∑ m ∈ Finset.range M, g m := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

private lemma length_newtonLogSeq (r : ℕ → ℤ) : ∀ M : ℕ, (newtonLogSeq r M).length = M + 1
  | 0 => rfl
  | M + 1 => by
    simp only [newtonLogSeq, List.length_append, length_newtonLogSeq r M, List.length_singleton]

private lemma coeffList_newtonLogSeq_of_le (r : ℕ → ℤ) :
    ∀ {M n : ℕ}, n ≤ M → coeffList (newtonLogSeq r M) n = newtonLogCoeff r n
  | 0, n, hn => by
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst hn0; rfl
  | M + 1, n, hn => by
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rfl
    · simp only [newtonLogSeq, coeffList_append_singleton, length_newtonLogSeq]
      have hlt' : n < M + 1 := hlt
      simp only [hlt', ↓reduceIte]
      exact coeffList_newtonLogSeq_of_le r (Nat.le_of_lt_succ hlt)

lemma newtonLogCoeff_zero (r : ℕ → ℤ) : newtonLogCoeff r 0 = 0 := rfl

lemma newtonLogCoeff_succ (r : ℕ → ℤ) (M : ℕ) :
    newtonLogCoeff r (M + 1) =
      ((M + 1 : ℕ) : ℤ) * r (M + 1) -
        ∑ m ∈ Finset.range M, newtonLogCoeff r (m + 1) * r (M - m) := by
  unfold newtonLogCoeff
  nth_rw 1 [newtonLogSeq]
  rw [coeffList_append_singleton, length_newtonLogSeq]
  simp only [lt_irrefl, ↓reduceIte]
  rw [list_sum_map_range]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [coeffList_newtonLogSeq_of_le r (by omega : m + 1 ≤ M)]
  rfl

lemma coeffList_newtonLogList (rList : List ℤ) (r : ℕ → ℤ) (N : ℕ)
    (hr : ∀ n ≤ N, coeffList rList n = r n) :
    ∀ n ≤ N, coeffList (newtonLogList rList N) n = newtonLogCoeff r n := by
  unfold newtonLogList
  suffices heq : ∀ M ≤ N, newtonLogSeq (coeffList rList) M = newtonLogSeq r M by
    intro n hn
    rw [heq N le_rfl, coeffList_newtonLogSeq_of_le r hn]
  intro M hM
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [newtonLogSeq, ih (Nat.le_of_succ_le hM), hr (M + 1) hM]
    have hmap : List.map (fun m => coeffList (newtonLogSeq r M) (m + 1) * coeffList rList (M - m))
          (List.range M) =
        List.map (fun m => coeffList (newtonLogSeq r M) (m + 1) * r (M - m))
          (List.range M) := by
      refine List.map_congr_left fun m hm => ?_
      rw [List.mem_range] at hm
      rw [hr (M - m) (by omega)]
    rw [hmap]

/-- Polynomial congruence modulo `X^{N + 1}` expressed via coefficients `0 .. N`. -/
private def polyEqMod (N : ℕ) (A B : Polynomial ℂ) : Prop :=
  ∀ m ≤ N, A.coeff m = B.coeff m

private lemma polyEqMod_refl (N : ℕ) (A : Polynomial ℂ) : polyEqMod N A A :=
  fun _ _ => rfl

private lemma polyEqMod_symm {N : ℕ} {A B : Polynomial ℂ} (h : polyEqMod N A B) :
    polyEqMod N B A :=
  fun m hm => (h m hm).symm

private lemma polyEqMod_trans {N : ℕ} {A B C : Polynomial ℂ}
    (h₁ : polyEqMod N A B) (h₂ : polyEqMod N B C) : polyEqMod N A C :=
  fun m hm => (h₁ m hm).trans (h₂ m hm)

private lemma polyEqMod_add {N : ℕ} {A₁ B₁ A₂ B₂ : Polynomial ℂ}
    (h₁ : polyEqMod N A₁ B₁) (h₂ : polyEqMod N A₂ B₂) :
    polyEqMod N (A₁ + A₂) (B₁ + B₂) := by
  intro m hm
  rw [Polynomial.coeff_add, Polynomial.coeff_add, h₁ m hm, h₂ m hm]

private lemma polyEqMod_sub {N : ℕ} {A₁ B₁ A₂ B₂ : Polynomial ℂ}
    (h₁ : polyEqMod N A₁ B₁) (h₂ : polyEqMod N A₂ B₂) :
    polyEqMod N (A₁ - A₂) (B₁ - B₂) := by
  intro m hm
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, h₁ m hm, h₂ m hm]

private lemma polyEqMod_mul {N : ℕ} {A₁ B₁ A₂ B₂ : Polynomial ℂ}
    (h₁ : polyEqMod N A₁ B₁) (h₂ : polyEqMod N A₂ B₂) :
    polyEqMod N (A₁ * A₂) (B₁ * B₂) := by
  intro m hm
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun uv huv => ?_
  have huv_eq : uv.1 + uv.2 = m := Finset.mem_antidiagonal.mp huv
  rw [h₁ uv.1 (by omega), h₂ uv.2 (by omega)]

private lemma polyEqMod_X_mul_derivative {N : ℕ} {A B : Polynomial ℂ}
    (h : polyEqMod N A B) :
    polyEqMod N (Polynomial.X * Polynomial.derivative A)
      (Polynomial.X * Polynomial.derivative B) := by
  intro m hm
  cases m with
  | zero => simp
  | succ m =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_derivative, Polynomial.coeff_derivative, h (m + 1) hm]

private lemma polyEqMod_cancel_left {N : ℕ} {U A B : Polynomial ℂ}
    (hU : U.coeff 0 = 1) (h : polyEqMod N (U * A) (U * B)) :
    polyEqMod N A B := by
  have hdiff : polyEqMod N (U * (A - B)) 0 := fun m hm => by
    rw [mul_sub, Polynomial.coeff_sub, h m hm, sub_self, Polynomial.coeff_zero]
  suffices hzero : ∀ m ≤ N, (A - B).coeff m = 0 by
    intro m hm
    have := hzero m hm
    rw [Polynomial.coeff_sub] at this
    exact sub_eq_zero.mp this
  intro m hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm0 := hdiff m hm
    rw [Polynomial.coeff_zero, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hm0
    rw [Finset.sum_range_succ'] at hm0
    have htail : ∑ k ∈ Finset.range m, U.coeff (k + 1) * (A - B).coeff (m - (k + 1)) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [Finset.mem_range] at hk
        rw [ih (m - (k + 1)) (by omega) (by omega), mul_zero]
    rw [htail, zero_add, Nat.sub_zero, hU, one_mul] at hm0
    exact hm0

private lemma polyEqMod_neg_X_deriv_prod_unit (N : ℕ) (L : List ℂ) :
    polyEqMod N
      (-(Polynomial.X * Polynomial.derivative
        ((L.map fun u => (1 : Polynomial ℂ) - Polynomial.C u * Polynomial.X).prod)))
      (((L.map fun u => (1 : Polynomial ℂ) - Polynomial.C u * Polynomial.X).prod) *
        ∑ n ∈ Finset.Icc 1 N,
          Polynomial.C ((L.map fun u => u ^ n).sum) * Polynomial.X ^ n) := by
  induction L with
  | nil =>
    intro m _
    simp
  | cons u us ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    set lin : Polynomial ℂ := 1 - Polynomial.C u * Polynomial.X
    set P₀ : Polynomial ℂ := (us.map fun v => (1 : Polynomial ℂ) - Polynomial.C v * Polynomial.X).prod
    have hderiv_lin : Polynomial.derivative lin = -Polynomial.C u := by
      dsimp [lin]
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub,
        Polynomial.derivative_C_mul_X]
    have hprod_deriv : -(Polynomial.X * Polynomial.derivative (lin * P₀)) =
        (Polynomial.C u * Polynomial.X) * P₀ + lin * (-(Polynomial.X * Polynomial.derivative P₀)) := by
      rw [Polynomial.derivative_mul, hderiv_lin]; ring
    rw [hprod_deriv]
    have hgeom : polyEqMod N (Polynomial.C u * Polynomial.X)
        (lin * ∑ n ∈ Finset.Icc 1 N, Polynomial.C (u ^ n) * Polynomial.X ^ n) := by
      intro m hm
      dsimp [lin]
      rw [sub_mul, one_mul, Polynomial.coeff_sub]
      have hc_sum : ∀ k : ℕ,
          (∑ n ∈ Finset.Icc 1 N, Polynomial.C (u ^ n) * Polynomial.X ^ n).coeff k =
            if 1 ≤ k ∧ k ≤ N then u ^ k else 0 := by
        intro k
        rw [Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        by_cases hk : k ∈ Finset.Icc 1 N
        · rw [Finset.sum_eq_single k
            (fun b _ hb => by simp [hb.symm]) (fun hnot => absurd hk hnot)]
          rw [Finset.mem_Icc] at hk
          simp [hk]
        · rw [Finset.sum_eq_zero fun b hb => by
            have hne : ¬ (k = b) := fun hEq => hk (hEq ▸ hb)
            simp [hne]]
          rw [Finset.mem_Icc] at hk
          simp [hk]
      cases m with
      | zero =>
        rw [hc_sum 0]; simp
      | succ m =>
        have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
        have hmulX : (Polynomial.C u * Polynomial.X *
            ∑ n ∈ Finset.Icc 1 N, Polynomial.C (u ^ n) * Polynomial.X ^ n).coeff (m + 1) =
            u * (∑ n ∈ Finset.Icc 1 N, Polynomial.C (u ^ n) * Polynomial.X ^ n).coeff m := by
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        rw [hc_sum (m + 1), hmulX, hc_sum m]
        simp only [hm1, hm, and_self, ↓reduceIte]
        cases m with
        | zero => simp
        | succ m' =>
          have hm'_le : 1 ≤ m' + 1 ∧ m' + 1 ≤ N := ⟨Nat.succ_pos _, by omega⟩
          simp only [hm'_le, and_self, ↓reduceIte, ← pow_succ']
          have hcx : (Polynomial.C u * Polynomial.X).coeff (m' + 2) = 0 := by
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]; simp
          rw [hcx, sub_self]
    have h1 := polyEqMod_mul hgeom (polyEqMod_refl N P₀)
    have h2 := polyEqMod_mul (polyEqMod_refl N lin) ih
    refine polyEqMod_trans (polyEqMod_add h1 h2) ?_
    have hring : lin * (∑ n ∈ Finset.Icc 1 N, Polynomial.C (u ^ n) * Polynomial.X ^ n) * P₀ +
        lin * (P₀ * ∑ n ∈ Finset.Icc 1 N,
          Polynomial.C ((us.map fun v => v ^ n).sum) * Polynomial.X ^ n) =
        lin * P₀ * ∑ n ∈ Finset.Icc 1 N,
          Polynomial.C (u ^ n + (us.map fun v => v ^ n).sum) * Polynomial.X ^ n := by
      simp_rw [map_add, add_mul, Finset.sum_add_distrib]
      ring
    rw [hring]
    exact polyEqMod_refl N _

private lemma polyEqMod_neg_X_deriv_prod_pow (N : ℕ) (D : List ℕ) (hD : ∀ d ∈ D, 1 ≤ d) :
    polyEqMod N
      (-(Polynomial.X * Polynomial.derivative
        ((D.map fun d => (1 : Polynomial ℂ) - Polynomial.X ^ d).prod)))
      (((D.map fun d => (1 : Polynomial ℂ) - Polynomial.X ^ d).prod) *
        ∑ n ∈ Finset.Icc 1 N,
          Polynomial.C ((D.map fun d => if d ∣ n then (d : ℂ) else 0).sum) *
            Polynomial.X ^ n) := by
  induction D with
  | nil =>
    intro m _; simp
  | cons d ds ih =>
    have hd1 : 1 ≤ d := hD d List.mem_cons_self
    have hds : ∀ d' ∈ ds, 1 ≤ d' := fun d' hd' => hD d' (List.mem_cons_of_mem d hd')
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    set fac : Polynomial ℂ := 1 - Polynomial.X ^ d
    set U₀ : Polynomial ℂ := (ds.map fun e => (1 : Polynomial ℂ) - Polynomial.X ^ e).prod
    have hderiv_fac : -(Polynomial.X * Polynomial.derivative fac) =
        Polynomial.C (d : ℂ) * Polynomial.X ^ d := by
      dsimp [fac]
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub,
        Polynomial.derivative_X_pow]
      have hd_sub : Polynomial.X * (Polynomial.C (d : ℂ) * Polynomial.X ^ (d - 1)) =
          Polynomial.C (d : ℂ) * Polynomial.X ^ d := by
        calc Polynomial.X * (Polynomial.C (d : ℂ) * Polynomial.X ^ (d - 1))
            = Polynomial.C (d : ℂ) * (Polynomial.X ^ (d - 1) * Polynomial.X) := by ring
          _ = Polynomial.C (d : ℂ) * Polynomial.X ^ (d - 1 + 1) := by rw [← pow_succ]
          _ = Polynomial.C (d : ℂ) * Polynomial.X ^ d := by rw [Nat.sub_add_cancel hd1]
      rw [mul_neg, neg_neg]
      exact hd_sub
    have hprod_deriv : -(Polynomial.X * Polynomial.derivative (fac * U₀)) =
        (Polynomial.C (d : ℂ) * Polynomial.X ^ d) * U₀ +
          fac * (-(Polynomial.X * Polynomial.derivative U₀)) := by
      calc -(Polynomial.X * Polynomial.derivative (fac * U₀))
          = (-(Polynomial.X * Polynomial.derivative fac)) * U₀ +
              fac * (-(Polynomial.X * Polynomial.derivative U₀)) := by
            rw [Polynomial.derivative_mul]; ring
        _ = (Polynomial.C (d : ℂ) * Polynomial.X ^ d) * U₀ +
              fac * (-(Polynomial.X * Polynomial.derivative U₀)) := by rw [hderiv_fac]
    rw [hprod_deriv]
    set G_d : Polynomial ℂ :=
      ∑ n ∈ Finset.Icc 1 N, Polynomial.C (if d ∣ n then (d : ℂ) else 0) * Polynomial.X ^ n
    have hgeom : polyEqMod N (Polynomial.C (d : ℂ) * Polynomial.X ^ d) (fac * G_d) := by
      intro m hm
      have hc_G : ∀ k : ℕ, G_d.coeff k = if (1 ≤ k ∧ k ≤ N) ∧ d ∣ k then (d : ℂ) else 0 := by
        intro k
        dsimp [G_d]
        rw [Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        by_cases hk : k ∈ Finset.Icc 1 N
        · rw [Finset.sum_eq_single k
            (fun b _ hb => by simp [hb.symm]) (fun hnot => absurd hk hnot)]
          rw [Finset.mem_Icc] at hk
          by_cases hdvd : d ∣ k <;> simp [hk, hdvd]
        · rw [Finset.sum_eq_zero fun b hb => by
            have hne : ¬ (k = b) := fun hEq => hk (hEq ▸ hb)
            simp [hne]]
          rw [Finset.mem_Icc] at hk
          simp [hk]
      dsimp [fac]
      rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hshift : (Polynomial.X ^ d * G_d).coeff m = if d ≤ m then G_d.coeff (m - d) else 0 := by
        rw [Polynomial.coeff_X_pow_mul']
      rw [hshift]
      rcases lt_trichotomy m d with hlt | heq | hgt
      · have hnot_le : ¬ (d ≤ m) := not_le.mpr hlt
        have hnot_eq : ¬ (m = d) := hlt.ne
        have hnot_dvd : ¬ ((1 ≤ m ∧ m ≤ N) ∧ d ∣ m) := by
          rintro ⟨⟨hm1, _⟩, hdvd⟩
          exact hnot_le (Nat.le_of_dvd (by omega) hdvd)
        rw [hc_G m]
        simp [hnot_le, hnot_eq, hnot_dvd]
      · subst heq
        have hm_cond : (1 ≤ m ∧ m ≤ N) ∧ m ∣ m := ⟨⟨hd1, hm⟩, dvd_refl m⟩
        rw [hc_G m, Nat.sub_self, hc_G 0]
        simp [hm_cond]
      · have hle : d ≤ m := hgt.le
        have hne : ¬ (m = d) := hgt.ne'
        rw [hc_G m]
        simp only [hle, ↓reduceIte, hne, mul_zero, hc_G (m - d)]
        have h1 : 1 ≤ m ∧ m ≤ N := ⟨by omega, hm⟩
        have h2 : 1 ≤ m - d ∧ m - d ≤ N := ⟨by omega, by omega⟩
        simp only [h1, h2, true_and]
        have hdvd_iff : d ∣ m ↔ d ∣ (m - d) :=
          ⟨fun h => Nat.dvd_sub h (dvd_refl d), fun h => by
            have := dvd_add h (dvd_refl d)
            rwa [Nat.sub_add_cancel hle] at this⟩
        by_cases hdvd : d ∣ m
        · simp [hdvd, hdvd_iff.mp hdvd]
        · have hnd : ¬ (d ∣ (m - d)) := fun h => hdvd (hdvd_iff.mpr h)
          simp [hdvd, hnd]
    have h1 := polyEqMod_mul hgeom (polyEqMod_refl N U₀)
    have h2 := polyEqMod_mul (polyEqMod_refl N fac) (ih hds)
    refine polyEqMod_trans (polyEqMod_add h1 h2) ?_
    have hring : fac * G_d * U₀ +
        fac * (U₀ * ∑ n ∈ Finset.Icc 1 N,
          Polynomial.C ((ds.map fun e => if e ∣ n then (e : ℂ) else 0).sum) * Polynomial.X ^ n) =
        fac * U₀ * ∑ n ∈ Finset.Icc 1 N,
          Polynomial.C ((if d ∣ n then (d : ℂ) else 0) +
            (ds.map fun e => if e ∣ n then (e : ℂ) else 0).sum) * Polynomial.X ^ n := by
      dsimp [G_d]
      simp_rw [map_add, add_mul, Finset.sum_add_distrib]
      ring
    rw [hring]
    exact polyEqMod_refl N _

/-- **Master Unit-Circle Obstruction Inequality (`∀ k ≥ 3`)**:
If `hankelModeSeries k 0` has no zero in `{0 < ‖X‖ < 1}`, then every Newton logarithmic coefficient
`c_N(R_{k, 0})` (`N ≥ 1`) satisfies `c_N(R_{k, 0}) ≤ 2 * univDenomDeg k - (k + 1)`. -/
theorem abs_newtonLogCoeff_le_of_no_unitDisk_zero {k : ℕ} (hk : 3 ≤ k)
    (hno_zero : ∀ X : ℂ, 0 < ‖X‖ → ‖X‖ < 1 → hankelModeSeries k 0 X ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) :
    newtonLogCoeff (fun n => clebschGordanMultiplicity k n 0) N ≤
      2 * (univDenomDeg k : ℤ) - ((k : ℤ) + 1) := by
  have hk1 : 1 ≤ k := by omega
  set P : Polynomial ℂ := toPoly (modeNumList k 0)
  have hP0 : P.eval 0 = 1 := by
    rw [eval_toPoly, evalList_modeNumList_zero hk1 0]; simp
  have hroots : ∀ z : ℂ, P.eval z = 0 → ‖z‖ = 1 := by
    intro z hz
    rw [eval_toPoly] at hz
    have hz0 : z ≠ 0 := by
      intro h; subst h
      have := hP0; rw [eval_toPoly] at this; rw [hz] at this; norm_num at this
    rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
    · have hcl := evalList_univDenomList_mul_hankelModeSeries hk1 0 hlt
      rw [hz] at hcl
      rcases mul_eq_zero.mp hcl with hu0 | hr0
      · exact absurd hu0 (evalList_univDenomList_ne_zero k hlt)
      · exact absurd hr0 (hno_zero z (norm_pos_iff.mpr hz0) hlt)
    · exact heq
    · let w : ℂ := z⁻¹
      have hw0 : w ≠ 0 := inv_ne_zero hz0
      have hw1 : ‖w‖ < 1 := by
        rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
      have hrec := evalList_modeNumList_zero_inv hk hw0 hw1
      rw [inv_inv] at hrec
      rw [hz] at hrec
      have hsign_ne : (-1 : ℂ) ^ ((univDenomExponents k).length + k) ≠ 0 :=
        pow_ne_zero _ (by norm_num)
      have hpow_ne : (w ^ (univDenomDeg k - (k + 1)))⁻¹ ≠ 0 :=
        inv_ne_zero (pow_ne_zero _ hw0)
      have hw_eval : evalList (modeNumList k 0) w = 0 := by
        rcases mul_eq_zero.mp hrec.symm with h12 | hw_z
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · exact absurd h1 hsign_ne
          · exact absurd h2 hpow_ne
        · exact hw_z
      have hcl := evalList_univDenomList_mul_hankelModeSeries hk1 0 hw1
      rw [hw_eval] at hcl
      rcases mul_eq_zero.mp hcl with hu0 | hr0
      · exact absurd hu0 (evalList_univDenomList_ne_zero k hw1)
      · exact absurd hr0 (hno_zero w (norm_pos_iff.mpr hw0) hw1)
  obtain ⟨L, hL_unit, hP_prod⟩ :=
    exists_unit_list_prod_of_eval_zero_one P.natDegree P le_rfl hP0 hroots
  set M : ℕ := univDenomDeg k - (k + 1)
  have hdeg_ge : k + 1 ≤ univDenomDeg k := by
    unfold univDenomDeg univDenomExponents
    rw [List.sum_append]
    have he : 1 ≤ parityStep k := by unfold parityStep; split <;> omega
    have h1 : k + 1 ≤ ((List.range k).map fun j => parityStep k * (j + 1)).sum := by
      have hsum : ∀ K : ℕ, K * (K + 1) / 2 ≤
          ((List.range K).map fun j => parityStep k * (j + 1)).sum := by
        intro K
        induction K with
        | zero => simp
        | succ K ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton]
          have hstep : (K + 1) * (K + 2) / 2 ≤ K * (K + 1) / 2 + (K + 1) := by
            have : (K + 1) * (K + 2) = K * (K + 1) + 2 * (K + 1) := by ring
            omega
          exact hstep.trans (Nat.add_le_add ih (by simpa using Nat.mul_le_mul_right (K + 1) he))
      refine (?_ : k + 1 ≤ k * (k + 1) / 2).trans (hsum k)
      have : 2 * (k + 1) ≤ k * (k + 1) := Nat.mul_le_mul_right (k + 1) (by omega)
      omega
    exact h1.trans (Nat.le_add_right _ _)
  have hL_len : L.length ≤ M := by
    let R : ℝ := (2 : ℝ) ^ (M + 2)
    have hR4 : (4 : ℝ) ≤ R := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (M + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hR_pos : 0 < R := by linarith
    let w : ℂ := ((R : ℂ))⁻¹
    have hw0 : w ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne')
    have hw_norm : ‖w‖ = R⁻¹ := by
      simp [w, Complex.norm_real, abs_of_pos hR_pos]
    have hw1 : ‖w‖ < 1 := by
      rw [hw_norm]; exact inv_lt_one_of_one_lt₀ (by linarith)
    have heval_prod : ∀ (S : List ℂ) (z : ℂ),
        ((S.map fun u => (1 : Polynomial ℂ) - Polynomial.C u * Polynomial.X).prod).eval z =
          (S.map fun u => (1 : ℂ) - u * z).prod := by
      intro S z
      induction S with
      | nil => simp
      | cons u us ih => simp [ih]
    have hlb : (R - 1) ^ L.length ≤ ‖P.eval (R : ℂ)‖ := by
      rw [hP_prod, heval_prod]
      clear * - hL_unit hR4
      induction L with
      | nil => simp
      | cons u us ih =>
        have hu1 : ‖u‖ = 1 := hL_unit u List.mem_cons_self
        have hus : ∀ v ∈ us, ‖v‖ = 1 := fun v hv => hL_unit v (List.mem_cons_of_mem u hv)
        simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
        have h1 : R - 1 ≤ ‖(1 : ℂ) - u * (R : ℂ)‖ := by
          have htri := norm_sub_norm_le (u * (R : ℂ)) (1 : ℂ)
          rw [norm_sub_rev, norm_mul, hu1, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ R), norm_one] at htri
          exact htri
        exact mul_le_mul h1 (ih hus) (pow_nonneg (by linarith) _) (norm_nonneg _)
    have hub : ‖P.eval w‖ ≤ (3 / 2 : ℝ) ^ L.length := by
      rw [hP_prod, heval_prod]
      clear * - hL_unit hR4 hw_norm
      induction L with
      | nil => simp
      | cons u us ih =>
        have hu1 : ‖u‖ = 1 := hL_unit u List.mem_cons_self
        have hus : ∀ v ∈ us, ‖v‖ = 1 := fun v hv => hL_unit v (List.mem_cons_of_mem u hv)
        simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
        have h1 : ‖(1 : ℂ) - u * w‖ ≤ 3 / 2 := by
          calc ‖(1 : ℂ) - u * w‖ ≤ ‖(1 : ℂ)‖ + ‖u * w‖ := norm_sub_le _ _
            _ = 1 + R⁻¹ := by rw [norm_one, norm_mul, hu1, one_mul, hw_norm]
            _ ≤ 3 / 2 := by
                have : R⁻¹ ≤ (1 / 4 : ℝ) := by
                  rw [one_div]; exact inv_anti₀ (by norm_num) hR4
                linarith
        exact mul_le_mul h1 (ih hus) (norm_nonneg _) (by norm_num)
    have hrec := evalList_modeNumList_zero_inv hk hw0 hw1
    have hPR : P.eval (R : ℂ) =
        (-1 : ℂ) ^ ((univDenomExponents k).length + k) * (w ^ M)⁻¹ * P.eval w := by
      rw [eval_toPoly, eval_toPoly]
      simpa [w, M] using hrec
    have hnorm_PR : ‖P.eval (R : ℂ)‖ = R ^ M * ‖P.eval w‖ := by
      rw [hPR, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_inv, norm_pow, hw_norm, inv_pow, inv_inv]
    have hR_step : (2 : ℝ) ^ (M + 1) * (3 / 2 : ℝ) ≤ R - 1 := by
      have h2 : (2 : ℝ) ^ (M + 1) = R / 2 := by
        dsimp [R]; rw [pow_succ]; ring
      rw [h2]; linarith
    have hineq : ((2 : ℝ) ^ (M + 1)) ^ L.length * (3 / 2 : ℝ) ^ L.length ≤
        R ^ M * (3 / 2 : ℝ) ^ L.length := by
      calc ((2 : ℝ) ^ (M + 1)) ^ L.length * (3 / 2 : ℝ) ^ L.length
          = ((2 : ℝ) ^ (M + 1) * (3 / 2 : ℝ)) ^ L.length := (mul_pow _ _ _).symm
        _ ≤ (R - 1) ^ L.length :=
            pow_le_pow_left₀ (by positivity) hR_step L.length
        _ ≤ ‖P.eval (R : ℂ)‖ := hlb
        _ = R ^ M * ‖P.eval w‖ := hnorm_PR
        _ ≤ R ^ M * (3 / 2 : ℝ) ^ L.length :=
            mul_le_mul_of_nonneg_left hub (by positivity)
    have hcancel : ((2 : ℝ) ^ (M + 1)) ^ L.length ≤ R ^ M :=
      le_of_mul_le_mul_right hineq (by positivity : (0 : ℝ) < (3 / 2 : ℝ) ^ L.length)
    dsimp [R] at hcancel
    rw [← pow_mul, ← pow_mul] at hcancel
    have hexp_le : (M + 1) * L.length ≤ (M + 2) * M :=
      (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hcancel
    nlinarith
  set r_seq : ℕ → ℤ := fun n => clebschGordanMultiplicity k n 0
  set R_N : Polynomial ℂ :=
    ∑ m ∈ Finset.range (N + 1), Polynomial.C (r_seq m : ℂ) * Polynomial.X ^ m
  set U : Polynomial ℂ :=
    ((univDenomExponents k).map fun d => (1 : Polynomial ℂ) - Polynomial.X ^ d).prod
  have hU_eval : ∀ z : ℂ, U.eval z = evalList (univDenomList k) z := by
    intro z
    rw [evalList_univDenomList]
    dsimp [U]
    induction (univDenomExponents k) with
    | nil => simp
    | cons d ds ih => simp [ih]
  have hU0 : U.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hU_eval 0, evalList_univDenomList_zero]
  have hmod_PUR : polyEqMod N P (U * R_N) := by
    set Q : Polynomial ℂ := P - U * R_N
    have hU_bdd : ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖U.eval z‖ ≤ B₁ := by
      refine ⟨∏ _d ∈ Finset.range (univDenomExponents k).length, (2 : ℝ), by positivity,
        fun z hz => ?_⟩
      rw [hU_eval, evalList_univDenomList]
      clear * - hz
      induction (univDenomExponents k) with
      | nil => simp
      | cons d ds ih =>
        simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons,
          Finset.prod_range_succ, mul_comm _ (2 : ℝ)]
        refine mul_le_mul ?_ ih (norm_nonneg _) (by norm_num)
        calc ‖(1 : ℂ) - z ^ d‖ ≤ 1 + ‖z‖ ^ d := by
              simpa using norm_sub_le (1 : ℂ) (z ^ d)
          _ ≤ 1 + 1 := add_le_add_right (pow_le_one₀ (norm_nonneg z) (by linarith)) 1
          _ = 2 := by norm_num
    obtain ⟨B₁, hB₁0, hB₁⟩ := hU_bdd
    have hs_half : Summable (fun m : ℕ => ‖(r_seq m : ℂ)‖ * (1 / 2 : ℝ) ^ m) := by
      have hs := summable_hankelModeSeries k 0 (X := (1 / 2 : ℂ)) (by norm_num)
      refine hs.norm.congr fun m => ?_
      dsimp [r_seq]; rw [norm_mul, norm_pow]; norm_num
    have hs_shift : Summable (fun j : ℕ =>
        ‖(r_seq (j + (N + 1)) : ℂ)‖ * (1 / 2 : ℝ) ^ j) := by
      have h1 := ((summable_nat_add_iff (N + 1)).mpr hs_half).mul_left ((2 : ℝ) ^ (N + 1))
      refine h1.congr fun j => ?_
      have hj : j + (N + 1) = (N + 1) + j := by omega
      rw [hj, pow_add (1 / 2 : ℝ) (N + 1) j]
      have hc : (2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (N + 1) = 1 := by
        rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ (N + 1) * (‖(r_seq (N + 1 + j) : ℂ)‖ *
              ((1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ j))
          = ((2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (N + 1)) *
              (‖(r_seq (N + 1 + j) : ℂ)‖ * (1 / 2 : ℝ) ^ j) := by ring
        _ = ‖(r_seq (N + 1 + j) : ℂ)‖ * (1 / 2 : ℝ) ^ j := by rw [hc, one_mul]
    set B₂ : ℝ := ∑' j : ℕ, ‖(r_seq (j + (N + 1)) : ℂ)‖ * (1 / 2 : ℝ) ^ j
    have hB₂0 : 0 ≤ B₂ := tsum_nonneg fun _ => by positivity
    have hQ_bound : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖Q.eval z‖ ≤ (B₁ * B₂) * ‖z‖ ^ (N + 1) := by
      intro z hz
      have hz1 : ‖z‖ < 1 := by linarith
      have hcl := evalList_univDenomList_mul_hankelModeSeries hk1 0 hz1
      have hRN_eval : R_N.eval z = ∑ m ∈ Finset.range (N + 1), (r_seq m : ℂ) * z ^ m := by
        dsimp [R_N]; simp [Polynomial.eval_finsetSum]
      have hQ_eq : Q.eval z =
          U.eval z * (z ^ (N + 1) * ∑' j : ℕ, (r_seq (j + (N + 1)) : ℂ) * z ^ j) := by
        dsimp [Q]
        rw [Polynomial.eval_sub, Polynomial.eval_mul, eval_toPoly, hU_eval, ← hcl, hRN_eval]
        have hs_z := summable_hankelModeSeries k 0 hz1
        have hsp := hs_z.sum_add_tsum_nat_add (N + 1)
        unfold hankelModeSeries
        rw [← hsp]
        have htail : (∑' j : ℕ, (r_seq (j + (N + 1)) : ℂ) * z ^ (j + (N + 1))) =
            z ^ (N + 1) * ∑' j : ℕ, (r_seq (j + (N + 1)) : ℂ) * z ^ j := by
          rw [← tsum_mul_left]
          congr 1; ext j
          have hj : j + (N + 1) = (N + 1) + j := by omega
          rw [hj, pow_add]; ring
        dsimp [r_seq] at htail ⊢
        rw [htail]; ring
      rw [hQ_eq, norm_mul, norm_mul, norm_pow]
      have htail_le : ‖∑' j : ℕ, (r_seq (j + (N + 1)) : ℂ) * z ^ j‖ ≤ B₂ := by
        have hle_j : ∀ j : ℕ,
            ‖(r_seq (j + (N + 1)) : ℂ) * z ^ j‖ ≤
              ‖(r_seq (j + (N + 1)) : ℂ)‖ * (1 / 2 : ℝ) ^ j := fun j => by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz j) (norm_nonneg _)
        have hs_z : Summable (fun j : ℕ => ‖(r_seq (j + (N + 1)) : ℂ) * z ^ j‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_j hs_shift
        exact (norm_tsum_le_tsum_norm hs_z).trans (hs_z.tsum_le_tsum hle_j hs_shift)
      calc ‖U.eval z‖ * (‖z‖ ^ (N + 1) * ‖∑' j : ℕ, (r_seq (j + (N + 1)) : ℂ) * z ^ j‖)
          ≤ B₁ * (‖z‖ ^ (N + 1) * B₂) :=
            mul_le_mul (hB₁ z hz)
              (mul_le_mul_of_nonneg_left htail_le (by positivity))
              (by positivity) hB₁0
        _ = (B₁ * B₂) * ‖z‖ ^ (N + 1) := by ring
    have hQ_tsum : ∀ z : ℂ, Q.eval z = ∑' m : ℕ, Q.coeff m * z ^ m := by
      intro z
      rw [Polynomial.eval_eq_sum_range,
        tsum_eq_sum (s := Finset.range (Q.natDegree + 1))]
      intro m hm
      rw [Finset.mem_range, not_lt] at hm
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm, zero_mul]
    have hcoeff_zero := coeff_eq_zero_of_tsum_bound
      (a := fun m => Q.coeff m)
      (fun z _ => summable_of_ne_finset_zero (s := Finset.range (Q.natDegree + 1)) fun m hm => by
        rw [Finset.mem_range, not_lt] at hm
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm, zero_mul])
      (C := B₁ * B₂) (N := N)
      (fun z hz => by rw [← hQ_tsum z]; exact hQ_bound z hz)
    intro m hm
    have := hcoeff_zero m hm
    dsimp [Q] at this
    rw [Polynomial.coeff_sub] at this
    exact sub_eq_zero.mp this
  let γ : ℕ → ℂ := fun n =>
    ((univDenomExponents k).map fun d => if d ∣ n then (d : ℂ) else 0).sum -
      (L.map fun u => u ^ n).sum
  set Γ_N : Polynomial ℂ :=
    ∑ n ∈ Finset.Icc 1 N, Polynomial.C (γ n) * Polynomial.X ^ n
  have hderiv_rel : polyEqMod N (Polynomial.X * Polynomial.derivative R_N) (R_N * Γ_N) := by
    have hP_d : polyEqMod N (-(Polynomial.X * Polynomial.derivative P))
        (P * ∑ n ∈ Finset.Icc 1 N, Polynomial.C ((L.map fun u => u ^ n).sum) * Polynomial.X ^ n) := by
      rw [hP_prod]; exact polyEqMod_neg_X_deriv_prod_unit N L
    have hU_d : polyEqMod N (-(Polynomial.X * Polynomial.derivative U))
        (U * ∑ n ∈ Finset.Icc 1 N,
          Polynomial.C (((univDenomExponents k).map fun d => if d ∣ n then (d : ℂ) else 0).sum) *
            Polynomial.X ^ n) :=
      polyEqMod_neg_X_deriv_prod_pow N (univDenomExponents k)
        (fun _ hd => mem_univDenomExponents_pos hd)
    have hPUR_d : polyEqMod N (-(Polynomial.X * Polynomial.derivative (U * R_N)))
        (-(Polynomial.X * Polynomial.derivative P)) := by
      intro m hm
      rw [Polynomial.coeff_neg, Polynomial.coeff_neg,
        (polyEqMod_X_mul_derivative (polyEqMod_symm hmod_PUR)) m hm]
    have hsplit_UR : -(Polynomial.X * Polynomial.derivative (U * R_N)) =
        (-(Polynomial.X * Polynomial.derivative U)) * R_N -
          U * (Polynomial.X * Polynomial.derivative R_N) := by
      rw [Polynomial.derivative_mul]; ring
    rw [hsplit_UR] at hPUR_d
    have hP_sub := polyEqMod_trans hP_d
      (polyEqMod_mul hmod_PUR (polyEqMod_refl N _))
    have hU_mul := polyEqMod_mul hU_d (polyEqMod_refl N R_N)
    have hcomb : polyEqMod N (U * (Polynomial.X * Polynomial.derivative R_N)) (U * (R_N * Γ_N)) := by
      intro m hm
      have e1 := (polyEqMod_trans hPUR_d hP_sub) m hm
      have e2 := hU_mul m hm
      have hdiff_poly :
          U * (R_N * ∑ n ∈ Finset.Icc 1 N,
              Polynomial.C (((univDenomExponents k).map fun d => if d ∣ n then (d : ℂ) else 0).sum) *
                Polynomial.X ^ n) -
            (U * R_N) * ∑ n ∈ Finset.Icc 1 N,
              Polynomial.C ((L.map fun u => u ^ n).sum) * Polynomial.X ^ n =
          U * (R_N * Γ_N) := by
        dsimp [Γ_N, γ]
        simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib]
        ring
      rw [← hdiff_poly, Polynomial.coeff_sub]
      rw [Polynomial.coeff_sub] at e1
      have e2' : (U * (R_N * ∑ n ∈ Finset.Icc 1 N,
          Polynomial.C (((univDenomExponents k).map fun d => if d ∣ n then (d : ℂ) else 0).sum) *
            Polynomial.X ^ n)).coeff m =
          ((-(Polynomial.X * Polynomial.derivative U)) * R_N).coeff m := by
        have hcomm : U * (R_N * ∑ n ∈ Finset.Icc 1 N,
            Polynomial.C (((univDenomExponents k).map fun d => if d ∣ n then (d : ℂ) else 0).sum) *
              Polynomial.X ^ n) =
          (U * ∑ n ∈ Finset.Icc 1 N,
            Polynomial.C (((univDenomExponents k).map fun d => if d ∣ n then (d : ℂ) else 0).sum) *
              Polynomial.X ^ n) * R_N := by ring
        rw [hcomm]; exact e2.symm
      rw [e2']
      linear_combination -e1
    exact polyEqMod_cancel_left hU0 hcomb
  have hr0 : r_seq 0 = 1 := by
    dsimp [r_seq]; rw [clebschGordanMultiplicity_zero_deg]; simp
  have hγ_eq : ∀ m : ℕ, 1 ≤ m → m ≤ N → γ m = (newtonLogCoeff r_seq m : ℂ) := by
    intro m hm1 hmN
    induction m using Nat.strong_induction_on with
    | h m ih =>
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hcm := hderiv_rel (m' + 1) hmN
      have hLHS : (Polynomial.X * Polynomial.derivative R_N).coeff (m' + 1) =
          ((m' + 1 : ℕ) : ℂ) * (r_seq (m' + 1) : ℂ) := by
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
        have hRN_c : R_N.coeff (m' + 1) = (r_seq (m' + 1) : ℂ) := by
          dsimp [R_N]
          rw [Polynomial.finsetSum_coeff]
          simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
          have hmem : m' + 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single (m' + 1)
            (fun b _ hb => by simp [hb.symm]) (fun hn => absurd hmem hn)]
          simp
        rw [hRN_c]; push_cast; ring
      have hc_RN : ∀ j ≤ N, R_N.coeff j = (r_seq j : ℂ) := by
        intro j hj
        dsimp [R_N]
        rw [Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        have hmem : j ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single j
          (fun b _ hb => by simp [hb.symm]) (fun hn => absurd hmem hn)]
        simp
      have hc_ΓN : ∀ j ≤ N, Γ_N.coeff j = if 1 ≤ j then γ j else 0 := by
        intro j hj
        dsimp [Γ_N]
        rw [Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        by_cases hj1 : 1 ≤ j
        · have hmem : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hj1, hj⟩
          rw [Finset.sum_eq_single j
            (fun b _ hb => by simp [hb.symm]) (fun hn => absurd hmem hn)]
          simp [hj1]
        · rw [Finset.sum_eq_zero fun b hb => by
            have hne : ¬ (j = b) := fun hEq => hj1 (hEq ▸ (Finset.mem_Icc.mp hb).1)
            simp [hne]]
          simp [hj1]
      have hRHS : (R_N * Γ_N).coeff (m' + 1) =
          γ (m' + 1) + ∑ j ∈ Finset.range m',
            (newtonLogCoeff r_seq (j + 1) : ℂ) * (r_seq (m' - j) : ℂ) := by
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        rw [Finset.sum_range_succ']
        rw [Nat.sub_zero, hc_RN 0 (by omega), hc_ΓN (m' + 1) hmN]
        have hm1_pos : 1 ≤ m' + 1 := Nat.succ_pos m'
        have h0_not : ¬ (1 ≤ 0) := by omega
        simp only [hm1_pos, ↓reduceIte, hr0, Int.cast_one, one_mul]
        rw [Finset.sum_range_succ, Nat.sub_self, hc_ΓN 0 (by omega)]
        simp only [h0_not, ↓reduceIte, mul_zero, add_zero]
        rw [add_comm]
        congr 1
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hidx : m' - 1 - j + 1 = m' - j := by omega
        have hsub_idx : m' + 1 - (m' - j) = j + 1 := by omega
        have hj1_pos : 1 ≤ j + 1 := Nat.succ_pos j
        rw [hidx, hc_RN (m' - j) (by omega), hsub_idx, hc_ΓN (j + 1) (by omega)]
        simp only [hj1_pos, ↓reduceIte]
        rw [ih (j + 1) (by omega) (Nat.succ_pos j) (by omega), mul_comm]
      rw [hLHS, hRHS] at hcm
      rw [newtonLogCoeff_succ]
      push_cast at hcm ⊢
      linear_combination -hcm
  have hγN := hγ_eq N hN le_rfl
  have hnorm_D : ‖((univDenomExponents k).map fun d => if d ∣ N then (d : ℂ) else 0).sum‖ ≤
      (univDenomDeg k : ℝ) := by
    unfold univDenomDeg
    clear * -
    induction (univDenomExponents k) with
    | nil => simp
    | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ih)
      split_ifs <;> simp
  have hnorm_L : ‖(L.map fun u => u ^ N).sum‖ ≤ (L.length : ℝ) := by
    clear * - hL_unit
    induction L with
    | nil => simp
    | cons u us ih =>
      have hu1 : ‖u‖ = 1 := hL_unit u List.mem_cons_self
      have hus : ∀ v ∈ us, ‖v‖ = 1 := fun v hv => hL_unit v (List.mem_cons_of_mem u hv)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow, hu1, one_pow]
      linarith [ih hus]
  have hnorm_γ : ‖γ N‖ ≤ 2 * (univDenomDeg k : ℝ) - ((k : ℝ) + 1) := by
    dsimp [γ]
    have hL_real : (L.length : ℝ) ≤ (univDenomDeg k : ℝ) - ((k : ℝ) + 1) := by
      have : (L.length : ℝ) ≤ (M : ℝ) := by exact_mod_cast hL_len
      have hM_real : (M : ℝ) = (univDenomDeg k : ℝ) - ((k : ℝ) + 1) := by
        dsimp [M]; rw [Nat.cast_sub hdeg_ge]; push_cast; ring
      linarith
    calc ‖((univDenomExponents k).map fun d => if d ∣ N then (d : ℂ) else 0).sum -
            (L.map fun u => u ^ N).sum‖
        ≤ ‖((univDenomExponents k).map fun d => if d ∣ N then (d : ℂ) else 0).sum‖ +
            ‖(L.map fun u => u ^ N).sum‖ := norm_sub_le _ _
      _ ≤ (univDenomDeg k : ℝ) + (L.length : ℝ) := add_le_add hnorm_D hnorm_L
      _ ≤ 2 * (univDenomDeg k : ℝ) - ((k : ℝ) + 1) := by linarith
  rw [hγN, Complex.norm_intCast] at hnorm_γ
  have hreal_le : (newtonLogCoeff r_seq N : ℝ) ≤ 2 * (univDenomDeg k : ℝ) - ((k : ℝ) + 1) :=
    (le_abs_self _).trans hnorm_γ
  exact_mod_cast hreal_le

/-! ## Section 3: Certified Finite Range (`7 ≤ k ≤ 119`) and Analytic Simplex Bound (`k ≥ 120`) -/

private lemma coeffList_take : ∀ (p : List ℤ) (M n : ℕ),
    n < M → coeffList (p.take M) n = coeffList p n
  | [], _, _, _ => by simp [coeffList]
  | _ :: _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: cs, M + 1, n + 1, h => coeffList_take cs M n (Nat.lt_of_succ_lt_succ h)

private lemma coeffList_pad_take (p : List ℤ) (N n : ℕ) (hn : n ≤ N) :
    coeffList (((p.take (N + 1)) ++ List.replicate (N + 1) 0).take (N + 1)) n =
      coeffList p n := by
  rw [coeffList_take _ (N + 1) n (Nat.lt_succ_of_le hn)]
  suffices hpad : ∀ (q : List ℤ) (K idx : ℕ), coeffList (q ++ List.replicate K 0) idx = coeffList q idx by
    rw [hpad, coeffList_take _ (N + 1) n (Nat.lt_succ_of_le hn)]
  intro q K idx
  induction q generalizing idx with
  | nil =>
    have hrep : ∀ (M i : ℕ), coeffList (List.replicate M 0) i = 0 := by
      intro M
      induction M with
      | zero => intro i; rfl
      | succ M ih =>
        intro i; cases i with
        | zero => rfl
        | succ i => exact ih i
    simp [hrep, coeffList]
  | cons c cs ih =>
    cases idx with
    | zero => rfl
    | succ idx => exact ih idx

/-- Certified power-series extraction: if `(∏_{d ∈ exps} (1 - X^d)) * R_{k, 0}(X) = num(X)` on
`‖X‖ < 1` and `(mulOneSubPowList exps R_list).take (N + 1)` matches `num` through degree `N`,
then `clebschGordanMultiplicity k n 0 = coeffList R_list n` for all `n ≤ N`. -/
private lemma clebschGordan_eq_coeffList_of_cert {k N : ℕ} (num R_list : List ℤ)
    (exps : List ℕ) (hexps : ∀ d ∈ exps, 1 ≤ d)
    (hclear : ∀ X : ℂ, ‖X‖ < 1 →
      (exps.map fun d => (1 : ℂ) - X ^ d).prod * hankelModeSeries k 0 X = evalList num X)
    (hcert : (mulOneSubPowList exps R_list).take (N + 1) =
      ((num.take (N + 1)) ++ List.replicate (N + 1) 0).take (N + 1)) :
    ∀ n ≤ N, clebschGordanMultiplicity k n 0 = coeffList R_list n := by
  set Prod_poly : List ℤ := mulOneSubPowList exps R_list
  have hProd_coeff : ∀ n ≤ N, coeffList Prod_poly n = coeffList num n := by
    intro n hn
    rw [← coeffList_take Prod_poly (N + 1) n (Nat.lt_succ_of_le hn), hcert,
      coeffList_pad_take num N n hn]
  have hdiff_poly_bound : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ X : ℂ, ‖X‖ ≤ 1 / 2 →
      ‖evalList num X - evalList Prod_poly X‖ ≤ C₁ * ‖X‖ ^ (N + 1) := by
    set D_poly : List ℤ := subList num Prod_poly
    have hcoeff_D : ∀ (a b : List ℤ) (idx : ℕ),
        coeffList (subList a b) idx = coeffList a idx - coeffList b idx := by
      have hadd : ∀ (a b : List ℤ) (idx : ℕ),
          coeffList (addList a b) idx = coeffList a idx + coeffList b idx := by
        intro a
        induction a with
        | nil => intro b idx; simp [addList, coeffList]
        | cons x xs ih =>
          intro b idx
          cases b with
          | nil => simp [addList, coeffList]
          | cons y ys =>
            cases idx with
            | zero => simp [addList, coeffList]
            | succ idx => exact ih ys idx
      have hneg : ∀ (b : List ℤ) (idx : ℕ), coeffList (negList b) idx = -coeffList b idx := by
        intro b
        induction b with
        | nil => intro idx; simp [negList, coeffList]
        | cons y ys ih =>
          intro idx
          cases idx with
          | zero => simp [negList, coeffList]
          | succ idx => exact ih idx
      intro a b idx
      rw [subList, hadd, hneg, sub_eq_add_neg]
    have hD_zero : ∀ n ≤ N, coeffList D_poly n = 0 := by
      intro n hn
      dsimp [D_poly]; rw [hcoeff_D, hProd_coeff n hn, sub_self]
    refine ⟨∑ m ∈ Finset.range D_poly.length, |(coeffList D_poly m : ℝ)|,
      Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun X hX => ?_⟩
    rw [← evalList_subList, evalList_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => ?_
    rcases le_or_gt m N with hle | hgt
    · rw [hD_zero m hle]; simp
    · rw [norm_mul, norm_pow, Complex.norm_intCast]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hsub : ‖X‖ ^ m = ‖X‖ ^ (N + 1) * ‖X‖ ^ (m - (N + 1)) := by
        rw [← pow_add]; congr 1; omega
      rw [hsub]
      calc ‖X‖ ^ (N + 1) * ‖X‖ ^ (m - (N + 1))
          ≤ ‖X‖ ^ (N + 1) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg X) (by linarith)) (by positivity)
        _ = ‖X‖ ^ (N + 1) := mul_one _
  obtain ⟨C₁, hC₁0, hC₁⟩ := hdiff_poly_bound
  have hden_lb : ∀ X : ℂ, ‖X‖ ≤ 1 / 2 →
      ((1 / 2 : ℝ) ^ exps.length) ≤ ‖(exps.map fun d => (1 : ℂ) - X ^ d).prod‖ := by
    intro X hX
    clear * - hX hexps
    induction exps with
    | nil => simp
    | cons d ds ih =>
      have hd1 : 1 ≤ d := hexps d List.mem_cons_self
      have hds : ∀ e ∈ ds, 1 ≤ e := fun e he => hexps e (List.mem_cons_of_mem d he)
      simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
      refine mul_le_mul ?_ (ih hds) (by positivity) (norm_nonneg _)
      have h1 := norm_sub_norm_le (1 : ℂ) (X ^ d)
      rw [norm_one, norm_pow] at h1
      have hXd : ‖X‖ ^ d ≤ 1 / 2 := by
        calc ‖X‖ ^ d ≤ (1 / 2 : ℝ) ^ d := pow_le_pow_left₀ (norm_nonneg X) hX d
          _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd1
          _ = 1 / 2 := pow_one _
      linarith
  have htsum_R : ∀ X : ℂ, evalList R_list X = ∑' m : ℕ, (coeffList R_list m : ℂ) * X ^ m := by
    intro X
    rw [evalList_eq_sum_range, tsum_eq_sum (s := Finset.range R_list.length)]
    intro m hm
    rw [Finset.mem_range, not_lt] at hm
    rw [coeffList_eq_zero_of_le _ hm]; simp
  have ha_zero := coeff_eq_zero_of_tsum_bound
    (a := fun m => ((clebschGordanMultiplicity k m 0 - coeffList R_list m : ℤ) : ℂ))
    (fun X hX => by
      have hs1 := summable_hankelModeSeries k 0 (X := X) (by linarith)
      have hs2 : Summable (fun m : ℕ => (coeffList R_list m : ℂ) * X ^ m) :=
        summable_of_ne_finset_zero (s := Finset.range R_list.length) fun m hm => by
          rw [Finset.mem_range, not_lt] at hm
          rw [coeffList_eq_zero_of_le _ hm]; simp
      exact (hs1.sub hs2).congr fun m => by push_cast; ring)
    (C := C₁ * (2 : ℝ) ^ exps.length) (N := N)
    (fun X hX => by
      have hs1 := summable_hankelModeSeries k 0 (X := X) (by linarith)
      have hs2 : Summable (fun m : ℕ => (coeffList R_list m : ℂ) * X ^ m) :=
        summable_of_ne_finset_zero (s := Finset.range R_list.length) fun m hm => by
          rw [Finset.mem_range, not_lt] at hm
          rw [coeffList_eq_zero_of_le _ hm]; simp
      have heq_tsum : (∑' m : ℕ, ((clebschGordanMultiplicity k m 0 - coeffList R_list m : ℤ) : ℂ) * X ^ m) =
          hankelModeSeries k 0 X - evalList R_list X := by
        unfold hankelModeSeries
        rw [htsum_R X, ← hs1.tsum_sub hs2]
        congr 1; ext m; push_cast; ring
      rw [heq_tsum]
      have hid : (exps.map fun d => (1 : ℂ) - X ^ d).prod *
          (hankelModeSeries k 0 X - evalList R_list X) =
          evalList num X - evalList Prod_poly X := by
        rw [mul_sub, hclear X (by linarith), evalList_mulOneSubPowList]
      have hlb := hden_lb X hX
      have hub := hC₁ X hX
      have hprod_le : ((1 / 2 : ℝ) ^ exps.length) *
          ‖hankelModeSeries k 0 X - evalList R_list X‖ ≤ C₁ * ‖X‖ ^ (N + 1) := by
        calc ((1 / 2 : ℝ) ^ exps.length) * ‖hankelModeSeries k 0 X - evalList R_list X‖
            ≤ ‖(exps.map fun d => (1 : ℂ) - X ^ d).prod‖ *
                ‖hankelModeSeries k 0 X - evalList R_list X‖ :=
              mul_le_mul_of_nonneg_right hlb (norm_nonneg _)
          _ = ‖evalList num X - evalList Prod_poly X‖ := by rw [← norm_mul, hid]
          _ ≤ C₁ * ‖X‖ ^ (N + 1) := hub
      have hcancel : (2 : ℝ) ^ exps.length * (1 / 2 : ℝ) ^ exps.length = 1 := by
        rw [← mul_pow]; norm_num
      calc ‖hankelModeSeries k 0 X - evalList R_list X‖
          = (2 : ℝ) ^ exps.length *
              (((1 / 2 : ℝ) ^ exps.length) * ‖hankelModeSeries k 0 X - evalList R_list X‖) := by
            rw [← mul_assoc, hcancel, one_mul]
        _ ≤ (2 : ℝ) ^ exps.length * (C₁ * ‖X‖ ^ (N + 1)) :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = (C₁ * (2 : ℝ) ^ exps.length) * ‖X‖ ^ (N + 1) := by ring)
  intro n hn
  have h0 := ha_zero n hn
  have hz : clebschGordanMultiplicity k n 0 - coeffList R_list n = 0 := by exact_mod_cast h0
  omega

private def r2Lit119 : List ℤ := [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]
private def r3Lit119 : List ℤ := [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]
private def r4Lit119 : List ℤ := [1, 0, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 5, 4, 5, 5, 5, 5, 6, 5, 6, 6, 6, 6, 7, 6, 7, 7, 7, 7, 8, 7, 8, 8, 8, 8, 9, 8, 9, 9, 9, 9, 10, 9, 10, 10, 10, 10, 11, 10, 11, 11, 11, 11, 12, 11, 12, 12, 12, 12, 13, 12, 13, 13, 13, 13, 14, 13, 14, 14, 14, 14, 15, 14, 15, 15, 15, 15, 16, 15, 16, 16, 16, 16, 17, 16, 17, 17, 17, 17, 18, 17, 18, 18, 18, 18, 19, 18, 19, 19, 19, 19, 20, 19, 20, 20, 20, 20]
private def r5Lit119 : List ℤ := [1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 1, 0, 5, 0, 1, 0, 7, 0, 2, 0, 8, 0, 3, 0, 10, 0, 4, 0, 12, 0, 5, 0, 14, 0, 7, 0, 16, 0, 8, 0, 19, 0, 10, 0, 21, 0, 12, 0, 24, 0, 14, 0, 27, 0, 16, 0, 30, 0, 19, 0, 33, 0, 21, 0, 37, 0, 24, 0, 40, 0, 27, 0, 44, 0, 30, 0, 48, 0, 33, 0, 52, 0, 37, 0, 56, 0, 40, 0, 61, 0, 44, 0, 65, 0, 48, 0, 70, 0, 52, 0, 75, 0, 56, 0, 80, 0, 61, 0, 85, 0, 65, 0]
private def r6Lit119 : List ℤ := [1, 0, 1, 0, 2, 0, 3, 0, 4, 0, 6, 0, 8, 0, 10, 1, 13, 1, 16, 2, 20, 3, 24, 4, 29, 6, 34, 8, 40, 10, 47, 13, 54, 16, 62, 20, 71, 24, 80, 29, 91, 34, 102, 40, 114, 47, 127, 54, 141, 62, 156, 71, 172, 80, 189, 91, 207, 102, 226, 114, 247, 127, 268, 141, 291, 156, 315, 172, 340, 189, 367, 207, 395, 226, 424, 247, 455, 268, 487, 291, 521, 315, 556, 340, 593, 367, 631, 395, 671, 424, 713, 455, 756, 487, 801, 521, 848, 556, 896, 593, 947, 631, 999, 671, 1053, 713, 1109, 756, 1167, 801, 1227, 848, 1289, 896, 1353, 947, 1419, 999, 1487, 1053]
private def r8Lit119 : List ℤ := [1, 0, 1, 1, 2, 2, 4, 4, 7, 8, 12, 13, 20, 22, 31, 36, 47, 54, 71, 80, 102, 117, 144, 164, 201, 227, 272, 309, 365, 411, 483, 540, 627, 702, 806, 898, 1026, 1137, 1289, 1427, 1606, 1770, 1985, 2179, 2429, 2663, 2952, 3225, 3565, 3882, 4272, 4644, 5090, 5518, 6032, 6522, 7105, 7670, 8329, 8970, 9720, 10444, 11286, 12110, 13052, 13977, 15036, 16071, 17250, 18413, 19722, 21015, 22473, 23908, 25518, 27115, 28889, 30652, 32612, 34553, 36704, 38846, 41201, 43550, 46134, 48704, 51522, 54339, 57408, 60478, 63825, 67165, 70797, 74436, 78371, 82317, 86585, 90857, 95468, 100097, 105071, 110067, 115437, 120822, 126599, 132408, 138614, 144858, 151531, 158234, 165386, 172586, 180243, 187954, 196155, 204404, 213164, 221992, 231340, 240763]
private def r7Lit18 : List ℤ := [1, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 10, 0, 4, 0, 18, 0, 13]
private def r9Lit18 : List ℤ := [1, 0, 0, 0, 2, 0, 0, 0, 8, 0, 5, 0, 28, 0, 27, 0, 84, 0, 99]
private def r10Lit23 : List ℤ := [1, 0, 1, 0, 2, 0, 6, 0, 12, 5, 24, 13, 52, 33, 97, 80, 177, 160, 319, 301, 540, 547, 887, 926]
private def r12Lit13 : List ℤ := [1, 0, 1, 1, 3, 3, 8, 10, 20, 28, 52, 73, 127, 181]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private lemma cg_two_eq_r2Lit {n : ℕ} (hn : n ≤ 119) :
    clebschGordanMultiplicity 2 n 0 = coeffList r2Lit119 n :=
  clebschGordan_eq_coeffList_of_cert [1] r2Lit119 [2] (by decide)
    (fun X hX => by simpa [evalList] using hankelModeSeries_two 0 hX) (by decide) n hn

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private lemma cg_three_eq_r3Lit {n : ℕ} (hn : n ≤ 119) :
    clebschGordanMultiplicity 3 n 0 = coeffList r3Lit119 n :=
  clebschGordan_eq_coeffList_of_cert [1] r3Lit119 [4] (by decide)
    (fun X hX => by simpa [evalList] using hankelModeSeries_three_zero hX) (by decide) n hn

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private lemma cg_four_eq_r4Lit {n : ℕ} (hn : n ≤ 119) :
    clebschGordanMultiplicity 4 n 0 = coeffList r4Lit119 n :=
  clebschGordan_eq_coeffList_of_cert [1] r4Lit119 [2, 3] (by decide)
    (fun X hX => by
      simpa [evalList, mul_assoc] using hankelModeSeries_four_zero hX) (by decide) n hn

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private lemma cg_five_eq_r5Lit {n : ℕ} (hn : n ≤ 119) :
    clebschGordanMultiplicity 5 n 0 = coeffList r5Lit119 n :=
  clebschGordan_eq_coeffList_of_cert (addList [1] (shiftList 18 [1])) r5Lit119 [4, 8, 12]
    (by decide)
    (fun X hX => by
      simpa [evalList_addList, evalList_shiftList, evalList, mul_assoc] using
        hankelModeSeries_five_sylvester hX) (by decide) n hn

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private lemma cg_six_eq_r6Lit {n : ℕ} (hn : n ≤ 119) :
    clebschGordanMultiplicity 6 n 0 = coeffList r6Lit119 n :=
  clebschGordan_eq_coeffList_of_cert (addList [1] (shiftList 15 [1])) r6Lit119 [2, 4, 6, 10]
    (by decide)
    (fun X hX => by
      simpa [evalList_addList, evalList_shiftList, evalList, mul_assoc] using
        hankelModeSeries_six_sylvester hX) (by decide) n hn

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private lemma cg_eight_eq_r8Lit {n : ℕ} (hn : n ≤ 119) :
    clebschGordanMultiplicity 8 n 0 = coeffList r8Lit119 n :=
  clebschGordan_eq_coeffList_of_cert P8List r8Lit119 [2, 3, 4, 5, 6, 7] (by decide)
    (fun X hX => by
      have h := hankelModeSeries_eight_shioda hX
      simpa [D8List, evalList_mulOneSubPowList, evalList] using h) (by decide) n hn


/-! ### Instant Cayley–Sylvester Gaussian Polynomial (`q`-Binomial) Certificates -/

private def symWeightIdxCount (k d w : ℕ) : ℕ :=
  ((degreeTuples k d).filter fun n => (∑ i : Fin (k + 1), i.val * n i) = w).card

private lemma symWeightMultiplicity_eq_idxCount {k d : ℕ} (heven : (k * d) % 2 = 0) (a : ℕ) :
    symWeightMultiplicity k d (2 * (a : ℤ)) = symWeightIdxCount k d (k * d / 2 + a) := by
  rw [symWeightMultiplicity_eq_card_filter]
  unfold symWeightIdxCount
  congr 1
  refine Finset.filter_congr fun n hn => ?_
  have hd : ∑ i : Fin (k + 1), n i = d := mem_degreeTuples_iff.mp hn
  have hexp : ∑ i : Fin (k + 1), (n i : ℤ) * torusWeight k i =
      2 * ((∑ i : Fin (k + 1), i.val * n i : ℕ) : ℤ) - ((k * d : ℕ) : ℤ) := by
    have h1 : (∑ i : Fin (k + 1), (n i : ℤ)) = (d : ℤ) := by exact_mod_cast hd
    unfold torusWeight
    push_cast
    calc ∑ i : Fin (k + 1), (n i : ℤ) * (2 * (i.val : ℤ) - (k : ℤ))
        = 2 * (∑ i : Fin (k + 1), (i.val : ℤ) * (n i : ℤ)) -
            (k : ℤ) * (∑ i : Fin (k + 1), (n i : ℤ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = 2 * (∑ i : Fin (k + 1), (i.val : ℤ) * (n i : ℤ)) - (k : ℤ) * (d : ℤ) := by rw [h1]
  rw [hexp]
  have hkd : ((k * d : ℕ) : ℤ) = 2 * ((k * d / 2 : ℕ) : ℤ) := by
    have : k * d = 2 * (k * d / 2) := by omega
    exact_mod_cast this
  rw [hkd]
  constructor
  · intro h
    have h2 : 2 * ((∑ i : Fin (k + 1), i.val * n i : ℕ) : ℤ) =
        2 * ((k * d / 2 : ℕ) : ℤ) + 2 * (a : ℤ) := by linarith
    have hz : ((∑ i : Fin (k + 1), i.val * n i : ℕ) : ℤ) = ((k * d / 2 + a : ℕ) : ℤ) := by
      rw [Nat.cast_add]; omega
    exact_mod_cast hz
  · intro h; rw [h]; push_cast; ring

private noncomputable def gaussPoly (k d : ℕ) (Y : ℂ) : ℂ :=
  ∑ n ∈ degreeTuples k d, Y ^ (∑ i : Fin (k + 1), i.val * n i)

private lemma gaussPoly_eq_sum_idxCount (k d : ℕ) (Y : ℂ) :
    gaussPoly k d Y = ∑ w ∈ Finset.range (k * d + 1), (symWeightIdxCount k d w : ℂ) * Y ^ w := by
  unfold gaussPoly symWeightIdxCount
  have hbound : ∀ n ∈ degreeTuples k d, ∑ i : Fin (k + 1), i.val * n i < k * d + 1 := by
    intro n hn
    have hd : ∑ i : Fin (k + 1), n i = d := mem_degreeTuples_iff.mp hn
    have hle : ∑ i : Fin (k + 1), i.val * n i ≤ ∑ i : Fin (k + 1), k * n i :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right (n i) (Nat.lt_succ_iff.mp i.isLt)
    rw [← Finset.mul_sum, hd] at hle
    omega
  have hpart : degreeTuples k d =
      (Finset.range (k * d + 1)).biUnion
        (fun w => (degreeTuples k d).filter fun n => (∑ i : Fin (k + 1), i.val * n i) = w) := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun hn => ⟨_, hbound n hn, hn, rfl⟩, fun ⟨_, _, hn, _⟩ => hn⟩
  have hdisj : Set.PairwiseDisjoint ↑(Finset.range (k * d + 1))
      (fun w => (degreeTuples k d).filter fun n => (∑ i : Fin (k + 1), i.val * n i) = w) := by
    intro w₁ _ w₂ _ hne
    dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    exact hne ((Finset.mem_filter.mp hn₁).2.symm.trans (Finset.mem_filter.mp hn₂).2)
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (fun n hn => by rw [(Finset.mem_filter.mp hn).2]),
    Finset.sum_const, nsmul_eq_mul]

private lemma gaussPoly_zero_left (d : ℕ) (Y : ℂ) : gaussPoly 0 d Y = 1 := by
  unfold gaussPoly
  have hsingle : degreeTuples 0 d = {fun _ => d} := by
    ext n
    rw [mem_degreeTuples_iff, Finset.mem_singleton]
    simp
    exact ⟨fun h => funext fun i => by rw [Fin.eq_zero i]; exact h, fun h => by rw [h]⟩
  rw [hsingle, Finset.sum_singleton]
  simp

private lemma gaussPoly_zero_right (k : ℕ) (Y : ℂ) : gaussPoly k 0 Y = 1 := by
  unfold gaussPoly
  have hsingle : degreeTuples k 0 = {fun _ => 0} := by
    ext n
    rw [mem_degreeTuples_iff, Finset.mem_singleton,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    exact ⟨fun h => funext fun i => h i (Finset.mem_univ i), fun h => by subst h; simp⟩
  rw [hsingle, Finset.sum_singleton]
  simp

private lemma gaussPoly_succ_succ (k d : ℕ) (Y : ℂ) :
    gaussPoly (k + 1) (d + 1) Y =
      gaussPoly (k + 1) d Y + Y ^ (d + 1) * gaussPoly k (d + 1) Y := by
  unfold gaussPoly
  rw [← Finset.sum_filter_add_sum_filter_not (degreeTuples (k + 1) (d + 1))
    (fun n => 1 ≤ n 0)]
  congr 1
  · refine Finset.sum_bij
      (fun n _ => fun i => if i = 0 then n 0 - 1 else n i) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hdeg, hpos⟩ := Finset.mem_filter.mp hn
      rw [mem_degreeTuples_iff] at hdeg ⊢
      rw [Fin.sum_univ_succ] at hdeg ⊢
      simp only [↓reduceIte, Fin.succ_ne_zero]
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      obtain ⟨_, hp₁⟩ := Finset.mem_filter.mp hn₁
      obtain ⟨_, hp₂⟩ := Finset.mem_filter.mp hn₂
      ext i
      by_cases hi0 : i = 0
      · subst hi0
        have := congrFun heq 0; simp at this; omega
      · have := congrFun heq i; simpa [hi0] using this
    · intro m hm
      rw [mem_degreeTuples_iff] at hm
      let n : Fin (k + 2) → ℕ := fun i => if i = 0 then m 0 + 1 else m i
      refine ⟨n, Finset.mem_filter.mpr ⟨?_, by simp [n]⟩, ?_⟩
      · rw [mem_degreeTuples_iff, Fin.sum_univ_succ]
        rw [Fin.sum_univ_succ] at hm
        simp only [n, ↓reduceIte, Fin.succ_ne_zero]
        omega
      · ext i; by_cases hi0 : i = 0 <;> simp [n, hi0]
    · intro n _
      congr 1
      conv_lhs => rw [Fin.sum_univ_succ]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun n _ => fun j : Fin (k + 1) => n j.succ) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hdeg, hnot⟩ := Finset.mem_filter.mp hn
      have hn0 : n 0 = 0 := by omega
      rw [mem_degreeTuples_iff] at hdeg ⊢
      rw [Fin.sum_univ_succ, hn0, zero_add] at hdeg
      exact hdeg
    · intro n₁ hn₁ n₂ hn₂ heq
      have h10 : n₁ 0 = 0 := by have := (Finset.mem_filter.mp hn₁).2; omega
      have h20 : n₂ 0 = 0 := by have := (Finset.mem_filter.mp hn₂).2; omega
      ext i
      refine Fin.cases ?_ (fun j => congrFun heq j) i
      rw [h10, h20]
    · intro m hm
      rw [mem_degreeTuples_iff] at hm
      refine ⟨Fin.cons 0 m, Finset.mem_filter.mpr ⟨?_, by simp⟩, funext fun j => by simp⟩
      rw [mem_degreeTuples_iff, Fin.sum_univ_succ]
      simpa using hm
    · intro n hn
      obtain ⟨hdeg, hnot⟩ := Finset.mem_filter.mp hn
      have hn0 : n 0 = 0 := by omega
      rw [mem_degreeTuples_iff, Fin.sum_univ_succ, hn0, zero_add] at hdeg
      rw [← pow_add]
      congr 1
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, zero_mul, zero_add, Fin.val_succ]
      have hlin : ∑ j : Fin (k + 1), (j.val + 1) * n j.succ =
          (∑ j : Fin (k + 1), n j.succ) + ∑ j : Fin (k + 1), j.val * n j.succ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hlin, hdeg]

private lemma prod_one_sub_mul_gaussPoly (k d : ℕ) (Y : ℂ) :
    (((List.range d).map fun j => j + 1).map fun e => (1 : ℂ) - Y ^ e).prod *
      gaussPoly k d Y =
      (((List.range d).map fun j => k + j + 1).map fun e => (1 : ℂ) - Y ^ e).prod := by
  have hprod_eq : ∀ (a m : ℕ),
      (((List.range m).map fun j => a + j + 1).map fun e => (1 : ℂ) - Y ^ e).prod =
        ∏ j ∈ Finset.range m, ((1 : ℂ) - Y ^ (a + j + 1)) := by
    intro a m
    rw [List.map_map]
    exact list_prod_map_range m (fun j => (1 : ℂ) - Y ^ (a + j + 1))
  have hL := hprod_eq 0 d
  simp only [ zero_add ] at hL
  rw [hL, hprod_eq k d]
  clear hL hprod_eq
  revert k d
  suffices hsum_ind : ∀ S : ℕ, ∀ k d : ℕ, k + d = S →
      (∏ j ∈ Finset.range d, ((1 : ℂ) - Y ^ (j + 1))) * gaussPoly k d Y =
        ∏ j ∈ Finset.range d, ((1 : ℂ) - Y ^ (k + j + 1)) by
    exact fun k d => hsum_ind (k + d) k d rfl
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro k d hS
    cases d with
    | zero => rw [gaussPoly_zero_right]; simp
    | succ d =>
      cases k with
      | zero => rw [gaussPoly_zero_left]; simp
      | succ k =>
        rw [gaussPoly_succ_succ, mul_add]
        have ih1 := ih (k + 1 + d) (by omega) (k + 1) d rfl
        have ih2 := ih (k + (d + 1)) (by omega) k (d + 1) rfl
        have hsplitL : (∏ j ∈ Finset.range (d + 1), ((1 : ℂ) - Y ^ (j + 1))) *
            gaussPoly (k + 1) d Y =
            (1 - Y ^ (d + 1)) * ((∏ j ∈ Finset.range d, ((1 : ℂ) - Y ^ (j + 1))) *
              gaussPoly (k + 1) d Y) := by
          rw [Finset.prod_range_succ]; ring
        have hsplit2 : (∏ j ∈ Finset.range (d + 1), ((1 : ℂ) - Y ^ (j + 1))) *
            (Y ^ (d + 1) * gaussPoly k (d + 1) Y) =
            Y ^ (d + 1) * ((∏ j ∈ Finset.range (d + 1), ((1 : ℂ) - Y ^ (j + 1))) *
              gaussPoly k (d + 1) Y) := by ring
        rw [hsplitL, ih1, hsplit2, ih2]
        rw [Finset.prod_range_succ' (fun j => (1 : ℂ) - Y ^ (k + j + 1)) d]
        have hshift_prod : (∏ j ∈ Finset.range d, ((1 : ℂ) - Y ^ (k + (j + 1) + 1))) =
            ∏ j ∈ Finset.range d, ((1 : ℂ) - Y ^ (k + 1 + j + 1)) :=
          Finset.prod_congr rfl fun j _ => by congr 2; omega
        rw [hshift_prod, Finset.prod_range_succ (fun j => (1 : ℂ) - Y ^ (k + 1 + j + 1)) d]
        have hstep_alg : ((1 : ℂ) - Y ^ (d + 1)) + Y ^ (d + 1) * (1 - Y ^ (k + 0 + 1)) =
            1 - Y ^ (k + 1 + d + 1) := by
          have : (d + 1) + (k + 0 + 1) = k + 1 + d + 1 := by omega
          rw [mul_sub, mul_one, ← pow_add, this]; ring
        linear_combination (∏ j ∈ Finset.range d, ((1 : ℂ) - Y ^ (k + 1 + j + 1))) * hstep_alg

private lemma clebschGordan_eq_of_qBinom_cert {k d : ℕ} (heven : (k * d) % 2 = 0)
    (qList : List ℤ)
    (hcert : (mulOneSubPowList ((List.range d).map (· + 1)) qList).take (k * d / 2 + 2) =
      ((mulOneSubPowList ((List.range d).map (fun j => k + j + 1)) [1]).take (k * d / 2 + 2) ++
        List.replicate (k * d / 2 + 2) 0).take (k * d / 2 + 2)) :
    clebschGordanMultiplicity k d 0 =
      coeffList qList (k * d / 2) - coeffList qList (k * d / 2 + 1) := by
  set W : ℕ := k * d / 2 + 1
  set denExps : List ℕ := (List.range d).map (· + 1)
  set numPoly : List ℤ := mulOneSubPowList ((List.range d).map (fun j => k + j + 1)) [1]
  set prodPoly : List ℤ := mulOneSubPowList denExps qList
  have hprod_coeff : ∀ w ≤ W, coeffList prodPoly w = coeffList numPoly w := by
    intro w hw
    rw [← coeffList_take prodPoly (W + 1) w (Nat.lt_succ_of_le hw), hcert,
      coeffList_pad_take numPoly W w hw]
  have hdiff_poly : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ Y : ℂ, ‖Y‖ ≤ 1 / 2 →
      ‖evalList numPoly Y - evalList prodPoly Y‖ ≤ C₁ * ‖Y‖ ^ (W + 1) := by
    set D_poly : List ℤ := subList numPoly prodPoly
    have hcoeff_D : ∀ (a b : List ℤ) (idx : ℕ),
        coeffList (subList a b) idx = coeffList a idx - coeffList b idx := by
      have hadd : ∀ (a b : List ℤ) (idx : ℕ),
          coeffList (addList a b) idx = coeffList a idx + coeffList b idx := by
        intro a; induction a with
        | nil => intro b idx; simp [addList, coeffList]
        | cons x xs ih =>
          intro b idx; cases b with
          | nil => simp [addList, coeffList]
          | cons y ys => cases idx with
            | zero => simp [addList, coeffList]
            | succ idx => exact ih ys idx
      have hneg : ∀ (b : List ℤ) (idx : ℕ), coeffList (negList b) idx = -coeffList b idx := by
        intro b; induction b with
        | nil => intro idx; simp [negList, coeffList]
        | cons y ys ih => intro idx; cases idx with
          | zero => simp [negList, coeffList]
          | succ idx => exact ih idx
      intro a b idx; rw [subList, hadd, hneg, sub_eq_add_neg]
    refine ⟨∑ m ∈ Finset.range D_poly.length, |(coeffList D_poly m : ℝ)|,
      Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun Y hY => ?_⟩
    rw [← evalList_subList, evalList_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => ?_
    rcases le_or_gt m W with hle | hgt
    · have hz : coeffList D_poly m = 0 := by
        dsimp [D_poly]; rw [hcoeff_D, hprod_coeff m hle, sub_self]
      rw [hz]; simp
    · rw [norm_mul, norm_pow, Complex.norm_intCast]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hsub : ‖Y‖ ^ m = ‖Y‖ ^ (W + 1) * ‖Y‖ ^ (m - (W + 1)) := by
        rw [← pow_add]; congr 1; omega
      rw [hsub]
      calc ‖Y‖ ^ (W + 1) * ‖Y‖ ^ (m - (W + 1))
          ≤ ‖Y‖ ^ (W + 1) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg Y) (by linarith)) (by positivity)
        _ = ‖Y‖ ^ (W + 1) := mul_one _
  obtain ⟨C₁, _, hC₁⟩ := hdiff_poly
  have hden_lb : ∀ Y : ℂ, ‖Y‖ ≤ 1 / 2 →
      ((1 / 2 : ℝ) ^ denExps.length) ≤ ‖(denExps.map fun e => (1 : ℂ) - Y ^ e).prod‖ := by
    intro Y hY
    have hexps : ∀ e ∈ denExps, 1 ≤ e := by
      intro e he; simp only [denExps, List.mem_map, List.mem_range] at he
      obtain ⟨j, _, rfl⟩ := he; omega
    generalize hL_eq : denExps = L at hexps ⊢
    clear * - hY hexps
    induction L with
    | nil => simp
    | cons e es ih =>
      have he1 : 1 ≤ e := hexps e List.mem_cons_self
      have hes : ∀ e' ∈ es, 1 ≤ e' := fun e' he' => hexps e' (List.mem_cons_of_mem e he')
      simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
      refine mul_le_mul ?_ (ih hes) (by positivity) (norm_nonneg _)
      have h1 := norm_sub_norm_le (1 : ℂ) (Y ^ e)
      rw [norm_one, norm_pow] at h1
      have hYe : ‖Y‖ ^ e ≤ 1 / 2 := by
        calc ‖Y‖ ^ e ≤ (1 / 2 : ℝ) ^ e := pow_le_pow_left₀ (norm_nonneg Y) hY e
          _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) he1
          _ = 1 / 2 := pow_one _
      linarith
  let a_seq : ℕ → ℤ := fun w =>
    (if w ≤ k * d then (symWeightIdxCount k d w : ℤ) else 0) - coeffList qList w
  have ha_fin : ∀ w ≥ max (k * d + 1) qList.length, a_seq w = 0 := by
    intro w hw
    have h1 : ¬ (w ≤ k * d) := by omega
    have h2 : qList.length ≤ w := (le_max_right _ _).trans hw
    dsimp [a_seq]; simp only [h1, ↓reduceIte]; rw [coeffList_eq_zero_of_le qList h2, sub_self]
  have ha_tsum : ∀ Y : ℂ, (∑' w : ℕ, (a_seq w : ℂ) * Y ^ w) =
      gaussPoly k d Y - evalList qList Y := by
    intro Y
    set M := max (k * d + 1) qList.length
    rw [tsum_eq_sum (s := Finset.range M) (fun w hw => by
      rw [Finset.mem_range, not_lt] at hw; rw [ha_fin w hw]; simp)]
    simp_rw [a_seq, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [gaussPoly_eq_sum_idxCount]
      have hcongr : ∑ w ∈ Finset.range (k * d + 1), (symWeightIdxCount k d w : ℂ) * Y ^ w =
          ∑ w ∈ Finset.range (k * d + 1),
            ((if w ≤ k * d then (symWeightIdxCount k d w : ℤ) else 0 : ℤ) : ℂ) * Y ^ w := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have hle : w ≤ k * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
        simp [hle]
      rw [hcongr]
      symm
      refine Finset.sum_subset (Finset.range_mono (le_max_left (k * d + 1) qList.length)) fun w _ hnot => ?_
      rw [Finset.mem_range, not_lt] at hnot
      have hgt : ¬ (w ≤ k * d) := by omega
      simp [hgt]
    · rw [evalList_eq_sum_range]
      symm
      refine Finset.sum_subset (Finset.range_mono (le_max_right (k * d + 1) qList.length)) fun w _ hnot => ?_
      rw [Finset.mem_range, not_lt] at hnot
      rw [coeffList_eq_zero_of_le _ hnot]; simp
  have ha_zero := coeff_eq_zero_of_tsum_bound
    (a := fun w => (a_seq w : ℂ))
    (fun Y _ => summable_of_ne_finset_zero (s := Finset.range (max (k * d + 1) qList.length))
      fun w hw => by
        rw [Finset.mem_range, not_lt] at hw; rw [ha_fin w hw]; simp)
    (C := C₁ * (2 : ℝ) ^ denExps.length) (N := W)
    (fun Y hY => by
      rw [ha_tsum Y]
      have hnum_eval : evalList numPoly Y =
          (((List.range d).map fun j => k + j + 1).map fun e => (1 : ℂ) - Y ^ e).prod := by
        simp [numPoly, evalList_mulOneSubPowList, evalList]
      have hprod_eval : evalList prodPoly Y =
          (denExps.map fun e => (1 : ℂ) - Y ^ e).prod * evalList qList Y :=
        evalList_mulOneSubPowList denExps qList Y
      have hid : (denExps.map fun e => (1 : ℂ) - Y ^ e).prod *
          (gaussPoly k d Y - evalList qList Y) =
          evalList numPoly Y - evalList prodPoly Y := by
        rw [mul_sub, prod_one_sub_mul_gaussPoly, hnum_eval, hprod_eval]
      have hprod_le : ((1 / 2 : ℝ) ^ denExps.length) *
          ‖gaussPoly k d Y - evalList qList Y‖ ≤ C₁ * ‖Y‖ ^ (W + 1) := by
        calc ((1 / 2 : ℝ) ^ denExps.length) * ‖gaussPoly k d Y - evalList qList Y‖
            ≤ ‖(denExps.map fun e => (1 : ℂ) - Y ^ e).prod‖ *
                ‖gaussPoly k d Y - evalList qList Y‖ :=
              mul_le_mul_of_nonneg_right (hden_lb Y hY) (norm_nonneg _)
          _ = ‖evalList numPoly Y - evalList prodPoly Y‖ := by rw [← norm_mul, hid]
          _ ≤ C₁ * ‖Y‖ ^ (W + 1) := hC₁ Y hY
      have hcancel : (2 : ℝ) ^ denExps.length * (1 / 2 : ℝ) ^ denExps.length = 1 := by
        rw [← mul_pow]; norm_num
      calc ‖gaussPoly k d Y - evalList qList Y‖
          = (2 : ℝ) ^ denExps.length *
              (((1 / 2 : ℝ) ^ denExps.length) * ‖gaussPoly k d Y - evalList qList Y‖) := by
            rw [← mul_assoc, hcancel, one_mul]
        _ ≤ (2 : ℝ) ^ denExps.length * (C₁ * ‖Y‖ ^ (W + 1)) :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = (C₁ * (2 : ℝ) ^ denExps.length) * ‖Y‖ ^ (W + 1) := by ring)
  have h0 : a_seq (k * d / 2) = 0 := by
    have := ha_zero (k * d / 2) (by dsimp [W]; omega)
    exact_mod_cast this
  have h1 : a_seq (k * d / 2 + 1) = 0 := by
    have := ha_zero (k * d / 2 + 1) le_rfl
    exact_mod_cast this
  unfold clebschGordanMultiplicity
  have hs0 := symWeightMultiplicity_eq_idxCount heven 0
  have hs1 := symWeightMultiplicity_eq_idxCount heven 1
  simp only [Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one] at hs0 hs1
  simp only [Nat.cast_zero, mul_zero, zero_add]
  rw [hs0, hs1]
  dsimp [W]
  dsimp [a_seq] at h0 h1
  have hle0 : k * d / 2 ≤ k * d := Nat.div_le_self _ _
  by_cases hle1 : k * d / 2 + 1 ≤ k * d
  · simp only [hle0, hle1, ↓reduceIte] at h0 h1
    omega
  · have hkd0 : k * d = 0 := by omega
    have hdiv0 : k * d / 2 = 0 := by rw [hkd0]
    have hdiv1 : k * d / 2 + 1 = 1 := by rw [hdiv0]
    have h_not : symWeightIdxCount k d 1 = 0 := by
      unfold symWeightIdxCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro n hn heq
      rcases Nat.mul_eq_zero.mp hkd0 with rfl | rfl
      · simp at heq
      · have hd0 : ∑ i : Fin (k + 1), n i = 0 := mem_degreeTuples_iff.mp hn
        have hall0 : ∀ i : Fin (k + 1), n i = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hd0 i (Finset.mem_univ i)
        have h0sum : ∑ i : Fin (k + 1), i.val * n i = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [hall0 i]
        rw [h0sum] at heq; omega
    simp only [hle0, hle1, ↓reduceIte] at h0 h1
    rw [hdiv1] at h1 ⊢
    rw [h_not]
    omega

set_option maxRecDepth 2048 in
private lemma qcg_10_7 :
    clebschGordanMultiplicity 10 7 0 = 0 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 10) (d := 7) rfl [1, 1, 2, 3, 5, 7, 11, 15, 21, 28, 38, 48, 63, 78, 98, 119, 145, 171, 204, 236, 274, 311, 353, 392, 437, 477, 520, 558, 598, 629, 663, 686, 709, 722, 734, 734, 734] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_12_7 :
    clebschGordanMultiplicity 12 7 0 = 10 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 12) (d := 7) rfl [1, 1, 2, 3, 5, 7, 11, 15, 21, 28, 38, 49, 65, 81, 103, 127, 157, 189, 229, 270, 320, 372, 432, 493, 564, 633, 711, 788, 871, 950, 1036, 1114, 1197, 1271, 1346, 1410, 1475, 1524, 1572, 1605, 1634, 1646, 1656, 1646] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_14_7 :
    clebschGordanMultiplicity 14 7 0 = 4 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 14) (d := 7) rfl [1, 1, 2, 3, 5, 7, 11, 15, 21, 28, 38, 49, 65, 82, 105, 130, 162, 197, 241, 288, 345, 406, 478, 554, 643, 735, 840, 948, 1069, 1191, 1326, 1460, 1605, 1747, 1898, 2043, 2195, 2337, 2483, 2616, 2750, 2867, 2983, 3078, 3169, 3237, 3299, 3336, 3366, 3370, 3366] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_16_7 :
    clebschGordanMultiplicity 16 7 0 = 18 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 16) (d := 7) rfl [1, 1, 2, 3, 5, 7, 11, 15, 21, 28, 38, 49, 65, 82, 105, 131, 164, 200, 246, 296, 357, 424, 503, 588, 689, 796, 919, 1050, 1198, 1352, 1526, 1705, 1902, 2104, 2323, 2544, 2782, 3018, 3267, 3513, 3769, 4015, 4270, 4510, 4753, 4979, 5203, 5403, 5600, 5768, 5927, 6056, 6173, 6254, 6324, 6357, 6375, 6357] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_18_7 :
    clebschGordanMultiplicity 18 7 0 = 13 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 18) (d := 7) rfl [1, 1, 2, 3, 5, 7, 11, 15, 21, 28, 38, 49, 65, 82, 105, 131, 164, 201, 248, 299, 362, 432, 515, 606, 714, 830, 965, 1111, 1277, 1454, 1655, 1866, 2102, 2350, 2622, 2905, 3214, 3530, 3871, 4219, 4588, 4960, 5353, 5742, 6148, 6548, 6958, 7356, 7762, 8147, 8534, 8897, 9254, 9580, 9898, 10176, 10441, 10664, 10867, 11024, 11161, 11246, 11309, 11322, 11309] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_10_9 :
    clebschGordanMultiplicity 10 9 0 = 5 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 10) (d := 9) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 41, 53, 71, 90, 116, 145, 182, 222, 273, 326, 392, 462, 544, 630, 731, 833, 949, 1067, 1197, 1326, 1468, 1603, 1749, 1887, 2030, 2161, 2297, 2414, 2532, 2630, 2724, 2794, 2860, 2897, 2929, 2934, 2929] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_12_9 :
    clebschGordanMultiplicity 12 9 0 = 28 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 12) (d := 9) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 41, 54, 73, 93, 121, 153, 194, 240, 299, 363, 443, 531, 636, 751, 888, 1033, 1202, 1383, 1587, 1802, 2044, 2293, 2569, 2852, 3157, 3466, 3798, 4124, 4469, 4807, 5155, 5488, 5829, 6144, 6461, 6748, 7026, 7268, 7500, 7684, 7853, 7975, 8074, 8122, 8150, 8122] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_14_9 :
    clebschGordanMultiplicity 14 9 0 = 27 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 14) (d := 9) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 41, 54, 73, 94, 123, 156, 199, 248, 311, 381, 469, 568, 687, 820, 980, 1155, 1361, 1587, 1847, 2129, 2451, 2795, 3183, 3596, 4052, 4533, 5061, 5609, 6203, 6816, 7470, 8137, 8843, 9551, 10292, 11029, 11786, 12528, 13285, 14011, 14740, 15429, 16107, 16732, 17338, 17875, 18384, 18817, 19208, 19515, 19778, 19947, 20067, 20094, 20067] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_16_9 :
    clebschGordanMultiplicity 16 9 0 = 84 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 16) (d := 9) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 41, 54, 73, 94, 123, 157, 201, 251, 316, 389, 481, 586, 713, 857, 1031, 1224, 1453, 1709, 2006, 2334, 2713, 3126, 3597, 4109, 4683, 5303, 5994, 6730, 7541, 8403, 9340, 10326, 11392, 12501, 13688, 14916, 16213, 17543, 18940, 20353, 21822, 23299, 24814, 26319, 27852, 29352, 30863, 32325, 33774, 35154, 36508, 37766, 38979, 40084, 41121, 42031, 42864, 43551, 44149, 44595, 44938, 45123, 45207, 45123] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_18_9 :
    clebschGordanMultiplicity 18 9 0 = 99 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 18) (d := 9) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 41, 54, 73, 94, 123, 157, 201, 252, 318, 392, 486, 594, 725, 875, 1057, 1261, 1504, 1778, 2098, 2456, 2872, 3331, 3859, 4441, 5099, 5820, 6632, 7511, 8491, 9550, 10716, 11967, 13337, 14792, 16373, 18046, 19843, 21731, 23750, 25850, 28077, 30383, 32804, 35292, 37889, 40530, 43266, 46032, 48866, 51706, 54599, 57463, 60353, 63192, 66022, 68769, 71484, 74076, 76607, 78991, 81276, 83384, 85375, 87153, 88789, 90197, 91436, 92429, 93245, 93794, 94158, 94257, 94158] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_10_10 :
    clebschGordanMultiplicity 10 10 0 = 24 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 10) (d := 10) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 54, 73, 93, 121, 152, 193, 237, 295, 356, 433, 515, 615, 720, 847, 978, 1131, 1289, 1470, 1652, 1860, 2065, 2293, 2517, 2761, 2994, 3246, 3481, 3729, 3956, 4192, 4397, 4609, 4784, 4959, 5095, 5226, 5311, 5392, 5424, 5448, 5424] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_11_10 :
    clebschGordanMultiplicity 11 10 0 = 13 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 11) (d := 10) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 55, 74, 95, 124, 157, 200, 248, 310, 378, 463, 556, 669, 792, 939, 1097, 1281, 1478, 1703, 1940, 2208, 2486, 2795, 3113, 3460, 3812, 4191, 4569, 4970, 5364, 5776, 6172, 6580, 6964, 7352, 7708, 8060, 8371, 8672, 8924, 9160, 9340, 9499, 9598, 9673, 9686, 9673] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_12_10 :
    clebschGordanMultiplicity 12 10 0 = 52 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 12) (d := 10) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 55, 75, 96, 126, 160, 205, 255, 321, 393, 485, 586, 710, 846, 1012, 1190, 1402, 1631, 1897, 2180, 2507, 2849, 3238, 3644, 4096, 4563, 5079, 5602, 6172, 6747, 7363, 7974, 8624, 9257, 9921, 10560, 11217, 11837, 12470, 13048, 13629, 14147, 14654, 15086, 15502, 15830, 16134, 16346, 16525, 16608, 16660, 16608] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_13_10 :
    clebschGordanMultiplicity 13 10 0 = 33 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 13) (d := 10) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 55, 75, 97, 127, 162, 208, 260, 328, 404, 500, 608, 740, 887, 1066, 1263, 1496, 1753, 2052, 2377, 2752, 3155, 3612, 4102, 4649, 5228, 5870, 6542, 7275, 8038, 8861, 9705, 10608, 11524, 12490, 13462, 14473, 15474, 16508, 17516, 18540, 19525, 20512, 21440, 22358, 23200, 24014, 24740, 25424, 26002, 26532, 26944, 27294, 27523, 27685, 27718, 27685] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_14_10 :
    clebschGordanMultiplicity 14 10 0 = 97 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 14) (d := 10) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 55, 75, 97, 128, 163, 210, 263, 333, 411, 511, 623, 762, 917, 1107, 1317, 1569, 1847, 2175, 2533, 2951, 3403, 3923, 4483, 5118, 5796, 6557, 7362, 8255, 9193, 10222, 11292, 12455, 13653, 14941, 16257, 17656, 19070, 20560, 22049, 23601, 25134, 26715, 28256, 29828, 31337, 32857, 34291, 35716, 37031, 38318, 39472, 40579, 41534, 42425, 43147, 43792, 44255, 44632, 44819, 44916, 44819] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_15_10 :
    clebschGordanMultiplicity 15 10 0 = 80 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 15) (d := 10) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 55, 75, 97, 128, 164, 211, 265, 336, 416, 518, 634, 777, 939, 1137, 1358, 1623, 1920, 2269, 2656, 3108, 3603, 4173, 4797, 5504, 6272, 7136, 8064, 9097, 10202, 11417, 12705, 14112, 15589, 17186, 18854, 20636, 22481, 24440, 26446, 28556, 30701, 32932, 35178, 37497, 39803, 42159, 44480, 46822, 49099, 51376, 53551, 55698, 57719, 59678, 61481, 63201, 64732, 66157, 67375, 68462, 69322, 70042, 70517, 70842, 70922, 70842] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_16_10 :
    clebschGordanMultiplicity 16 10 0 = 177 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 16) (d := 10) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 55, 75, 97, 128, 164, 212, 266, 338, 419, 523, 641, 788, 954, 1159, 1388, 1664, 1974, 2342, 2750, 3231, 3760, 4374, 5048, 5820, 6661, 7617, 8650, 9810, 11059, 12448, 13929, 15565, 17298, 19192, 21188, 23349, 25607, 28037, 30555, 33239, 36004, 38926, 41908, 45038, 48206, 51499, 54806, 58214, 61600, 65064, 68467, 71911, 75262, 78618, 81834, 85023, 88031, 90971, 93694, 96314, 98674, 100905, 102842, 104616, 106076, 107350, 108283, 109021, 109406, 109583, 109406] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_17_10 :
    clebschGordanMultiplicity 17 10 0 = 160 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 17) (d := 10) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 55, 75, 97, 128, 164, 212, 267, 339, 421, 526, 646, 795, 965, 1174, 1410, 1694, 2015, 2396, 2823, 3325, 3883, 4531, 5249, 6072, 6978, 8008, 9134, 10401, 11779, 13316, 14975, 16811, 18780, 20941, 23246, 25753, 28409, 31279, 34298, 37534, 40917, 44516, 48252, 52198, 56265, 60528, 64891, 69429, 74037, 78796, 83588, 88496, 93398, 98377, 103303, 108262, 113117, 117959, 122645, 127268, 131680, 135982, 140021, 143900, 147468, 150832, 153840, 156605, 158976, 161073, 162745, 164118, 165046, 165661, 165821, 165661] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_18_10 :
    clebschGordanMultiplicity 18 10 0 = 319 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 18) (d := 10) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 55, 75, 97, 128, 164, 212, 267, 340, 422, 528, 649, 800, 972, 1185, 1425, 1716, 2045, 2437, 2877, 3398, 3977, 4654, 5406, 6273, 7230, 8326, 9526, 10887, 12373, 14041, 15850, 17868, 20041, 22445, 25024, 27851, 30865, 34151, 37629, 41393, 45358, 49615, 54072, 58830, 63776, 69019, 74441, 80145, 86004, 92133, 98380, 104869, 111444, 118220, 125034, 132012, 138967, 146036, 153028, 160072, 166972, 173871, 180551, 187166, 193500, 199698, 205546, 211204, 216439, 221426, 225937, 230140, 233815, 237145, 239897, 242268, 244037, 245394, 246129, 246448, 246129] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_19_10 :
    clebschGordanMultiplicity 19 10 0 = 301 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 19) (d := 10) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 55, 75, 97, 128, 164, 212, 267, 340, 423, 529, 651, 803, 977, 1192, 1436, 1731, 2067, 2467, 2918, 3452, 4050, 4748, 5529, 6430, 7431, 8578, 9844, 11280, 12860, 14637, 16578, 18748, 21105, 23717, 26543, 29651, 32992, 36647, 40553, 44794, 49306, 54172, 59317, 64836, 70638, 76818, 83284, 90128, 97243, 104734, 112474, 120568, 128888, 137533, 146359, 155478, 164727, 174216, 183781, 193528, 203276, 213147, 222942, 232780, 242467, 252117, 261523, 270818, 279780, 288542, 296890, 304956, 312518, 319728, 326356, 332554, 338108, 343171, 347524, 351344, 354407, 356892, 358597, 359701, 360002, 359701] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_20_10 :
    clebschGordanMultiplicity 20 10 0 = 540 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 20) (d := 10) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 55, 75, 97, 128, 164, 212, 267, 340, 423, 530, 652, 805, 980, 1197, 1443, 1742, 2082, 2489, 2948, 3493, 4104, 4821, 5623, 6553, 7588, 8779, 10096, 11598, 13253, 15125, 17175, 19478, 21988, 24786, 27822, 31181, 34807, 38796, 43078, 47758, 52759, 58190, 63963, 70197, 76790, 83866, 91313, 99259, 107578, 116407, 125599, 135298, 145347, 155889, 166750, 178081, 189690, 201732, 213999, 226649, 239457, 252589, 265800, 279260, 292714, 306332, 319844, 333430, 346805, 360155, 373183, 386082, 398548, 410781, 422468, 433817, 444514, 454775, 464280, 473259, 481390, 488913, 495509, 501428, 506357, 510555, 513714, 516106, 517431, 517971, 517431] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_21_10 :
    clebschGordanMultiplicity 21 10 0 = 547 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 21) (d := 10) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 55, 75, 97, 128, 164, 212, 267, 340, 423, 530, 653, 806, 982, 1200, 1448, 1749, 2093, 2504, 2970, 3523, 4145, 4875, 5696, 6647, 7711, 8936, 10297, 11850, 13571, 15518, 17663, 20076, 22719, 25671, 28894, 32465, 36344, 40622, 45242, 50305, 55752, 61683, 68033, 74913, 82240, 90134, 98507, 107474, 116939, 127030, 137624, 148857, 160602, 172985, 185868, 199387, 213376, 227980, 243023, 258638, 274637, 291166, 308005, 325305, 342841, 360750, 378797, 397130, 415483, 434016, 452455, 470947, 489215, 507420, 525256, 542895, 560035, 576838, 593001, 608704, 623621, 637951, 651377, 664086, 675773, 686646, 696383, 705213, 712829, 719455, 724798, 729104, 732072, 733970, 734517, 733970] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_22_10 :
    clebschGordanMultiplicity 22 10 0 = 887 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 22) (d := 10) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 55, 75, 97, 128, 164, 212, 267, 340, 423, 530, 653, 807, 983, 1202, 1451, 1754, 2100, 2515, 2985, 3545, 4175, 4916, 5750, 6720, 7805, 9059, 10454, 12051, 13823, 15836, 18056, 20564, 23317, 26403, 29780, 33539, 37631, 42164, 47075, 52480, 58314, 64698, 71555, 79023, 87008, 95654, 104864, 114784, 125300, 136577, 148477, 161170, 174513, 188674, 203489, 219143, 235445, 252583, 270357, 288952, 308141, 328128, 348656, 369927, 391677, 414102, 436911, 460319, 484003, 508178, 532513, 557219, 581940, 606907, 631736, 656656, 681284, 705847, 729939, 753813, 777039, 799873, 821894, 843357, 863827, 883588, 902192, 919928, 936364, 951794, 965778, 978644, 989948, 1000023, 1008452, 1015572, 1020967, 1025010, 1027285, 1028172, 1027285] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_23_10 :
    clebschGordanMultiplicity 23 10 0 = 926 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 23) (d := 10) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 55, 75, 97, 128, 164, 212, 267, 340, 423, 530, 653, 807, 984, 1203, 1453, 1757, 2105, 2522, 2996, 3560, 4197, 4946, 5791, 6774, 7878, 9153, 10577, 12208, 14024, 16088, 18374, 20957, 23805, 27001, 30512, 34426, 38706, 43453, 48620, 54318, 60496, 67271, 74585, 82567, 91147, 100462, 110436, 121211, 132699, 145054, 158170, 172209, 187056, 202873, 219530, 237198, 255726, 275290, 295724, 317204, 339543, 362925, 387138, 412367, 438384, 465370, 493075, 521686, 550926, 580983, 611560, 642843, 674514, 706763, 739247, 772157, 805134, 838369, 871483, 904675, 937545, 970297, 1002521, 1034423, 1065582, 1096213, 1125885, 1154823, 1182591, 1209424, 1234881, 1259213, 1281979, 1303442, 1323167, 1341430, 1357803, 1372580, 1385340, 1396395, 1405335, 1412490, 1417464, 1420604, 1421530, 1420604] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_11_12 :
    clebschGordanMultiplicity 11 12 0 = 73 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 11) (d := 12) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 76, 98, 129, 165, 212, 266, 336, 415, 515, 628, 766, 921, 1109, 1317, 1564, 1838, 2156, 2505, 2907, 3342, 3836, 4368, 4962, 5597, 6300, 7040, 7850, 8698, 9613, 10560, 11573, 12608, 13703, 14812, 15968, 17125, 18320, 19496, 20696, 21863, 23034, 24152, 25261, 26295, 27302, 28218, 29087, 29849, 30554, 31132, 31641, 32017, 32312, 32467, 32540, 32467] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_12_12 :
    clebschGordanMultiplicity 12 12 0 = 127 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 12) (d := 12) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 99, 131, 168, 217, 273, 347, 430, 537, 658, 808, 977, 1185, 1415, 1693, 2003, 2368, 2771, 3243, 3757, 4351, 4996, 5728, 6518, 7409, 8357, 9414, 10536, 11769, 13065, 14480, 15950, 17539, 19180, 20930, 22722, 24620, 26536, 28546, 30561, 32647, 34712, 36834, 38903, 41005, 43030, 45055, 46974, 48874, 50628, 52337, 53880, 55346, 56619, 57801, 58762, 59614, 60235, 60728, 60981, 61108, 60981] (by decide)]; decide

set_option maxRecDepth 2048 in
private lemma qcg_13_12 :
    clebschGordanMultiplicity 13 12 0 = 181 :=
  by rw [clebschGordan_eq_of_qBinom_cert (k := 13) (d := 12) rfl [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 100, 132, 170, 220, 278, 354, 441, 552, 680, 838, 1019, 1241, 1491, 1792, 2133, 2535, 2986, 3514, 4100, 4777, 5526, 6378, 7314, 8372, 9521, 10806, 12197, 13734, 15383, 17193, 19117, 21209, 23420, 25798, 28292, 30957, 33723, 36652, 39674, 42841, 46078, 49446, 52853, 56365, 59888, 63479, 67044, 70648, 74176, 77703, 81118, 84484, 87691, 90814, 93728, 96517, 99061, 101436, 103530, 105430, 107009, 108368, 109392, 110171, 110599, 110780, 110599] (by decide)]; decide

private lemma cg_seven_eq_r7Lit {n : ℕ} (hn : n ≤ 18) :
    clebschGordanMultiplicity 7 n 0 = coeffList r7Lit18 n := by
  interval_cases n
  · rw [clebschGordanMultiplicity_zero_deg]; rfl
  · rw [clebschGordanMultiplicity_one_deg_zero_mode (by omega)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_two_eq_r2Lit (by omega)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_three_eq_r3Lit (by omega)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_four_eq_r4Lit (by omega)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_five_eq_r5Lit (by omega)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_six_eq_r6Lit (by omega)]; rfl
  · rw [clebschGordanMultiplicity_eq_zero_of_odd_deg (by decide) (by decide)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_eight_eq_r8Lit (by omega)]; rfl
  · rw [clebschGordanMultiplicity_eq_zero_of_odd_deg (by decide) (by decide)]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_10_7]; rfl
  · rw [clebschGordanMultiplicity_eq_zero_of_odd_deg (by decide) (by decide)]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_12_7]; rfl
  · rw [clebschGordanMultiplicity_eq_zero_of_odd_deg (by decide) (by decide)]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_14_7]; rfl
  · rw [clebschGordanMultiplicity_eq_zero_of_odd_deg (by decide) (by decide)]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_16_7]; rfl
  · rw [clebschGordanMultiplicity_eq_zero_of_odd_deg (by decide) (by decide)]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_18_7]; rfl

private lemma cg_nine_eq_r9Lit {n : ℕ} (hn : n ≤ 18) :
    clebschGordanMultiplicity 9 n 0 = coeffList r9Lit18 n := by
  interval_cases n
  · rw [clebschGordanMultiplicity_zero_deg]; rfl
  · rw [clebschGordanMultiplicity_one_deg_zero_mode (by omega)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_two_eq_r2Lit (by omega)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_three_eq_r3Lit (by omega)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_four_eq_r4Lit (by omega)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_five_eq_r5Lit (by omega)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_six_eq_r6Lit (by omega)]; rfl
  · rw [clebschGordanMultiplicity_eq_zero_of_odd_deg (by decide) (by decide)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_eight_eq_r8Lit (by omega)]; rfl
  · rw [clebschGordanMultiplicity_eq_zero_of_odd_deg (by decide) (by decide)]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_10_9]; rfl
  · rw [clebschGordanMultiplicity_eq_zero_of_odd_deg (by decide) (by decide)]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_12_9]; rfl
  · rw [clebschGordanMultiplicity_eq_zero_of_odd_deg (by decide) (by decide)]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_14_9]; rfl
  · rw [clebschGordanMultiplicity_eq_zero_of_odd_deg (by decide) (by decide)]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_16_9]; rfl
  · rw [clebschGordanMultiplicity_eq_zero_of_odd_deg (by decide) (by decide)]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_18_9]; rfl

private lemma cg_ten_eq_r10Lit {n : ℕ} (hn : n ≤ 23) :
    clebschGordanMultiplicity 10 n 0 = coeffList r10Lit23 n := by
  interval_cases n
  · rw [clebschGordanMultiplicity_zero_deg]; rfl
  · rw [clebschGordanMultiplicity_one_deg_zero_mode (by omega)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_two_eq_r2Lit (by omega)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_three_eq_r3Lit (by omega)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_four_eq_r4Lit (by omega)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_five_eq_r5Lit (by omega)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_six_eq_r6Lit (by omega)]; rfl
  · rw [qcg_10_7]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_eight_eq_r8Lit (by omega)]; rfl
  · rw [qcg_10_9]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_10_10]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_11_10]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_12_10]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_13_10]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_14_10]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_15_10]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_16_10]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_17_10]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_18_10]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_19_10]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_20_10]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_21_10]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_22_10]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_23_10]; rfl

private lemma cg_twelve_eq_r12Lit {n : ℕ} (hn : n ≤ 13) :
    clebschGordanMultiplicity 12 n 0 = coeffList r12Lit13 n := by
  interval_cases n
  · rw [clebschGordanMultiplicity_zero_deg]; rfl
  · rw [clebschGordanMultiplicity_one_deg_zero_mode (by omega)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_two_eq_r2Lit (by omega)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_three_eq_r3Lit (by omega)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_four_eq_r4Lit (by omega)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_five_eq_r5Lit (by omega)]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_six_eq_r6Lit (by omega)]; rfl
  · rw [qcg_12_7]; rfl
  · rw [clebschGordanMultiplicity_comm, cg_eight_eq_r8Lit (by omega)]; rfl
  · rw [qcg_12_9]; rfl
  · rw [qcg_12_10]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_11_12]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_12_12]; rfl
  · rw [clebschGordanMultiplicity_comm, qcg_13_12]; rfl

/-- Computable table `[r_k(0), ..., r_k(12)]` for `1 ≤ k ≤ 23` assembled via Hermite reciprocity. -/
private def rRowUpTo12 (k : ℕ) : List ℤ :=
  [1, 0, coeffList r2Lit119 k, coeffList r3Lit119 k, coeffList r4Lit119 k,
   coeffList r5Lit119 k, coeffList r6Lit119 k,
   if k ≤ 18 then coeffList r7Lit18 k else 0,
   coeffList r8Lit119 k,
   if k ≤ 18 then coeffList r9Lit18 k else 0,
   coeffList r10Lit23 k,
   0,
   if k ≤ 13 then coeffList r12Lit13 k else 0]

private lemma coeffList_rRowUpTo12_eq {k N : ℕ} (hk1 : 1 ≤ k) (hk23 : k ≤ 23)
    (hcase : (N = 10 ∧ k ≤ 18) ∨ (N = 10 ∧ k % 2 = 1) ∨ (N = 12 ∧ k ≤ 13 ∧ k % 2 = 1)) :
    ∀ n ≤ N, coeffList (rRowUpTo12 k) n = clebschGordanMultiplicity k n 0 := by
  intro n hn
  have hN12 : N ≤ 12 := by omega
  have hn12 : n ≤ 12 := hn.trans hN12
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  · simp [rRowUpTo12, coeffList, clebschGordanMultiplicity_zero_deg]
  · simp [rRowUpTo12, coeffList, clebschGordanMultiplicity_one_deg_zero_mode hk1]
  · simp only [rRowUpTo12, coeffList]; rw [clebschGordanMultiplicity_comm, cg_two_eq_r2Lit (by omega)]
  · simp only [rRowUpTo12, coeffList]; rw [clebschGordanMultiplicity_comm, cg_three_eq_r3Lit (by omega)]
  · simp only [rRowUpTo12, coeffList]; rw [clebschGordanMultiplicity_comm, cg_four_eq_r4Lit (by omega)]
  · simp only [rRowUpTo12, coeffList]; rw [clebschGordanMultiplicity_comm, cg_five_eq_r5Lit (by omega)]
  · simp only [rRowUpTo12, coeffList]; rw [clebschGordanMultiplicity_comm, cg_six_eq_r6Lit (by omega)]
  · simp only [rRowUpTo12, coeffList]
    by_cases hk18 : k ≤ 18
    · simp only [hk18, ↓reduceIte]; rw [clebschGordanMultiplicity_comm, cg_seven_eq_r7Lit hk18]
    · simp only [hk18, ↓reduceIte]
      have hodd : Odd k := Nat.odd_iff.mpr (by omega)
      rw [clebschGordanMultiplicity_eq_zero_of_odd_deg hodd (by decide)]
  · simp only [rRowUpTo12, coeffList]; rw [clebschGordanMultiplicity_comm, cg_eight_eq_r8Lit (by omega)]
  · simp only [rRowUpTo12, coeffList]
    by_cases hk18 : k ≤ 18
    · simp only [hk18, ↓reduceIte]; rw [clebschGordanMultiplicity_comm, cg_nine_eq_r9Lit hk18]
    · simp only [hk18, ↓reduceIte]
      have hodd : Odd k := Nat.odd_iff.mpr (by omega)
      rw [clebschGordanMultiplicity_eq_zero_of_odd_deg hodd (by decide)]
  · simp only [rRowUpTo12, coeffList]; rw [clebschGordanMultiplicity_comm, cg_ten_eq_r10Lit hk23]
  · have h11 : 11 ≤ N := hn
    have hodd : Odd k := Nat.odd_iff.mpr (by omega)
    simp only [rRowUpTo12, coeffList]
    rw [clebschGordanMultiplicity_eq_zero_of_odd_deg hodd (by decide)]
  · have h12 : 12 ≤ N := hn
    have hk13 : k ≤ 13 := by omega
    simp only [rRowUpTo12, coeffList, hk13, ↓reduceIte]
    rw [clebschGordanMultiplicity_comm, cg_twelve_eq_r12Lit hk13]
  · omega

/-- Exact closed polynomial formula for `newtonLogCoeff r 8` when `r 0 = 1` and `r 1 = 0`. -/
private def c8Closed (r2 r3 r4 r5 r6 r8 : ℤ) : ℤ :=
  let c2 := 2 * r2
  let c3 := 3 * r3
  let c4 := 4 * r4 - 2 * r2 * r2
  let c5 := 5 * r5 - 5 * r2 * r3
  let c6 := 6 * r6 - 6 * r2 * r4 - 3 * r3 * r3 + 2 * r2 * r2 * r2
  8 * r8 - c2 * r6 - c3 * r5 - c4 * r4 - c5 * r3 - c6 * r2

private lemma newtonLogCoeff_eight_eq_c8Closed (r : ℕ → ℤ) (hr1 : r 1 = 0) :
    newtonLogCoeff r 8 = c8Closed (r 2) (r 3) (r 4) (r 5) (r 6) (r 8) := by
  have c1 : newtonLogCoeff r 1 = 0 := by
    rw [newtonLogCoeff_succ]; simp [hr1]
  have c2 : newtonLogCoeff r 2 = 2 * r 2 := by
    rw [newtonLogCoeff_succ]; simp [c1, hr1]
  have c3 : newtonLogCoeff r 3 = 3 * r 3 := by
    rw [newtonLogCoeff_succ]; simp [Finset.sum_range_succ, c1, c2, hr1]
  have c4 : newtonLogCoeff r 4 = 4 * r 4 - 2 * r 2 * r 2 := by
    rw [newtonLogCoeff_succ]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [Nat.reduceAdd, Nat.reduceSub, c1, c2, c3, hr1]; ring
  have c5 : newtonLogCoeff r 5 = 5 * r 5 - 5 * r 2 * r 3 := by
    rw [newtonLogCoeff_succ]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [Nat.reduceAdd, Nat.reduceSub, c1, c2, c3, c4, hr1]; ring
  have c6 : newtonLogCoeff r 6 =
      6 * r 6 - 6 * r 2 * r 4 - 3 * r 3 * r 3 + 2 * r 2 * r 2 * r 2 := by
    rw [newtonLogCoeff_succ]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [Nat.reduceAdd, Nat.reduceSub, c1, c2, c3, c4, c5, hr1]; ring
  rw [newtonLogCoeff_succ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [Nat.reduceAdd, Nat.reduceSub, c1, c2, c3, c4, c5, c6, hr1]
  dsimp [c8Closed]; ring


private lemma coeffList_addList : ∀ (p q : List ℤ) (n : ℕ),
    coeffList (addList p q) n = coeffList p n + coeffList q n
  | [], q, n => by simp [addList, coeffList]
  | a :: as, [], n => by cases n <;> simp [addList, coeffList]
  | a :: as, b :: bs, 0 => by simp [addList, coeffList]
  | a :: as, b :: bs, n + 1 => coeffList_addList as bs n

private lemma coeffList_scaleList : ∀ (c : ℤ) (p : List ℤ) (n : ℕ),
    coeffList (scaleList c p) n = c * coeffList p n
  | c, [], n => by simp [scaleList, coeffList]
  | c, a :: as, 0 => by simp [scaleList, coeffList]
  | c, a :: as, n + 1 => coeffList_scaleList c as n

private lemma coeffList_mulList : ∀ (p q : List ℤ) (n : ℕ),
    coeffList (mulList p q) n = ∑ j ∈ Finset.range (n + 1), coeffList p j * coeffList q (n - j)
  | [], q, n => by simp [mulList, coeffList]
  | c :: cs, q, 0 => by
    by_cases hc : c = 0 <;> simp [mulList, hc, coeffList_addList, coeffList_scaleList, coeffList]
  | c :: cs, q, n + 1 => by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, coeffList]
    by_cases hc : c = 0
    · simp only [mulList, hc, ↓reduceIte, coeffList, zero_mul, add_zero]
      exact coeffList_mulList cs q n
    · simp only [mulList, hc, ↓reduceIte, coeffList_addList, coeffList_scaleList, coeffList]
      rw [coeffList_mulList cs q n, add_comm]

private lemma coeffList_map_range (f : ℕ → ℤ) :
    ∀ (M n : ℕ), n < M → coeffList ((List.range M).map f) n = f n
  | 0, n, hn => absurd hn (Nat.not_lt_zero _)
  | M + 1, n, hn => by
    rw [List.range_succ, List.map_append, List.map_singleton, coeffList_append_singleton,
      List.length_map, List.length_range]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | rfl
    · simp [hlt, coeffList_map_range f M n hlt]
    · simp

private lemma newtonLogCoeff_eq_of_mulList_cert {r : ℕ → ℤ} (hr0 : r 0 = 1)
    (rList cList : List ℤ) (N : ℕ)
    (hr : ∀ n ≤ N, coeffList rList n = r n)
    (hc0 : coeffList cList 0 = 0)
    (hcert : (mulList cList rList).take (N + 1) =
      (List.range (N + 1)).map (fun (n : ℕ) => (n : ℤ) * coeffList rList n)) :
    ∀ n ≤ N, newtonLogCoeff r n = coeffList cList n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => rw [newtonLogCoeff_zero, hc0]
    | succ M =>
      have hlt : M + 1 < N + 1 := Nat.lt_succ_of_le hn
      have hmul : coeffList (mulList cList rList) (M + 1) = ((M + 1 : ℕ) : ℤ) * r (M + 1) := by
        rw [← coeffList_take _ (N + 1) (M + 1) hlt, hcert,
          coeffList_map_range _ (N + 1) (M + 1) hlt, hr (M + 1) hn]
      rw [coeffList_mulList, Finset.sum_range_succ, Nat.sub_self, hr 0 (Nat.zero_le N), hr0,
        mul_one, Finset.sum_range_succ', hc0, zero_mul, add_zero] at hmul
      have hsum_eq : ∑ m ∈ Finset.range M, coeffList cList (m + 1) * coeffList rList (M + 1 - (m + 1)) =
          ∑ m ∈ Finset.range M, newtonLogCoeff r (m + 1) * r (M - m) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        have hsub : M + 1 - (m + 1) = M - m := Nat.succ_sub_succ M m
        rw [hsub, ← ih (m + 1) (by omega) (by omega), hr (M - m) (by omega)]
      rw [hsum_eq] at hmul
      rw [newtonLogCoeff_succ]
      linarith

private def c7Lit18 : List ℤ := [0, 0, 0, 0, 4, 0, 0, 0, 28, 0, 0, 0, 76, 0, 56, 0, 60, 0, 162]
private def c8Lit42 : List ℤ := [0, 0, 2, 3, 6, 5, 11, 7, 14, 12, 17, 0, 15, 0, 9, 8, -2, -17, 2, -19, 1, 10, 2, 0, 23, 30, 28, 39, 41, 29, 26, 0, -2, -30, -49, -58, -66, -74, -55, -36, 9, 41, 102]
private def c9Lit14 : List ℤ := [0, 0, 0, 0, 8, 0, 0, 0, 48, 0, 50, 0, 176, 0, 238]
private def c10Lit12 : List ℤ := [0, 0, 2, 0, 6, 0, 26, 0, 46, 45, 82, 88, 174]
private def c12Lit12 : List ℤ := [0, 0, 2, 3, 10, 10, 29, 35, 66, 84, 152, 165, 265]
private def c11Lit12 : List ℤ := [0, 0, 0, 0, 8, 0, 0, 0, 88, 0, 130, 0, 596]
private def c13Lit12 : List ℤ := [0, 0, 0, 0, 8, 0, 0, 0, 160, 0, 330, 0, 1676]
private def c14Lit10 : List ℤ := [0, 0, 2, 0, 10, 0, 44, 28, 154, 207, 522]
private def c15Lit10 : List ℤ := [0, 0, 0, 0, 12, 0, 6, 0, 252, 0, 770]
private def c16Lit10 : List ℤ := [0, 0, 2, 3, 10, 15, 59, 84, 234, 453, 937]
private def c17Lit10 : List ℤ := [0, 0, 0, 0, 12, 0, 6, 0, 396, 0, 1570]
private def c18Lit10 : List ℤ := [0, 0, 2, 0, 14, 5, 74, 84, 406, 747, 2117]
private def c19Lit10 : List ℤ := [0, 0, 0, 0, 12, 0, 12, 0, 604, 0, 2950]
private def c21Lit10 : List ℤ := [0, 0, 0, 0, 16, 0, 18, 0, 872, 0, 5350]
private def c23Lit10 : List ℤ := [0, 0, 0, 0, 16, 0, 24, 0, 1248, 0, 9100]

private def checkNewtonCert (rList cList : List ℤ) (N k : ℕ) : Bool :=
  (coeffList cList 0 == 0) &&
  ((mulList cList (rList.take (N + 1))).take (N + 1) ==
    (List.range (N + 1)).map (fun (n : ℕ) => (n : ℤ) * coeffList (rList.take (N + 1)) n)) &&
  (2 * (univDenomDeg k : ℤ) - ((k : ℤ) + 1) < coeffList cList N)

private lemma newtonLogCoeff_gt_of_checkNewtonCert
    (rList cList : List ℤ) (N k : ℕ)
    (hr : ∀ n ≤ N, coeffList rList n = clebschGordanMultiplicity k n 0)
    (hchk : checkNewtonCert rList cList N k = true) :
    2 * (univDenomDeg k : ℤ) - ((k : ℤ) + 1) <
      newtonLogCoeff (fun n => clebschGordanMultiplicity k n 0) N := by
  unfold checkNewtonCert at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨hc0, hmul⟩, hgt⟩ := hchk
  have hr_take : ∀ n ≤ N, coeffList (rList.take (N + 1)) n = clebschGordanMultiplicity k n 0 :=
    fun n hn => by rw [coeffList_take rList (N + 1) n (Nat.lt_succ_of_le hn), hr n hn]
  have heq := newtonLogCoeff_eq_of_mulList_cert (r := fun n => clebschGordanMultiplicity k n 0)
    (clebschGordanMultiplicity_zero_deg k 0) (rList.take (N + 1)) cList N hr_take hc0 hmul N le_rfl
  rwa [heq]

private def checkC8Range : Bool :=
  ((List.range 120).filter (fun k => decide (20 ≤ k ∧ k ≠ 21 ∧ k ≠ 23))).all fun k =>
    2 * (univDenomDeg k : ℤ) - ((k : ℤ) + 1) <
      c8Closed (coeffList r2Lit119 k) (coeffList r3Lit119 k) (coeffList r4Lit119 k)
        (coeffList r5Lit119 k) (coeffList r6Lit119 k) (coeffList r8Lit119 k)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private lemma checkC8Range_true : checkC8Range = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private lemma exists_newtonLogCoeff_gt_of_le_119 {k : ℕ} (hk7 : 7 ≤ k) (hk119 : k ≤ 119) :
    ∃ N : ℕ, 1 ≤ N ∧
      2 * (univDenomDeg k : ℤ) - ((k : ℤ) + 1) <
        newtonLogCoeff (fun n => clebschGordanMultiplicity k n 0) N := by
  by_cases h7 : k = 7
  · subst h7; exact ⟨18, by omega, newtonLogCoeff_gt_of_checkNewtonCert r7Lit18 c7Lit18 18 7
      (fun n hn => (cg_seven_eq_r7Lit hn).symm) (by decide)⟩
  by_cases h8 : k = 8
  · subst h8; exact ⟨42, by omega, newtonLogCoeff_gt_of_checkNewtonCert r8Lit119 c8Lit42 42 8
      (fun n hn => (cg_eight_eq_r8Lit (by omega)).symm) (by decide)⟩
  by_cases h9 : k = 9
  · subst h9; exact ⟨14, by omega, newtonLogCoeff_gt_of_checkNewtonCert r9Lit18 c9Lit14 14 9
      (fun n hn => (cg_nine_eq_r9Lit (by omega)).symm) (by decide)⟩
  by_cases h10 : k = 10
  · subst h10; exact ⟨12, by omega, newtonLogCoeff_gt_of_checkNewtonCert r10Lit23 c10Lit12 12 10
      (fun n hn => (cg_ten_eq_r10Lit (by omega)).symm) (by decide)⟩
  by_cases h11 : k = 11
  · subst h11; exact ⟨12, by omega, newtonLogCoeff_gt_of_checkNewtonCert (rRowUpTo12 11) c11Lit12 12 11
      (coeffList_rRowUpTo12_eq (by omega) (by omega) (Or.inr (Or.inr ⟨rfl, by omega, rfl⟩))) (by decide)⟩
  by_cases h12 : k = 12
  · subst h12; exact ⟨12, by omega, newtonLogCoeff_gt_of_checkNewtonCert r12Lit13 c12Lit12 12 12
      (fun n hn => (cg_twelve_eq_r12Lit (by omega)).symm) (by decide)⟩
  by_cases h13 : k = 13
  · subst h13; exact ⟨12, by omega, newtonLogCoeff_gt_of_checkNewtonCert (rRowUpTo12 13) c13Lit12 12 13
      (coeffList_rRowUpTo12_eq (by omega) (by omega) (Or.inr (Or.inr ⟨rfl, by omega, rfl⟩))) (by decide)⟩
  by_cases h14 : k = 14
  · subst h14; exact ⟨10, by omega, newtonLogCoeff_gt_of_checkNewtonCert (rRowUpTo12 14) c14Lit10 10 14
      (coeffList_rRowUpTo12_eq (by omega) (by omega) (Or.inl ⟨rfl, by omega⟩)) (by decide)⟩
  by_cases h15 : k = 15
  · subst h15; exact ⟨10, by omega, newtonLogCoeff_gt_of_checkNewtonCert (rRowUpTo12 15) c15Lit10 10 15
      (coeffList_rRowUpTo12_eq (by omega) (by omega) (Or.inl ⟨rfl, by omega⟩)) (by decide)⟩
  by_cases h16 : k = 16
  · subst h16; exact ⟨10, by omega, newtonLogCoeff_gt_of_checkNewtonCert (rRowUpTo12 16) c16Lit10 10 16
      (coeffList_rRowUpTo12_eq (by omega) (by omega) (Or.inl ⟨rfl, by omega⟩)) (by decide)⟩
  by_cases h17 : k = 17
  · subst h17; exact ⟨10, by omega, newtonLogCoeff_gt_of_checkNewtonCert (rRowUpTo12 17) c17Lit10 10 17
      (coeffList_rRowUpTo12_eq (by omega) (by omega) (Or.inl ⟨rfl, by omega⟩)) (by decide)⟩
  by_cases h18 : k = 18
  · subst h18; exact ⟨10, by omega, newtonLogCoeff_gt_of_checkNewtonCert (rRowUpTo12 18) c18Lit10 10 18
      (coeffList_rRowUpTo12_eq (by omega) (by omega) (Or.inl ⟨rfl, by omega⟩)) (by decide)⟩
  by_cases h19 : k = 19
  · subst h19; exact ⟨10, by omega, newtonLogCoeff_gt_of_checkNewtonCert (rRowUpTo12 19) c19Lit10 10 19
      (coeffList_rRowUpTo12_eq (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide)⟩
  by_cases h21 : k = 21
  · subst h21; exact ⟨10, by omega, newtonLogCoeff_gt_of_checkNewtonCert (rRowUpTo12 21) c21Lit10 10 21
      (coeffList_rRowUpTo12_eq (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide)⟩
  by_cases h23 : k = 23
  · subst h23; exact ⟨10, by omega, newtonLogCoeff_gt_of_checkNewtonCert (rRowUpTo12 23) c23Lit10 10 23
      (coeffList_rRowUpTo12_eq (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl⟩))) (by decide)⟩
  refine ⟨8, by omega, ?_⟩
  have hchk := checkC8Range_true
  unfold checkC8Range at hchk
  simp only [List.all_eq_true, decide_eq_true_eq] at hchk
  have hmem : k ∈ (List.range 120).filter (fun m => decide (20 ≤ m ∧ m ≠ 21 ∧ m ≠ 23)) := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]; omega
  have hk_gt := hchk k hmem
  rw [newtonLogCoeff_eight_eq_c8Closed _
    (clebschGordanMultiplicity_one_deg_zero_mode (by omega))]
  rw [clebschGordanMultiplicity_comm k 2, cg_two_eq_r2Lit hk119,
    clebschGordanMultiplicity_comm k 3, cg_three_eq_r3Lit hk119,
    clebschGordanMultiplicity_comm k 4, cg_four_eq_r4Lit hk119,
    clebschGordanMultiplicity_comm k 5, cg_five_eq_r5Lit hk119,
    clebschGordanMultiplicity_comm k 6, cg_six_eq_r6Lit hk119,
    clebschGordanMultiplicity_comm k 8, cg_eight_eq_r8Lit hk119]
  exact hk_gt


/-! ### Analytic 5-Simplex Lower Bound for All `k ≥ 120` -/

private def invOneSubPowSeq (d : ℕ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n / d + 1), f (n - j * d)

private lemma invOneSubPowSeq_sub {d : ℕ} (hd : 1 ≤ d) (f : ℕ → ℤ) (n : ℕ) :
    invOneSubPowSeq d f n - (if d ≤ n then invOneSubPowSeq d f (n - d) else 0) = f n := by
  unfold invOneSubPowSeq
  by_cases hle : d ≤ n
  · simp only [hle, ↓reduceIte]
    have hdiv : n / d = (n - d) / d + 1 := Nat.div_eq_sub_div (by omega) hle
    rw [hdiv, Finset.sum_range_succ']
    simp only [Nat.zero_mul, Nat.sub_zero]
    have htail : ∑ k ∈ Finset.range ((n - d) / d + 1), f (n - (k + 1) * d) =
        ∑ k ∈ Finset.range ((n - d) / d + 1), f (n - d - k * d) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; rw [Nat.succ_mul]; omega
    rw [htail]; ring
  · simp only [hle, ↓reduceIte, sub_zero]
    have hdiv0 : n / d = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv0]; simp

private lemma foldl_invOneSubPowSeq_eq_clebschGordan {k : ℕ} (num : List ℤ) (exps : List ℕ)
    (hexps : ∀ d ∈ exps, 1 ≤ d)
    (hclear : ∀ X : ℂ, ‖X‖ < 1 →
      (exps.map fun d => (1 : ℂ) - X ^ d).prod * hankelModeSeries k 0 X = evalList num X) :
    ∀ n : ℕ, exps.foldl (fun f d => invOneSubPowSeq d f) (coeffList num) n =
      clebschGordanMultiplicity k n 0 := by
  have hfold_series : ∀ (L : List ℕ), (∀ d ∈ L, 1 ≤ d) →
      ∀ (g : ℕ → ℤ), (∃ (C M : ℕ), ∀ n : ℕ, |(g n : ℝ)| ≤ (C : ℝ) * (n + 1 : ℝ) ^ M) →
        (∃ (C' M' : ℕ), ∀ n : ℕ,
          |(L.foldl (fun f d => invOneSubPowSeq d f) g n : ℝ)| ≤ (C' : ℝ) * (n + 1 : ℝ) ^ M') ∧
        ∀ X : ℂ, ‖X‖ < 1 →
          (L.map fun d => (1 : ℂ) - X ^ d).prod *
            (∑' n : ℕ, (L.foldl (fun f d => invOneSubPowSeq d f) g n : ℂ) * X ^ n) =
            ∑' n : ℕ, (g n : ℂ) * X ^ n := by
    intro L
    induction L with
    | nil =>
      intro _ g hg
      exact ⟨hg, fun X _ => by simp⟩
    | cons d ds ih =>
      intro hL g hg
      have hd1 : 1 ≤ d := hL d List.mem_cons_self
      have hds : ∀ e ∈ ds, 1 ≤ e := fun e he => hL e (List.mem_cons_of_mem d he)
      obtain ⟨C, M, hCM⟩ := hg
      let g₁ : ℕ → ℤ := invOneSubPowSeq d g
      have hg₁_poly : ∃ (C₁ M₁ : ℕ), ∀ n : ℕ, |(g₁ n : ℝ)| ≤ (C₁ : ℝ) * (n + 1 : ℝ) ^ M₁ := by
        refine ⟨C, M + 1, fun n => ?_⟩
        dsimp [g₁, invOneSubPowSeq]
        push_cast
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ j ∈ Finset.range (n / d + 1),
            |(g (n - j * d) : ℝ)| ≤ (C : ℝ) * (n + 1 : ℝ) ^ M := fun j _ =>
          (hCM (n - j * d)).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity)
              (by exact_mod_cast Nat.add_le_add_right (Nat.sub_le n (j * d)) 1) M)
            (Nat.cast_nonneg C))
        calc ∑ j ∈ Finset.range (n / d + 1), |(g (n - j * d) : ℝ)|
            ≤ ∑ _j ∈ Finset.range (n / d + 1), (C : ℝ) * (n + 1 : ℝ) ^ M :=
              Finset.sum_le_sum hterm
          _ = ((n / d + 1 : ℕ) : ℝ) * ((C : ℝ) * (n + 1 : ℝ) ^ M) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (n + 1 : ℝ) * ((C : ℝ) * (n + 1 : ℝ) ^ M) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast Nat.add_le_add_right (Nat.div_le_self n d) 1
          _ = (C : ℝ) * (n + 1 : ℝ) ^ (M + 1) := by rw [pow_succ]; ring
      obtain ⟨hpoly_ds, heq_ds⟩ := ih hds g₁ hg₁_poly
      refine ⟨hpoly_ds, fun X hX => ?_⟩
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      dsimp [g₁] at heq_ds
      rw [mul_assoc, heq_ds X hX]
      obtain ⟨C₁, M₁, hCM₁⟩ := hg₁_poly
      have hsum_g₁ : Summable (fun n : ℕ => (g₁ n : ℂ) * X ^ n) := by
        have hdom := (summable_pow_succ_mul_pow M₁ (norm_nonneg X) hX).mul_left (C₁ : ℝ)
        refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom)
        rw [norm_mul, norm_pow, Complex.norm_intCast, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hCM₁ n) (by positivity)
      have hsum_shift : Summable (fun n : ℕ =>
          ((if d ≤ n then g₁ (n - d) else 0 : ℤ) : ℂ) * X ^ n) := by
        have h1 : Summable (fun m : ℕ => X ^ d * ((g₁ m : ℂ) * X ^ m)) := hsum_g₁.mul_left (X ^ d)
        have h2 : Summable (fun m : ℕ =>
            ((if d ≤ m + d then g₁ (m + d - d) else 0 : ℤ) : ℂ) * X ^ (m + d)) := by
          refine h1.congr fun m => ?_
          have hle : d ≤ m + d := Nat.le_add_left d m
          simp only [hle, ↓reduceIte, Nat.add_sub_cancel, pow_add]; ring
        exact (summable_nat_add_iff d).mp h2
      have hshift_eq : X ^ d * (∑' n : ℕ, (g₁ n : ℂ) * X ^ n) =
          ∑' n : ℕ, ((if d ≤ n then g₁ (n - d) else 0 : ℤ) : ℂ) * X ^ n := by
        have hsp := hsum_shift.sum_add_tsum_nat_add d
        have hpref0 : ∑ i ∈ Finset.range d,
            ((if d ≤ i then g₁ (i - d) else 0 : ℤ) : ℂ) * X ^ i = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have : ¬ (d ≤ i) := not_le.mpr (Finset.mem_range.mp hi)
            simp [this]
        rw [hpref0, zero_add] at hsp
        rw [← hsp, ← tsum_mul_left]
        congr 1; ext m
        have hle : d ≤ m + d := Nat.le_add_left d m
        simp only [hle, ↓reduceIte, Nat.add_sub_cancel, pow_add]; ring
      rw [sub_mul, one_mul, hshift_eq, ← hsum_g₁.tsum_sub hsum_shift]
      congr 1; ext n
      have hsub := invOneSubPowSeq_sub hd1 g n
      dsimp [g₁]
      rw [← sub_mul, ← Int.cast_sub, hsub]
  have hnum_poly : ∃ (C M : ℕ), ∀ n : ℕ, |(coeffList num n : ℝ)| ≤ (C : ℝ) * (n + 1 : ℝ) ^ M := by
    have hcoeff_le_sum : ∀ (p : List ℤ) (n : ℕ),
        |(coeffList p n : ℝ)| ≤ (((p.map fun c => c.natAbs).sum : ℕ) : ℝ) := by
      intro p
      induction p with
      | nil => intro n; simp [coeffList]
      | cons c cs ih =>
        intro n
        cases n with
        | zero =>
          have hcs0 : (0 : ℝ) ≤ (((cs.map fun x => x.natAbs).sum : ℕ) : ℝ) := Nat.cast_nonneg _
          simp only [coeffList, List.map_cons, List.sum_cons]
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, Nat.cast_add]
          linarith
        | succ n =>
          have hc0 : (0 : ℝ) ≤ (c.natAbs : ℝ) := Nat.cast_nonneg _
          have hrec := ih n
          simp only [coeffList, List.map_cons, List.sum_cons]
          rw [Nat.cast_add]
          linarith
    refine ⟨((num.map fun c => c.natAbs).sum) + 1, 0, fun n => ?_⟩
    rw [pow_zero, mul_one, Nat.cast_add, Nat.cast_one]
    linarith [hcoeff_le_sum num n]
  obtain ⟨⟨C', M', hCM'⟩, heq⟩ := hfold_series exps hexps (coeffList num) hnum_poly
  set f_res := exps.foldl (fun f d => invOneSubPowSeq d f) (coeffList num)
  have hsum_num : ∀ X : ℂ, evalList num X = ∑' n : ℕ, (coeffList num n : ℂ) * X ^ n := by
    intro X
    rw [evalList_eq_sum_range, tsum_eq_sum (s := Finset.range num.length)]
    intro n hn; rw [Finset.mem_range, not_lt] at hn
    rw [coeffList_eq_zero_of_le _ hn]; simp
  have heq_on_ball : ∀ X : ℂ, ‖X‖ < 1 →
      (∑' n : ℕ, (f_res n : ℂ) * X ^ n) = hankelModeSeries k 0 X := by
    intro X hX
    apply mul_left_cancel₀ (a := (exps.map fun d => (1 : ℂ) - X ^ d).prod)
    · clear * - hexps hX
      induction exps with
      | nil => simp
      | cons d ds ih =>
        simp only [List.map_cons, List.prod_cons]
        refine mul_ne_zero ?_ (ih fun e he => hexps e (List.mem_cons_of_mem d he))
        intro h0
        have h1 : X ^ d = 1 := by linear_combination -h0
        have hn1 : ‖X ^ d‖ = 1 := by rw [h1, norm_one]
        rw [norm_pow] at hn1
        have hd1 := hexps d List.mem_cons_self
        have : ‖X‖ ^ d < 1 := pow_lt_one₀ (norm_nonneg X) hX (by omega)
        linarith
    · rw [heq X hX, hclear X hX, hsum_num X]
  intro N
  have ha0 := coeff_eq_zero_of_tsum_bound
    (a := fun n => ((f_res n - clebschGordanMultiplicity k n 0 : ℤ) : ℂ))
    (fun X hX => by
      have hs1 : Summable (fun n : ℕ => (f_res n : ℂ) * X ^ n) := by
        have hdom := (summable_pow_succ_mul_pow M' (norm_nonneg X) (by linarith)).mul_left (C' : ℝ)
        refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom)
        rw [norm_mul, norm_pow, Complex.norm_intCast, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hCM' n) (by positivity)
      have hs2 := summable_hankelModeSeries k 0 (X := X) (by linarith)
      exact (hs1.sub hs2).congr fun n => by push_cast; ring)
    (C := 0) (N := N)
    (fun X hX => by
      have hs1 : Summable (fun n : ℕ => (f_res n : ℂ) * X ^ n) := by
        have hdom := (summable_pow_succ_mul_pow M' (norm_nonneg X) (by linarith)).mul_left (C' : ℝ)
        refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom)
        rw [norm_mul, norm_pow, Complex.norm_intCast, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hCM' n) (by positivity)
      have hs2 := summable_hankelModeSeries k 0 (X := X) (by linarith)
      have hdiff : (∑' n : ℕ, ((f_res n - clebschGordanMultiplicity k n 0 : ℤ) : ℂ) * X ^ n) =
          (∑' n : ℕ, (f_res n : ℂ) * X ^ n) - hankelModeSeries k 0 X := by
        unfold hankelModeSeries
        rw [← hs1.tsum_sub hs2]
        congr 1; ext n; push_cast; ring
      rw [hdiff, heq_on_ball X (by linarith), sub_self, norm_zero, zero_mul])
    N le_rfl
  have hz : f_res N - clebschGordanMultiplicity k N 0 = 0 := by exact_mod_cast ha0
  omega

private lemma invOneSubPowSeq_nonneg (d : ℕ) {g : ℕ → ℤ} (hg : ∀ m, 0 ≤ g m) :
    ∀ n, 0 ≤ invOneSubPowSeq d g n :=
  fun _ => Finset.sum_nonneg fun _ _ => hg _

private lemma invOneSubPowSeq_le_mul {d N : ℕ} {g : ℕ → ℤ} {B : ℤ} (hB : 0 ≤ B)
    (hg : ∀ m ≤ N, g m ≤ B) :
    ∀ n ≤ N, invOneSubPowSeq d g n ≤ ((N / d + 1 : ℕ) : ℤ) * B := by
  intro n hn
  unfold invOneSubPowSeq
  calc ∑ j ∈ Finset.range (n / d + 1), g (n - j * d)
      ≤ ∑ _j ∈ Finset.range (n / d + 1), B :=
        Finset.sum_le_sum fun j _ => hg (n - j * d) ((Nat.sub_le _ _).trans hn)
    _ = ((n / d + 1 : ℕ) : ℤ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((N / d + 1 : ℕ) : ℤ) * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        exact_mod_cast Nat.add_le_add_right (Nat.div_le_div_right hn) 1

private lemma sum_choose_hockey_stick (r : ℕ) :
    ∀ T : ℕ, (∑ t ∈ Finset.range (T + 1), (Nat.choose (t + r) r : ℤ)) =
      (Nat.choose (T + (r + 1)) (r + 1) : ℤ)
  | 0 => by simp
  | T + 1 => by
    rw [Finset.sum_range_succ, sum_choose_hockey_stick r T]
    have h1 : T + 1 + (r + 1) = (T + 1 + r) + 1 := by omega
    have h2 : T + (r + 1) = T + 1 + r := by omega
    rw [h1, h2, Nat.choose_succ_succ (T + 1 + r) r, Nat.cast_add, add_comm]

private lemma invOneSubPowSeq_choose_ge {d r : ℕ} (hd1 : 1 ≤ d) (hd7 : d ≤ 7)
    {g : ℕ → ℤ} (hg_nn : ∀ m, 0 ≤ g m)
    (hg_lb : ∀ t : ℕ, ∀ m : ℕ, 8 + 7 * t ≤ m → (Nat.choose (t + r) r : ℤ) ≤ g m) :
    ∀ T : ℕ, ∀ n : ℕ, 8 + 7 * T ≤ n →
      (Nat.choose (T + (r + 1)) (r + 1) : ℤ) ≤ invOneSubPowSeq d g n := by
  intro T n hn
  unfold invOneSubPowSeq
  have hsub : Finset.range (T + 1) ⊆ Finset.range (n / d + 1) := by
    refine Finset.range_mono (Nat.add_le_add_right ?_ 1)
    have hT_le : T * d ≤ n := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hT_le
  calc (Nat.choose (T + (r + 1)) (r + 1) : ℤ)
      = ∑ t ∈ Finset.range (T + 1), (Nat.choose (t + r) r : ℤ) :=
        (sum_choose_hockey_stick r T).symm
    _ = ∑ j ∈ Finset.range (T + 1), (Nat.choose ((T - j) + r) r : ℤ) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have : T + 1 - 1 - j = T - j := by omega
        rw [this]
    _ ≤ ∑ j ∈ Finset.range (T + 1), g (n - j * d) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        apply hg_lb (T - j)
        have hjd : j * d ≤ j * 7 := Nat.mul_le_mul_left j hd7
        omega
    _ ≤ ∑ j ∈ Finset.range (n / d + 1), g (n - j * d) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg_nn _

private lemma exists_newtonLogCoeff_gt_of_120_le {k : ℕ} (hk : 120 ≤ k) :
    2 * (univDenomDeg k : ℤ) - ((k : ℤ) + 1) <
      newtonLogCoeff (fun n => clebschGordanMultiplicity k n 0) 8 := by
  rw [newtonLogCoeff_eight_eq_c8Closed _
    (clebschGordanMultiplicity_one_deg_zero_mode (by omega))]
  have hr2 : 0 ≤ clebschGordanMultiplicity k 2 0 ∧ clebschGordanMultiplicity k 2 0 ≤ 1 := by
    rw [clebschGordanMultiplicity_comm,
      ← foldl_invOneSubPowSeq_eq_clebschGordan [1] [2] (by decide)
        (fun X hX => by simpa [evalList] using hankelModeSeries_two 0 hX)]
    simp only [List.foldl_cons, List.foldl_nil, invOneSubPowSeq]
    constructor
    · refine Finset.sum_nonneg fun j _ => ?_
      rcases eq_or_ne (k - j * 2) 0 with h | h <;> [ (rw [h]; decide);
        (rw [coeffList_eq_zero_of_le [1] (by simp; omega)]) ]
    · rw [Finset.sum_eq_single (k / 2)]
      · rcases eq_or_ne (k - k / 2 * 2) 0 with h | h
        · rw [h]; decide
        · rw [coeffList_eq_zero_of_le [1] (by simp; omega)]; omega
      · intro j hj hne
        rw [Finset.mem_range] at hj
        have : j < k / 2 := by omega
        have := Nat.div_add_mod k 2
        exact coeffList_eq_zero_of_le [1] (by simp; omega)
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
  have hr3 : 0 ≤ clebschGordanMultiplicity k 3 0 ∧ clebschGordanMultiplicity k 3 0 ≤ 1 := by
    rw [clebschGordanMultiplicity_comm,
      ← foldl_invOneSubPowSeq_eq_clebschGordan [1] [4] (by decide)
        (fun X hX => by simpa [evalList] using hankelModeSeries_three_zero hX)]
    simp only [List.foldl_cons, List.foldl_nil, invOneSubPowSeq]
    constructor
    · refine Finset.sum_nonneg fun j _ => ?_
      rcases eq_or_ne (k - j * 4) 0 with h | h <;> [ (rw [h]; decide);
        (rw [coeffList_eq_zero_of_le [1] (by simp; omega)]) ]
    · rw [Finset.sum_eq_single (k / 4)]
      · rcases eq_or_ne (k - k / 4 * 4) 0 with h | h
        · rw [h]; decide
        · rw [coeffList_eq_zero_of_le [1] (by simp; omega)]; omega
      · intro j hj hne
        rw [Finset.mem_range] at hj
        have : j < k / 4 := by omega
        have := Nat.div_add_mod k 4
        exact coeffList_eq_zero_of_le [1] (by simp; omega)
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
  have hr4 : 0 ≤ clebschGordanMultiplicity k 4 0 ∧
      clebschGordanMultiplicity k 4 0 ≤ ((k / 3 + 1 : ℕ) : ℤ) := by
    rw [clebschGordanMultiplicity_comm,
      ← foldl_invOneSubPowSeq_eq_clebschGordan [1] [2, 3] (by decide)
        (fun X hX => by simpa [evalList, mul_assoc] using hankelModeSeries_four_zero hX)]
    simp only [List.foldl_cons, List.foldl_nil]
    have hf1_nn : ∀ m, 0 ≤ invOneSubPowSeq 2 (coeffList [1]) m :=
      invOneSubPowSeq_nonneg 2 fun m => by
        rcases eq_or_ne m 0 with rfl | h <;> [decide;
          (rw [coeffList_eq_zero_of_le [1] (by simp; omega)])]
    have hf1_le : ∀ m ≤ k, invOneSubPowSeq 2 (coeffList [1]) m ≤ 1 := by
      intro m _
      unfold invOneSubPowSeq
      rw [Finset.sum_eq_single (m / 2)]
      · rcases eq_or_ne (m - m / 2 * 2) 0 with h | h <;> [ (rw [h]; decide);
          (rw [coeffList_eq_zero_of_le [1] (by simp; omega)]; omega) ]
      · intro j hj hne
        rw [Finset.mem_range] at hj
        have : j < m / 2 := by omega
        have := Nat.div_add_mod m 2
        exact coeffList_eq_zero_of_le [1] (by simp; omega)
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    refine ⟨invOneSubPowSeq_nonneg 3 hf1_nn k, ?_⟩
    have hmul := invOneSubPowSeq_le_mul (d := 3) (N := k) (B := 1) (by omega) hf1_le k le_rfl
    linarith
  have hr5 : 0 ≤ clebschGordanMultiplicity k 5 0 ∧
      clebschGordanMultiplicity k 5 0 ≤ ((k / 12 + 1 : ℕ) : ℤ) * ((k / 8 + 1 : ℕ) : ℤ) := by
    let num5 := addList [1] (shiftList 18 [1])
    rw [clebschGordanMultiplicity_comm,
      ← foldl_invOneSubPowSeq_eq_clebschGordan num5 [4, 8, 12] (by decide)
        (fun X hX => by
          simpa [num5, evalList_addList, evalList_shiftList, evalList, mul_assoc] using
            hankelModeSeries_five_sylvester hX)]
    simp only [List.foldl_cons, List.foldl_nil]
    have hnum5 : ∀ m, coeffList num5 m = if m = 0 ∨ m = 18 then 1 else 0 := by
      intro m
      rcases le_or_gt m 18 with hm | hm
      · interval_cases m <;> rfl
      · have hlen : num5.length = 19 := rfl
        rw [coeffList_eq_zero_of_le num5 (by rw [hlen]; omega)]
        have : ¬ (m = 0 ∨ m = 18) := by omega
        simp [this]
    have hf1_nn : ∀ m, 0 ≤ invOneSubPowSeq 4 (coeffList num5) m :=
      invOneSubPowSeq_nonneg 4 fun m => by rw [hnum5]; split_ifs <;> omega
    have hf1_le : ∀ m ≤ k, invOneSubPowSeq 4 (coeffList num5) m ≤ 1 := by
      intro m _
      unfold invOneSubPowSeq
      simp_rw [hnum5]
      by_cases h0 : m % 4 = 0
      · rw [Finset.sum_eq_single (m / 4)]
        · split_ifs <;> omega
        · intro j hj hne
          rw [Finset.mem_range] at hj
          have hnot : ¬ (m - j * 4 = 0 ∨ m - j * 4 = 18) := by omega
          simp [hnot]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
      · by_cases h18 : 18 ≤ m ∧ (m - 18) % 4 = 0
        · rw [Finset.sum_eq_single ((m - 18) / 4)]
          · split_ifs <;> omega
          · intro j hj hne
            rw [Finset.mem_range] at hj
            have hnot : ¬ (m - j * 4 = 0 ∨ m - j * 4 = 18) := by omega
            simp [hnot]
          · intro hnot
            exfalso; apply hnot; rw [Finset.mem_range]; omega
        · rw [Finset.sum_eq_zero]
          · omega
          · intro j hj
            rw [Finset.mem_range] at hj
            have hnot : ¬ (m - j * 4 = 0 ∨ m - j * 4 = 18) := by omega
            simp [hnot]
    have hf2_nn := invOneSubPowSeq_nonneg 8 hf1_nn
    have hf2_le : ∀ m ≤ k,
        invOneSubPowSeq 8 (invOneSubPowSeq 4 (coeffList num5)) m ≤ ((k / 8 + 1 : ℕ) : ℤ) := by
      intro m hm
      simpa using invOneSubPowSeq_le_mul (d := 8) (N := k) (B := 1) (by omega) hf1_le m hm
    refine ⟨invOneSubPowSeq_nonneg 12 hf2_nn k, ?_⟩
    exact invOneSubPowSeq_le_mul (d := 12) (N := k) (B := ((k / 8 + 1 : ℕ) : ℤ))
      (by positivity) hf2_le k le_rfl
  have hr6 : 0 ≤ clebschGordanMultiplicity k 6 0 ∧
      clebschGordanMultiplicity k 6 0 ≤
        ((k / 10 + 1 : ℕ) : ℤ) * (((k / 6 + 1 : ℕ) : ℤ) * ((k / 4 + 1 : ℕ) : ℤ)) := by
    let num6 := addList [1] (shiftList 15 [1])
    rw [clebschGordanMultiplicity_comm,
      ← foldl_invOneSubPowSeq_eq_clebschGordan num6 [2, 4, 6, 10] (by decide)
        (fun X hX => by
          simpa [num6, evalList_addList, evalList_shiftList, evalList, mul_assoc] using
            hankelModeSeries_six_sylvester hX)]
    simp only [List.foldl_cons, List.foldl_nil]
    have hnum6 : ∀ m, coeffList num6 m = if m = 0 ∨ m = 15 then 1 else 0 := by
      intro m
      rcases le_or_gt m 15 with hm | hm
      · interval_cases m <;> rfl
      · have hlen : num6.length = 16 := rfl
        rw [coeffList_eq_zero_of_le num6 (by rw [hlen]; omega)]
        have : ¬ (m = 0 ∨ m = 15) := by omega
        simp [this]
    have hf1_nn : ∀ m, 0 ≤ invOneSubPowSeq 2 (coeffList num6) m :=
      invOneSubPowSeq_nonneg 2 fun m => by rw [hnum6]; split_ifs <;> omega
    have hf1_le : ∀ m ≤ k, invOneSubPowSeq 2 (coeffList num6) m ≤ 1 := by
      intro m _
      unfold invOneSubPowSeq
      simp_rw [hnum6]
      by_cases h0 : m % 2 = 0
      · rw [Finset.sum_eq_single (m / 2)]
        · split_ifs <;> omega
        · intro j hj hne
          rw [Finset.mem_range] at hj
          have hnot : ¬ (m - j * 2 = 0 ∨ m - j * 2 = 15) := by omega
          simp [hnot]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
      · by_cases h15 : 15 ≤ m
        · rw [Finset.sum_eq_single ((m - 15) / 2)]
          · split_ifs <;> omega
          · intro j hj hne
            rw [Finset.mem_range] at hj
            have hnot : ¬ (m - j * 2 = 0 ∨ m - j * 2 = 15) := by omega
            simp [hnot]
          · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
        · rw [Finset.sum_eq_zero]
          · omega
          · intro j hj
            rw [Finset.mem_range] at hj
            have hnot : ¬ (m - j * 2 = 0 ∨ m - j * 2 = 15) := by omega
            simp [hnot]
    have hf2_nn := invOneSubPowSeq_nonneg 4 hf1_nn
    have hf2_le : ∀ m ≤ k,
        invOneSubPowSeq 4 (invOneSubPowSeq 2 (coeffList num6)) m ≤ ((k / 4 + 1 : ℕ) : ℤ) :=
      fun m hm => by simpa using invOneSubPowSeq_le_mul (d := 4) (N := k) (B := 1) (by omega) hf1_le m hm
    have hf3_nn := invOneSubPowSeq_nonneg 6 hf2_nn
    have hf3_le : ∀ m ≤ k,
        invOneSubPowSeq 6 (invOneSubPowSeq 4 (invOneSubPowSeq 2 (coeffList num6))) m ≤
          ((k / 6 + 1 : ℕ) : ℤ) * ((k / 4 + 1 : ℕ) : ℤ) :=
      fun m hm => invOneSubPowSeq_le_mul (d := 6) (N := k) (by positivity) hf2_le m hm
    refine ⟨invOneSubPowSeq_nonneg 10 hf3_nn k, ?_⟩
    exact invOneSubPowSeq_le_mul (d := 10) (N := k) (by positivity) hf3_le k le_rfl
  set T : ℕ := (k - 8) / 7
  have hT16 : 16 ≤ T := by dsimp [T]; omega
  have hk_le_T : k ≤ 7 * T + 14 := by dsimp [T]; omega
  have hr8_lb : (Nat.choose (T + 5) 5 : ℤ) ≤ clebschGordanMultiplicity k 8 0 := by
    rw [clebschGordanMultiplicity_comm,
      ← foldl_invOneSubPowSeq_eq_clebschGordan P8List [2, 3, 4, 5, 6, 7] (by decide)
        (fun X hX => by
          have h := hankelModeSeries_eight_shioda hX
          simpa [D8List, evalList_mulOneSubPowList, evalList] using h)]
    simp only [List.foldl_cons, List.foldl_nil]
    have hP8_nn : ∀ m, 0 ≤ coeffList P8List m := by
      intro m
      rcases le_or_gt m 18 with hm | hm
      · interval_cases m <;> decide
      · rw [coeffList_eq_zero_of_le P8List (by change 19 ≤ m; omega)]
    have hf2_nn := invOneSubPowSeq_nonneg 2 hP8_nn
    have hf2_lb : ∀ t : ℕ, ∀ m : ℕ, 8 + 7 * t ≤ m →
        (Nat.choose (t + 0) 0 : ℤ) ≤ invOneSubPowSeq 2 (coeffList P8List) m := by
      intro t m hm
      simp only [Nat.choose_zero_right, Nat.cast_one]
      unfold invOneSubPowSeq
      by_cases heven : m % 2 = 0
      · have hmem : m / 2 ∈ Finset.range (m / 2 + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
        have hval : coeffList P8List (m - m / 2 * 2) = 1 := by
          have : m - m / 2 * 2 = 0 := by omega
          rw [this]; rfl
        calc (1 : ℤ) = coeffList P8List (m - m / 2 * 2) := hval.symm
          _ ≤ ∑ j ∈ Finset.range (m / 2 + 1), coeffList P8List (m - j * 2) :=
              Finset.single_le_sum (fun j _ => hP8_nn _) hmem
      · have hmem : (m - 9) / 2 ∈ Finset.range (m / 2 + 1) :=
          Finset.mem_range.mpr (by omega)
        have hval : coeffList P8List (m - (m - 9) / 2 * 2) = 1 := by
          have : m - (m - 9) / 2 * 2 = 9 := by omega
          rw [this]; rfl
        calc (1 : ℤ) = coeffList P8List (m - (m - 9) / 2 * 2) := hval.symm
          _ ≤ ∑ j ∈ Finset.range (m / 2 + 1), coeffList P8List (m - j * 2) :=
              Finset.single_le_sum (fun j _ => hP8_nn _) hmem
    have hf3_nn := invOneSubPowSeq_nonneg 3 hf2_nn
    have hf3_lb := invOneSubPowSeq_choose_ge (d := 3) (r := 0) (by omega) (by omega) hf2_nn hf2_lb
    have hf4_nn := invOneSubPowSeq_nonneg 4 hf3_nn
    have hf4_lb := invOneSubPowSeq_choose_ge (d := 4) (r := 1) (by omega) (by omega) hf3_nn hf3_lb
    have hf5_nn := invOneSubPowSeq_nonneg 5 hf4_nn
    have hf5_lb := invOneSubPowSeq_choose_ge (d := 5) (r := 2) (by omega) (by omega) hf4_nn hf4_lb
    have hf6_nn := invOneSubPowSeq_nonneg 6 hf5_nn
    have hf6_lb := invOneSubPowSeq_choose_ge (d := 6) (r := 3) (by omega) (by omega) hf5_nn hf5_lb
    have hf7_lb := invOneSubPowSeq_choose_ge (d := 7) (r := 4) (by omega) (by omega) hf6_nn hf6_lb
    exact hf7_lb T k (by dsimp [T]; omega)
  have hchoose_120 : 120 * (Nat.choose (T + 5) 5 : ℤ) =
      ((T : ℤ) + 1) * ((T : ℤ) + 2) * ((T : ℤ) + 3) * ((T : ℤ) + 4) * ((T : ℤ) + 5) := by
    suffices hnat : 120 * Nat.choose (T + 5) 5 =
        (T + 1) * (T + 2) * (T + 3) * (T + 4) * (T + 5) by exact_mod_cast hnat
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose (T + 5) 5
    have h5 : Nat.factorial 5 = 120 := by decide
    have hdf : Nat.descFactorial (T + 5) 5 =
        (T + 5) * (T + 4) * (T + 3) * (T + 2) * (T + 1) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    rw [h5, hdf] at hdesc
    linarith
  have huniv_ub : (univDenomDeg k : ℤ) ≤ 2 * (k : ℤ) ^ 2 := by
    suffices hnat : univDenomDeg k ≤ 2 * (k * k) by
      have hz : (univDenomDeg k : ℤ) ≤ 2 * ((k : ℤ) * (k : ℤ)) := by exact_mod_cast hnat
      simpa [sq] using hz
    unfold univDenomDeg univDenomExponents
    rw [List.sum_append]
    have he2 : parityStep k ≤ 2 := by unfold parityStep; split <;> omega
    have hsum_le : ∀ N : ℕ, ((List.range N).map fun j => parityStep k * (j + 1)).sum ≤
        N * (N + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        have : parityStep k * (N + 1) ≤ 2 * (N + 1) := Nat.mul_le_mul_right (N + 1) he2
        nlinarith
    have h1 := hsum_le k
    have h2 := hsum_le (k / 2)
    have hkhalf : k / 2 ≤ k := Nat.div_le_self k 2
    have hkhalf2 : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
    have h2_4 : 4 * ((k / 2) * (k / 2 + 1)) ≤ k * (k + 2) := by
      calc 4 * ((k / 2) * (k / 2 + 1))
          = (2 * (k / 2)) * (2 * (k / 2) + 2) := by ring
        _ ≤ k * (k + 2) := Nat.mul_le_mul hkhalf2 (Nat.add_le_add_right hkhalf2 2)
    have h6k : 6 * k ≤ 3 * (k * k) := by
      calc 6 * k = 3 * (2 * k) := by ring
        _ ≤ 3 * (k * k) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right k (by omega : 2 ≤ k))
    have hcomb : 4 * (((List.range k).map fun j => parityStep k * (j + 1)).sum +
        ((List.range (k / 2)).map fun j => parityStep k * (j + 1)).sum) ≤ 8 * (k * k) := by
      calc 4 * (((List.range k).map fun j => parityStep k * (j + 1)).sum +
              ((List.range (k / 2)).map fun j => parityStep k * (j + 1)).sum)
          ≤ 4 * (k * (k + 1)) + 4 * ((k / 2) * (k / 2 + 1)) := by omega
        _ ≤ 4 * (k * (k + 1)) + k * (k + 2) := Nat.add_le_add_left h2_4 _
        _ = 5 * (k * k) + 6 * k := by ring
        _ ≤ 5 * (k * k) + 3 * (k * k) := Nat.add_le_add_left h6k _
        _ = 8 * (k * k) := by ring
    omega
  set R2 := clebschGordanMultiplicity k 2 0
  set R3 := clebschGordanMultiplicity k 3 0
  set R4 := clebschGordanMultiplicity k 4 0
  set R5 := clebschGordanMultiplicity k 5 0
  set R6 := clebschGordanMultiplicity k 6 0
  set R8 := clebschGordanMultiplicity k 8 0
  have hc8_lb : 8 * R8 - 8 * R6 - 8 * R5 - 4 * R4 ^ 2 - 8 ≤
      c8Closed R2 R3 R4 R5 R6 R8 := by
    have hR2_0 := hr2.1; have hR2_1 := hr2.2
    have hR3_0 := hr3.1; have hR3_1 := hr3.2
    have hR4_0 := hr4.1; have hR5_0 := hr5.1; have hR6_0 := hr6.1
    clear * - hR2_0 hR2_1 hR3_0 hR3_1 hR4_0 hR5_0 hR6_0
    dsimp [c8Closed]
    have hR2_cases : R2 = 0 ∨ R2 = 1 := by omega
    have hR3_cases : R3 = 0 ∨ R3 = 1 := by omega
    rcases hR2_cases with h2 | h2 <;> rcases hR3_cases with h3 | h3 <;>
      rw [h2, h3] <;> linarith
  have h240_R8 : 2 * (((T : ℤ) + 1) * ((T : ℤ) + 2) * ((T : ℤ) + 3) * ((T : ℤ) + 4) * ((T : ℤ) + 5)) ≤
      240 * R8 := by
    linarith [hr8_lb, hchoose_120]
  have h240_R4 : 3 * R4 ≤ (k : ℤ) + 3 := by
    have : 3 * (k / 3 + 1) ≤ k + 3 := by omega
    have h' : 3 * ((k / 3 + 1 : ℕ) : ℤ) ≤ (k : ℤ) + 3 := by exact_mod_cast this
    linarith [hr4.2]
  have h240_R5 : 96 * R5 ≤ ((k : ℤ) + 12) * ((k : ℤ) + 8) := by
    have a1 : 12 * ((k / 12 + 1 : ℕ) : ℤ) ≤ (k : ℤ) + 12 := by
      exact_mod_cast (show 12 * (k / 12 + 1) ≤ k + 12 by omega)
    have a2 : 8 * ((k / 8 + 1 : ℕ) : ℤ) ≤ (k : ℤ) + 8 := by
      exact_mod_cast (show 8 * (k / 8 + 1) ≤ k + 8 by omega)
    have hmul : (12 * ((k / 12 + 1 : ℕ) : ℤ)) * (8 * ((k / 8 + 1 : ℕ) : ℤ)) ≤
        ((k : ℤ) + 12) * ((k : ℤ) + 8) :=
      mul_le_mul a1 a2 (by positivity) (by positivity)
    linarith [hr5.2, show 96 * (((k / 12 + 1 : ℕ) : ℤ) * ((k / 8 + 1 : ℕ) : ℤ)) =
      (12 * ((k / 12 + 1 : ℕ) : ℤ)) * (8 * ((k / 8 + 1 : ℕ) : ℤ)) by ring]
  have h240_R6 : 240 * R6 ≤ ((k : ℤ) + 10) * ((k : ℤ) + 6) * ((k : ℤ) + 4) := by
    have a1 : 10 * ((k / 10 + 1 : ℕ) : ℤ) ≤ (k : ℤ) + 10 := by
      exact_mod_cast (show 10 * (k / 10 + 1) ≤ k + 10 by omega)
    have a2 : 6 * ((k / 6 + 1 : ℕ) : ℤ) ≤ (k : ℤ) + 6 := by
      exact_mod_cast (show 6 * (k / 6 + 1) ≤ k + 6 by omega)
    have a3 : 4 * ((k / 4 + 1 : ℕ) : ℤ) ≤ (k : ℤ) + 4 := by
      exact_mod_cast (show 4 * (k / 4 + 1) ≤ k + 4 by omega)
    have h23 : (6 * ((k / 6 + 1 : ℕ) : ℤ)) * (4 * ((k / 4 + 1 : ℕ) : ℤ)) ≤
        ((k : ℤ) + 6) * ((k : ℤ) + 4) :=
      mul_le_mul a2 a3 (by positivity) (by positivity)
    have h123 : (10 * ((k / 10 + 1 : ℕ) : ℤ)) *
        ((6 * ((k / 6 + 1 : ℕ) : ℤ)) * (4 * ((k / 4 + 1 : ℕ) : ℤ))) ≤
        ((k : ℤ) + 10) * (((k : ℤ) + 6) * ((k : ℤ) + 4)) :=
      mul_le_mul a1 h23 (by positivity) (by positivity)
    linarith [hr6.2, show 240 * (((k / 10 + 1 : ℕ) : ℤ) * (((k / 6 + 1 : ℕ) : ℤ) * ((k / 4 + 1 : ℕ) : ℤ))) =
      (10 * ((k / 10 + 1 : ℕ) : ℤ)) * ((6 * ((k / 6 + 1 : ℕ) : ℤ)) * (4 * ((k / 4 + 1 : ℕ) : ℤ))) by ring,
      show ((k : ℤ) + 10) * (((k : ℤ) + 6) * ((k : ℤ) + 4)) =
        ((k : ℤ) + 10) * ((k : ℤ) + 6) * ((k : ℤ) + 4) by ring]
  have hT_z : (16 : ℤ) ≤ (T : ℤ) := by exact_mod_cast hT16
  have hk_z : (k : ℤ) ≤ 7 * (T : ℤ) + 14 := by exact_mod_cast hk_le_T
  have hk_nn : (120 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hR4_0 : 0 ≤ 3 * R4 := by linarith [hr4.1]
  have hR4_sq : 9 * R4 ^ 2 ≤ ((k : ℤ) + 3) ^ 2 := by
    have := mul_le_mul h240_R4 h240_R4 hR4_0 (by linarith)
    linarith [show (3 * R4) * (3 * R4) = 9 * R4 ^ 2 by ring,
      show ((k : ℤ) + 3) * ((k : ℤ) + 3) = ((k : ℤ) + 3) ^ 2 by ring]
  set u : ℤ := (T : ℤ) - 16
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hT_u : (T : ℤ) = u + 16 := by dsimp [u]; ring
  have hk_u : (k : ℤ) ≤ 7 * u + 126 := by linarith
  have hpoly_win :
      240 * (4 * (7 * u + 126) ^ 2) +
        8 * ((7 * u + 136) * (7 * u + 132) * (7 * u + 130)) +
        20 * ((7 * u + 138) * (7 * u + 134)) +
        110 * (7 * u + 129) ^ 2 + 240 * 8 <
      16 * ((u + 17) * (u + 18) * (u + 19) * (u + 20) * (u + 21)) := by
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    have hu3 : 0 ≤ u ^ 3 := by simpa [pow_succ] using mul_nonneg hu2 hu0
    have hu4 : 0 ≤ u ^ 4 := by simpa [pow_succ] using mul_nonneg hu3 hu0
    have hu5 : 0 ≤ u ^ 5 := by simpa [pow_succ] using mul_nonneg hu4 hu0
    have hdiff_id : 16 * ((u + 17) * (u + 18) * (u + 19) * (u + 20) * (u + 21)) -
        (240 * (4 * (7 * u + 126) ^ 2) +
          8 * ((7 * u + 136) * (7 * u + 132) * (7 * u + 130)) +
          20 * ((7 * u + 138) * (7 * u + 134)) +
          110 * (7 * u + 129) ^ 2 + 240 * 8) =
        16 * u ^ 5 + 1520 * u ^ 4 + 54936 * u ^ 3 + 883454 * u ^ 2 +
          5452572 * u + 2956770 := by ring
    linarith
  have h1 : 8 * (240 * R6) ≤ 8 * ((7 * u + 136) * (7 * u + 132) * (7 * u + 130)) := by
    have p12 : ((k : ℤ) + 10) * ((k : ℤ) + 6) ≤ (7 * u + 136) * (7 * u + 132) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have p123 : (((k : ℤ) + 10) * ((k : ℤ) + 6)) * ((k : ℤ) + 4) ≤
        ((7 * u + 136) * (7 * u + 132)) * (7 * u + 130) :=
      mul_le_mul p12 (by linarith) (by linarith) (by positivity)
    linarith [h240_R6]
  have h2 : 8 * (240 * R5) ≤ 20 * ((7 * u + 138) * (7 * u + 134)) := by
    have p12 : ((k : ℤ) + 12) * ((k : ℤ) + 8) ≤ (7 * u + 138) * (7 * u + 134) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    linarith [h240_R5]
  have h3 : 4 * (240 * R4 ^ 2) ≤ 110 * (7 * u + 129) ^ 2 := by
    have p1 : ((k : ℤ) + 3) ^ 2 ≤ (7 * u + 129) ^ 2 := by
      have := mul_le_mul (show (k : ℤ) + 3 ≤ 7 * u + 129 by linarith)
        (show (k : ℤ) + 3 ≤ 7 * u + 129 by linarith) (by linarith) (by linarith)
      simpa [sq] using this
    have : 960 * R4 ^ 2 ≤ 990 * R4 ^ 2 := by
      have : 0 ≤ R4 ^ 2 := sq_nonneg R4
      linarith
    linarith [hR4_sq]
  have h4 : 240 * (2 * (univDenomDeg k : ℤ) - ((k : ℤ) + 1)) ≤ 240 * (4 * (7 * u + 126) ^ 2) := by
    have p1 : (k : ℤ) ^ 2 ≤ (7 * u + 126) ^ 2 := by
      have := mul_le_mul hk_u hk_u (by linarith) (by linarith)
      simpa [sq] using this
    linarith [huniv_ub]
  have h5 : 16 * ((u + 17) * (u + 18) * (u + 19) * (u + 20) * (u + 21)) ≤ 8 * (240 * R8) := by
    have hEq : (u + 17) * (u + 18) * (u + 19) * (u + 20) * (u + 21) =
        ((T : ℤ) + 1) * ((T : ℤ) + 2) * ((T : ℤ) + 3) * ((T : ℤ) + 4) * ((T : ℤ) + 5) := by
      rw [hT_u]; ring
    rw [hEq]; linarith [h240_R8]
  linarith [hc8_lb]

/-- **Universal Open Unit-Disk Core Zero Theorem (`∀ k ≥ 7`)**:
For every symmetric-power degree `k ≥ 7`, the central `a = 0` mode series `hankelModeSeries k 0`
has at least one zero `X₀` strictly inside the punctured open unit disk `0 < ‖X₀‖ < 1`. -/
theorem exists_unitDisk_zero_hankelModeSeries_of_seven_le {k : ℕ} (hk : 7 ≤ k) :
    ∃ X₀ : ℂ, 0 < ‖X₀‖ ∧ ‖X₀‖ < 1 ∧ hankelModeSeries k 0 X₀ = 0 := by
  by_contra! hno
  rcases le_or_gt k 119 with hle | hgt
  · obtain ⟨N, hN1, hgt_N⟩ := exists_newtonLogCoeff_gt_of_le_119 hk hle
    have hle_N := abs_newtonLogCoeff_le_of_no_unitDisk_zero (by omega) hno hN1
    omega
  · have hgt_8 := exists_newtonLogCoeff_gt_of_120_le (k := k) (by omega)
    have hle_8 := abs_newtonLogCoeff_le_of_no_unitDisk_zero (N := 8) (by omega) hno (by omega)
    omega

end TruthMines.Results.BeyondEndoscopyCentralBoundary
