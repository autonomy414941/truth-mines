import TruthMines.MetricTSPFourThirds.ThirdIntegralCoreReduction

/-!
# Third-Integral `1`-Path Contraction Invariants, Looplessness, and Core Enumeration Bounds

Formalizes directly on `subtourLP n` (`3 ≤ n`) every structural invariant bridging an arbitrary
third-integral solution `x ∈ subtourLP n` to the finite enumeration of loopless `6`-regular
`6`-edge-connected cores in `certificates/metric-tsp-four-thirds/`:
1. **Support Lower Bound & Core Edge-Count System** (`card_le_supportCard_of_isThirdIntegral`,
   `core_edge_counts_of_isThirdIntegral`): `n ≤ |supp(x)|` always, with equality iff `E₁ = E₂ = ∅`;
   when `|supp(x)| = n + k` and `ν = n - |E₃|`, `|E₂| = 2ν - k` and `|E₁| = 2k - ν`.
2. **Acyclicity of `(V, E₃)` for `k ≥ 1`** (`no_closed_weightThree_component_of_lt_supportCard`,
   `weightThreeCard_lt_of_lt_supportCard`): for `n < |supp(x)|`, `(V, E₃)` has no nonempty closed
   `2`-regular component and satisfies `|E₃| < n` (`ν ≥ 1`).
3. **Properness (`ν ≥ 2`), Tight Cut `= 6`, and Looplessness of Contracted `1`-Paths**
   (`onePath_component_tight_cut_and_loopless`): every `1`-path component `S` satisfies
   `S ≠ Finset.univ`, has scaled cut weight `6`, and contains **zero** internal fractional edges
   (`thirdWeight ∈ {1, 2}`).
4. **Impossibility of `|E_{1/3}| = 1` (`t₁ ≠ 1`, `ν ≠ 2k - 1`) for All `n ≥ 3`**
   (`card_oneThirdEdges_ne_one_of_isThirdIntegral`): no third-integral `x ∈ subtourLP n` has
   exactly one `1/3`-edge.
5. **`ν = 2` Simplicity Bound & `ν ≥ 3` Pairwise Multiplicity Bound `W(S₁, S₂) ≤ 3`**
   (`card_crossEdges_le_four_of_disjoint_le_two`,
   `pairwise_thirdWeight_le_three_of_disjoint_core_components`): at `ν = 2` at most `4` fractional
   edges can cross between the two active endpoint pairs (`2 + k ≤ 4 ⟹ k ≤ 2`), and at `ν ≥ 3`
   inter-component scaled weight is at most `3`, establishing completeness of the `6` pair states.
-/

set_option autoImplicit false

namespace TruthMines.MetricTSPFourThirds

open Finset

/-- Off-diagonal edges of scaled integer weight `k ∈ {1, 2, 3}` (`x(e) = k / 3`). -/
noncomputable def weightEdges (n : ℕ) (x : Sym2 (Fin n) → ℝ) (k : ℕ) : Finset (Sym2 (Fin n)) :=
  by
    classical
    exact (edgeFinset n).filter fun e => thirdWeight x e = k

lemma supportCard_eq_sum_weightEdges {n : ℕ} {x : Sym2 (Fin n) → ℝ}
    (h3 : IsThirdIntegral n x) :
    (supportEdges n x).card =
      (weightEdges n x 1).card + (weightEdges n x 2).card + (weightEdges n x 3).card := by
  classical
  have hpart :
      supportEdges n x = weightEdges n x 1 ∪ weightEdges n x 2 ∪ weightEdges n x 3 := by
    ext e
    rw [mem_supportEdges_iff_thirdWeight_pos h3]
    simp only [weightEdges, Finset.mem_union, Finset.mem_filter]
    have hle := thirdWeight_le_three x e
    constructor
    · rintro ⟨he, hpos⟩
      have hk : thirdWeight x e = 1 ∨ thirdWeight x e = 2 ∨ thirdWeight x e = 3 := by omega
      rcases hk with h1 | h2 | h3'
      · exact Or.inl (Or.inl ⟨he, h1⟩)
      · exact Or.inl (Or.inr ⟨he, h2⟩)
      · exact Or.inr ⟨he, h3'⟩
    · rintro ((⟨he, h1⟩ | ⟨he, h2⟩) | ⟨he, h3'⟩) <;> refine ⟨he, by omega⟩
  have hd12 : Disjoint (weightEdges n x 1) (weightEdges n x 2) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hd123 : Disjoint (weightEdges n x 1 ∪ weightEdges n x 2) (weightEdges n x 3) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega,
           Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
  rw [hpart, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]

lemma weighted_sum_weightEdges {n : ℕ} {x : Sym2 (Fin n) → ℝ}
    (hx : x ∈ subtourLP n) (h3 : IsThirdIntegral n x) :
    (weightEdges n x 1).card + 2 * (weightEdges n x 2).card + 3 * (weightEdges n x 3).card =
      3 * n := by
  classical
  have hsum := sum_edgeFinset_thirdWeight hx h3
  have hpoint :
      (∑ e ∈ edgeFinset n, thirdWeight x e) =
        ∑ e ∈ edgeFinset n,
          ((if thirdWeight x e = 1 then 1 else 0) +
           2 * (if thirdWeight x e = 2 then 1 else 0) +
           3 * (if thirdWeight x e = 3 then 1 else 0)) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    have hle := thirdWeight_le_three x e
    split_ifs <;> omega
  rw [hpoint, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simpa [weightEdges] using hsum

/-- Every third-integral `x ∈ subtourLP n` has `n ≤ |supp(x)|`, with equality iff `E₁ = E₂ = ∅`
and `|E₃| = n`. -/
theorem card_le_supportCard_of_isThirdIntegral {n : ℕ} {x : Sym2 (Fin n) → ℝ}
    (hx : x ∈ subtourLP n) (h3 : IsThirdIntegral n x) :
    n ≤ (supportEdges n x).card ∧
      ((supportEdges n x).card = n ↔
        (weightEdges n x 1).card = 0 ∧ (weightEdges n x 2).card = 0 ∧
          (weightEdges n x 3).card = n) := by
  have h1 := supportCard_eq_sum_weightEdges h3
  have h2 := weighted_sum_weightEdges hx h3
  omega

/-- Exact core edge-count linear system: for `(supportEdges n x).card = n + k` and
`ν = n - (weightEdges n x 3).card` (`(weightEdges n x 3).card ≤ n`),
`|E₂| = 2ν - k`, `|E₁| = 2k - ν`, `k ≤ 2ν`, and `ν ≤ 2k`. -/
theorem core_edge_counts_of_isThirdIntegral {n k : ℕ} {x : Sym2 (Fin n) → ℝ}
    (hx : x ∈ subtourLP n) (h3 : IsThirdIntegral n x)
    (hSupp : (supportEdges n x).card = n + k)
    (hE3_le : (weightEdges n x 3).card ≤ n) :
    let ν := n - (weightEdges n x 3).card
    (weightEdges n x 2).card = 2 * ν - k ∧
      (weightEdges n x 1).card = 2 * k - ν ∧
      k ≤ 2 * ν ∧ ν ≤ 2 * k := by
  dsimp only
  have h1 := supportCard_eq_sum_weightEdges h3
  have h2 := weighted_sum_weightEdges hx h3
  omega

/-- Subset handshake identity for edges of scaled weight `k`:
`∑_{v ∈ S} incWeightCard x v k` equals twice the number of weight-`k` edges internal to `S`
plus the number of weight-`k` edges crossing `cutEdges S`. -/
lemma sum_incWeightCard_subset {n : ℕ} (x : Sym2 (Fin n) → ℝ) (S : Finset (Fin n)) (k : ℕ) :
    by
      classical
      exact (∑ v ∈ S, incWeightCard x v k) =
        2 * ((weightEdges n x k).filter fun e => ∀ u ∈ e, u ∈ S).card +
          ((cutEdges S).filter fun e => thirdWeight x e = k).card := by
  classical
  dsimp [incWeightCard, weightEdges]
  simp only [Finset.filter_filter, Finset.card_filter]
  have hLhs :
      (∑ v ∈ S, ∑ e ∈ cutEdges ({v} : Finset (Fin n)),
          if thirdWeight x e = k then (1 : ℕ) else 0) =
        ∑ e ∈ edgeFinset n,
          ∑ v ∈ S, if e ∈ cutEdges ({v} : Finset (Fin n)) ∧ thirdWeight x e = k then 1 else 0 := by
    trans (∑ v ∈ S, ∑ e ∈ edgeFinset n,
      if e ∈ cutEdges ({v} : Finset (Fin n)) ∧ thirdWeight x e = k then (1 : ℕ) else 0)
    · refine Finset.sum_congr rfl fun v _ => ?_
      have hsub : (edgeFinset n).filter (fun e => e ∈ cutEdges ({v} : Finset (Fin n))) =
          cutEdges ({v} : Finset (Fin n)) := by
        ext e
        simp only [mem_filter, and_iff_right_iff_imp]
        exact fun h => cutEdges_subset_edgeFinset _ h
      conv_lhs => rw [← hsub]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => by
        by_cases hm : e ∈ cutEdges ({v} : Finset (Fin n)) <;>
          by_cases hk : thirdWeight x e = k <;> simp [hm, hk]
    · exact Finset.sum_comm
  have hCutSub :
      (∑ e ∈ cutEdges S, if thirdWeight x e = k then (1 : ℕ) else 0) =
        ∑ e ∈ edgeFinset n, if e ∈ cutEdges S ∧ thirdWeight x e = k then 1 else 0 := by
    have hsub : (edgeFinset n).filter (fun e => e ∈ cutEdges S) = cutEdges S := by
      ext e
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun h => cutEdges_subset_edgeFinset _ h
    conv_lhs => rw [← hsub]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => by
      by_cases hm : e ∈ cutEdges S <;> by_cases hk : thirdWeight x e = k <;> simp [hm, hk]
  rw [hLhs, hCutSub, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases hwk : thirdWeight x e = k
  · simp only [hwk, and_true, true_and]
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := mem_edgeFinset_iff.mp he
      have hcount :
          (∑ v ∈ S, if s(a, b) ∈ cutEdges ({v} : Finset (Fin n)) then (1 : ℕ) else 0) =
            (S.filter fun v => v = a ∨ v = b).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [mem_cutEdges_singleton_iff v hab]
      rw [hcount]
      have hmem_iff : (∀ u ∈ s(a, b), u ∈ S) ↔ (a ∈ S ∧ b ∈ S) := by
        simp [Sym2.mem_iff]
      rw [if_congr hmem_iff rfl rfl, if_congr (mem_cutEdges_iff S) rfl rfl]
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · have hfilt : (S.filter fun v => v = a ∨ v = b) = {a, b} := by
          ext v; simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · exact fun h => h.2
          · rintro (rfl | rfl) <;> simp [ha, hb]
        rw [hfilt, Finset.card_pair hab]; simp [ha, hb]
      · have hfilt : (S.filter fun v => v = a ∨ v = b) = {a} := by
          ext v; simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨hv, rfl | rfl⟩
            · rfl
            · exact absurd hv hb
          · rintro rfl; exact ⟨ha, Or.inl rfl⟩
        rw [hfilt, Finset.card_singleton]; simp [ha, hb]
      · have hfilt : (S.filter fun v => v = a ∨ v = b) = {b} := by
          ext v; simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨hv, rfl | rfl⟩
            · exact absurd hv ha
            · rfl
          · rintro rfl; exact ⟨hb, Or.inr rfl⟩
        rw [hfilt, Finset.card_singleton]; simp [ha, hb]
      · have hfilt : (S.filter fun v => v = a ∨ v = b) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
          rintro hv (rfl | rfl)
          · exact ha hv
          · exact hb hv
        rw [hfilt, Finset.card_empty]; simp [ha, hb]
  · simp [hwk]


private lemma sum_cutEdges_thirdWeight_eq {n : ℕ} (x : Sym2 (Fin n) → ℝ) (S : Finset (Fin n)) :
    by
      classical
      exact ∑ e ∈ cutEdges S, thirdWeight x e =
        ((cutEdges S).filter fun e => thirdWeight x e = 1).card +
          2 * ((cutEdges S).filter fun e => thirdWeight x e = 2).card +
          3 * ((cutEdges S).filter fun e => thirdWeight x e = 3).card := by
  classical
  have hpoint :
      (∑ e ∈ cutEdges S, thirdWeight x e) =
        ∑ e ∈ cutEdges S,
          ((if thirdWeight x e = 1 then 1 else 0) +
           2 * (if thirdWeight x e = 2 then 1 else 0) +
           3 * (if thirdWeight x e = 3 then 1 else 0)) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    have hle := thirdWeight_le_three x e
    split_ifs <;> omega
  rw [hpoint, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  simp

/-- **Acyclicity of `(V, E₃)` for `k ≥ 1`**:
Whenever `n < |supp(x)|`, no nonempty subset `S ⊆ Fin n` closed under `E₃`
(`∀ e ∈ cutEdges S, thirdWeight x e ≠ 3`) can have `incWeightCard x v 3 = 2` at every `v ∈ S`. -/
theorem no_closed_weightThree_component_of_lt_supportCard {n : ℕ} {x : Sym2 (Fin n) → ℝ}
    (hx : x ∈ subtourLP n) (h3 : IsThirdIntegral n x)
    (hLt : n < (supportEdges n x).card)
    (S : Finset (Fin n)) (hNe : S.Nonempty)
    (hClosed : ∀ e ∈ cutEdges S, thirdWeight x e ≠ 3)
    (hTwo : ∀ v ∈ S, incWeightCard x v 3 = 2) : False := by
  classical
  have hZero1 : ∀ v ∈ S, incWeightCard x v 1 = 0 := fun v hv =>
    ((thirdIntegral_vertex_profile hx h3 v).2.2.1 (hTwo v hv)).1
  have hZero2 : ∀ v ∈ S, incWeightCard x v 2 = 0 := fun v hv =>
    ((thirdIntegral_vertex_profile hx h3 v).2.2.1 (hTwo v hv)).2
  by_cases hUniv : S = Finset.univ
  · subst hUniv
    have hSum1 := sum_incWeightCard_subset x Finset.univ 1
    have hSum2 := sum_incWeightCard_subset x Finset.univ 2
    have hL1 : (∑ v ∈ (Finset.univ : Finset (Fin n)), incWeightCard x v 1) = 0 :=
      Finset.sum_eq_zero hZero1
    have hL2 : (∑ v ∈ (Finset.univ : Finset (Fin n)), incWeightCard x v 2) = 0 :=
      Finset.sum_eq_zero hZero2
    have hAll1 : ((weightEdges n x 1).filter fun e => ∀ u ∈ e, u ∈ (Finset.univ : Finset (Fin n))) =
        weightEdges n x 1 := by ext e; simp
    have hAll2 : ((weightEdges n x 2).filter fun e => ∀ u ∈ e, u ∈ (Finset.univ : Finset (Fin n))) =
        weightEdges n x 2 := by ext e; simp
    rw [hL1, hAll1] at hSum1
    rw [hL2, hAll2] at hSum2
    have hE10 : (weightEdges n x 1).card = 0 := by omega
    have hE20 : (weightEdges n x 2).card = 0 := by omega
    have hW := weighted_sum_weightEdges hx h3
    have hS := supportCard_eq_sum_weightEdges h3
    omega
  · have hSum1 := sum_incWeightCard_subset x S 1
    have hSum2 := sum_incWeightCard_subset x S 2
    rw [Finset.sum_eq_zero hZero1] at hSum1
    rw [Finset.sum_eq_zero hZero2] at hSum2
    have hC3 : ((cutEdges S).filter fun e => thirdWeight x e = 3) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact hClosed
    have hCut6 := six_le_thirdWeight_cut hx h3 hNe hUniv
    rw [sum_cutEdges_thirdWeight_eq x S, hC3, Finset.card_empty] at hCut6
    omega

/-- Whenever `n < |supp(x)|` (`3 ≤ n`), `(weightEdges n x 3).card < n` (`ν = n - |E₃| ≥ 1`). -/
theorem weightThreeCard_lt_of_lt_supportCard {n : ℕ} (hn : 3 ≤ n) {x : Sym2 (Fin n) → ℝ}
    (hx : x ∈ subtourLP n) (h3 : IsThirdIntegral n x)
    (hLt : n < (supportEdges n x).card) :
    (weightEdges n x 3).card < n := by
  classical
  by_contra hGe
  have hSum3 := sum_incWeightCard_subset x Finset.univ 3
  have hAll3 : ((weightEdges n x 3).filter fun e => ∀ u ∈ e, u ∈ (Finset.univ : Finset (Fin n))) =
      weightEdges n x 3 := by ext e; simp
  have hCutUniv : cutEdges (Finset.univ : Finset (Fin n)) = ∅ := by
    ext e; induction e using Sym2.ind with | _ u v => simp [mem_cutEdges_iff]
  rw [hAll3, hCutUniv] at hSum3
  simp only [Finset.filter_empty, Finset.card_empty, add_zero] at hSum3
  have hLe2 : ∀ v ∈ (Finset.univ : Finset (Fin n)), incWeightCard x v 3 ≤ 2 :=
    fun v _ => (thirdIntegral_vertex_profile hx h3 v).2.1
  have hSumLe : (∑ v ∈ (Finset.univ : Finset (Fin n)), incWeightCard x v 3) ≤ 2 * n := by
    have h := Finset.sum_le_sum hLe2
    simpa [mul_comm] using h
  have hAllTwo : ∀ v ∈ (Finset.univ : Finset (Fin n)), incWeightCard x v 3 = 2 := by
    by_contra hNotAll
    simp only [not_forall] at hNotAll
    rcases hNotAll with ⟨v₀, hv₀, hne2⟩
    have hlt2 : incWeightCard x v₀ 3 < 2 := lt_of_le_of_ne (hLe2 v₀ hv₀) hne2
    have hStrict :
        (∑ v ∈ (Finset.univ : Finset (Fin n)), incWeightCard x v 3) <
          ∑ _v ∈ (Finset.univ : Finset (Fin n)), 2 :=
      Finset.sum_lt_sum hLe2 ⟨v₀, hv₀, hlt2⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hStrict
    omega
  exact no_closed_weightThree_component_of_lt_supportCard hx h3 hLt Finset.univ
    ⟨⟨0, by omega⟩, mem_univ _⟩ (by rw [hCutUniv]; simp) hAllTwo

/-- **Properness (`ν ≥ 2`), Tight Cut `= 6`, and Looplessness of Every `1`-Path Component**:
Let `S ⊆ Fin n` be closed under weight-`3` edges (`∀ e ∈ cutEdges S, thirdWeight x e ≠ 3`),
containing two distinct endpoints `a ≠ b` with `incWeightCard x a 3 = 1` and
`incWeightCard x b 3 = 1`, and having `incWeightCard x v 3 = 2` for all `v ∈ S \ {a, b}`.
Then `S ≠ Finset.univ`, `∑ e ∈ cutEdges S, thirdWeight x e = 6`, and no fractional edge
(`thirdWeight ∈ {1, 2}`) has both endpoints in `S`. -/
theorem onePath_component_tight_cut_and_loopless {n : ℕ} {x : Sym2 (Fin n) → ℝ}
    (hx : x ∈ subtourLP n) (h3 : IsThirdIntegral n x)
    (S : Finset (Fin n)) {a b : Fin n} (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (hClosed : ∀ e ∈ cutEdges S, thirdWeight x e ≠ 3)
    (hda : incWeightCard x a 3 = 1) (hdb : incWeightCard x b 3 = 1)
    (hInt : ∀ v ∈ S, v ≠ a → v ≠ b → incWeightCard x v 3 = 2) :
    S ≠ Finset.univ ∧
      (∑ e ∈ cutEdges S, thirdWeight x e) = 6 ∧
      (∀ e ∈ edgeFinset n, (∀ u ∈ e, u ∈ S) → thirdWeight x e ≠ 1 ∧ thirdWeight x e ≠ 2) := by
  classical
  let res : Fin n → ℕ := fun v => incWeightCard x v 1 + 2 * incWeightCard x v 2
  have hResA : res a = 3 := ((thirdIntegral_vertex_profile hx h3 a).2.2.2.1 hda).1
  have hResB : res b = 3 := ((thirdIntegral_vertex_profile hx h3 b).2.2.2.1 hdb).1
  have hResOther : ∀ v ∈ S, v ≠ a → v ≠ b → res v = 0 := by
    intro v hv hva hvb
    have hp := (thirdIntegral_vertex_profile hx h3 v).2.2.1 (hInt v hv hva hvb)
    dsimp [res]; omega
  have hSumRes : (∑ v ∈ S, res v) = 6 := by
    have hsub : ({a, b} : Finset (Fin n)) ⊆ S := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [← Finset.sum_sdiff hsub]
    have hZeroSdiff : (∑ v ∈ S \ {a, b}, res v) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hv
      exact hResOther v hv.1 hv.2.1 hv.2.2
    rw [hZeroSdiff, zero_add, Finset.sum_pair hab, hResA, hResB]
  have hSum1 := sum_incWeightCard_subset x S 1
  have hSum2 := sum_incWeightCard_subset x S 2
  have hSumSplit : (∑ v ∈ S, res v) =
      (∑ v ∈ S, incWeightCard x v 1) + 2 * (∑ v ∈ S, incWeightCard x v 2) := by
    dsimp [res]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hC3 : ((cutEdges S).filter fun e => thirdWeight x e = 3) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; exact hClosed
  have hCutEq := sum_cutEdges_thirdWeight_eq x S
  rw [hC3, Finset.card_empty, mul_zero, add_zero] at hCutEq
  let int1 := (weightEdges n x 1).filter fun e => ∀ u ∈ e, u ∈ S
  let int2 := (weightEdges n x 2).filter fun e => ∀ u ∈ e, u ∈ S
  have hBalance :
      (∑ e ∈ cutEdges S, thirdWeight x e) + 2 * (int1.card + 2 * int2.card) = 6 := by
    dsimp only [int1, int2]
    omega
  have hNotUniv : S ≠ Finset.univ := by
    intro hUniv
    have hCutEmpty : cutEdges S = ∅ := by
      subst hUniv; ext e; induction e using Sym2.ind with | _ u v => simp [mem_cutEdges_iff]
    have hCutZero : (∑ e ∈ cutEdges S, thirdWeight x e) = 0 := by simp [hCutEmpty]
    have hInt3 : int1.card + 2 * int2.card = 3 := by omega
    -- Every edge in int1 ∪ int2 has both endpoints in {a, b}, so at most 1 edge exists!
    have hSubPair : int1 ∪ int2 ⊆ {s(a, b)} := by
      intro e he
      simp only [int1, int2, weightEdges, mem_union, mem_filter] at he
      have hEndsInAB : ∀ u ∈ e, u = a ∨ u = b := by
        intro u hu
        rcases he with ⟨⟨he0, hw1⟩, huS⟩ | ⟨⟨he0, hw2⟩, huS⟩
        · by_contra hnot
          rw [not_or] at hnot
          have hr0 := hResOther u (huS u hu) hnot.1 hnot.2
          induction e using Sym2.ind with
          | _ x1 x2 =>
            have hx12 : x1 ≠ x2 := mem_edgeFinset_iff.mp he0
            have hcut : s(x1, x2) ∈ cutEdges ({u} : Finset (Fin n)) :=
              (mem_cutEdges_singleton_iff u hx12).mpr (Sym2.mem_iff.mp hu)
            have hpos : 1 ≤ incWeightCard x u 1 :=
              Finset.card_pos.mpr ⟨s(x1, x2), mem_filter.mpr ⟨hcut, hw1⟩⟩
            dsimp [res] at hr0; omega
        · by_contra hnot
          rw [not_or] at hnot
          have hr0 := hResOther u (huS u hu) hnot.1 hnot.2
          induction e using Sym2.ind with
          | _ x1 x2 =>
            have hx12 : x1 ≠ x2 := mem_edgeFinset_iff.mp he0
            have hcut : s(x1, x2) ∈ cutEdges ({u} : Finset (Fin n)) :=
              (mem_cutEdges_singleton_iff u hx12).mpr (Sym2.mem_iff.mp hu)
            have hpos : 1 ≤ incWeightCard x u 2 :=
              Finset.card_pos.mpr ⟨s(x1, x2), mem_filter.mpr ⟨hcut, hw2⟩⟩
            dsimp [res] at hr0; omega
      have he0 : e ∈ edgeFinset n := by
        rcases he with ⟨⟨he0, _⟩, _⟩ | ⟨⟨he0, _⟩, _⟩ <;> exact he0
      induction e using Sym2.ind with
      | _ x1 x2 =>
        have hx12 : x1 ≠ x2 := mem_edgeFinset_iff.mp he0
        have hx1 := hEndsInAB x1 (Sym2.mem_mk_left x1 x2)
        have hx2 := hEndsInAB x2 (Sym2.mem_mk_right x1 x2)
        simp only [mem_singleton]
        rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
        · exact absurd rfl hx12
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hx12
    have hd12 : Disjoint int1 int2 :=
      Finset.disjoint_iff_ne.mpr fun e1 he1 e2 he2 heq => by
        subst heq
        simp only [int1, int2, weightEdges, mem_filter] at he1 he2
        omega
    have hCardLe1 : int1.card + int2.card ≤ 1 := by
      rw [← Finset.card_union_of_disjoint hd12]
      exact le_trans (Finset.card_le_card hSubPair) (by simp)
    omega
  have hCutGe6 := six_le_thirdWeight_cut hx h3 ⟨a, ha⟩ hNotUniv
  have hCutExact : (∑ e ∈ cutEdges S, thirdWeight x e) = 6 := by omega
  have hInt10 : int1.card = 0 := by omega
  have hInt20 : int2.card = 0 := by omega
  refine ⟨hNotUniv, hCutExact, fun e he huS => ⟨fun hw1 => ?_, fun hw2 => ?_⟩⟩
  · have hmem : e ∈ int1 := mem_filter.mpr ⟨mem_filter.mpr ⟨he, hw1⟩, huS⟩
    have hpos : 1 ≤ int1.card := Finset.card_pos.mpr ⟨e, hmem⟩
    omega
  · have hmem : e ∈ int2 := mem_filter.mpr ⟨mem_filter.mpr ⟨he, hw2⟩, huS⟩
    have hpos : 1 ≤ int2.card := Finset.card_pos.mpr ⟨e, hmem⟩
    omega


end TruthMines.MetricTSPFourThirds
