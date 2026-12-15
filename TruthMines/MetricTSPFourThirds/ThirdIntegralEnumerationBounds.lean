import TruthMines.MetricTSPFourThirds.ThirdIntegralOnePathReduction

/-!
# Third-Integral `|E_{1/3}| ≠ 1`, `ν = 2` Simplicity Cap, and `ν ≥ 3` Pairwise Multiplicity Bounds

Completes the finite-enumeration structural bounds directly on `subtourLP n` (`3 ≤ n`):
1. **Impossibility of `|E_{1/3}| = 1` (`t₁ ≠ 1`, `ν ≠ 2k - 1`) for All `n ≥ 3`**
   (`card_oneThirdEdges_ne_one_of_isThirdIntegral`): proves directly on `subtourLP n` via the
   weight-`3` connected component of an endpoint and `onePath_component_tight_cut_and_loopless`
   that `(weightEdges n x 1).card ≠ 1`.
2. **`ν = 2` Simplicity Bound (`card_crossEdges_le_four_of_disjoint_le_two`)**: between two
   disjoint active endpoint sets `A₁, A₂ ⊆ Fin n` of size `≤ 2`, at most `4` off-diagonal edges
   exist (`2 + k ≤ 4 ⟹ k ≤ 2`).
3. **`ν ≥ 3` Pairwise Multiplicity Bound `W(S₁, S₂) ≤ 3`**
   (`pairwise_thirdWeight_le_three_of_disjoint_core_components`): for any two disjoint nonempty
   core components `S₁, S₂` with `S₁ ∪ S₂ ≠ Finset.univ` (`ν ≥ 3`) and tight scaled cut `6`,
   the inter-component scaled weight is at most `3`, justifying the `6` pair states `0..5`.
-/

set_option autoImplicit false

namespace TruthMines.MetricTSPFourThirds

open Finset SimpleGraph

/-- Simple graph on `Fin n` formed by the `x(e) = 1` (`thirdWeight x e = 3`) edges. -/
def weightThreeGraph {n : ℕ} (x : Sym2 (Fin n) → ℝ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ thirdWeight x s(u, v) = 3
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Impossibility of `|E_{1/3}| = 1` (`t₁ ≠ 1`, ruling out `ν = 2k - 1`) for All `n ≥ 3`**:
No third-integral `x ∈ subtourLP n` has `(weightEdges n x 1).card = 1`. -/
theorem card_oneThirdEdges_ne_one_of_isThirdIntegral {n : ℕ} (_hn : 3 ≤ n)
    {x : Sym2 (Fin n) → ℝ} (hx : x ∈ subtourLP n) (h3 : IsThirdIntegral n x) :
    (weightEdges n x 1).card ≠ 1 := by
  classical
  intro hCard1
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hCard1
  have he₀_mem : e₀ ∈ weightEdges n x 1 := by rw [he₀]; exact mem_singleton_self e₀
  simp only [weightEdges, mem_filter] at he₀_mem
  induction e₀ using Sym2.ind with
  | _ x₀ y₀ =>
    have hxy : x₀ ≠ y₀ := mem_edgeFinset_iff.mp he₀_mem.1
    have hw1 : thirdWeight x s(x₀, y₀) = 1 := he₀_mem.2
    have hInc1 : ∀ v : Fin n,
        incWeightCard x v 1 = if (v = x₀ ∨ v = y₀) then 1 else 0 := by
      intro v
      have hfilt :
          ((cutEdges ({v} : Finset (Fin n))).filter fun e => thirdWeight x e = 1) =
            if (v = x₀ ∨ v = y₀) then {s(x₀, y₀)} else ∅ := by
        ext e
        simp only [mem_filter]
        constructor
        · rintro ⟨hcut, hw⟩
          have heW1 : e ∈ weightEdges n x 1 :=
            mem_filter.mpr ⟨cutEdges_subset_edgeFinset _ hcut, hw⟩
          rw [he₀, mem_singleton] at heW1
          subst heW1
          have hvxy : v = x₀ ∨ v = y₀ := (mem_cutEdges_singleton_iff v hxy).mp hcut
          simp [hvxy]
        · intro hR
          split_ifs at hR with hvxy
          · rw [mem_singleton] at hR
            subst hR
            exact ⟨(mem_cutEdges_singleton_iff v hxy).mpr hvxy, hw1⟩
          · simp at hR
      dsimp [incWeightCard]
      rw [hfilt]
      split_ifs <;> simp
    have hd3_x0 : incWeightCard x x₀ 3 = 1 := by
      have h1 : incWeightCard x x₀ 1 = 1 := by simp [hInc1 x₀]
      have hp := thirdIntegral_vertex_profile hx h3 x₀
      have hle2 := hp.2.1
      have hnot2 : incWeightCard x x₀ 3 ≠ 2 := fun h2 => by have := (hp.2.2.1 h2).1; omega
      have hnot0 : incWeightCard x x₀ 3 ≠ 0 := fun h0 => by
        rcases hp.2.2.2.2 h0 with ⟨m, hm⟩; omega
      omega
    have hd3_y0 : incWeightCard x y₀ 3 = 1 := by
      have h1 : incWeightCard x y₀ 1 = 1 := by simp [hInc1 y₀]
      have hp := thirdIntegral_vertex_profile hx h3 y₀
      have hle2 := hp.2.1
      have hnot2 : incWeightCard x y₀ 3 ≠ 2 := fun h2 => by have := (hp.2.2.1 h2).1; omega
      have hnot0 : incWeightCard x y₀ 3 ≠ 0 := fun h0 => by
        rcases hp.2.2.2.2 h0 with ⟨m, hm⟩; omega
      omega
    have hd3_other : ∀ v : Fin n, v ≠ x₀ → v ≠ y₀ →
        incWeightCard x v 3 = 0 ∨ incWeightCard x v 3 = 2 := by
      intro v hvx hvy
      have h0 : incWeightCard x v 1 = 0 := by simp [hInc1 v, hvx, hvy]
      have hp := thirdIntegral_vertex_profile hx h3 v
      have hle2 := hp.2.1
      have hnot1 : incWeightCard x v 3 ≠ 1 := fun h1 => by
        have := (hp.2.2.2.1 h1).2; omega
      omega
    let G₃ := weightThreeGraph x
    let C : Finset (Fin n) := Finset.univ.filter fun v => G₃.Reachable x₀ v
    have hx₀C : x₀ ∈ C := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl x₀⟩
    have hClosedC : ∀ e ∈ cutEdges C, thirdWeight x e ≠ 3 := by
      intro e he hw3
      induction e using Sym2.ind with
      | _ u w =>
        have huw : u ≠ w := mem_edgeFinset_iff.mp (cutEdges_subset_edgeFinset _ he)
        have hadj : G₃.Adj u w := ⟨huw, hw3⟩
        rw [mem_cutEdges_iff] at he
        rcases he with ⟨huC, hwC⟩ | ⟨hwC, huC⟩
        · have hr : G₃.Reachable x₀ u := (mem_filter.mp huC).2
          exact hwC (mem_filter.mpr ⟨mem_univ _, hr.trans hadj.reachable⟩)
        · have hr : G₃.Reachable x₀ w := (mem_filter.mp hwC).2
          exact huC (mem_filter.mpr ⟨mem_univ _, hr.trans hadj.symm.reachable⟩)
    have hSum3Mod : (∑ v ∈ C, incWeightCard x v 3) % 2 = 0 := by
      have hs := sum_incWeightCard_subset x C 3
      have hC3 : ((cutEdges C).filter fun e => thirdWeight x e = 3) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; exact hClosedC
      rw [hC3, Finset.card_empty, add_zero] at hs
      omega
    have hy₀C : y₀ ∈ C := by
      by_contra hyNot
      have hRestTwo :
          (∑ v ∈ C.erase x₀, incWeightCard x v 3) =
            2 * (∑ v ∈ C.erase x₀, incWeightCard x v 3 / 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvx : v ≠ x₀ := (Finset.mem_erase.mp hv).1
        have hvy : v ≠ y₀ := fun h => hyNot (h ▸ (Finset.mem_erase.mp hv).2)
        have ho := hd3_other v hvx hvy
        omega
      have hSplit : (∑ v ∈ C, incWeightCard x v 3) =
          incWeightCard x x₀ 3 + ∑ v ∈ C.erase x₀, incWeightCard x v 3 := by
        rw [← Finset.add_sum_erase C _ hx₀C]
      rw [hSplit, hd3_x0, hRestTwo] at hSum3Mod
      omega
    have hIntC : ∀ v ∈ C, v ≠ x₀ → v ≠ y₀ → incWeightCard x v 3 = 2 := by
      intro v hvC hvx hvy
      obtain ⟨p⟩ := (mem_filter.mp hvC).2
      have hAdjFromV : ∃ u : Fin n, G₃.Adj v u := by
        cases p.reverse with
        | nil => exact absurd rfl hvx
        | @cons _ u _ hadj _ => exact ⟨u, hadj⟩
      obtain ⟨u, hvu_ne, hvu_w3⟩ := hAdjFromV
      have hcut : s(v, u) ∈ cutEdges ({v} : Finset (Fin n)) :=
        (mem_cutEdges_singleton_iff v hvu_ne).mpr (Or.inl rfl)
      have hpos : 1 ≤ incWeightCard x v 3 :=
        Finset.card_pos.mpr ⟨s(v, u), mem_filter.mpr ⟨hcut, hvu_w3⟩⟩
      rcases hd3_other v hvx hvy with h0 | h2
      · omega
      · exact h2
    have hLoopless :=
      (onePath_component_tight_cut_and_loopless hx h3 C hxy hx₀C hy₀C
        hClosedC hd3_x0 hd3_y0 hIntC).2.2
    have hEnds : ∀ u ∈ s(x₀, y₀), u ∈ C := by
      intro u hu
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
    exact (hLoopless s(x₀, y₀) he₀_mem.1 hEnds).1 hw1

/-- **`ν = 2` Simplicity Bound**:
Between any two disjoint active vertex sets `A₁, A₂ ⊆ Fin n` of cardinalities `A₁.card ≤ 2`
and `A₂.card ≤ 2`, at most `4` unordered edges in `edgeFinset n` have one endpoint in `A₁`
and one endpoint in `A₂` (`2 + k = |E(K)| ≤ 4 ⟹ k ≤ 2`). -/
theorem card_crossEdges_le_four_of_disjoint_le_two {n : ℕ}
    (A₁ A₂ : Finset (Fin n)) (hA₁ : A₁.card ≤ 2) (hA₂ : A₂.card ≤ 2) :
    ((edgeFinset n).filter fun e => ∃ u ∈ A₁, ∃ v ∈ A₂, e = s(u, v)).card ≤ 4 := by
  classical
  have hSub :
      ((edgeFinset n).filter fun e => ∃ u ∈ A₁, ∃ v ∈ A₂, e = s(u, v)) ⊆
        (A₁ ×ˢ A₂).image (fun p => s(p.1, p.2)) := by
    intro e he
    simp only [mem_filter] at he
    rcases he.2 with ⟨u, hu, v, hv, rfl⟩
    exact mem_image.mpr ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, rfl⟩
  calc
    ((edgeFinset n).filter fun e => ∃ u ∈ A₁, ∃ v ∈ A₂, e = s(u, v)).card
        ≤ ((A₁ ×ˢ A₂).image (fun p => s(p.1, p.2))).card := Finset.card_le_card hSub
    _ ≤ (A₁ ×ˢ A₂).card := Finset.card_image_le
    _ = A₁.card * A₂.card := Finset.card_product A₁ A₂
    _ ≤ 2 * 2 := Nat.mul_le_mul hA₁ hA₂
    _ = 4 := rfl

/-- **`ν ≥ 3` Pairwise Multiplicity Bound `W(S₁, S₂) ≤ 3`**:
For any two disjoint nonempty core components `S₁, S₂ ⊆ Fin n` with `S₁ ∪ S₂ ≠ Finset.univ`
(`ν ≥ 3`) and tight scaled cut `∑ e ∈ cutEdges Sᵢ, thirdWeight x e = 6` (`i = 1, 2`),
the inter-component scaled weight `∑ e ∈ cutEdges S₁ ∩ cutEdges S₂, thirdWeight x e` is at most `3`,
establishing completeness of the `6` loopless pair states `(m₂, m₁)` with `2m₂ + m₁ ≤ 3`. -/
theorem pairwise_thirdWeight_le_three_of_disjoint_core_components {n : ℕ}
    {x : Sym2 (Fin n) → ℝ} (hx : x ∈ subtourLP n) (h3 : IsThirdIntegral n x)
    {S₁ S₂ : Finset (Fin n)} (hDisj : Disjoint S₁ S₂)
    (hNe₁ : S₁.Nonempty) (hProper : S₁ ∪ S₂ ≠ Finset.univ)
    (hCut₁ : (∑ e ∈ cutEdges S₁, thirdWeight x e) = 6)
    (hCut₂ : (∑ e ∈ cutEdges S₂, thirdWeight x e) = 6) :
    (∑ e ∈ cutEdges S₁ ∩ cutEdges S₂, thirdWeight x e) ≤ 3 := by
  classical
  have hUnionNe : (S₁ ∪ S₂).Nonempty := hNe₁.mono Finset.subset_union_left
  have hCutUnion := six_le_thirdWeight_cut hx h3 hUnionNe hProper
  have hRewrite : ∀ T : Finset (Sym2 (Fin n)), T ⊆ edgeFinset n →
      (∑ e ∈ T, thirdWeight x e) =
        ∑ e ∈ edgeFinset n, if e ∈ T then thirdWeight x e else 0 := by
    intro T hT
    rw [← Finset.sum_filter]
    have hsub : (edgeFinset n).filter (fun e => e ∈ T) = T := by
      ext e; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hT h
    rw [hsub]
  have hId :
      (∑ e ∈ cutEdges S₁, thirdWeight x e) + (∑ e ∈ cutEdges S₂, thirdWeight x e) =
        (∑ e ∈ cutEdges (S₁ ∪ S₂), thirdWeight x e) +
          2 * (∑ e ∈ cutEdges S₁ ∩ cutEdges S₂, thirdWeight x e) := by
    rw [hRewrite _ (cutEdges_subset_edgeFinset S₁),
      hRewrite _ (cutEdges_subset_edgeFinset S₂),
      hRewrite _ (cutEdges_subset_edgeFinset (S₁ ∪ S₂)),
      hRewrite _ (Finset.inter_subset_left.trans (cutEdges_subset_edgeFinset S₁)),
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_inter, mem_cutEdges_iff, mem_union]
      have hNotBothU : ¬ (u ∈ S₁ ∧ u ∈ S₂) := fun ⟨h1, h2⟩ =>
        Finset.disjoint_left.mp hDisj h1 h2
      have hNotBothV : ¬ (v ∈ S₁ ∧ v ∈ S₂) := fun ⟨h1, h2⟩ =>
        Finset.disjoint_left.mp hDisj h1 h2
      by_cases hu1 : u ∈ S₁ <;> by_cases hu2 : u ∈ S₂ <;>
        by_cases hv1 : v ∈ S₁ <;> by_cases hv2 : v ∈ S₂ <;>
        simp_all <;> omega
  omega

end TruthMines.MetricTSPFourThirds
