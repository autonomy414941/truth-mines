import TruthMines.TutteFiveFlowConjecture.MinimalZeroKempeSep

/-!
# Quantitative Zero-to-Color Dominance and `4 |C ∩ Z(φ)| ≤ |C|` on Minimal `4`-Flows

Strengthens the qualitative `3`-color necessity theorem on even subgraphs of minimal Klein-four
circulations (`exists_all_three_colors_on_evenSubgraph_with_zero_of_minimal`) to an exact
quantitative dominance inequality across every nonzero color fiber:

1. `exists_kleinFour_swap_zero_and_color_on_evenSubgraph`:
   for any Klein-four circulation `φ`, any loopless even subgraph `C ⊆ E`, and any nonzero color
   `c ≠ 0`, adding `c` along `C` produces a Klein-four circulation `φ'` whose zero set outside `C`
   is unchanged and whose zero set inside `C` equals `C ∩ colorEdges φ c`, so
   `zeroEdges φ' = (zeroEdges φ \ C) ∪ (C ∩ colorEdges φ c)`.
2. `zero_inter_le_color_inter_of_evenSubgraph_minimal`:
   when `(zeroEdges φ).card = flowResistance G`, every nonzero color `c ≠ 0` satisfies
   `(C ∩ zeroEdges φ).card ≤ (C ∩ colorEdges φ c).card`.
3. `four_mul_zero_inter_le_card_of_evenSubgraph_minimal` &
   `four_mul_zero_inter_le_card_of_intFourFlow_evenSubgraph_minimal`:
   summing over all four elements of `ZMod 2 × ZMod 2` yields `4 * (C ∩ zeroEdges φ).card ≤ C.card`
   (and hence `4 * (C ∩ zeroEdges f).card ≤ C.card` for every minimal integer `4`-flow `f`).
4. Cycle-exclusion & zero-shifting corollaries:
   - every loopless even subgraph `C` with `C.card < 8` (including all `4`-, `5`-, `6`-, and
     `7`-cycles) contains **at most `1`** zero edge of any minimal `4`-flow;
   - every loopless even subgraph `C` with `C.card < 12` (including all cycles of length `≤ 11`)
     contains **at most `2`** zero edges of any minimal `4`-flow;
   - whenever `C.card = 4 * (C ∩ zeroEdges φ).card`, every nonzero color fiber on `C` has
     cardinality `(C ∩ zeroEdges φ).card`, and adding `c ≠ 0` along `C` shifts `C ∩ zeroEdges φ`
     onto `C ∩ colorEdges φ c` while preserving global zero-minimality.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private lemma klein_add_self_zero (x : ZMod 2 × ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma klein_eq_iff_sum_zero (x y : ZMod 2 × ZMod 2) : x = y ↔ x + y = 0 := by
  fin_cases x <;> fin_cases y <;> decide

private lemma klein_add_eq_zero_iff (x c : ZMod 2 × ZMod 2) : x + c = 0 ↔ x = c :=
  (klein_eq_iff_sum_zero x c).symm

/-- **Even-Subgraph Color-Addition Zero-Swap Lemma**:
adding a nonzero color `c` along a loopless even subgraph `C` preserves Kirchhoff conservation in
`ZMod 2 × ZMod 2` and replaces `C ∩ zeroEdges φ` by `C ∩ colorEdges φ c`:
`zeroEdges φ' = (zeroEdges φ \ C) ∪ (C ∩ colorEdges φ c)`. -/
theorem exists_kleinFour_swap_zero_and_color_on_evenSubgraph
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {C : Finset E} (hloopC : ∀ e ∈ C, G.src e ≠ G.dst e)
    (heven : ∀ v : V, Even (incidentEdges G v ∩ C).card)
    (c : ZMod 2 × ZMod 2) :
    ∃ φ' : E → ZMod 2 × ZMod 2,
      IsCirculation G φ' ∧
      zeroEdges φ' = (zeroEdges φ \ C) ∪ (C ∩ colorEdges φ c) := by
  let δ : E → ZMod 2 × ZMod 2 := fun e => if e ∈ C then c else 0
  have hδ_circ : IsCirculation G δ := by
    intro v
    let Cin := (Finset.univ.filter (fun e => G.dst e = v)) ∩ C
    let Cout := (Finset.univ.filter (fun e => G.src e = v)) ∩ C
    have hsum_in : (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), δ e) = Cin.card • c := by
      dsimp [δ, Cin]
      rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter (fun e => G.dst e = v)).filter (fun e => e ∈ C) =
          (Finset.univ.filter (fun e => G.dst e = v)) ∩ C := by
        ext e; simp
      rw [hf, Finset.sum_const]
    have hsum_out : (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), δ e) = Cout.card • c := by
      dsimp [δ, Cout]
      rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter (fun e => G.src e = v)).filter (fun e => e ∈ C) =
          (Finset.univ.filter (fun e => G.src e = v)) ∩ C := by
        ext e; simp
      rw [hf, Finset.sum_const]
    have hdisj : Disjoint Cin Cout := by
      rw [Finset.disjoint_left]
      intro e hin hout
      have heC : e ∈ C := (Finset.mem_inter.mp hin).2
      have hd : G.dst e = v := (Finset.mem_filter.mp (Finset.mem_inter.mp hin).1).2
      have hs : G.src e = v := (Finset.mem_filter.mp (Finset.mem_inter.mp hout).1).2
      exact hloopC e heC (hs.trans hd.symm)
    have hunion : Cin ∪ Cout = incidentEdges G v ∩ C := by
      ext e; simp [Cin, Cout, incidentEdges, or_and_right]
    have hcard : Cin.card + Cout.card = (incidentEdges G v ∩ C).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [hsum_in, hsum_out, klein_eq_iff_sum_zero, ← add_nsmul, hcard]
    rcases heven v with ⟨k, hk⟩
    rw [hk, ← two_mul, mul_nsmul', two_nsmul, klein_add_self_zero]
  refine ⟨fun e => φ e + δ e, fun v => ?_, ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hφ v, hδ_circ v]
  · ext e
    simp only [zeroEdges, colorEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, δ]
    by_cases heC : e ∈ C
    · simp [heC, klein_add_eq_zero_iff]
    · simp [heC]

/-- **Quantitative Zero-to-Color Dominance on Minimal Klein-Four Even Subgraphs**:
for every minimal Klein-four circulation `φ` (`(zeroEdges φ).card = flowResistance G`), every
loopless even subgraph `C`, and every color `c : ZMod 2 × ZMod 2` (in particular every nonzero
color `c ≠ 0`), `(C ∩ zeroEdges φ).card ≤ (C ∩ colorEdges φ c).card`. -/
theorem zero_inter_le_color_inter_of_evenSubgraph_minimal
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmin : (zeroEdges φ).card = flowResistance G)
    {C : Finset E} (hloopC : ∀ e ∈ C, G.src e ≠ G.dst e)
    (heven : ∀ v : V, Even (incidentEdges G v ∩ C).card)
    (c : ZMod 2 × ZMod 2) :
    (C ∩ zeroEdges φ).card ≤ (C ∩ colorEdges φ c).card := by
  rcases exists_kleinFour_swap_zero_and_color_on_evenSubgraph hφ hloopC heven c with
    ⟨φ', hφ', hZ'⟩
  have hdisj' : Disjoint (zeroEdges φ \ C) (C ∩ colorEdges φ c) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hcard' : (zeroEdges φ').card =
      (zeroEdges φ \ C).card + (C ∩ colorEdges φ c).card := by
    rw [hZ', Finset.card_union_of_disjoint hdisj']
  have hpart : (zeroEdges φ).card =
      (zeroEdges φ \ C).card + (C ∩ zeroEdges φ).card := by
    have hun : (zeroEdges φ \ C) ∪ (C ∩ zeroEdges φ) = zeroEdges φ := by
      ext e; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hdisj : Disjoint (zeroEdges φ \ C) (C ∩ zeroEdges φ) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
    conv_lhs => rw [← hun]
    exact Finset.card_union_of_disjoint hdisj
  have hrf_le : flowResistance G ≤ (zeroEdges φ').card :=
    (flowResistance_le_iff G _).mpr
      ((hasFlowResistanceLe_iff_kleinFourZerosLe G _).mpr ⟨φ', hφ', le_rfl⟩)
  omega

private lemma card_eq_kleinFour_fiber_sum
    {E : Type} [Fintype E] [DecidableEq E] (C : Finset E) (φ : E → ZMod 2 × ZMod 2) :
    C.card =
      (C ∩ zeroEdges φ).card +
      (C ∩ colorEdges φ (1, 0)).card +
      (C ∩ colorEdges φ (0, 1)).card +
      (C ∩ colorEdges φ (1, 1)).card := by
  have h1 : C.card = ∑ e ∈ C, 1 := by simp
  have h0 : (C ∩ zeroEdges φ).card = ∑ e ∈ C, (if φ e = 0 then 1 else 0) := by
    have heq : C ∩ zeroEdges φ = C.filter (fun e => φ e = 0) := by
      ext e; simp [zeroEdges]
    rw [heq, Finset.card_filter]
  have hc : ∀ c : ZMod 2 × ZMod 2,
      (C ∩ colorEdges φ c).card = ∑ e ∈ C, (if φ e = c then 1 else 0) := by
    intro c
    have heq : C ∩ colorEdges φ c = C.filter (fun e => φ e = c) := by
      ext e; simp [colorEdges]
    rw [heq, Finset.card_filter]
  rw [h1, h0, hc (1, 0), hc (0, 1), hc (1, 1),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hval : φ e = 0 ∨ φ e = (1, 0) ∨ φ e = (0, 1) ∨ φ e = (1, 1) := by
     generalize φ e = x; fin_cases x <;> decide
  rcases hval with h | h | h | h <;> (rw [h]; decide)

/-- **Minimal Klein-Four Even-Subgraph `4 |C ∩ Z(φ)| ≤ |C|` Density Bound**:
every loopless even subgraph `C` of a finite oriented multigraph `G` has size at least four times
its number of zero edges in any minimal Klein-four circulation `φ`
(`(zeroEdges φ).card = flowResistance G`). -/
theorem four_mul_zero_inter_le_card_of_evenSubgraph_minimal
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmin : (zeroEdges φ).card = flowResistance G)
    {C : Finset E} (hloopC : ∀ e ∈ C, G.src e ≠ G.dst e)
    (heven : ∀ v : V, Even (incidentEdges G v ∩ C).card) :
    4 * (C ∩ zeroEdges φ).card ≤ C.card := by
  have h10 := zero_inter_le_color_inter_of_evenSubgraph_minimal hφ hmin hloopC heven (1, 0)
  have h01 := zero_inter_le_color_inter_of_evenSubgraph_minimal hφ hmin hloopC heven (0, 1)
  have h11 := zero_inter_le_color_inter_of_evenSubgraph_minimal hφ hmin hloopC heven (1, 1)
  have hsum := card_eq_kleinFour_fiber_sum C φ
  omega

/-- **Minimal Integer `4`-Flow Even-Subgraph `4 |C ∩ Z(f)| ≤ |C|` Density Bound**:
every loopless even subgraph `C` has size at least four times its number of zero edges in any
minimal integer `4`-flow `f` (`(zeroEdges f).card = flowResistance G`). -/
theorem four_mul_zero_inter_le_card_of_intFourFlow_evenSubgraph_minimal
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {f : E → ℤ} (hf : IsIntFourFlow G f)
    (hmin : (zeroEdges f).card = flowResistance G)
    {C : Finset E} (hloopC : ∀ e ∈ C, G.src e ≠ G.dst e)
    (heven : ∀ v : V, Even (incidentEdges G v ∩ C).card) :
    4 * (C ∩ zeroEdges f).card ≤ C.card := by
  rcases (exists_intFourFlow_zeroSubset_iff_kleinFour G (zeroEdges f)).mp
      ⟨f, hf, Finset.Subset.refl _⟩ with ⟨φ, hφ, hZ_sub⟩
  have hZ_eq : zeroEdges φ = zeroEdges f := by
    apply Finset.eq_of_subset_of_card_le hZ_sub
    have hrf_le : flowResistance G ≤ (zeroEdges φ).card :=
      (flowResistance_le_iff G _).mpr
        ((hasFlowResistanceLe_iff_kleinFourZerosLe G _).mpr ⟨φ, hφ, le_rfl⟩)
    omega
  rw [← hZ_eq]
  exact four_mul_zero_inter_le_card_of_evenSubgraph_minimal hφ (hZ_eq ▸ hmin) hloopC heven

/-- **Short-Cycle Multi-Zero Exclusion (`|C| < 8 → |C ∩ Z(f)| ≤ 1`)**:
no loopless even subgraph (and in particular no cycle) of length `< 8` (`≤ 7`) can contain two or
more zero edges of any minimal integer `4`-flow `f`. -/
theorem zero_inter_le_one_of_intFourFlow_evenSubgraph_card_lt_eight
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {f : E → ℤ} (hf : IsIntFourFlow G f)
    (hmin : (zeroEdges f).card = flowResistance G)
    {C : Finset E} (hloopC : ∀ e ∈ C, G.src e ≠ G.dst e)
    (heven : ∀ v : V, Even (incidentEdges G v ∩ C).card)
    (hcard : C.card < 8) :
    (C ∩ zeroEdges f).card ≤ 1 := by
  have h4 := four_mul_zero_inter_le_card_of_intFourFlow_evenSubgraph_minimal hf hmin hloopC heven
  omega

/-- **Medium-Cycle Triple-Zero Exclusion (`|C| < 12 → |C ∩ Z(f)| ≤ 2`)**:
no loopless even subgraph (and in particular no cycle) of length `< 12` (`≤ 11`) can contain three
or more zero edges of any minimal integer `4`-flow `f`. -/
theorem zero_inter_le_two_of_intFourFlow_evenSubgraph_card_lt_twelve
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {f : E → ℤ} (hf : IsIntFourFlow G f)
    (hmin : (zeroEdges f).card = flowResistance G)
    {C : Finset E} (hloopC : ∀ e ∈ C, G.src e ≠ G.dst e)
    (heven : ∀ v : V, Even (incidentEdges G v ∩ C).card)
    (hcard : C.card < 12) :
    (C ∩ zeroEdges f).card ≤ 2 := by
  have h4 := four_mul_zero_inter_le_card_of_intFourFlow_evenSubgraph_minimal hf hmin hloopC heven
  omega

/-- **Minimal-Zero Equidistribution & Zero-Shifting on Tight `|C| = 4 |C ∩ Z(φ)|` Even Subgraphs**:
whenever a loopless even subgraph `C` attains `C.card = 4 * (C ∩ zeroEdges φ).card` on a minimal
Klein-four circulation `φ`, every nonzero color `c ≠ 0` satisfies
`(C ∩ colorEdges φ c).card = (C ∩ zeroEdges φ).card` and adding `c` along `C` produces another
minimal Klein-four circulation `φ'` (`(zeroEdges φ').card = flowResistance G`) shifting the zeros
in `C` onto `C ∩ colorEdges φ c`. -/
theorem exists_minimal_kleinFour_shift_zeros_of_card_eq_four_mul
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmin : (zeroEdges φ).card = flowResistance G)
    {C : Finset E} (hloopC : ∀ e ∈ C, G.src e ≠ G.dst e)
    (heven : ∀ v : V, Even (incidentEdges G v ∩ C).card)
    (htight : C.card = 4 * (C ∩ zeroEdges φ).card)
    (c : ZMod 2 × ZMod 2) (hc : c ≠ 0) :
    (C ∩ colorEdges φ c).card = (C ∩ zeroEdges φ).card ∧
    ∃ φ' : E → ZMod 2 × ZMod 2,
      IsCirculation G φ' ∧
      (zeroEdges φ').card = flowResistance G ∧
      zeroEdges φ' = (zeroEdges φ \ C) ∪ (C ∩ colorEdges φ c) := by
  have h10 := zero_inter_le_color_inter_of_evenSubgraph_minimal hφ hmin hloopC heven (1, 0)
  have h01 := zero_inter_le_color_inter_of_evenSubgraph_minimal hφ hmin hloopC heven (0, 1)
  have h11 := zero_inter_le_color_inter_of_evenSubgraph_minimal hφ hmin hloopC heven (1, 1)
  have hsum := card_eq_kleinFour_fiber_sum C φ
  have hce : (C ∩ colorEdges φ c).card = (C ∩ zeroEdges φ).card := by
    have hc_cases : c = (1, 0) ∨ c = (0, 1) ∨ c = (1, 1) := by
      fin_cases c
      · exact False.elim (hc rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    rcases hc_cases with rfl | rfl | rfl <;> omega
  rcases exists_kleinFour_swap_zero_and_color_on_evenSubgraph hφ hloopC heven c with
    ⟨φ', hφ', hZ'⟩
  have hdisj' : Disjoint (zeroEdges φ \ C) (C ∩ colorEdges φ c) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hpart : (zeroEdges φ).card =
      (zeroEdges φ \ C).card + (C ∩ zeroEdges φ).card := by
    have hun : (zeroEdges φ \ C) ∪ (C ∩ zeroEdges φ) = zeroEdges φ := by
      ext e; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hdisj : Disjoint (zeroEdges φ \ C) (C ∩ zeroEdges φ) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
    conv_lhs => rw [← hun]
    exact Finset.card_union_of_disjoint hdisj
  have hcard' : (zeroEdges φ').card = flowResistance G := by
    rw [hZ', Finset.card_union_of_disjoint hdisj', hce, ← hpart, hmin]
  exact ⟨hce, φ', hφ', hcard', hZ'⟩

end TruthMines.TutteFiveFlowConjecture
