import TruthMines.TutteFiveFlowConjecture.SubdividedPetersenSeparation

/-!
# Strict Separation Between Directional and Symmetric Conservation Dominance on `subdivGraph petersenGraph k`

Formalizes the concrete counterexample cut `S = {Sum.inl 0, Sum.inr (2, ⟨0, hk⟩)}` (`k ≥ 1`) showing
that on `subdivGraph petersenGraph k` (`flowResistance = k + 1`) and its minimal `4`-flow
`subdivLift k petersenOneZeroFlow`, the symmetric specialization
`hasNowhereZeroIntFlow_five_of_intFourFlow_conservation_oddZero_dominance`
(`3 * m_Z(S) ≤ z(S) + 2 * c₁(S) ∨ 6 * m_Z(S) + 3 * c₃(S) ≤ 2 * z(S) + 3 * c₁(S) + 2 * c₂(S)`)
**fails** for every `k ≥ 1` (`m_Z = z = 1`, `c₁ = 0`, `c₂ = 2`, `c₃ = 2`, giving `3 ≤ 1 ∨ 12 ≤ 6`),
whereas `hasNowhereZeroIntFlow_five_of_intFourFlow_directional_oddZero_dominance` succeeds across
all cuts for every `k : ℕ` (`SubdividedPetersenSeparation.lean`) because the two `|f| = 3` cut
edges at `Sum.inr (2, ⟨0, hk⟩)` have opposite cut directions (`a₃(S) = 1`, `b₃(S) = 1`).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private lemma petersenOneZeroFlow_eq_zero_iff' (e : Fin 15) :
    petersenOneZeroFlow e = 0 ↔ e = 10 := by
  revert e; decide

/-- On `subdivGraph petersenGraph k` for every `k ≥ 1`, the minimal `4`-flow
`subdivLift k petersenOneZeroFlow` violates the symmetric disjunction of
`hasNowhereZeroIntFlow_five_of_intFourFlow_conservation_oddZero_dominance` at
`S = {Sum.inl 0, Sum.inr (2, ⟨0, hk⟩)}`, establishing strict separation between
`directional_oddZero_dominance` (which holds for all `k : ℕ`) and symmetric
`conservation_oddZero_dominance`. -/
theorem subdivPetersen_minimalFourFlow_not_conservation_oddZero_dominance
    {k : ℕ} (hk : 1 ≤ k) :
    let G_k := subdivGraph petersenGraph k
    let f := subdivLift k petersenOneZeroFlow
    ¬ ∀ S : Finset (Fin 10 ⊕ (Fin 15 × Fin k)),
        let z := (cutEdges G_k S ∩ zeroEdges f).card
        let mZ := min z (min (S ∩ oddZeroVerts G_k f).card ((Finset.univ \ S) ∩ oddZeroVerts G_k f).card)
        let c₁ := (cutAbsFiber (cutEdges G_k S) f 1).card
        let c₂ := (cutAbsFiber (cutEdges G_k S) f 2).card
        let c₃ := (cutAbsFiber (cutEdges G_k S) f 3).card
        3 * mZ ≤ z + 2 * c₁ ∨ 6 * mZ + 3 * c₃ ≤ 2 * z + 3 * c₁ + 2 * c₂ := by
  dsimp only
  intro hall
  let G_k := subdivGraph petersenGraph k
  let f := subdivLift k petersenOneZeroFlow
  have hk0 : 0 < k := hk
  let j₀ : Fin k := ⟨0, hk0⟩
  let S : Finset (Fin 10 ⊕ (Fin 15 × Fin k)) := {Sum.inl 0, Sum.inr (2, j₀)}
  have hS := hall S
  let e0 : Fin 15 × Fin (k + 1) := (0, ⟨0, Nat.zero_lt_succ k⟩)
  let e4 : Fin 15 × Fin (k + 1) := (4, ⟨k, Nat.lt_succ_self k⟩)
  let e10 : Fin 15 × Fin (k + 1) := (10, ⟨0, Nat.zero_lt_succ k⟩)
  let e2a : Fin 15 × Fin (k + 1) := (2, ⟨0, Nat.zero_lt_succ k⟩)
  let e2b : Fin 15 × Fin (k + 1) := (2, ⟨1, Nat.succ_lt_succ hk0⟩)
  have hcut : cutEdges G_k S = {e0, e4, e10, e2a, e2b} := by
    ext p
    rw [mem_cutEdges_iff]
    dsimp [CrossesCut, S]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hd0 := Finset.ext_iff.mp (filter_dst_subdiv_inl petersenGraph k 0) p
    have hs0 := Finset.ext_iff.mp (filter_src_subdiv_inl petersenGraph k 0) p
    have hd2 := Finset.ext_iff.mp (filter_dst_subdiv_inr petersenGraph k 2 j₀) p
    have hs2 := Finset.ext_iff.mp (filter_src_subdiv_inr petersenGraph k 2 j₀) p
    have hd0_eq : Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = 0) = {4} := by decide
    have hs0_eq : Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = 0) = {0, 10} := by decide
    rw [hd0_eq] at hd0; rw [hs0_eq] at hs0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton] at hd0 hs0 hd2 hs2
    constructor
    · rintro (⟨hsp | hsp, _⟩ | ⟨_, hdp | hdp⟩)
      · rcases hs0.mp hsp with ⟨a, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rw [hs2.mp hsp]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · rcases hd0.mp hdp with ⟨a, rfl, rfl⟩
        exact Or.inr (Or.inl rfl)
      · rw [hd2.mp hdp]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · refine Or.inl ⟨Or.inl (hs0.mpr ⟨0, Or.inl rfl, rfl⟩), ?_⟩
        rintro (h1 | h2)
        · rcases hd0.mp h1 with ⟨a, rfl, h⟩
          have hf1 : (4 : Fin 15) = 0 := congrArg Prod.fst h; exact absurd hf1 (by decide)
        · have hf1 : (0 : Fin 15) = 2 := congrArg Prod.fst (hd2.mp h2); exact absurd hf1 (by decide)
      · refine Or.inr ⟨?_, Or.inl (hd0.mpr ⟨4, rfl, rfl⟩)⟩
        rintro (h1 | h2)
        · rcases hs0.mp h1 with ⟨a, rfl | rfl, h⟩
          · have hf1 : (0 : Fin 15) = 4 := congrArg Prod.fst h; exact absurd hf1 (by decide)
          · have hf1 : (10 : Fin 15) = 4 := congrArg Prod.fst h; exact absurd hf1 (by decide)
        · have hf1 : (4 : Fin 15) = 2 := congrArg Prod.fst (hs2.mp h2); exact absurd hf1 (by decide)
      · refine Or.inl ⟨Or.inl (hs0.mpr ⟨10, Or.inr rfl, rfl⟩), ?_⟩
        rintro (h1 | h2)
        · rcases hd0.mp h1 with ⟨a, rfl, h⟩
          have hf1 : (4 : Fin 15) = 10 := congrArg Prod.fst h; exact absurd hf1 (by decide)
        · have hf1 : (10 : Fin 15) = 2 := congrArg Prod.fst (hd2.mp h2); exact absurd hf1 (by decide)
      · refine Or.inr ⟨?_, Or.inr (hd2.mpr rfl)⟩
        rintro (h1 | h2)
        · rcases hs0.mp h1 with ⟨a, rfl | rfl, h⟩
          · have hf1 : (0 : Fin 15) = 2 := congrArg Prod.fst h; exact absurd hf1 (by decide)
          · have hf1 : (10 : Fin 15) = 2 := congrArg Prod.fst h; exact absurd hf1 (by decide)
        · have hf2 := congrArg (fun q : Fin 15 × Fin (k + 1) => q.2.1) (hs2.mp h2)
          dsimp [e2a, j₀] at hf2; omega
      · refine Or.inl ⟨Or.inr (hs2.mpr rfl), ?_⟩
        rintro (h1 | h2)
        · rcases hd0.mp h1 with ⟨a, rfl, h⟩
          have hf1 : (4 : Fin 15) = 2 := congrArg Prod.fst h; exact absurd hf1 (by decide)
        · have hf2 := congrArg (fun q : Fin 15 × Fin (k + 1) => q.2.1) (hd2.mp h2)
          dsimp [e2b, j₀] at hf2; omega
  have hz : cutEdges G_k S ∩ zeroEdges f = {e10} := by
    rw [hcut]
    ext p
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, zeroEdges,
      Finset.mem_filter, Finset.mem_univ, true_and, f, subdivLift, petersenOneZeroFlow_eq_zero_iff']
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, h10⟩
      · dsimp [e0] at h10; exact absurd h10 (by decide)
      · dsimp [e4] at h10; exact absurd h10 (by decide)
      · rfl
      · dsimp [e2a] at h10; exact absurd h10 (by decide)
      · dsimp [e2b] at h10; exact absurd h10 (by decide)
    · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩
  have hc1 : cutAbsFiber (cutEdges G_k S) f 1 = ∅ := by
    rw [hcut, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, habs⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
      { dsimp [f, subdivLift, petersenOneZeroFlow, e0, e4, e10, e2a, e2b] at habs; norm_num at habs }
  have hc2 : cutAbsFiber (cutEdges G_k S) f 2 = {e0, e4} := by
    rw [hcut]
    ext p
    simp only [cutAbsFiber, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      f, subdivLift]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, habs⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · dsimp [petersenOneZeroFlow, e10] at habs; norm_num at habs
      · dsimp [petersenOneZeroFlow, e2a] at habs; norm_num at habs
      · dsimp [petersenOneZeroFlow, e2b] at habs; norm_num at habs
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by dsimp [petersenOneZeroFlow, e0]; norm_num⟩
      · exact ⟨Or.inr (Or.inl rfl), by dsimp [petersenOneZeroFlow, e4]; norm_num⟩
  have hc3 : cutAbsFiber (cutEdges G_k S) f 3 = {e2a, e2b} := by
    rw [hcut]
    ext p
    simp only [cutAbsFiber, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      f, subdivLift]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, habs⟩
      · dsimp [petersenOneZeroFlow, e0] at habs; norm_num at habs
      · dsimp [petersenOneZeroFlow, e4] at habs; norm_num at habs
      · dsimp [petersenOneZeroFlow, e10] at habs; norm_num at habs
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by dsimp [petersenOneZeroFlow, e2a]; norm_num⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), by dsimp [petersenOneZeroFlow, e2b]; norm_num⟩
  have hne_04 : e0 ≠ e4 := by
    intro h; have hf1 : (0 : Fin 15) = 4 := congrArg Prod.fst h; exact absurd hf1 (by decide)
  have hne_2ab : e2a ≠ e2b := by
    intro h; have := congrArg (fun q : Fin 15 × Fin (k + 1) => q.2.1) h; dsimp [e2a, e2b] at this; omega
  have hS_odd : S ∩ oddZeroVerts G_k f = {Sum.inl 0} := by
    rw [oddZeroVerts_subdivPetersenOneZero_eq]
    ext w
    simp [S]
  have hSc_odd : (Finset.univ \ S) ∩ oddZeroVerts G_k f = {Sum.inl 5} := by
    rw [oddZeroVerts_subdivPetersenOneZero_eq]
    ext w
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, S]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · exact False.elim (hne (Or.inl rfl))
      · rfl
    · rintro rfl
      refine ⟨?_, Or.inr rfl⟩
      rintro (h | h)
      · exact absurd (Sum.inl.inj h) (by decide)
      · nomatch h
  rw [hz, hc1, hc2, hc3, hS_odd, hSc_odd, Finset.card_singleton, Finset.card_singleton,
    Finset.card_singleton, Finset.card_empty, Finset.card_pair hne_04,
    Finset.card_pair hne_2ab] at hS
  omega

end TruthMines.TutteFiveFlowConjecture
