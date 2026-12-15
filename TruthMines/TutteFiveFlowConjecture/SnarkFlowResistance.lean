import TruthMines.TutteFiveFlowConjecture.SnarkFlows

/-!
# Gadget Boundary-Cut Characterizations on `flowSnark b`

Proves exact incoming and outgoing cut-edge formulas (`inCutEdges_blockVerts`,
`outCutEdges_blockVerts`, `inCutEdges_cornerVerts`, `outCutEdges_cornerVerts`) for the `8`-vertex
`X`-blocks and `9`-vertex corner `5`-poles of `flowSnark b`, shared across `SnarkTwoFactorParity`
and `SnarkOddness`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Gadget Boundary Cuts and Exact Flow Resistance `r_f(flowSnark b) = 3` for `b ≥ 5` -/

/-- The `8` vertices belonging to chain `c`, block `i`. -/
def blockVerts (b : ℕ) (c : Fin 3) (i : Fin b) : Finset (SnarkV b) :=
  Finset.univ.image (SnarkV.block c i)

/-- The `9` vertices belonging to corner `c`. -/
def cornerVerts (b : ℕ) (c : Fin 3) : Finset (SnarkV b) :=
  Finset.univ.image (SnarkV.corner c)

lemma mem_blockVerts_iff (b : ℕ) (c : Fin 3) (i : Fin b) (w : SnarkV b) :
    w ∈ blockVerts b c i ↔ ∃ v : Fin 8, w = .block c i v := by
  simp [blockVerts, eq_comm]

private lemma mem_cornerVerts_iff (b : ℕ) (c : Fin 3) (w : SnarkV b) :
    w ∈ cornerVerts b c ↔ ∃ v : Fin 9, w = .corner c v := by
  simp [cornerVerts, eq_comm]

lemma inCutEdges_blockVerts (b : ℕ) (c : Fin 3) (i : Fin b) :
    inCutEdges (flowSnark b) (blockVerts b c i) = {.wire c i.castSucc 0, .wire c i.castSucc 1} := by
  ext e
  simp only [inCutEdges, Finset.mem_filter, Finset.mem_univ, true_and, mem_blockVerts_iff,
    Finset.mem_insert, Finset.mem_singleton]
  cases e with
  | spoke c₀ => simp [flowSnark]
  | cInt c₀ e₀ => simp [flowSnark]
  | bInt c₀ i₀ e₀ =>
    simp only [flowSnark, SnarkV.block.injEq, exists_and_left, exists_eq']
    tauto
  | wire c₀ j₀ t₀ =>
    dsimp [flowSnark, wireSrc, wireDst]
    constructor
    · rintro ⟨hsrc, v, hdst⟩
      by_cases hlt : (j₀ : ℕ) < b
      · simp only [hlt, ↓reduceDIte, SnarkV.block.injEq] at hdst
        rcases hdst with ⟨rfl, hij, _⟩
        have hj : j₀ = i.castSucc := by apply Fin.ext; simpa using congrArg Fin.val hij
        subst hj
        fin_cases t₀
        · exact Or.inl rfl
        · exact Or.inr rfl
      · simp [hlt] at hdst
    · have hsrc_not : ∀ t : Fin 2, ¬∃ v : Fin 8, wireSrc b c i.castSucc t = .block c i v := by
        intro t
        dsimp [wireSrc]
        split_ifs with hz
        · simp
        · simp only [SnarkV.block.injEq, true_and, not_exists]
          intro v h
          have hv := congrArg Fin.val h.1
          dsimp at hv hz; omega
      simp only [SnarkE.wire.injEq]
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨hsrc_not 0, xLeftTerm 0, by simp [i.isLt]⟩
      · exact ⟨hsrc_not 1, xLeftTerm 1, by simp [i.isLt]⟩

lemma outCutEdges_blockVerts (b : ℕ) (c : Fin 3) (i : Fin b) :
    outCutEdges (flowSnark b) (blockVerts b c i) = {.wire c i.succ 0, .wire c i.succ 1} := by
  ext e
  simp only [outCutEdges, Finset.mem_filter, Finset.mem_univ, true_and, mem_blockVerts_iff,
    Finset.mem_insert, Finset.mem_singleton]
  cases e with
  | spoke c₀ => simp [flowSnark]
  | cInt c₀ e₀ => simp [flowSnark]
  | bInt c₀ i₀ e₀ =>
    simp only [flowSnark, SnarkV.block.injEq, exists_and_left, exists_eq']
    tauto
  | wire c₀ j₀ t₀ =>
    dsimp [flowSnark, wireSrc, wireDst]
    constructor
    · rintro ⟨⟨v, hsrc⟩, hdst⟩
      by_cases hz : (j₀ : ℕ) = 0
      · simp [hz] at hsrc
      · simp only [hz, ↓reduceDIte, SnarkV.block.injEq] at hsrc
        rcases hsrc with ⟨rfl, hij, _⟩
        have hj : j₀ = i.succ := by
          apply Fin.ext
          have hv := congrArg Fin.val hij
          dsimp at hv ⊢; omega
        subst hj
        fin_cases t₀
        · exact Or.inl rfl
        · exact Or.inr rfl
    · have hsrc_in : ∀ t : Fin 2, ∃ v : Fin 8, wireSrc b c i.succ t = .block c i v := by
        intro t
        have hnz : ¬((i.succ : ℕ) = 0) := by simp
        refine ⟨xRightTerm t, ?_⟩
        simp only [wireSrc, hnz, ↓reduceDIte, SnarkV.block.injEq, true_and, and_true]
        apply Fin.ext; simp
      have hdst_not : ∀ t : Fin 2, ¬∃ v : Fin 8, wireDst b c i.succ t = .block c i v := by
        intro t
        dsimp [wireDst]
        split_ifs with hlt
        · simp only [SnarkV.block.injEq, true_and, not_exists]
          intro v h
          have hv := congrArg Fin.val h.1
          dsimp at hv; omega
        · simp
      simp only [SnarkE.wire.injEq]
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨hsrc_in 0, hdst_not 0⟩
      · exact ⟨hsrc_in 1, hdst_not 1⟩

lemma inCutEdges_cornerVerts (b : ℕ) (c : Fin 3) :
    inCutEdges (flowSnark b) (cornerVerts b c) =
      {.spoke c, .wire (c - 1) (Fin.last b) 0, .wire (c - 1) (Fin.last b) 1} := by
  ext e
  simp only [inCutEdges, Finset.mem_filter, Finset.mem_univ, true_and, mem_cornerVerts_iff,
    Finset.mem_insert, Finset.mem_singleton]
  cases e with
  | spoke c₀ =>
    simp [flowSnark, eq_comm]
  | cInt c₀ e₀ =>
    simp only [flowSnark, SnarkV.corner.injEq, exists_and_left, exists_eq']
    tauto
  | bInt c₀ i₀ e₀ => simp [flowSnark]
  | wire c₀ j₀ t₀ =>
    dsimp [flowSnark, wireSrc, wireDst]
    constructor
    · rintro ⟨hsrc, v, hdst⟩
      by_cases hlt : (j₀ : ℕ) < b
      · simp [hlt] at hdst
      · simp only [hlt, ↓reduceDIte, SnarkV.corner.injEq, fin3_add_one_eq_iff] at hdst
        have hj : j₀ = Fin.last b := by apply Fin.ext; dsimp [Fin.last]; omega
        rcases hdst with ⟨rfl, _⟩
        subst hj
        fin_cases t₀
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · have hsrc_not : ∀ t : Fin 2, ¬∃ v : Fin 9, wireSrc b (c - 1) (Fin.last b) t = .corner c v := by
        intro t
        dsimp [wireSrc]
        split_ifs with hz
        · simp only [SnarkV.corner.injEq, not_exists]
          intro v h
          have hc_ne : ∀ c' : Fin 3, c' - 1 ≠ c' := by decide
          exact hc_ne c h.1
        · simp
      have hdst_in : ∀ t : Fin 2, ∃ v : Fin 9, wireDst b (c - 1) (Fin.last b) t = .corner c v := by
        intro t
        have hc_add : ∀ c' : Fin 3, (c' - 1) + 1 = c' := by decide
        exact ⟨cLeftTerm t, by simp [wireDst, hc_add c]⟩
      rintro (h | h | h)
      · cases h
      · rcases SnarkE.wire.inj h with ⟨rfl, rfl, rfl⟩
        exact ⟨hsrc_not 0, hdst_in 0⟩
      · rcases SnarkE.wire.inj h with ⟨rfl, rfl, rfl⟩
        exact ⟨hsrc_not 1, hdst_in 1⟩

lemma outCutEdges_cornerVerts (b : ℕ) (c : Fin 3) :
    outCutEdges (flowSnark b) (cornerVerts b c) = {.wire c 0 0, .wire c 0 1} := by
  ext e
  simp only [outCutEdges, Finset.mem_filter, Finset.mem_univ, true_and, mem_cornerVerts_iff,
    Finset.mem_insert, Finset.mem_singleton]
  cases e with
  | spoke c₀ => simp [flowSnark]
  | cInt c₀ e₀ =>
    simp only [flowSnark, SnarkV.corner.injEq, exists_and_left, exists_eq']
    tauto
  | bInt c₀ i₀ e₀ => simp [flowSnark]
  | wire c₀ j₀ t₀ =>
    dsimp [flowSnark, wireSrc, wireDst]
    constructor
    · rintro ⟨⟨v, hsrc⟩, hdst⟩
      by_cases hz : (j₀ : ℕ) = 0
      · simp only [hz, ↓reduceDIte, SnarkV.corner.injEq] at hsrc
        have hj0 : j₀ = 0 := Fin.ext hz
        rcases hsrc with ⟨rfl, _⟩
        subst hj0
        fin_cases t₀
        · exact Or.inl rfl
        · exact Or.inr rfl
      · simp [hz] at hsrc
    · have hsrc_in : ∀ t : Fin 2, ∃ v : Fin 9, wireSrc b c 0 t = .corner c v :=
        fun t => ⟨cRightTerm t, by simp [wireSrc]⟩
      have hdst_not : ∀ t : Fin 2, ¬∃ v : Fin 9, wireDst b c 0 t = .corner c v := by
        intro t
        dsimp [wireDst]
        by_cases hlt : 0 < b
        · simp [hlt]
        · simp only [hlt, ↓reduceDIte, SnarkV.corner.injEq, not_exists]
          intro v h
          have hc_ne : ∀ c' : Fin 3, c' + 1 ≠ c' := by decide
          exact hc_ne c h.1
      simp only [SnarkE.wire.injEq]
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨hsrc_in 0, hdst_not 0⟩
      · exact ⟨hsrc_in 1, hdst_not 1⟩

end TruthMines.TutteFiveFlowConjecture
