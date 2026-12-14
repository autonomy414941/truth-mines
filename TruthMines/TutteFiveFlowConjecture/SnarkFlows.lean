import TruthMines.TutteFiveFlowConjecture.SnarkGraph
import TruthMines.TutteFiveFlowConjecture.KleinFourFlow
import TruthMines.TutteFiveFlowConjecture.KleinCubicLocal

/-!
# Explicit Nowhere-Zero `5`-Flow, Bridgelessness, and `r_f ≤ 3` Klein-Four Flow on `flowSnark b`

Constructs an explicit nowhere-zero integer `5`-flow (`flowSnark_hasNowhereZeroIntFlow_five`,
`flowSnark_isBridgeless`) and an explicit `3`-spoke-zero Klein-four flow proving
`flowSnark_flowResistance_le_three` and `flowSnark_weakOddness_le_four`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Explicit Nowhere-Zero `5`-Flow and Bridgelessness for All `b : ℕ` -/

private def xFiveVal : Fin 3 → Fin 10 → ℤ
  | 0, 0 => -3 | 0, 1 => -2 | 0, 2 => -1 | 0, 3 => -1 | 0, 4 => -1
  | 0, 5 => -1 | 0, 6 => -4 | 0, 7 =>  3 | 0, 8 => -1 | 0, 9 => -2
  | 1, 0 => -3 | 1, 1 => -1 | 1, 2 => -2 | 1, 3 => -1 | 1, 4 => -2
  | 1, 5 =>  1 | 1, 6 => -4 | 1, 7 =>  2 | 1, 8 => -2 | 1, 9 => -3
  | 2, 0 => -3 | 2, 1 => -1 | 2, 2 =>  1 | 2, 3 => -1 | 2, 4 => -2
  | 2, 5 => -2 | 2, 6 => -3 | 2, 7 =>  2 | 2, 8 => -1 | 2, 9 => -2

private def cFiveVal : Fin 3 → Fin 11 → ℤ
  | 0, 0 => -3 | 0, 1 => -2 | 0, 2 => -1 | 0, 3 =>  3 | 0, 4 => -1 | 0, 5 => -1
  | 0, 6 => -4 | 0, 7 => -1 | 0, 8 =>  3 | 0, 9 =>  2 | 0, 10 =>  1
  | 1, 0 => -3 | 1, 1 => -2 | 1, 2 => -1 | 1, 3 =>  2 | 1, 4 => -1 | 1, 5 => -1
  | 1, 6 => -3 | 1, 7 => -1 | 1, 8 =>  3 | 1, 9 =>  2 | 1, 10 =>  1
  | 2, 0 => -3 | 2, 1 => -2 | 2, 2 => -4 | 2, 3 => -2 | 2, 4 => -1 | 2, 5 => -1
  | 2, 6 => -2 | 2, 7 => -4 | 2, 8 =>  3 | 2, 9 => -1 | 2, 10 => -2

private def wFiveVal : Fin 3 → Fin 2 → ℤ
  | 0, 0 => -4 | 0, 1 => -3
  | 1, 0 => -4 | 1, 1 => -2
  | 2, 0 => -4 | 2, 1 => -4

private def sFiveVal : Fin 3 → ℤ
  | 0 => 1 | 1 => 1 | 2 => -2

/-- Explicit uniform nowhere-zero integer `5`-flow on `flowSnark b`. -/
def snarkFiveFlow (b : ℕ) : SnarkE b → ℤ
  | .spoke c => sFiveVal c
  | .cInt c e => cFiveVal c e
  | .bInt c _ e => xFiveVal c e
  | .wire c _ t => wFiveVal c t

lemma fin3_neg_one : (-1 : Fin 3) = 2 := by decide
lemma fin3_sub_2 : (2 - 1 : Fin 3) = 1 := by decide

/-- Every member `flowSnark b` (`b : ℕ`) of the infinite snark family admits a nowhere-zero integer
`5`-flow (satisfying Tutte's `5`-Flow Conjecture). -/
theorem flowSnark_hasNowhereZeroIntFlow_five (b : ℕ) :
    HasNowhereZeroIntFlow (flowSnark b) 5 := by
  refine ⟨snarkFiveFlow b, ?_, ?_⟩
  · intro w
    rw [filter_dst_flowSnark_eq b w, filter_src_flowSnark_eq b w]
    cases w with
    | hub =>
      have h01 : (SnarkE.spoke 0 : SnarkE b) ∉ ({.spoke 1, .spoke 2} : Finset (SnarkE b)) := by
        simp
      have h12 : (SnarkE.spoke 1 : SnarkE b) ≠ .spoke 2 := by simp
      simp only [snarkInEdges, snarkOutEdges, Finset.sum_empty,
        Finset.sum_insert h01, Finset.sum_pair h12, snarkFiveFlow, sFiveVal]
      norm_num
    | corner c v =>
      fin_cases c <;> fin_cases v <;>
        simp [snarkInEdges, snarkOutEdges, snarkFiveFlow, cFiveVal, wFiveVal, sFiveVal,
          fin3_neg_one, fin3_sub_2]
    | block c i v =>
      fin_cases c <;> fin_cases v <;>
        simp [snarkInEdges, snarkOutEdges, snarkFiveFlow, xFiveVal, wFiveVal]
  · intro e
    cases e with
    | spoke c =>
      dsimp [snarkFiveFlow]
      have : ∀ c' : Fin 3, sFiveVal c' ≠ 0 ∧ |sFiveVal c'| < 5 := by decide
      exact this c
    | cInt c e₀ =>
      dsimp [snarkFiveFlow]
      have : ∀ (c' : Fin 3) (e' : Fin 11), cFiveVal c' e' ≠ 0 ∧ |cFiveVal c' e'| < 5 := by decide
      exact this c e₀
    | bInt c _ e₀ =>
      dsimp [snarkFiveFlow]
      have : ∀ (c' : Fin 3) (e' : Fin 10), xFiveVal c' e' ≠ 0 ∧ |xFiveVal c' e'| < 5 := by decide
      exact this c e₀
    | wire c _ t =>
      dsimp [snarkFiveFlow]
      have : ∀ (c' : Fin 3) (t' : Fin 2), wFiveVal c' t' ≠ 0 ∧ |wFiveVal c' t'| < 5 := by decide
      exact this c t

/-- Every `flowSnark b` (`b : ℕ`) is bridgeless. -/
theorem flowSnark_isBridgeless (b : ℕ) : IsBridgeless (flowSnark b) := by
  rcases flowSnark_hasNowhereZeroIntFlow_five b with ⟨f, hcirc, hnz⟩
  exact isBridgeless_of_hasNowhereZeroGroupFlow ⟨f, hcirc, fun e => (hnz e).1⟩

/-! ### Explicit Klein-Four Flow Witnessing `r_f(flowSnark b) ≤ 3` and `ω'(flowSnark b) ≤ 4` -/

private def xKleinVal : Fin 10 → ZMod 2 × ZMod 2
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1) | 4 => (1, 1)
  | 5 => (1, 1) | 6 => (1, 1) | 7 => (1, 0) | 8 => (0, 1) | 9 => (1, 0)

private def cKleinVal : Fin 11 → ZMod 2 × ZMod 2
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (0, 1) | 3 => (1, 0) | 4 => (1, 1) | 5 => (1, 1)
  | 6 => (1, 1) | 7 => (1, 1) | 8 => (1, 0) | 9 => (0, 1) | 10 => (1, 0)

/-- Explicit `(ZMod 2 × ZMod 2)`-circulation on `flowSnark b` vanishing exclusively on the three
hub spokes `{spoke 0, spoke 1, spoke 2}`. -/
def snarkKleinFlow (b : ℕ) : SnarkE b → ZMod 2 × ZMod 2
  | .spoke _ => (0, 0)
  | .cInt _ e => cKleinVal e
  | .bInt _ _ e => xKleinVal e
  | .wire _ _ _ => (0, 1)

lemma snarkKleinFlow_isCirculation (b : ℕ) :
    IsCirculation (flowSnark b) (snarkKleinFlow b) := by
  intro w
  rw [filter_dst_flowSnark_eq b w, filter_src_flowSnark_eq b w]
  cases w with
  | hub =>
    have h01 : (SnarkE.spoke 0 : SnarkE b) ∉ ({.spoke 1, .spoke 2} : Finset (SnarkE b)) := by
      simp
    have h12 : (SnarkE.spoke 1 : SnarkE b) ≠ .spoke 2 := by simp
    simp only [snarkInEdges, snarkOutEdges, Finset.sum_empty,
      Finset.sum_insert h01, Finset.sum_pair h12, snarkKleinFlow]
    decide
  | corner c v =>
    fin_cases v <;>
      simp [snarkInEdges, snarkOutEdges, snarkKleinFlow, cKleinVal] <;> decide
  | block c i v =>
    fin_cases v <;>
      simp [snarkInEdges, snarkOutEdges, snarkKleinFlow, xKleinVal] <;> decide

lemma zeroEdges_snarkKleinFlow (b : ℕ) :
    zeroEdges (snarkKleinFlow b) = {.spoke 0, .spoke 1, .spoke 2} := by
  ext e
  simp only [zeroEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  cases e with
  | spoke c => fin_cases c <;> simp [snarkKleinFlow]
  | cInt c e₀ =>
    simp only [reduceCtorEq, or_self, iff_false, snarkKleinFlow]
    have : ∀ e' : Fin 11, cKleinVal e' ≠ 0 := by decide
    exact this e₀
  | bInt c i e₀ =>
    simp only [reduceCtorEq, or_self, iff_false, snarkKleinFlow]
    have : ∀ e' : Fin 10, xKleinVal e' ≠ 0 := by decide
    exact this e₀
  | wire c j t =>
    simp [snarkKleinFlow]

/-- Every `flowSnark b` (`b : ℕ`) has flow resistance at most `3`. -/
theorem flowSnark_flowResistance_le_three (b : ℕ) :
    flowResistance (flowSnark b) ≤ 3 := by
  rw [flowResistance_le_iff, hasFlowResistanceLe_iff_kleinFourZerosLe]
  refine ⟨snarkKleinFlow b, snarkKleinFlow_isCirculation b, ?_⟩
  rw [zeroEdges_snarkKleinFlow b]
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)

/-- Every `flowSnark b` (`b : ℕ`) has weak oddness at most `4` (`ω'(flowSnark b) ≤ 4`). -/
theorem flowSnark_weakOddness_le_four (b : ℕ) :
    weakOddness (flowSnark b) ≤ 4 := by
  apply weakOddness_le_of_hasWeakOddnessLe
  let G := flowSnark b
  let φ := snarkKleinFlow b
  have hcubic := flowSnark_isLooplessCubic b
  have hφ := snarkKleinFlow_isCirculation b
  let a : ZMod 2 × ZMod 2 := (1, 0)
  let bcol : ZMod 2 × ZMod 2 := (0, 1)
  have ha : a ≠ 0 := by decide
  have hbcol : bcol ≠ 0 := by decide
  have hab : a ≠ bcol := by decide
  let F := kempeEdges φ a bcol
  let F₁ := colorEdges φ a
  let D := edgeEndpoints G (zeroEdges φ)
  have hEven : IsEvenFactor G F := isEvenFactor_kempeEdges hcubic hφ ha hbcol hab
  have hsub : F₁ ⊆ F := by
    intro e he
    simp only [F₁, F, colorEdges, kempeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact Or.inl he
  have hhit : ∀ C ∈ factorComponents G F, Odd C.card → (C ∩ D).Nonempty := by
    intro C hC hodd
    rw [factorComponents, Finset.mem_image] at hC
    rcases hC with ⟨v₀, _, rfl⟩
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdeg1 : ∀ w ∈ compOf G F v₀, (incidentEdges G w ∩ F₁).card = 1 := by
      intro w hw
      have hwD : w ∉ D := fun hd =>
        Finset.notMem_empty w (hempty ▸ Finset.mem_inter.mpr ⟨hw, hd⟩)
      exact card_incident_colorEdges_of_notMem_zero hcubic hφ ha hwD
    exact not_odd_card_compOf_of_unit_submatching G F F₁
      (fun e _ => hcubic.1 e) hsub hdeg1 hodd
  have hD_sub : D ⊆ ({.hub, .corner 0 8, .corner 1 8, .corner 2 8} : Finset (SnarkV b)) := by
    intro w hw
    simp only [D, φ, zeroEdges_snarkKleinFlow, edgeEndpoints, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with ⟨e, rfl | rfl | rfl, hsd⟩
    · rcases hsd with rfl | rfl <;> simp [G, flowSnark]
    · rcases hsd with rfl | rfl <;> simp [G, flowSnark]
    · rcases hsd with rfl | rfl <;> simp [G, flowSnark]
  have hD_le4 : D.card ≤ 4 := by
    refine (Finset.card_le_card hD_sub).trans ?_
    have hc3 : ({SnarkV.corner 0 8, .corner 1 8, .corner 2 8} : Finset (SnarkV b)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hc3 1)
  exact ⟨F, hEven, (oddComponentCount_le_card_of_hitting G F D hhit).trans hD_le4⟩

end TruthMines.TutteFiveFlowConjecture
