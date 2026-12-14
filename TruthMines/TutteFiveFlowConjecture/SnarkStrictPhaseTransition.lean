import TruthMines.TutteFiveFlowConjecture.FlowResistanceSnarkFamily
import TruthMines.TutteFiveFlowConjecture.FiveFlowAugmentation
import TruthMines.TutteFiveFlowConjecture.SnarkCyclicFourConn
import TruthMines.TutteFiveFlowConjecture.SnarkGirthFive

/-!
# Strict Snark Phase-Transition Theorem and `r_f = 3` Augmentation Witness

Combines `SnarkCyclicFourConn` and `SnarkGirthFive` with `FlowResistanceSnarkFamily` and
`FiveFlowAugmentation` to prove:

1. **`flowSnark_isStrictSnark` & `exists_strictSnark_flowResistance_three_oddness_ge`**:
   for every `b ≥ 5`, `flowSnark b` is a strict snark (Fiol–Mazzuoccolo–Steffen 2018 §1.1) with
   `flowResistance = 3`, `weakOddness ≤ 4`, and `b ≤ oddness`.
2. **`flowSnark_witnesses_signAlignedAugmentation`**:
   explicit uniform circulations `(snarkPsi1 b, snarkPsi2 b, snarkAugG b)` on `flowSnark b`
   (`b : ℕ`) satisfying `hasNowhereZeroIntFlow_five_of_signAlignedAugmentation` with active
   residual support across all three nonzero Klein-four fibers.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- **Class `2` Property of `flowSnark b` for `b ≥ 5`**:
`flowSnark b` admits no nowhere-zero integer `4`-flow (hence no Tait `3`-edge-colouring). -/
theorem flowSnark_not_hasNowhereZeroIntFlow_four {b : ℕ} (hb : 5 ≤ b) :
    ¬ HasNowhereZeroIntFlow (flowSnark b) 4 := by
  intro h4
  rcases h4 with ⟨f, hf_circ, hf_nz⟩
  have hrf0 : flowResistance (flowSnark b) ≤ 0 := by
    rw [flowResistance_le_iff]
    refine ⟨f, ⟨hf_circ, fun e => (hf_nz e).2⟩, ?_⟩
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    exact (hf_nz e).1 (Finset.mem_filter.mp he).2
  have hrf3 := flowSnark_flowResistance_eq_three hb
  omega

/-- **Strict Snark Theorem (`flowSnark b` is a Strict Snark for Every `b ≥ 5`)**:
`flowSnark b` satisfies all five axioms of Fiol–Mazzuoccolo–Steffen (2018, §1.1) strict snarks:
loopless cubic, connected and `3`-edge-connected, cyclically `4`-edge-connected, girth `≥ 5`
(exact girth `5`), and class `2` (`¬ HasNowhereZeroIntFlow (flowSnark b) 4`). -/
theorem flowSnark_isStrictSnark {b : ℕ} (hb : 5 ≤ b) :
    IsStrictSnark (flowSnark b) :=
  ⟨flowSnark_isLooplessCubic b,
   flowSnark_three_le_cutEdges_of_nonempty_proper b,
   flowSnark_isCyclicallyFourEdgeConnected b,
   flowSnark_hasGirthAtLeast_five b,
   flowSnark_not_hasNowhereZeroIntFlow_four hb⟩

/-- **Strict Snark Flow-Resistance Phase-Transition Theorem (`r_f = 3`, `ω' ≤ 4`, `ω → ∞`)**:
for every target bound `B : ℕ`, there exists an explicit finite **strict snark** `G` (girth `5`,
`3`-edge-connected, cyclically `4`-edge-connected, class `2` loopless cubic) admitting a
nowhere-zero integer `5`-flow such that `flowResistance G = 3`, `weakOddness G ≤ 4`, and
`B ≤ oddness G`. -/
theorem exists_strictSnark_flowResistance_three_oddness_ge (B : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V) (_ : DecidableEq E)
      (G : OrientedGraph V E),
      IsStrictSnark G ∧
      HasNowhereZeroIntFlow G 5 ∧
      flowResistance G = 3 ∧
      weakOddness G ≤ 4 ∧
      B ≤ oddness G := by
  let b := max B 5
  refine ⟨SnarkV b, SnarkE b, inferInstance, inferInstance, inferInstance, inferInstance,
    flowSnark b,
    flowSnark_isStrictSnark (Nat.le_max_right B 5),
    flowSnark_hasNowhereZeroIntFlow_five b,
    flowSnark_flowResistance_eq_three (Nat.le_max_right B 5),
    flowSnark_weakOddness_le_four b,
    (Nat.le_max_left B 5).trans (flowSnark_oddness_ge b)⟩

/-! ### Explicit All-Three-Color Residual Augmentation Witness on `flowSnark b` -/

private def xPsi1 : Fin 10 → ℤ
  | 0 => 1 | 1 => 0 | 2 => -1 | 3 => -1 | 4 => 1
  | 5 => 1 | 6 => -1 | 7 => 1 | 8 => 0 | 9 => -1

private def cPsi1 : Fin 11 → ℤ
  | 0 => 1 | 1 => 0 | 2 => 0 | 3 => -1 | 4 => -1 | 5 => 1
  | 6 => 1 | 7 => -1 | 8 => 1 | 9 => 0 | 10 => -1

private def xPsi2 : Fin 10 → ℤ
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => -1
  | 5 => 1 | 6 => 1 | 7 => 0 | 8 => 1 | 9 => 0

private def cPsi2 : Fin 11 → ℤ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => -1 | 5 => -1
  | 6 => 1 | 7 => 1 | 8 => 0 | 9 => 1 | 10 => 0

private def wPsi2 : Fin 2 → ℤ
  | 0 => -1 | 1 => 1

private def sAugG : Fin 3 → ℤ
  | 0 => 1 | 1 => 1 | 2 => -2

private def wAugG : Fin 3 → Fin 2 → ℤ
  | 0, _ => 0
  | 1, 0 => 0 | 1, 1 => 1
  | 2, 0 => -1 | 2, 1 => 0

private def cAugG : Fin 3 → Fin 11 → ℤ
  | 0, 2 => 1 | 0, 4 => -1 | 0, 6 => 1 | 0, 10 => -1
  | 1, 2 => 1 | 1, 6 => 1
  | 2, 1 => 1 | 2, 2 => -1 | 2, 3 => -1 | 2, 5 => -1
  | _, _ => 0

private def xAugG : Fin 3 → Fin 10 → ℤ
  | 1, 2 => -1 | 1, 5 => 1
  | 2, 3 => -1 | 2, 7 => 1 | 2, 8 => 1
  | _, _ => 0

/-- First `{-1, 0, +1}`-circulation coordinate `ψ₁` on `flowSnark b`. -/
def snarkPsi1 (b : ℕ) : SnarkE b → ℤ
  | .spoke _ => 0
  | .cInt _ e => cPsi1 e
  | .bInt _ _ e => xPsi1 e
  | .wire _ _ _ => 0

/-- Second `{-1, 0, +1}`-circulation coordinate `ψ₂` on `flowSnark b`. -/
def snarkPsi2 (b : ℕ) : SnarkE b → ℤ
  | .spoke _ => 0
  | .cInt _ e => cPsi2 e
  | .bInt _ _ e => xPsi2 e
  | .wire _ _ t => wPsi2 t

/-- Residual integer circulation `g` on `flowSnark b` witnessing
`hasNowhereZeroIntFlow_five_of_signAlignedAugmentation` across all three nonzero Klein-four color
fibers. -/
def snarkAugG (b : ℕ) : SnarkE b → ℤ
  | .spoke c => sAugG c
  | .cInt c e => cAugG c e
  | .bInt c _ e => xAugG c e
  | .wire c _ t => wAugG c t

private lemma fin3_neg1_eq : (-1 : Fin 3) = 2 := by decide
private lemma fin3_2_sub1_eq : (2 - 1 : Fin 3) = 1 := by decide

/-- **Non-Vacuous `r_f = 3` Sign-Aligned Augmentation Theorem on `flowSnark b` (`b : ℕ`)**:
the explicit circulations `(snarkPsi1 b, snarkPsi2 b, snarkAugG b)` on `flowSnark b` satisfy every
hypothesis of `hasNowhereZeroIntFlow_five_of_signAlignedAugmentation`, have `snarkAugG b` actively
supported on all three nonzero Klein-four fibers `(±1, 0)`, `(0, ±1)`, and `(±1, ±1)`, and yield a
nowhere-zero integer `5`-flow directly via `hasNowhereZeroIntFlow_five_of_signAlignedAugmentation`. -/
theorem flowSnark_witnesses_signAlignedAugmentation (b : ℕ) :
    IsCirculation (flowSnark b) (snarkPsi1 b) ∧
    IsCirculation (flowSnark b) (snarkPsi2 b) ∧
    IsCirculation (flowSnark b) (snarkAugG b) ∧
    (∃ e : SnarkE b, snarkPsi1 b e ≠ 0 ∧ snarkPsi2 b e = 0 ∧ snarkAugG b e ≠ 0) ∧
    (∃ e : SnarkE b, snarkPsi1 b e = 0 ∧ snarkPsi2 b e ≠ 0 ∧ snarkAugG b e ≠ 0) ∧
    (∃ e : SnarkE b, snarkPsi1 b e ≠ 0 ∧ snarkPsi2 b e ≠ 0 ∧ snarkAugG b e ≠ 0) ∧
    HasNowhereZeroIntFlow (flowSnark b) 5 := by
  have h01_sp : (SnarkE.spoke 0 : SnarkE b) ∉ ({.spoke 1, .spoke 2} : Finset (SnarkE b)) := by simp
  have h12_sp : (SnarkE.spoke 1 : SnarkE b) ≠ .spoke 2 := by simp
  have hψ₁_circ : IsCirculation (flowSnark b) (snarkPsi1 b) := by
    intro w
    rw [filter_dst_flowSnark_eq b w, filter_src_flowSnark_eq b w]
    cases w with
    | hub =>
      simp [snarkInEdges, snarkOutEdges, Finset.sum_insert h01_sp, Finset.sum_pair h12_sp, snarkPsi1]
    | corner c v =>
      fin_cases c <;> fin_cases v <;>
        simp [snarkInEdges, snarkOutEdges, snarkPsi1, cPsi1, fin3_neg1_eq, fin3_2_sub1_eq]
    | block c i v =>
      fin_cases c <;> fin_cases v <;>
        simp [snarkInEdges, snarkOutEdges, snarkPsi1, xPsi1]
  have hψ₂_circ : IsCirculation (flowSnark b) (snarkPsi2 b) := by
    intro w
    rw [filter_dst_flowSnark_eq b w, filter_src_flowSnark_eq b w]
    cases w with
    | hub =>
      simp [snarkInEdges, snarkOutEdges, Finset.sum_insert h01_sp, Finset.sum_pair h12_sp, snarkPsi2]
    | corner c v =>
      fin_cases c <;> fin_cases v <;>
        simp [snarkInEdges, snarkOutEdges, snarkPsi2, cPsi2, wPsi2, fin3_neg1_eq, fin3_2_sub1_eq]
    | block c i v =>
      fin_cases c <;> fin_cases v <;>
        simp [snarkInEdges, snarkOutEdges, snarkPsi2, xPsi2, wPsi2]
  have hg_circ : IsCirculation (flowSnark b) (snarkAugG b) := by
    intro w
    rw [filter_dst_flowSnark_eq b w, filter_src_flowSnark_eq b w]
    cases w with
    | hub =>
      simp [snarkInEdges, snarkOutEdges, Finset.sum_insert h01_sp, Finset.sum_pair h12_sp,
        snarkAugG, sAugG]
    | corner c v =>
      fin_cases c <;> fin_cases v <;>
        simp [snarkInEdges, snarkOutEdges, snarkAugG, cAugG, wAugG, sAugG,
          fin3_neg1_eq, fin3_2_sub1_eq]
    | block c i v =>
      fin_cases c <;> fin_cases v <;>
        simp [snarkInEdges, snarkOutEdges, snarkAugG, xAugG, wAugG]
  have hcPsi1_abs : ∀ e₀ : Fin 11, |cPsi1 e₀| ≤ 1 := by decide
  have hxPsi1_abs : ∀ e₀ : Fin 10, |xPsi1 e₀| ≤ 1 := by decide
  have hcPsi2_abs : ∀ e₀ : Fin 11, |cPsi2 e₀| ≤ 1 := by decide
  have hxPsi2_abs : ∀ e₀ : Fin 10, |xPsi2 e₀| ≤ 1 := by decide
  have hwPsi2_abs : ∀ t : Fin 2, |wPsi2 t| ≤ 1 := by decide
  have hψ₁_abs : ∀ e : SnarkE b, |snarkPsi1 b e| ≤ 1 := by
    intro e; cases e with
    | spoke _ => simp [snarkPsi1]
    | cInt _ e₀ => exact hcPsi1_abs e₀
    | bInt _ _ e₀ => exact hxPsi1_abs e₀
    | wire _ _ _ => simp [snarkPsi1]
  have hψ₂_abs : ∀ e : SnarkE b, |snarkPsi2 b e| ≤ 1 := by
    intro e; cases e with
    | spoke _ => simp [snarkPsi2]
    | cInt _ e₀ => exact hcPsi2_abs e₀
    | bInt _ _ e₀ => exact hxPsi2_abs e₀
    | wire _ _ t => exact hwPsi2_abs t
  have hsZero : ∀ c : Fin 3, sAugG c ≠ 0 ∧ |sAugG c| ≤ 4 := by decide
  have hcZero : ∀ (c : Fin 3) (e₀ : Fin 11),
      cPsi1 e₀ = 0 → cPsi2 e₀ = 0 → cAugG c e₀ ≠ 0 ∧ |cAugG c e₀| ≤ 4 := by decide
  have hxZero : ∀ (c : Fin 3) (e₀ : Fin 10),
      xPsi1 e₀ = 0 → xPsi2 e₀ = 0 → xAugG c e₀ ≠ 0 ∧ |xAugG c e₀| ≤ 4 := by decide
  have hwZero : ∀ (c : Fin 3) (t : Fin 2),
      wPsi2 t = 0 → wAugG c t ≠ 0 ∧ |wAugG c t| ≤ 4 := by decide
  have hzero : ∀ e : SnarkE b, snarkPsi1 b e = 0 → snarkPsi2 b e = 0 →
      snarkAugG b e ≠ 0 ∧ |snarkAugG b e| ≤ 4 := by
    intro e; cases e with
    | spoke c => intro _ _; exact hsZero c
    | cInt c e₀ => exact hcZero c e₀
    | bInt c _ e₀ => exact hxZero c e₀
    | wire c _ t => intro _; exact hwZero c t
  have hcBoth : ∀ (c : Fin 3) (e₀ : Fin 11),
      cPsi1 e₀ ≠ 0 → cPsi2 e₀ ≠ 0 → cAugG c e₀ = 0 ∨ cAugG c e₀ = cPsi2 e₀ := by decide
  have hxBoth : ∀ (c : Fin 3) (e₀ : Fin 10),
      xPsi1 e₀ ≠ 0 → xPsi2 e₀ ≠ 0 → xAugG c e₀ = 0 ∨ xAugG c e₀ = xPsi2 e₀ := by decide
  have hboth : ∀ e : SnarkE b, snarkPsi1 b e ≠ 0 → snarkPsi2 b e ≠ 0 →
      snarkAugG b e = 0 ∨ snarkAugG b e = snarkPsi2 b e := by
    intro e; cases e with
    | spoke _ => intro h; exact False.elim (h rfl)
    | cInt c e₀ => exact hcBoth c e₀
    | bInt c _ e₀ => exact hxBoth c e₀
    | wire _ _ _ => intro h; exact False.elim (h rfl)
  have hcPsi2_only : ∀ (c : Fin 3) (e₀ : Fin 11),
      cPsi1 e₀ = 0 → cPsi2 e₀ ≠ 0 →
      cAugG c e₀ = 0 ∨ cAugG c e₀ = cPsi2 e₀ ∨ cAugG c e₀ = 2 * cPsi2 e₀ ∨
      cAugG c e₀ = -cPsi2 e₀ ∨ cAugG c e₀ = -3 * cPsi2 e₀ ∨ cAugG c e₀ = -4 * cPsi2 e₀ := by
    decide
  have hxPsi2_only : ∀ (c : Fin 3) (e₀ : Fin 10),
      xPsi1 e₀ = 0 → xPsi2 e₀ ≠ 0 →
      xAugG c e₀ = 0 ∨ xAugG c e₀ = xPsi2 e₀ ∨ xAugG c e₀ = 2 * xPsi2 e₀ ∨
      xAugG c e₀ = -xPsi2 e₀ ∨ xAugG c e₀ = -3 * xPsi2 e₀ ∨ xAugG c e₀ = -4 * xPsi2 e₀ := by
    decide
  have hwPsi2_only : ∀ (c : Fin 3) (t : Fin 2),
      wPsi2 t ≠ 0 →
      wAugG c t = 0 ∨ wAugG c t = wPsi2 t ∨ wAugG c t = 2 * wPsi2 t ∨
      wAugG c t = -wPsi2 t ∨ wAugG c t = -3 * wPsi2 t ∨ wAugG c t = -4 * wPsi2 t := by
    decide
  have hψ₂_only : ∀ e : SnarkE b, snarkPsi1 b e = 0 → snarkPsi2 b e ≠ 0 →
      snarkAugG b e = 0 ∨ snarkAugG b e = snarkPsi2 b e ∨
      snarkAugG b e = 2 * snarkPsi2 b e ∨ snarkAugG b e = -snarkPsi2 b e ∨
      snarkAugG b e = -3 * snarkPsi2 b e ∨ snarkAugG b e = -4 * snarkPsi2 b e := by
    intro e; cases e with
    | spoke _ => intro _ h; exact False.elim (h rfl)
    | cInt c e₀ => exact hcPsi2_only c e₀
    | bInt c _ e₀ => exact hxPsi2_only c e₀
    | wire c _ t => intro _; exact hwPsi2_only c t
  have hcPsi1_only : ∀ (c : Fin 3) (e₀ : Fin 11),
      cPsi2 e₀ = 0 → cPsi1 e₀ ≠ 0 →
      cAugG c e₀ = 0 ∨ cAugG c e₀ = cPsi1 e₀ ∨ cAugG c e₀ = 2 * cPsi1 e₀ ∨
      cAugG c e₀ = 3 * cPsi1 e₀ ∨ cAugG c e₀ = -2 * cPsi1 e₀ ∨
      cAugG c e₀ = -3 * cPsi1 e₀ ∨ cAugG c e₀ = -4 * cPsi1 e₀ := by
    decide
  have hxPsi1_only : ∀ (c : Fin 3) (e₀ : Fin 10),
      xPsi2 e₀ = 0 → xPsi1 e₀ ≠ 0 →
      xAugG c e₀ = 0 ∨ xAugG c e₀ = xPsi1 e₀ ∨ xAugG c e₀ = 2 * xPsi1 e₀ ∨
      xAugG c e₀ = 3 * xPsi1 e₀ ∨ xAugG c e₀ = -2 * xPsi1 e₀ ∨
      xAugG c e₀ = -3 * xPsi1 e₀ ∨ xAugG c e₀ = -4 * xPsi1 e₀ := by
    decide
  have hψ₁_only : ∀ e : SnarkE b, snarkPsi2 b e = 0 → snarkPsi1 b e ≠ 0 →
      snarkAugG b e = 0 ∨ snarkAugG b e = snarkPsi1 b e ∨
      snarkAugG b e = 2 * snarkPsi1 b e ∨ snarkAugG b e = 3 * snarkPsi1 b e ∨
      snarkAugG b e = -2 * snarkPsi1 b e ∨ snarkAugG b e = -3 * snarkPsi1 b e ∨
      snarkAugG b e = -4 * snarkPsi1 b e := by
    intro e; cases e with
    | spoke _ => intro _ h; exact False.elim (h rfl)
    | cInt c e₀ => exact hcPsi1_only c e₀
    | bInt c _ e₀ => exact hxPsi1_only c e₀
    | wire _ _ _ => intro _ h; exact False.elim (h rfl)
  refine ⟨hψ₁_circ, hψ₂_circ, hg_circ,
    ⟨.cInt 2 3, by simp [snarkPsi1, cPsi1], by simp [snarkPsi2, cPsi2], by simp [snarkAugG, cAugG]⟩,
    ⟨.cInt 0 2, by simp [snarkPsi1, cPsi1], by simp [snarkPsi2, cPsi2], by simp [snarkAugG, cAugG]⟩,
    ⟨.cInt 0 4, by simp [snarkPsi1, cPsi1], by simp [snarkPsi2, cPsi2], by simp [snarkAugG, cAugG]⟩,
    hasNowhereZeroIntFlow_five_of_signAlignedAugmentation
      hψ₁_circ hψ₂_circ hg_circ hψ₁_abs hψ₂_abs hzero hboth hψ₂_only hψ₁_only⟩

end TruthMines.TutteFiveFlowConjecture
