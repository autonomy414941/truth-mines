import TruthMines.TutteFiveFlowConjecture.DoubleAugmentationFiveFlow
import TruthMines.TutteFiveFlowConjecture.SnarkStrictPhaseTransition

/-!
# Explicit `F = f₀ + 2h` Double-Augmentation Witness on `flowSnark b` (`r_f = 3`, `ω → ∞`)

Constructs an explicit minimal-zero integer `4`-flow `snarkMinFourFlow b`
(`zeroEdges (snarkMinFourFlow b) = {.spoke 0, .spoke 1, .spoke 2}`, cardinality `3`, equal to
`flowResistance (flowSnark b)` for `b ≥ 5`) together with an integer circulation
`snarkDoubleAugH b` and zero-spoke orientation `snarkDoubleAugZFlip b` directly witnessing all
conditions of `exists_doubleAugmentation_fiveFlow_iff_cut_margin` (`DoubleAugmentationFiveFlow.lean`):

- `F = snarkMinFourFlow b + 2 * snarkDoubleAugH b` is a nowhere-zero integer `5`-flow on
  `flowSnark b` for every `b : ℕ`;
- every `|f₀(e)| = 2` edge preserves sign (`0 < f₀(e) * (f₀(e) + 2 * h(e))`);
- every zero spoke `e ∈ zeroEdges (snarkMinFourFlow b)` has strictly positive oriented shift
  `0 < (if snarkDoubleAugZFlip b e then -h(e) else h(e)) ∈ {1, 2}`;
- consequently, by `exists_doubleAugmentation_fiveFlow_iff_cut_margin`, `snarkMinFourFlow b`
  satisfies the exact Hoffman double-augmentation cut-margin inequality across *every* vertex cut
  `S ⊆ SnarkV b` of `flowSnark b`.

This complements `flowSnark_witnesses_signAlignedAugmentation` (`SnarkStrictPhaseTransition.lean`),
which independently witnesses the `F = ψ₁ + 2ψ₂ + g` sign-aligned residual augmentation theorem of
`CycleCoverAugmentation.lean`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private def xMinF0 : Fin 3 → Fin 10 → ℤ
  | 0, 0 => -2 | 0, 1 => -1 | 0, 2 => -2 | 0, 3 => -1 | 0, 4 => -1
  | 0, 5 =>  1 | 0, 6 =>  1 | 0, 7 =>  2 | 0, 8 =>  3 | 0, 9 =>  2
  | 1, 0 => -3 | 1, 1 => -2 | 1, 2 => -1 | 1, 3 =>  1 | 1, 4 => -1
  | 1, 5 => -1 | 1, 6 =>  1 | 1, 7 =>  1 | 1, 8 =>  2 | 1, 9 =>  3
  | 2, 0 => -2 | 2, 1 => -1 | 2, 2 => -2 | 2, 3 => -1 | 2, 4 => -1
  | 2, 5 =>  1 | 2, 6 =>  1 | 2, 7 =>  2 | 2, 8 =>  3 | 2, 9 =>  2

private def cMinF0 : Fin 3 → Fin 11 → ℤ
  | 0, 0 => -2 | 0, 1 => -1 | 0, 2 => -1 | 0, 3 => -2 | 0, 4 => -1 | 0, 5 => -1
  | 0, 6 =>  1 | 0, 7 =>  1 | 0, 8 =>  2 | 0, 9 =>  3 | 0, 10 =>  2
  | 1, 0 => -2 | 1, 1 => -1 | 1, 2 => -1 | 1, 3 => -2 | 1, 4 => -1 | 1, 5 => -1
  | 1, 6 =>  1 | 1, 7 =>  1 | 1, 8 =>  1 | 1, 9 =>  2 | 1, 10 =>  1
  | 2, 0 => -1 | 2, 1 =>  1 | 2, 2 =>  1 | 2, 3 => -1 | 2, 4 => -1 | 2, 5 => -2
  | 2, 6 =>  2 | 2, 7 =>  1 | 2, 8 =>  1 | 2, 9 =>  2 | 2, 10 =>  1

private def wMinF0 : Fin 3 → Fin 2 → ℤ
  | 0, 0 => -3 | 0, 1 => 3
  | 1, 0 => -2 | 1, 1 => 2
  | 2, 0 => -3 | 2, 1 => 3

private def xDoubleH : Fin 3 → Fin 10 → ℤ
  | 0, 0 => -1 | 0, 1 => -1 | 0, 2 => -1 | 0, 3 =>  1 | 0, 4 => 0
  | 0, 5 =>  0 | 0, 6 => -1 | 0, 7 =>  0 | 0, 8 => -1 | 0, 9 => 0
  | 1, 0 =>  0 | 1, 1 =>  0 | 1, 2 => -1 | 1, 3 =>  0 | 1, 4 => 0
  | 1, 5 =>  1 | 1, 6 =>  0 | 1, 7 =>  0 | 1, 8 =>  0 | 1, 9 => 0
  | 2, 0 => -1 | 2, 1 => -1 | 2, 2 =>  0 | 2, 3 =>  1 | 2, 4 => 0
  | 2, 5 => -1 | 2, 6 => -1 | 2, 7 =>  0 | 2, 8 => -1 | 2, 9 => 0

private def cDoubleH : Fin 3 → Fin 11 → ℤ
  | 0, 0 => -1 | 0, 1 => -1 | 0, 2 =>  0 | 0, 3 =>  0 | 0, 4 =>  1 | 0, 5 => 0
  | 0, 6 =>  0 | 0, 7 => -1 | 0, 8 =>  0 | 0, 9 => -1 | 0, 10 =>  0
  | 1, 0 => -1 | 1, 1 => -1 | 1, 2 =>  0 | 1, 3 =>  0 | 1, 4 =>  1 | 1, 5 => 0
  | 1, 6 =>  0 | 1, 7 =>  0 | 1, 8 =>  0 | 1, 9 =>  0 | 1, 10 =>  1
  | 2, 0 =>  1 | 2, 1 =>  1 | 2, 2 => -1 | 2, 3 => -1 | 2, 4 => -1 | 2, 5 => 0
  | 2, 6 =>  0 | 2, 7 =>  0 | 2, 8 =>  0 | 2, 9 =>  0 | 2, 10 => -1

private def wDoubleH : Fin 3 → Fin 2 → ℤ
  | 0, _ => 0
  | 1, 0 => 0 | 1, 1 => 1
  | 2, 0 => 0 | 2, 1 => -1

private def sDoubleH : Fin 3 → ℤ
  | 0 => 1 | 1 => 1 | 2 => -2

/-- Explicit minimal-zero integer `4`-flow `f₀` on `flowSnark b` vanishing exclusively on
`{.spoke 0, .spoke 1, .spoke 2}`. -/
def snarkMinFourFlow (b : ℕ) : SnarkE b → ℤ
  | .spoke _ => 0
  | .cInt c e => cMinF0 c e
  | .bInt c _ e => xMinF0 c e
  | .wire c _ t => wMinF0 c t

/-- Explicit integer circulation `h` on `flowSnark b` yielding the nowhere-zero `5`-flow
`F = snarkMinFourFlow b + 2 * snarkDoubleAugH b`. -/
def snarkDoubleAugH (b : ℕ) : SnarkE b → ℤ
  | .spoke c => sDoubleH c
  | .cInt c e => cDoubleH c e
  | .bInt c _ e => xDoubleH c e
  | .wire c _ t => wDoubleH c t

/-- Zero-spoke orientation mask (`true` solely on `.spoke 2`, where `h = -2`). -/
def snarkDoubleAugZFlip (b : ℕ) : SnarkE b → Bool
  | .spoke c => decide (c = 2)
  | _ => false

private lemma fin3_m1 : (-1 : Fin 3) = 2 := by decide
private lemma fin3_2m1 : (2 - 1 : Fin 3) = 1 := by decide

lemma snarkMinFourFlow_isIntFourFlow (b : ℕ) :
    IsIntFourFlow (flowSnark b) (snarkMinFourFlow b) := by
  have h01 : (SnarkE.spoke 0 : SnarkE b) ∉ ({.spoke 1, .spoke 2} : Finset (SnarkE b)) := by simp
  have h12 : (SnarkE.spoke 1 : SnarkE b) ≠ .spoke 2 := by simp
  refine ⟨?_, ?_⟩
  · intro w
    rw [filter_dst_flowSnark_eq b w, filter_src_flowSnark_eq b w]
    cases w with
    | hub =>
      simp [snarkInEdges, snarkOutEdges, Finset.sum_insert h01, Finset.sum_pair h12, snarkMinFourFlow]
    | corner c v =>
      fin_cases c <;> fin_cases v <;>
        simp [snarkInEdges, snarkOutEdges, snarkMinFourFlow, cMinF0, wMinF0, fin3_m1, fin3_2m1]
    | block c i v =>
      fin_cases c <;> fin_cases v <;>
        simp [snarkInEdges, snarkOutEdges, snarkMinFourFlow, xMinF0, wMinF0]
  · intro e
    cases e with
    | spoke _ => simp [snarkMinFourFlow]
    | cInt c e₀ =>
      have : ∀ (c' : Fin 3) (e' : Fin 11), |cMinF0 c' e'| < 4 := by decide
      exact this c e₀
    | bInt c _ e₀ =>
      have : ∀ (c' : Fin 3) (e' : Fin 10), |xMinF0 c' e'| < 4 := by decide
      exact this c e₀
    | wire c _ t =>
      have : ∀ (c' : Fin 3) (t' : Fin 2), |wMinF0 c' t'| < 4 := by decide
      exact this c t

lemma zeroEdges_snarkMinFourFlow_eq (b : ℕ) :
    zeroEdges (snarkMinFourFlow b) = {.spoke 0, .spoke 1, .spoke 2} := by
  ext e
  simp only [zeroEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  cases e with
  | spoke c =>
    simp only [snarkMinFourFlow, SnarkE.spoke.injEq, true_iff]
    fin_cases c <;> simp
  | cInt c e₀ =>
    have hnz : ∀ (c' : Fin 3) (e' : Fin 11), cMinF0 c' e' ≠ 0 := by decide
    simp [snarkMinFourFlow, hnz c e₀]
  | bInt c _ e₀ =>
    have hnz : ∀ (c' : Fin 3) (e' : Fin 10), xMinF0 c' e' ≠ 0 := by decide
    simp [snarkMinFourFlow, hnz c e₀]
  | wire c _ t =>
    have hnz : ∀ (c' : Fin 3) (t' : Fin 2), wMinF0 c' t' ≠ 0 := by decide
    simp [snarkMinFourFlow, hnz c t]

lemma card_zeroEdges_snarkMinFourFlow (b : ℕ) :
    (zeroEdges (snarkMinFourFlow b)).card = 3 := by
  have h01 : (SnarkE.spoke 0 : SnarkE b) ∉ ({.spoke 1, .spoke 2} : Finset (SnarkE b)) := by simp
  have h12 : (SnarkE.spoke 1 : SnarkE b) ≠ .spoke 2 := by simp
  rw [zeroEdges_snarkMinFourFlow_eq, Finset.card_insert_of_notMem h01, Finset.card_pair h12]

/-- **Direct `F = f₀ + 2h` Double-Augmentation Witness & Cut-Margin Theorem on `flowSnark b`**:
for every `b : ℕ`, `(snarkMinFourFlow b, snarkDoubleAugH b, snarkDoubleAugZFlip b)` satisfies every
condition of `exists_doubleAugmentation_fiveFlow_iff_cut_margin`, producing a nowhere-zero integer
`5`-flow `F = snarkMinFourFlow b + 2 * snarkDoubleAugH b` from a minimal `3`-zero `4`-flow `f₀` and
certifying the Hoffman double-augmentation cut-margin inequality across every cut `S ⊆ SnarkV b`. -/
theorem flowSnark_witnesses_doubleAugmentationFiveFlow (b : ℕ) :
    let f₀ := snarkMinFourFlow b
    let h := snarkDoubleAugH b
    let zFlip := snarkDoubleAugZFlip b
    let D := flipOrientation (flowSnark b) (fourFlowFlip f₀ zFlip)
    IsIntFourFlow (flowSnark b) f₀ ∧
    (zeroEdges f₀).card = 3 ∧
    IsCirculation (flowSnark b) h ∧
    (∀ e : SnarkE b, f₀ e + 2 * h e ≠ 0 ∧ |f₀ e + 2 * h e| < 5) ∧
    (∀ e ∈ zeroEdges f₀, 0 < (if zFlip e then -h e else h e)) ∧
    (∀ e : SnarkE b, |f₀ e| = 2 → 0 < f₀ e * (f₀ e + 2 * h e)) ∧
    (∀ S : Finset (SnarkV b),
      (outCutEdges D S ∩ zeroEdges f₀).card ≤
        2 * (inCutEdges D S ∩ zeroEdges f₀).card +
        2 * (cutAbsFiber (outCutEdges D S) f₀ 1).card +
        3 * (cutAbsFiber (outCutEdges D S) f₀ 3).card +
        (cutAbsFiber (inCutEdges D S) f₀ 1).card +
        (cutAbsFiber (inCutEdges D S) f₀ 2).card) ∧
    HasNowhereZeroIntFlow (flowSnark b) 5 := by
  intro f₀ h zFlip D
  have hf₀ : IsIntFourFlow (flowSnark b) f₀ := snarkMinFourFlow_isIntFourFlow b
  have h01 : (SnarkE.spoke 0 : SnarkE b) ∉ ({.spoke 1, .spoke 2} : Finset (SnarkE b)) := by simp
  have h12 : (SnarkE.spoke 1 : SnarkE b) ≠ .spoke 2 := by simp
  have hh_circ : IsCirculation (flowSnark b) h := by
    intro w
    rw [filter_dst_flowSnark_eq b w, filter_src_flowSnark_eq b w]
    cases w with
    | hub =>
      simp [snarkInEdges, snarkOutEdges, Finset.sum_insert h01, Finset.sum_pair h12,
        h, snarkDoubleAugH, sDoubleH]
    | corner c v =>
      fin_cases c <;> fin_cases v <;>
        simp [snarkInEdges, snarkOutEdges, h, snarkDoubleAugH, cDoubleH, wDoubleH, sDoubleH,
          fin3_m1, fin3_2m1]
    | block c i v =>
      fin_cases c <;> fin_cases v <;>
        simp [snarkInEdges, snarkOutEdges, h, snarkDoubleAugH, xDoubleH, wDoubleH]
  have hF_nz5 : ∀ e : SnarkE b, f₀ e + 2 * h e ≠ 0 ∧ |f₀ e + 2 * h e| < 5 := by
    intro e
    cases e with
    | spoke c =>
      have : ∀ c' : Fin 3, 0 + 2 * sDoubleH c' ≠ 0 ∧ |0 + 2 * sDoubleH c'| < 5 := by decide
      exact this c
    | cInt c e₀ =>
      have : ∀ (c' : Fin 3) (e' : Fin 11),
          cMinF0 c' e' + 2 * cDoubleH c' e' ≠ 0 ∧ |cMinF0 c' e' + 2 * cDoubleH c' e'| < 5 := by
        decide
      exact this c e₀
    | bInt c _ e₀ =>
      have : ∀ (c' : Fin 3) (e' : Fin 10),
          xMinF0 c' e' + 2 * xDoubleH c' e' ≠ 0 ∧ |xMinF0 c' e' + 2 * xDoubleH c' e'| < 5 := by
        decide
      exact this c e₀
    | wire c _ t =>
      have : ∀ (c' : Fin 3) (t' : Fin 2),
          wMinF0 c' t' + 2 * wDoubleH c' t' ≠ 0 ∧ |wMinF0 c' t' + 2 * wDoubleH c' t'| < 5 := by
        decide
      exact this c t
  have hz_pos : ∀ e ∈ zeroEdges f₀, 0 < (if zFlip e then -h e else h e) := by
    intro e he
    rw [show zeroEdges f₀ = {.spoke 0, .spoke 1, .spoke 2} from zeroEdges_snarkMinFourFlow_eq b] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      simp [zFlip, snarkDoubleAugZFlip, h, snarkDoubleAugH, sDoubleH]
  have htwo_pos : ∀ e : SnarkE b, |f₀ e| = 2 → 0 < f₀ e * (f₀ e + 2 * h e) := by
    intro e
    cases e with
    | spoke _ =>
      intro hs; simp [f₀, snarkMinFourFlow] at hs
    | cInt c e₀ =>
      have : ∀ (c' : Fin 3) (e' : Fin 11),
          |cMinF0 c' e'| = 2 → 0 < cMinF0 c' e' * (cMinF0 c' e' + 2 * cDoubleH c' e') := by
        decide
      exact this c e₀
    | bInt c _ e₀ =>
      have : ∀ (c' : Fin 3) (e' : Fin 10),
          |xMinF0 c' e'| = 2 → 0 < xMinF0 c' e' * (xMinF0 c' e' + 2 * xDoubleH c' e') := by
        decide
      exact this c e₀
    | wire c _ t =>
      have : ∀ (c' : Fin 3) (t' : Fin 2),
          |wMinF0 c' t'| = 2 → 0 < wMinF0 c' t' * (wMinF0 c' t' + 2 * wDoubleH c' t') := by
        decide
      exact this c t
  have hcut : ∀ S : Finset (SnarkV b),
      (outCutEdges D S ∩ zeroEdges f₀).card ≤
        2 * (inCutEdges D S ∩ zeroEdges f₀).card +
        2 * (cutAbsFiber (outCutEdges D S) f₀ 1).card +
        3 * (cutAbsFiber (outCutEdges D S) f₀ 3).card +
        (cutAbsFiber (inCutEdges D S) f₀ 1).card +
        (cutAbsFiber (inCutEdges D S) f₀ 2).card :=
    (exists_doubleAugmentation_fiveFlow_iff_cut_margin hf₀ zFlip).mp
      ⟨h, hh_circ, hF_nz5, hz_pos, htwo_pos⟩
  exact ⟨hf₀, card_zeroEdges_snarkMinFourFlow b, hh_circ, hF_nz5, hz_pos, htwo_pos, hcut,
    hasNowhereZeroIntFlow_five_of_intFourFlow_doubleAug_margin hf₀ zFlip hcut⟩

end TruthMines.TutteFiveFlowConjecture
