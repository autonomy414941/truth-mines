import Mathlib.Tactic.Abel
import TruthMines.TutteFiveFlowConjecture.FlowResistanceThreeWeakOddness
import TruthMines.TutteFiveFlowConjecture.SnarkStrictPhaseTransition

/-!
# Exact Weak Oddness `weakOddness (flowSnark b) = 4` for All `b ≥ 2`

Upgrades `flowSnark_weakOddness_le_four` (`weakOddness (flowSnark b) ≤ 4`) to exact equality
`weakOddness (flowSnark b) = 4` for every `b ≥ 2`, establishing exact optimality of the constant `4`
in `flowResistance_le_three_weakOddness_le_four_or_oddness_le_six` (`r_f(G) ≤ 3 ⟹ ω'(G) ≤ 4 ∨ ω(G) ≤ 6`)
simultaneously with `oddness (flowSnark b) ≥ b → ∞`:

1. `xBlock_nowhereZero_klein_wire_sum_zero`:
   on any defect-free `8`-vertex Petersen `4`-pole `X` (`blockVerts b c i`), every nowhere-zero
   `(ZMod 2 × ZMod 2)`-valuation satisfies `φ (.wire c i.castSucc 0) + φ (.wire c i.castSucc 1) = 0`
   and `φ (.wire c i.succ 0) + φ (.wire c i.succ 1) = 0`.
2. `flowSnark_not_singleDefectPair`:
   for `b ≥ 2`, the three `25`-vertex padded corners
   `Pad(c) = blockVerts b (c - 1) ⟨b - 1, _⟩ ∪ cornerVerts b c ∪ blockVerts b c ⟨0, _⟩` (`c : Fin 3`)
   are pairwise vertex-disjoint, so any `≤ 2`-defect valuation leaves at least one `Pad(c)`
   defect-free and forces `φ (.spoke c) = 0`.
3. `flowSnark_weakOddness_eq_four`:
   combining `exists_kleinFour_singleDefectPair_of_weakOddness_le_two`,
   `even_weakOddness_of_isLooplessCubic`, and `flowSnark_weakOddness_le_four` yields
   `weakOddness (flowSnark b) = 4` for all `b ≥ 2`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private lemma k_add_self (x : ZMod 2 × ZMod 2) : x + x = 0 := by
  rcases x with ⟨x₁, x₂⟩; fin_cases x₁ <;> fin_cases x₂ <;> rfl

private lemma k_eq_of_add_zero {x y : ZMod 2 × ZMod 2} (h : x + y = 0) : x = y := by
  have := congrArg (fun z => z + y) h
  rw [add_assoc, k_add_self, add_zero, zero_add] at this
  exact this

private lemma k_eq_add_of_add_eq {x y z : ZMod 2 × ZMod 2} (h : x + y = z) : x = z + y := by
  have := congrArg (fun w => w + y) h
  rw [add_assoc, k_add_self, add_zero] at this
  exact this

private lemma k_ne_of_add_ne_zero {x y : ZMod 2 × ZMod 2} (h : x + y ≠ 0) : x ≠ y := by
  rintro rfl; exact h (k_add_self x)

private lemma k_three_cover {a b c x : ZMod 2 × ZMod 2}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hx : x ≠ 0) :
    x = a ∨ x = b ∨ x = c := by
  have h0 : (0 : ZMod 2 × ZMod 2) ∉ ({a, b, c} : Finset (ZMod 2 × ZMod 2)) := by
    simp [ha.symm, hb.symm, hc.symm]
  have ha' : a ∉ ({b, c} : Finset (ZMod 2 × ZMod 2)) := by simp [hab, hac]
  have hb' : b ∉ ({c} : Finset (ZMod 2 × ZMod 2)) := by simp [hbc]
  have hc4 : ({0, a, b, c} : Finset (ZMod 2 × ZMod 2)).card = Fintype.card (ZMod 2 × ZMod 2) := by
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem ha',
      Finset.card_insert_of_notMem hb', Finset.card_singleton]; decide
  have hmem : x ∈ ({0, a, b, c} : Finset (ZMod 2 × ZMod 2)) := by
    rw [Finset.eq_univ_of_card _ hc4]; exact Finset.mem_univ x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact False.elim (hx rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Pure Klein-four `4`-pole parity identity on the `8`-vertex Petersen fragment `X`. -/
private lemma xBlock_algebraic_wire_parity
    (e0 e1 e2 e3 e6 e7 : ZMod 2 × ZMod 2)
    (he0 : e0 ≠ 0) (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) (he3 : e3 ≠ 0) (he6 : e6 ≠ 0) (he7 : e7 ≠ 0)
    (hwL0 : e0 + e3 ≠ 0) (he4 : e0 + e1 ≠ 0) (he5 : e1 + e2 ≠ 0) (hwL1 : e2 + e6 ≠ 0)
    (hwR0 : (e0 + e1) + e7 ≠ 0) (he8 : e6 + e7 ≠ 0) (he9 : e3 + (e6 + e7) ≠ 0)
    (hwR1 : (e1 + e2) + (e3 + (e6 + e7)) ≠ 0) :
    (e0 + e3) + (e2 + e6) = 0 ∧ ((e0 + e1) + e7) + ((e1 + e2) + (e3 + (e6 + e7))) = 0 := by
  have h67 : e6 ≠ e7 := k_ne_of_add_ne_zero he8
  have h6_8 : e6 ≠ e6 + e7 := fun h => he7 (by
    have := congrArg (fun z => e6 + z) h
    rw [k_add_self, ← add_assoc, k_add_self, zero_add] at this; exact this.symm)
  have h7_8 : e7 ≠ e6 + e7 := fun h => he6 (by
    have := congrArg (fun z => z + e7) h
    rw [k_add_self, add_assoc, k_add_self, add_zero] at this; exact this.symm)
  have h3_not8 : e3 ≠ e6 + e7 := k_ne_of_add_ne_zero he9
  rcases k_three_cover he6 he7 he8 h67 h6_8 h7_8 he3 with h36 | h37 | h38
  · -- Case 1: `e3 = e6`, so `e3 + (e6 + e7) = e7`.
    subst h36
    have he9_eq : e3 + (e3 + e7) = e7 := by rw [← add_assoc, k_add_self, zero_add]
    rw [he9_eq] at hwR1 ⊢
    have h03 : e0 ≠ e3 := k_ne_of_add_ne_zero hwL0
    have h23 : e2 ≠ e3 := k_ne_of_add_ne_zero hwL1
    have h01 : e0 ≠ e1 := k_ne_of_add_ne_zero he4
    have h12 : e1 ≠ e2 := k_ne_of_add_ne_zero he5
    by_cases h20 : e2 = e0
    · subst h20
      refine ⟨k_add_self _, ?_⟩
      have hcomm : (e1 + e2) = (e2 + e1) := add_comm _ _
      rw [hcomm, k_add_self]
    · -- Otherwise `{e0, e2, e3}` are three distinct nonzero colors, forcing `e1 = e3`,
      -- which leaves no nonzero color for `e7 ≠ e3` with `e7 ≠ e0 + e1` and `e7 ≠ e1 + e2`.
      exfalso
      rcases k_three_cover he0 he2 he3 (Ne.symm h20) h03 h23 he1 with h10 | h12' | h13
      · exact h01 h10.symm
      · exact h12 h12'
      · subst h13
        have h7_ne_01 : e7 ≠ e0 + e1 := (k_ne_of_add_ne_zero hwR0).symm
        have h7_ne_12 : e7 ≠ e1 + e2 := (k_ne_of_add_ne_zero hwR1).symm
        rcases k_three_cover he0 he2 he1 (Ne.symm h20) h03 h23 he7 with h70 | h72 | h71
        · -- `e7 = e0` implies `e1 + e2 = e0` (`{0, e0, e1, e2} = univ` and sum of nonzero is 0)
          apply h7_ne_12
          rw [h70]
          have h12_ne0 := he5
          have h12_ne1 : e1 + e2 ≠ e1 := fun h => he2 (by
            have := congrArg (fun z => e1 + z) h
            rw [← add_assoc, k_add_self, zero_add] at this; exact this)
          have h12_ne2 : e1 + e2 ≠ e2 := fun h => he1 (by
            have := congrArg (fun z => z + e2) h
            rw [add_assoc, k_add_self, add_zero] at this; exact this)
          rcases k_three_cover he0 he1 he2 h01 (Ne.symm h20) h12 h12_ne0 with h | h | h
          · exact h.symm
          · exact False.elim (h12_ne1 h)
          · exact False.elim (h12_ne2 h)
        · apply h7_ne_01
          rw [h72]
          have h01_ne0 := he4
          have h01_ne0' : e0 + e1 ≠ e0 := fun h => he1 (by
            have := congrArg (fun z => e0 + z) h
            rw [← add_assoc, k_add_self, zero_add] at this; exact this)
          have h01_ne1 : e0 + e1 ≠ e1 := fun h => he0 (by
            have := congrArg (fun z => z + e1) h
            rw [add_assoc, k_add_self, add_zero] at this; exact this)
          rcases k_three_cover he0 he1 he2 h01 (Ne.symm h20) h12 h01_ne0 with h | h | h
          · exact False.elim (h01_ne0' h)
          · exact False.elim (h01_ne1 h)
          · exact h.symm
        · exact h67 h71.symm
  · -- Case 2: `e3 = e7`, contradiction!
    exfalso
    subst h37
    have he9_eq : e3 + (e6 + e3) = e6 := by rw [add_comm e6 e3, ← add_assoc, k_add_self, zero_add]
    rw [he9_eq] at hwR1
    have h03 : e0 ≠ e3 := k_ne_of_add_ne_zero hwL0
    have h01 : e0 ≠ e1 := k_ne_of_add_ne_zero he4
    have h12 : e1 ≠ e2 := k_ne_of_add_ne_zero he5
    have h26 : e2 ≠ e6 := k_ne_of_add_ne_zero hwL1
    have h0_01 : e0 ≠ e0 + e1 := fun h => he1 (by
      have := congrArg (fun z => e0 + z) h
      rw [k_add_self, ← add_assoc, k_add_self, zero_add] at this; exact this.symm)
    have h1_01 : e1 ≠ e0 + e1 := fun h => he0 (by
      have := congrArg (fun z => z + e1) h
      rw [k_add_self, add_assoc, k_add_self, add_zero] at this; exact this.symm)
    have h3_ne_01 : e3 ≠ e0 + e1 := (k_ne_of_add_ne_zero hwR0).symm
    rcases k_three_cover he0 he1 he4 h01 h0_01 h1_01 he3 with h30 | h31 | h3_01
    · exact h03 h30.symm
    · subst h31
      have h1_12 : e3 ≠ e3 + e2 := fun h => he2 (by
        have := congrArg (fun z => e3 + z) h
        rw [k_add_self, ← add_assoc, k_add_self, zero_add] at this; exact this.symm)
      have h2_12 : e2 ≠ e3 + e2 := fun h => he3 (by
        have := congrArg (fun z => z + e2) h
        rw [k_add_self, add_assoc, k_add_self, add_zero] at this; exact this.symm)
      have h6_ne_12 : e6 ≠ e3 + e2 := (k_ne_of_add_ne_zero hwR1).symm
      rcases k_three_cover he3 he2 he5 h12 h1_12 h2_12 he6 with h63 | h62 | h6_12
      · exact h67 h63
      · exact h26 h62.symm
      · exact h6_ne_12 h6_12
    · exact h3_ne_01 h3_01
  · exact False.elim (h3_not8 h38)

/-- On any defect-free `X`-block `(c, i)` of `flowSnark b`, every nowhere-zero Klein-four valuation
has zero sum on both left and right wire pairs. -/
lemma xBlock_nowhereZero_klein_wire_sum_zero {b : ℕ}
    {φ : SnarkE b → ZMod 2 × ZMod 2} (hnz : ∀ e : SnarkE b, φ e ≠ 0)
    (c : Fin 3) (i : Fin b)
    (hcons : ∀ v : Fin 8,
      (∑ e ∈ Finset.univ.filter (fun e => (flowSnark b).dst e = .block c i v), φ e) =
      ∑ e ∈ Finset.univ.filter (fun e => (flowSnark b).src e = .block c i v), φ e) :
    φ (.wire c i.castSucc 0) + φ (.wire c i.castSucc 1) = 0 ∧
    φ (.wire c i.succ 0) + φ (.wire c i.succ 1) = 0 := by
  have hk : ∀ v : Fin 8,
      (∑ e ∈ snarkInEdges b (.block c i v), φ e) =
      ∑ e ∈ snarkOutEdges b (.block c i v), φ e := by
    intro v
    have h := hcons v
    rwa [filter_dst_flowSnark_eq, filter_src_flowSnark_eq] at h
  have h0 := hk 0; have h1 := hk 1; have h2 := hk 2; have h3 := hk 3
  have h4 := hk 4; have h5 := hk 5; have h6 := hk 6; have h7 := hk 7
  simp only [snarkInEdges, snarkOutEdges, Finset.sum_pair (by simp : (SnarkE.bInt c i 0 : SnarkE b) ≠ .bInt c i 3),
    Finset.sum_pair (by simp : (SnarkE.bInt c i 1 : SnarkE b) ≠ .bInt c i 4),
    Finset.sum_pair (by simp : (SnarkE.bInt c i 2 : SnarkE b) ≠ .bInt c i 5),
    Finset.sum_pair (by simp : (SnarkE.bInt c i 2 : SnarkE b) ≠ .wire c i.castSucc 1),
    Finset.sum_pair (by simp : (SnarkE.bInt c i 3 : SnarkE b) ≠ .bInt c i 8),
    Finset.sum_pair (by simp : (SnarkE.bInt c i 7 : SnarkE b) ≠ .wire c i.succ 0),
    Finset.sum_pair (by simp : (SnarkE.bInt c i 5 : SnarkE b) ≠ .bInt c i 9),
    Finset.sum_pair (by simp : (SnarkE.bInt c i 6 : SnarkE b) ≠ .bInt c i 7),
    Finset.sum_singleton] at h0 h1 h2 h3 h4 h5 h6 h7
  have hwL0_eq : φ (.wire c i.castSucc 0) = φ (.bInt c i 0) + φ (.bInt c i 3) := h0
  have he4_eq : φ (.bInt c i 4) = φ (.bInt c i 0) + φ (.bInt c i 1) := by
    apply k_eq_of_add_zero; calc
      φ (.bInt c i 4) + (φ (.bInt c i 0) + φ (.bInt c i 1))
        = (φ (.bInt c i 1) + φ (.bInt c i 4)) + φ (.bInt c i 0) := by abel
      _ = φ (.bInt c i 0) + φ (.bInt c i 0) := by rw [← h1]
      _ = 0 := k_add_self _
  have he5_eq : φ (.bInt c i 5) = φ (.bInt c i 1) + φ (.bInt c i 2) := by
    apply k_eq_of_add_zero; calc
      φ (.bInt c i 5) + (φ (.bInt c i 1) + φ (.bInt c i 2))
        = (φ (.bInt c i 2) + φ (.bInt c i 5)) + φ (.bInt c i 1) := by abel
      _ = φ (.bInt c i 1) + φ (.bInt c i 1) := by rw [← h2]
      _ = 0 := k_add_self _
  have hwL1_eq : φ (.wire c i.castSucc 1) = φ (.bInt c i 2) + φ (.bInt c i 6) := by
    apply k_eq_of_add_zero; calc
      φ (.wire c i.castSucc 1) + (φ (.bInt c i 2) + φ (.bInt c i 6))
        = (φ (.bInt c i 2) + φ (.wire c i.castSucc 1)) + φ (.bInt c i 6) := by abel
      _ = φ (.bInt c i 6) + φ (.bInt c i 6) := by rw [h3]
      _ = 0 := k_add_self _
  have he8_eq : φ (.bInt c i 8) = φ (.bInt c i 6) + φ (.bInt c i 7) := h7.symm
  have he9_eq : φ (.bInt c i 9) = φ (.bInt c i 3) + (φ (.bInt c i 6) + φ (.bInt c i 7)) := by
    rw [← h4, he8_eq]
  have hwR0_eq : φ (.wire c i.succ 0) = (φ (.bInt c i 0) + φ (.bInt c i 1)) + φ (.bInt c i 7) := by
    apply k_eq_of_add_zero; calc
      φ (.wire c i.succ 0) + ((φ (.bInt c i 0) + φ (.bInt c i 1)) + φ (.bInt c i 7))
        = (φ (.bInt c i 7) + φ (.wire c i.succ 0)) + φ (.bInt c i 4) := by rw [← he4_eq]; abel
      _ = φ (.bInt c i 4) + φ (.bInt c i 4) := by rw [← h5]
      _ = 0 := k_add_self _
  have hwR1_eq : φ (.wire c i.succ 1) =
      (φ (.bInt c i 1) + φ (.bInt c i 2)) + (φ (.bInt c i 3) + (φ (.bInt c i 6) + φ (.bInt c i 7))) := by
    rw [← h6, he5_eq, he9_eq]
  rw [hwL0_eq, hwL1_eq, hwR0_eq, hwR1_eq]
  exact xBlock_algebraic_wire_parity
    (φ (.bInt c i 0)) (φ (.bInt c i 1)) (φ (.bInt c i 2))
    (φ (.bInt c i 3)) (φ (.bInt c i 6)) (φ (.bInt c i 7))
    (hnz _) (hnz _) (hnz _) (hnz _) (hnz _) (hnz _)
    (hwL0_eq ▸ hnz (.wire c i.castSucc 0))
    (he4_eq ▸ hnz (.bInt c i 4))
    (he5_eq ▸ hnz (.bInt c i 5))
    (hwL1_eq ▸ hnz (.wire c i.castSucc 1))
    (hwR0_eq ▸ hnz (.wire c i.succ 0))
    (he8_eq ▸ hnz (.bInt c i 8))
    (he9_eq ▸ hnz (.bInt c i 9))
    (hwR1_eq ▸ hnz (.wire c i.succ 1))

/-- On any defect-free corner `c` of `flowSnark b`, Kirchhoff conservation across the `9` corner
vertices forces `φ (.spoke c) + (wL0 + wL1) + (wR0 + wR1) = 0`. -/
private lemma corner_klein_spoke_eq_wire_sums {b : ℕ}
    {φ : SnarkE b → ZMod 2 × ZMod 2} (c : Fin 3)
    (hcons : ∀ v : Fin 9,
      (∑ e ∈ Finset.univ.filter (fun e => (flowSnark b).dst e = .corner c v), φ e) =
      ∑ e ∈ Finset.univ.filter (fun e => (flowSnark b).src e = .corner c v), φ e) :
    φ (.spoke c) =
      (φ (.wire (c - 1) (Fin.last b) 0) + φ (.wire (c - 1) (Fin.last b) 1)) +
      (φ (.wire c 0 0) + φ (.wire c 0 1)) := by
  have hk : ∀ v : Fin 9,
      (∑ e ∈ snarkInEdges b (.corner c v), φ e) =
      ∑ e ∈ snarkOutEdges b (.corner c v), φ e := by
    intro v; have h := hcons v; rwa [filter_dst_flowSnark_eq, filter_src_flowSnark_eq] at h
  have h0 := hk 0; have h1 := hk 1; have h2 := hk 2; have h3 := hk 3; have h4 := hk 4
  have h5 := hk 5; have h6 := hk 6; have h7 := hk 7; have h8 := hk 8
  simp only [snarkInEdges, snarkOutEdges,
    Finset.sum_pair (by simp : (SnarkE.cInt c 0 : SnarkE b) ≠ .cInt c 4),
    Finset.sum_pair (by simp : (SnarkE.cInt c 1 : SnarkE b) ≠ .cInt c 5),
    Finset.sum_pair (by simp : (SnarkE.cInt c 3 : SnarkE b) ≠ .cInt c 6),
    Finset.sum_pair (by simp : (SnarkE.cInt c 3 : SnarkE b) ≠ .wire (c - 1) (Fin.last b) 1),
    Finset.sum_pair (by simp : (SnarkE.cInt c 4 : SnarkE b) ≠ .cInt c 9),
    Finset.sum_pair (by simp : (SnarkE.cInt c 8 : SnarkE b) ≠ .wire c 0 0),
    Finset.sum_pair (by simp : (SnarkE.cInt c 6 : SnarkE b) ≠ .cInt c 10),
    Finset.sum_pair (by simp : (SnarkE.cInt c 7 : SnarkE b) ≠ .cInt c 8),
    Finset.sum_pair (by simp : (SnarkE.cInt c 1 : SnarkE b) ≠ .spoke c),
    Finset.sum_singleton] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have hc9 : φ (.cInt c 9) = φ (.cInt c 7) + φ (.cInt c 8) := h7.symm
  have hc4 : φ (.cInt c 4) = φ (.cInt c 10) + (φ (.cInt c 7) + φ (.cInt c 8)) := by
    rw [k_eq_add_of_add_eq h4, hc9]
  have hc6 : φ (.cInt c 6) = φ (.wire c 0 1) + φ (.cInt c 10) := k_eq_add_of_add_eq h6
  have hc3 : φ (.cInt c 3) = φ (.cInt c 7) + φ (.wire (c - 1) (Fin.last b) 1) :=
    k_eq_add_of_add_eq h3
  have hc2 : φ (.cInt c 2) =
      (φ (.cInt c 7) + φ (.wire (c - 1) (Fin.last b) 1)) + (φ (.wire c 0 1) + φ (.cInt c 10)) := by
    rw [h2, hc3, hc6]
  have hc1 : φ (.cInt c 1) = φ (.cInt c 2) + φ (.spoke c) := k_eq_add_of_add_eq h8
  have hwL0 : φ (.wire (c - 1) (Fin.last b) 0) =
      ((φ (.cInt c 2) + φ (.spoke c)) + (φ (.cInt c 8) + φ (.wire c 0 0))) +
      (φ (.cInt c 10) + (φ (.cInt c 7) + φ (.cInt c 8))) := by
    rw [h0, h1, hc1, h5, hc4]
  rw [hc2] at hwL0
  apply k_eq_of_add_zero
  rw [hwL0]
  calc
    φ (.spoke c) +
      (((((φ (.cInt c 7) + φ (.wire (c - 1) (Fin.last b) 1) + (φ (.wire c 0 1) + φ (.cInt c 10)) +
            φ (.spoke c)) + (φ (.cInt c 8) + φ (.wire c 0 0))) +
          (φ (.cInt c 10) + (φ (.cInt c 7) + φ (.cInt c 8)))) +
        φ (.wire (c - 1) (Fin.last b) 1)) +
      (φ (.wire c 0 0) + φ (.wire c 0 1)))
      = (φ (.spoke c) + φ (.spoke c)) +
        (φ (.cInt c 7) + φ (.cInt c 7)) +
        (φ (.cInt c 8) + φ (.cInt c 8)) +
        (φ (.cInt c 10) + φ (.cInt c 10)) +
        (φ (.wire (c - 1) (Fin.last b) 1) + φ (.wire (c - 1) (Fin.last b) 1)) +
        (φ (.wire c 0 0) + φ (.wire c 0 0)) +
        (φ (.wire c 0 1) + φ (.wire c 0 1)) := by abel
    _ = 0 := by simp [k_add_self]

private lemma mem_cornerVerts_iff' (b : ℕ) (c : Fin 3) (w : SnarkV b) :
    w ∈ cornerVerts b c ↔ ∃ v : Fin 9, w = .corner c v := by
  simp only [cornerVerts, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨v, hv⟩ => ⟨v, hv.symm⟩, fun ⟨v, hv⟩ => ⟨v, hv.symm⟩⟩

/-- The `25`-vertex padded corner `c` (`block (c-1) (b-1) ∪ corner c ∪ block c 0`). -/
private def padCorner {b : ℕ} (hb : 2 ≤ b) (c : Fin 3) : Finset (SnarkV b) :=
  blockVerts b (c - 1) ⟨b - 1, by omega⟩ ∪
  cornerVerts b c ∪
  blockVerts b c ⟨0, by omega⟩

private lemma padCorner_disjoint {b : ℕ} (hb : 2 ≤ b) {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂) :
    Disjoint (padCorner hb c₁) (padCorner hb c₂) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [padCorner, Finset.mem_union, mem_blockVerts_iff, mem_cornerVerts_iff'] at hw1 hw2
  have hlast_ne0 : (⟨b - 1, by omega⟩ : Fin b) ≠ ⟨0, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
  rcases hw1 with (⟨v1, rfl⟩ | ⟨v1, rfl⟩) | ⟨v1, rfl⟩ <;>
  rcases hw2 with (⟨v2, h2⟩ | ⟨v2, h2⟩) | ⟨v2, h2⟩
  · exact hne (by have hc := congrArg (· + 1) (SnarkV.block.inj h2).1; simpa using hc)
  · nomatch h2
  · exact hlast_ne0 (SnarkV.block.inj h2).2.1
  · nomatch h2
  · exact hne (SnarkV.corner.inj h2).1
  · nomatch h2
  · exact hlast_ne0 (SnarkV.block.inj h2).2.1.symm
  · nomatch h2
  · exact hne (SnarkV.block.inj h2).1

/-- **Exact Weak Oddness `weakOddness (flowSnark b) = 4` (`b ≥ 2`)**:
for every `b ≥ 2`, `flowSnark b` has `weakOddness (flowSnark b) = 4` (strictly greater than `2`,
confirming exact optimality of the constant `4` in `r_f(G) ≤ 3 ⟹ ω'(G) ≤ 4 ∨ ω(G) ≤ 6`). -/
theorem flowSnark_weakOddness_eq_four {b : ℕ} (hb : 2 ≤ b) :
    weakOddness (flowSnark b) = 4 := by
  have hle4 : weakOddness (flowSnark b) ≤ 4 := flowSnark_weakOddness_le_four b
  have hnot_le2 : ¬ (weakOddness (flowSnark b) ≤ 2) := by
    intro hle2
    rcases exists_kleinFour_singleDefectPair_of_weakOddness_le_two
        (.hub : SnarkV b) (flowSnark_isLooplessCubic b) hle2 with
      ⟨u₀, v₀, φ, hφ_nz, hcons⟩
    -- Pigeonhole: `{u₀, v₀}` (`≤ 2` vertices) misses at least one of the `3` disjoint `padCorner`s.
    have hex_c : ∃ c : Fin 3, u₀ ∉ padCorner hb c ∧ v₀ ∉ padCorner hb c := by
      by_contra hall
      push Not at hall
      have hc0 := hall 0; have hc1 := hall 1; have hc2 := hall 2
      have hd01 := padCorner_disjoint hb (by decide : (0 : Fin 3) ≠ 1)
      have hd02 := padCorner_disjoint hb (by decide : (0 : Fin 3) ≠ 2)
      have hd12 := padCorner_disjoint hb (by decide : (1 : Fin 3) ≠ 2)
      by_cases hu0 : u₀ ∈ padCorner hb 0
      · have hu_not1 : u₀ ∉ padCorner hb 1 := Finset.disjoint_left.mp hd01 hu0
        have hu_not2 : u₀ ∉ padCorner hb 2 := Finset.disjoint_left.mp hd02 hu0
        have hv1 : v₀ ∈ padCorner hb 1 := hc1 hu_not1
        have hv2 : v₀ ∈ padCorner hb 2 := hc2 hu_not2
        exact Finset.disjoint_left.mp hd12 hv1 hv2
      · have hv0 : v₀ ∈ padCorner hb 0 := hc0 hu0
        have hv_not1 : v₀ ∉ padCorner hb 1 := Finset.disjoint_left.mp hd01 hv0
        have hv_not2 : v₀ ∉ padCorner hb 2 := Finset.disjoint_left.mp hd02 hv0
        have hu1 : u₀ ∈ padCorner hb 1 := by
          by_contra h; exact hv_not1 (hc1 h)
        have hu2 : u₀ ∈ padCorner hb 2 := by
          by_contra h; exact hv_not2 (hc2 h)
        exact Finset.disjoint_left.mp hd12 hu1 hu2
    rcases hex_c with ⟨c, hu_not, hv_not⟩
    have hnot_uv : ∀ w ∈ padCorner hb c, w ≠ u₀ ∧ w ≠ v₀ :=
      fun w hw => ⟨fun h => hu_not (h ▸ hw), fun h => hv_not (h ▸ hw)⟩
    let iLast : Fin b := ⟨b - 1, by omega⟩
    let iZero : Fin b := ⟨0, by omega⟩
    have hL := (xBlock_nowhereZero_klein_wire_sum_zero hφ_nz (c - 1) iLast fun v =>
      hcons _ (hnot_uv _ (Finset.mem_union_left _ (Finset.mem_union_left _
        ((mem_blockVerts_iff b (c - 1) iLast _).mpr ⟨v, rfl⟩)))).1
        (hnot_uv _ (Finset.mem_union_left _ (Finset.mem_union_left _
          ((mem_blockVerts_iff b (c - 1) iLast _).mpr ⟨v, rfl⟩)))).2).2
    have hR := (xBlock_nowhereZero_klein_wire_sum_zero hφ_nz c iZero fun v =>
      hcons _ (hnot_uv _ (Finset.mem_union_right _
        ((mem_blockVerts_iff b c iZero _).mpr ⟨v, rfl⟩))).1
        (hnot_uv _ (Finset.mem_union_right _
          ((mem_blockVerts_iff b c iZero _).mpr ⟨v, rfl⟩))).2).1
    have hC := corner_klein_spoke_eq_wire_sums (φ := φ) c fun v =>
      hcons _ (hnot_uv _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)))).1
        (hnot_uv _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)))).2
    have hiLast_succ : iLast.succ = Fin.last b := by
      apply Fin.ext; dsimp [iLast, Fin.succ, Fin.last]; omega
    have hiZero_cast : iZero.castSucc = (0 : Fin (b + 1)) := by
      apply Fin.ext; rfl
    rw [hiLast_succ] at hL
    rw [hiZero_cast] at hR
    rw [hL, hR, zero_add] at hC
    exact hφ_nz (.spoke c) hC
  rcases even_weakOddness_of_isLooplessCubic (flowSnark_isLooplessCubic b) with ⟨k, hk⟩
  omega

/-- **Exact-Weak-Oddness Strict Snark Phase-Transition Theorem (`r_f = 3`, `ω' = 4`, `ω → ∞`)**:
for every target bound `B : ℕ`, there exists an explicit finite **connected strict snark** `G`
(`flowSnark (max B 5)`, girth `5`, `3`-edge-connected, cyclically `4`-edge-connected, class `2`
loopless cubic) admitting a nowhere-zero integer `5`-flow such that `flowResistance G = 3`,
`weakOddness G = 4` (exact equality), and `B ≤ oddness G`. -/
theorem exists_strictSnark_flowResistance_three_weakOddness_four_oddness_ge (B : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V) (_ : DecidableEq E)
      (G : OrientedGraph V E),
      IsStrictSnark G ∧
      HasNowhereZeroIntFlow G 5 ∧
      flowResistance G = 3 ∧
      weakOddness G = 4 ∧
      B ≤ oddness G := by
  let b := max B 5
  have hb2 : 2 ≤ b := le_trans (by decide : 2 ≤ 5) (Nat.le_max_right B 5)
  refine ⟨SnarkV b, SnarkE b, inferInstance, inferInstance, inferInstance, inferInstance,
    flowSnark b,
    flowSnark_isStrictSnark (Nat.le_max_right B 5),
    flowSnark_hasNowhereZeroIntFlow_five b,
    flowSnark_flowResistance_eq_three (Nat.le_max_right B 5),
    flowSnark_weakOddness_eq_four hb2,
    (Nat.le_max_left B 5).trans (flowSnark_oddness_ge b)⟩

end TruthMines.TutteFiveFlowConjecture
