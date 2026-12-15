import TruthMines.TutteFiveFlowConjecture.DoubleAugmentationFiveFlow
import TruthMines.TutteFiveFlowConjecture.KleinFourFlow
import TruthMines.TutteFiveFlowConjecture.SubdividedGraphResistance
import TruthMines.TutteFiveFlowConjecture.ZeroSetCutMargin

/-!
# Oriented Petersen Graph, Exact Subdivided Flow Resistance `k + 1`, and Universal `unit_dominance` / `cut_bound` Obstruction

Defines the `10`-vertex, `15`-edge oriented Petersen graph `petersenGraph` and its `1`-zero integer
`4`-flow `petersenOneZeroFlow`, proves `flowResistance petersenGraph = 1` and
`flowResistance (subdivGraph petersenGraph k) = k + 1`, and proves that for every `k ≥ 1`,
**no** integer `4`-flow `f` on `subdivGraph petersenGraph k` satisfies `unit_dominance` or
`cut_bound`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Oriented Petersen Graph (`Fin 10`, `Fin 15`) and Minimal `1`-Zero `4`-Flow -/

/-- Source map of the `15` oriented edges of the Petersen graph on `Fin 10`:
`0..4` outer `5`-cycle, `5..9` inner pentagram, `10..14` spokes `i → i + 5`. -/
def petersenSrc : Fin 15 → Fin 10
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4
  | 5 => 5 | 6 => 7 | 7 => 9 | 8 => 6 | 9 => 8
  | 10 => 0 | 11 => 1 | 12 => 2 | 13 => 3 | 14 => 4

/-- Target map of the `15` oriented edges of the Petersen graph on `Fin 10`. -/
def petersenDst : Fin 15 → Fin 10
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0
  | 5 => 7 | 6 => 9 | 7 => 6 | 8 => 8 | 9 => 5
  | 10 => 5 | 11 => 6 | 12 => 7 | 13 => 8 | 14 => 9

/-- Oriented Petersen graph on `10` vertices and `15` edges. -/
def petersenGraph : OrientedGraph (Fin 10) (Fin 15) where
  src := petersenSrc
  dst := petersenDst

lemma isLoopless_petersenGraph : ∀ e : Fin 15, petersenGraph.src e ≠ petersenGraph.dst e := by
  decide

/-- Explicit `1`-zero integer `4`-flow on `petersenGraph`, vanishing solely on spoke `10 : 0 → 5`
and taking its unique `|f| = 3` value `-3` on outer edge `2 : 2 → 3`. -/
def petersenOneZeroFlow : Fin 15 → ℤ
  | 0 => -2 | 1 => -1 | 2 => -3 | 3 => -1 | 4 => -2
  | 5 => -1 | 6 =>  1 | 7 =>  2 | 8 =>  1 | 9 => -1
  | 10 => 0 | 11 => -1 | 12 => 2 | 13 => -2 | 14 => 1

lemma isIntFourFlow_petersenOneZeroFlow :
    IsIntFourFlow petersenGraph petersenOneZeroFlow :=
  ⟨fun v => by fin_cases v <;> decide, fun e => by revert e; decide⟩

lemma zeroEdges_petersenOneZeroFlow :
    zeroEdges petersenOneZeroFlow = ({10} : Finset (Fin 15)) := by
  decide

private lemma klein_eq_of_in2_out1 :
    ∀ a b c : ZMod 2 × ZMod 2, a + b = c → b = c + a := by
  decide

private lemma klein_eq_of_in1_out2 :
    ∀ a b c : ZMod 2 × ZMod 2, a = b + c → b = a + c := by
  decide

private def kleinNZ (x : ZMod 2 × ZMod 2) : Bool := decide (x ≠ 0)

private lemma no_petersen_klein_chords_bool :
    ∀ (c4 c5 c6 c7 c8 c9 : ZMod 2 × ZMod 2),
      (kleinNZ c4 && kleinNZ c5 && kleinNZ c6 && kleinNZ c7 && kleinNZ c8 && kleinNZ c9 &&
       kleinNZ (c5 + c9) && kleinNZ (c8 + c7) && kleinNZ (c6 + c5) &&
       kleinNZ (c9 + c8) && kleinNZ (c7 + c6) &&
       kleinNZ (c4 + (c5 + c9)) &&
       kleinNZ ((c4 + (c5 + c9)) + (c8 + c7)) &&
       kleinNZ (((c4 + (c5 + c9)) + (c8 + c7)) + (c6 + c5))) = false ∨
      (((c4 + (c5 + c9)) + (c8 + c7)) + (c6 + c5)) + (c9 + c8) = 0 := by
  decide

/-- `petersenGraph` admits no nowhere-zero integer `4`-flow. -/
theorem not_hasNowhereZeroIntFlow_four_petersenGraph :
    ¬ HasNowhereZeroIntFlow petersenGraph 4 := by
  rw [hasNowhereZeroIntFlow_four_iff_kleinFour]
  rintro ⟨φ, hφ, hnz⟩
  have h10 : φ 10 = φ 5 + φ 9 := by
    have hv := hφ 5
    have hd : Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = 5) = {9, 10} := by decide
    have hs : Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = 5) = {5} := by decide
    rw [hd, hs, Finset.sum_pair (by decide), Finset.sum_singleton] at hv
    exact klein_eq_of_in2_out1 _ _ _ hv
  have h11 : φ 11 = φ 8 + φ 7 := by
    have hv := hφ 6
    have hd : Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = 6) = {7, 11} := by decide
    have hs : Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = 6) = {8} := by decide
    rw [hd, hs, Finset.sum_pair (by decide), Finset.sum_singleton] at hv
    exact klein_eq_of_in2_out1 _ _ _ hv
  have h12 : φ 12 = φ 6 + φ 5 := by
    have hv := hφ 7
    have hd : Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = 7) = {5, 12} := by decide
    have hs : Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = 7) = {6} := by decide
    rw [hd, hs, Finset.sum_pair (by decide), Finset.sum_singleton] at hv
    exact klein_eq_of_in2_out1 _ _ _ hv
  have h13 : φ 13 = φ 9 + φ 8 := by
    have hv := hφ 8
    have hd : Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = 8) = {8, 13} := by decide
    have hs : Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = 8) = {9} := by decide
    rw [hd, hs, Finset.sum_pair (by decide), Finset.sum_singleton] at hv
    exact klein_eq_of_in2_out1 _ _ _ hv
  have h14 : φ 14 = φ 7 + φ 6 := by
    have hv := hφ 9
    have hd : Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = 9) = {6, 14} := by decide
    have hs : Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = 9) = {7} := by decide
    rw [hd, hs, Finset.sum_pair (by decide), Finset.sum_singleton] at hv
    exact klein_eq_of_in2_out1 _ _ _ hv
  have h0 : φ 0 = φ 4 + φ 10 := by
    have hv := hφ 0
    have hd : Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = 0) = {4} := by decide
    have hs : Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = 0) = {0, 10} := by decide
    rw [hd, hs, Finset.sum_singleton, Finset.sum_pair (by decide)] at hv
    exact klein_eq_of_in1_out2 _ _ _ hv
  have h1 : φ 1 = φ 0 + φ 11 := by
    have hv := hφ 1
    have hd : Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = 1) = {0} := by decide
    have hs : Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = 1) = {1, 11} := by decide
    rw [hd, hs, Finset.sum_singleton, Finset.sum_pair (by decide)] at hv
    exact klein_eq_of_in1_out2 _ _ _ hv
  have h2 : φ 2 = φ 1 + φ 12 := by
    have hv := hφ 2
    have hd : Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = 2) = {1} := by decide
    have hs : Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = 2) = {2, 12} := by decide
    rw [hd, hs, Finset.sum_singleton, Finset.sum_pair (by decide)] at hv
    exact klein_eq_of_in1_out2 _ _ _ hv
  have h3 : φ 3 = φ 2 + φ 13 := by
    have hv := hφ 3
    have hd : Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = 3) = {2} := by decide
    have hs : Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = 3) = {3, 13} := by decide
    rw [hd, hs, Finset.sum_singleton, Finset.sum_pair (by decide)] at hv
    exact klein_eq_of_in1_out2 _ _ _ hv
  have h3_zero : φ 3 = 0 := by
    have hchk := no_petersen_klein_chords_bool (φ 4) (φ 5) (φ 6) (φ 7) (φ 8) (φ 9)
    rcases hchk with hfalse | hzero
    · exfalso
      have htrue :
          (kleinNZ (φ 4) && kleinNZ (φ 5) && kleinNZ (φ 6) &&
           kleinNZ (φ 7) && kleinNZ (φ 8) && kleinNZ (φ 9) &&
           kleinNZ (φ 5 + φ 9) && kleinNZ (φ 8 + φ 7) && kleinNZ (φ 6 + φ 5) &&
           kleinNZ (φ 9 + φ 8) && kleinNZ (φ 7 + φ 6) &&
           kleinNZ (φ 4 + (φ 5 + φ 9)) &&
           kleinNZ ((φ 4 + (φ 5 + φ 9)) + (φ 8 + φ 7)) &&
           kleinNZ (((φ 4 + (φ 5 + φ 9)) + (φ 8 + φ 7)) + (φ 6 + φ 5))) = true := by
        have ht : ∀ x : ZMod 2 × ZMod 2, x ≠ 0 → kleinNZ x = true :=
          fun x hx => decide_eq_true hx
        rw [← h10, ← h11, ← h12, ← h13, ← h14, ← h0, ← h1, ← h2]
        simp [ht (φ 4) (hnz 4), ht (φ 5) (hnz 5), ht (φ 6) (hnz 6),
          ht (φ 7) (hnz 7), ht (φ 8) (hnz 8), ht (φ 9) (hnz 9),
          ht (φ 10) (hnz 10), ht (φ 11) (hnz 11), ht (φ 12) (hnz 12),
          ht (φ 13) (hnz 13), ht (φ 14) (hnz 14),
          ht (φ 0) (hnz 0), ht (φ 1) (hnz 1), ht (φ 2) (hnz 2)]
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse
    · rw [h3, h2, h1, h0, h10, h11, h12, h13]
      exact hzero
  exact hnz 3 h3_zero

/-- Exact flow resistance of the Petersen graph: `flowResistance petersenGraph = 1`. -/
theorem flowResistance_petersenGraph_eq_one :
    flowResistance petersenGraph = 1 := by
  apply le_antisymm
  · rw [flowResistance_le_iff]
    refine ⟨petersenOneZeroFlow, isIntFourFlow_petersenOneZeroFlow, ?_⟩
    rw [zeroEdges_petersenOneZeroFlow, Finset.card_singleton]
  · by_contra hlt
    have hle0 : flowResistance petersenGraph ≤ 0 := by omega
    rw [flowResistance_le_iff] at hle0
    rcases hle0 with ⟨f, hf, hcard0⟩
    apply not_hasNowhereZeroIntFlow_four_petersenGraph
    refine ⟨f, hf.1, fun e => ⟨?_, hf.2 e⟩⟩
    intro h0
    have hmem : e ∈ zeroEdges f := Finset.mem_filter.mpr ⟨Finset.mem_univ e, h0⟩
    have hpos : 1 ≤ (zeroEdges f).card := Finset.card_pos.mpr ⟨e, hmem⟩
    omega

/-- Exact flow resistance of the `(k + 1)`-subdivided Petersen graph:
`flowResistance (subdivGraph petersenGraph k) = k + 1` (`= 3` at `k = 2`, unbounded as `k → ∞`). -/
theorem flowResistance_subdivPetersen_eq (k : ℕ) :
    flowResistance (subdivGraph petersenGraph k) = k + 1 := by
  rw [flowResistance_subdivGraph_eq, flowResistance_petersenGraph_eq_one, mul_one]

/-! ### Universal Failure of `unit_dominance` and `cut_bound` Across All `4`-Flows (`k ≥ 1`) -/

/-- **General Subdivision Obstruction for `unit_dominance` and `cut_bound`**:
whenever `1 ≤ flowResistance G` and `1 ≤ k`, *every* integer `4`-flow `f` on `subdivGraph G k`
admits a singleton internal cut `S = {Sum.inr (e₀, 0)}` with `(cutEdges _ S).card = 2`,
`(cutEdges _ S ∩ zeroEdges f).card = 2`, and `(cutAbsFiber (cutEdges _ S) f 1).card = 0`, hence
violating both `unit_dominance` and `cut_bound`. -/
theorem subdivGraph_exists_bad_internal_cut_of_pos_flowResistance
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hrf : 1 ≤ flowResistance G)
    {k : ℕ} (hk : 1 ≤ k) {f : E × Fin (k + 1) → ℤ} (hf : IsIntFourFlow (subdivGraph G k) f) :
    ∃ S : Finset (V ⊕ (E × Fin k)),
      (cutEdges (subdivGraph G k) S).card = 2 ∧
      (cutEdges (subdivGraph G k) S ∩ zeroEdges f).card = 2 ∧
      (cutAbsFiber (cutEdges (subdivGraph G k) S) f 1).card = 0 := by
  let f₀ : E → ℤ := fun e => f (e, ⟨0, Nat.zero_lt_succ k⟩)
  have hf₀ : IsIntFourFlow G f₀ :=
    ⟨isCirculation_subdiv_proj hf.1, fun e => hf.2 (e, ⟨0, Nat.zero_lt_succ k⟩)⟩
  have hle : flowResistance G ≤ (zeroEdges f₀).card :=
    (flowResistance_le_iff G _).mpr ⟨f₀, hf₀, le_rfl⟩
  rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hrf.trans hle)) with ⟨e₀, he₀⟩
  have hf₀_zero : f₀ e₀ = 0 := (Finset.mem_filter.mp he₀).2
  let j₀ : Fin k := ⟨0, hk⟩
  let S : Finset (V ⊕ (E × Fin k)) := {Sum.inr (e₀, j₀)}
  let p₀ : E × Fin (k + 1) := (e₀, ⟨0, Nat.lt_succ_of_lt hk⟩)
  let p₁ : E × Fin (k + 1) := (e₀, ⟨1, Nat.succ_lt_succ hk⟩)
  have hp_ne : p₀ ≠ p₁ := by
    intro h; have := congrArg (fun q : E × Fin (k + 1) => q.2.1) h; dsimp [p₀, p₁] at this; omega
  have hcut : cutEdges (subdivGraph G k) S = {p₀, p₁} :=
    cutEdges_subdivGraph_singleton_inr G k e₀ j₀
  have hp₀_z : f p₀ = 0 := by
    have hs := subdiv_circulation_eq_zero_seg hf.1 e₀ ⟨0, Nat.lt_succ_of_lt hk⟩
    exact hs.trans hf₀_zero
  have hp₁_z : f p₁ = 0 := by
    have hs := subdiv_circulation_eq_zero_seg hf.1 e₀ ⟨1, Nat.succ_lt_succ hk⟩
    exact hs.trans hf₀_zero
  have hinter : cutEdges (subdivGraph G k) S ∩ zeroEdges f = {p₀, p₁} := by
    rw [hcut]
    ext p
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, zeroEdges,
      Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    rintro (rfl | rfl)
    · exact hp₀_z
    · exact hp₁_z
  have hfib1 : cutAbsFiber (cutEdges (subdivGraph G k) S) f 1 = ∅ := by
    rw [hcut, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, habs⟩
    rcases Finset.mem_insert.mp hmem with rfl | hp'
    · rw [hp₀_z] at habs; norm_num at habs
    · rw [Finset.mem_singleton.mp hp', hp₁_z] at habs; norm_num at habs
  exact ⟨S, by rw [hcut, Finset.card_pair hp_ne],
    by rw [hinter, Finset.card_pair hp_ne],
    by rw [hfib1, Finset.card_empty]⟩

/-- For every `k ≥ 1` (in particular `k = 2` where `flowResistance = 3`, and all `k ≥ 2` where
`flowResistance = k + 1 ≥ 3`), **no** integer `4`-flow `f` on `subdivGraph petersenGraph k`
satisfies `unit_dominance` or `cut_bound`. -/
theorem subdivPetersen_no_fourFlow_satisfies_unit_dominance_or_cut_bound
    {k : ℕ} (hk : 1 ≤ k) {f : Fin 15 × Fin (k + 1) → ℤ}
    (hf : IsIntFourFlow (subdivGraph petersenGraph k) f) :
    (¬ ∀ S : Finset (Fin 10 ⊕ (Fin 15 × Fin k)),
        (cutEdges (subdivGraph petersenGraph k) S ∩ zeroEdges f).card ≤
          (cutAbsFiber (cutEdges (subdivGraph petersenGraph k) S) f 1).card) ∧
    (¬ ∀ S : Finset (Fin 10 ⊕ (Fin 15 × Fin k)),
        1 ≤ (cutEdges (subdivGraph petersenGraph k) S ∩ zeroEdges f).card →
        5 * (cutEdges (subdivGraph petersenGraph k) S ∩ zeroEdges f).card ≤
          (cutEdges (subdivGraph petersenGraph k) S).card + 3) := by
  have hrf1 : 1 ≤ flowResistance petersenGraph := by
    rw [flowResistance_petersenGraph_eq_one]
  rcases subdivGraph_exists_bad_internal_cut_of_pos_flowResistance hrf1 hk hf with
    ⟨S, hc, hz, hc1⟩
  constructor
  · intro hall
    have h := hall S; omega
  · intro hall
    have h := hall S (by omega); omega

end TruthMines.TutteFiveFlowConjecture
