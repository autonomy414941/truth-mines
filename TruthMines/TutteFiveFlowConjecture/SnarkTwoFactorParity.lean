import TruthMines.TutteFiveFlowConjecture.SnarkFlowResistance
import TruthMines.TutteFiveFlowConjecture.KempeSwitching

/-!
# Explicit `2`-Factor Existence and `ZMod 2` Wire-Parity Propagation on `flowSnark b`

Constructs an explicit `1`-factor / `2`-factor on `flowSnark b` and proves `ZMod 2` cut-parity
invariance of `2`-factor wire counts along each cyclic chain.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Explicit `1`-Factor / `2`-Factor Existence and `ZMod 2` Cut-Parity Propagation -/

private def inSnarkM0 {b : ℕ} : SnarkE b → Bool
  | .spoke c => decide (c = 0)
  | .cInt c e =>
    if c = 0 then decide (e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7)
    else if c = 1 then decide (e = 1 ∨ e = 4 ∨ e = 6 ∨ e = 7)
    else decide (e = 2 ∨ e = 5 ∨ e = 7 ∨ e = 10)
  | .bInt c _ e =>
    if c = 1 then decide (e = 1 ∨ e = 6 ∨ e = 9)
    else decide (e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6)
  | .wire c _ t => decide (c = 1 ∧ t = 0)

lemma flowSnark_exists_isTwoFactor (b : ℕ) : ∃ F : Finset (SnarkE b), IsTwoFactor (flowSnark b) F := by
  let M₀ : Finset (SnarkE b) := Finset.univ.filter (fun e => inSnarkM0 e = true)
  have hM₀ : IsOneFactor (flowSnark b) M₀ := by
    intro w
    have hfilt :
        incidentEdges (flowSnark b) w ∩ M₀ =
        (snarkInEdges b w ∪ snarkOutEdges b w).filter (fun e => inSnarkM0 e = true) := by
      rw [incidentEdges_flowSnark_eq]; ext e; simp [M₀]
    rw [hfilt]
    cases w with
    | hub =>
      simp [snarkInEdges, snarkOutEdges, Finset.filter_insert, Finset.filter_singleton, inSnarkM0]
    | corner c v =>
      fin_cases c <;> fin_cases v <;>
        simp [snarkInEdges, snarkOutEdges, Finset.insert_union,
          Finset.filter_insert, Finset.filter_singleton, inSnarkM0,
          fin3_neg_one, fin3_sub_2]
    | block c i v =>
      fin_cases c <;> fin_cases v <;>
        simp [snarkInEdges, snarkOutEdges, Finset.insert_union,
          Finset.filter_insert, Finset.filter_singleton, inSnarkM0]
  exact ⟨Finset.univ \ M₀, isTwoFactor_compl_of_isOneFactor (flowSnark_isLooplessCubic b) hM₀⟩

private lemma cutEdges_inter_card_zmod2_zero_of_isTwoFactor {b : ℕ}
    {F : Finset (SnarkE b)} (hF : IsTwoFactor (flowSnark b) F) (R : Finset (SnarkV b)) :
    (((cutEdges (flowSnark b) R ∩ F).card : ℕ) : ZMod 2) = 0 := by
  let G := flowSnark b
  have hloop := flowSnark_loopless b
  have hsum_zero : ∑ w ∈ R, (((incidentEdges G w ∩ F).card : ℕ) : ZMod 2) = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [hF w]; decide
  have hrew :
      ∀ w ∈ R,
        (((incidentEdges G w ∩ F).card : ℕ) : ZMod 2) =
        ∑ e ∈ F, (if G.dst e = w ∨ G.src e = w then (1 : ZMod 2) else 0) := by
    intro w _
    have hc :
        (incidentEdges G w ∩ F).card =
        (F.filter (fun e => G.dst e = w ∨ G.src e = w)).card := by
      congr 1; ext e; simp [incidentEdges, and_comm]
    rw [hc, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : G.dst e = w ∨ G.src e = w <;> simp [h]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm] at hsum_zero
  have hedge :
      ∀ e ∈ F,
        (∑ w ∈ R, (if G.dst e = w ∨ G.src e = w then (1 : ZMod 2) else 0)) =
        (if e ∈ cutEdges G R then (1 : ZMod 2) else 0) := by
    intro e _
    have hne_ep : G.src e ≠ G.dst e := hloop e
    rw [← Finset.sum_filter]
    by_cases hs : G.src e ∈ R <;> by_cases hd : G.dst e ∈ R
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = {G.src e, G.dst e} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl | rfl⟩; exact Or.inr rfl; exact Or.inl rfl
        · rintro (rfl | rfl); exact ⟨hs, Or.inr rfl⟩; exact ⟨hd, Or.inl rfl⟩
      have hnc : e ∉ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_pair hne_ep]; simp only [hnc, ↓reduceIte]; decide
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = {G.src e} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl⟩; exact False.elim (hd hw); rfl
        · rintro rfl; exact ⟨hs, Or.inr rfl⟩
      have hc : e ∈ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_singleton]; simp [hc]
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = {G.dst e} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl⟩; rfl; exact False.elim (hs hw)
        · rintro rfl; exact ⟨hd, Or.inl rfl⟩
      have hc : e ∈ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_singleton]; simp [hc]
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hw, rfl | rfl⟩; exact hd hw; exact hs hw
      have hnc : e ∉ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_empty]; simp [hnc]
  rw [Finset.sum_congr rfl hedge, ← Finset.sum_filter] at hsum_zero
  have hfilt_eq : F.filter (fun e => e ∈ cutEdges G R) = cutEdges G R ∩ F := by
    ext e; simp [and_comm]
  rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_zero
  exact hsum_zero

def wireCount {b : ℕ} (F : Finset (SnarkE b)) (c : Fin 3) (j : Fin (b + 1)) : ℕ :=
  (if SnarkE.wire c j 0 ∈ F then 1 else 0) + (if SnarkE.wire c j 1 ∈ F then 1 else 0)

private lemma wireCount_zmod2_const {b : ℕ}
    {F : Finset (SnarkE b)} (hF : IsTwoFactor (flowSnark b) F)
    (c : Fin 3) (j : Fin (b + 1)) :
    ((wireCount F c j : ℕ) : ZMod 2) = ((wireCount F c 0 : ℕ) : ZMod 2) := by
  have hstep : ∀ (n : ℕ) (hn : n < b + 1),
      ((wireCount F c ⟨n, hn⟩ : ℕ) : ZMod 2) = ((wireCount F c 0 : ℕ) : ZMod 2) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hmb : m < b := by omega
      let i : Fin b := ⟨m, hmb⟩
      have hpar := cutEdges_inter_card_zmod2_zero_of_isTwoFactor hF (blockVerts b c i)
      have hcut_eq :
          cutEdges (flowSnark b) (blockVerts b c i) ∩ F =
          ({.wire c i.castSucc 0, .wire c i.castSucc 1, .wire c i.succ 0, .wire c i.succ 1} :
            Finset (SnarkE b)).filter (fun e => e ∈ F) := by
        rw [cutEdges, inCutEdges_blockVerts, outCutEdges_blockVerts]
        ext e; simp; tauto
      have hcs_ne_su : i.castSucc ≠ i.succ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have h1 : (SnarkE.wire c i.castSucc 0 : SnarkE b) ∉
          ({.wire c i.castSucc 1, .wire c i.succ 0, .wire c i.succ 1} : Finset (SnarkE b)) := by
        simp [hcs_ne_su]
      have h2 : (SnarkE.wire c i.castSucc 1 : SnarkE b) ∉
          ({.wire c i.succ 0, .wire c i.succ 1} : Finset (SnarkE b)) := by
        simp [hcs_ne_su]
      have h3 : (SnarkE.wire c i.succ 0 : SnarkE b) ≠ .wire c i.succ 1 := by simp
      rw [hcut_eq, Finset.card_filter, Finset.sum_insert h1, Finset.sum_insert h2,
          Finset.sum_pair h3] at hpar
      have hcard_sum :
          (if SnarkE.wire c i.castSucc 0 ∈ F then 1 else 0) +
          ((if SnarkE.wire c i.castSucc 1 ∈ F then 1 else 0) +
           ((if SnarkE.wire c i.succ 0 ∈ F then 1 else 0) +
            (if SnarkE.wire c i.succ 1 ∈ F then 1 else 0))) =
          wireCount F c i.castSucc + wireCount F c i.succ := by
        dsimp [wireCount]; omega
      rw [hcard_sum, Nat.cast_add] at hpar
      have heq_z2 : ∀ x y : ZMod 2, x + y = 0 → y = x := by decide
      have hsucc : i.succ = ⟨m + 1, hm⟩ := rfl
      have hcast : i.castSucc = ⟨m, by omega⟩ := rfl
      rw [← hsucc, heq_z2 _ _ hpar, hcast]
      exact ih (by omega)
  exact hstep j.val j.isLt

lemma exists_chain_with_unit_wires {b : ℕ}
    {F : Finset (SnarkE b)} (hF : IsTwoFactor (flowSnark b) F) :
    ∃ c : Fin 3, ∀ j : Fin (b + 1), wireCount F c j = 1 := by
  have hhub := hF .hub
  have hhub_eq :
      incidentEdges (flowSnark b) .hub ∩ F =
      ({.spoke 0, .spoke 1, .spoke 2} : Finset (SnarkE b)).filter (fun e => e ∈ F) := by
    rw [incidentEdges_flowSnark_eq]
    ext e; simp [snarkInEdges, snarkOutEdges]
  have hs01 : (SnarkE.spoke 0 : SnarkE b) ∉ ({.spoke 1, .spoke 2} : Finset (SnarkE b)) := by simp
  have hs12 : (SnarkE.spoke 1 : SnarkE b) ≠ .spoke 2 := by simp
  rw [hhub_eq, Finset.card_filter, Finset.sum_insert hs01, Finset.sum_pair hs12] at hhub
  have hex_spoke : ∃ c₀ : Fin 3, SnarkE.spoke c₀ ∈ F := by
    by_cases h0 : SnarkE.spoke 0 ∈ F
    · exact ⟨0, h0⟩
    · by_cases h1 : SnarkE.spoke 1 ∈ F
      · exact ⟨1, h1⟩
      · by_cases h2 : SnarkE.spoke 2 ∈ F
        · exact ⟨2, h2⟩
        · exfalso; simp [h0, h1, h2] at hhub
  rcases hex_spoke with ⟨c₀, hsp₀⟩
  have hpar := cutEdges_inter_card_zmod2_zero_of_isTwoFactor hF (cornerVerts b c₀)
  have hcut_eq :
      cutEdges (flowSnark b) (cornerVerts b c₀) ∩ F =
      ({.spoke c₀, .wire (c₀ - 1) (Fin.last b) 0, .wire (c₀ - 1) (Fin.last b) 1,
        .wire c₀ 0 0, .wire c₀ 0 1} : Finset (SnarkE b)).filter (fun e => e ∈ F) := by
    rw [cutEdges, inCutEdges_cornerVerts, outCutEdges_cornerVerts]
    ext e; simp; tauto
  have hc_ne : c₀ - 1 ≠ c₀ := by
    have : ∀ c' : Fin 3, c' - 1 ≠ c' := by decide
    exact this c₀
  have h1 : (SnarkE.spoke c₀ : SnarkE b) ∉
      ({.wire (c₀ - 1) (Fin.last b) 0, .wire (c₀ - 1) (Fin.last b) 1,
        .wire c₀ 0 0, .wire c₀ 0 1} : Finset (SnarkE b)) := by simp
  have h2 : (SnarkE.wire (c₀ - 1) (Fin.last b) 0 : SnarkE b) ∉
      ({.wire (c₀ - 1) (Fin.last b) 1, .wire c₀ 0 0, .wire c₀ 0 1} : Finset (SnarkE b)) := by
    simp [hc_ne]
  have h3 : (SnarkE.wire (c₀ - 1) (Fin.last b) 1 : SnarkE b) ∉
      ({.wire c₀ 0 0, .wire c₀ 0 1} : Finset (SnarkE b)) := by simp [hc_ne]
  have h4 : (SnarkE.wire c₀ 0 0 : SnarkE b) ≠ .wire c₀ 0 1 := by simp
  rw [hcut_eq, Finset.card_filter, Finset.sum_insert h1, Finset.sum_insert h2,
      Finset.sum_insert h3, Finset.sum_pair h4] at hpar
  have hsum_eq :
      (if SnarkE.spoke c₀ ∈ F then 1 else 0) +
      ((if SnarkE.wire (c₀ - 1) (Fin.last b) 0 ∈ F then 1 else 0) +
       ((if SnarkE.wire (c₀ - 1) (Fin.last b) 1 ∈ F then 1 else 0) +
        ((if SnarkE.wire c₀ 0 0 ∈ F then 1 else 0) +
         (if SnarkE.wire c₀ 0 1 ∈ F then 1 else 0)))) =
      1 + wireCount F (c₀ - 1) (Fin.last b) + wireCount F c₀ 0 := by
    simp only [hsp₀, ↓reduceIte, wireCount]; omega
  rw [hsum_eq, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      wireCount_zmod2_const hF (c₀ - 1) (Fin.last b)] at hpar
  have hor_z2 : ∀ x y : ZMod 2, 1 + x + y = 0 → (x = 1 ∨ y = 1) := by decide
  have hw_eq_one : ∀ {c : Fin 3} {j : Fin (b + 1)},
      ((wireCount F c j : ℕ) : ZMod 2) = 1 → wireCount F c j = 1 := by
    intro c j hz1
    have hle : wireCount F c j ≤ 2 := by
      dsimp [wireCount]
      by_cases a : SnarkE.wire c j 0 ∈ F <;> by_cases d : SnarkE.wire c j 1 ∈ F <;> simp [a, d]
    have hcases : wireCount F c j = 0 ∨ wireCount F c j = 1 ∨ wireCount F c j = 2 := by omega
    rcases hcases with h0 | h1' | h2'
    · rw [h0] at hz1; exfalso; exact zero_ne_one hz1
    · exact h1'
    · rw [h2'] at hz1; exfalso; revert hz1; decide
  rcases hor_z2 _ _ hpar with hc_prev | hc_cur
  · refine ⟨c₀ - 1, fun j => hw_eq_one ?_⟩
    rw [wireCount_zmod2_const hF (c₀ - 1) j]
    exact hc_prev
  · refine ⟨c₀, fun j => hw_eq_one ?_⟩
    rw [wireCount_zmod2_const hF c₀ j]
    exact hc_cur

end TruthMines.TutteFiveFlowConjecture
