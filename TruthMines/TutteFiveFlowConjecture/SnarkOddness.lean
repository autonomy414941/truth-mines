import TruthMines.TutteFiveFlowConjecture.SnarkTwoFactorParity
import TruthMines.TutteFiveFlowConjecture.FlowResistanceTwoBound

/-!
# Local `5`-Cycle Trap on `X`, Unbounded Oddness `b ≤ oddness (flowSnark b)`, and Exact `r_f = 3`

Proves that every `2`-factor crossing a chain of `flowSnark b` with unit wire parity traps an
isolated `5`-cycle inside every `X`-block of that chain (`flowSnark_oddness_ge`), and combines it
with `flowSnark_flowResistance_le_three` and `oddness_le_four_of_flowResistance_le_two` to deduce
`flowSnark_flowResistance_eq_three` (`b ≥ 5`) and `exists_bridgeless_cubic_flowResistance_three_oddness_ge`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Local `5`-Cycle Trap on `X` and `b ≤ oddness (flowSnark b)` -/

private def b2n (x : Bool) : ℕ := if x then 1 else 0

private lemma x_twoFactor_classify
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 wl0 wl1 wr0 wr1 : Bool)
    (hwl : b2n wl0 + b2n wl1 = 1)
    (hv0 : b2n wl0 + b2n b0 + b2n b3 = 2)
    (hv1 : b2n b0 + b2n b1 + b2n b4 = 2)
    (hv2 : b2n b1 + b2n b2 + b2n b5 = 2)
    (hv3 : b2n b2 + b2n wl1 + b2n b6 = 2)
    (hv4 : b2n b3 + b2n b8 + b2n b9 = 2)
    (hv5 : b2n b4 + b2n b7 + b2n wr0 = 2)
    (hv6 : b2n b5 + b2n b9 + b2n wr1 = 2)
    (hv7 : b2n b6 + b2n b7 + b2n b8 = 2) :
    ((b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, wl0, wl1, wr0, wr1) =
      (true, false, true, false, true, true, true, false, true, true, true, false, true, false)) ∨
    ((b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, wl0, wl1, wr0, wr1) =
      (true, true, false, true, false, true, true, true, false, true, false, true, true, false)) ∨
    ((b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, wl0, wl1, wr0, wr1) =
      (false, true, true, true, true, false, true, true, false, true, true, false, false, true)) ∨
    ((b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, wl0, wl1, wr0, wr1) =
      (true, false, true, true, true, true, false, true, true, false, false, true, false, true)) := by
  cases wl0 <;> cases wl1 <;> simp [b2n] at hwl
  all_goals
    cases b0 <;> cases b3 <;> simp [b2n] at hv0
    all_goals
      cases b1 <;> cases b4 <;> simp [b2n] at hv1
      all_goals
        cases b2 <;> cases b5 <;> simp [b2n] at hv2
        all_goals
          cases b6 <;> simp [b2n] at hv3
          all_goals
            cases wr0 <;> cases b7 <;> simp [b2n] at hv5
            all_goals
              cases b8 <;> simp [b2n] at hv7
              all_goals
                cases b9 <;> simp [b2n] at hv4
                all_goals
                  cases wr1 <;> simp [b2n] at hv6
                  all_goals
                    simp

private lemma compOf_eq_local_fiveCycle {b : ℕ}
    {F : Finset (SnarkE b)} (c : Fin 3) (i : Fin b)
    (S : Finset (Fin 8)) (v₀ : Fin 8) (hv₀ : v₀ ∈ S)
    (hconn : ∀ v ∈ S,
      Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i v₀) (.block c i v))
    (hint_closed : ∀ e₀ : Fin 10, SnarkE.bInt c i e₀ ∈ F → (xSrc e₀ ∈ S ↔ xDst e₀ ∈ S))
    (hwl0 : (0 : Fin 8) ∈ S → SnarkE.wire c i.castSucc 0 ∉ F)
    (hwl1 : (3 : Fin 8) ∈ S → SnarkE.wire c i.castSucc 1 ∉ F)
    (hwr0 : (5 : Fin 8) ∈ S → SnarkE.wire c i.succ 0 ∉ F)
    (hwr1 : (6 : Fin 8) ∈ S → SnarkE.wire c i.succ 1 ∉ F) :
    compOf (flowSnark b) F (.block c i v₀) = S.image (SnarkV.block c i) := by
  let C₀ := S.image (SnarkV.block c i)
  have hmem_C₀ : ∀ w : SnarkV b, w ∈ C₀ ↔ ∃ v ∈ S, w = .block c i v := by
    intro w; simp [C₀, eq_comm]
  have hedge_closed :
      ∀ e ∈ F, ((flowSnark b).src e ∈ C₀ ↔ (flowSnark b).dst e ∈ C₀) := by
    intro e heF
    rw [hmem_C₀, hmem_C₀]
    cases e with
    | spoke c' => simp [flowSnark]
    | cInt c' e' => simp [flowSnark]
    | bInt c' i' e₀ =>
      by_cases hci : c' = c ∧ i' = i
      · rcases hci with ⟨rfl, rfl⟩
        simp only [flowSnark, SnarkV.block.injEq, true_and]
        have hl : (∃ v ∈ S, xSrc e₀ = v) ↔ xSrc e₀ ∈ S :=
          ⟨fun ⟨v, hv, heq⟩ => heq ▸ hv, fun h => ⟨xSrc e₀, h, rfl⟩⟩
        have hr : (∃ v ∈ S, xDst e₀ = v) ↔ xDst e₀ ∈ S :=
          ⟨fun ⟨v, hv, heq⟩ => heq ▸ hv, fun h => ⟨xDst e₀, h, rfl⟩⟩
        rw [hl, hr]
        exact hint_closed e₀ heF
      · dsimp [flowSnark]
        constructor
        · rintro ⟨v, _, h⟩
          exact False.elim (hci ⟨(SnarkV.block.inj h).1, (SnarkV.block.inj h).2.1⟩)
        · rintro ⟨v, _, h⟩
          exact False.elim (hci ⟨(SnarkV.block.inj h).1, (SnarkV.block.inj h).2.1⟩)
    | wire c' j' t' =>
      have hns : ¬∃ v ∈ S, wireSrc b c' j' t' = .block c i v := by
        rintro ⟨v, hvS, hsrc⟩
        dsimp [wireSrc] at hsrc
        by_cases hz : (j' : ℕ) = 0
        · simp [hz] at hsrc
        · simp only [hz, ↓reduceDIte, SnarkV.block.injEq] at hsrc
          rcases hsrc with ⟨rfl, hij, hv_eq⟩
          have hj : j' = i.succ := by
            apply Fin.ext
            have hv' := congrArg Fin.val hij
            dsimp at hv' ⊢; omega
          subst hj; subst hv_eq
          fin_cases t'
          · exact hwr0 hvS heF
          · exact hwr1 hvS heF
      have hnd : ¬∃ v ∈ S, wireDst b c' j' t' = .block c i v := by
        rintro ⟨v, hvS, hdst⟩
        dsimp [wireDst] at hdst
        by_cases hlt : (j' : ℕ) < b
        · simp only [hlt, ↓reduceDIte, SnarkV.block.injEq] at hdst
          rcases hdst with ⟨rfl, hij, hv_eq⟩
          have hj : j' = i.castSucc := by apply Fin.ext; simpa using congrArg Fin.val hij
          subst hj; subst hv_eq
          fin_cases t'
          · exact hwl0 hvS heF
          · exact hwl1 hvS heF
        · simp [hlt] at hdst
      dsimp [flowSnark]
      exact ⟨fun h => False.elim (hns h), fun h => False.elim (hnd h)⟩
  apply Finset.Subset.antisymm
  · intro w hw
    rw [mem_compOf_iff] at hw
    have hv₀_C₀ : SnarkV.block c i v₀ ∈ C₀ := (hmem_C₀ _).mpr ⟨v₀, hv₀, rfl⟩
    induction hw with
    | refl => exact hv₀_C₀
    | @tail a d _ hadj ih =>
      rcases hadj with ⟨e, heF, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (hedge_closed e heF).mp ih
      · exact (hedge_closed e heF).mpr ih
  · intro w hw
    rcases (hmem_C₀ w).mp hw with ⟨v, hvS, rfl⟩
    exact (mem_compOf_iff _ _ _ _).mpr (hconn v hvS)

private lemma adj_bInt_fwd {b : ℕ} {F : Finset (SnarkE b)} {c : Fin 3} {i : Fin b}
    {e₀ : Fin 10} (he : SnarkE.bInt c i e₀ ∈ F) :
    Relation.ReflTransGen (AdjIn (flowSnark b) F)
      (.block c i (xSrc e₀)) (.block c i (xDst e₀)) :=
  Relation.ReflTransGen.single ⟨.bInt c i e₀, he, Or.inl ⟨rfl, rfl⟩⟩

private lemma adj_bInt_bwd {b : ℕ} {F : Finset (SnarkE b)} {c : Fin 3} {i : Fin b}
    {e₀ : Fin 10} (he : SnarkE.bInt c i e₀ ∈ F) :
    Relation.ReflTransGen (AdjIn (flowSnark b) F)
      (.block c i (xDst e₀)) (.block c i (xSrc e₀)) :=
  Relation.ReflTransGen.single ⟨.bInt c i e₀, he, Or.inr ⟨rfl, rfl⟩⟩

private lemma card_inter_three {E : Type} [DecidableEq E]
    {e₁ e₂ e₃ : E} (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) (F : Finset E) :
    (({e₁, e₂, e₃} : Finset E) ∩ F).card =
      b2n (decide (e₁ ∈ F)) + b2n (decide (e₂ ∈ F)) + b2n (decide (e₃ ∈ F)) := by
  have hfilt : ({e₁, e₂, e₃} : Finset E) ∩ F = ({e₁, e₂, e₃} : Finset E).filter (fun e => e ∈ F) := by
    ext e; simp
  have h1 : e₁ ∉ ({e₂, e₃} : Finset E) := by simp [h12, h13]
  have h2 : e₂ ∉ ({e₃} : Finset E) := by simp [h23]
  rw [hfilt, Finset.card_filter, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  dsimp [b2n]
  by_cases m1 : e₁ ∈ F <;> by_cases m2 : e₂ ∈ F <;> by_cases m3 : e₃ ∈ F <;>
    simp [m1, m2, m3]

private lemma exists_odd_comp_in_block {b : ℕ}
    {F : Finset (SnarkE b)} (hF : IsTwoFactor (flowSnark b) F)
    (c : Fin 3) (i : Fin b) (hwc : wireCount F c i.castSucc = 1) :
    ∃ v₀ : Fin 8,
      Odd (compOf (flowSnark b) F (.block c i v₀)).card ∧
      compOf (flowSnark b) F (.block c i v₀) ⊆ blockVerts b c i := by
  have hdeg : ∀ (v : Fin 8) (e₁ e₂ e₃ : SnarkE b),
      e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      snarkInEdges b (.block c i v) ∪ snarkOutEdges b (.block c i v) = {e₁, e₂, e₃} →
      b2n (decide (e₁ ∈ F)) + b2n (decide (e₂ ∈ F)) + b2n (decide (e₃ ∈ F)) = 2 := by
    intro v e₁ e₂ e₃ h12 h13 h23 hset
    have hv := hF (.block c i v)
    rw [incidentEdges_flowSnark_eq, hset, card_inter_three h12 h13 h23 F] at hv
    exact hv
  have hwl :
      b2n (decide (SnarkE.wire c i.castSucc 0 ∈ F)) +
      b2n (decide (SnarkE.wire c i.castSucc 1 ∈ F)) = 1 := by
    dsimp [wireCount] at hwc
    dsimp [b2n]
    by_cases a : SnarkE.wire c i.castSucc 0 ∈ F <;>
    by_cases d : SnarkE.wire c i.castSucc 1 ∈ F <;> simp_all
  have hv0 := hdeg 0 (.wire c i.castSucc 0) (.bInt c i 0) (.bInt c i 3)
    (by simp) (by simp) (by simp) (by ext e; simp [snarkInEdges, snarkOutEdges]; tauto)
  have hv1 := hdeg 1 (.bInt c i 0) (.bInt c i 1) (.bInt c i 4)
    (by simp) (by simp) (by simp) (by ext e; simp [snarkInEdges, snarkOutEdges]; tauto)
  have hv2 := hdeg 2 (.bInt c i 1) (.bInt c i 2) (.bInt c i 5)
    (by simp) (by simp) (by simp) (by ext e; simp [snarkInEdges, snarkOutEdges]; tauto)
  have hv3 :
      b2n (decide (SnarkE.bInt c i 2 ∈ F)) +
      b2n (decide (SnarkE.wire c i.castSucc 1 ∈ F)) +
      b2n (decide (SnarkE.bInt c i 6 ∈ F)) = 2 :=
    hdeg 3 (.bInt c i 2) (.wire c i.castSucc 1) (.bInt c i 6)
      (by simp) (by simp) (by simp) (by ext e; simp [snarkInEdges, snarkOutEdges])
  have hv4 := hdeg 4 (.bInt c i 3) (.bInt c i 8) (.bInt c i 9)
    (by simp) (by simp) (by simp) (by ext e; simp [snarkInEdges, snarkOutEdges])
  have hv5 := hdeg 5 (.bInt c i 4) (.bInt c i 7) (.wire c i.succ 0)
    (by simp) (by simp) (by simp) (by ext e; simp [snarkInEdges, snarkOutEdges]; tauto)
  have hv6 := hdeg 6 (.bInt c i 5) (.bInt c i 9) (.wire c i.succ 1)
    (by simp) (by simp) (by simp) (by ext e; simp [snarkInEdges, snarkOutEdges])
  have hv7 := hdeg 7 (.bInt c i 6) (.bInt c i 7) (.bInt c i 8)
    (by simp) (by simp) (by simp) (by ext e; simp [snarkInEdges, snarkOutEdges])
  have hcls := x_twoFactor_classify
    (decide (SnarkE.bInt c i 0 ∈ F)) (decide (SnarkE.bInt c i 1 ∈ F))
    (decide (SnarkE.bInt c i 2 ∈ F)) (decide (SnarkE.bInt c i 3 ∈ F))
    (decide (SnarkE.bInt c i 4 ∈ F)) (decide (SnarkE.bInt c i 5 ∈ F))
    (decide (SnarkE.bInt c i 6 ∈ F)) (decide (SnarkE.bInt c i 7 ∈ F))
    (decide (SnarkE.bInt c i 8 ∈ F)) (decide (SnarkE.bInt c i 9 ∈ F))
    (decide (SnarkE.wire c i.castSucc 0 ∈ F)) (decide (SnarkE.wire c i.castSucc 1 ∈ F))
    (decide (SnarkE.wire c i.succ 0 ∈ F)) (decide (SnarkE.wire c i.succ 1 ∈ F))
    hwl hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7
  have hinj : Function.Injective (SnarkV.block c i) :=
    fun _ _ h => (SnarkV.block.inj h).2.2
  have hsub_bv : ∀ S : Finset (Fin 8), S.image (SnarkV.block c i) ⊆ blockVerts b c i :=
    fun S => Finset.image_subset_image (Finset.subset_univ S)
  rcases hcls with hm | hm | hm | hm
  · -- Mask 1: `S = {2, 3, 4, 6, 7}`, cycle `2 -(2)-> 3 -(6)-> 7 -(8)-> 4 -(9)-> 6`
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hm
    rcases hm with ⟨_, hb1, hb2, hb3, _, hb5, hb6, hb7, hb8, _, _, hwl1, _, hwr1⟩
    have hcomp :
        compOf (flowSnark b) F (.block c i 2) =
        ({2, 3, 4, 6, 7} : Finset (Fin 8)).image (SnarkV.block c i) := by
      refine compOf_eq_local_fiveCycle c i ({2, 3, 4, 6, 7} : Finset (Fin 8)) 2 (by decide) ?_ ?_
        (fun h => by simp at h) (fun _ => hwl1)
        (fun h => by simp at h) (fun _ => hwr1)
      · have hp3 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 2) (.block c i 3) :=
          adj_bInt_fwd (e₀ := 2) hb2
        have hp7 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 2) (.block c i 7) :=
          hp3.trans (adj_bInt_fwd (e₀ := 6) hb6)
        have hp4 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 2) (.block c i 4) :=
          hp7.trans (adj_bInt_fwd (e₀ := 8) hb8)
        have hp6 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 2) (.block c i 6) :=
          adj_bInt_fwd (e₀ := 5) hb5
        intro v; fin_cases v
        · intro hv; simp at hv
        · intro hv; simp at hv
        · intro _; exact .refl
        · intro _; exact hp3
        · intro _; exact hp4
        · intro hv; simp at hv
        · intro _; exact hp6
        · intro _; exact hp7
      · intro e₀; fin_cases e₀
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb1 he₀)
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb3 he₀)
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb7 he₀)
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
    refine ⟨2, ?_, ?_⟩
    · rw [hcomp, Finset.card_image_of_injective _ hinj]
      exact ⟨2, by decide⟩
    · rw [hcomp]; exact hsub_bv _
  · -- Mask 2: `S = {0, 1, 2, 4, 6}`, cycle `0 -(0)-> 1 -(1)-> 2 -(5)-> 6 <-(9)- 4`
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hm
    rcases hm with ⟨hb0, hb1, hb2, hb3, hb4, hb5, _, _, hb8, _, hwl0, _, _, hwr1⟩
    have hcomp :
        compOf (flowSnark b) F (.block c i 0) =
        ({0, 1, 2, 4, 6} : Finset (Fin 8)).image (SnarkV.block c i) := by
      refine compOf_eq_local_fiveCycle c i ({0, 1, 2, 4, 6} : Finset (Fin 8)) 0 (by decide) ?_ ?_
        (fun _ => hwl0) (fun h => by simp at h)
        (fun h => by simp at h) (fun _ => hwr1)
      · have hp1 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 0) (.block c i 1) :=
          adj_bInt_fwd (e₀ := 0) hb0
        have hp2 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 0) (.block c i 2) :=
          hp1.trans (adj_bInt_fwd (e₀ := 1) hb1)
        have hp6 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 0) (.block c i 6) :=
          hp2.trans (adj_bInt_fwd (e₀ := 5) hb5)
        have hp4 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 0) (.block c i 4) :=
          adj_bInt_fwd (e₀ := 3) hb3
        intro v; fin_cases v
        · intro _; exact .refl
        · intro _; exact hp1
        · intro _; exact hp2
        · intro hv; simp at hv
        · intro _; exact hp4
        · intro hv; simp at hv
        · intro _; exact hp6
        · intro hv; simp at hv
      · intro e₀; fin_cases e₀
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb2 he₀)
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb4 he₀)
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb8 he₀)
        · intro _; simp [xSrc, xDst]
    refine ⟨0, ?_, ?_⟩
    · rw [hcomp, Finset.card_image_of_injective _ hinj]
      exact ⟨2, by decide⟩
    · rw [hcomp]; exact hsub_bv _
  · -- Mask 3: `S = {1, 2, 3, 5, 7}`, cycle `1 -(1)-> 2 -(2)-> 3 -(6)-> 7 <-(7)- 5`
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hm
    rcases hm with ⟨hb0, hb1, hb2, _, hb4, hb5, hb6, _, hb8, _, _, hwl1, hwr0, _⟩
    have hcomp :
        compOf (flowSnark b) F (.block c i 1) =
        ({1, 2, 3, 5, 7} : Finset (Fin 8)).image (SnarkV.block c i) := by
      refine compOf_eq_local_fiveCycle c i ({1, 2, 3, 5, 7} : Finset (Fin 8)) 1 (by decide) ?_ ?_
        (fun h => by simp at h) (fun _ => hwl1)
        (fun _ => hwr0) (fun h => by simp at h)
      · have hp2 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 1) (.block c i 2) :=
          adj_bInt_fwd (e₀ := 1) hb1
        have hp3 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 1) (.block c i 3) :=
          hp2.trans (adj_bInt_fwd (e₀ := 2) hb2)
        have hp7 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 1) (.block c i 7) :=
          hp3.trans (adj_bInt_fwd (e₀ := 6) hb6)
        have hp5 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 1) (.block c i 5) :=
          adj_bInt_fwd (e₀ := 4) hb4
        intro v; fin_cases v
        · intro hv; simp at hv
        · intro _; exact .refl
        · intro _; exact hp2
        · intro _; exact hp3
        · intro hv; simp at hv
        · intro _; exact hp5
        · intro hv; simp at hv
        · intro _; exact hp7
      · intro e₀; fin_cases e₀
        · intro he₀; exact False.elim (hb0 he₀)
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb5 he₀)
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb8 he₀)
        · intro _; simp [xSrc, xDst]
    refine ⟨1, ?_, ?_⟩
    · rw [hcomp, Finset.card_image_of_injective _ hinj]
      exact ⟨2, by decide⟩
    · rw [hcomp]; exact hsub_bv _
  · -- Mask 4: `S = {0, 1, 4, 5, 7}`, cycle `0 -(0)-> 1 -(4)-> 5 -(7)-> 7 -(8)-> 4`
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hm
    rcases hm with ⟨hb0, hb1, _, hb3, hb4, _, hb6, hb7, _, hb9, hwl0, _, hwr0, _⟩
    have hcomp :
        compOf (flowSnark b) F (.block c i 0) =
        ({0, 1, 4, 5, 7} : Finset (Fin 8)).image (SnarkV.block c i) := by
      refine compOf_eq_local_fiveCycle c i ({0, 1, 4, 5, 7} : Finset (Fin 8)) 0 (by decide) ?_ ?_
        (fun _ => hwl0) (fun h => by simp at h)
        (fun _ => hwr0) (fun h => by simp at h)
      · have hp1 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 0) (.block c i 1) :=
          adj_bInt_fwd (e₀ := 0) hb0
        have hp5 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 0) (.block c i 5) :=
          hp1.trans (adj_bInt_fwd (e₀ := 4) hb4)
        have hp7 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 0) (.block c i 7) :=
          hp5.trans (adj_bInt_fwd (e₀ := 7) hb7)
        have hp4 : Relation.ReflTransGen (AdjIn (flowSnark b) F) (.block c i 0) (.block c i 4) :=
          adj_bInt_fwd (e₀ := 3) hb3
        intro v; fin_cases v
        · intro _; exact .refl
        · intro _; exact hp1
        · intro hv; simp at hv
        · intro hv; simp at hv
        · intro _; exact hp4
        · intro _; exact hp5
        · intro hv; simp at hv
        · intro _; exact hp7
      · intro e₀; fin_cases e₀
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb1 he₀)
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb6 he₀)
        · intro _; simp [xSrc, xDst]
        · intro _; simp [xSrc, xDst]
        · intro he₀; exact False.elim (hb9 he₀)
    refine ⟨0, ?_, ?_⟩
    · rw [hcomp, Finset.card_image_of_injective _ hinj]
      exact ⟨2, by decide⟩
    · rw [hcomp]; exact hsub_bv _

/-- **Unbounded Oddness Lower Bound (`b ≤ oddness (flowSnark b)`)**:
every `2`-factor of `flowSnark b` (`b : ℕ`) contains at least `b` odd connected components. -/
theorem flowSnark_oddness_ge (b : ℕ) : b ≤ oddness (flowSnark b) := by
  refine le_oddness_of_forall_isTwoFactor (flowSnark_exists_isTwoFactor b) fun F hF => ?_
  rcases exists_chain_with_unit_wires hF with ⟨c, hwc⟩
  have hex : ∀ i : Fin b,
      ∃ v₀ : Fin 8,
        Odd (compOf (flowSnark b) F (.block c i v₀)).card ∧
        compOf (flowSnark b) F (.block c i v₀) ⊆ blockVerts b c i :=
    fun i => exists_odd_comp_in_block hF c i (hwc i.castSucc)
  let seed : Fin b → SnarkV b := fun i => .block c i (Classical.choose (hex i))
  have hodd : ∀ i : Fin b, Odd (compOf (flowSnark b) F (seed i)).card :=
    fun i => (Classical.choose_spec (hex i)).1
  have hinj : ∀ i₁ i₂ : Fin b,
      compOf (flowSnark b) F (seed i₁) = compOf (flowSnark b) F (seed i₂) → i₁ = i₂ := by
    intro i₁ i₂ heq
    have hm : seed i₁ ∈ compOf (flowSnark b) F (seed i₂) := by
      rw [← heq]; exact mem_compOf_self _ _ _
    have hbv : seed i₁ ∈ blockVerts b c i₂ :=
      (Classical.choose_spec (hex i₂)).2 hm
    rcases (mem_blockVerts_iff b c i₂ (seed i₁)).mp hbv with ⟨v', hv'⟩
    exact (SnarkV.block.inj hv').2.1
  have hle := card_le_oddComponentCount_of_inj (flowSnark b) F seed hodd hinj
  simpa [Fintype.card_fin] using hle

/-- **Exact Flow Resistance `r_f(flowSnark b) = 3` for `b ≥ 5`**:
for every `b ≥ 5`, combining `flowSnark_flowResistance_le_three`, `flowSnark_oddness_ge`, and
our low-flow-resistance collapse theorem `oddness_le_four_of_flowResistance_le_two`
(`r_f(G) ≤ 2 ⟹ ω(G) ≤ 4`) yields `flowResistance (flowSnark b) = 3`. -/
theorem flowSnark_flowResistance_eq_three {b : ℕ} (hb : 5 ≤ b) :
    flowResistance (flowSnark b) = 3 := by
  apply le_antisymm (flowSnark_flowResistance_le_three b)
  by_contra hlt3
  have hle4 : oddness (flowSnark b) ≤ 4 :=
    oddness_le_four_of_flowResistance_le_two (flowSnark_isLooplessCubic b) (by omega)
  have hgeb : b ≤ oddness (flowSnark b) := flowSnark_oddness_ge b
  omega

/-- **Flow-Resistance vs. Oddness Collapse Threshold (`r_f = 3` Allows Arbitrarily Large Oddness)**:
for every target bound `B : ℕ`, there exists an explicit finite loopless, bridgeless cubic graph
`G` admitting a nowhere-zero integer `5`-flow such that `flowResistance G = 3`,
`weakOddness G ≤ 4`, and `B ≤ oddness G`. Combined with `oddness_le_four_of_flowResistance_le_two`
(`r_f(G) ≤ 2 → ω(G) ≤ 4`), `r_f = 2 → 3` is the exact oddness collapse threshold (noting that
`r_f` and `ω` are incomparable in general across all snarks, since Mattiolo–Negrini–Pagani 2026
construct snarks with `ω = 2` and `r_f → ∞`). -/
theorem exists_bridgeless_cubic_flowResistance_three_oddness_ge (B : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V) (_ : DecidableEq E)
      (G : OrientedGraph V E),
      IsLooplessCubic G ∧
      IsBridgeless G ∧
      HasNowhereZeroIntFlow G 5 ∧
      flowResistance G = 3 ∧
      weakOddness G ≤ 4 ∧
      B ≤ oddness G := by
  let b := max B 5
  refine ⟨SnarkV b, SnarkE b, inferInstance, inferInstance, inferInstance, inferInstance,
    flowSnark b,
    flowSnark_isLooplessCubic b,
    flowSnark_isBridgeless b,
    flowSnark_hasNowhereZeroIntFlow_five b,
    flowSnark_flowResistance_eq_three (Nat.le_max_right B 5),
    flowSnark_weakOddness_le_four b,
    (Nat.le_max_left B 5).trans (flowSnark_oddness_ge b)⟩

end TruthMines.TutteFiveFlowConjecture
