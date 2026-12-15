import TruthMines.TutteFiveFlowConjecture.CubicPetersenRingSeparation

/-!
# Unbounded Oddness `m + 1 ≤ oddness (cubicPetersenRing m)` and `3`-Regular High-Resistance / High-Oddness `5`-Flows

Proves that every `2`-factor of the unsubdivided connected bridgeless `3`-regular cubic graph
`cubicPetersenRing m` traps an isolated `5`-cycle inside every Petersen block `{i} × Fin 10`
(`i : ZMod (m + 1)`), establishing:

1. `oddness_cubicPetersenRing_ge`:
   `m + 1 ≤ oddness (cubicPetersenRing m)` for every `m : ℕ`. In particular, for `m ≥ 4`,
   `cubicPetersenRing m` has *both* `flowResistance (cubicPetersenRing m) = m + 1 ≥ 5 > 2` and
   `oddness (cubicPetersenRing m) ≥ m + 1 ≥ 5 > 4`, placing it strictly outside *both* the
   `r_f(G) ≤ 2` collapse regime and the Mazzuoccolo–Steffen `ω(G) ≤ 4` regime without using any
   degree-`2` subdivisions.
2. `cubicPetersenRing_highResistance_highOddness_fiveFlow`:
   packages all properties of `cubicPetersenRing m` (`IsLooplessCubic`, `IsConnected`,
   `IsBridgeless`, `flowResistance = m + 1`, `m + 1 ≤ oddness`, universal failure of
   `unit_dominance` across *all* `4`-flows, universal failure of `oddZero_dominance` across *all*
   minimal `4`-flows, and direct certification of `HasNowhereZeroIntFlow (cubicPetersenRing m) 5`
   via `directional_oddZero_dominance`).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private def b2nRing (x : Bool) : ℕ := if x then 1 else 0

private lemma mem_incidentEdges_ring_iff (m : ℕ) (i : ZMod (m + 1)) (v : Fin 10)
    (j : ZMod (m + 1)) (e : Fin 15) :
    (j, e) ∈ incidentEdges (cubicPetersenRing m) (i, v) ↔
      (if v = 6 ∧ e = 7 then j = i - 1
       else j = i ∧ (petersenDst e = v ∨ petersenSrc e = v)) := by
  rw [incidentEdges, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, cubicPetersenRing]
  by_cases he7 : e = 7
  · subst he7
    simp only [↓reduceIte, Prod.mk.injEq]
    have hs7 : petersenSrc 7 = 9 := rfl
    have hd7 : petersenDst 7 = 6 := rfl
    rw [hs7, hd7]
    by_cases hv6 : v = 6
    · subst hv6
      have h96 : (9 : Fin 10) ≠ 6 := by decide
      simp only [and_self, ↓reduceIte, h96, and_false, or_false, and_true]
      constructor
      · intro hj; rw [← hj]; ring
      · intro hj; rw [hj]; ring
    · have h6v : ¬((6 : Fin 10) = v) := fun h => hv6 h.symm
      simp [hv6, h6v]
  · simp [he7, and_or_left]

private lemma card_triple_inter {α : Type} [DecidableEq α]
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (F : Finset α) :
    (({a, b, c} : Finset α) ∩ F).card =
      b2nRing (decide (a ∈ F)) + b2nRing (decide (b ∈ F)) + b2nRing (decide (c ∈ F)) := by
  have hf : ({a, b, c} : Finset α) ∩ F = ({a, b, c} : Finset α).filter (· ∈ F) := by
    ext x; simp
  rw [hf, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  by_cases ha : a ∈ F <;> by_cases hb : b ∈ F <;> by_cases hc : c ∈ F <;>
    simp [b2nRing, ha, hb, hc, hab, hac, hbc]

private lemma incidentEdges_ring_eq_triple (m : ℕ) (i : ZMod (m + 1)) :
    incidentEdges (cubicPetersenRing m) (i, 0) = {(i, 0), (i, 4), (i, 10)} ∧
    incidentEdges (cubicPetersenRing m) (i, 1) = {(i, 0), (i, 1), (i, 11)} ∧
    incidentEdges (cubicPetersenRing m) (i, 2) = {(i, 1), (i, 2), (i, 12)} ∧
    incidentEdges (cubicPetersenRing m) (i, 3) = {(i, 2), (i, 3), (i, 13)} ∧
    incidentEdges (cubicPetersenRing m) (i, 4) = {(i, 3), (i, 4), (i, 14)} ∧
    incidentEdges (cubicPetersenRing m) (i, 5) = {(i, 5), (i, 9), (i, 10)} ∧
    incidentEdges (cubicPetersenRing m) (i, 6) = {(i - 1, 7), (i, 8), (i, 11)} ∧
    incidentEdges (cubicPetersenRing m) (i, 7) = {(i, 5), (i, 6), (i, 12)} ∧
    incidentEdges (cubicPetersenRing m) (i, 8) = {(i, 8), (i, 9), (i, 13)} ∧
    incidentEdges (cubicPetersenRing m) (i, 9) = {(i, 6), (i, 7), (i, 14)} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    ext ⟨j, e⟩
    rw [mem_incidentEdges_ring_iff]
    fin_cases e <;> simp [petersenSrc, petersenDst, eq_comm]

/-- Canonical explicit `2`-factor on `cubicPetersenRing m` consisting of all outer `5`-cycle and
inner `5`-ring edges (`e.val < 10`). -/
def ringCanonicalTwoFactor (m : ℕ) : Finset (ZMod (m + 1) × Fin 15) :=
  Finset.univ.filter (fun p => p.2.1 < 10)

lemma isTwoFactor_ringCanonicalTwoFactor (m : ℕ) :
    IsTwoFactor (cubicPetersenRing m) (ringCanonicalTwoFactor m) := by
  rintro ⟨i, v⟩
  rcases incidentEdges_ring_eq_triple m i with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 := by
    revert v; decide
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h0, card_triple_inter _ _ _ (by simp) (by simp) (by simp)]; simp [ringCanonicalTwoFactor, b2nRing]
  · rw [h1, card_triple_inter _ _ _ (by simp) (by simp) (by simp)]; simp [ringCanonicalTwoFactor, b2nRing]
  · rw [h2, card_triple_inter _ _ _ (by simp) (by simp) (by simp)]; simp [ringCanonicalTwoFactor, b2nRing]
  · rw [h3, card_triple_inter _ _ _ (by simp) (by simp) (by simp)]; simp [ringCanonicalTwoFactor, b2nRing]
  · rw [h4, card_triple_inter _ _ _ (by simp) (by simp) (by simp)]; simp [ringCanonicalTwoFactor, b2nRing]
  · rw [h5, card_triple_inter _ _ _ (by simp) (by simp) (by simp)]; simp [ringCanonicalTwoFactor, b2nRing]
  · rw [h6, card_triple_inter _ _ _ (by simp) (by simp) (by simp)]; simp [ringCanonicalTwoFactor, b2nRing]
  · rw [h7, card_triple_inter _ _ _ (by simp) (by simp) (by simp)]; simp [ringCanonicalTwoFactor, b2nRing]
  · rw [h8, card_triple_inter _ _ _ (by simp) (by simp) (by simp)]; simp [ringCanonicalTwoFactor, b2nRing]
  · rw [h9, card_triple_inter _ _ _ (by simp) (by simp) (by simp)]; simp [ringCanonicalTwoFactor, b2nRing]

private lemma petersen_block_twoFactor_classify
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 bin : Bool)
    (hv0 : b2nRing b0 + b2nRing b4 + b2nRing b10 = 2)
    (hv1 : b2nRing b0 + b2nRing b1 + b2nRing b11 = 2)
    (hv2 : b2nRing b1 + b2nRing b2 + b2nRing b12 = 2)
    (hv3 : b2nRing b2 + b2nRing b3 + b2nRing b13 = 2)
    (hv4 : b2nRing b3 + b2nRing b4 + b2nRing b14 = 2)
    (hv5 : b2nRing b5 + b2nRing b9 + b2nRing b10 = 2)
    (hv6 : b2nRing bin + b2nRing b8 + b2nRing b11 = 2)
    (hv7 : b2nRing b5 + b2nRing b6 + b2nRing b12 = 2)
    (hv8 : b2nRing b8 + b2nRing b9 + b2nRing b13 = 2)
    (hv9 : b2nRing b6 + b2nRing b7 + b2nRing b14 = 2) :
    ((b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, bin) =
      (true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true)) ∨
    ((b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, bin) =
      (true, true, false, true, false, true, false, true, true, false, true, false, true, true, true, true)) ∨
    ((b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, bin) =
      (false, true, false, true, true, false, true, true, false, true, true, true, true, true, false, true)) ∨
    ((b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, bin) =
      (false, true, true, false, true, true, true, false, true, false, true, true, false, true, true, false)) ∨
    ((b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, bin) =
      (true, false, true, true, false, false, true, false, true, true, true, true, true, false, true, false)) ∨
    ((b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, bin) =
      (true, false, true, false, true, true, false, true, false, true, false, true, true, true, true, true)) := by
  cases b0 <;> cases b4 <;> cases b10 <;> simp [b2nRing] at hv0
  all_goals
    cases b1 <;> cases b11 <;> simp [b2nRing] at hv1
    all_goals
      cases b2 <;> cases b12 <;> simp [b2nRing] at hv2
      all_goals
        cases b3 <;> cases b13 <;> simp [b2nRing] at hv3
        all_goals
          cases b14 <;> simp [b2nRing] at hv4
          all_goals
            cases b5 <;> cases b9 <;> simp [b2nRing] at hv5
            all_goals
              cases b6 <;> simp [b2nRing] at hv7
              all_goals
                cases b8 <;> simp [b2nRing] at hv8
                all_goals
                  cases b7 <;> simp [b2nRing] at hv9
                  all_goals
                    cases bin <;> simp [b2nRing] at hv6
                    all_goals
                      simp

private lemma compOf_eq_local_petersen_fiveCycle {m : ℕ}
    {F : Finset (ZMod (m + 1) × Fin 15)} (i : ZMod (m + 1))
    (S : Finset (Fin 10)) (v₀ : Fin 10) (hv₀ : v₀ ∈ S)
    (hnot9 : (9 : Fin 10) ∉ S)
    (hbin : (6 : Fin 10) ∈ S → (i - 1, (7 : Fin 15)) ∉ F)
    (hconn : ∀ v ∈ S,
      Relation.ReflTransGen (AdjIn (cubicPetersenRing m) F) (i, v₀) (i, v))
    (hint_closed : ∀ e : Fin 15, e ≠ 7 → (i, e) ∈ F → (petersenSrc e ∈ S ↔ petersenDst e ∈ S)) :
    compOf (cubicPetersenRing m) F (i, v₀) = S.image (fun v => (i, v)) := by
  let C₀ := S.image (fun v => (i, v))
  have hmem_C₀ : ∀ w : ZMod (m + 1) × Fin 10, w ∈ C₀ ↔ w.1 = i ∧ w.2 ∈ S := by
    rintro ⟨j, v⟩
    simp only [C₀, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨v', hv', hj, hv⟩ => ⟨hj.symm, hv ▸ hv'⟩,
           fun ⟨hj, hv⟩ => ⟨v, hv, hj.symm, rfl⟩⟩
  have hedge_closed :
      ∀ p ∈ F, ((cubicPetersenRing m).src p ∈ C₀ ↔ (cubicPetersenRing m).dst p ∈ C₀) := by
    rintro ⟨j, e⟩ hpF
    rw [hmem_C₀, hmem_C₀]
    dsimp [cubicPetersenRing]
    by_cases he7 : e = 7
    · subst he7
      simp only [↓reduceIte]
      have hs9 : petersenSrc 7 = 9 := rfl
      rw [hs9]
      have hleft : ¬(j = i ∧ (9 : Fin 10) ∈ S) := fun h => hnot9 h.2
      have hright : ¬(j + 1 = i ∧ (6 : Fin 10) ∈ S) := by
        rintro ⟨hji, h6S⟩
        have hj_eq : j = i - 1 := by rw [← hji]; ring
        subst hj_eq
        exact hbin h6S hpF
      simp [hleft, hright]
    · simp only [he7, ↓reduceIte]
      by_cases hji : j = i
      · subst hji
        simp only [true_and]
        exact hint_closed e he7 hpF
      · simp [hji]
  ext w
  rw [mem_compOf_iff, hmem_C₀]
  constructor
  · intro hw
    have hv₀_C₀ : (i, v₀) ∈ C₀ := (hmem_C₀ (i, v₀)).mpr ⟨rfl, hv₀⟩
    have hind : ∀ {x y : ZMod (m + 1) × Fin 10},
        Relation.ReflTransGen (AdjIn (cubicPetersenRing m) F) x y → x ∈ C₀ → y ∈ C₀ := by
      intro x y hxy hx
      induction hxy with
      | refl => exact hx
      | @tail u z _ huz ih =>
        rcases huz with ⟨p, hpF, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact (hedge_closed p hpF).mp ih
        · exact (hedge_closed p hpF).mpr ih
    exact (hmem_C₀ w).mp (hind hw hv₀_C₀)
  · rintro ⟨hw1, hw2⟩
    rcases w with ⟨j, v⟩
    dsimp at hw1 hw2
    subst hw1
    exact hconn v hw2

private lemma adj_ring_fwd {m : ℕ} {F : Finset (ZMod (m + 1) × Fin 15)}
    (i : ZMod (m + 1)) {e : Fin 15} (he7 : e ≠ 7) (hmem : (i, e) ∈ F) :
    Relation.ReflTransGen (AdjIn (cubicPetersenRing m) F)
      (i, petersenSrc e) (i, petersenDst e) :=
  Relation.ReflTransGen.single ⟨(i, e), hmem, Or.inl ⟨rfl, by simp [cubicPetersenRing, he7]⟩⟩

private lemma adj_ring_bwd {m : ℕ} {F : Finset (ZMod (m + 1) × Fin 15)}
    (i : ZMod (m + 1)) {e : Fin 15} (he7 : e ≠ 7) (hmem : (i, e) ∈ F) :
    Relation.ReflTransGen (AdjIn (cubicPetersenRing m) F)
      (i, petersenDst e) (i, petersenSrc e) :=
  Relation.ReflTransGen.single ⟨(i, e), hmem, Or.inr ⟨rfl, by simp [cubicPetersenRing, he7]⟩⟩

private lemma exists_odd_comp_in_petersen_block {m : ℕ}
    {F : Finset (ZMod (m + 1) × Fin 15)}
    (hF : IsTwoFactor (cubicPetersenRing m) F) (i : ZMod (m + 1)) :
    ∃ v₀ : Fin 10,
      Odd (compOf (cubicPetersenRing m) F (i, v₀)).card ∧
      ∀ w ∈ compOf (cubicPetersenRing m) F (i, v₀), w.1 = i := by
  rcases incidentEdges_ring_eq_triple m i with ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩
  have d0 := hF (i, 0); rw [t0, card_triple_inter _ _ _ (by simp) (by simp) (by simp)] at d0
  have d1 := hF (i, 1); rw [t1, card_triple_inter _ _ _ (by simp) (by simp) (by simp)] at d1
  have d2 := hF (i, 2); rw [t2, card_triple_inter _ _ _ (by simp) (by simp) (by simp)] at d2
  have d3 := hF (i, 3); rw [t3, card_triple_inter _ _ _ (by simp) (by simp) (by simp)] at d3
  have d4 := hF (i, 4); rw [t4, card_triple_inter _ _ _ (by simp) (by simp) (by simp)] at d4
  have d5 := hF (i, 5); rw [t5, card_triple_inter _ _ _ (by simp) (by simp) (by simp)] at d5
  have d6 := hF (i, 6); rw [t6, card_triple_inter _ _ _ (by simp) (by simp) (by simp)] at d6
  have d7 := hF (i, 7); rw [t7, card_triple_inter _ _ _ (by simp) (by simp) (by simp)] at d7
  have d8 := hF (i, 8); rw [t8, card_triple_inter _ _ _ (by simp) (by simp) (by simp)] at d8
  have d9 := hF (i, 9); rw [t9, card_triple_inter _ _ _ (by simp) (by simp) (by simp)] at d9
  have hclass := petersen_block_twoFactor_classify
    (decide ((i, 0) ∈ F)) (decide ((i, 1) ∈ F)) (decide ((i, 2) ∈ F))
    (decide ((i, 3) ∈ F)) (decide ((i, 4) ∈ F)) (decide ((i, 5) ∈ F))
    (decide ((i, 6) ∈ F)) (decide ((i, 7) ∈ F)) (decide ((i, 8) ∈ F))
    (decide ((i, 9) ∈ F)) (decide ((i, 10) ∈ F)) (decide ((i, 11) ∈ F))
    (decide ((i, 12) ∈ F)) (decide ((i, 13) ∈ F)) (decide ((i, 14) ∈ F))
    (decide ((i - 1, 7) ∈ F))
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9
  have hinj : Function.Injective (fun v : Fin 10 => (i, v)) := fun _ _ h => (Prod.mk.inj h).2
  have hblk : ∀ (S : Finset (Fin 10)), ∀ w ∈ S.image (fun v => (i, v)), w.1 = i := by
    intro S w hw
    rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩
    rfl
  rcases hclass with hcase | hcase | hcase | hcase | hcase | hcase
  · -- Case 0: `S = {0, 1, 2, 3, 4}`, `v₀ = 0` (`0-1-2-3-4`)
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hcase
    rcases hcase with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, _, hb8, hb9, hb10, hb11, hb12, hb13, hb14, _⟩
    have hcomp : compOf (cubicPetersenRing m) F (i, 0) =
        ({0, 1, 2, 3, 4} : Finset (Fin 10)).image (fun v => (i, v)) := by
      refine compOf_eq_local_petersen_fiveCycle i {0, 1, 2, 3, 4} 0 (by decide) (by decide)
        (fun h => absurd h (by decide)) ?_ ?_
      · have p1 := adj_ring_fwd i (e := 0) (by decide) hb0
        have p2 := p1.trans (adj_ring_fwd i (e := 1) (by decide) hb1)
        have p3 := p2.trans (adj_ring_fwd i (e := 2) (by decide) hb2)
        have p4 := p3.trans (adj_ring_fwd i (e := 3) (by decide) hb3)
        intro v; fin_cases v <;> intro hv
        · exact .refl
        · exact p1
        · exact p2
        · exact p3
        · exact p4
        all_goals exact absurd hv (by decide)
      · intro e he7 heF; fin_cases e
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact False.elim (he7 rfl)
        · decide
        · decide
        · exact False.elim (hb10 heF)
        · exact False.elim (hb11 heF)
        · exact False.elim (hb12 heF)
        · exact False.elim (hb13 heF)
        · exact False.elim (hb14 heF)
    refine ⟨0, ?_, ?_⟩
    · rw [hcomp, Finset.card_image_of_injective _ hinj]; exact ⟨2, by decide⟩
    · rw [hcomp]; exact hblk _
  · -- Case 1: `S = {0, 1, 2, 5, 7}`, `v₀ = 0` (`0-1-2-7-5`)
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hcase
    rcases hcase with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, _, hb8, hb9, hb10, hb11, hb12, hb13, hb14, _⟩
    have hcomp : compOf (cubicPetersenRing m) F (i, 0) =
        ({0, 1, 2, 5, 7} : Finset (Fin 10)).image (fun v => (i, v)) := by
      refine compOf_eq_local_petersen_fiveCycle i {0, 1, 2, 5, 7} 0 (by decide) (by decide)
        (fun h => absurd h (by decide)) ?_ ?_
      · have p1 := adj_ring_fwd i (e := 0) (by decide) hb0
        have p2 := p1.trans (adj_ring_fwd i (e := 1) (by decide) hb1)
        have p5 := adj_ring_fwd i (e := 10) (by decide) hb10
        have p7 := p5.trans (adj_ring_fwd i (e := 5) (by decide) hb5)
        intro v; fin_cases v <;> intro hv
        · exact .refl
        · exact p1
        · exact p2
        · exact absurd hv (by decide)
        · exact absurd hv (by decide)
        · exact p5
        · exact absurd hv (by decide)
        · exact p7
        · exact absurd hv (by decide)
        · exact absurd hv (by decide)
      · intro e he7 heF; fin_cases e
        · decide
        · decide
        · exact False.elim (hb2 heF)
        · decide
        · exact False.elim (hb4 heF)
        · decide
        · exact False.elim (hb6 heF)
        · exact False.elim (he7 rfl)
        · decide
        · exact False.elim (hb9 heF)
        · decide
        · exact False.elim (hb11 heF)
        · decide
        · decide
        · decide
    refine ⟨0, ?_, ?_⟩
    · rw [hcomp, Finset.card_image_of_injective _ hinj]; exact ⟨2, by decide⟩
    · rw [hcomp]; exact hblk _
  · -- Case 2: `S = {0, 3, 4, 5, 8}`, `v₀ = 0` (`0 ←4- 4 ←3- 3 -13→ 8 -9→ 5`)
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hcase
    rcases hcase with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, _, hb8, hb9, hb10, hb11, hb12, hb13, hb14, _⟩
    have hcomp : compOf (cubicPetersenRing m) F (i, 0) =
        ({0, 3, 4, 5, 8} : Finset (Fin 10)).image (fun v => (i, v)) := by
      refine compOf_eq_local_petersen_fiveCycle i {0, 3, 4, 5, 8} 0 (by decide) (by decide)
        (fun h => absurd h (by decide)) ?_ ?_
      · have p4 := adj_ring_bwd i (e := 4) (by decide) hb4
        have p3 := p4.trans (adj_ring_bwd i (e := 3) (by decide) hb3)
        have p5 := adj_ring_fwd i (e := 10) (by decide) hb10
        have p8 := p5.trans (adj_ring_bwd i (e := 9) (by decide) hb9)
        intro v; fin_cases v <;> intro hv
        · exact .refl
        · exact absurd hv (by decide)
        · exact absurd hv (by decide)
        · exact p3
        · exact p4
        · exact p5
        · exact absurd hv (by decide)
        · exact absurd hv (by decide)
        · exact p8
        · exact absurd hv (by decide)
      · intro e he7 heF; fin_cases e
        · exact False.elim (hb0 heF)
        · decide
        · exact False.elim (hb2 heF)
        · decide
        · decide
        · exact False.elim (hb5 heF)
        · decide
        · exact False.elim (he7 rfl)
        · exact False.elim (hb8 heF)
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact False.elim (hb14 heF)
    refine ⟨0, ?_, ?_⟩
    · rw [hcomp, Finset.card_image_of_injective _ hinj]; exact ⟨2, by decide⟩
    · rw [hcomp]; exact hblk _
  · -- Case 3: `S = {1, 2, 3, 6, 8}`, `v₀ = 1` (`bin = false`!)
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hcase
    rcases hcase with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, _, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hbin⟩
    have hcomp : compOf (cubicPetersenRing m) F (i, 1) =
        ({1, 2, 3, 6, 8} : Finset (Fin 10)).image (fun v => (i, v)) := by
      refine compOf_eq_local_petersen_fiveCycle i {1, 2, 3, 6, 8} 1 (by decide) (by decide)
        (fun _ => hbin) ?_ ?_
      · have p2 := adj_ring_fwd i (e := 1) (by decide) hb1
        have p3 := p2.trans (adj_ring_fwd i (e := 2) (by decide) hb2)
        have p6 := adj_ring_fwd i (e := 11) (by decide) hb11
        have p8 := p6.trans (adj_ring_fwd i (e := 8) (by decide) hb8)
        intro v; fin_cases v <;> intro hv
        · exact absurd hv (by decide)
        · exact .refl
        · exact p2
        · exact p3
        · exact absurd hv (by decide)
        · exact absurd hv (by decide)
        · exact p6
        · exact absurd hv (by decide)
        · exact p8
        · exact absurd hv (by decide)
      · intro e he7 heF; fin_cases e
        · exact False.elim (hb0 heF)
        · decide
        · decide
        · exact False.elim (hb3 heF)
        · decide
        · decide
        · decide
        · exact False.elim (he7 rfl)
        · decide
        · exact False.elim (hb9 heF)
        · decide
        · decide
        · exact False.elim (hb12 heF)
        · decide
        · decide
    refine ⟨1, ?_, ?_⟩
    · rw [hcomp, Finset.card_image_of_injective _ hinj]; exact ⟨2, by decide⟩
    · rw [hcomp]; exact hblk _
  · -- Case 4: `S = {0, 1, 5, 6, 8}`, `v₀ = 0` (`bin = false`!)
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hcase
    rcases hcase with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, _, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hbin⟩
    have hcomp : compOf (cubicPetersenRing m) F (i, 0) =
        ({0, 1, 5, 6, 8} : Finset (Fin 10)).image (fun v => (i, v)) := by
      refine compOf_eq_local_petersen_fiveCycle i {0, 1, 5, 6, 8} 0 (by decide) (by decide)
        (fun _ => hbin) ?_ ?_
      · have p1 := adj_ring_fwd i (e := 0) (by decide) hb0
        have p6 := p1.trans (adj_ring_fwd i (e := 11) (by decide) hb11)
        have p5 := adj_ring_fwd i (e := 10) (by decide) hb10
        have p8 := p6.trans (adj_ring_fwd i (e := 8) (by decide) hb8)
        intro v; fin_cases v <;> intro hv
        · exact .refl
        · exact p1
        · exact absurd hv (by decide)
        · exact absurd hv (by decide)
        · exact absurd hv (by decide)
        · exact p5
        · exact p6
        · exact absurd hv (by decide)
        · exact p8
        · exact absurd hv (by decide)
      · intro e he7 heF; fin_cases e
        · decide
        · exact False.elim (hb1 heF)
        · decide
        · decide
        · exact False.elim (hb4 heF)
        · exact False.elim (hb5 heF)
        · decide
        · exact False.elim (he7 rfl)
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact False.elim (hb13 heF)
        · decide
    refine ⟨0, ?_, ?_⟩
    · rw [hcomp, Finset.card_image_of_injective _ hinj]; exact ⟨2, by decide⟩
    · rw [hcomp]; exact hblk _
  · -- Case 5: `S = {2, 3, 5, 7, 8}`, `v₀ = 2` (`2-3-8-5-7`)
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hcase
    rcases hcase with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, _, hb8, hb9, hb10, hb11, hb12, hb13, hb14, _⟩
    have hcomp : compOf (cubicPetersenRing m) F (i, 2) =
        ({2, 3, 5, 7, 8} : Finset (Fin 10)).image (fun v => (i, v)) := by
      refine compOf_eq_local_petersen_fiveCycle i {2, 3, 5, 7, 8} 2 (by decide) (by decide)
        (fun h => absurd h (by decide)) ?_ ?_
      · have p3 := adj_ring_fwd i (e := 2) (by decide) hb2
        have p8 := p3.trans (adj_ring_fwd i (e := 13) (by decide) hb13)
        have p5 := p8.trans (adj_ring_fwd i (e := 9) (by decide) hb9)
        have p7 := adj_ring_fwd i (e := 12) (by decide) hb12
        intro v; fin_cases v <;> intro hv
        · exact absurd hv (by decide)
        · exact absurd hv (by decide)
        · exact .refl
        · exact p3
        · exact absurd hv (by decide)
        · exact p5
        · exact absurd hv (by decide)
        · exact p7
        · exact p8
        · exact absurd hv (by decide)
      · intro e he7 heF; fin_cases e
        · decide
        · exact False.elim (hb1 heF)
        · decide
        · exact False.elim (hb3 heF)
        · decide
        · decide
        · exact False.elim (hb6 heF)
        · exact False.elim (he7 rfl)
        · exact False.elim (hb8 heF)
        · decide
        · exact False.elim (hb10 heF)
        · decide
        · decide
        · decide
        · decide
    refine ⟨2, ?_, ?_⟩
    · rw [hcomp, Finset.card_image_of_injective _ hinj]; exact ⟨2, by decide⟩
    · rw [hcomp]; exact hblk _

/-- **Unbounded Oddness Lower Bound (`m + 1 ≤ oddness (cubicPetersenRing m)`)**:
for every `m : ℕ`, every `2`-factor of the unsubdivided connected bridgeless `3`-regular cubic
graph `cubicPetersenRing m` contains at least `m + 1` pairwise disjoint odd (`5`-vertex) cycles. -/
theorem oddness_cubicPetersenRing_ge (m : ℕ) :
    m + 1 ≤ oddness (cubicPetersenRing m) := by
  refine le_oddness_of_forall_isTwoFactor ⟨ringCanonicalTwoFactor m, isTwoFactor_ringCanonicalTwoFactor m⟩
    fun F hF => ?_
  have hex : ∀ i : ZMod (m + 1),
      ∃ v₀ : Fin 10,
        Odd (compOf (cubicPetersenRing m) F (i, v₀)).card ∧
        ∀ w ∈ compOf (cubicPetersenRing m) F (i, v₀), w.1 = i :=
    fun i => exists_odd_comp_in_petersen_block hF i
  let seed : ZMod (m + 1) → ZMod (m + 1) × Fin 10 :=
    fun i => (i, Classical.choose (hex i))
  have hodd : ∀ i : ZMod (m + 1), Odd (compOf (cubicPetersenRing m) F (seed i)).card :=
    fun i => (Classical.choose_spec (hex i)).1
  have hinj : ∀ i₁ i₂ : ZMod (m + 1),
      compOf (cubicPetersenRing m) F (seed i₁) = compOf (cubicPetersenRing m) F (seed i₂) → i₁ = i₂ := by
    intro i₁ i₂ heq
    have hm : seed i₁ ∈ compOf (cubicPetersenRing m) F (seed i₂) := by
      rw [← heq]; exact mem_compOf_self _ _ _
    exact (Classical.choose_spec (hex i₂)).2 (seed i₁) hm
  have hle := card_le_oddComponentCount_of_inj (cubicPetersenRing m) F seed hodd hinj
  simpa [ZMod.card] using hle

/-- **Unsubdivided `3`-Regular Cubic High-Resistance & High-Oddness Separation Theorem**:
for every `m : ℕ`, `cubicPetersenRing m` is a connected, bridgeless, loopless `3`-regular cubic
graph with `flowResistance = m + 1` and `oddness ≥ m + 1` (so for `m ≥ 4`, *both* `r_f ≥ 5 > 2`
and `ω ≥ 5 > 4` lie strictly beyond the `r_f ≤ 2` and Mazzuoccolo–Steffen `ω ≤ 4` theorems) on
which `unit_dominance` fails for *every* `4`-flow, `oddZero_dominance` fails for *every* minimal
`4`-flow, and `directional_oddZero_dominance` directly certifies a nowhere-zero `5`-flow. -/
theorem cubicPetersenRing_highResistance_highOddness_fiveFlow (m : ℕ) :
    let G := cubicPetersenRing m
    IsLooplessCubic G ∧
    (∀ u w : ZMod (m + 1) × Fin 10, w ∈ compOf G Finset.univ u) ∧
    IsBridgeless G ∧
    flowResistance G = m + 1 ∧
    m + 1 ≤ oddness G ∧
    (∀ f : ZMod (m + 1) × Fin 15 → ℤ,
      IsIntFourFlow G f →
      ¬ ∀ S : Finset (ZMod (m + 1) × Fin 10),
          (cutEdges G S ∩ zeroEdges f).card ≤ (cutAbsFiber (cutEdges G S) f 1).card) ∧
    (∀ f : ZMod (m + 1) × Fin 15 → ℤ,
      IsIntFourFlow G f →
      (zeroEdges f).card = m + 1 →
      ¬ ∀ S : Finset (ZMod (m + 1) × Fin 10),
          3 * min (cutEdges G S ∩ zeroEdges f).card
            (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card) ≤
          (cutEdges G S ∩ zeroEdges f).card + 2 * (cutAbsFiber (cutEdges G S) f 1).card) ∧
    HasNowhereZeroIntFlow G 5 :=
  ⟨isLooplessCubic_cubicPetersenRing m,
   isConnected_cubicPetersenRing m,
   isBridgeless_cubicPetersenRing m,
   flowResistance_cubicPetersenRing_eq m,
   oddness_cubicPetersenRing_ge m,
   cubicPetersenRing_no_fourFlow_satisfies_unit_dominance m,
   cubicPetersenRing_no_minimalFourFlow_satisfies_oddZero_dominance m,
   hasNowhereZeroIntFlow_five_cubicPetersenRing m⟩

end TruthMines.TutteFiveFlowConjecture
