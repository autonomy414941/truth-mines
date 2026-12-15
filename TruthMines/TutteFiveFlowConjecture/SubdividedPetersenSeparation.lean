import Mathlib.Algebra.BigOperators.Fin
import TruthMines.TutteFiveFlowConjecture.SignedTwoDoubleAugmentation
import TruthMines.TutteFiveFlowConjecture.SubdividedPetersenGraph

/-!
# High-Resistance Subdivided Petersen Separation (`r_f = k + 1 ≥ 3`)

Completes the separation on `subdivGraph petersenGraph k` (`flowResistance = k + 1`):
while `unit_dominance` and `cut_bound` fail for *every* integer `4`-flow when `k ≥ 1`
(`SubdividedPetersenGraph.lean`) and `oddZero_dominance` fails on the minimal `4`-flow
`subdivLift k petersenOneZeroFlow` (`|Z(f)| = k + 1`) for *every* `k : ℕ`, the conservation-enhanced
criterion `hasNowhereZeroIntFlow_five_of_intFourFlow_directional_oddZero_dominance` succeeds on
`subdivLift k petersenOneZeroFlow` for **every** `k : ℕ`, yielding an unconditional nowhere-zero
integer `5`-flow directly from a minimal `4`-flow at arbitrarily large flow resistance.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Exact `oddZeroVerts`, Failure of `oddZero_dominance`, and Conservation-Enhanced Success -/

lemma isIntFourFlow_subdivPetersenOneZero (k : ℕ) :
    IsIntFourFlow (subdivGraph petersenGraph k) (subdivLift k petersenOneZeroFlow) :=
  ⟨isCirculation_subdivLift k isIntFourFlow_petersenOneZeroFlow.1,
   fun p => isIntFourFlow_petersenOneZeroFlow.2 p.1⟩

private lemma petersenOneZeroFlow_eq_zero_iff (e : Fin 15) :
    petersenOneZeroFlow e = 0 ↔ e = 10 := by
  revert e; decide

private lemma abs_petersenOneZeroFlow_eq_three_iff (e : Fin 15) :
    |petersenOneZeroFlow e| = 3 ↔ e = 2 := by
  revert e; decide

/-- The odd-degree vertices of `zeroEdges (subdivLift k petersenOneZeroFlow)` in
`subdivGraph petersenGraph k` are the two original endpoints `{Sum.inl 0, Sum.inl 5}` for every
`k : ℕ`. -/
lemma oddZeroVerts_subdivPetersenOneZero_eq (k : ℕ) :
    oddZeroVerts (subdivGraph petersenGraph k) (subdivLift k petersenOneZeroFlow) =
      ({Sum.inl 0, Sum.inl 5} : Finset (Fin 10 ⊕ (Fin 15 × Fin k))) := by
  ext w
  rw [oddZeroVerts, oddSubgraphVerts, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  cases w with
  | inr ej =>
    rcases ej with ⟨e, j⟩
    simp only [reduceCtorEq, or_self, iff_false]
    have hinc : incidentEdges (subdivGraph petersenGraph k) (Sum.inr (e, j)) =
        {(e, ⟨j.1, Nat.lt_succ_of_lt j.2⟩), (e, ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)} := by
      ext p
      rw [incidentEdges, Finset.mem_filter]
      have hd := Finset.ext_iff.mp (filter_dst_subdiv_inr petersenGraph k e j) p
      have hs := Finset.ext_iff.mp (filter_src_subdiv_inr petersenGraph k e j) p
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] using or_congr hd hs
    by_cases he10 : e = 10
    · subst he10
      have hinter : incidentEdges (subdivGraph petersenGraph k) (Sum.inr (10, j)) ∩
          zeroEdges (subdivLift k petersenOneZeroFlow) =
          {(10, ⟨j.1, Nat.lt_succ_of_lt j.2⟩), (10, ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)} := by
        rw [hinc]
        ext p
        rw [Finset.mem_inter, zeroEdges, Finset.mem_filter]
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and,
          subdivLift, and_iff_left_iff_imp]
        rintro (rfl | rfl) <;> rfl
      have hne : ((10 : Fin 15), (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (k + 1))) ≠
          (10, ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) := by
        intro h; have := congrArg (fun q : Fin 15 × Fin (k + 1) => q.2.1) h; dsimp at this; omega
      rw [hinter, Finset.card_pair hne]
      rintro ⟨m, hm⟩; omega
    · have hinter : incidentEdges (subdivGraph petersenGraph k) (Sum.inr (e, j)) ∩
          zeroEdges (subdivLift k petersenOneZeroFlow) = ∅ := by
        rw [hinc, Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rcases Finset.mem_inter.mp hp with ⟨hmem, hz⟩
        have hz0 : petersenOneZeroFlow p.1 = 0 := (Finset.mem_filter.mp hz).2
        have hp10 : p.1 = 10 := (petersenOneZeroFlow_eq_zero_iff p.1).mp hz0
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact he10 hp10
        · rw [Finset.mem_singleton.mp hmem'] at hp10; exact he10 hp10
      rw [hinter, Finset.card_empty]
      rintro ⟨m, hm⟩; omega
  | inl v =>
    simp only [Sum.inl.injEq]
    have hinc_inter : incidentEdges (subdivGraph petersenGraph k) (Sum.inl v) ∩
        zeroEdges (subdivLift k petersenOneZeroFlow) =
        if v = 0 then {(10, ⟨0, Nat.zero_lt_succ k⟩)}
        else if v = 5 then {(10, ⟨k, Nat.lt_succ_self k⟩)}
        else ∅ := by
      ext ⟨e, i⟩
      rw [Finset.mem_inter, incidentEdges, Finset.mem_filter, zeroEdges, Finset.mem_filter]
      have hd := Finset.ext_iff.mp (filter_dst_subdiv_inl petersenGraph k v) (e, i)
      have hs := Finset.ext_iff.mp (filter_src_subdiv_inl petersenGraph k v) (e, i)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq] at hd hs ⊢
      rw [hd, hs]
      dsimp [subdivLift]
      rw [petersenOneZeroFlow_eq_zero_iff]
      have hdst10 : petersenGraph.dst 10 = 5 := rfl
      have hsrc10 : petersenGraph.src 10 = 0 := rfl
      by_cases hv0 : v = 0
      · subst hv0
        simp only [↓reduceIte, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨e', hd', rfl, hi⟩ | ⟨e', hs', rfl, hi⟩, he10⟩
          · subst he10; rw [hdst10] at hd'; exact absurd hd' (by decide)
          · exact ⟨he10, hi.symm⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨Or.inr ⟨10, hsrc10, rfl, rfl⟩, rfl⟩
      · by_cases hv5 : v = 5
        · subst hv5
          simp only [hv0, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨e', hd', rfl, hi⟩ | ⟨e', hs', rfl, hi⟩, he10⟩
            · exact ⟨he10, hi.symm⟩
            · subst he10; rw [hsrc10] at hs'; exact absurd hs' (by decide)
          · rintro ⟨rfl, rfl⟩
            exact ⟨Or.inl ⟨10, hdst10, rfl, rfl⟩, rfl⟩
        · simp only [hv0, hv5, ↓reduceIte, Finset.notMem_empty, iff_false]
          rintro ⟨⟨e', hd', rfl, _⟩ | ⟨e', hs', rfl, _⟩, he10⟩
          · subst he10; exact hv5 hd'.symm
          · subst he10; exact hv0 hs'.symm
    rw [hinc_inter]
    by_cases hv0 : v = 0
    · subst hv0; simp
    · by_cases hv5 : v = 5
      · subst hv5; simp [hv0]
      · simp only [hv0, hv5, ↓reduceIte, Finset.card_empty, or_self, iff_false]
        rintro ⟨m, hm⟩; omega

/-- Wave 8's `oddZero_dominance` condition fails on the minimal `4`-flow
`subdivLift k petersenOneZeroFlow` (`|Z(f)| = k + 1 = flowResistance`) for **every** `k : ℕ`
(at `S = {Sum.inl 0}`, where `mZ(S) = 1`, `z(S) = 1`, `c₁(S) = 0`, `c₂(S) = 2`). -/
theorem subdivPetersen_minimalFourFlow_not_oddZero_dominance (k : ℕ) :
    let G_k := subdivGraph petersenGraph k
    let f := subdivLift k petersenOneZeroFlow
    ¬ ∀ S : Finset (Fin 10 ⊕ (Fin 15 × Fin k)),
        3 * min (cutEdges G_k S ∩ zeroEdges f).card
              (min (S ∩ oddZeroVerts G_k f).card ((Finset.univ \ S) ∩ oddZeroVerts G_k f).card) ≤
          (cutEdges G_k S ∩ zeroEdges f).card + 2 * (cutAbsFiber (cutEdges G_k S) f 1).card := by
  dsimp only
  intro hall
  let G_k := subdivGraph petersenGraph k
  let f := subdivLift k petersenOneZeroFlow
  let S : Finset (Fin 10 ⊕ (Fin 15 × Fin k)) := {Sum.inl 0}
  have hS := hall S
  have hcut : cutEdges G_k S =
      {(0, ⟨0, Nat.zero_lt_succ k⟩), (4, ⟨k, Nat.lt_succ_self k⟩),
       (10, ⟨0, Nat.zero_lt_succ k⟩)} := by
    ext p
    rw [mem_cutEdges_iff]
    dsimp [CrossesCut, S]
    simp only [Finset.mem_singleton, Finset.mem_insert]
    have hd := Finset.ext_iff.mp (filter_dst_subdiv_inl petersenGraph k 0) p
    have hs := Finset.ext_iff.mp (filter_src_subdiv_inl petersenGraph k 0) p
    have hd0 : Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = 0) = {4} := by decide
    have hs0 : Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = 0) = {0, 10} := by decide
    rw [hd0] at hd; rw [hs0] at hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton] at hd hs
    have hloop_k := isLoopless_subdivGraph isLoopless_petersenGraph k p
    constructor
    · rintro (⟨hsp, _⟩ | ⟨_, hdp⟩)
      · rcases hs.mp hsp with ⟨a, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
      · rcases hd.mp hdp with ⟨a, rfl, rfl⟩
        exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | rfl)
      · have hsp : G_k.src (0, ⟨0, Nat.zero_lt_succ k⟩) = Sum.inl 0 :=
          hs.mpr ⟨0, Or.inl rfl, rfl⟩
        exact Or.inl ⟨hsp, fun hdp => hloop_k (hsp.trans hdp.symm)⟩
      · have hdp : G_k.dst (4, ⟨k, Nat.lt_succ_self k⟩) = Sum.inl 0 :=
          hd.mpr ⟨4, rfl, rfl⟩
        exact Or.inr ⟨fun hsp => hloop_k (hsp.trans hdp.symm), hdp⟩
      · have hsp : G_k.src (10, ⟨0, Nat.zero_lt_succ k⟩) = Sum.inl 0 :=
          hs.mpr ⟨10, Or.inr rfl, rfl⟩
        exact Or.inl ⟨hsp, fun hdp => hloop_k (hsp.trans hdp.symm)⟩
  have hz : cutEdges G_k S ∩ zeroEdges f = {(10, ⟨0, Nat.zero_lt_succ k⟩)} := by
    rw [hcut]
    ext p
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, zeroEdges,
      Finset.mem_filter, Finset.mem_univ, true_and, f, subdivLift, petersenOneZeroFlow_eq_zero_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, h10⟩
      · dsimp at h10; exact absurd h10 (by decide)
      · dsimp at h10; exact absurd h10 (by decide)
      · rfl
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl), rfl⟩
  have hc1 : cutAbsFiber (cutEdges G_k S) f 1 = ∅ := by
    rw [hcut, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, habs⟩
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · dsimp [f, subdivLift, petersenOneZeroFlow] at habs; norm_num at habs
    · rcases Finset.mem_insert.mp hmem' with rfl | hmem''
      · dsimp [f, subdivLift, petersenOneZeroFlow] at habs; norm_num at habs
      · rw [Finset.mem_singleton.mp hmem''] at habs
        dsimp [f, subdivLift, petersenOneZeroFlow] at habs; norm_num at habs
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
    · rintro ⟨hne0, rfl | rfl⟩
      · exact False.elim (hne0 rfl)
      · rfl
    · rintro rfl
      refine ⟨?_, Or.inr rfl⟩
      intro h; exact absurd (Sum.inl.inj h) (by decide)
  change 3 * min (cutEdges G_k S ∩ zeroEdges f).card
      (min (S ∩ oddZeroVerts G_k f).card ((Finset.univ \ S) ∩ oddZeroVerts G_k f).card) ≤
    (cutEdges G_k S ∩ zeroEdges f).card + 2 * (cutAbsFiber (cutEdges G_k S) f 1).card at hS
  rw [hz, hc1, hS_odd, hSc_odd, Finset.card_singleton, Finset.card_singleton,
    Finset.card_singleton, Finset.card_empty] at hS
  omega

/-! ### Conservation-Enhanced `directional_oddZero_dominance` Holds for Every `k : ℕ` -/

private def xCut (x y : Bool) : ℕ := if x != y then 1 else 0

private lemma xCut_decide_eq {V : Type} [DecidableEq V] (S₀ : Finset V) (u v : V) :
    (if (u ∈ S₀ ∧ v ∉ S₀) ∨ (u ∉ S₀ ∧ v ∈ S₀) then 1 else 0) =
      xCut (decide (u ∈ S₀)) (decide (v ∈ S₀)) := by
  by_cases hu : u ∈ S₀ <;> by_cases hv : v ∈ S₀ <;> simp [xCut, hu, hv]

private lemma petersen_bool_cut_margin :
    ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool),
      b0 ≠ b5 →
      6 + 3 * xCut b2 b3 ≤
        2 + 3 * (xCut b1 b2 + xCut b3 b4 + xCut b5 b7 + xCut b7 b9 +
                 xCut b6 b8 + xCut b8 b5 + xCut b1 b6 + xCut b4 b9) +
            2 * (xCut b0 b1 + xCut b4 b0 + xCut b9 b6 + xCut b2 b7 + xCut b3 b8) := by
  decide

private lemma sum_fin15_nat (g : Fin 15 → ℕ) :
    (∑ e : Fin 15, g e) =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 +
      g 10 + g 11 + g 12 + g 13 + g 14 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 +
    (g 9 + (g 10 + (g 11 + (g 12 + (g 13 + (g 14 + 0)))))))))))))) = _
  omega

private lemma petersenOneZeroFlow_cut_margin (S₀ : Finset (Fin 10))
    (hcr10 : CrossesCut petersenGraph S₀ 10) :
    6 + 3 * (cutAbsFiber (cutEdges petersenGraph S₀) petersenOneZeroFlow 3).card ≤
      2 + 3 * (cutAbsFiber (cutEdges petersenGraph S₀) petersenOneZeroFlow 1).card +
          2 * (cutAbsFiber (cutEdges petersenGraph S₀) petersenOneZeroFlow 2).card := by
  let b (v : Fin 10) : Bool := decide (v ∈ S₀)
  have hfib_eq : ∀ m : ℤ,
      (cutAbsFiber (cutEdges petersenGraph S₀) petersenOneZeroFlow m).card =
        ∑ e : Fin 15,
          if |petersenOneZeroFlow e| = m then
            xCut (b (petersenGraph.src e)) (b (petersenGraph.dst e))
          else 0 := by
    intro m
    let F := cutAbsFiber (cutEdges petersenGraph S₀) petersenOneZeroFlow m
    have h1 : F.card = ∑ e : Fin 15, if e ∈ F then 1 else 0 := by
      have hf : Finset.univ.filter (fun e : Fin 15 => e ∈ F) = F := by ext e; simp
      exact (congrArg Finset.card hf).symm.trans (Finset.card_filter _ _)
    rw [h1]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hm : |petersenOneZeroFlow e| = m
    · have hmem : e ∈ F ↔
          (petersenGraph.src e ∈ S₀ ∧ petersenGraph.dst e ∉ S₀) ∨
          (petersenGraph.src e ∉ S₀ ∧ petersenGraph.dst e ∈ S₀) := by
        simp [F, cutAbsFiber, mem_cutEdges_iff, CrossesCut, hm]
      simp only [hm, ↓reduceIte, b, ← xCut_decide_eq]
      by_cases hc : e ∈ F
      · have hc' := hmem.mp hc; simp [hc, hc']
      · have hc' : ¬ ((petersenGraph.src e ∈ S₀ ∧ petersenGraph.dst e ∉ S₀) ∨
            (petersenGraph.src e ∉ S₀ ∧ petersenGraph.dst e ∈ S₀)) := fun h => hc (hmem.mpr h)
        simp [hc, hc']
    · have hnot : e ∉ F := fun h => hm (Finset.mem_filter.mp h).2
      simp [hm, hnot]
  have hsep : b 0 ≠ b 5 := by
    dsimp [b, CrossesCut, petersenGraph, petersenSrc, petersenDst] at hcr10 ⊢
    by_cases h0 : (0 : Fin 10) ∈ S₀ <;> by_cases h5 : (5 : Fin 10) ∈ S₀ <;> simp_all
  have hbm := petersen_bool_cut_margin
    (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) hsep
  rw [hfib_eq 1, hfib_eq 2, hfib_eq 3, sum_fin15_nat, sum_fin15_nat, sum_fin15_nat]
  have hs0 : petersenGraph.src 0 = 0 ∧ petersenGraph.dst 0 = 1 := ⟨rfl, rfl⟩
  have hs1 : petersenGraph.src 1 = 1 ∧ petersenGraph.dst 1 = 2 := ⟨rfl, rfl⟩
  have hs2 : petersenGraph.src 2 = 2 ∧ petersenGraph.dst 2 = 3 := ⟨rfl, rfl⟩
  have hs3 : petersenGraph.src 3 = 3 ∧ petersenGraph.dst 3 = 4 := ⟨rfl, rfl⟩
  have hs4 : petersenGraph.src 4 = 4 ∧ petersenGraph.dst 4 = 0 := ⟨rfl, rfl⟩
  have hs5 : petersenGraph.src 5 = 5 ∧ petersenGraph.dst 5 = 7 := ⟨rfl, rfl⟩
  have hs6 : petersenGraph.src 6 = 7 ∧ petersenGraph.dst 6 = 9 := ⟨rfl, rfl⟩
  have hs7 : petersenGraph.src 7 = 9 ∧ petersenGraph.dst 7 = 6 := ⟨rfl, rfl⟩
  have hs8 : petersenGraph.src 8 = 6 ∧ petersenGraph.dst 8 = 8 := ⟨rfl, rfl⟩
  have hs9 : petersenGraph.src 9 = 8 ∧ petersenGraph.dst 9 = 5 := ⟨rfl, rfl⟩
  have hs10 : petersenGraph.src 10 = 0 ∧ petersenGraph.dst 10 = 5 := ⟨rfl, rfl⟩
  have hs11 : petersenGraph.src 11 = 1 ∧ petersenGraph.dst 11 = 6 := ⟨rfl, rfl⟩
  have hs12 : petersenGraph.src 12 = 2 ∧ petersenGraph.dst 12 = 7 := ⟨rfl, rfl⟩
  have hs13 : petersenGraph.src 13 = 3 ∧ petersenGraph.dst 13 = 8 := ⟨rfl, rfl⟩
  have hs14 : petersenGraph.src 14 = 4 ∧ petersenGraph.dst 14 = 9 := ⟨rfl, rfl⟩
  rw [hs0.1, hs0.2, hs1.1, hs1.2, hs2.1, hs2.2, hs3.1, hs3.2, hs4.1, hs4.2,
    hs5.1, hs5.2, hs6.1, hs6.2, hs7.1, hs7.2, hs8.1, hs8.2, hs9.1, hs9.2,
    hs10.1, hs10.2, hs11.1, hs11.2, hs12.1, hs12.2, hs13.1, hs13.2, hs14.1, hs14.2]
  dsimp [petersenOneZeroFlow]
  norm_num
  omega

/-- **Conservation-Enhanced Dominance Holds on `subdivLift k petersenOneZeroFlow` for All `k : ℕ`**:
every vertex cut `S` of `subdivGraph petersenGraph k` satisfies the per-cut disjunctive hypothesis
of `hasNowhereZeroIntFlow_five_of_intFourFlow_directional_oddZero_dominance`. -/
theorem subdivPetersen_minimalFourFlow_satisfies_directional_oddZero_dominance
    (k : ℕ) (S : Finset (Fin 10 ⊕ (Fin 15 × Fin k))) :
    let G_k := subdivGraph petersenGraph k
    let f := subdivLift k petersenOneZeroFlow
    let D₀ := flipOrientation G_k (fourFlowFlip f (fun _ => false))
    let z := (cutEdges G_k S ∩ zeroEdges f).card
    let mZ := min z (min (S ∩ oddZeroVerts G_k f).card ((Finset.univ \ S) ∩ oddZeroVerts G_k f).card)
    let c₁ := (cutAbsFiber (cutEdges G_k S) f 1).card
    let c₂ := (cutAbsFiber (cutEdges G_k S) f 2).card
    let a₃ := (cutAbsFiber (outCutEdges D₀ S) f 3).card
    let b₃ := (cutAbsFiber (inCutEdges D₀ S) f 3).card
    3 * mZ ≤ z + 2 * c₁ ∨ 6 * mZ + 3 * b₃ ≤ 2 * z + 3 * c₁ + 2 * c₂ + 15 * a₃ := by
  dsimp only
  set G_k := subdivGraph petersenGraph k
  set f := subdivLift k petersenOneZeroFlow
  set D₀ := flipOrientation G_k (fourFlowFlip f (fun _ => false))
  let S₀ : Finset (Fin 10) := Finset.univ.filter (fun v : Fin 10 => Sum.inl v ∈ S)
  by_cases hcr10 : CrossesCut petersenGraph S₀ 10
  · right
    -- Step 1: `mZ ≤ 1` because `|oddZeroVerts| = 2` and `0, 5` lie on opposite sides of `S`.
    have hmZ_le1 :
        min (cutEdges G_k S ∩ zeroEdges f).card
          (min (S ∩ oddZeroVerts G_k f).card ((Finset.univ \ S) ∩ oddZeroVerts G_k f).card) ≤ 1 := by
      have hcard_odd : (oddZeroVerts G_k f).card = 2 := by
        rw [oddZeroVerts_subdivPetersenOneZero_eq]
        exact Finset.card_pair (fun h => absurd (Sum.inl.inj h) (by decide))
      have hpart : (S ∩ oddZeroVerts G_k f).card + ((Finset.univ \ S) ∩ oddZeroVerts G_k f).card =
          (oddZeroVerts G_k f).card := by
        have hun : (S ∩ oddZeroVerts G_k f) ∪ ((Finset.univ \ S) ∩ oddZeroVerts G_k f) =
            oddZeroVerts G_k f := by
          ext w; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
            true_and]; tauto
        have hdisj : Disjoint (S ∩ oddZeroVerts G_k f) ((Finset.univ \ S) ∩ oddZeroVerts G_k f) := by
          rw [Finset.disjoint_left]
          intro w h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
        have hc := congrArg Finset.card hun
        rw [Finset.card_union_of_disjoint hdisj] at hc
        exact hc
      have hm1 := Nat.min_le_right (cutEdges G_k S ∩ zeroEdges f).card
        (min (S ∩ oddZeroVerts G_k f).card ((Finset.univ \ S) ∩ oddZeroVerts G_k f).card)
      have hm2 := Nat.min_le_left (S ∩ oddZeroVerts G_k f).card ((Finset.univ \ S) ∩ oddZeroVerts G_k f).card
      have hm3 := Nat.min_le_right (S ∩ oddZeroVerts G_k f).card ((Finset.univ \ S) ∩ oddZeroVerts G_k f).card
      omega
    -- Step 2: `1 ≤ z` from a crossing segment of spoke `10`.
    have hz_ge1 : 1 ≤ (cutEdges G_k S ∩ zeroEdges f).card := by
      rcases exists_subdiv_crossesCut_of_crossesCut petersenGraph k S 10 hcr10 with ⟨j, hj⟩
      refine Finset.card_pos.mpr ⟨(10, j), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact (mem_cutEdges_iff G_k S (10, j)).mpr hj
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    -- Step 3: For each fiber `m ∈ {1, 2}`, every edge in `cutAbsFiber (cutEdges petersenGraph S₀) _ m`
    -- injects into `cutAbsFiber (cutEdges G_k S) f m` by choosing a crossing segment!
    have hfib_le : ∀ m : ℤ,
        (cutAbsFiber (cutEdges petersenGraph S₀) petersenOneZeroFlow m).card ≤
          (cutAbsFiber (cutEdges G_k S) f m).card := by
      intro m
      let F₀ := cutAbsFiber (cutEdges petersenGraph S₀) petersenOneZeroFlow m
      have hex : ∀ e : Fin 15, ∃ j : Fin (k + 1), e ∈ F₀ → (e, j) ∈ cutAbsFiber (cutEdges G_k S) f m := by
        intro e
        by_cases he : e ∈ F₀
        · rcases Finset.mem_filter.mp he with ⟨he_cut, habs⟩
          have hcr_e : CrossesCut petersenGraph S₀ e :=
            (mem_cutEdges_iff petersenGraph S₀ e).mp he_cut
          rcases exists_subdiv_crossesCut_of_crossesCut petersenGraph k S e hcr_e with ⟨j, hj⟩
          exact ⟨j, fun _ => Finset.mem_filter.mpr ⟨(mem_cutEdges_iff G_k S (e, j)).mpr hj, habs⟩⟩
        · exact ⟨⟨0, Nat.zero_lt_succ k⟩, fun h => False.elim (he h)⟩
      choose seg hseg using hex
      exact Finset.card_le_card_of_injOn (fun e => (e, seg e))
        (fun e he => hseg e he)
        (fun _ _ _ _ heq => (Prod.mk.inj heq).1)
    have hc1_le := hfib_le 1
    have hc2_le := hfib_le 2
    -- Step 4: Telescoping `a₃ - b₃` along the unique `|f| = 3` subdivided path `e = 2` (`2 → 3`, flow `-3`).
    let vtx2 (m : ℕ) : Fin 10 ⊕ (Fin 15 × Fin k) :=
      if hm0 : m = 0 then Sum.inl 2
      else if hmk : m ≤ k then Sum.inr (2, ⟨m - 1, by omega⟩)
      else Sum.inl 3
    have hv0 : vtx2 0 = Sum.inl 2 := by simp [vtx2]
    have hvk1 : vtx2 (k + 1) = Sum.inl 3 := by
      have hnk : ¬ (k + 1 ≤ k) := by omega
      simp [vtx2, hnk]
    have hD0_end : ∀ i : Fin (k + 1),
        D₀.src (2, i) = vtx2 (i.1 + 1) ∧ D₀.dst (2, i) = vtx2 i.1 := by
      intro ⟨j, hj⟩
      have hflip : fourFlowFlip f (fun _ => false) (2, ⟨j, hj⟩) = true := by
        have hnotZ : ((2 : Fin 15), (⟨j, hj⟩ : Fin (k + 1))) ∉ zeroEdges f := by
          simp [zeroEdges, f, subdivLift, petersenOneZeroFlow]
        simp [fourFlowFlip, hnotZ, f, subdivLift, petersenOneZeroFlow]
      have hGk_src : G_k.src (2, ⟨j, hj⟩) = vtx2 j := by
        dsimp [G_k, subdivGraph, vtx2, petersenGraph, petersenSrc]
        by_cases h0 : j = 0
        · subst h0; simp
        · have hle : j ≤ k := by omega
          simp [h0, hle]
      have hGk_dst : G_k.dst (2, ⟨j, hj⟩) = vtx2 (j + 1) := by
        dsimp [G_k, subdivGraph, vtx2, petersenGraph, petersenDst]
        by_cases hlt : j < k
        · have hle : j + 1 ≤ k := by omega
          simp [hlt, hle]
        · have hnle : ¬ (j + 1 ≤ k) := by omega
          simp [hlt, hnle]
      dsimp [D₀, flipOrientation]
      rw [hflip]
      exact ⟨hGk_dst, hGk_src⟩
    have ha3_eq : cutAbsFiber (outCutEdges D₀ S) f 3 =
        (Finset.univ.filter (fun i : Fin (k + 1) => vtx2 (i.1 + 1) ∈ S ∧ vtx2 i.1 ∉ S)).image
          (fun i => ((2 : Fin 15), i)) := by
      ext ⟨e, i⟩
      simp only [cutAbsFiber, outCutEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Prod.mk.injEq, f, subdivLift, abs_petersenOneZeroFlow_eq_three_iff]
      constructor
      · rintro ⟨⟨hs, hd⟩, rfl⟩
        rcases hD0_end i with ⟨hsrc, hdst⟩
        rw [hsrc] at hs; rw [hdst] at hd
        exact ⟨i, ⟨hs, hd⟩, rfl, rfl⟩
      · rintro ⟨i', ⟨hs, hd⟩, rfl, rfl⟩
        rcases hD0_end i' with ⟨hsrc, hdst⟩
        exact ⟨⟨hsrc.symm ▸ hs, hdst.symm ▸ hd⟩, rfl⟩
    have hb3_eq : cutAbsFiber (inCutEdges D₀ S) f 3 =
        (Finset.univ.filter (fun i : Fin (k + 1) => vtx2 (i.1 + 1) ∉ S ∧ vtx2 i.1 ∈ S)).image
          (fun i => ((2 : Fin 15), i)) := by
      ext ⟨e, i⟩
      simp only [cutAbsFiber, inCutEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Prod.mk.injEq, f, subdivLift, abs_petersenOneZeroFlow_eq_three_iff]
      constructor
      · rintro ⟨⟨hs, hd⟩, rfl⟩
        rcases hD0_end i with ⟨hsrc, hdst⟩
        rw [hsrc] at hs; rw [hdst] at hd
        exact ⟨i, ⟨hs, hd⟩, rfl, rfl⟩
      · rintro ⟨i', ⟨hs, hd⟩, rfl, rfl⟩
        rcases hD0_end i' with ⟨hsrc, hdst⟩
        exact ⟨⟨hsrc.symm ▸ hs, hdst.symm ▸ hd⟩, rfl⟩
    let ind (w : Fin 10 ⊕ (Fin 15 × Fin k)) : ℤ := if w ∈ S then 1 else 0
    have htele :
        ((cutAbsFiber (outCutEdges D₀ S) f 3).card : ℤ) -
          ((cutAbsFiber (inCutEdges D₀ S) f 3).card : ℤ) =
        ind (Sum.inl 3) - ind (Sum.inl 2) := by
      rw [ha3_eq, hb3_eq,
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
        ← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin (k + 1),
          ((if vtx2 (i.1 + 1) ∈ S ∧ vtx2 i.1 ∉ S then (1 : ℕ) else 0 : ℕ) : ℤ) -
            ((if vtx2 (i.1 + 1) ∉ S ∧ vtx2 i.1 ∈ S then (1 : ℕ) else 0 : ℕ) : ℤ) =
          ind (vtx2 (i.1 + 1)) - ind (vtx2 i.1) := by
        intro i
        dsimp [ind]
        by_cases h1 : vtx2 (i.1 + 1) ∈ S <;> by_cases h0 : vtx2 i.1 ∈ S <;> simp [h1, h0]
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun j => ind (vtx2 (j + 1)) - ind (vtx2 j)) (k + 1),
        Finset.sum_range_sub (fun j => ind (vtx2 j)) (k + 1), hvk1, hv0]
    have hb3_le :
        (cutAbsFiber (inCutEdges D₀ S) f 3).card ≤
          (cutAbsFiber (outCutEdges D₀ S) f 3).card +
            (cutAbsFiber (cutEdges petersenGraph S₀) petersenOneZeroFlow 3).card := by
      by_cases h23 : Sum.inl (2 : Fin 10) ∈ S ∧ Sum.inl (3 : Fin 10) ∉ S
      · have he2 : (2 : Fin 15) ∈ cutAbsFiber (cutEdges petersenGraph S₀) petersenOneZeroFlow 3 := by
          refine Finset.mem_filter.mpr ⟨(mem_cutEdges_iff petersenGraph S₀ 2).mpr ?_, by decide⟩
          dsimp [CrossesCut, S₀, petersenGraph, petersenSrc, petersenDst]
          simp [h23.1, h23.2]
        have hc3_pos : 1 ≤ (cutAbsFiber (cutEdges petersenGraph S₀) petersenOneZeroFlow 3).card :=
          Finset.card_pos.mpr ⟨2, he2⟩
        dsimp [ind] at htele
        simp only [h23.1, h23.2, ↓reduceIte] at htele
        omega
      · have hind_ge : (0 : ℤ) ≤ ind (Sum.inl 3) - ind (Sum.inl 2) := by
          dsimp [ind]
          by_cases h2 : Sum.inl (2 : Fin 10) ∈ S <;> by_cases h3 : Sum.inl (3 : Fin 10) ∈ S <;>
            simp_all
        omega
    have hpm := petersenOneZeroFlow_cut_margin S₀ hcr10
    omega
  · left
    -- `Sum.inl 0 ∈ S ↔ Sum.inl 5 ∈ S`, so one of `S ∩ oddZeroVerts` or `(univ \ S) ∩ oddZeroVerts` is empty!
    have hmZ_zero :
        min (cutEdges G_k S ∩ zeroEdges f).card
          (min (S ∩ oddZeroVerts G_k f).card ((Finset.univ \ S) ∩ oddZeroVerts G_k f).card) = 0 := by
      dsimp [CrossesCut, S₀, petersenGraph, petersenSrc, petersenDst] at hcr10
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcr10
      rw [oddZeroVerts_subdivPetersenOneZero_eq]
      by_cases h0 : Sum.inl (0 : Fin 10) ∈ S
      · have h5 : Sum.inl (5 : Fin 10) ∈ S := by tauto
        have hemp : (Finset.univ \ S) ∩ ({Sum.inl 0, Sum.inl 5} : Finset _) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hnotS, h05⟩
          have hnot := (Finset.mem_sdiff.mp hnotS).2
          rcases Finset.mem_insert.mp h05 with rfl | h5'
          · exact hnot h0
          · rw [Finset.mem_singleton.mp h5'] at hnot; exact hnot h5
        rw [hemp, Finset.card_empty, Nat.min_zero, Nat.min_zero]
      · have h5 : Sum.inl (5 : Fin 10) ∉ S := by tauto
        have hemp : S ∩ ({Sum.inl 0, Sum.inl 5} : Finset _) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hwS, h05⟩
          rcases Finset.mem_insert.mp h05 with rfl | h5'
          · exact h0 hwS
          · rw [Finset.mem_singleton.mp h5'] at hwS; exact h5 hwS
        rw [hemp, Finset.card_empty, Nat.zero_min, Nat.min_zero]
    rw [hmZ_zero]
    omega

/-- Every `(k + 1)`-subdivided Petersen graph `subdivGraph petersenGraph k` (`k : ℕ`, exact flow
resistance `k + 1`) admits a nowhere-zero integer `5`-flow `F = f + 2 * h` directly via
`hasNowhereZeroIntFlow_five_of_intFourFlow_directional_oddZero_dominance`. -/
theorem hasNowhereZeroIntFlow_five_subdivPetersen (k : ℕ) :
    HasNowhereZeroIntFlow (subdivGraph petersenGraph k) 5 :=
  hasNowhereZeroIntFlow_five_of_intFourFlow_directional_oddZero_dominance
    (isLoopless_subdivGraph isLoopless_petersenGraph k)
    (isIntFourFlow_subdivPetersenOneZero k)
    (subdivPetersen_minimalFourFlow_satisfies_directional_oddZero_dominance k)

/-- Every `(k + 1)`-subdivided Petersen graph `subdivGraph petersenGraph k` (`k : ℕ`) is
bridgeless. -/
theorem isBridgeless_subdivPetersen (k : ℕ) :
    IsBridgeless (subdivGraph petersenGraph k) := by
  rcases hasNowhereZeroIntFlow_five_subdivPetersen k with ⟨F, hcirc, hnz⟩
  exact isBridgeless_of_hasNowhereZeroGroupFlow ⟨F, hcirc, fun e => (hnz e).1⟩

end TruthMines.TutteFiveFlowConjecture
