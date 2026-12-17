import TruthMines.CoincidingCyclesReset.CircularExtension

/-! An extension argument for a letter cycling all states but one. -/

namespace TruthMines.CoincidingCyclesReset

open Finset TruthMines.CernyCubicResetBound

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

private lemma near_orbit_hits {A : Automaton Q α} {a : α} {q : Q}
    (ha : IsSingleCycle A a) (hS : movedSet A a = (univ : Finset Q).erase q)
    (F : Finset Q) {y : Q} (hy : y ≠ q) :
    ((range ((movedSet A a).card)).filter (fun i => iterStep A a i y ∈ F)).card =
      (F.erase q).card := by
  have hyM : y ∈ movedSet A a := by simp [hS, hy]
  let hits := (range ((movedSet A a).card)).filter (fun i => iterStep A a i y ∈ F)
  have hInj : Set.InjOn (fun i => iterStep A a i y) ↑hits := by
    intro i hi j hj hij
    exact ha.injOn_iterStep hyM (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hj).1) hij
  have hImg : hits.image (fun i => iterStep A a i y) = F.erase q := by
    ext z
    simp only [hits, mem_image, mem_filter, mem_range, mem_erase]
    constructor
    · rintro ⟨i, ⟨_, hi⟩, rfl⟩
      have hh := ha.iterStep_mem_of_mem hyM i
      rw [hS] at hh
      exact ⟨(mem_erase.mp hh).1, hi⟩
    · rintro ⟨hzq, hzF⟩
      have hzM : z ∈ movedSet A a := by simp [hS, hzq]
      rcases ha.exists_lt_iterStep_eq hyM hzM with ⟨i, hi, hiEq⟩
      exact ⟨i, ⟨hi, hiEq ▸ hzF⟩, hiEq⟩
  change hits.card = (F.erase q).card
  rw [← hImg, Finset.card_image_of_injOn hInj]

/-- Exact count for rotating the preimage around all but one state. -/
lemma near_rotation_sum {A : Automaton Q α} {a : α} {q : Q}
    (ha : IsSingleCycle A a) (hS : movedSet A a = (univ : Finset Q).erase q)
    (F : Finset Q) (u : List α) :
    ∑ i ∈ range ((movedSet A a).card), (A.preimage F (u ++ List.replicate i a)).card =
      (A.preimage {q} u).card * (if q ∈ F then (movedSet A a).card else 0) +
      (Fintype.card Q - (A.preimage {q} u).card) * (F.erase q).card := by
  classical
  have hq : q ∉ movedSet A a := by simp [hS]
  have expand_card : ∀ i : ℕ, (A.preimage F (u ++ List.replicate i a)).card =
      ∑ x : Q, if iterStep A a i (A.eval x u) ∈ F then 1 else 0 := by
    intro i
    simp [Automaton.preimage, eval_replicate]
  simp_rw [expand_card]
  rw [Finset.sum_comm]
  have inner : ∀ x : Q,
      (∑ i ∈ range ((movedSet A a).card), if iterStep A a i (A.eval x u) ∈ F then 1 else 0) =
      if x ∈ A.preimage {q} u then (if q ∈ F then (movedSet A a).card else 0)
        else (F.erase q).card := by
    intro x
    by_cases h : A.eval x u = q
    · have hh : x ∈ A.preimage {q} u := by simpa [Automaton.preimage] using h
      simp [hh, h, iterStep_eq_self_of_not_mem_movedSet A hq]
    · have hh : x ∉ A.preimage {q} u := by simpa [Automaton.preimage] using h
      rw [ite_eq_right hh, ← Finset.card_filter]
      exact near_orbit_hits ha hS F h
  simp_rw [inner]
  rw [Finset.sum_ite]
  have hPos : (univ.filter (fun x => x ∈ A.preimage {q} u)) = A.preimage {q} u := by ext x; simp
  have hNeg : (univ.filter (fun x => x ∉ A.preimage {q} u)) = univ \ A.preimage {q} u := by
    ext x; simp
  rw [hPos, hNeg]
  simp [Finset.card_sdiff]

/-- If the fiber of the fixed point has the favorable strict sign, some short rotation enlarges
the preimage. This form uses natural counts rather than signed defect vectors. -/
lemma near_rotation_extend {A : Automaton Q α} {a : α} {q : Q}
    (ha : IsSingleCycle A a) (hS : movedSet A a = (univ : Finset Q).erase q)
    {F : Finset Q} (hPos : 1 ≤ F.card) (hLt : F.card < Fintype.card Q) (u : List α)
    (hIn : q ∈ F → 2 ≤ (A.preimage {q} u).card)
    (hOut : q ∉ F → (A.preimage {q} u).card = 0) :
    ∃ i < (movedSet A a).card, F.card < (A.preimage F (u ++ List.replicate i a)).card := by
  classical
  by_contra h
  have hLe : ∀ i ∈ range ((movedSet A a).card),
      (A.preimage F (u ++ List.replicate i a)).card ≤ F.card := by
    intro i hi
    exact Nat.le_of_not_gt (fun hgt => h ⟨i, mem_range.mp hi, hgt⟩)
  have hsum := Finset.sum_le_sum hLe
  rw [near_rotation_sum ha hS, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  have hm : (movedSet A a).card = Fintype.card Q - 1 := by simp [hS]
  have hfib : (A.preimage {q} u).card ≤ Fintype.card Q := Finset.card_le_univ _
  by_cases hq : q ∈ F
  · have hi := hIn hq
    rw [ite_eq_left hq, Finset.card_erase_of_mem hq, hm] at hsum
    have hprod : 0 < ((A.preimage {q} u).card - 1) * (Fintype.card Q - F.card) :=
      Nat.mul_pos (by omega) (by omega)
    nlinarith [Nat.sub_add_cancel hfib, Nat.sub_add_cancel (show 1 ≤ Fintype.card Q by omega),
      Nat.sub_add_cancel hPos, Nat.sub_add_cancel (show 1 ≤ (A.preimage {q} u).card by omega),
      Nat.sub_add_cancel (Nat.le_of_lt hLt)]
  · have ho := hOut hq
    simp [hq, ho, hm] at hsum
    have P : (Fintype.card Q - 1) + 1 = Fintype.card Q := by omega
    have PP : Fintype.card Q * F.card = (Fintype.card Q - 1) * F.card + F.card := by
      conv_lhs => rw [← P, Nat.add_mul, Nat.one_mul]
    omega

/-- A near-full cycle and a bijective letter that moves its fixed point route any state to
that fixed point in at most n−1 bijective steps. -/
lemma near_route_to_fixed {A : Automaton Q α} {a b : α} {q : Q}
    (ha : IsSingleCycle A a) (hS : movedSet A a = (univ : Finset Q).erase q)
    (haBij : Function.Bijective (fun x => A.step x a))
    (hb : Function.Bijective (fun x => A.step x b)) (hbMove : A.step q b ≠ q) (r : Q) :
    ∃ w : List α, w.length ≤ Fintype.card Q - 1 ∧
      A.eval r w = q ∧ Function.Injective (fun x => A.eval x w) := by
  by_cases hr : r = q
  · subst r
    exact ⟨[], by simp, rfl, Function.injective_id⟩
  obtain ⟨z, hz⟩ := hb.2 q
  have hzq : z ≠ q := by
    rintro rfl
    exact hbMove hz
  have hrM : r ∈ movedSet A a := by simp [hS, hr]
  have hzM : z ∈ movedSet A a := by simp [hS, hzq]
  rcases ha.exists_lt_iterStep_eq hrM hzM with ⟨i, hi, hz'⟩
  have hi' : i < Fintype.card Q - 1 := by simpa [hS] using hi
  refine ⟨List.replicate i a ++ [b], ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate, List.length_singleton]
    omega
  · simp [Automaton.eval_append, eval_replicate, hz', hz]
  · intro x y hEq
    simp only [Automaton.eval_append, Automaton.eval_cons, Automaton.eval_nil, eval_replicate] at hEq
    exact (haBij.1.iterate i) (hb.1 hEq)

/-- A synchronizing automaton admitting a near-full cycle and another permutation letter
moving its fixed point is (2n−2)-extensible; no defect bound on the remaining letters. -/
lemma near_circle_extend {A : Automaton Q α} {a b : α} {q : Q}
    (hSync : A.IsSynchronizing)
    (ha : IsSingleCycle A a) (hS : movedSet A a = (univ : Finset Q).erase q)
    (haBij : Function.Bijective (fun x => A.step x a))
    (hb : Function.Bijective (fun x => A.step x b)) (hbMove : A.step q b ≠ q)
    {F : Finset Q} (hPos : 1 ≤ F.card) (hLt : F.card < Fintype.card Q) :
    ∃ u : List α, u.length ≤ 2 * Fintype.card Q - 2 ∧ F.card < (A.preimage F u).card := by
  have hm : (movedSet A a).card = Fintype.card Q - 1 := by simp [hS]
  have hTwo : 2 ≤ Fintype.card Q := by have := ha.two_le; omega
  rcases exists_letter_merging_pair A hSync hTwo with ⟨c, x, y, hne, hM⟩
  have hNotSurj : ¬ Function.Surjective (fun z => A.step z c) := by
    intro hs
    exact hne ((Finite.injective_iff_surjective.mpr hs) hM)
  classical
  unfold Function.Surjective at hNotSurj
  push Not at hNotSurj
  by_cases hq : q ∈ F
  · rcases near_route_to_fixed ha hS haBij hb hbMove (A.step x c) with ⟨w, hw, hEval, _⟩
    have hPair : ({x, y} : Finset Q) ⊆ A.preimage {q} (c :: w) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · simpa [Automaton.preimage, Automaton.eval_cons] using hEval
      · rcases mem_singleton.mp hz' with rfl
        simpa [Automaton.preimage, Automaton.eval_cons, ← hM] using hEval
    have hc : 2 ≤ (A.preimage {q} (c :: w)).card := by
      simpa [Finset.card_pair hne] using Finset.card_le_card hPair
    rcases near_rotation_extend ha hS hPos hLt (c :: w) (fun _ => hc)
      (fun h => (h hq).elim) with ⟨i, hi, hgrow⟩
    refine ⟨(c :: w) ++ List.replicate i a, ?_, hgrow⟩
    simp only [List.length_append, List.length_cons, List.length_replicate]
    omega
  · rcases hNotSurj with ⟨r, hr⟩
    rcases near_route_to_fixed ha hS haBij hb hbMove r with ⟨w, hw, hEval, hInj⟩
    have hEmpty : A.preimage {q} (c :: w) = ∅ := by
      ext z
      simp only [Automaton.preimage, mem_filter, mem_univ, true_and, mem_singleton,
        Automaton.eval_cons, notMem_empty, iff_false]
      intro h
      exact hr z (hInj (h.trans hEval.symm))
    rcases near_rotation_extend ha hS hPos hLt (c :: w) (fun h => (hq h).elim)
      (fun _ => by simp [hEmpty]) with ⟨i, hi, hgrow⟩
    refine ⟨(c :: w) ++ List.replicate i a, ?_, hgrow⟩
    simp only [List.length_append, List.length_cons, List.length_replicate]
    omega

theorem near_circular_resetThreshold_le (A : Automaton Q α) {a b : α} {q : Q}
    (hSync : A.IsSynchronizing) (hCa : IsSingleCycle A a)
    (hS : movedSet A a = (univ : Finset Q).erase q)
    (haBij : Function.Bijective (fun x => A.step x a))
    (hb : Function.Bijective (fun x => A.step x b)) (hbMove : A.step q b ≠ q) :
    A.resetThreshold ≤ 2 * (Fintype.card Q) ^ 2 + 5 - 6 * Fintype.card Q := by
  have hTwo : 2 ≤ Fintype.card Q := by
    have hh := hCa.two_le
    rw [hS] at hh
    exact hh.trans (Finset.card_le_univ _)
  have : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  rcases exists_letter_merging_pair A hSync hTwo with ⟨c, p, q, hpq, hMerge⟩
  let y₀ := A.step p c
  have preimage_prepend : ∀ (w z : List α),
      A.preimage (A.preimage ({y₀} : Finset Q) w) z = A.preimage ({y₀} : Finset Q) (z ++ w) := by
    intro w z
    ext x
    simp [Automaton.preimage]
  have grow_loop : ∀ (rem : ℕ) (w : List α),
      1 ≤ (A.preimage ({y₀} : Finset Q) w).card →
      Fintype.card Q - (A.preimage ({y₀} : Finset Q) w).card ≤ rem →
      ∃ wFull : List α,
        wFull.length ≤ w.length + rem * (2 * Fintype.card Q - 2) ∧
        A.preimage ({y₀} : Finset Q) wFull = Finset.univ := by
    intro rem
    induction rem with
    | zero =>
        intro w _ hRem
        have hLe : (A.preimage ({y₀} : Finset Q) w).card ≤ Fintype.card Q :=
          Finset.card_le_univ _
        have hEqCard : (A.preimage ({y₀} : Finset Q) w).card = Fintype.card Q := by omega
        exact ⟨w, by simp, Finset.eq_univ_of_card _ hEqCard⟩
    | succ rem ih =>
        intro w hPos hRem
        by_cases hDone : (A.preimage ({y₀} : Finset Q) w).card = Fintype.card Q
        · exact ⟨w, by omega, Finset.eq_univ_of_card _ hDone⟩
        · have hLt : (A.preimage ({y₀} : Finset Q) w).card < Fintype.card Q :=
            lt_of_le_of_ne (Finset.card_le_univ _) hDone
          rcases near_circle_extend hSync hCa hS haBij hb hbMove hPos hLt with ⟨z, hzLen, hzGrow⟩
          rw [preimage_prepend] at hzGrow
          have hPos' : 1 ≤ (A.preimage ({y₀} : Finset Q) (z ++ w)).card := by omega
          have hRem' : Fintype.card Q - (A.preimage ({y₀} : Finset Q) (z ++ w)).card ≤ rem := by
            omega
          rcases ih (z ++ w) hPos' hRem' with ⟨wFull, hwFullLen, hwFullUniv⟩
          refine ⟨wFull, ?_, hwFullUniv⟩
          rw [List.length_append] at hwFullLen
          have hStepMul :
              (rem + 1) * (2 * Fintype.card Q - 2) =
                rem * (2 * Fintype.card Q - 2) + (2 * Fintype.card Q - 2) := by
            rw [Nat.succ_mul]
          omega
  have hPairSub : ({p, q} : Finset Q) ⊆ A.preimage ({y₀} : Finset Q) [c] := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxQ
    · simp [Automaton.preimage, y₀]
    · rcases Finset.mem_singleton.mp hxQ with rfl
      simp [Automaton.preimage, y₀, hMerge.symm]
  have hCardTwo : 2 ≤ (A.preimage ({y₀} : Finset Q) [c]).card := by
    have hPairCard : ({p, q} : Finset Q).card = 2 := Finset.card_pair hpq
    rw [← hPairCard]
    exact Finset.card_le_card hPairSub
  rcases grow_loop (Fintype.card Q - 2) [c] (by omega) (by omega)
    with ⟨wReset, hwLen, hwUniv⟩
  have hIsReset : A.IsResetWord wReset := by
    refine ⟨y₀, fun x => ?_⟩
    have hxMem : x ∈ A.preimage ({y₀} : Finset Q) wReset := by
      rw [hwUniv]; exact Finset.mem_univ x
    simpa [Automaton.preimage] using hxMem
  have hRtLe := A.resetThreshold_le_of_isResetWord hIsReset
  have hArith :
      1 + (Fintype.card Q - 2) * (2 * Fintype.card Q - 2) =
        2 * (Fintype.card Q) ^ 2 + 5 - 6 * Fintype.card Q := by
    have hEqM : Fintype.card Q = (Fintype.card Q - 2) + 2 := by omega
    set m := Fintype.card Q - 2
    rw [hEqM]
    have hSub2 : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
    rw [hSub2]
    have hGe : 6 * (m + 2) ≤ 2 * (m + 2) ^ 2 + 5 := by nlinarith
    have hPoly : (1 + m * (2 * m + 2)) + 6 * (m + 2) = 2 * (m + 2) ^ 2 + 5 := by ring
    omega
  simp only [List.length_singleton] at hwLen
  exact hRtLe.trans (hwLen.trans (le_of_eq hArith))


/-- Near-circular case of the coinciding-cycles reset bound. -/
theorem coincidingCycles_nearCircular_resetThreshold_le
    (A : Automaton Q α) (Γ : Set α) {a : α} {q : Q}
    (hSync : A.IsSynchronizing) (hCC : HasCoincidingCycles A Γ)
    (ha : a ∈ Γ) (hS : movedSet A a = (univ : Finset Q).erase q) :
    A.resetThreshold ≤ 2 * (Fintype.card Q) ^ 2 + 5 - 6 * Fintype.card Q := by
  have hCa := hCC.singleCycle a ha
  have hPos : 0 < (movedSet A a).card := hCa.card_pos
  rcases Finset.card_pos.mp hPos with ⟨r, hr⟩
  have hrq : r ≠ q := by
    rw [hS] at hr
    exact (mem_erase.mp hr).1
  have hExists : ∃ b ∈ Γ, A.step q b ≠ q := by
    by_contra hh
    have hFix : ∀ b ∈ Γ, A.step q b = q := by
      intro b hb
      by_contra hNe
      exact hh ⟨b, hb, hNe⟩
    have hWord : ∀ w : List α, WordIn Γ w → A.eval q w = q := by
      intro w
      induction w with
      | nil => intro _; rfl
      | cons b w ih =>
        intro hw
        rw [Automaton.eval_cons, hFix b (hw b List.mem_cons_self)]
        exact ih (fun c hc => hw c (List.mem_cons_of_mem b hc))
    rcases hCC.stronglyConnected q r with ⟨w, hw, hwr⟩
    exact hrq (hwr.symm.trans (hWord w hw))
  rcases hExists with ⟨b, hb, hbMove⟩
  exact near_circular_resetThreshold_le A hSync hCa hS hCa.bijective_step
    (hCC.singleCycle b hb).bijective_step hbMove

#print axioms near_circular_resetThreshold_le
#print axioms coincidingCycles_nearCircular_resetThreshold_le

end TruthMines.CoincidingCyclesReset
