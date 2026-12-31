/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.GameTheory.StableMatching.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

/-!
# Gale–Shapley Deferred Acceptance, Blocking Lemma, and Rural Hospitals Theorem

This module constructs the explicit Gale–Shapley Deferred Acceptance algorithm for arbitrary
finite two-sided matching markets with unacceptable partners and proves the fundamental theorems
of Chapters 2–3 of Roth & Sotomayor (*Two-Sided Matching*, 1990):

1. **Deferred Acceptance (`daProposer`, `daReceiver`)**: synchronous rejection-tracking iteration
   terminating in at most `|M| · |W|` rounds at a fixed point (`daStep_daFinalAvail`).
2. **Gale–Shapley Existence Theorem (1962)** (`isStable_daProposer`, `exists_stable_matching`,
   `isStable_daReceiver`): every finite two-sided market admits a stable matching.
3. **Proposer-Optimality and Receiver-Pessimality** (Gale & Shapley 1962; McVitie & Wilson 1971;
   Roth & Sotomayor, Theorem 2.12): `daProposer P` is weakly preferred by every proposer to every
   stable matching (`leM_daProposer`), and weakly dispreferred by every receiver to every stable
   matching (`daProposer_leW`), with dual optimality/pessimality for `daReceiver P`.
4. **Blocking Lemma** (Gale & Sotomayor 1985; Hwang; Roth & Sotomayor, Lemma 3.5)
   (`blocking_lemma`): for any individually rational matching `μ'`, if the set `S` of proposers
   strictly preferring `μ'` to `daProposer P` is nonempty, then there exists a blocking pair
   `(m, w)` for `μ'` with `m ∉ S` and `w` matched under `μ'` to some proposer in `S`.
5. **Rural Hospitals / Lone Wolf Theorem** (McVitie & Wilson 1970; Gale & Sotomayor 1985;
   Roth 1986; Roth & Sotomayor, Theorem 2.22) (`matchedFinsetM_eq_of_isStable`,
   `matchedFinsetW_eq_of_isStable`, `toW_eq_none_iff_of_isStable`, `toM_eq_none_iff_of_isStable`,
   `matchedM_eq_of_isStable`, `matchedW_eq_of_isStable`): the exact sets of matched proposers and
   matched receivers are invariant across all stable matchings.
-/

@[expose] public section

namespace TruthMines.Core.GameTheory.StableMatching

section DAAlgorithm

variable {M W : Type*}

/-- The most preferred option for proposer `m` among `none` and `{some w | w ∈ S}`. -/
def bestOption [DecidableEq W] (P : Market M W) (m : M) (S : Finset W) : Option W :=
  letI := P.prefM m
  (insert none (S.image some)).max' (Finset.insert_nonempty _ _)

theorem leM_none_bestOption [DecidableEq W] (P : Market M W) (m : M) (S : Finset W) :
    P.leM m none (bestOption P m S) := by
  let _ := P.prefM m
  exact Finset.le_max' (insert none (S.image some)) none (Finset.mem_insert_self _ _)

theorem leM_some_bestOption [DecidableEq W] (P : Market M W) (m : M) {S : Finset W} {w : W}
    (hw : w ∈ S) : P.leM m (some w) (bestOption P m S) := by
  let _ := P.prefM m
  exact Finset.le_max' (insert none (S.image some)) (some w)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hw))

theorem mem_of_bestOption_eq_some [DecidableEq W] (P : Market M W) (m : M) {S : Finset W} {w : W}
    (h : bestOption P m S = some w) : w ∈ S := by
  let _ := P.prefM m
  have hmem : bestOption P m S ∈ insert none (S.image some) :=
    Finset.max'_mem (insert none (S.image some)) (Finset.insert_nonempty _ _)
  rw [h] at hmem
  rcases Finset.mem_insert.mp hmem with hnone | himg
  · cases hnone
  · rcases Finset.mem_image.mp himg with ⟨w', hw', hsome⟩
    exact Option.some.inj hsome ▸ hw'

theorem not_mem_of_bestOption_lt [DecidableEq W] (P : Market M W) (m : M) {S : Finset W} {w : W}
    (hlt : P.ltM m (bestOption P m S) (some w)) : w ∉ S := by
  intro hw
  exact (P.not_ltM_iff_leM m).mpr (leM_some_bestOption P m hw) hlt

theorem bestOption_mono [DecidableEq W] (P : Market M W) (m : M) {S₁ S₂ : Finset W}
    (hsub : S₁ ⊆ S₂) : P.leM m (bestOption P m S₁) (bestOption P m S₂) := by
  let _ := P.prefM m
  refine Finset.max'_le _ _ _ ?_
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | himg
  · exact leM_none_bestOption P m S₂
  · rcases Finset.mem_image.mp himg with ⟨w, hw, rfl⟩
    exact leM_some_bestOption P m (hsub hw)

/-- Proposers currently proposing to receiver `w` under availability map `avail`. -/
def applicants [Fintype M] [DecidableEq W] (P : Market M W)
    (avail : M → Finset W) (w : W) : Finset M :=
  Finset.univ.filter (fun m => bestOption P m (avail m) = some w)

/-- The proposal tentatively held by receiver `w` (`none` if no acceptable applicant exists). -/
def hold [Fintype M] [DecidableEq M] [DecidableEq W] (P : Market M W)
    (avail : M → Finset W) (w : W) : Option M :=
  bestOption P.swap w (applicants P avail w)

theorem leW_none_hold [Fintype M] [DecidableEq M] [DecidableEq W]
    (P : Market M W) (avail : M → Finset W) (w : W) :
    P.leW w none (hold P avail w) :=
  leM_none_bestOption P.swap w (applicants P avail w)

theorem leW_some_hold [Fintype M] [DecidableEq M] [DecidableEq W]
    (P : Market M W) (avail : M → Finset W) {m : M} {w : W}
    (hprop : bestOption P m (avail m) = some w) :
    P.leW w (some m) (hold P avail w) :=
  leM_some_bestOption P.swap w (by simp [applicants, hprop])

theorem bestOption_eq_some_of_hold_eq_some [Fintype M] [DecidableEq M] [DecidableEq W]
    (P : Market M W) (avail : M → Finset W) {m : M} {w : W}
    (hhold : hold P avail w = some m) :
    bestOption P m (avail m) = some w := by
  have hm : m ∈ applicants P avail w := mem_of_bestOption_eq_some P.swap w hhold
  exact (Finset.mem_filter.mp hm).2

/-- One synchronous round of proposer-proposing Deferred Acceptance: any proposer whose current
top available proposal is not held by the target receiver removes that receiver from their
available set. -/
def daStep [Fintype M] [DecidableEq M] [DecidableEq W]
    (P : Market M W) (avail : M → Finset W) (m : M) : Finset W :=
  match bestOption P m (avail m) with
  | none => avail m
  | some w => if hold P avail w = some m then avail m else (avail m).erase w

theorem daStep_apply [Fintype M] [DecidableEq M] [DecidableEq W]
    (P : Market M W) (avail : M → Finset W) (m : M) :
    daStep P avail m =
      match bestOption P m (avail m) with
      | none => avail m
      | some w => if hold P avail w = some m then avail m else (avail m).erase w := rfl

theorem daStep_subset [Fintype M] [DecidableEq M] [DecidableEq W]
    (P : Market M W) (avail : M → Finset W) (m : M) :
    daStep P avail m ⊆ avail m := by
  rw [daStep_apply]
  cases bestOption P m (avail m) with
  | none => exact Finset.Subset.refl _
  | some w =>
    dsimp only
    split_ifs
    · exact Finset.Subset.refl _
    · exact Finset.erase_subset w (avail m)

theorem daStep_iterate_subset [Fintype M] [DecidableEq M] [DecidableEq W]
    (P : Market M W) (avail : M → Finset W) {k l : ℕ} (hkl : k ≤ l) (m : M) :
    (daStep P)^[l] avail m ⊆ (daStep P)^[k] avail m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  clear hkl
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact (daStep_subset P _ m).trans ih

theorem daStep_eq_self_of_hold_eq_some [Fintype M] [DecidableEq M] [DecidableEq W]
    (P : Market M W) (avail : M → Finset W) {m : M} {w : W}
    (hhold : hold P avail w = some m) :
    daStep P avail m = avail m := by
  have hprop : bestOption P m (avail m) = some w :=
    bestOption_eq_some_of_hold_eq_some P avail hhold
  simp [daStep, hprop, hhold]

/-- Receiver monotonicity invariant: every receiver weakly prefers her held proposal after one
round of Deferred Acceptance to her held proposal before the round. -/
theorem hold_leW_hold_daStep [Fintype M] [DecidableEq M] [DecidableEq W]
    (P : Market M W) (avail : M → Finset W) (w : W) :
    P.leW w (hold P avail w) (hold P (daStep P avail) w) := by
  cases hhold : hold P avail w with
  | none => exact leW_none_hold P (daStep P avail) w
  | some m =>
    have hprop : bestOption P m (avail m) = some w :=
      bestOption_eq_some_of_hold_eq_some P avail hhold
    have heq : daStep P avail m = avail m :=
      daStep_eq_self_of_hold_eq_some P avail hhold
    have hprop' : bestOption P m (daStep P avail m) = some w := by
      rw [heq, hprop]
    exact leW_some_hold P (daStep P avail) hprop'

theorem hold_iterate_mono [Fintype M] [DecidableEq M] [DecidableEq W]
    (P : Market M W) (avail : M → Finset W) {k l : ℕ} (hkl : k ≤ l) (w : W) :
    P.leW w (hold P ((daStep P)^[k] avail) w) (hold P ((daStep P)^[l] avail) w) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  clear hkl
  induction d with
  | zero => exact P.leW_refl w _
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact P.leW_trans w ih (hold_leW_hold_daStep P _ w)

theorem daStep_eq_self_iff [Fintype M] [DecidableEq M] [DecidableEq W]
    (P : Market M W) (avail : M → Finset W) :
    daStep P avail = avail ↔
      ∀ m w, bestOption P m (avail m) = some w → hold P avail w = some m := by
  constructor
  · intro hfix m w hprop
    have hm : daStep P avail m = avail m := congrFun hfix m
    simp only [daStep_apply, hprop] at hm
    by_contra hne
    simp only [hne, ↓reduceIte] at hm
    have hw : w ∈ avail m := mem_of_bestOption_eq_some P m hprop
    have hnot : w ∉ (avail m).erase w := Finset.notMem_erase w (avail m)
    rw [hm] at hnot
    exact hnot hw
  · intro h
    funext m
    rw [daStep_apply]
    cases hprop : bestOption P m (avail m) with
    | none => rfl
    | some w => simp [h m w hprop]

/-- Total remaining available receiver count across all proposers, serving as the termination
variant for Deferred Acceptance. -/
def availCard [Fintype M] (avail : M → Finset W) : ℕ :=
  ∑ m : M, (avail m).card

theorem availCard_daStep_lt [Fintype M] [DecidableEq M] [DecidableEq W]
    (P : Market M W) {avail : M → Finset W} (hne : daStep P avail ≠ avail) :
    availCard (daStep P avail) < availCard avail := by
  have hex : ∃ m : M, daStep P avail m ≠ avail m := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨m₀, hm₀⟩
  refine Finset.sum_lt_sum (fun m _ => Finset.card_le_card (daStep_subset P avail m))
    ⟨m₀, Finset.mem_univ m₀, ?_⟩
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨daStep_subset P avail m₀, hm₀⟩)

theorem daStep_iterate_fixed [Fintype M] [DecidableEq M] [DecidableEq W]
    (P : Market M W) :
    ∀ n (avail : M → Finset W), availCard avail ≤ n →
      daStep P ((daStep P)^[n] avail) = (daStep P)^[n] avail
  | 0, avail, hle => by
    simp only [Function.iterate_zero_apply]
    by_contra hne
    have hlt := availCard_daStep_lt P hne
    omega
  | n + 1, avail, hle => by
    by_cases hfix : daStep P avail = avail
    · have hiter : ∀ k, (daStep P)^[k] avail = avail := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
      rw [hiter (n + 1), hfix]
    · have hlt : availCard (daStep P avail) < availCard avail := availCard_daStep_lt P hfix
      have hle' : availCard (daStep P avail) ≤ n := by omega
      rw [Function.iterate_succ_apply]
      exact daStep_iterate_fixed P n (daStep P avail) hle'

/-- Initial availability map where every proposer can propose to every receiver. -/
def initAvail [Fintype W] : M → Finset W := fun _ => Finset.univ

theorem availCard_initAvail [Fintype M] [Fintype W] :
    availCard (initAvail (M := M) (W := W)) = Fintype.card M * Fintype.card W := by
  simp [availCard, initAvail]

/-- Terminal availability map produced by proposer-proposing Deferred Acceptance. -/
def daFinalAvail [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (P : Market M W) : M → Finset W :=
  (daStep P)^[Fintype.card M * Fintype.card W] initAvail

theorem daStep_daFinalAvail [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (P : Market M W) :
    daStep P (daFinalAvail P) = daFinalAvail P :=
  daStep_iterate_fixed P (Fintype.card M * Fintype.card W) initAvail (le_of_eq availCard_initAvail)

/-- The proposer-proposing Gale–Shapley Deferred Acceptance matching. -/
def daProposer [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (P : Market M W) : Matching M W where
  toW m := bestOption P m (daFinalAvail P m)
  toM w := hold P (daFinalAvail P) w
  match_iff m w := by
    constructor
    · exact (daStep_eq_self_iff P (daFinalAvail P)).mp (daStep_daFinalAvail P) m w
    · exact bestOption_eq_some_of_hold_eq_some P (daFinalAvail P)

/-- The receiver-proposing Gale–Shapley Deferred Acceptance matching, defined by role-reversal
duality. -/
def daReceiver [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (P : Market M W) : Matching M W :=
  (daProposer P.swap).swap

/-- If `w` was removed from `avail m` between step `0` and step `k`, then there is an earlier
step `j < k` at which `m` proposed to `w` and was rejected. -/
private theorem exists_rejection_step [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (P : Market M W) {m : M} {w : W} :
    ∀ k, w ∉ (daStep P)^[k] initAvail m →
      ∃ j < k, bestOption P m ((daStep P)^[j] initAvail m) = some w ∧
        hold P ((daStep P)^[j] initAvail) w ≠ some m
  | 0, hnot => absurd (Finset.mem_univ w) hnot
  | k + 1, hnot => by
    by_cases hk : w ∈ (daStep P)^[k] initAvail m
    · refine ⟨k, Nat.lt_succ_self k, ?_⟩
      rw [Function.iterate_succ_apply', daStep_apply] at hnot
      cases hprop : bestOption P m ((daStep P)^[k] initAvail m) with
      | none =>
        simp only [hprop] at hnot
        exact absurd hk hnot
      | some w' =>
        simp only [hprop] at hnot
        by_cases hhold : hold P ((daStep P)^[k] initAvail) w' = some m
        · simp only [hhold, ↓reduceIte] at hnot
          exact absurd hk hnot
        · simp only [hhold, ↓reduceIte] at hnot
          by_cases hww' : w = w'
          · subst hww'
            exact ⟨rfl, hhold⟩
          · exact absurd (Finset.mem_erase.mpr ⟨hww', hk⟩) hnot
    · rcases exists_rejection_step P k hk with ⟨j, hj, hprop, hhold⟩
      exact ⟨j, Nat.lt_succ_of_lt hj, hprop, hhold⟩

/-- **Gale–Shapley Existence Theorem (1962)**: the matching produced by proposer-proposing
Deferred Acceptance is stable. -/
theorem isStable_daProposer [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (P : Market M W) : P.IsStable (daProposer P) := by
  refine ⟨⟨fun m => leM_none_bestOption P m _, fun w => leW_none_hold P _ w⟩, ?_⟩
  intro m w ⟨hltM, hltW⟩
  have hnotmem : w ∉ daFinalAvail P m := not_mem_of_bestOption_lt P m hltM
  rcases exists_rejection_step P (Fintype.card M * Fintype.card W) hnotmem with
    ⟨j, hj, hprop, hne⟩
  have hle_j : P.leW w (some m) (hold P ((daStep P)^[j] initAvail) w) :=
    leW_some_hold P _ hprop
  have hlt_j : P.ltW w (some m) (hold P ((daStep P)^[j] initAvail) w) :=
    (P.ltW_iff_leW_ne w).mpr ⟨hle_j, Ne.symm hne⟩
  have hmono : P.leW w (hold P ((daStep P)^[j] initAvail) w) ((daProposer P).toM w) :=
    hold_iterate_mono P initAvail (le_of_lt hj) w
  have hlt_final : P.ltW w (some m) ((daProposer P).toM w) :=
    P.ltW_of_ltW_of_leW w hlt_j hmono
  exact (P.not_ltW_iff_leW w).mpr ((P.ltW_iff_leW_ne w).mp hlt_final).1 hltW

/-- **Gale–Shapley Existence Theorem (1962)**: every finite two-sided matching market admits a
stable matching. -/
theorem exists_stable_matching [Fintype M] [Fintype W] (P : Market M W) :
    ∃ μ : Matching M W, P.IsStable μ := by
  classical
  exact ⟨daProposer P, isStable_daProposer P⟩

/-- Receiver-proposing Deferred Acceptance produces a stable matching. -/
theorem isStable_daReceiver [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (P : Market M W) : P.IsStable (daReceiver P) := by
  unfold daReceiver
  exact (P.isStable_swap_iff _).mp (by simpa using isStable_daProposer P.swap)

/-- Key optimality invariant: during proposer-proposing Deferred Acceptance, no proposer is ever
rejected by a partner to whom they are matched in any stable matching `ν`. -/
theorem mem_daStep_iterate_of_isStable [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (P : Market M W) {ν : Matching M W} (hν : P.IsStable ν) :
    ∀ k m w, ν.toW m = some w → w ∈ (daStep P)^[k] initAvail m
  | 0, _, _, _ => Finset.mem_univ _
  | k + 1, m, w, hmw => by
    have ih := mem_daStep_iterate_of_isStable P hν k
    have hwk : w ∈ (daStep P)^[k] initAvail m := ih m w hmw
    rw [Function.iterate_succ_apply', daStep_apply]
    cases hprop : bestOption P m ((daStep P)^[k] initAvail m) with
    | none => exact hwk
    | some w' =>
      dsimp only
      by_cases hhold : hold P ((daStep P)^[k] initAvail) w' = some m
      · simp only [hhold, ↓reduceIte]
        exact hwk
      · simp only [hhold, ↓reduceIte]
        by_cases hww' : w = w'
        · subst hww'
          exfalso
          have hle_hold : P.leW w (some m) (hold P ((daStep P)^[k] initAvail) w) :=
            leW_some_hold P _ hprop
          have hlt_hold : P.ltW w (some m) (hold P ((daStep P)^[k] initAvail) w) :=
            (P.ltW_iff_leW_ne w).mpr ⟨hle_hold, Ne.symm hhold⟩
          have hνw : ν.toM w = some m := (ν.match_iff m w).mp hmw
          cases hhold' : hold P ((daStep P)^[k] initAvail) w with
          | none =>
            rw [hhold'] at hlt_hold
            have hir : P.leW w none (some m) := by simpa [hνw] using hν.1.2 w
            exact (P.not_ltW_iff_leW w).mpr hir hlt_hold
          | some m' =>
            rw [hhold'] at hlt_hold
            have hm'ne : m' ≠ m := by
              intro heq
              subst heq
              exact hhold hhold'
            have hprop' : bestOption P m' ((daStep P)^[k] initAvail m') = some w :=
              bestOption_eq_some_of_hold_eq_some P _ hhold'
            have hleM' : P.leM m' (ν.toW m') (some w) := by
              cases hνm' : ν.toW m' with
              | none =>
                rw [← hprop']
                exact leM_none_bestOption P m' _
              | some w'' =>
                rw [← hprop']
                exact leM_some_bestOption P m' (ih m' w'' hνm')
            have hneM' : ν.toW m' ≠ some w := by
              intro heq
              exact hm'ne (ν.toW_inj heq hmw)
            have hltM' : P.ltM m' (ν.toW m') (some w) :=
              (P.ltM_iff_leM_ne m').mpr ⟨hleM', hneM'⟩
            have hltW' : P.ltW w (ν.toM w) (some m') := by
              rw [hνw]
              exact hlt_hold
            exact hν.2 m' w ⟨hltM', hltW'⟩
        · exact Finset.mem_erase.mpr ⟨hww', hwk⟩

/-- **Proposer-Optimality of Deferred Acceptance** (Gale & Shapley 1962; Roth & Sotomayor 1990,
Theorem 2.12): every proposer weakly prefers `daProposer P` to every stable matching. -/
theorem leM_daProposer [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (P : Market M W) {ν : Matching M W} (hν : P.IsStable ν) :
    P.LeM ν (daProposer P) := by
  intro m
  cases hνm : ν.toW m with
  | none => exact leM_none_bestOption P m (daFinalAvail P m)
  | some w =>
    have hw : w ∈ daFinalAvail P m :=
      mem_daStep_iterate_of_isStable P hν (Fintype.card M * Fintype.card W) m w hνm
    exact leM_some_bestOption P m hw

/-- **Receiver-Pessimality of Proposer-Proposing DA** (McVitie & Wilson 1971; Roth & Sotomayor
1990, Theorem 2.13): every receiver weakly prefers every stable matching to `daProposer P`. -/
theorem daProposer_leW [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (P : Market M W) {ν : Matching M W} (hν : P.IsStable ν) :
    P.LeW (daProposer P) ν :=
  P.leW_of_leM_of_isStable hν (leM_daProposer P hν)

/-- **Receiver-Optimality of Receiver-Proposing DA**: every receiver weakly prefers
`daReceiver P` to every stable matching. -/
theorem leW_daReceiver [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (P : Market M W) {ν : Matching M W} (hν : P.IsStable ν) :
    P.LeW ν (daReceiver P) := by
  have hν' : P.swap.IsStable ν.swap := (P.isStable_swap_iff ν).mpr hν
  exact leM_daProposer P.swap hν'

/-- **Proposer-Pessimality of Receiver-Proposing DA**: every proposer weakly prefers every stable
matching to `daReceiver P`. -/
theorem daReceiver_leM [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (P : Market M W) {ν : Matching M W} (hν : P.IsStable ν) :
    P.LeM (daReceiver P) ν := by
  have hν' : P.swap.IsStable ν.swap := (P.isStable_swap_iff ν).mpr hν
  exact daProposer_leW P.swap hν'

/-- **Blocking Lemma** (Gale & Sotomayor 1985; Hwang; Roth & Sotomayor 1990, Lemma 3.5):
Let `μ = daProposer P` and let `μ'` be any individually rational matching of `P`. If the set `S`
of proposers who strictly prefer `μ'` to `μ` is nonempty, then there exists a pair `(m, w)` that
blocks `μ'` such that `m ∉ S` and `w` is matched under `μ'` to some proposer in `S`. -/
theorem blocking_lemma [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (P : Market M W) {μ' : Matching M W} (hir : P.IndividuallyRational μ')
    (hne : {m : M | P.ltM m ((daProposer P).toW m) (μ'.toW m)}.Nonempty) :
    ∃ m w, ¬ P.ltM m ((daProposer P).toW m) (μ'.toW m) ∧
      (∃ m', P.ltM m' ((daProposer P).toW m') (μ'.toW m') ∧ μ'.toW m' = some w) ∧
      P.Blocks μ' m w := by
  classical
  set μ := daProposer P
  have hμ : P.IsStable μ := isStable_daProposer P
  set S : Finset M := Finset.univ.filter (fun m => P.ltM m (μ.toW m) (μ'.toW m))
  have hmemS : ∀ m, m ∈ S ↔ P.ltM m (μ.toW m) (μ'.toW m) := fun m => by simp [S]
  have hS_ne : S.Nonempty := by
    rcases hne with ⟨m, hm⟩
    exact ⟨m, (hmemS m).mpr hm⟩
  have hS_matched' : ∀ m ∈ S, ∃ w, μ'.toW m = some w := by
    intro m hm
    have hlt : P.ltM m (μ.toW m) (μ'.toW m) := (hmemS m).mp hm
    cases h : μ'.toW m with
    | none =>
      rw [h] at hlt
      exact absurd hlt ((P.not_ltM_iff_leM m).mpr (hμ.1.1 m))
    | some w => exact ⟨w, rfl⟩
  set T : Finset W := Finset.univ.filter (fun w => ∃ m ∈ S, μ'.toW m = some w)
  have hmemT : ∀ w, w ∈ T ↔ ∃ m ∈ S, μ'.toW m = some w := fun w => by simp [T]
  have hT_matched : ∀ w ∈ T, ∃ m, μ.toM w = some m ∧ P.ltW w (μ'.toM w) (some m) := by
    intro w hw
    rcases (hmemT w).mp hw with ⟨m₀, hm₀S, hm₀w⟩
    have hltM : P.ltM m₀ (μ.toW m₀) (some w) := by
      have h0 := (hmemS m₀).mp hm₀S
      rwa [hm₀w] at h0
    have hleW : P.leW w (some m₀) (μ.toM w) := by
      rw [← P.not_ltW_iff_leW w]
      intro hltW
      exact hμ.2 m₀ w ⟨hltM, hltW⟩
    have hneW : μ.toM w ≠ some m₀ := by
      intro heq
      have hμm₀ : μ.toW m₀ = some w := (μ.match_iff m₀ w).mpr heq
      rw [hμm₀] at hltM
      exact ((P.ltM_iff_leM_ne m₀).mp hltM).2 rfl
    have hltW : P.ltW w (some m₀) (μ.toM w) := (P.ltW_iff_leW_ne w).mpr ⟨hleW, Ne.symm hneW⟩
    have hμ'w : μ'.toM w = some m₀ := (μ'.match_iff m₀ w).mp hm₀w
    cases hμw : μ.toM w with
    | none =>
      rw [hμw] at hltW
      have hirW : P.leW w none (some m₀) := by simpa [hμ'w] using hir.2 w
      exact absurd hltW ((P.not_ltW_iff_leW w).mpr hirW)
    | some m =>
      refine ⟨m, rfl, ?_⟩
      rw [hμ'w]
      rw [hμw] at hltW
      exact hltW
  by_cases hcase : ∃ w ∈ T, ∃ m, μ.toM w = some m ∧ m ∉ S
  · -- Case 1: some w ∈ T is matched under μ to m ∉ S; then (m, w) blocks μ'.
    rcases hcase with ⟨w, hwT, m, hμw, hmNotS⟩
    rcases hT_matched w hwT with ⟨m', hμw', hltW⟩
    have hmm' : m = m' := Option.some.inj (hμw.symm.trans hμw')
    subst hmm'
    have hnotLt : ¬ P.ltM m (μ.toW m) (μ'.toW m) := fun hlt => hmNotS ((hmemS m).mpr hlt)
    have hμm : μ.toW m = some w := (μ.match_iff m w).mpr hμw
    have hleM : P.leM m (μ'.toW m) (some w) := by
      rw [← hμm]
      exact (P.not_ltM_iff_leM m).mp hnotLt
    rcases (hmemT w).mp hwT with ⟨m₀, hm₀S, hm₀w⟩
    have hneM : μ'.toW m ≠ some w := by
      intro heq
      have : m = m₀ := μ'.toW_inj heq hm₀w
      subst this
      exact hmNotS hm₀S
    have hltM : P.ltM m (μ'.toW m) (some w) := (P.ltM_iff_leM_ne m).mpr ⟨hleM, hneM⟩
    exact ⟨m, w, hnotLt, ⟨m₀, (hmemS m₀).mp hm₀S, hm₀w⟩, ⟨hltM, hltW⟩⟩
  · -- Case 2: μ maps T bijectively onto S.
    push Not at hcase
    have hcard_eq : S.card = T.card := by
      refine Finset.card_bij (fun m hm => Option.get (μ'.toW m) (by
        rcases hS_matched' m hm with ⟨w, hw⟩
        simp [hw])) ?_ ?_ ?_
      · intro m hm
        have hsome : μ'.toW m = some (Option.get (μ'.toW m) (by
            rcases hS_matched' m hm with ⟨w, hw⟩
            simp [hw])) := (Option.some_get _).symm
        exact (hmemT _).mpr ⟨m, hm, hsome⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        have h₁ : μ'.toW m₁ = some (Option.get (μ'.toW m₁) (by
            rcases hS_matched' m₁ hm₁ with ⟨w, hw⟩
            simp [hw])) := (Option.some_get _).symm
        have h₂ : μ'.toW m₂ = some (Option.get (μ'.toW m₂) (by
            rcases hS_matched' m₂ hm₂ with ⟨w, hw⟩
            simp [hw])) := (Option.some_get _).symm
        rw [heq] at h₁
        exact μ'.toW_inj h₁ h₂
      · intro w hw
        rcases (hmemT w).mp hw with ⟨m, hmS, hmw⟩
        refine ⟨m, hmS, ?_⟩
        simp [hmw]
    set img : Finset M := Finset.univ.filter (fun m => ∃ w ∈ T, μ.toM w = some m)
    have hmem_img : ∀ m, m ∈ img ↔ ∃ w ∈ T, μ.toM w = some m := fun m => by simp [img]
    have hsub_img : img ⊆ S := by
      intro m hm
      rcases (hmem_img m).mp hm with ⟨w, hwT, hmw⟩
      exact hcase w hwT m hmw
    have hcard_img : img.card = T.card := by
      refine Finset.card_bij (fun m hm => Option.get (μ.toW m) (by
        rcases (hmem_img m).mp hm with ⟨w, _, hmw⟩
        have hμm : μ.toW m = some w := (μ.match_iff m w).mpr hmw
        simp [hμm])) ?_ ?_ ?_
      · intro m hm
        rcases (hmem_img m).mp hm with ⟨w, hwT, hmw⟩
        have hμm : μ.toW m = some w := (μ.match_iff m w).mpr hmw
        simpa [hμm] using hwT
      · intro m₁ hm₁ m₂ hm₂ heq
        rcases (hmem_img m₁).mp hm₁ with ⟨w₁, _, hmw₁⟩
        rcases (hmem_img m₂).mp hm₂ with ⟨w₂, _, hmw₂⟩
        have hμm₁ : μ.toW m₁ = some w₁ := (μ.match_iff m₁ w₁).mpr hmw₁
        have hμm₂ : μ.toW m₂ = some w₂ := (μ.match_iff m₂ w₂).mpr hmw₂
        simp only [hμm₁, hμm₂, Option.get_some] at heq
        subst heq
        exact μ.toW_inj hμm₁ hμm₂
      · intro w hwT
        rcases hT_matched w hwT with ⟨m, hmw, _⟩
        refine ⟨m, (hmem_img m).mpr ⟨w, hwT, hmw⟩, ?_⟩
        have hμm : μ.toW m = some w := (μ.match_iff m w).mpr hmw
        simp [hμm]
    have himg_eq : img = S :=
      Finset.eq_of_subset_of_card_le hsub_img (by rw [hcard_img, hcard_eq])
    have hS_in_T : ∀ m ∈ S, ∃ w ∈ T, μ.toW m = some w := by
      intro m hmS
      rw [← himg_eq] at hmS
      rcases (hmem_img m).mp hmS with ⟨w, hwT, hmw⟩
      exact ⟨w, hwT, (μ.match_iff m w).mpr hmw⟩
    -- Consider the last step k < N where any proposer in S experiences a rejection.
    set N := Fintype.card M * Fintype.card W
    set rejSteps : Finset ℕ := (Finset.range N).filter (fun k =>
      ∃ m ∈ S, (daStep P)^[k + 1] initAvail m ≠ (daStep P)^[k] initAvail m)
    have hrej_ne : rejSteps.Nonempty := by
      rcases hS_ne with ⟨m₀, hm₀S⟩
      rcases hS_matched' m₀ hm₀S with ⟨w₀, hm₀w⟩
      have hlt₀ : P.ltM m₀ (μ.toW m₀) (some w₀) := by
        have h0 := (hmemS m₀).mp hm₀S
        rwa [hm₀w] at h0
      have hnotmem₀ : w₀ ∉ daFinalAvail P m₀ := not_mem_of_bestOption_lt P m₀ hlt₀
      rcases exists_rejection_step P N hnotmem₀ with ⟨j, hjN, hpropj, hholdj⟩
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, m₀, hm₀S, ?_⟩⟩
      rw [Function.iterate_succ_apply', daStep_apply]
      simp only [hpropj, hholdj, ↓reduceIte]
      intro heq
      have hmemj : w₀ ∈ (daStep P)^[j] initAvail m₀ := mem_of_bestOption_eq_some P m₀ hpropj
      have hnot : w₀ ∉ ((daStep P)^[j] initAvail m₀).erase w₀ := Finset.notMem_erase _ _
      rw [heq] at hnot
      exact hnot hmemj
    set k := rejSteps.max' hrej_ne
    have hk_mem : k ∈ rejSteps := Finset.max'_mem rejSteps hrej_ne
    have hk_lt : k < N := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
    rcases (Finset.mem_filter.mp hk_mem).2 with ⟨m₁, hm₁S, hm₁_change⟩
    have hS_stable_after : ∀ m ∈ S, ∀ j, k + 1 ≤ j → j ≤ N →
        (daStep P)^[j] initAvail m = (daStep P)^[k + 1] initAvail m := by
      intro m hmS j hkj hjN
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
      clear hkj
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep_lt : k + 1 + d < N := by omega
        have hnot_in : k + 1 + d ∉ rejSteps := by
          intro hmem
          have hle := Finset.le_max' rejSteps (k + 1 + d) hmem
          omega
        have hno_chg : (daStep P)^[k + 1 + d + 1] initAvail m =
            (daStep P)^[k + 1 + d] initAvail m := by
          by_contra hchg
          exact hnot_in (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hstep_lt, m, hmS, hchg⟩)
        rw [← Nat.add_assoc, hno_chg, ih (by omega)]
    have hS_final : ∀ m ∈ S, daFinalAvail P m = (daStep P)^[k + 1] initAvail m :=
      fun m hmS => hS_stable_after m hmS N (Nat.succ_le_of_lt hk_lt) (le_refl N)
    rcases hS_in_T m₁ hm₁S with ⟨wStar, hwStarT, hm₁wStar⟩
    have hm₁_prop_ne : bestOption P m₁ ((daStep P)^[k] initAvail m₁) ≠ some wStar := by
      rw [Function.iterate_succ_apply', daStep_apply] at hm₁_change
      cases hprop₁ : bestOption P m₁ ((daStep P)^[k] initAvail m₁) with
      | none => simp [hprop₁] at hm₁_change
      | some w₁ =>
        by_cases hhold₁ : hold P ((daStep P)^[k] initAvail) w₁ = some m₁
        · simp [hprop₁, hhold₁] at hm₁_change
        · intro heq
          have hw₁eq : w₁ = wStar := Option.some.inj heq
          subst w₁
          have hwStar_in : wStar ∈ daFinalAvail P m₁ := mem_of_bestOption_eq_some P m₁ hm₁wStar
          rw [hS_final m₁ hm₁S, Function.iterate_succ_apply', daStep_apply] at hwStar_in
          simp only [hprop₁, hhold₁, ↓reduceIte] at hwStar_in
          exact Finset.notMem_erase wStar _ hwStar_in
    rcases (hmemT wStar).mp hwStarT with ⟨m', hm'S, hm'wStar⟩
    have hm'_lt : P.ltM m' (μ.toW m') (some wStar) := by
      have h0 := (hmemS m').mp hm'S
      rwa [hm'wStar] at h0
    have hwStar_notmem : wStar ∉ (daStep P)^[k + 1] initAvail m' := by
      rw [← hS_final m' hm'S]
      exact not_mem_of_bestOption_lt P m' hm'_lt
    rcases exists_rejection_step P (k + 1) hwStar_notmem with ⟨j, hjk, hpropj, hholdj⟩
    have hle_j : P.leW wStar (some m') (hold P ((daStep P)^[j] initAvail) wStar) :=
      leW_some_hold P _ hpropj
    have hlt_j : P.ltW wStar (some m') (hold P ((daStep P)^[j] initAvail) wStar) :=
      (P.ltW_iff_leW_ne wStar).mpr ⟨hle_j, Ne.symm hholdj⟩
    have hmono_jk : P.leW wStar (hold P ((daStep P)^[j] initAvail) wStar)
        (hold P ((daStep P)^[k] initAvail) wStar) :=
      hold_iterate_mono P initAvail (Nat.lt_succ_iff.mp hjk) wStar
    have hlt_k : P.ltW wStar (some m') (hold P ((daStep P)^[k] initAvail) wStar) :=
      P.ltW_of_ltW_of_leW wStar hlt_j hmono_jk
    have hμ'wStar : μ'.toM wStar = some m' := (μ'.match_iff m' wStar).mp hm'wStar
    cases hhold_k : hold P ((daStep P)^[k] initAvail) wStar with
    | none =>
      rw [hhold_k] at hlt_k
      have hirW : P.leW wStar none (some m') := by simpa [hμ'wStar] using hir.2 wStar
      exact absurd hlt_k ((P.not_ltW_iff_leW wStar).mpr hirW)
    | some m₂ =>
      rw [hhold_k] at hlt_k
      have hm₂_prop : bestOption P m₂ ((daStep P)^[k] initAvail m₂) = some wStar :=
        bestOption_eq_some_of_hold_eq_some P _ hhold_k
      have hm₂_notS : m₂ ∉ S := by
        intro hm₂S
        have hkeep : (daStep P)^[k + 1] initAvail m₂ = (daStep P)^[k] initAvail m₂ := by
          rw [Function.iterate_succ_apply']
          exact daStep_eq_self_of_hold_eq_some P _ hhold_k
        have hm₂wStar : μ.toW m₂ = some wStar := by
          show bestOption P m₂ (daFinalAvail P m₂) = some wStar
          rw [hS_final m₂ hm₂S, hkeep, hm₂_prop]
        have hm₂_eq : m₂ = m₁ := μ.toW_inj hm₂wStar hm₁wStar
        subst hm₂_eq
        exact hm₁_prop_ne hm₂_prop
      have hnotLt : ¬ P.ltM m₂ (μ.toW m₂) (μ'.toW m₂) := fun hlt => hm₂_notS ((hmemS m₂).mpr hlt)
      have hle_μ'μ : P.leM m₂ (μ'.toW m₂) (μ.toW m₂) := (P.not_ltM_iff_leM m₂).mp hnotLt
      have hle_μw : P.leM m₂ (μ.toW m₂) (some wStar) := by
        rw [← hm₂_prop]
        exact bestOption_mono P m₂ (daStep_iterate_subset P initAvail (le_of_lt hk_lt) m₂)
      have hleM₂ : P.leM m₂ (μ'.toW m₂) (some wStar) := P.leM_trans m₂ hle_μ'μ hle_μw
      have hneM₂ : μ'.toW m₂ ≠ some wStar := by
        intro heq
        have : m₂ = m' := μ'.toW_inj heq hm'wStar
        subst this
        exact hm₂_notS hm'S
      have hltM₂ : P.ltM m₂ (μ'.toW m₂) (some wStar) :=
        (P.ltM_iff_leM_ne m₂).mpr ⟨hleM₂, hneM₂⟩
      have hltW₂ : P.ltW wStar (μ'.toM wStar) (some m₂) := by
        rwa [hμ'wStar]
      exact ⟨m₂, wStar, hnotLt, ⟨m', (hmemS m').mp hm'S, hm'wStar⟩, ⟨hltM₂, hltW₂⟩⟩

end DAAlgorithm

section RuralHospitals

variable {M W : Type*}

/-- **Rural Hospitals / Lone Wolf Theorem — Proposers** (McVitie & Wilson 1970; Gale & Sotomayor
1985; Roth 1986; Roth & Sotomayor 1990, Theorem 2.22): the `Finset` of matched proposers is
identical across all stable matchings of a finite market. -/
theorem matchedFinsetM_eq_of_isStable [Fintype M] [Fintype W]
    (P : Market M W) {μ ν : Matching M W} (hμ : P.IsStable μ) (hν : P.IsStable ν) :
    μ.matchedFinsetM = ν.matchedFinsetM := by
  classical
  suffices h : ∀ {η : Matching M W}, P.IsStable η →
      η.matchedFinsetM = (daProposer P).matchedFinsetM by
    exact (h hμ).trans (h hν).symm
  intro η hη
  have hsubM : η.matchedFinsetM ⊆ (daProposer P).matchedFinsetM := by
    intro m hm
    rw [Matching.mem_matchedFinsetM] at hm ⊢
    have hlt_none : P.ltM m none (η.toW m) :=
      (P.ltM_iff_leM_ne m).mpr ⟨hη.1.1 m, Ne.symm hm⟩
    have hlt_da : P.ltM m none ((daProposer P).toW m) :=
      P.ltM_of_ltM_of_leM m hlt_none (leM_daProposer P hη m)
    exact Ne.symm ((P.ltM_iff_leM_ne m).mp hlt_da).2
  have hsubW : (daProposer P).matchedFinsetW ⊆ η.matchedFinsetW := by
    intro w hw
    rw [Matching.mem_matchedFinsetW] at hw ⊢
    have hlt_none : P.ltW w none ((daProposer P).toM w) :=
      (P.ltW_iff_leW_ne w).mpr ⟨(isStable_daProposer P).1.2 w, Ne.symm hw⟩
    have hlt_η : P.ltW w none (η.toM w) :=
      P.ltW_of_ltW_of_leW w hlt_none (daProposer_leW P hη w)
    exact Ne.symm ((P.ltW_iff_leW_ne w).mp hlt_η).2
  have hcard : (daProposer P).matchedFinsetM.card ≤ η.matchedFinsetM.card := by
    calc
      (daProposer P).matchedFinsetM.card = (daProposer P).matchedFinsetW.card :=
        (daProposer P).card_matchedFinsetM_eq_card_matchedFinsetW
      _ ≤ η.matchedFinsetW.card := Finset.card_le_card hsubW
      _ = η.matchedFinsetM.card := η.card_matchedFinsetM_eq_card_matchedFinsetW.symm
  exact Finset.eq_of_subset_of_card_le hsubM hcard

/-- **Rural Hospitals / Lone Wolf Theorem — Receivers**: the `Finset` of matched receivers is
identical across all stable matchings of a finite market. -/
theorem matchedFinsetW_eq_of_isStable [Fintype M] [Fintype W]
    (P : Market M W) {μ ν : Matching M W} (hμ : P.IsStable μ) (hν : P.IsStable ν) :
    μ.matchedFinsetW = ν.matchedFinsetW := by
  exact matchedFinsetM_eq_of_isStable P.swap
    ((P.isStable_swap_iff μ).mpr hμ) ((P.isStable_swap_iff ν).mpr hν)

/-- Pointwise Rural Hospitals Theorem for proposers: a proposer is unmatched in one stable
matching if and only if they are unmatched in every stable matching. -/
theorem toW_eq_none_iff_of_isStable [Fintype M] [Fintype W]
    (P : Market M W) {μ ν : Matching M W} (hμ : P.IsStable μ) (hν : P.IsStable ν) (m : M) :
    μ.toW m = none ↔ ν.toW m = none := by
  have heq := matchedFinsetM_eq_of_isStable P hμ hν
  have hiff : m ∈ μ.matchedFinsetM ↔ m ∈ ν.matchedFinsetM := by rw [heq]
  simp only [Matching.mem_matchedFinsetM] at hiff
  exact not_iff_not.mp hiff

/-- Pointwise Rural Hospitals Theorem for receivers: a receiver is unmatched in one stable
matching if and only if they are unmatched in every stable matching. -/
theorem toM_eq_none_iff_of_isStable [Fintype M] [Fintype W]
    (P : Market M W) {μ ν : Matching M W} (hμ : P.IsStable μ) (hν : P.IsStable ν) (w : W) :
    μ.toM w = none ↔ ν.toM w = none :=
  toW_eq_none_iff_of_isStable P.swap
    ((P.isStable_swap_iff μ).mpr hμ) ((P.isStable_swap_iff ν).mpr hν) w

/-- Set-level Rural Hospitals Theorem for proposers. -/
theorem matchedM_eq_of_isStable [Fintype M] [Fintype W]
    (P : Market M W) {μ ν : Matching M W} (hμ : P.IsStable μ) (hν : P.IsStable ν) :
    μ.matchedM = ν.matchedM := by
  ext m
  exact not_congr (toW_eq_none_iff_of_isStable P hμ hν m)

/-- Set-level Rural Hospitals Theorem for receivers. -/
theorem matchedW_eq_of_isStable [Fintype M] [Fintype W]
    (P : Market M W) {μ ν : Matching M W} (hμ : P.IsStable μ) (hν : P.IsStable ν) :
    μ.matchedW = ν.matchedW := by
  ext w
  exact not_congr (toM_eq_none_iff_of_isStable P hμ hν w)

end RuralHospitals

end TruthMines.Core.GameTheory.StableMatching
