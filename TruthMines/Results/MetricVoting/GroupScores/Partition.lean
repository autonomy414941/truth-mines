module

public import TruthMines.Results.MetricVoting.GroupScores.Charges
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Partitions covering the support

The groups need only cover the support. All labels, including those outside
the union, remain in the ballots for purposes of computing the scores.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open Finset
open scoped Classical

variable {ι C : Type}

private theorem largest [DecidableEq ι] (s : ι → ℝ) (D : Finset ι) (m : ℕ) :
    ∃ I ⊆ D, I.card ≤ m ∧ (I.card < m → I = D) ∧
      ∀ i ∈ I, ∀ j ∈ D \ I, s j ≤ s i := by
  induction m generalizing D with
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | succ m ih =>
    rcases D.eq_empty_or_nonempty with rfl | hD
    · exact ⟨∅, by simp⟩
    obtain ⟨a, ha, hmax⟩ := D.exists_max_image s hD
    obtain ⟨I, hi, hcard, hall, hord⟩ := ih (D.erase a)
    have hn : a ∉ I := fun h => (mem_erase.mp (hi h)).1 rfl
    refine ⟨insert a I, insert_subset ha (hi.trans (erase_subset _ _)), ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hn]
      omega
    · rw [card_insert_of_notMem hn]
      intro h
      rw [hall (by omega), insert_erase ha]
    · intro i hit j hj
      obtain ⟨hjD, hn⟩ := mem_sdiff.mp hj
      rcases mem_insert.mp hit with rfl | hit
      · exact hmax j hjD
      · exact hord i hit j (mem_sdiff.mpr ⟨mem_erase.mpr
          ⟨fun h => hn (mem_insert.mpr (Or.inl h)), hjD⟩,
          fun h => hn (mem_insert.mpr (Or.inr h))⟩)

variable [Fintype C] {P : C → ℕ} {f : Tables} {D I : Finset (Finset C)}

/-- Hypotheses produced by inclusion-maximal maximizers. -/
structure Cover (p : Lottery C) (D : Finset (Finset C)) : Prop where
  disj : (D : Set (Finset C)).PairwiseDisjoint id
  pos : ∀ S ∈ D, 0 < mass p.prob S
  covers : ∀ i, 0 < p.prob i → ∃ S ∈ D, i ∈ S

variable {p : Lottery C}

private theorem Cover.sum (h : Cover p D) (g : C → ℝ)
    (hg : ∀ i, p.prob i = 0 → g i = 0) : ∑ S ∈ D, ∑ i ∈ S, g i = ∑ i, g i := by
  change ∑ S ∈ D, ∑ i ∈ id S, g i = _
  rw [← sum_biUnion h.disj]
  refine sum_subset (subset_univ _) ?_
  intro i _ hi
  exact hg i (le_antisymm (le_of_not_gt fun hpos =>
    hi (mem_biUnion.mpr (h.covers i hpos))) (p.nonneg i))

theorem Cover.total (h : Cover p D) : mass (mass p.prob) D = 1 :=
  (h.sum _ (fun _ hi => hi)).trans p.total

private theorem Cover.split (h : Cover p D) (hI : I ⊆ D) :
    mass (mass p.prob) (D \ I) + mass (mass p.prob) I = 1 :=
  (sum_sdiff hI).trans h.total

private theorem Cover.bound (h : Cover p D) (hI : I ⊆ D) :
    mass (mass p.prob) I ≤ 1 :=
  (mass_mono (mass_nonneg p.nonneg) hI).trans_eq h.total

private theorem fringe_le (h : Cover p D) (hI : I ⊆ D) {S : Finset C} (hS : S ∈ D \ I) :
    mass p.prob S ≤ 1 - mass (mass p.prob) I := by
  have hh := mass_mono (mass_nonneg p.nonneg) (singleton_subset_iff.mpr hS)
  rw [show mass (mass p.prob) {S} = mass p.prob S by simp [mass]] at hh
  linarith [h.split hI]

private def weights (p : Lottery C) (I : Finset (Finset C)) (w : Finset C → ℝ)
    (S : Finset C) : ℝ := if S ∈ I then w S else smallWeight (mass p.prob S)

private theorem weights_nonneg (h : Cover p D) (w : Finset C → ℝ)
    (hw : ∀ S ∈ I, 0 ≤ w S) (S : Finset C) (hs : S ∈ D) :
    0 ≤ weights p I w S := by
  unfold weights
  split
  · exact hw _ ‹_›
  · exact (small_pos (h.pos _ hs)).le

private theorem decompose (h : Cover p D) (hI : I ⊆ D) (w : Finset C → ℝ)
    (hf : f.Checks) (hP : Function.Injective P) :
    ∑ S ∈ D, weights p I w S * f.score p.prob P S =
      -f.J 1 + (∑ S ∈ I, f.excess p.prob P S (w S)) +
        ∑ S ∈ D \ I, f.excess p.prob P S (smallWeight (mass p.prob S)) := by
  have hbase : ∑ S ∈ D, value (-f.J) p.prob P S = -f.J 1 := by
    refine (h.sum (fun i => inc (-f.J) (rank p.prob P i) (p.prob i)) ?_).trans ?_
    · intro i hi
      simp [hi, inc]
    · rw [← value, total_value hP]
      simp [hf.partition.J0]
  have hi : ∑ S ∈ D, f.excess p.prob P S (weights p I w S) =
      (∑ S ∈ I, f.excess p.prob P S (w S)) +
        ∑ S ∈ D \ I, f.excess p.prob P S (smallWeight (mass p.prob S)) := by
    rw [← sum_sdiff hI, add_comm]
    congr 1
    · exact sum_congr rfl fun S hs => by rw [weights, ite_eq_left hs]
    · exact sum_congr rfl fun S hs => by rw [weights, ite_eq_right (mem_sdiff.mp hs).2]
  rw [add_assoc, ← hi]
  unfold Tables.excess
  rw [sum_sub_distrib, hbase]
  abel

/-- All the small groups together can incur only one leader charge. -/
private theorem fringe (h : Cover p D) (hf : f.Checks) (hP : Function.Injective P)
    (hs : ∀ S ∈ D \ I, mass p.prob S ≤ 1/4) :
    ∃ u : ℝ, (u = 0 ∨ ∃ S ∈ D \ I, right p.prob P S < 1 ∧ u = mass p.prob S) ∧
      ∑ S ∈ D \ I, f.excess p.prob P S (smallWeight (mass p.prob S)) ≤ f.h u := by
  have hsmall (S : Finset C) (hS : S ∈ D \ I) :=
    small_excess p hP hf (h.pos S (mem_sdiff.mp hS).1) (hs S hS)
  by_cases hlead : ∃ S ∈ D \ I, right p.prob P S < 1
  · obtain ⟨S, hS, hlt⟩ := hlead
    refine ⟨mass p.prob S, Or.inr ⟨S, hS, hlt, rfl⟩, ?_⟩
    rw [← sum_erase_add _ _ hS]
    refine add_le_of_nonpos_of_le (sum_nonpos ?_) ?_
    · intro T ht
      obtain ⟨hne, ht⟩ := mem_erase.mp ht
      have hh := hsmall T ht
      have hd : Disjoint S T := h.disj (mem_sdiff.mp hS).1 (mem_sdiff.mp ht).1 (Ne.symm hne)
      rwa [ite_eq_left (one_leader hP p hd hlt)] at hh
    · simpa only [ite_eq_right hlt.ne] using hsmall S hS
  · refine ⟨0, Or.inl rfl, ?_⟩
    rw [hf.partition.h0]
    refine sum_nonpos fun S hS => ?_
    have he := (right_le_one p P S).eq_or_lt.resolve_right (fun hlt => hlead ⟨S,hS,hlt⟩)
    simpa only [ite_eq_left he] using hsmall S hS

/-- A common set of weights for all possible ballots. -/
def Payable (f : Tables) (p : Lottery C) (D : Finset (Finset C)) : Prop :=
  ∃ w : Finset C → ℝ, (∀ S ∈ D, 0 ≤ w S) ∧ (∃ S ∈ D, 0 < w S) ∧
    ∀ P : C → ℕ, Function.Injective P → ∑ S ∈ D, w S * f.score p.prob P S ≤ 0

private theorem large_group (h : Cover p D) (hf : f.Checks) (A : Finset C) (ha : A ∈ D)
    (hbig : 4/5 ≤ mass p.prob A) : Payable f p D := by
  have hi := singleton_subset_iff.mpr ha
  have hs (S : Finset C) (hS : S ∈ D \ {A}) : mass p.prob S ≤ 1/4 := by
    have hh := fringe_le h hi hS
    rw [show mass (mass p.prob) {A} = mass p.prob A by simp [mass]] at hh
    linarith
  refine ⟨weights p {A} (fun _ => cap), weights_nonneg h _ (fun _ _ => cap_pos.le),
    ⟨A, ha, by simpa [weights] using cap_pos⟩, ?_⟩
  intro P hP
  rw [decompose h hi _ hf hP, sum_singleton]
  have hl := large_excess p hP hf hbig
  obtain ⟨u, hu, he⟩ := fringe h hf hP hs
  have hcharge : f.h u ≤ cap * f.T (right p.prob P A) := by
    rcases hu with rfl | ⟨S, hS, hlt, rfl⟩
    · have h0 : 0 ≤ right p.prob P A :=
        (sub_nonneg.mpr (mass_le_one p A)).trans (le_right p P A)
      rw [hf.partition.h0]
      exact mul_nonneg cap_pos.le (hf.T0.symm.trans_le (hf.monoT h0))
    · obtain ⟨hSD, hn⟩ := mem_sdiff.mp hS
      have hd : Disjoint S A := h.disj hSD ha (fun e => hn (mem_singleton.mpr e))
      rw [one_leader hP p hd hlt]
      exact (hf.partition.hmono (hs S hS)).trans hf.partition.h_le
  linarith only [hl, he, hcharge]

private theorem remaining_small (h : Cover p D) (hi : I ⊆ D)
    (hall : I.card < 3 → I = D)
    (hord : ∀ i ∈ I, ∀ j ∈ D \ I, mass p.prob j ≤ mass p.prob i)
    (S : Finset C) (hS : S ∈ D \ I) : mass p.prob S ≤ 1/4 := by
  have hc : 3 ≤ I.card := le_of_not_gt fun hlt =>
    (mem_sdiff.mp hS).2 ((hall hlt).symm ▸ (mem_sdiff.mp hS).1)
  have he : 3 * mass p.prob S ≤ mass (mass p.prob) I := calc
    _ ≤ (I.card : ℝ) * mass p.prob S := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hc) (mass_nonneg p.nonneg _)
    _ = ∑ _ ∈ I, mass p.prob S := by simp
    _ ≤ _ := sum_le_sum fun i hit => hord i hit S hS
  linarith [fringe_le h hi hS]

/-- At most three groups remain after using the small-group baseline. -/
theorem partition_weights (h : Cover p D) (hf : f.Checks) : Payable f p D := by
  by_cases hlarge : ∃ A ∈ D, 4/5 ≤ mass p.prob A
  · obtain ⟨A, ha, hbig⟩ := hlarge
    exact large_group h hf A ha hbig
  obtain ⟨I, hi, hcard, hall, hord⟩ := largest (mass p.prob) D 3
  have hs := remaining_small h hi hall hord
  have hsize (S : Finset C) (hS : S ∈ I) : 0 < mass p.prob S ∧ mass p.prob S < 4/5 :=
    ⟨h.pos _ (hi hS), lt_of_not_ge (fun hh => hlarge ⟨S,hi hS,hh⟩)⟩
  have hne (S : Finset C) (hS : S ∈ I) : S.Nonempty := by
    have hh := (hsize S hS).1
    exact nonempty_iff_ne_empty.mpr fun he => by simp [he, mass] at hh
  have hd : (I : Set (Finset C)).PairwiseDisjoint id := Set.Pairwise.mono hi h.disj
  obtain ⟨K, w, hk, hk', hw, test⟩ := hf.partition.boxes I (mass p.prob) hcard
    hsize (h.bound hi) (fun hlt => by rw [hall hlt, h.total])
  have hstrict (P : C → ℕ) (hP : Function.Injective P) :
      ∑ S ∈ D, weights p I w S * f.score p.prob P S < 0 := by
    rw [decompose h hi _ hf hP]
    have he := distinguished_excess p hP hf I hne hd hk hk' w (fun S hS => (hw S hS).2)
    obtain ⟨u, hu, hv⟩ := fringe h hf hP hs
    have hu' : 0 ≤ u ∧ u ≤ 1/4 ∧ u ≤ 1 - mass (mass p.prob) I ∧
        (∀ S ∈ I, u ≤ mass p.prob S) ∧ (∀ S ∈ I, right p.prob P S < 1 → u = 0) := by
      rcases hu with rfl | ⟨B, hb, hlt, rfl⟩
      · exact ⟨le_rfl, by norm_num, sub_nonneg.mpr (h.bound hi),
          fun S _ => mass_nonneg p.nonneg S, fun _ _ _ => rfl⟩
      · refine ⟨mass_nonneg p.nonneg _, hs B hb, fringe_le h hi hb,
          fun S hS => hord S hS B hb, ?_⟩
        intro S hS hh
        obtain ⟨hbD, hn⟩ := mem_sdiff.mp hb
        have hbs : Disjoint B S := h.disj hbD (hi hS) (fun e => hn (e.symm ▸ hS))
        exact (hh.ne (one_leader hP p hbs hlt)).elim
    have hlead (S : Finset C) (hS : S ∈ I) (T : Finset C) (hT : T ∈ I)
        (hs : right p.prob P S < 1) (ht : right p.prob P T < 1) : S = T :=
      by_contra fun hn => ht.ne (one_leader hP p (hd hS hT hn) hs)
    have ht := test (left p.prob P) (right p.prob P) (keyOf P) u (key_inj hP hne hd)
      (fun S _ => ⟨left_nonneg p P S, left_le p P S, le_right p P S, right_le_one p P S⟩)
      hlead hu'.1 hu'.2.1 hu'.2.2.1 hu'.2.2.2.1 hu'.2.2.2.2
    exact lt_of_le_of_lt (add_le_add (add_le_add_right he _) hv) ht
  have hn := weights_nonneg h w (I := I) (fun S hs => (hw S hs).1)
  refine ⟨weights p I w, hn, ?_, fun P hP => (hstrict P hP).le⟩
  by_contra hzero
  let e := Fintype.equivFin C
  have hh := hstrict (fun i => (e i).val) (Fin.val_injective.comp e.injective)
  refine hh.not_ge (sum_nonneg fun S hS => ?_)
  rw [le_antisymm (le_of_not_gt (fun hpos => hzero ⟨S,hS,hpos⟩)) (hn S hS), zero_mul]

end TruthMines.MetricVoting.GroupScores
