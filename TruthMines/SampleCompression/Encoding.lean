module

public import TruthMines.SampleCompression.Scheme
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Sending landmarks and an unordered multiset of updates

The decoder may use one set of records to specify a prediction rule and a
multiset of records for feedback. The transmitted kernel is their union.
An arbitrary subset of this kernel identifies the first set, even when the
two roles overlap. Stars and bars counts all feedback multiplicities at once.
-/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.SampleCompression

variable {X : Type*}

private abbrev Tag (K : Sample X) (t : ℕ) :=
  ↥K.powerset × Sym (Option (↥K)) t

private theorem tag_card {K : Sample X} {k : ℕ} (hK : K.card ≤ k) (t : ℕ) :
    Fintype.card (Tag K t) ≤ Fintype.card (Fin (2 * k + t) → Bool) := by
  classical
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  unfold Tag
  rw [Fintype.card_prod, Fintype.card_coe, card_powerset,
    Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_coe]
  refine (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private def feedback (K : Sample X) {t : ℕ} (v : Sym (Option (↥K)) t) :
    Multiset (X × Bool) :=
  (v : Multiset (Option (↥K))).filterMap (fun x => x.map Subtype.val)

private theorem feedback_surj {K : Sample X} {t : ℕ} (B : Multiset (X × Bool))
    (hB : B.card ≤ t) (hmem : ∀ z ∈ B, z ∈ K) :
    ∃ v : Sym (Option (↥K)) t, feedback K v = B := by
  let val : {z // z ∈ B} → Option (↥K) := fun z => some ⟨z.val, hmem _ z.prop⟩
  let pad := Multiset.replicate (t - B.card) (none : Option (↥K))
  have sz : (B.attach.map val + pad).card = t := by
    simp only [Multiset.card_add, Multiset.card_map, Multiset.card_attach, pad,
      Multiset.card_replicate]
    omega
  have hn : pad.filterMap (fun x => x.map Subtype.val) = 0 := by
    simp only [Multiset.eq_zero_iff_forall_notMem, Multiset.mem_filterMap, pad,
      Multiset.mem_replicate]
    rintro z ⟨_, ⟨_, rfl⟩, h⟩
    cases h
  refine ⟨Sym.mk _ sz, ?_⟩
  change (B.attach.map val + pad).filterMap (fun x => x.map Subtype.val) = B
  rw [Multiset.filterMap_add, hn, add_zero, Multiset.filterMap_map]
  change B.attach.filterMap (some ∘ Subtype.val) = B
  rw [Multiset.filterMap_eq_map, Multiset.attach_map_val]

/-- Any fixed reconstruction procedure using at most `u` landmarks and `t`
updates with repetition has a code with kernel bound `u + t` and side budget
`2 * (u + t) + t`. Neither the feedback length nor a partition is free. -/
theorem encode_feedback {H : Set (X → Bool)} {u t : ℕ}
    (predict : Sample X → Multiset (X × Bool) → X → Bool)
    (cover : ∀ S, Realizable H S → ∃ U : Sample X, U ⊆ S ∧ U.card ≤ u ∧
      ∃ B : Multiset (X × Bool), (∀ z ∈ B, z ∈ S) ∧ B.card ≤ t ∧ Fits (predict U B) S) :
    HasScheme H (u + t) (2 * (u + t) + t) := by
  classical
  let code (K : Sample X) (hK : K.card ≤ u + t) :
      Tag K t ↪ (Fin (2 * (u + t) + t) → Bool) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (tag_card hK t))
  let run (K : Sample X) (a : Tag K t) := predict a.1.val (feedback K a.2)
  let decode : Message X (2 * (u + t) + t) → X → Bool := fun m =>
    if h : m.1.card ≤ u + t then
      Function.extend (code m.1 h) (run m.1) (fun _ _ => false) m.2
    else fun _ => false
  apply hasScheme_of_cover decode
  intro S h
  obtain ⟨U, hU, hsize, B, hB, hlen, hfit⟩ := cover S h
  let K := U ∪ B.toFinset
  have hK : K.card ≤ u + t :=
    (card_union_le _ _).trans (Nat.add_le_add hsize (B.toFinset_card_le.trans hlen))
  have hsub : K ⊆ S := union_subset hU fun z hz => hB z (Multiset.mem_toFinset.mp hz)
  obtain ⟨v, hv⟩ := feedback_surj (K := K) B hlen fun _ hz =>
    mem_union_right _ (Multiset.mem_toFinset.mpr hz)
  let tag : Tag K t := (⟨U, mem_powerset.mpr subset_union_left⟩, v)
  refine ⟨(K, code K hK tag), hsub, hK, ?_⟩
  simp only [decode, dite_eq_left hK, Function.Injective.extend_apply (code K hK).injective]
  change Fits (predict U (feedback K v)) S
  rwa [hv]

/-- If the updates are a set disjoint from the landmarks, one bit per
retained record identifies the partition. -/
theorem encode_split {H : Set (X → Bool)} {u t : ℕ}
    (predict : Sample X → Sample X → X → Bool)
    (cover : ∀ S, Realizable H S → ∃ U : Sample X, U ⊆ S ∧ U.card ≤ u ∧
      ∃ B : Sample X, B ⊆ S \ U ∧ B.card ≤ t ∧ Fits (predict U B) S) :
    HasScheme H (u + t) (u + t) := by
  let code (K : Sample X) (hK : K.card ≤ u + t) : ↥K.powerset ↪ (Fin (u + t) → Bool) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_coe, card_powerset, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) hK))
  let run (K : Sample X) (a : ↥K.powerset) := predict a.val (K \ a.val)
  let decode : Message X (u + t) → X → Bool := fun m =>
    if h : m.1.card ≤ u + t then
      Function.extend (code m.1 h) (run m.1) (fun _ _ => false) m.2
    else fun _ => false
  apply hasScheme_of_cover decode
  intro S hs
  obtain ⟨U, hU, hsize, B, hB, hlen, hfit⟩ := cover S hs
  let K := U ∪ B
  have hK : K.card ≤ u + t := (card_union_le _ _).trans (Nat.add_le_add hsize hlen)
  have hsub : K ⊆ S := union_subset hU (hB.trans sdiff_subset)
  have hd : Disjoint U B :=
    disjoint_left.mpr fun _ hu hb => (mem_sdiff.mp (hB hb)).2 hu
  let tag : ↥K.powerset := ⟨U, mem_powerset.mpr subset_union_left⟩
  refine ⟨(K, code K hK tag), hsub, hK, ?_⟩
  simp only [decode, dite_eq_left hK, Function.Injective.extend_apply (code K hK).injective]
  change Fits (predict U ((U ∪ B) \ U)) S
  rwa [union_sdiff_cancel_left hd]

end TruthMines.SampleCompression
