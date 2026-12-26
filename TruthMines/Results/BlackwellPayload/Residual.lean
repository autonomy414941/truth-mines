module

public import TruthMines.Results.BlackwellPayload.Slots

/-!
# Counting the residual ambiguity

The two sets of eligible positions are disjoint. The receiver
subtracts its own marks from the announced union of marks.
Only a k-subset of the remaining eligible positions and a
short index are needed to identify the opposite message.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Payload

open Finset Filter Real
open scoped Classical
variable {n m j k : ℕ}

def degree (n m j k : ℕ) := (m-j+k).choose k * count n j k

namespace Slots

variable (q : Slots n j k) (U V : SetOf n)

def Edge (a b : Msg n m) :=
  block a ∪ block b = U ∧ q.marks U a ∪ q.marks U b = V

theorem flip {a b : Msg n m} (h : q.Edge U V a b) : q.Edge U V b a :=
  ⟨(union_comm ..).trans h.1,(union_comm ..).trans h.2⟩

private theorem contained {a b : Msg n m} (h : q.Edge U V a b) :
    spare U b ⊆ block a := by
  rw [spare,← h.1,union_comm,union_sdiff_left]
  exact sdiff_subset

private theorem distinguish {a b : Msg n m} (h : q.Edge U V a b) :
    V \ q.marks U a = q.marks U b := by
  rw [← h.2,union_sdiff_left]
  ext i
  constructor
  · exact fun hi ↦ (mem_sdiff.mp hi).1
  intro hi
  refine mem_sdiff.mpr ⟨hi,fun ha ↦ ?_⟩
  exact (mem_sdiff.mp (q.sub U a ha)).2 (q.contained U V h (q.sub U b hi))

def neighbors (a : Msg n m) := univ.filter fun b ↦ q.Edge U V a b

@[simp] theorem neighbor {a b : Msg n m} : b ∈ q.neighbors U V a ↔ q.Edge U V a b := by
  simp [neighbors]

private theorem decode {a b c : Msg n m} (hu : U.card = m+j)
    (hb : q.Edge U V a b) (hc : q.Edge U V a c)
    (he : q.rest U b = q.rest U c) (hi : q.index U b = q.index U c) : b = c := by
  have hb' : block b ⊆ U := hb.1 ▸ subset_union_right
  have hc' : block c ⊆ U := hc.1 ▸ subset_union_right
  have hs : spare U b = spare U c := by
    rw [← q.recover U (amount hu hb'),← q.recover U (amount hu hc'),
      ← q.distinguish U V hb,← q.distinguish U V hc,he]
  have hx : block b = block c := by
    have hh := congrArg (fun s ↦ U \ s) hs
    simpa [spare,inter_eq_right.mpr hb',inter_eq_right.mpr hc'] using hh
  refine Prod.ext (Subtype.ext hx) (q.unique _ (amount hu hb') _ _ ?_ ?_)
  · unfold rest at he
    rwa [← hs] at he
  unfold index at hi
  rwa [← hs] at hi

theorem list_bound (hu : U.card = m+j) (hj : j ≤ m) (hk : k ≤ j) (a : Msg n m) :
    (q.neighbors U V a).card ≤ degree n m j k := by
  let W := block a \ (V \ q.marks U a)
  rcases (q.neighbors U V a).eq_empty_or_nonempty with h|⟨b,hb⟩
  · rw [h,card_empty]; exact Nat.zero_le _
  have h := (q.neighbor U V).mp hb
  have hw : W.card = m-j+k := by
    have hh : q.marks U b ⊆ block a := (q.sub U b).trans (q.contained U V h)
    unfold W
    rw [q.distinguish U V h,card_sdiff_of_subset hh,size,q.mark_count U
      (amount hu (show block b ⊆ U from h.1 ▸ subset_union_right))]
    omega
  let R := W.powersetCard k ×ˢ (univ : Finset (Fin (count n j k)))
  let f := fun b : Msg n m ↦ (q.rest U b, q.index U b)
  have he : R.card = degree n m j k := by
    simp only [R,card_product,card_powersetCard,hw,card_univ,Fintype.card_fin,degree]
  rw [← he]
  apply card_le_card_of_injOn f
  · intro c hc
    have hh := (q.neighbor U V).mp hc
    have hs := amount hu (show block c ⊆ U from hh.1 ▸ subset_union_right)
    obtain ⟨h₀,h₁⟩ := q.good _ hs c.2
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨?_,h₁⟩,mem_univ _⟩
    intro i hi
    have hi' : i ∈ q.rest U c := hi
    unfold W
    rw [q.distinguish U V hh]
    exact mem_sdiff.mpr ⟨q.contained U V hh (h₀ hi'),fun h' ↦ (mem_sdiff.mp h').2 hi'⟩
  intro b hb c hc he
  exact q.decode U V hu ((q.neighbor U V).mp hb) ((q.neighbor U V).mp hc)
    (congrArg Prod.fst he) (congrArg Prod.snd he)

end Slots


end TruthMines.BMC.Payload
