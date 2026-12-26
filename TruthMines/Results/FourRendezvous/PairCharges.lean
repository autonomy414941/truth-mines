module

public import TruthMines.Results.FourRendezvous.PairGeometry
public import TruthMines.Results.FourRendezvous.Charging

/-!
# Paying both pair charges

A common profile is applied to the diameter and to the minimum pair
time shifted by the prefix budget. The shift lets the minimum account
pay for what remains of the diameter after an omission.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open TruthMines.Results.TripleRendezvous.Pricing

namespace TruthMines.Results.FourRendezvous.Cover

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {L : ℝ} {D b h lo B : ℕ} {u : Q → List α} {F : Finset Q}

def Omits (A : Automaton Q α) (h B : ℕ) (u : Q → List α) :=
  ∀ x, (u x).length ≤ h ∧ ∀ y ∈ A.mergeNeighbors B x, y ∉ A.image univ (u x)

lemma Omits.mono {B' : ℕ} (hu : Omits A h B u) (hB : B' ≤ B) : Omits A h B' u :=
  fun x => ⟨(hu x).1,fun y hy => (hu x).2 y
    (A.mem_mergeNeighbors.mpr (A.areMergedWithin_mono hB (A.mem_mergeNeighbors.mp hy)))⟩

noncomputable def lowTimes (A : Automaton Q α) (B D : ℕ) : Finset ℕ :=
  univ.biUnion fun x : Q => if A.mergeDeg B x < D then
    (A.mergeNeighbors B x).image (fun y => time A {x,y}) else ∅

noncomputable def pairSkip (A : Automaton Q α) (B D h : ℕ) :=
  lowTimes A B D ∪ (lowTimes A B D).image (· + h)

lemma pairSkip_bound : #(pairSkip A B D h) ≤ 2 * Fintype.card Q * D := by
  have he : #(lowTimes A B D) ≤ Fintype.card Q * D := by
    refine card_biUnion_le.trans ?_
    rw [← card_univ (α := Q)]
    apply sum_le_card_nsmul
    intro x _
    split
    · exact card_image_le.trans (le_of_lt (by assumption : A.mergeDeg B x < D))
    · simp
  rw [mul_assoc,two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add he (card_image_le.trans he))

lemma low_time (hs : A.IsSynchronizing) {x y : Q} (hne : x ≠ y)
    (ht : time A {x,y} ≤ B) (hd : A.mergeDeg B x < D) :
    time A {x,y} ∈ lowTimes A B D := by
  refine mem_biUnion.mpr ⟨x, mem_univ _, ?_⟩
  rw [ite_eq_left hd]
  exact Finset.mem_image.mpr ⟨y, A.mem_mergeNeighbors.mpr
    (edge hs ht (by simp) (by simp) hne), rfl⟩

variable (f : Fee b lo B (pairSkip A B D h) L) (hh : 2*h+1 ≤ lo)

noncomputable def diamFee (F : Finset Q) := f.val (far A F)
noncomputable def minFee (F : Finset Q) := f.val (near A F + h)

include hh in
lemma pays_diam (hs : A.IsSynchronizing) (hu : Omits A h B u) (hc : F.card ≤ 3) :
    Pays A b D u (diamFee f) (diamFee f + minFee f) F := by
  intro a ha
  unfold diamFee at ha ⊢
  obtain ⟨hr,he⟩ := f.step (far_pull hs F [a]) ha
  have hp : 0 < far A F := by
    by_contra! h'
    have h₁ := far_pull hs F [a]
    simp only [List.length_singleton] at h₁
    rw [f.cheap (by omega),f.cheap (by omega)] at ha
    exact lt_irrefl _ ha
  obtain ⟨x,hx,y,_,hne,ht,hl⟩ := far_endpoint hs hc hp
  have hb : far A F < B := by
    by_contra! h'
    rw [f.full h'] at ha
    exact ha.not_ge (f.bounds _).2
  have hd : D ≤ A.mergeDeg B x := by
    by_contra! hd
    exact he (mem_union_left _ (ht ▸ low_time hs hne (ht.le.trans hb.le) hd))
  refine ⟨hr,A.mergeNeighbors B x,hd,?_⟩
  intro z hz
  obtain ⟨hn,ht',_⟩ := miss hs hc hx ((hu z).2 _ (A.mem_mergeNeighbors_symm.mp hz))
  have hz' := (hu z).1
  have hf := (far_le_time hs _).trans ht'
  have hl' := f.mono (show far A (A.preimage F (u z)) ≤ near A F + h by omega)
  simp only [Pi.add_apply,minFee,f.cheap (show near A (A.preimage F (u z)) + h ≤ lo by omega)]
  linarith

include hh in
lemma pays_min (hs : A.IsSynchronizing) (hu : Omits A h B u) (hc : F.card ≤ 3) :
    Pays A b D u (minFee f) (minFee f) F := by
  intro a ha
  unfold minFee at ha ⊢
  have hp := near_pull hs hc [a]
  simp only [List.length_singleton] at hp
  obtain ⟨hr,he⟩ := f.step (by omega) ha
  have ht : F.card = 3 := by
    by_contra ht
    have hz : near A F = 0 := by simp [near,ht]
    rw [f.cheap (by omega),f.cheap (by omega)] at ha
    exact lt_irrefl _ ha
  obtain ⟨x,hx,y,_,hne,ht'⟩ := min_pair A ht
  have hb : near A F + h < B := by
    by_contra! h'
    rw [f.full h'] at ha
    exact ha.not_ge (f.bounds _).2
  have hd : D ≤ A.mergeDeg B x := by
    by_contra! hd
    exact he (mem_union_right _ (Finset.mem_image.mpr
      ⟨_,low_time hs hne (show time A {x,y} ≤ B by omega) hd,congrArg (· + h) ht'⟩))
  refine ⟨hr,A.mergeNeighbors B x,hd,?_⟩
  intro z hz
  have hn := (miss hs hc hx ((hu z).2 _ (A.mem_mergeNeighbors_symm.mp hz))).1
  have hz' := (hu z).1
  rw [f.cheap (show near A (A.preimage F (u z)) + h ≤ lo by omega),sub_zero]

end TruthMines.Results.FourRendezvous.Cover
