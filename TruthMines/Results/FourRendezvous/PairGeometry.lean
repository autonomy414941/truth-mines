module

public import TruthMines.Results.TripleRendezvous.Cells

/-!
# Pair times inside a cell

The diameter of a cell and (for triples) the minimum pair time can
increase by at most one under a one-letter pullback. One can choose
an endpoint of a diameter pair so that missing it leaves just a
minimum pair or a singleton.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open TruthMines.Results.TripleRendezvous.Pricing

namespace TruthMines.Results.FourRendezvous.Cover

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {F G : Finset Q} {x y : Q}

noncomputable def far (A : Automaton Q α) (F : Finset Q) :=
  F.offDiag.sup fun e => time A {e.1,e.2}

noncomputable def near (A : Automaton Q α) (F : Finset Q) : ℕ :=
  if F.card = 3 then sInf ((fun e : Q × Q => time A {e.1,e.2}) '' (F.offDiag : Set (Q × Q)))
  else 0

omit [Fintype Q] [DecidableEq Q] in
lemma time_mono (hs : A.IsSynchronizing) (h : F ⊆ G) : time A F ≤ time A G := by
  obtain ⟨w,z,hw,hz⟩ := realize hs G
  exact (time_le (fun x hx => hz x (h hx))).trans hw.le

omit [Fintype Q] in
lemma pair_le (A : Automaton Q α) (hx : x ∈ F) (hy : y ∈ F) :
    time A {x,y} ≤ far A F := by
  by_cases he : x = y
  · subst y; simp [time_singleton]
  exact le_sup (f := fun e : Q × Q => time A {e.1,e.2}) (show (x,y) ∈ F.offDiag from mem_offDiag.mpr ⟨hx,hy,he⟩)

omit [Fintype Q] in
lemma far_le_time (hs : A.IsSynchronizing) (F : Finset Q) : far A F ≤ time A F := by
  apply Finset.sup_le
  intro e he
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp he
  exact time_mono hs (by simp [insert_subset_iff,h₁,h₂])

omit [Fintype Q] in
lemma small_time (hs : A.IsSynchronizing) (h : G ⊆ F) (hc : G.card ≤ 2) :
    time A G ≤ far A F := by
  by_cases hz : G.Nonempty
  · have := card_pos.mpr hz
    rcases (show G.card = 1 ∨ G.card = 2 by omega) with he|he
    · obtain ⟨a,rfl⟩ := card_eq_one.mp he
      simp [time_singleton]
    obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp he
    exact pair_le A (h (by simp)) (h (by simp))
  · obtain ⟨w,z,hw⟩ := hs
    exact (time_le (w := []) (x := z) (fun x hx => (hz ⟨x,hx⟩).elim)).trans (Nat.zero_le _)

omit [Fintype Q] in
lemma near_le (A : Automaton Q α) (hx : x ∈ F) (hy : y ∈ F) (hne : x ≠ y) :
    near A F ≤ time A {x,y} := by
  unfold near; split
  · exact Nat.sInf_le ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hne⟩,rfl⟩
  · exact Nat.zero_le _

omit [Fintype Q] in
lemma min_pair (A : Automaton Q α) (hc : F.card = 3) :
    ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ time A {x,y} = near A F := by
  have hn : ((fun e : Q × Q => time A {e.1,e.2}) '' (F.offDiag : Set (Q × Q))).Nonempty := by
    obtain ⟨x,y,z,hxy,_,_,he⟩ := card_eq_three.mp hc
    exact ⟨_,(x,y),mem_offDiag.mpr ⟨by simp [he],by simp [he],hxy⟩,rfl⟩
  obtain ⟨e,he,hmin⟩ := Nat.sInf_mem hn
  obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp he
  exact ⟨_,h₁,_,h₂,hne,by simpa [near,hc] using hmin⟩

omit [Fintype Q] in
lemma near_le_far (A : Automaton Q α) (F : Finset Q) : near A F ≤ far A F := by
  by_cases he : F.card = 3
  · obtain ⟨x,hx,y,hy,_,hmin⟩ := min_pair A he
    rw [← hmin]
    exact pair_le A hx hy
  simp [near,he]

lemma far_pull (hs : A.IsSynchronizing) (F : Finset Q) (w : List α) :
    far A (A.preimage F w) ≤ far A F + w.length := by
  apply Finset.sup_le
  intro e he
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp he
  let G := ({A.eval e.1 w,A.eval e.2 w} : Finset Q)
  have h : ({e.1,e.2} : Finset Q) ⊆ A.preimage G w := by simp [insert_subset_iff,G]
  exact (time_mono hs h).trans ((time_pull hs G w).trans (Nat.add_le_add_right
    (pair_le A (A.mem_preimage.mp hx) (A.mem_preimage.mp hy)) _))

lemma near_pull_small (A : Automaton Q α) (w : List α)
    (h : #(Finset.image (fun z => A.eval z w) (A.preimage F w)) ≤ 2) :
    near A (A.preimage F w) ≤ w.length := by
  by_cases he : (A.preimage F w).card = 3
  · obtain ⟨x,hx,y,hy,hxy,heq⟩ := exists_ne_map_eq_of_card_image_lt (h.trans_lt
      (show 2 < (A.preimage F w).card by omega))
    refine (near_le A hx hy hxy).trans (time_le (x := A.eval y w) ?_)
    simp [heq]
  simp [near,he]

lemma near_pull (hs : A.IsSynchronizing) (hc : F.card ≤ 3) (w : List α) :
    near A (A.preimage F w) ≤ near A F + w.length := by
  let I := Finset.image (fun z => A.eval z w) (A.preimage F w)
  by_cases he : I.card ≤ 2
  · exact (near_pull_small A w he).trans (Nat.le_add_left _ _)
  have hsub : I ⊆ F := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact A.mem_preimage.mp hy
  have heq : I = F := eq_of_subset_of_card_le hsub (by omega)
  have he3 : F.card = 3 := by rw [heq] at he; omega
  obtain ⟨x,hx,y,hy,hxy,hmin⟩ := min_pair A he3
  obtain ⟨x',hx',he₁⟩ := Finset.mem_image.mp (show x ∈ I by rwa [heq])
  obtain ⟨y',hy',he₂⟩ := Finset.mem_image.mp (show y ∈ I by rwa [heq])
  have hn : x' ≠ y' := fun e => hxy (he₁.symm.trans ((congrArg (fun z => A.eval z w) e).trans he₂))
  have hs' : ({x',y'} : Finset Q) ⊆ A.preimage {x,y} w := by simp [insert_subset_iff,he₁,he₂]
  rw [← hmin]
  exact (near_le A hx' hy' hn).trans ((time_mono hs hs').trans (time_pull hs _ _))

/-- If one point is missing, at most two old points need to be merged. -/
lemma miss (hs : A.IsSynchronizing) (hc : F.card ≤ 3) (hx : x ∈ F) {w : List α}
    (hm : x ∉ A.image univ w) :
    near A (A.preimage F w) ≤ w.length ∧
    time A (A.preimage F w) ≤ time A (F.erase x) + w.length ∧
    time A (F.erase x) ≤ far A F := by
  have he : (F.erase x).card ≤ 2 := by rw [card_erase_of_mem hx]; omega
  have hmem (z : Q) (hz : z ∈ A.preimage F w) : A.eval z w ∈ F.erase x :=
    mem_erase.mpr ⟨fun h => hm (A.mem_image.mpr ⟨_,mem_univ _,h⟩), A.mem_preimage.mp hz⟩
  refine ⟨near_pull_small A w ((card_le_card ?_).trans he),
    (time_mono hs ?_).trans (time_pull hs _ _),small_time hs (erase_subset _ _) he⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact hmem _ hz
  · intro z hz
    exact A.mem_preimage.mpr (hmem z hz)

omit [Fintype Q] in
lemma far_endpoint (hs : A.IsSynchronizing) (hc : F.card ≤ 3) (hp : 0 < far A F) :
    ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ time A {x,y} = far A F ∧ time A (F.erase x) ≤ near A F := by
  obtain ⟨⟨x,y⟩,he,hmax⟩ := exists_mem_eq_sup F.offDiag
    (let ⟨e,he,_⟩ := Finset.lt_sup_iff.mp hp; ⟨e,he⟩) (fun e => time A {e.1,e.2})
  obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp he
  change x ∈ F at hx
  change y ∈ F at hy
  change x ≠ y at hxy
  change far A F = time A {x,y} at hmax
  by_cases ht : F.card = 3
  · obtain ⟨a,ha,b,hb,hab,hmin⟩ := min_pair A ht
    have leave (z : Q) (hz : z ∈ F) (hne : z ∉ ({a,b} : Finset Q)) :
        time A (F.erase z) ≤ near A F := by
      have hh : ({a,b} : Finset Q) ⊆ F.erase z := by
        simp at hne
        simp [insert_subset_iff,ha,hb,Ne.symm hne.1,Ne.symm hne.2]
      rw [← eq_of_subset_of_card_le hh (by rw [card_erase_of_mem hz,card_pair hab,ht]),
        hmin]
    by_cases h₁ : x ∈ ({a,b} : Finset Q)
    · by_cases h₂ : y ∈ ({a,b} : Finset Q)
      · have heq : ({x,y} : Finset Q) = {a,b} :=
          eq_of_subset_of_card_le (by simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨h₁,h₂⟩)
            (by rw [card_pair hxy,card_pair hab])
        refine ⟨x,hx,y,hy,hxy,hmax.symm,?_⟩
        rw [← hmin,← heq,← hmax]
        exact small_time hs (erase_subset _ _) (by rw [card_erase_of_mem hx,ht])
      · refine ⟨y,hy,x,hx,hxy.symm,?_,leave y hy h₂⟩
        rw [pair_comm,hmax]
    exact ⟨x,hx,y,hy,hxy,hmax.symm,leave x hx h₁⟩
  have h₂ : F.card = 2 := by
    have hh := card_le_card (show ({x,y} : Finset Q) ⊆ F by simp [insert_subset_iff,hx,hy])
    rw [card_pair hxy] at hh
    omega
  obtain ⟨z,hz⟩ := card_eq_one.mp (show (F.erase x).card = 1 by rw [card_erase_of_mem hx,h₂])
  exact ⟨x,hx,y,hy,hxy,hmax.symm,by simp [hz,time_singleton]⟩

end TruthMines.Results.FourRendezvous.Cover
