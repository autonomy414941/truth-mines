module

public import TruthMines.Results.FourRendezvous.MixedLevels

/-!
# Pricing by deadline

We now start with a jointly fast mandatory set and cheap omissions.
Give the third charge to triples approaching a failure. Omitting any
member of such a triple leaves a jointly fast set. It still survives
the short omissions, so the charge is entirely removed.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open TruthMines.Results.TripleRendezvous.Pricing

namespace TruthMines.Results.FourRendezvous.Cover

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {L : ℝ} {M B K D b W k H lo : ℕ} {u : Q → List α} {F G : Finset Q}

variable (g : Fee b 1 (B-(W+20*Fintype.card Q)) (mixedSkip A M K B D) L)

noncomputable def mixedFee (F : Finset Q) :=
  if F = ∅ then 0 else g.val (risk A M B F)

lemma mixed_zero (hd : B ≤ due A M F) : mixedFee g F = 0 := by
  unfold mixedFee
  split
  · rfl
  · exact g.cheap (by unfold risk; omega)

lemma mixed_far (hF : F.Nonempty) (hx : mixedFee g F < 2*L) :
    W+20*Fintype.card Q < due A M F := by
  rw [mixedFee,ite_eq_right hF.ne_empty] at hx
  by_contra! h
  exact hx.not_ge (g.full (by unfold risk; omega)).ge

lemma pays_mixed [Nonempty Q] (hs : A.IsSynchronizing)
    (hn : 4 ≤ Fintype.card Q) (hM : K+B ≤ M) (hu : Omits A (4*Fintype.card Q) M u)
    (gap : ∀ F, time A F ≤ K+4*Fintype.card Q → 4*Fintype.card Q < due A M F →
      B ≤ due A M F)
    (hF : F.Nonempty) (hc : F.card ≤ 3) (hk : far A F ≤ K)
    (hd : 20*Fintype.card Q < due A M F) :
    Pays A b D u (mixedFee g) (mixedFee g) F := by
  intro a ha
  have he' := (on_time (show [a].length < due A M F by simp; omega)).1
  simp only [mixedFee,ite_eq_right hF.ne_empty,ite_eq_right he'.ne_empty] at ha ⊢
  have hp := risk_pull hs hn M B F [a]
  simp only [List.length_singleton] at hp
  obtain ⟨hl,he⟩ := g.step hp ha
  have ht : due A M F < B := by
    by_contra! h
    have hr : risk A M B F = 0 := Nat.sub_eq_zero_of_le h
    rw [g.cheap (by omega),g.cheap (by omega)] at ha
    exact lt_irrefl _ ha
  have h3 : F.card = 3 := by
    by_contra h'
    have hh := small_time hs (Subset.refl F) (show F.card ≤ 2 by omega)
    exact ht.not_ge (gap F (by omega) (by omega))
  obtain ⟨x,hx,hdeg⟩ := mixed_many hs hn hM h3 hk ht he
  refine ⟨hl,A.mergeNeighbors M x,hdeg,?_⟩
  intro y hy
  have hl' := (hu y).1
  obtain ⟨_,h₁,h₂⟩ := miss hs hc hx ((hu y).2 x (A.mem_mergeNeighbors_symm.mp hy))
  have := due_pull hs hn M F (u y)
  have heq := mixed_zero g (gap (A.preimage F (u y)) (by omega) (by omega))
  unfold mixedFee at heq
  rw [heq,sub_zero]

lemma mixed_control [Nonempty Q] (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (hn : 4 ≤ Fintype.card Q) (hm : Mandatory A H G)
    (hu : Omits A (4*Fintype.card Q) M u)
    (hL : 0 < L) (hk : L ≤ 2^k) (hb : 0 < b)
    (hM : B+W+B ≤ M) (hr : time A G + H ≤ M)
    (hH : B+W+B+9*Fintype.card Q ≤ H)
    (hl : time A G + 5*Fintype.card Q ≤ lo) (hl' : 8*Fintype.card Q+1 ≤ lo)
    (hp : lo + 2*Fintype.card Q*D + b*(k+2) ≤ B)
    (hj : 1 + (Fintype.card Q + Fintype.card Q*D) + b*(k+2) + (W+20*Fintype.card Q) ≤ B) :
    ∃ c : Charges Q L, Prices L c.cost ∧
      Control A c W b D D (4*Fintype.card Q) (4*Fintype.card Q) u u := by
  obtain ⟨f⟩ := fee_exists hb hL hk (E := pairSkip A B D (4*Fintype.card Q))
    (lo := lo) (hi := B) (by
      have := pairSkip_bound (A := A) (B := B) (D := D) (h := 4*Fintype.card Q)
      omega)
  obtain ⟨g⟩ := fee_exists hb hL hk (E := mixedSkip A M (B+W) B D) (lo := 1)
    (hi := B-(W+20*Fintype.card Q)) (by
      have := mixedSkip_bound (A := A) (M := M) (K := B+W) (B := B) (D := D)
      omega)
  have hg (F : Finset Q) : 0 ≤ mixedFee g F ∧ mixedFee g F ≤ 2*L := by
    unfold mixedFee
    split
    · exact ⟨le_rfl,by positivity⟩
    · exact g.bounds _
  have hlo : 2*(4*Fintype.card Q)+1 ≤ lo := by omega
  let c := withGuard f hlo (mixedFee g) hg (by simp [mixedFee])
  have bounds (F : Finset Q) (hF : Eligible L c.cost F) (w : List α) (hw : w.length ≤ W) :
      (A.preimage F w).Nonempty ∧ (A.preimage F w).card ≤ 3 ∧
      far A (A.preimage F w) ≤ B+W ∧ 20*Fintype.card Q < due A M (A.preimage F w) := by
    obtain ⟨h₁,_,h₂⟩ := c.eligible_bounds hF
    have hd := mixed_far g hF.1 h₂
    have ht := on_time (show w.length < due A M F by omega)
    have hh : far A F ≤ B := by
      by_contra! h'
      exact h₁.not_ge (f.full h'.le).ge
    have := due_pull hs hn M F w
    exact ⟨ht.1,ht.2,(far_pull hs _ _).trans (Nat.add_le_add hh hw),by omega⟩
  have gap (F : Finset Q) (hf : time A F ≤ B+W+4*Fintype.card Q)
      (hd : 4*Fintype.card Q < due A M F) : B ≤ due A M F :=
    hm.gap hu hs hc hn hr le_rfl (by omega) hd
  have hu' := hu.mono (show B ≤ M by omega)
  refine ⟨c,⟨hL,fun _ => c.base,c.cost_empty,?_⟩,
    ⟨fun x => (hu x).1,fun x => (hu x).1,fun _ hF _ hw => (bounds _ hF _ hw).2.1,
      fun _ => pays_diam f hlo hs hu',fun _ => pays_min f hlo hs hu',?_⟩⟩
  · intro x
    obtain ⟨y,hy⟩ := hm.nonempty
    obtain ⟨w,hw,he⟩ := A.exists_word_le_pred_card hc x y
    have ht := hm w (by omega)
    refine ⟨_,A.mem_preimage.mpr (he ▸ hy),ht.2,?_⟩
    rw [c.cost_eq ht.1]
    have hd : B ≤ due A M (A.preimage G w) :=
      hm.deadline hu hs hn le_rfl (by omega)
    have hd' := (far_le_time hs _).trans (time_pull hs G w)
    have hn' := near_le_far A (A.preimage G w)
    change L + f.val (far A (A.preimage G w)) +
      f.val (near A (A.preimage G w)+4*Fintype.card Q) + mixedFee g (A.preimage G w) = L
    rw [f.cheap (by omega),f.cheap (by omega),mixed_zero g hd]
    simp
  · intro F hF w hw
    obtain ⟨hn',hc',hf',hd'⟩ := bounds F hF w hw
    exact pays_mixed g hs hn hM hu gap hn' hc' hf' hd'

end TruthMines.Results.FourRendezvous.Cover
