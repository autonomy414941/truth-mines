module

public import TruthMines.Results.FourRendezvous.JointLevels

/-!
# Charging joint merging time

This third fee is used twice, first with triple markers for the pair
charges, then with cheaper words obtained from an unavoidable cell.
In both cases double markers suffice for the joint charge.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open TruthMines.Results.TripleRendezvous.Pricing

namespace TruthMines.Results.FourRendezvous.Cover

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {L : ℝ} {D E b h B J W T k : ℕ} {u v : Q → List α} {F : Finset Q}

variable (g : Fee b (B+W+Fintype.card Q+1) J (jointSkip A v E) L)

noncomputable def jointFee (F : Finset Q) := g.val (time A F)

lemma pays_joint (hv : Marks A v) (hs : A.IsSynchronizing) (hf : NoFour A T)
    (ht : J + W + Fintype.card Q ≤ T)
    (hc : F.card ≤ 3) (hd : far A F ≤ B+W) (hm : time A F ≤ J+W) :
    Pays A b E v (jointFee g) (jointFee g) F := by
  intro a ha
  unfold jointFee at ha ⊢
  obtain ⟨hl,he⟩ := g.step (time_pull hs F [a]) ha
  have hc' : F.card = 3 := by
    by_contra h'
    have h₁ := small_time hs (Subset.refl F) (show F.card ≤ 2 by omega)
    have h₂ := time_pull hs F [a]
    simp only [List.length_singleton] at h₂
    rw [g.cheap (by omega),g.cheap (by omega)] at ha
    exact lt_irrefl _ ha
  obtain ⟨y,hy,hp⟩ := joint_many hv hs hf (by omega) hc' he
  refine ⟨hl,_,hp,fun x hx => ?_⟩
  have hm' := miss hs hc hy (mem_filter.mp hx).2
  have := (hv x).1
  rw [g.cheap (show time A (A.preimage F (v x)) ≤ B+W+Fintype.card Q+1 by omega),sub_zero]

lemma joint_erase (hv : Marks A v) (hs : A.IsSynchronizing) (hf : NoFour A T)
    (ht : J + W + Fintype.card Q ≤ T)
    (hc : F.card ≤ 3) (hd : far A F ≤ B) (hm : time A F ≤ J)
    (hp : 0 < jointFee g F) : ∃ x, jointFee g (A.preimage F (v x)) = 0 := by
  have hc' : F.card = 3 := by
    by_contra h'
    have h₁ := small_time hs (Subset.refl F) (show F.card ≤ 2 by omega)
    unfold jointFee at hp
    rw [g.cheap (by omega)] at hp
    exact lt_irrefl _ hp
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < F.card)
  obtain ⟨y,hy,hy'⟩ := hv.miss hs hf (by omega) hc' hx
  have h₁ := miss hs hc hy hy'
  have := (hv x).1
  exact ⟨x,g.cheap (by omega)⟩

lemma joint_grow (hs : A.IsSynchronizing) (hw : 2*W ≤ b) (F : Finset Q)
    (w : List α) (hl : w.length ≤ W) (a : α) :
    b * rise A (jointFee g) (A.preimage F w) a ≤ 2 * (1+jointFee g F) := by
  unfold rise jointFee
  by_cases he : g.val (time A (A.preimage F w)) < g.val (time A (A.preimage (A.preimage F w) [a]))
  · rw [max_eq_left (sub_nonneg.mpr he.le)]
    exact (g.step (time_pull hs _ [a]) he).1.trans (g.grow (time_pull hs F w) (by omega))
  rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt he)),mul_zero]
  linarith [(g.bounds (time A F)).1]

lemma joint_control (hs : A.IsSynchronizing) (hf : NoFour A T)
    (hu : Omits A h B u) (hv : Marks A v) (hL : 0 < L) (hk : L ≤ 2^k)
    (hb : 0 < b) (hw : 2*W ≤ b) (ht : J + W + Fintype.card Q ≤ T)
    (hp : 2*h+1 + 2*Fintype.card Q*D + b*(k+2) ≤ B)
    (hj : B+W+Fintype.card Q+1 + 2*Fintype.card Q*E^2 + b*(k+2) ≤ J) :
    ∃ c : Charges Q L, Prices L c.cost ∧ Control A c W b D E h (Fintype.card Q) u v ∧
      Initial A c W b v ∧ ∀ F, Eligible L c.cost F → time A F ≤ J := by
  obtain ⟨f⟩ := fee_exists hb hL hk (E := pairSkip A B D h) (lo := 2*h+1) (hi := B)
    (by have := pairSkip_bound (A := A) (B := B) (D := D) (h := h); omega)
  obtain ⟨g⟩ := fee_exists hb hL hk (E := jointSkip A v E)
    (lo := B+W+Fintype.card Q+1) (hi := J) (by
      have := jointSkip_bound (A := A) (v := v) (D := E); omega)
  obtain ⟨w,z,he⟩ := id hs
  have gz : jointFee g ∅ = 0 := g.cheap ((time_le (w := []) (x := z) (by simp)).trans
    (Nat.zero_le _))
  let c := withGuard f le_rfl (jointFee g) (fun _ => g.bounds _) gz
  have bounds (F : Finset Q) (hF : Eligible L c.cost F) : far A F ≤ B ∧ time A F ≤ J := by
    obtain ⟨h₁,_,h₂⟩ := c.eligible_bounds hF
    constructor
    · by_contra! h'
      exact h₁.not_ge (f.full h'.le).ge
    · by_contra! h'
      exact h₂.not_ge (g.full h'.le).ge
  have htime (F : Finset Q) (hF : Eligible L c.cost F)
      (r : List α) (hr : r.length ≤ W) :
      time A (A.preimage F r) ≤ J+W :=
    (time_pull hs _ _).trans (Nat.add_le_add (bounds _ hF).2 hr)
  have hc (F : Finset Q) (hF : Eligible L c.cost F)
      (r : List α) (hr : r.length ≤ W) : (A.preimage F r).card ≤ 3 :=
    small_joint hs hf ((htime _ hF r hr).trans (by omega))
  refine ⟨c,⟨hL,fun _ => c.base,c.cost_empty,?_⟩,
    ⟨fun x => (hu x).1,fun x => (hv x).1,hc,fun _ => pays_diam f le_rfl hs hu,
      fun _ => pays_min f le_rfl hs hu,?_⟩,⟨?_,?_⟩,fun F hF => (bounds F hF).2⟩
  · intro x
    refine ⟨{x},by simp,by simp,?_⟩
    rw [c.cost_eq (singleton_nonempty x)]
    have hd := far_le_time hs {x}
    rw [time_singleton] at hd
    have hn := near_le_far A {x}
    change L + f.val (far A {x}) + f.val (near A {x}+h) + g.val (time A {x}) = L
    rw [time_singleton,f.cheap (by omega),f.cheap (by omega),g.cheap (Nat.zero_le _)]
    simp
  · intro F hF r hr
    exact pays_joint g hv hs hf ht (hc _ hF _ hr)
      ((far_pull hs _ _).trans (Nat.add_le_add (bounds _ hF).1 hr)) (htime _ hF _ hr)
  · intro F hF
    exact joint_erase g hv hs hf ht hF.2.1 (bounds _ hF).1 (bounds _ hF).2
  · exact fun F _ => joint_grow g hs hw F

end TruthMines.Results.FourRendezvous.Cover
