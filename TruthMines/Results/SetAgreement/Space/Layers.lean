module

public import TruthMines.Results.SetAgreement.Space.Lifting

/-!
# Filtering by selected active coordinates

A cut may remove active coordinates and cannot introduce any.
If the number of selected coordinates stays the same then all of
their states and posts are unchanged.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Scene

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x y : Disk P A V S}
  {F : Finset P} {i : P} {u : Post A V S} {b : ℕ}

theorem follows_cut {a : Disk.Place P S} (ha : ∀ i ∈ F, ∃ u, (x.cut a).act i = some u) :
    Follows x (x.cut a) F := by
  intro i hi
  obtain ⟨v,hv⟩ := ha i hi
  obtain ⟨he,hu,_⟩ := Disk.act_cut.mp hv
  exact ⟨Disk.cut_away he,hv.trans hu.symm⟩

theorem loses {a : Disk.Place P S} {sel : Disk P A V S → Finset P}
    (h : ∀ i ∈ sel (x.cut a), ∃ u, (x.cut a).act i = some u)
    (hs : sel (x.cut a) ⊆ sel x) (hi : a.1 ∈ sel x) :
    (sel (x.cut a)).card < (sel x).card := by
  have hn : a.1 ∉ sel (x.cut a) := by
    intro he
    obtain ⟨_,hu⟩ := h _ he
    rw [Disk.cut_self] at hu
    contradiction
  exact card_lt_card ⟨hs,fun g => hn (g hi)⟩

def Piece (sel : Disk P A V S → Finset P) (x y : Disk P A V S) :=
  sel y = sel x ∧ Follows x y (sel x)

def Part (U B : Disk P A V S → Prop) (sel : Disk P A V S → Finset P)
    (x y : Disk P A V S) : Prop := U y ∧ ¬ B y ∧ Piece sel x y

theorem layers (T : Finset P) (sel : Disk P A V S → Finset P)
    {U L B : Disk P A V S → Prop}
    (dl : ∀ x, L x → On U (Disk.bd T x))
    (dd : ∀ x, L x → bind (Disk.bd T x) (Disk.bd T) = 0)
    (db : ∀ x, U x → B x → ∀ a ∈ x.cuts T, B (x.cut a))
    (active : ∀ x, ∀ i ∈ sel x, ∃ u, x.act i = some u)
    (mono : ∀ x, ∀ a, sel (x.cut a) ⊆ sel x)
    (solve : ∀ x, U x → ¬ B x → Move (Disk.bd T) (Part U B sel x) L
      (fun y => B y ∨ (sel y).card < (sel x).card)) :
    Move (Disk.bd T) U L B := by
  apply Move.pieces (fun x => (sel x).card) dl dd
  · intro x hx
    apply Disk.bd_on
    intro a ha
    by_cases h : B x
    · exact .inl (db x hx h a ha)
    exact .inr ⟨h,card_le_card (mono x a)⟩
  intro x hx hn
  refine ⟨Piece sel x,⟨rfl,fun _ _ => ⟨rfl,rfl⟩⟩,?_,?_⟩
  · intro y _
    apply Disk.bd_on
    intro a _ e _ _
    have he := eq_of_subset_of_card_le (mono y a) e.ge
    have hf : Follows y (y.cut a) (sel y) := follows_cut fun j hj =>
      active _ _ (he.symm ▸ hj)
    exact ⟨fun h => ⟨he.trans h.1,fun j hj =>
      (hf j (h.1.symm ▸ hj)).trans (h.2 j hj)⟩,fun h => ⟨he.symm.trans h.1,fun j hj =>
      (hf j (he ▸ h.1.symm ▸ hj)).symm.trans (h.2 j hj)⟩⟩
  intro z hz hd
  exact solve x hx hn z (hz.mono fun _ h => ⟨h.1,h.2.1,h.2.2.2⟩) hd

omit [DecidableEq A] in
theorem Pins.bound (p : W.Pins M x F) (e : Follows x y F)
    (h : y.dim W.team ≤ b) : F.card ≤ b := by
  rw [p.dim e] at h
  omega

omit [DecidableEq A] in
theorem Pins.lower_level {C : Finset A} {r : A → ℚ} (p : W.Pins M x F)
    (h : W.Level M b y) (e : Follows x y F)
    (v : ∀ i ∈ W.team \ F, ∀ u, y.act i = some u →
      (W.freeze x F C r).Allow i u.slot ∧ (W.freeze x F C r).Rank i u) :
    (W.freeze x F C r).Level M (b - F.card) y := by
  refine ⟨p.lower h.1 e v,?_⟩
  have he := h.2
  rw [p.dim e] at he
  change y.dim (W.team \ F) ≤ b - F.card
  omega

theorem Vanish.within (h : W.Vanish M b) :
    Move (Disk.bd W.team) (W.Within M b (fun _ => True))
      (W.Within M (b+1) (fun _ => True)) (W.Dead M) := by
  intro z hz hd
  obtain ⟨w,hw,hw'⟩ := h z (hz.mono fun _ a => a.1) hd
  exact ⟨w,hw.mono fun _ a => ⟨a,trivial⟩,hw'⟩

end TruthMines.Results.SetAgreement.Space.Scene
