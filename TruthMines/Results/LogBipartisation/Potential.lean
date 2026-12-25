module

public import TruthMines.Results.LogBipartisation.Augment

/-!
# Maximizing the gap between the terminal potentials

Below the requested flow value every intermediate label is occupied.
At a maximal gap a tight augmenting path must exist.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

variable {V : Type*} {A B : Arcs V} {S T : Set V} {p : V → ℕ}
    {L r i k : ℕ}

def lower (p : V → ℕ) (i : ℕ) : Set V := {v | p v ≤ i}

lemma Pinned.separates (hp : Pinned S T p L) (hi : i < L) :
    Separates S T (lower p i) := by
  constructor
  · intro x hx
    exact (hp.low x hx).le.trans (Nat.zero_le _)
  · intro x hx h
    change p x ≤ i at h
    rw [hp.high x hx] at h
    omega

lemma used_at (hp : Pinned S T p L) (hc : Compatible B A p)
    (hb : Balanced A S T r) (hi : i < L) :
    (exits A (lower p i)).card = r := by
  have he := hb _ (hp.separates hi)
  rw [net_eq] at he
  · exact_mod_cast he
  · intro e h h'
    exact (hc.used h).2.le.trans h'

def CutBound (B : Arcs V) (S T : Set V) (k : ℕ) : Prop :=
  ∀ U, Separates S T U → k ≤ (exits B U).card

private lemma occupied (hp : Pinned S T p L) (hc : Compatible B A p)
    (hb : Balanced A S T r) (hm : CutBound B S T k) (hr : r < k)
    (hi : i < L) : ∃ v ∈ endpoints B, p v = i := by
  by_contra! h
  have hs : exits B (lower p i) ⊆ exits A (lower p i) := by
    intro e he
    obtain ⟨he, hu, hv⟩ := mem_exits.mp he
    refine mem_exits.mpr ⟨?_, hu, hv⟩
    change p e.1 ≤ i at hu
    change ¬p e.2 ≤ i at hv
    by_contra hn
    have := hc.free he hn
    specialize h e.1 (in_endpoints he).1
    omega
  have := hm _ (hp.separates hi)
  exact (not_le.mpr hr) ((this.trans (card_le_card hs)).trans_eq (used_at hp hc hb hi))

private lemma raise_potential (hp : Pinned S T p L) (hc : Compatible B A p)
    (hn : ¬∃ v ∈ T, ∃ n, Near (Residual B A p) (· ∈ S) n v) :
    ∃ q, Pinned S T q (L+1) ∧ Compatible B A q := by
  let R := fun x => ∃ n, Near (Residual B A p) (· ∈ S) n x
  have step : ∀ {u v}, R u → Residual B A p u v → R v := by
    rintro u v ⟨n, hu⟩ e
    exact ⟨n+1, hu.step e⟩
  let q := fun x => if R x then p x else p x + 1
  refine ⟨q, ⟨fun v => ?_, fun x hx => ?_, fun x hx => ?_⟩, ⟨?_, ?_⟩⟩
  · have := hp.bound v
    unfold q
    split <;> omega
  · have h : R x := ⟨0, hx⟩
    exact (ite_eq_left h).trans (hp.low x hx)
  · have h : ¬ R x := fun h => hn ⟨x, hx, h⟩
    simp [q, h, hp.high x hx]
  · intro u v e
    obtain ⟨he, hl⟩ := hc.used e
    refine ⟨he, ?_⟩
    have h : R v → p v = p u+1 → R u := fun h₁ h₂ =>
      step h₁ (Or.inr ⟨e, h₂⟩)
    unfold q
    split_ifs <;> try omega
    by_contra hbad
    have := h (by assumption) (by omega)
    contradiction
  · intro u v e he
    have hl := hc.free e he
    have h : R u → p v = p u+1 → R v := fun h₁ h₂ =>
      step h₁ (Or.inl ⟨e, he, h₂⟩)
    unfold q
    split_ifs <;> try omega
    by_contra hbad
    have := h (by assumption) (by omega)
    contradiction

lemma flow [Fintype V] (hm : CutBound B S T k) :
    ∃ A p L, Pinned S T p L ∧ Compatible B A p ∧ Balanced A S T k ∧
      ∀ i < L, ∃ v ∈ endpoints B, p v = i := by
  suffices ∀ r ≤ k, ∃ A p L, Pinned S T p L ∧ Compatible B A p ∧ Balanced A S T r ∧
      ∀ i < L, ∃ v ∈ endpoints B, p v = i from this k le_rfl
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨∅, fun _ => 0, 0, ⟨fun _ => le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
      ⟨by simp, by simp⟩, fun U _ => by simp [net], by simp⟩
  | succ r ih =>
    intro hr
    obtain ⟨A, p, L, hp, hc, hb, _⟩ := ih (by omega)
    let ok := fun m => ∃ q, Pinned S T q m ∧ Compatible B A q
    have bound : ∀ m, ok m → m ≤ Fintype.card V := by
      rintro m ⟨q, hq, hqc⟩
      have sub : range m ⊆ univ.image q := by
        intro i hi
        obtain ⟨v, _, h⟩ := occupied hq hqc hb hm hr (mem_range.mp hi)
        exact mem_image.mpr ⟨v, mem_univ _, h⟩
      simpa using (card_le_card sub).trans card_image_le
    let l := Nat.findGreatest ok (Fintype.card V)
    obtain ⟨q, hq, hqc⟩ := (show ok l from
      Nat.findGreatest_spec (bound L ⟨p, hp, hc⟩) ⟨p, hp, hc⟩)
    have path : ∃ v ∈ T, ∃ n, Near (Residual B A q) (· ∈ S) n v := by
      by_contra h
      have hl : ok (l+1) := raise_potential hq hqc h
      exact Nat.not_succ_le_self l (Nat.le_findGreatest (bound _ hl) hl)
    obtain ⟨v, hv, n, hn⟩ := path
    obtain ⟨C, hC, hbal⟩ := augment_path hqc hb hn hv
    exact ⟨C, q, l, hq, hC, hbal, fun _ hi => occupied hq hqc hb hm hr hi⟩

end TruthMines.Results.LogBipartisation
