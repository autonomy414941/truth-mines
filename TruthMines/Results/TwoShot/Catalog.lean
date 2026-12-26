module

public import TruthMines.Results.TwoShot.Orders
public import Mathlib.Data.Finset.Max

/-!
# A candidate order for every possible leader
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Wire
variable {L : Log P T} {a b : P → ℕ} {U : Set P}

noncomputable def catalog (p : P) : List P → Program P T (P → List P)
  | [] => .done fun _ => []
  | w :: l => (enlist w p).bind fun m =>
    (catalog p l).bind fun f => .done (update f w m)

def catalogTags : List P → Tag P → Prop
  | [], _ => False
  | w :: l, t => Only (.order w) t ∨ (catalogTags l t ∨ False)

theorem catalogTags_iff (l : List P) (t : Tag P) :
    catalogTags l t ↔ ∃ e ∈ l, t = .order e := by
  induction l with
  | nil => simp [catalogTags]
  | cons e l ih => simp [catalogTags,Only,ih]

theorem catalog_cost (p : P) (l : List P) :
    Budget (T := T) (catalogTags l) l.length 0 (catalog p l) := by
  induction l with
  | nil => exact ret_cost _
  | cons w l ih =>
    rw [catalog,List.length_cons,Nat.add_comm]
    exact (enlist_cost _ _).bind fun _ => ih.bind fun _ => ret_cost _

theorem catalog_spec {l : List P} {d : P → P → List P}
    (hL : Start L) (hl : l.Nodup) (h : All L (catalogTags l) (fun p => catalog p l) a b d) :
    ∀ w ∈ l, ∃ H, Chain a b w (fun p => d p w) H := by
  induction l generalizing a b d with
  | nil => simp
  | cons e l ih =>
    obtain ⟨he,hl⟩ := List.nodup_cons.mp hl
    unfold All at h
    simp only [catalog] at h
    change Batch _ _ (fun t => Only (.order e) t ∨ (catalogTags l t ∨ False)) _ _ _ _ at h
    obtain ⟨u,k,h₁,h⟩ := h.split (fun _ => (enlist_cost _ _).uses)
      (fun _ _ => ((catalog_cost _ _).bind fun _ => ret_cost _).uses)
      (by simp [catalogTags_iff,Only]; grind)
    obtain ⟨v,m,h₂,h⟩ := h.split (fun _ => (catalog_cost _ _).uses)
      (fun _ _ => trivial) (by simp)
    have hd (p : P) : d p = update (v p) e (u p) := (h.run p trivial).ret.1.symm
    intro w hw
    rcases List.mem_cons.mp hw with hh | hh
    · subst w
      obtain ⟨H,hH⟩ := enlist_spec hL h₁
      rw [show (fun p => d p e) = u by ext p; simp [hd]]
      exact ⟨H,hH.full,hH.pre,hH.self,fun p q hm ne =>
        lt_of_lt_of_le (hH.earlier p q hm ne) ((h₂.le trivial).trans (h.le trivial))⟩
    · obtain ⟨H,hH⟩ := ih hl h₂ w hh
      have hw : w ≠ e := by rintro rfl; contradiction
      rw [show (fun p => d p w) = fun p => v p w by ext p; simp [hd,hw]]
      exact ⟨H,hH.full,hH.pre,hH.self,fun p q hm ne =>
        lt_of_le_of_lt (h₁.le trivial) (lt_of_lt_of_le (hH.earlier p q hm ne) (h.le trivial))⟩

theorem longest [Fintype P] {H : List P} {l : P → List P} {J : Set P}
    (hp : ∀ p ∈ J, l p <+: H) (hne : J.Nonempty) :
    ∃ p ∈ J, ∀ q ∈ J, l q <+: l p := by
  let s := (Set.toFinite J).toFinset
  have hs : s.Nonempty := by simpa [s] using hne
  obtain ⟨p,hp',maxi⟩ := Finset.exists_max_image s (fun p => (l p).length) hs
  have hm : p ∈ J := by simpa [s] using hp'
  refine ⟨p,hm,?_⟩
  intro q hq
  rcases List.prefix_or_prefix_of_prefix (hp q hq) (hp p hm) with h | h
  · exact h
  · rw [h.eq_of_length_le (maxi q (by simpa [s] using hq))]

theorem Chain.whole [Fintype P] {H : List P} {l : P → List P} {w : P}
    (h : Chain a b w l H) : ∃ p, l p = H := by
  obtain ⟨p,_,hp⟩ := longest (J := Set.univ) (fun p _ => h.pre p) ⟨w,trivial⟩
  exact ⟨p,(h.pre p).eq_of_length_le
    (h.full.1.length_le_of_subset fun {q} _ => (hp q trivial).subset (h.self q))⟩

theorem before_closed {u H : List P} {i j : P} (hu : u <+: H) (hn : H.Nodup)
    (hi : i ∈ u) (hb : Before H j i) : j ∈ u := by
  obtain ⟨s,t,rfl,hm⟩ := hb
  have hs : s ++ [j] <+: s ++ j :: t := ⟨t,by simp⟩
  rcases List.prefix_or_prefix_of_prefix hs hu with h | h
  · exact h.subset (by simp)
  by_contra hj
  have h' : u ⊆ s := by
    intro q hq
    have := h.subset hq
    simp only [List.mem_append,List.mem_singleton] at this
    exact this.resolve_right fun he => hj (he ▸ hq)
  exact (List.nodup_append.mp hn).2.2 i (h' hi) i hm rfl

theorem before_up {u H : List P} {i j : P} (hu : u <+: H)
    (hb : Before u j i) : Before H j i := by
  obtain ⟨s,t,rfl,hm⟩ := hb
  obtain ⟨r,rfl⟩ := hu
  exact ⟨s,t ++ r,by simp,by simp at hm; simp; tauto⟩

end Wire

end TruthMines.Results.TwoShot
