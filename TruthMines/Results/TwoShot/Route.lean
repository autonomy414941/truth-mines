module

public import TruthMines.Results.TwoShot.Round
public import Mathlib.Data.Fintype.List

/-!
# A single walk visiting all serial choices for a fixed set of first replies
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical
open Relation

variable {P : Type} {T : Object}

structure Route (P : Type) (T : Object) where
  length : ℕ
  point : ℕ → Queries P T
  pivot : ℕ → P
  common : ∀ j < length, point j (pivot j) = point (j+1) (pivot j)

namespace Route
variable {x : Contest P T} {r : Replies P T} {a b : Queries P T}

def Valid (g : Route P T) (x : Contest P T) (r : Replies P T) : Prop :=
  ∀ j ≤ g.length, x.Good r (g.point j)

def Visits (g : Route P T) (a : Queries P T) : Prop := ∃ i ≤ g.length, g.point i = a

noncomputable def index (g : Route P T) (a : Queries P T) : ℕ :=
  if h : g.Visits a then h.choose else 0

theorem at_index {g : Route P T} (h : g.Visits a) :
    g.index a ≤ g.length ∧ g.point (g.index a) = a := by
  rw [index,dite_eq_left h]
  exact h.choose_spec

theorem rev_path (h : ReflTransGen (x.Join r) a b) : ReflTransGen (x.Join r) b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨hl,hr,p,hp⟩ := h
    exact .head ⟨hr,hl,p,hp.symm⟩ ih

theorem extend (h : ReflTransGen (x.Join r) a b)
    {g : Route P T} (hg : g.Valid x r) (ha : g.point g.length = a) :
    ∃ f : Route P T, f.Valid x r ∧ f.point f.length = b ∧
       ∀ q, g.Visits q → f.Visits q := by
  induction h with
  | refl => exact ⟨g,hg,ha,fun _ => id⟩
  | @tail c d _ h ih =>
    obtain ⟨f,hf,hc,hm⟩ := ih
    obtain ⟨_,hd,p,hp⟩ := h
    let l : Route P T :=
      ⟨f.length+1,update f.point (f.length+1) d,update f.pivot f.length p,by
        intro j hj
        by_cases e : j = f.length
        · subst j; simpa [hc] using hp
        · simp [e,show j ≠ f.length+1 by omega,f.common j (by omega)]⟩
    refine ⟨l,?_,by simp [l],?_⟩
    · intro j hj
      change j ≤ f.length + 1 at hj
      rcases eq_or_lt_of_le hj with rfl | hj'
      · simpa [l] using hd
      · simpa [l,hj'.ne] using hf j (by omega)
    · intro q hq
      obtain ⟨j,hj,hq⟩ := hm q hq
      exact ⟨j,by change j ≤ f.length+1; omega, by simpa [l,show j ≠ f.length+1 by omega] using hq⟩

theorem covering (x : Contest P T) (r : Replies P T) (a : Queries P T) (h : x.Good r a)
    (s : Finset (Queries P T)) (hc : ∀ q ∈ s, ReflTransGen (x.Join r) a q) :
    ∃ g : Route P T, g.Valid x r ∧ g.point g.length = a ∧ ∀ q ∈ s, g.Visits q := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨p,_⟩ := x.onto true
    exact ⟨⟨0,fun _ => a,fun _ => p,by simp⟩,fun _ _ => h,rfl,by simp⟩
  | @insert b s _ ih =>
    obtain ⟨g,hg,ha,hs⟩ := ih (fun q hq => hc q (Finset.mem_insert_of_mem hq))
    have hb := hc b (Finset.mem_insert_self _ _)
    obtain ⟨f,hf,hb',hs'⟩ := extend hb hg ha
    obtain ⟨l,hl,ha',hf'⟩ := extend (rev_path hb) hf hb'
    refine ⟨l,hl,ha',?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact hf' _ ⟨_,le_rfl,hb'⟩
    · exact hf' _ (hs' _ (hs _ hq'))

end Route

theorem Full.finite [Fintype P] : Set.Finite {l : List P | Full l} := by
  let : Fintype ↥{l : List P | l.Nodup} := fintypeNodupList
  have h : Set.Finite {l : List P | l.Nodup} := Set.toFinite _
  exact h.subset fun _ hl => hl.1

theorem Passes.full_good {x : Contest P T} {f : Rule P T} (h : Passes x f)
    {l : List P} (hl : Full l) (r : Replies P T) : x.Good r (f.pick l r) := by
  have e : {i | i ∈ l} = (Set.univ : Set P) := Set.eq_univ_of_forall hl.2
  have hh := h.early l hl.1 r
  rw [e] at hh
  have subset {p z b} (w : x.CanSee Set.univ r (f.pick l r) (fun _ _ => True) p z b) :
      x.CanSee Set.univ r (f.pick l r) (Before l) p z b := by
    obtain ⟨F,S,s,r',q',v,g,rest⟩ := w
    exact ⟨F,S,s,r',q',v,g.weaken (fun _ _ _ _ => trivial),rest⟩
  exact fun _ _ _ _ a b => hh _ _ _ _ (subset a) (subset b)

theorem Passes.route [Fintype P] {x : Contest P T} {f : Rule P T} (h : Passes x f)
    (r : Replies P T) :
    ∃ g : Route P T, g.Valid x r ∧ ∀ l, Full l → g.Visits (f.pick l r) := by
  let l := (Finset.univ : Finset P).toList
  have hl : Full l := ⟨Finset.nodup_toList _,by simp [l]⟩
  let s := Full.finite (P := P) |>.toFinset
  have hs (m : List P) : m ∈ s ↔ Full m := by simp [s]
  obtain ⟨g,hg,_,hv⟩ := Route.covering x r _ (h.full_good hl r)
    (s.image fun m => f.pick m r) (by
      intro q hq
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hq
      exact h.along l m hl ((hs _).mp hm) r)
  exact ⟨g,hg,fun m hm => hv _ (Finset.mem_image.mpr ⟨m,(hs _).mpr hm,rfl⟩)⟩

end TruthMines.Results.TwoShot
