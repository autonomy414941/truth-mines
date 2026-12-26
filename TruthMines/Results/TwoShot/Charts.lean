module

public import TruthMines.Results.TwoShot.Catalog
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Only finitely many reply vectors need a walk, even with infinite reply types
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Contest

variable (x : Contest P T)

def initial : Replies P T := fun p => (T.run (x.first p) x.start).2

noncomputable def record (l : List P) : T.State × Replies P T :=
  l.foldl (fun u i =>
    let z := T.run (x.first i) u.1
    (z.1,update u.2 i z.2)) (x.start,x.initial)

def Real (r : Replies P T) : Prop := ∃ l, Full l ∧ (x.record l).2 = r

variable {x} {r : Replies P T} {q : Queries P T} {v : P → Option T.Reply}
    {b : Bool} {F S : Set P} {s : T.State}

theorem Hist.recorded (h : x.Hist r q v (fun _ _ => True) b F S s) :
    ∃ l, l.Nodup ∧ (∀ p, p ∈ l ↔ p ∈ F) ∧ (∀ p ∈ F, (x.record l).2 p = r p) ∧
      (S = ∅ → (x.record l).1 = s) := by
  induction h with
  | nil => exact ⟨[],by simp [record]⟩
  | @first F S s h i hi _ hr ih =>
    obtain ⟨l,hl,hf,he,hs⟩ := ih
    have hs' : S = ∅ := Set.eq_empty_of_forall_notMem fun p hp => hi (h.req p hp i trivial)
    have ht := hs hs'
    have hm : i ∉ l := fun h => hi ((hf _).mp h)
    refine ⟨l ++ [i],by simpa using List.Nodup.concat hm hl,?_,?_,?_⟩
    · simp [hf,or_comm]
    · intro p hp
      have rec' : x.record (l ++ [i]) =
          ((T.run (x.first i) s).1,update (x.record l).2 i (T.run (x.first i) s).2) := by
        rw [← ht]; simp [record,List.foldl_append]
      rw [rec']
      by_cases ep : p = i
      · simp [ep,hr]
      · simp [ep,he p (hp.resolve_left ep)]
    · intro _
      rw [← ht]
      simp [record,List.foldl_append]
  | @second F S _ _ i _ _ _ _ ih =>
    obtain ⟨l,hl,hf,he,_⟩ := ih
    exact ⟨l,hl,hf,he,fun hs => (show i ∉ (∅ : Set P) from id) (hs ▸ Set.mem_insert i S) |>.elim⟩

theorem real_of_seen {p : P} {z : Option T.Reply}
    (h : x.CanSee Set.univ r q (fun _ _ => True) p z b) : x.Real r := by
  obtain ⟨F,S,s,r',q',v,g,hu,_,_,he,_⟩ := h
  obtain ⟨l,hl,hf,hr,_⟩ := g.recorded
  exact ⟨l,⟨hl,fun i => (hf i).mpr (hu trivial)⟩,
    funext fun i => (hr i (hu trivial)).trans (he i trivial)⟩

theorem good_unreal (h : ¬ x.Real r) (q : Queries P T) : x.Good r q :=
  fun _ _ _ _ ha _ => (h (real_of_seen ha)).elim

theorem finite_real [Fintype P] (x : Contest P T) : Set.Finite {r | x.Real r} :=
  Full.finite.image (fun l => (x.record l).2)

end Contest

/-- All data selected off-line from a passing witness. -/
structure Atlas (P : Type) (T : Object) where
  x : Contest P T
  f : Rule P T
  test : Passes x f
  actors : List P
  full : Full actors
  walk : Replies P T → Route P T
  bound : ℕ
  le : ∀ r, x.Real r → (walk r).length ≤ bound
  good : ∀ r, (walk r).Valid x r
  hit : ∀ r l, Full l → (walk r).Visits (f.pick l r)

theorem Pass.atlas [Fintype P] (h : Pass P T) : Nonempty (Atlas P T) := by
  obtain ⟨x,f,hf⟩ := h
  choose g hg using hf.route
  have hb := (x.finite_real.image fun r => (g r).length).bddAbove
  obtain ⟨n,hn⟩ := hb
  exact ⟨x,f,hf,(Finset.univ : Finset P).toList,⟨Finset.nodup_toList _,by simp⟩,g,n,
    fun r hr => hn ⟨r,hr,rfl⟩,fun r => (hg r).1,fun r => (hg r).2⟩

end TruthMines.Results.TwoShot
