module

public import TruthMines.Results.CycleLibrary.Access

/-!
# A marker must be able to return before the first source reservation
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {S : Set ℕ} {b k m : ℕ} {e : Test b} {i : I} {p q : Reader}
  {l : List Reader} {d : Hue}
variable {x : OpeningPlay S I R V} {s : Trials} {w : Keys} {g : Pt → Pt}

theorem assign (hb : 0 < b) (hp : p ∈ markers) (hq : q ∈ markers) (hne : p ≠ q) :
    ∃ e : Test b, p ∈ e.watchers ∧ q ∈ e.watchers := by
  let e := Test.standard hb 0
  obtain ⟨r,hr,t,ht,rt,rp,rq,tp,tq⟩ := e.crowd.two p q
  have hr' := (e.watches _).mp hr
  have ht' := (e.watches _).mp ht
  let f := (Equiv.swap r p).trans (Equiv.swap t q)
  have he : f none = none := by
    have a := (in_markers _).mp hr'.1
    have c := (in_markers _).mp ht'.1
    have u := (in_markers _).mp hp
    have v := (in_markers _).mp hq
    simp [f,Equiv.swap_apply_def,Ne.symm a,Ne.symm c,Ne.symm u,Ne.symm v]
  let e' : Test b := ⟨f,he,e.requests,e.valid⟩
  have pr : f p = r := by simp [f,Equiv.swap_apply_def,rt,rq]
  have qt : f q = t := by simp [f,Equiv.swap_apply_def,rq.symm,hne.symm]
  refine ⟨e',(e'.watches _).mpr ⟨hp,?_⟩,(e'.watches _).mpr ⟨hq,?_⟩⟩
  · change patch (f p) = none; rw [pr]; exact hr'.2
  · change patch (f q) = none; rw [qt]; exact ht'.2

def Before (b k : ℕ) (g : Pt → Pt) (l : Pt) (x : OpeningPlay S I R V) :=
  Sound b x k ∧ Early b x (g l)

theorem before (hb : 0 < b) (k : ℕ) (hg : Varies g) :
    Contrast markers (Before (S := S) (I := I) (R := R) (V := V) b k g) := by
  refine ⟨fun _ _ h _ hp => ⟨h.1.next hp,h.2.next hp⟩,?_⟩
  obtain ⟨l,v,ne⟩ := hg
  refine ⟨l,v,fun x y hx hy hm p q he => ?_⟩
  let e := Test.standard hb 0
  obtain ⟨j,hj,_,_,_,jp,jq,_⟩ := e.crowd.two p q
  exact (hx.2.dist hy.2 ne e).same hj (e.crowd.inside hj)
    (hx.1.queries [] (.nil _) e j) hm (by simp [request,appendCode,he j jp jq])

theorem before_false (hb : 0 < b) (hg : Varies g)
    (h : Wave (Before b k g) x i s w) (B : Bundle markers x i) : False := by
  obtain ⟨a,ha⟩ := must_vary hg
  obtain ⟨p,hp,q,hq,ne,ep,eq⟩ := B.two_copies a
  obtain ⟨e,pw,qw⟩ := assign hb hp hq ne
  obtain ⟨j,hj⟩ := copy_of_patch ep
  have hmem : (copy a j,B.vert p) ∈ B.record ↑markers := ⟨p,hp,by dsimp only; rw [hj]⟩
  let A : Finset Reader := {p,q}
  have sub : A ⊆ markers := by
    intro j hj; simp only [A,mem_insert,mem_singleton] at hj
    rcases hj with rfl | rfl <;> assumption
  have both : ∀ u ∈ A, patch (B.role u) = some a := by
    intro u hu; simp only [A,mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have size : (missing (B.record ↑markers)).card < A.card := by
    have h' := B.misses; rw [marker_count,readers] at h'
    simp [A,ne]; omega
  have knows (l y) (hy : Before b k g l (S := S) (I := I) (R := R) (V := V) y) :
      (request y e).Bound k ∧ Observes (request y e) A (fun _ => label) (g l) := by
    refine ⟨hy.1.queries [] (.nil _) e,fun t ht u hu => hy.2 e t (fun j hj => sub (ht j hj)) u ?_⟩
    simp only [A,mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  obtain ⟨d,hd⟩ := B.matched h (before hb k hg) (color_of hmem S) sub both size
    (fun y => request y e) (fun _ _ _ he => by simp [request,appendCode,he]) (fun _ => rfl) knows
  obtain ⟨j,hn⟩ := ha _ d
  exact hn (hd j)

theorem returned (hb : 0 < b) (hs : Sound b x k) (hx : Mixed b x) :
    ∃ (y : OpeningPlay S I R V) (i : I) (s : Trials) (w : Keys) (g : Pt → Pt),
      Varies g ∧ Wave (Before b k g) y i s w ∧ Opened y := by
  obtain ⟨y,i,g,hg,hy⟩ := labels hb hs hx
  have hw : Wave (Before b k g) (put y i .dead) i ∅ (fun _ => false) := by
    refine ⟨get_put ..,?_,fun l w _ => ?_⟩
    · simp [Blank,Denied,Had]
    · rw [live,put_put]; exact hy _
  have by' : (put y i .dead).Bound k := (hy (markName 0)).1.bound
  obtain ⟨z,s,w,h,_,ho⟩ := hw.drive (before hb k hg) by'
  rcases ho with ho | ho
  · exact ⟨_,_,_,_,g,hg,h,ho⟩
  · obtain ⟨B⟩ := h.bundle (before hb k hg) ho
    exact (before_false hb hg h B).elim

end TruthMines.Results.CycleLibrary
