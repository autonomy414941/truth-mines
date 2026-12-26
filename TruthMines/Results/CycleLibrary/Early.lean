module

public import TruthMines.Results.CycleLibrary.Commitment

/-!
# The last split before a marker can return
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {S : Set ℕ} {b k m : ℕ} {e : Test b} {i : I} {p q : Reader}
  {l : List Reader} {d : Hue}
variable {x : OpeningPlay S I R V} {u v : Pt} {t : Reader → Pt}

def Early (b : ℕ) (x : OpeningPlay S I R V) (u : Pt) :=
  ∀ (e : Test b) l, Only markers l → ∀ p ∈ e.watchers, ∀ s,
    ((request x e).run l).pc p = .done s → label s = u

theorem Joint.early (h : Joint b x u) : Early b x u := by
  intro e l _ p hp
  exact h e l p ((e.plain_iff _).mpr ((e.watches _).mp hp).2)

theorem Early.next (h : Early b x u) (hp : p ∈ markers) : Early b (x.move p) u := by
  cases hq : x.pc p with
  | done => rwa [frozen hq]
  | ask =>
    intro e l hl
    have eq : request (x.move p) e = (request x e).move p := (append_step hq _).symm
    rw [eq]; exact h e (p::l) (hl.cons hp)

theorem Early.run (h : Early b x u) (hl : Only markers l) : Early b (x.run l) u := by
  induction l generalizing x with
  | nil => exact h
  | cons p l ih => exact ih (h.next (hl p (by simp))) (fun j hj => hl j (by simp [hj]))

theorem Early.dist {y : OpeningPlay S I R V}
    (h : Early b x u) (h' : Early b y v) (ne : u ≠ v) (e : Test b) :
    Dist markers e.watchers (request x e) (request y e) :=
  fun _ _ hl hr p hp s hs ht => ne ((h _ _ hl p hp s hs).symm.trans (h' _ _ hr p hp s ht))

theorem Early.joint (hb : 0 < b) (h : Early b x u) (hs : Sound b x k) (ho : Opened x) :
    Joint b x u := by
  obtain ⟨v,hv⟩ := CycleLibrary.joint hb (hs.legal [] (.nil _) ho)
  have he : u = v := by
    by_contra ne
    let e := Test.standard hb 0
    obtain ⟨p,hp,_,_⟩ := e.crowd.two none none
    exact (h.dist hv.early ne e).same hp (e.crowd.inside hp) (hs.queries [] (.nil _) e p) rfl rfl
  rwa [he]

def Mixed (b : ℕ) (x : OpeningPlay S I R V) := ¬ ∃ u, Early b x u

structure Last (b : ℕ) (x : OpeningPlay S I R V) (t : Reader → Pt) : Prop where
  closed : ¬ Opened x
  diff : ∃ p ∈ markers, ∃ q ∈ markers, t p ≠ t q
  step : ∀ p ∈ markers, Early b (x.move p) (t p)

theorem pending (h : ¬Opened x) (hp : p ∈ markers) : ∃ c f, x.pc p = .ask c f := by
  cases e : x.pc p with
  | done => exact (h ⟨_,hp,_,e⟩).elim
  | ask => exact ⟨_,_,rfl⟩

theorem last_split (hb : 0 < b) (hs : Sound b x k) (hx : Mixed b x) :
    ∃ (y : OpeningPlay S I R V) (t : Reader → Pt), Sound b y k ∧ Last b y t := by
  obtain ⟨m,hm⟩ := budget hs.bound
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    have ho : ¬Opened x := by
      intro h
      obtain ⟨u,hu⟩ := joint hb (hs.legal [] (.nil _) h)
      exact hx ⟨u,hu.early⟩
    by_cases child : ∃ p ∈ markers, Mixed b (x.move p)
    · obtain ⟨p,hp,hmix⟩ := child
      obtain ⟨c,f,e⟩ := pending ho hp
      obtain ⟨j,hj,hj'⟩ := hm.step e
      exact ih j hj (hs.next hp) hmix hj'
    have ev (p : Reader) : ∃ u, p ∈ markers → Early b (x.move p) u := by
      by_cases hp : p ∈ markers
      · obtain ⟨u,hu⟩ : ∃ u, Early b (x.move p) u := by_contra fun hn => child ⟨p,hp,hn⟩
        exact ⟨u,fun _ => hu⟩
      · exact ⟨0,fun h => (hp h).elim⟩
    choose t ht using ev
    refine ⟨x,t,hs,ho,?_,ht⟩
    by_contra! h
    let a := some (markName 0)
    refine hx ⟨t a,?_⟩
    rintro e (_|⟨p,l⟩) hl q hq s hz
    · obtain ⟨c,f,hf⟩ := pending ho (e.crowd.inside hq)
      simp [request,appendCode,hf] at hz
    · have hp := hl p (by simp)
      obtain ⟨c,f,hf⟩ := pending ho hp
      rw [run_cons,request,append_step hf] at hz
      exact (ht p hp e l (fun j hj => hl j (by simp [hj])) q hq s hz).trans (h p hp a (by simp [a]))

end TruthMines.Results.CycleLibrary
