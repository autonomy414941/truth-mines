module

public import TruthMines.CycleLibrary.Necessary

/-!
# Simulating every operation on a subfamily by a single source call
-/

@[expose] public noncomputable section

namespace TruthMines.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

/-- A one-step representation valid from every target state. -/
structure Simulation (T S : Object) where
  state : T.State → S.State
  send : T.Op → S.Op
  receive : S.Reply → T.Reply
  next : ∀ o z, (S.run (send o) (state z)).1 = state (T.run o z).1
  response : ∀ o z, receive (S.run (send o) (state z)).2 = (T.run o z).2

def pulse (S : Set ℕ) : Simulation device (library S) :=
  ⟨fun z => (z,.fresh),Command.base,Prod.fst,fun _ _ => rfl,fun _ _ => rfl⟩

namespace Include

variable {S T : Set ℕ}

/-- An inadmissible tag goes to one fixed invalid tag.
It still occupies the requested reader slot. -/
def rename (T : Set ℕ) (v : Tag) : Tag := if v.Good T then v else ⟨0,0⟩

def book (T : Set ℕ) (c : Book) : Book := (fun z => (z.1,rename T z.2)) '' c

def page (T : Set ℕ) : Page → Page
  | .fresh => .fresh
  | .dead => .dead
  | .live a m c s => .live a m (book T c) s

def sendJob (T : Set ℕ) : Job → Job
  | .reserve r t => .reserve r (rename T t)
  | o => o

def send (T : Set ℕ) : Command → Command
  | .job o => .job (sendJob T o)
  | .base o => .base o

theorem reserved (T : Set ℕ) (c : Book) (r : Reader) :
    Reserved (book T c) r ↔ Reserved c r := by
  constructor
  · rintro ⟨v,⟨j,t⟩,ht,h⟩
    obtain rfl : j = r := congrArg Prod.fst h
    exact ⟨_,ht⟩
  · rintro ⟨t,ht⟩; exact ⟨_,(r,t),ht,rfl⟩

theorem good (h : T ⊆ S) (v : Tag) : (rename T v).Good S ↔ v.Good T := by
  unfold rename
  split
  next hv => exact iff_of_true ⟨h hv.1,hv.2⟩ hv
  next hv => simp [hv]; exact fun a => (Nat.lt_irrefl 0) a.2

theorem intact {c : Book} (h : ∀ r t, (r,t) ∈ c → t.Good T) : book T c = c := by
  ext ⟨r,t⟩
  constructor
  · rintro ⟨⟨j,v⟩,hv,he⟩
    have e : (j,v) = (r,t) := by simpa [rename,h _ _ hv] using he
    exact e ▸ hv
  · exact fun he => ⟨(r,t),he,by simp [rename,h _ _ he]⟩

theorem coherent (h : T ⊆ S) (c : Book) : Coherent S (book T c) ↔ Coherent T c := by
  constructor
  · intro hc
    have he (r t) (ht : (r,t) ∈ c) : t.Good T :=
      (good h t).mp (hc.good _ _ ⟨(r,t),ht,rfl⟩)
    rw [intact he] at hc
    exact ⟨he,hc.near,hc.same⟩
  · intro hc
    rw [intact hc.good]
    exact ⟨fun r t ht => ⟨h (hc.good r t ht).1,(hc.good r t ht).2⟩,hc.near,hc.same⟩

theorem same (h : T ⊆ S) (a : Name) (c : Book) (s : Trials) (r : Pt) (j d : Hue) (g : Bool) :
    answer S a (book T c) s r j d g = answer T a c s r j d g := by
  simp only [answer,coherent h,reserved]
  split
  next ht => rw [intact ht.1.good]
  · rfl

theorem action (h : T ⊆ S) (o : Job) (z : Page) :
    act S (sendJob T o) (page T z) = (page T (act T o z).1,(act T o z).2) := by
  cases o <;> cases z <;>
    simp only [sendJob,page,act,reserved,same h] <;> (try split_ifs) <;>
    simp [failed,book,Set.image_insert_eq]

def simulation (h : T ⊆ S) : Simulation (library T) (library S) where
  state z := (z.1,page T z.2)
  send := send T
  receive := id
  next := by
    rintro (o|o) ⟨s,z⟩
    · rfl
    · exact congrArg (fun w : Page × Reply => (s,w.1)) (action h o z)
  response := by
    rintro (o|o) ⟨s,z⟩
    · rfl
    · have he := congrArg (fun w : Page × Reply => ((0 : Letter),w.2)) (action h o z)
      exact he

end Include

end TruthMines.CycleLibrary
