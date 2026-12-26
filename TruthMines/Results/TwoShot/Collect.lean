module

public import TruthMines.Results.TwoShot.Interpolate

/-!
# Collecting the local data for the second action
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Wire
variable {L : Log P T} {a b : P → ℕ} {U : Set P}

abbrev Report (P : Type) (T : Object) := P × List P × Board P T

noncomputable def collect (A : Atlas P T) (p : P) (r : T.Reply) : Program P T (Report P T) :=
  (publish p .reply (.answer r)).bind fun _ =>
    (catalog p A.actors).bind fun d =>
      (publish p .ready (.orders d)).bind fun _ =>
        (lock p A.actors p).bind fun w =>
          look.bind fun B => .done (w,d w,B)

def collectTags (l : List P) (j : Tag P) : Prop :=
  Only .reply j ∨ catalogTags l j ∨ Only .ready j ∨ lockTags l j ∨ False ∨ False

def collects (l : List P) := 1 + (l.length + (1 + (3*l.length + (1+0))))

theorem collect_cost (A : Atlas P T) (p : P) (r : T.Reply) :
    Budget (collectTags A.actors) (collects A.actors) 0 (collect A p r) :=
  (pub_cost _ _ _).bind fun _ => (catalog_cost _ _).bind fun _ =>
    (pub_cost _ _ _).bind fun _ => (lock_cost _ _ _).bind fun _ =>
      look_cost.bind fun _ => ret_cost _

variable {A : Atlas P T} {r : Replies P T} {rep : P → Report P T}

theorem collect_spec [Fintype P] (hL : Start L)
    (h : All L (collectTags A.actors) (fun p => collect A p (r p)) a b rep) :
    ∃ t s : P → ℕ, ∃ H, Posted L Set.univ .reply (fun p => .answer (r p)) t ∧
      (∀ p, a p ≤ t p ∧ t p < s p ∧ s p < b p ∧ s p < L.len) ∧
      (∀ p q, q ∈ visible (rep p).2.2 ↔ t q < s p) ∧
      Views A.x r (fun p => (rep p).2.2) (fun p => (rep p).1) (fun p => (rep p).2.1) H := by
  let : Nonempty P := ⟨(A.x.onto true).choose⟩
  let : Nonempty (Board P T) := ⟨fun _ => (.object,.blank)⟩
  unfold All collectTags collect at h
  obtain ⟨_,i,h₁,h⟩ := h.split (fun _ => (pub_cost _ _ _).uses)
    (fun _ _ => ((catalog_cost _ _).bind fun _ => (pub_cost _ _ _).bind fun _ =>
      (lock_cost _ _ _).bind fun _ => look_cost.bind fun _ => ret_cost _).uses)
    (by simp [Only,lockTags_iff,catalogTags_iff])
  obtain ⟨d,j,h₂,h⟩ := h.split (fun _ => (catalog_cost _ _).uses)
    (fun _ _ => ((pub_cost _ _ _).bind fun _ => (lock_cost _ _ _).bind fun _ =>
      look_cost.bind fun _ => ret_cost _).uses)
    (by simp [Only,lockTags_iff,catalogTags_iff]; grind)
  obtain ⟨_,m,h₃,h⟩ := h.split (fun _ => (pub_cost _ _ _).uses)
    (fun _ _ => ((lock_cost _ _ _).bind fun _ => look_cost.bind fun _ => ret_cost _).uses)
    (by simp [Only,lockTags_iff])
  obtain ⟨w,n,h₄,h⟩ := h.split (fun _ => (lock_cost _ _ _).uses)
    (fun _ _ => (look_cost.bind fun _ => ret_cost _).uses) (by simp)
  obtain ⟨B,k,h₅,h⟩ := h.split (fun _ => look_cost.uses)
    (fun _ _ => trivial) (by simp)
  obtain ⟨t,ht,post⟩ := publishing hL h₁
  choose H hc using fun e => catalog_spec hL A.full.1 h₂ e (A.full.2 e)
  obtain ⟨u,hu,readyPost⟩ := publishing hL h₃
  obtain ⟨src,align⟩ := lock_spec hL A.full.1 h₄
  obtain ⟨s,hs,snap⟩ := looking h₅
  have E : rep = fun p => (w p,d p (w p),B p) := funext fun p => (h.run p trivial).ret.1.symm
  rw [E]
  refine ⟨t,s,H,post,?_,?_,?_⟩
  · intro p
    have := ht.time p trivial
    have := h₂.le (p := p) trivial
    have := hu.time p trivial
    have := h₄.le (p := p) trivial
    have := hs.time p trivial
    have := h.le (p := p) trivial
    have := hs.len p trivial
    omega
  · intro p q
    simp [visible,snap p trivial,post _ _ (hs.len p trivial).le]
  · exact views post readyPost (fun p =>
      ⟨(ht.time p trivial).2,(hu.time p trivial).1,(hu.time p trivial).2,
        h₄.le trivial,(hs.time p trivial).1,(hs.len p trivial).le⟩)
      (fun p => h₂.le trivial) hc A.full src align (fun p => snap p trivial)

end Wire

end TruthMines.Results.TwoShot
