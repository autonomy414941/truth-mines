module

public import TruthMines.Results.TwoShot.Collect

/-!
# Publishing the second call and the prerequisites used in choosing it
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Wire
variable {L : Log P T} {a b : P → ℕ} {U : Set P}

noncomputable def plan (A : Atlas P T) (p : P) (r : T.Reply) : Program P T (Option T.Op) :=
  (collect A p r).bind fun d =>
    (interpolate A p d.1 d.2.1 d.2.2).bind fun z =>
      (publish p .plan (.action z (visible d.2.2))).bind fun _ => .done z

def planTags (l : List P) (t : Tag P) : Prop :=
  collectTags l t ∨ pathScope t ∨ Only .plan t ∨ False

def planning (A : Atlas P T) := collects A.actors + (3*A.bound + (1+0))

theorem plan_cost (A : Atlas P T) (p : P) (r : T.Reply) :
    Budget (planTags A.actors) (planning A) 0 (plan A p r) :=
  (collect_cost _ _ _).bind fun _ => (interpolate_cost _ _ _ _ _).bind fun _ =>
    (pub_cost _ _ _).bind fun _ => ret_cost _

structure Released (L : Log P T) (A : Atlas P T) (r : Replies P T) (q : Queries P T)
    (need : P → P → Prop) (a b t u : P → ℕ) : Prop where
  times : ∀ p, a p ≤ t p ∧ t p < u p ∧ u p < b p
  first : Posted L Set.univ .reply (fun p => .answer (r p)) t
  action : Posted L Set.univ .plan (fun p => .action (q p) {j | need j p}) u
  req : ∀ j p, need j p → t j < u p
  ok : Compatible A r q need

theorem plan_spec [Fintype P] {A : Atlas P T} {r : Replies P T} {q : Queries P T}
    (hL : Start L) (h : All L (planTags A.actors) (fun p => plan A p (r p)) a b q) :
    ∃ need t u, Released L A r q need a b t u := by
  let : Nonempty P := ⟨(A.x.onto true).choose⟩
  let : Nonempty (Board P T) := ⟨fun _ => (.object,.blank)⟩
  unfold All planTags plan at h
  obtain ⟨d,k,h₁,h⟩ := h.split (fun _ => (collect_cost _ _ _).uses)
    (fun _ _ => ((interpolate_cost _ _ _ _ _).bind fun _ =>
      (pub_cost _ _ _).bind fun _ => ret_cost _).uses)
    (by simp [collectTags,Only,catalogTags_iff,lockTags_iff,pathScope]; grind)
  obtain ⟨z,m,h₂,h⟩ := h.split (fun _ => (interpolate_cost _ _ _ _ _).uses)
    (fun _ _ => ((pub_cost _ _ _).bind fun _ => ret_cost _).uses)
    (by simp [Only,pathScope]; grind)
  obtain ⟨_,n,h₃,h⟩ := h.split (fun _ => (pub_cost _ _ _).uses)
    (fun _ _ => trivial) (by simp)
  obtain ⟨t,s,H,first,times,vis,hv⟩ := collect_spec hL h₁
  obtain ⟨u,hu,act⟩ := publishing hL h₃
  have he : z = q := funext fun p => (h.run p trivial).ret.1
  subst q
  refine ⟨fun j p => j ∈ visible (d p).2.2,t,u,?_,first,act,?_,interpolate_spec hL hv h₂⟩
  · intro p
    have := times p
    have := h₂.le (p := p) trivial
    have := hu.time p trivial
    have := h.le (p := p) trivial
    omega
  · intro j p hj
    have := times p
    have := h₂.le (p := p) trivial
    have := hu.time p trivial
    have := (vis p j).mp hj
    omega

end Wire

end TruthMines.Results.TwoShot
