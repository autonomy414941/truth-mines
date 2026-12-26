module

public import TruthMines.Results.TwoShot.Plan

/-!
# One valid proposal per team, agreed before the first call
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Wire
variable {L : Log P T} {a b : P → ℕ} {U : Set P}

noncomputable def excluded (x : Contest P T) (p : P) :=
  (x.onto (!(x.team p))).choose

theorem eligible (x : Contest P T) (p : P) : p ≠ excluded x p := by
  have e : x.team (excluded x p) = !(x.team p) := (x.onto _).choose_spec
  intro he
  rw [← he] at e
  simp at e

noncomputable def nominate (x : Contest P T) (p : P) (v : Bool) : Program P T Unit :=
  (choose (excluded x p) .nomination (.bit v)).bind fun d => publish p .proposal d

def nomTags (t : Tag P) := Only .nomination t ∨ Only .proposal t

theorem nom_cost (x : Contest P T) (p : P) (v : Bool) :
    Budget nomTags 2 0 (nominate x p v) :=
  (vote_cost _ _ _).bind fun _ => pub_cost _ _ _

variable {x : Contest P T} {v : P → Bool} {d : P → Data P T}

theorem team_choice (hL : Start L) (h : All L (Only .nomination)
    (fun p => choose (excluded x p) .nomination (.bit (v p))) a b d) :
    ∃ values : Bool → Bool, (∀ b, ∃ p, v p = values b) ∧
      ∀ p, d p = .bit (values (x.team p)) := by
  have hh (p : P) : ∃ t, L.At p t (submit (excluded x p) .nomination (.bit (v p))) ∧
      L.Quiet p (a p) t ∧ L.Quiet p (t+1) (b p) ∧
      d p = electAt L (excluded x p) .nomination (.bit (v p)) t := by
    obtain ⟨t,_,_,ht,q,r⟩ := seenLog (h.run p trivial)
    exact ⟨t,ht,q,r.ret.2,r.ret.1.symm.trans (congrArg (elect .nomination (.bit (v p)))
      (ite_eq_right (eligible x p)))⟩
  choose t ht using hh
  have agree (p q : P) (he : x.team p = x.team q) : d p = d q := by
    have ee : excluded x p = excluded x q := congrArg (fun b => (x.onto (!b)).choose) he
    rw [(ht p).2.2.2,(ht q).2.2.2,ee]
    exact unanimous (ee ▸ (ht p).1) (ee ▸ eligible x p) (ht q).1 (eligible x q)
  have valid (p : P) : ∃ q, d p = .bit (v q) := by
    obtain ⟨q,s,_,_,hs⟩ := elected hL (ht p).1 (eligible x p)
    obtain ⟨_,g,l⟩ := h.cover _ _ _ hs _ rfl rfl
    obtain ⟨he,u,u',_⟩ := ht q
    obtain ⟨_,ew⟩ := one he u u' hs g l
    exact ⟨q,((ht p).2.2.2).trans (submit_eq ew).2.2⟩
  choose q hq using valid
  refine ⟨fun b => v (q (x.onto b).choose),fun _ => ⟨_,rfl⟩,?_⟩
  intro p
  exact (agree p _ (x.onto (x.team p)).choose_spec.symm).trans (hq _)

theorem nominate_spec {d : P → Unit} (hL : Start L)
    (h : All L nomTags (fun p => nominate x p (v p)) a b d) :
    ∃ values : Bool → Bool, ∃ t : P → ℕ, (∀ b, ∃ p, v p = values b) ∧
      (∀ p, t p < b p) ∧ Posted L Set.univ .proposal (fun p => .bit (values (x.team p))) t := by
  let : Nonempty (Data P T) := ⟨.blank⟩
  unfold All nomTags nominate at h
  obtain ⟨z,k,h₁,h₂⟩ := h.split (fun _ => (vote_cost _ _ _).uses)
    (fun _ _ => (pub_cost _ _ _).uses) (by simp [Only])
  obtain ⟨values,hv,hz⟩ := team_choice hL h₁
  obtain ⟨t,ht,post⟩ := publishing hL h₂
  rw [funext hz] at post
  exact ⟨values,t,hv,fun p => (ht.time p trivial).2,post⟩

end Wire

end TruthMines.Results.TwoShot
