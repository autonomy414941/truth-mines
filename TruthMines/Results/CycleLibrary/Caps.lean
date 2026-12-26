module

public import TruthMines.Results.CycleLibrary.Unroll

/-!
# Bounds on every truncated branch and exclusion of helper logs
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

namespace Library
variable {I R V U : Type} {S T : Set ℕ} {M : Library S I R V U} {b N k m : ℕ}
  {e : Test b} {p q : Reader} {d : Hue} {l : List Reader}
variable {D E G : Type}

def Plain : Words Reader S I R V D → Prop
  | .done _ => True
  | .ask c f => (∀ p v, c ≠ .post p v) ∧ ∀ a, Plain (f a)

theorem cut_plain (M : Library S I R V U) (p : Reader) (o : Command) (out : U × Output → D)
    (k : ℕ) (z : Local U) : Plain (M.cut p o out k z) := by
  induction k generalizing z with
  | zero => exact trivial
  | succ k ih =>
    rw [cut,Plain]
    constructor
    · cases z with
      | idle => intro p v he; cases he
      | busy => exact M.ordinary _ _
    · intro a; cases M.after p o z a
      · exact ih _
      · exact trivial

theorem plain_play (M : Library S I R V U) (N : ℕ) (l : List Reader) (p : Reader) :
    Plain (((M.plan N).run l).pc p) := by
  induction l using List.reverseRecOn generalizing p with
  | nil =>
    simp only [run_nil,plan,front]; split
    · exact trivial
    · exact M.cut_plain ..
  | append_singleton l q ih =>
    rw [run_append,run_cons,run_nil]
    by_cases h : p = q
    · subst q
      have hh := ih p
      cases he : ((M.plan N).run l).pc p with
      | done => rw [frozen he]; exact hh
      | ask c f =>
        rw [he,Plain] at hh
        rw [moved he]
        simpa only [update_self] using hh.2 (c.eval p ((M.plan N).run l).mem).2
    · rw [other h]; exact ih _

theorem bind_two (t : Words Reader S I R V D) (f : D → Words Reader S I R V E)
    (g : E → Words Reader S I R V G) : (t.bind f).bind g = t.bind (fun a => (f a).bind g) := by
  induction t with
  | done => rfl
  | ask c f ih =>
    simp only [Tree.bind_ask]
    exact congrArg (Tree.ask c) (funext ih)

theorem final_bound (M : Library S I R V U) (N : ℕ) (e : Test b) (d : Hue) :
    (launch (request (M.plan N) e) d).Bound (3*N) := by
  have two (p r : Reader) (t : Tag) (a : U) :
      ((M.queryTree N p r t N (.idle a)).bind (respond d)).Short (N+N) := by
    refine M.short _ _ _ _ _ _ (fun v => ?_)
    exact (M.short p _ _ N _ (fun u => .done _) (m := 0) (fun _ => trivial))
  intro p
  simp only [launch,request,appendCode,plan,front]
  split
  · exact (two p (e.role p) (e.vertex p) (M.init p)).mono (by omega)
  · rw [bind_two,show 3*N = N+(N+N) by omega]
    exact M.short _ _ _ _ _ _ (fun v => two _ _ _ _)

theorem request_run (M : Library S I R V U) (N : ℕ) (e : Test b) (l : List Reader) :
    (request ((M.plan N).run l) e).Bound (3*N) := by
  obtain ⟨r,_,he⟩ := append_run (M.plan N) l (fun p f => f (e.role p) (e.vertex p))
  unfold request; rw [←he]; exact bound_run (M.request_bound N e) _

theorem extension (M : Library S I R V U) (N : ℕ) (e : Test b) (d : Hue) (l r : List Reader) :
    ∃ t, (launch (request (M.plan N) e) d).run t =
      launch ((request ((M.plan N).run l) e).run r) d := by
  obtain ⟨u,_,he⟩ := append_run (M.plan N) l (fun p f => f (e.role p) (e.vertex p))
  obtain ⟨t,_,ht⟩ := append_run (request (M.plan N) e) (u++r) (fun _ => respond d)
  rw [run_append (request ..) u,request,he] at ht
  exact ⟨t,ht⟩

end Library

end TruthMines.Results.CycleLibrary
