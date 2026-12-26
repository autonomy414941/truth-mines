module

public import TruthMines.Results.CycleLibrary.Interpret

/-!
# Cutting each invocation at a common depth
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

namespace Library
variable {I R V U : Type} {S T : Set ℕ} {M : Library S I R V U} {b N k m : ℕ}
  {e : Test b} {p q : Reader} {d : Hue} {l : List Reader}
variable {D E : Type} (M)

def cut (p : Reader) (o : Command) (out : U × Output → D) :
    ℕ → Local U → Words Reader S I R V D
  | 0, _ => .done (out (M.init p,0,false,∅))
  | k+1, z => .ask (M.ask p z) fun a =>
      (M.after p o z a).elim (cut p o out k) (fun v => .done (out v))

def lastTree (p r : Reader) (d : Hue) (o : Output) (k : ℕ) (z : Local U) :=
  M.cut p (lastJob r d o) (fun v => display r o v.2) k z

def receipt (N : ℕ) (p r : Reader) (v : U × Output) : Slip S I R V :=
  ⟨v.2.2.2,fun d => M.lastTree p r d v.2 N (.idle v.1)⟩

def queryTree (N : ℕ) (p r : Reader) (t : Tag) :=
  M.cut p (secondJob r t) (M.receipt N p r)

def onward (N : ℕ) (p : Reader) (v : U × Output) : Next S I R V :=
  fun r t => M.queryTree N p r t N (.idle v.1)

def markTree (N : ℕ) (p : Reader) :=
  M.cut p (firstJob p) (M.onward N p)

def front (N : ℕ) (p : Reader) : Words Reader S I R V (Next S I R V) :=
  if p = none then .done (M.onward N p (M.init p,0,false,∅))
  else M.markTree N p N (.idle (M.init p))

def plan (N : ℕ) : OpeningPlay S I R V := ⟨M.mem,M.front N⟩

def code (N : ℕ) (e : Test b) (d : Hue) (p : Reader) (k : ℕ) :
    Phase U → Words Reader S I R V Evidence
  | .marking z => ((M.markTree N p k z).bind fun f => f (e.role p) (e.vertex p)).bind (respond d)
  | .reserving z => (M.queryTree N p (e.role p) (e.vertex p) k z).bind (respond d)
  | .testing a z => (M.lastTree p (e.role p) d a k z).bind (fun t => .done (a.2.2,t))
  | .over v => .done (evidence (e.role p) v)

theorem short (p : Reader) (o : Command) (out : U × Output → D) (k : ℕ) (z : Local U)
    (f : D → Words Reader S I R V E) (hf : ∀ a, (f (out a)).Short m) :
    ((M.cut p o out k z).bind f).Short (k+m) := by
  induction k generalizing z with
  | zero => rw [cut,Tree.bind_done,Nat.zero_add]; exact hf _
  | succ k ih =>
    rw [cut,Tree.bind_ask]
    refine ⟨k+m,by omega,fun a => ?_⟩
    dsimp only
    cases M.after p o z a with
    | inl z => exact ih z
    | inr v => exact (hf v).mono (show m ≤ k+m by omega)

theorem short_cut (p : Reader) (o : Command) (out : U × Output → D) (k : ℕ) (z : Local U) :
    (M.cut p o out k z).Short k := by
  induction k generalizing z with
  | zero => exact trivial
  | succ k ih =>
    refine ⟨k,by omega,fun a => ?_⟩
    dsimp only
    cases M.after p o z a with
    | inl z => exact ih z
    | inr v => exact trivial

theorem front_bound (N : ℕ) : (M.plan N).Bound (3*N) := by
  intro p
  simp only [plan,front]; split
  · exact trivial
  · exact (M.short_cut ..).mono (by omega)

theorem request_bound (N : ℕ) (e : Test b) : (request (M.plan N) e).Bound (3*N) := by
  intro p
  simp only [request,appendCode,plan,front]; split
  · exact (M.short_cut ..).mono (by omega)
  · exact (M.short p _ (M.onward N p) N _ (fun g => g (e.role p) (e.vertex p)) (m := N)
      (fun _ => M.short_cut ..)).mono (show N+N ≤ 3*N by omega)
end Library

end TruthMines.Results.CycleLibrary
