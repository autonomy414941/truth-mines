module

public import TruthMines.Results.EqualPower.Switch

/-!
# Stopping the two-process simulation just before a decisive enrollment
-/

@[expose] public section

namespace TruthMines.Results.EqualPower

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus

namespace Joint

variable {I K V : Type}

variable {x y : C I K V} {p q : Bool} {i : I} {s t : Dor} {n : ℕ}
  {a b : Ticket} {f g : Letter → Code I K V}

open Plan

variable {u : Plan} {h : Flags}

/-- Replace a probe by a constant continuation, a first enrollment by
a flag update and ticket 5 by a query of the two flags. Stop at the
other decisive ticket without performing it. -/
noncomputable def project (i : I) (u : Plan) (p : Bool) : Code I K V → Code I K V
  | .done d => .done d
  | .ask (.use j z) k =>
    if j = i then
      match z with
      | .base o => .ask (.use j (.base o)) fun r => project i u p (k r)
      | .reveal => .ask (peek j) fun _ => project i u p (k (1 : Letter))
      | .enroll t =>
        if t = u.stop then .done p
        else if t = .t5 then
          .ask (peek j) fun r => if r = (0 : Letter) then .done (!p) else project i u p (k (0 : Letter))
        else .ask (put j (stamp t)) fun _ => project i u p (k (0 : Letter))
    else .ask (.use j z) fun r => project i u p (k r)
  | .ask .read k => .ask .read fun r => project i u p (k r)
  | .ask (.write t v) k => .ask (.write t v) fun r => project i u p (k r)
  | .ask (.post t v) k => .ask (.post t v) fun r => project i u p (k r)

theorem project_away {c : Cmd I K V} {k : c.Result → Code I K V} (ha : Away i c) :
    project i u p (.ask c k) = .ask c (fun r => project i u p (k r)) := by
  cases c with
  | read | write | post => rfl
  | use j z =>
    change Command at z
    cases z with
    | base => simp [project]
    | reveal | enroll =>
      change j ≠ i at ha
      simp only [project,ite_eq_right ha]

theorem project_peek : project i u p (.ask (peek i) f) =
    .ask (peek i) (fun _ => project i u p (f 1)) := by simp [project,peek]

theorem project_stop : project i u p (.ask (put i u.stop) f) = .done p := by
  simp [put,project]

theorem project_last : project i u p (.ask (put i .t5) f) =
    .ask (peek i) (fun r => if r = (0 : Letter) then .done (!p) else project i u p (f 0)) := by
  have he : Ticket.t5 ≠ u.stop := by unfold stop; split <;> decide
  simp [put,project,he,peek]

theorem project_stamp (ha : a ≠ u.stop) (hb : a ≠ .t5) :
    project i u p (.ask (put i a) f) = .ask (put i (stamp a)) (fun _ => project i u p (f 0)) := by
  simp [put,project,ha,hb]

theorem classify_call (i : I) (c : Cmd I K V) :
    Away i c ∨ c = peek i ∨ ∃ a, c = put i a := by
  cases c with
  | read | write | post => exact .inl trivial
  | use j z =>
    change Command at z
    by_cases hj : j = i
    · subst j
      cases z with
      | base => exact .inl trivial
      | reveal => exact .inr (.inl rfl)
      | enroll a => exact .inr (.inr ⟨a,rfl⟩)
    · left; cases z <;> first | exact hj | exact trivial

theorem project_short {z : Code I K V} (hz : z.Short n) :
    (project i u p z).Short n := by
  induction z generalizing n with
  | done => exact trivial
  | ask c k ih =>
    obtain ⟨j,hj,hk⟩ := hz
    rcases classify_call i c with ha | rfl | ⟨a,rfl⟩
    · rw [project_away ha]; exact ⟨j,hj,fun r => ih r (hk r)⟩
    · change Letter → Code I K V at k
      rw [project_peek]; exact ⟨j,hj,fun _ => ih _ (hk _)⟩
    · change Letter → Code I K V at k
      by_cases h : a = u.stop
      · subst a; rw [project_stop]; exact trivial
      by_cases e : a = .t5
      · subst a
        rw [project_last]
        refine ⟨j,hj,fun r => ?_⟩
        dsimp only
        split
        · exact trivial
        · exact ih _ (hk _)
      · rw [project_stamp h e]; exact ⟨j,hj,fun _ => ih _ (hk _)⟩

end Joint

end TruthMines.Results.EqualPower
