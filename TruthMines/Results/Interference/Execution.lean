module

public import TruthMines.Results.Interference.Protocol

/-!
# Executing one batch

Executing a batch uses one linear extension of its precedence order.
Distinct events poised at the same time have distinct callers. Hence
the chosen operations really do take place. We keep all results for
callers outside the batch fixed.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function

namespace Protocol

variable {P D S U V : Type} [DecidableEq P] [DecidableEq U]
  {M : Protocol P D S U V} {R : Plan M}
  {x y : State P D S V} {s a b : Finset (P × U)} {e : P × U} {i : P}

def Team (M : Protocol P D S U V) (x : State P D S V) (s : Finset (P × U)) : Prop :=
  ∀ e ∈ s, M.Poised x e

noncomputable def batch (M : Protocol P D S U V) (R : Plan M)
    (s : Finset (P × U)) (x : State P D S V) : State P D S V :=
  R.visit (fun e => M.step e.1) s x

omit [DecidableEq P] [DecidableEq U] in
theorem Team.sub (h : M.Team x s) (sub : a ⊆ s) : M.Team x a :=
  fun e he => h e (sub he)

theorem Team.separate (h : M.Team x s) (sub : a ⊆ s)
    (he : e ∈ s \ a) : ∀ b ∈ a, e.1 ≠ b.1 := by
  obtain ⟨es,ea⟩ := mem_sdiff.mp he
  intro b hb eq
  have g := (h e es).unique (h b (sub hb)) eq
  exact ea (g.symm ▸ hb)

theorem Team.after (h : M.Team x s) (fits : R.Fits x.mem s) (he : R.Ready s e) :
    M.Team (M.step e.1 x) (s.erase e) := by
  intro b hb
  obtain ⟨ne,hb⟩ := mem_erase.mp hb
  have diff : b.1 ≠ e.1 := fun k => ne ((h b hb).unique (h e he.1) k)
  obtain ⟨a,f,ha,hf⟩ := h b hb
  refine ⟨a,f,by rwa [other _ _ _ _ diff],?_⟩
  rw [(h e he.1).perform.1]
  exact R.retains (fits e he.1 b hb ne.symm) (he.2 b hb) _ _ _ ha hf

theorem batch_outside (M : Protocol P D S U V) (R : Plan M) (x : State P D S V)
    (out : ∀ e ∈ s, i ≠ e.1) : (M.batch R s x).pc i = x.pc i := by
  unfold batch
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [Rule.visit_empty]
    have he := (R.ready hs).choose_spec.1
    rw [Rule.visit_first _ _ _ hs,ih _ (erase_ssubset he) _ (fun b hb =>
      out b (mem_erase.mp hb).2),other _ _ _ _ (out _ he)]

theorem Team.finish (h : M.Team x s) (fits : R.Fits x.mem s) (sub : a ⊆ s)
    (lo : Batch.Lower R.prior s a) : M.Team (M.batch R a x) (s \ a) := by
  induction a using Finset.strongInductionOn generalizing x s with
  | _ a ih =>
    rcases a.eq_empty_or_nonempty with rfl | ha
    · simpa only [batch,Rule.visit_empty,sdiff_empty]
    let j := (R.ready ha).choose
    have hj : R.Ready a j := (R.ready ha).choose_spec
    have hs : R.Ready s j := ⟨sub hj.1,fun i hi e => hj.2 i (lo i hi ⟨j,hj.1,e⟩) e⟩
    have step : M.batch R a x = M.batch R (a.erase j) (M.step j.1 x) :=
      R.visit_first _ _ ha
    have ok : R.Fits (M.step j.1 x).mem (s.erase j) := by
      rw [(h j hs.1).perform.1]; exact fits.after hs.1
    rw [step,← Batch.diff_left hj.1]
    apply ih _ (erase_ssubset hj.1) (h.after fits hs) ok (erase_subset_erase j sub)
    exact fun i hi e => mem_erase.mpr ⟨(mem_erase.mp hi).1,
      lo i (mem_erase.mp hi).2 (e.mono (erase_subset ..))⟩

structure Result (M : Protocol P D S U V) (R : Plan M) (x : State P D S V)
    (s : Finset (P × U)) : Prop where
  mem : (M.batch R s x).mem = R.visit M.effect s x.mem
  time : (M.batch R s x).time = x.time + s.card
  input : (M.batch R s x).input = x.input
  reach : M.Reach x → M.Reach (M.batch R s x)

theorem Team.execute (h : M.Team x s) (fits : R.Fits x.mem s) : M.Result R x s := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · constructor <;> simp [batch,Rule.visit_empty]
    let e := (R.ready hs).choose
    have he : e ∈ s := (R.ready hs).choose_spec.1
    have ok : R.Fits (M.step e.1 x).mem (s.erase e) := by
      rw [(h e he).perform.1]; exact fits.after he
    have g := ih _ (erase_ssubset he) (h.after fits (R.ready hs).choose_spec) ok
    have step : M.batch R s x = M.batch R (s.erase e) (M.step e.1 x) :=
      R.visit_first _ _ hs
    obtain ⟨hm,ht⟩ := (h e he).perform
    constructor
    · rw [step,g.mem,hm,Rule.visit_first _ M.effect x.mem hs]
    · rw [step,g.time,ht,card_erase_of_mem he]
      have := card_pos.mpr hs
      omega
    · rw [step,g.input,input]
    · exact fun hx => step.symm ▸ g.reach (hx.step _)

/-- The fixed part of a history, with X the set of frozen processes. -/
def Agree (X : Finset P) (x y : State P D S V) : Prop :=
  x.mem = y.mem ∧ ∀ i ∉ X, x.pc i = y.pc i

variable {X : Finset P}

omit [DecidableEq U] in
theorem Agree.step (h : Agree X x y) (M : Protocol P D S U V) (hi : i ∉ X) :
    Agree X (M.step i x) (M.step i y) := by
  simp only [Protocol.step,h.2 i hi,h.1]
  split
  · exact h
  refine ⟨rfl,fun j hj => ?_⟩
  by_cases ne : j = i
  · subst j; simp
  simp [ne,h.2 _ hj]

theorem Agree.batch (h : Agree X x y) (R : Plan M) (hs : ∀ e ∈ s, e.1 ∉ X) :
    Agree X (M.batch R s x) (M.batch R s y) := by
  unfold Protocol.batch
  induction s using Finset.strongInductionOn generalizing x y with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | he
    · rwa [Rule.visit_empty,Rule.visit_empty]
    have hi := (R.ready he).choose_spec.1
    rw [Rule.visit_first _ _ _ he,Rule.visit_first _ _ y he]
    exact ih _ (erase_ssubset hi) (h.step M (hs _ hi)) fun e h => hs _ (mem_erase.mp h).2

end Protocol

end TruthMines.Results.Interference
