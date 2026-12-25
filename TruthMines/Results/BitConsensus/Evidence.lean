module

public import TruthMines.Results.BitConsensus.Algorithm

/-!
# Evidence carried by the local state

In a partially completed pass, each position absent from the
remaining list is justified by a read since the previous pass.
Finished passes form a series of identical observations. Discarding
a mismatched pass leaves the origin of the private vote unchanged.
-/

@[expose] public section

namespace TruthMines.Results.BitConsensus

open Finset Function

variable {k : ℕ} {a b d l s t u : ℕ} {i j : Worker k} {x y : Bit k} {v z : Bool}

variable {E : Trace k} {P : Finset (Worker k)} {B : Finset (Bit k)} {w : Word k}

namespace Trace

def Record (E : Trace k) (i : Worker k) (t : ℕ) : Local k → Prop
  | .scan z n w todo buf =>
    ∃ a b, E.Origin i z a t ∧ b ≤ t ∧ Series (E.Read w) n a b ∧
      ∀ x ∉ todo, ∃ s, b ≤ s ∧ s ≤ t ∧ E.mem s x = buf x
  | .put x v => ∃ z w, E.Certified i z w t ∧ k ≤ (positions w v).card ∧
    (z ≠ v → k < (positions w v).card) ∧ ∀ y, y < x → w y = v
  | .done v => ∃ z, E.Certified i z (fun _ => v) t

theorem Origin.extend (h : E.Origin i z a t)
    (step : E.writes t = true → E.who t ≠ i) : E.Origin i z a (t+1) := by
  have ext (c) (q : E.Quiet i c t) : E.Quiet i c (t+1) := by
    intro l lo hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|e
    · exact step
    exact q l lo e
  rcases h with ⟨q,eq⟩|⟨g,hg,hw,hi,q,eq⟩
  · exact .inl ⟨ext _ q,eq⟩
  exact .inr ⟨g,hg,hw,hi,ext _ q,eq⟩

theorem Certified.extend (h : E.Certified i z w t)
    (step : E.writes t = true → E.who t ≠ i) : E.Certified i z w (t+1) := by
  obtain ⟨a,b,o,hb,seq⟩ := h
  exact ⟨a,b,o.extend step,by omega,seq⟩

theorem Record.extend {c : Local k} (h : E.Record i t c)
    (step : E.writes t = true → E.who t ≠ i) : E.Record i (t+1) c := by
  cases c with
  | scan z n w todo buf =>
    obtain ⟨a,b,o,hb,seq,read⟩ := h
    refine ⟨a,b,o.extend step,by omega,seq,?_⟩
    intro x hx
    obtain ⟨s,lo,hi,eq⟩ := read x hx
    exact ⟨s,lo,by omega,eq⟩
  | put x v =>
    obtain ⟨z,w,cert,g⟩ := h
    exact ⟨z,w,cert.extend step,g⟩
  | done v =>
    obtain ⟨z,cert⟩ := h
    exact ⟨z,cert.extend step⟩

theorem record_fresh (h : E.Origin i z t t) : E.Record i t (fresh k z) :=
  ⟨t,t,h,le_rfl,.nil t,fun x hx => (hx (List.mem_finRange x)).elim⟩

theorem record_plan (h : E.Certified i z w t) : E.Record i t (plan z w) := by
  unfold plan
  dsimp only
  split
  next e =>
    obtain ⟨le,strict⟩ := majority_spec w z
    refine ⟨z,w,h,le,strict,?_⟩
    intro y hy
    by_contra ne
    exact hy.not_ge (min'_le _ y (mem_positions.mpr (Bool.eq_not_of_ne ne)))
  next e =>
    have eq : w = fun _ => majority w z := by
      funext y
      by_contra ne
      exact e ⟨y,mem_positions.mpr (Bool.eq_not_of_ne ne)⟩
    exact ⟨z,eq ▸ h⟩

variable {n : ℕ} {todo : List (Bit k)} {buf : Word k}

theorem record_read
    (before : E.Record i t (.scan z n w (x::todo) buf))
    (step : E.writes t = true → E.who t ≠ i) :
    E.Record i (t+1) (.scan z n w todo (update buf x (E.mem t x))) := by
  obtain ⟨a,b,o,hb,seq,read⟩ := before
  refine ⟨a,b,o.extend step,by omega,seq,?_⟩
  intro y hy
  by_cases e : y = x
  · subst y
    exact ⟨t,hb,by omega,by simp⟩
  obtain ⟨s,lo,hi,eq⟩ := read y (by simp [e,hy])
  exact ⟨s,lo,by omega,by simp [e,eq]⟩

theorem record_finish (h : E.Record i t (.scan z n w [] buf)) :
    E.Record i t (finish z n w buf) := by
  obtain ⟨a,b,o,hb,seq,read⟩ := h
  have ab := seq.order
  unfold finish
  split
  next e =>
    have same : Series (E.Read buf) n a b := by
      rcases e with rfl|rfl
      · cases seq; exact .nil _
      exact seq
    have more := same.snoc hb (fun x => read x (by simp))
    split
    next enough =>
      apply record_plan (z := z)
      have long : Series (E.Read buf) (n+1-rounds k + rounds k) a t :=
        by rw [Nat.sub_add_cancel enough]; exact more
      obtain ⟨s,left,right⟩ := long.split
      exact ⟨s,t,o.later left.order,le_rfl,right⟩
    exact ⟨a,t,o,le_rfl,more,fun x hx => (hx (List.mem_finRange x)).elim⟩
  exact record_fresh (o.later (ab.trans hb))

end Trace

end TruthMines.Results.BitConsensus
