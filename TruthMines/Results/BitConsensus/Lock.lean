module

public import TruthMines.Results.BitConsensus.Budget

/-!
# Bounding all future opposing swaps

When at most k positions could have supplied the opposing bit,
a process can post it only by breaking a tie with its private vote.
If the process has already swapped in the interval, a return value
that could break this tie itself costs one of those positions.
Thus only the first swap per process can oppose the reference bit.
-/

@[expose] public section

namespace TruthMines.Results.BitConsensus

open Finset Function

variable {k : ℕ} {a b d l s t u : ℕ} {i j : Worker k} {x y : Bit k} {v z : Bool}

variable {E : Trace k} {P : Finset (Worker k)} {B : Finset (Bit k)} {w : Word k}

namespace Trace

/-- Potentially stale writers. A process outside P must either start by
posting v or be acting from the very beginning with proposal v. -/
def Free (E : Trace k) (v : Bool) (P : Finset (Worker k)) (a b : ℕ) :=
  ∀ t, a ≤ t → t < b → E.Opposes v t → E.Quiet (E.who t) a t →
    E.who t ∈ P ∨ (a = 0 ∧ E.input (E.who t) = v)

theorem Law.first_only (h : E.Law) (H : E.All v B a)
    (bound : B.card + (E.against v a t).card ≤ k) (ho : E.Opposes v t) :
    E.Quiet (E.who t) a t ∧ (a = 0 → E.input (E.who t) ≠ v) := by
  obtain ⟨z,w,⟨s,u,origin,hu,cert⟩,low,strict,_⟩ := h.evidence t ho.1
  obtain ⟨d,hd,_,read⟩ := cert.one (rounds_pos k)
  rcases origin with ⟨hq,hz⟩ | ⟨g,hg,hw,_,hq,hz⟩
  · refine ⟨fun l _ hl => hq l (Nat.zero_le _) hl,?_⟩
    rintro rfl eq
    have le := h.seen H (Nat.zero_le _) hu read ho.2
    exact (not_lt.mpr (le.trans bound)) (strict (by rw [hz,eq,ne_comm]; exact ho.2))
  by_cases ga : g < a
  · exact ⟨fun l hl => hq l (ga.trans_le hl),by omega⟩
  have as' : a ≤ s := by omega
  have le := h.seen H (as'.trans hd) hu read ho.2
  have eq : z = E.value t := by_contra fun e =>
    (not_lt.mpr (le.trans bound)) (strict e)
  have old : E.old g ≠ v := by rw [← hz,eq]; exact ho.2
  obtain ⟨D,hD,drop⟩ :=
    h.after_old H (le_of_not_gt ga) (show g < t by omega) hw old
  have := h.seen hD (show g+1 ≤ d by omega) hu read ho.2
  omega

theorem count_first
    (first : ∀ t ∈ E.against v a b, E.who t ∈ P ∧ E.Quiet (E.who t) a t) :
    (E.against v a b).card ≤ P.card := by
  apply card_le_card_of_injOn E.who (fun t ht => (first t ht).1)
  intro s hs t ht eq
  obtain ⟨as',_,hw,_⟩ := mem_against.mp hs
  obtain ⟨at',_,gw,_⟩ := mem_against.mp ht
  rcases lt_trichotomy s t with e|e|e
  · exact ((first t ht).2 s as' e hw eq).elim
  · exact e
  · exact ((first s hs).2 t at' e gw eq.symm).elim

theorem Law.locked (h : E.Law) (H : E.All v B a)
    (limit : B.card + P.card ≤ k) (free : E.Free v P a b) :
    (E.against v a b).card ≤ P.card := by
  apply count_first
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    obtain ⟨ha,hb,ho⟩ := mem_against.mp ht
    have le : (E.against v a t).card ≤ P.card := by
      apply count_first
      intro s hs
      obtain ⟨lo,hi,opp⟩ := mem_against.mp hs
      exact ih s hi (mem_against.mpr ⟨lo,hi.trans hb,opp⟩)
    obtain ⟨hq,he⟩ := h.first_only H (by omega) ho
    refine ⟨?_,hq⟩
    rcases free t ha hb ho hq with mem|⟨e,g⟩
    · exact mem
    exact (he e g).elim

end Trace

end TruthMines.Results.BitConsensus
