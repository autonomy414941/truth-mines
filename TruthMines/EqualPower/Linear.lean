module

public import TruthMines.EqualPower.Library

/-!
# Linearizability for a fixed finite script
-/

@[expose] public section

namespace TruthMines.EqualPower.Client

open Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open scoped Classical
open Role Phase

variable {I K V S : Type}

/-- Every completed operation has taken effect. At most one extra operation
per process can have taken effect, and that requires an outstanding call.
When idle, the last return must be the one in the serial history. -/
structure Fits (x : Scene I K V S) (y : Shadow) : Prop where
  count : ∀ p, board x p = y.phase p ∨
    ((x.pc p).busy = true ∧ later (board x p) = y.phase p)
  reply : ∀ p, (x.pc p).busy = false → (x.pc p).last = y.reply p

variable {x : Scene I K V S} {y : Shadow} {p : Role}

theorem Fits.ahead (h : Fits x y) : ahead (board x) y.phase := by
  intro j
  rcases h.count j with e | ⟨_,e⟩ <;> rw [← e]
  exact dist_later _

theorem Fits.idle (h : Fits x y) (e : (x.pc p).busy = false) : board x p = y.phase p := by
  rcases h.count p with u | ⟨b,_⟩
  · exact u
  · rw [e] at b; contradiction

theorem Fits.first (h : Fits x y) (ok : y.Correct) (s : Solo x p) :
    y.won = some (if p = a then 0 else 1) := by
  obtain ⟨hp,u,b,f⟩ := s
  exact goes_first ok.good hp ((h.idle b).symm.trans u) fun q ne =>
    (h.idle (f q ne).2).symm.trans (f q ne).1

namespace Library

variable (M : Library I K V S)

/-- Interleave the given steps with atomic applications of the product.
The inserted steps, in their order of insertion, form the serial history.
An insertion must lie inside its own operation's interval. A pending
operation with no insertion is left out of the history. -/
inductive Linear : List Role → Shadow → Prop
  | start : Linear [] .initial
  | physical {l y p} : Linear l y → ready (board (M.play l)) p →
      Fits (M.play (l ++ [p])) y → Linear (l ++ [p]) y
  | atomic {l y p} : Linear l y → ((M.play l).pc p).busy = true →
      board (M.play l) p = y.phase p → Linear l (y.tick p)

/-- The existential is inside the universal. No consistency is required
between the linearizations of different prefixes. -/
def Linearizable := ∀ l, M.Legal l → ∃ y, M.Linear l y

variable {M} {l : List Role}

theorem Linear.legal (h : M.Linear l y) : M.Legal l := by
  induction h with
  | start => exact .nil
  | physical _ en _ ih => exact .next ih en
  | atomic _ _ _ ih => exact ih

theorem Linear.fits (h : M.Linear l y) : Fits (M.play l) y := by
  induction h with
  | start => exact ⟨fun _ => .inl rfl,fun _ _ => rfl⟩
  | physical _ _ hf _ => exact hf
  | @atomic l y p _ b e ih =>
    constructor
    · intro q
      by_cases ne : q = p
      · subst q; exact .inr ⟨b,by simp [Shadow.tick,heighten,e]⟩
      · simpa only [Shadow.tick,heighten,update_of_ne ne] using ih.count q
    · intro q hq
      have ne : q ≠ p := by rintro rfl; rw [b] at hq; contradiction
      exact (ih.reply q hq).trans (update_of_ne ne _ _).symm

theorem Linear.serial (h : M.Linear l y) : y.Correct ∧
    ∀ m r, l = m ++ r → ∀ p, Solo (M.play m) p → y.won = some (if p = a then 0 else 1) := by
  induction h with
  | start =>
    refine ⟨Shadow.base,?_⟩
    rintro m r e p hp
    have hm := (List.append_eq_nil_iff.mp e.symm).1
    subst m; cases hp.2.1
  | @physical l y j _ _ hf ih =>
    refine ⟨ih.1,?_⟩
    intro m r e p s
    cases r using List.reverseRecOn with
    | nil =>
      rw [List.append_nil] at e
      subst m; exact hf.first ih.1 s
    | append_singleton r q =>
      rw [← List.append_assoc] at e
      have he := (List.append_inj' e (by simp)).1
      exact ih.2 m r he p s
  | @atomic l y p prev b e ih =>
    have en := (prev.legal.busy p b).mono e prev.fits.ahead
    obtain ⟨ok,st⟩ := ih.1.next en
    exact ⟨ok,fun m r he j s => st.keep (ih.2 m r he j s)⟩

theorem Linear.answer {d : Letter} (h : M.Linear l y) (hd : Finished (M.play l) d) :
    y.won = some d := by
  obtain ⟨p,hp,rfl⟩ := hd
  have b : ((M.play l).pc p).busy = false := by
    by_contra! e
    exact (h.legal.busy p (by simpa using e)).1 hp
  rw [h.fits.reply p b]
  exact h.serial.1.decided p ((h.fits.idle b).symm.trans hp)

end Library

end TruthMines.EqualPower.Client
