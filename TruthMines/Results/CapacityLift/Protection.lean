module

public import TruthMines.Results.CapacityLift.Route

/-! The outer checksum protects label differences. The inner checksum
protects differences within a single label pattern. -/

@[expose] public noncomputable section

open scoped Classical
open Finset SimpleGraph
namespace TruthMines.Results.CapacityLift

variable {A J V I : Type} {d : ℕ} [Fintype A] [Nonempty A] [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {P : Plan A J d} {label : V → A}
    {X Y : Row V A d → J → V}

def pattern (label : V → A) (X : Row V A d → J → V) (r : Row V A d) :=
  label ∘ X r

def Lost (G : SimpleGraph V) (X Y : Row V A d → J → V)
    (m n : J → Row V A d) : Prop :=
  ∀ r i, G.Adj (X r i) (Y r i) → m i = r ∧ n i = r

namespace Route

variable {s : Row V A d → J → A} (R : Route P s)

def key (X : Row V A d → J → V) (i : J) := check (fun k => X (R.pick i k) i)

def mark (X : Row V A d → J → V) (i : J) := R.pick i (R.key X i)

theorem read (X : Row V A d → J → V) (i : J) {k : V} {t : Fin d} {a : A}
    (h : R.mark X i = (k,t,a)) : check (fun b => s (k,t,b) i) = a := by
  have g : R.key X i = k := (R.group i _).symm.trans (congrArg Prod.fst h)
  have he := R.test i (R.key X i)
  unfold mark at h
  rw [h, g] at he
  exact he.symm

theorem same_pattern {S : Route P (pattern label X)} {T : Route P (pattern label Y)}
    (sep : Separates G label) (h : Lost G X Y (S.mark X) (T.mark Y)) :
    pattern label X = pattern label Y := by
  funext r i
  obtain ⟨k,t,a⟩ := r
  by_contra ne
  obtain ⟨hx,hy⟩ := h (k,t,a) i (sep _ _ ne)
  refine ne (recover ((S.read X i hx).trans (T.read Y i hy).symm) a ?_)
  intro b hb
  by_contra ne'
  have e := (h (k,t,b) i (sep _ _ ne')).1
  exact hb (congrArg (fun r => r.2.2) (e.symm.trans hx))

theorem changed (h : Lost G X Y (R.mark X) (R.mark Y))
    (locality : ∀ r i, X r i ≠ Y r i →
      ∃ j, P.part (s r) i = P.part (s r) j ∧ G.Adj (X r j) (Y r j))
    (i : J) (k : V) (ne : X (R.pick i k) i ≠ Y (R.pick i k) i) :
    k = R.key X i := by
  obtain ⟨j,hb,adj⟩ := locality _ _ ne
  have e := (h _ _ adj).1
  have g : R.key X j = k := (R.group j _).symm.trans
    ((congrArg Prod.fst e).trans (R.group i k))
  unfold mark at e
  rw [g] at e
  obtain rfl := R.unique i j k e.symm hb
  exact g.symm

theorem no_edge (h : Lost G X Y (R.mark X) (R.mark Y))
    (locality : ∀ r i, X r i ≠ Y r i →
      ∃ j, P.part (s r) i = P.part (s r) j ∧ G.Adj (X r j) (Y r j)) :
    ∀ r i, ¬ G.Adj (X r i) (Y r i) := by
  intro r i adj
  obtain ⟨hx,hy⟩ := h _ _ adj
  have e : R.key X i = R.key Y i := (R.group i _).symm.trans
    ((congrArg Prod.fst (hx.trans hy.symm)).trans (R.group i _))
  have same := recover e (R.key X i) fun k hk =>
    by_contra fun ne => hk (R.changed h locality i k ne)
  rw [← hx] at adj
  exact adj.ne same

end Route

end TruthMines.Results.CapacityLift
