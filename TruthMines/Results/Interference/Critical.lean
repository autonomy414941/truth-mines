module

public import TruthMines.Results.Interference.Labels
public import TruthMines.Results.Interference.Bound
public import TruthMines.Results.Interference.Budget

/-!
# A critical configuration theorem for set agreement

A solution requires a reachable state where, after excluding f named
processes, all remaining processes are active and the simplicial
complex of compatible poised operations has nonzero reduced homology
in dimension s−1, with f + r s ≤ r k. We can always take r = 2. A stable
participant per nonempty compatible batch suffices for r = 1.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells.Space (On sum_eval)

open TruthMines.Core.Distributed.ExecutionCells (Box unitTerm)
open Cell

variable {P D S U V : Type} [Fintype P] [DecidableEq P] [Fintype D] [DecidableEq U]
  {M : Protocol P D S U V} {R : Plan M} {k : ℕ}

/-- A carrier moving the input boxes to terminal cells forces the decision bound. -/
theorem carrier_bound [LinearOrder D] [Nonempty D] (hs : M.Safe k)
    (g : Carrier.CanMove R k) : Fintype.card D ≤ k := by
  classical
  let f := Carrier.result R (Carrier.route R)
  let ok (B : Box P D) := B.full ∧ B.dim ≤ k
  let out (B : Box P D) (O : Finset D) :=
    if ok B then f B (fun y => label R y O) else 0
  have supp {B : Box P D} {O : Finset D} (ne : out B O ≠ 0) :
      B.full ∧ O.card ≤ k ∧ ∀ d ∈ O, ∃ i, d ∈ B i := by
    have hb : ok B := by by_contra v; simp [out,v] at ne
    rw [show out B O = _ from ite_eq_left hb] at ne
    obtain ⟨y,⟨hy,hd⟩,hne⟩ := On.exists_eval_ne_zero (Carrier.output g hb.1 hb.2).1 ne
    obtain ⟨a,ha,_,all⟩ := joint hy hd hne
    obtain ⟨hr,_,hi⟩ := ha.legal.history
    obtain ⟨card,valid⟩ := hs _ hr O (fun d hd => by
      obtain ⟨i,_,v⟩ := all d hd
      exact ⟨i,v⟩)
    refine ⟨hb.1,card,fun d hd' => ?_⟩
    obtain ⟨i,hid⟩ := valid d hd'
    exact ⟨i,hid ▸ ha.sub i (hi i)⟩
  apply TruthMines.Core.Distributed.ExecutionCells.BoxLabeling.bound (g := out)
  refine ⟨supp,?_⟩
  intro B O full size
  have hb : ok B := ⟨full,size⟩
  obtain ⟨sub,bd,augEq⟩ := Carrier.output g hb.1 hb.2
  have eq : out B = fun A => f B (fun y => label R y A) := by
    funext A; exact ite_eq_left hb
  have unit : f B (fun y => unitTerm y.dim O) = unitTerm B.dim O := by
    by_cases hr : O = ∅
    · subst O
      simpa [f,unitTerm,aug] using augEq
    rw [show unitTerm B.dim O = 0 by simp [unitTerm,hr]]
    exact On.eval_zero sub _ (fun _ _ => by simp [unitTerm,hr])
  unfold f at unit
  rw [eq,read_bd sub O,unit,bd,← Box.to_boxFaces (fun C => out C O) (fun _ e => (supp e).1)]
  refine congrArg (unitTerm B.dim O + ·) ?_
  rw [sum_eval]
  refine sum_congr rfl fun a ha => ?_
  have dim := Box.dim_cut ha
  have ok' : ok (B.cut a) := ⟨hb.1.cut ha,by have := hb.2; omega⟩
  exact (ite_eq_left ok').symm

/-- All cliques of the compatibility graph on the poised events of
processes outside X. -/
def Complex (R : Plan M) (x : State P D S V) (X : Finset P)
    (a : Finset (P × U)) :=
  (∀ e ∈ a, M.Poised x e ∧ e.1 ∉ X) ∧ R.Fits x.mem a

/-- Homological form of the critical configuration theorem. -/
theorem critical {r : ℕ} (cost : Budget R r) (hs : M.Safe k) (live : M.WaitFree)
    (many : k < Fintype.card D) :
    ∃ x X s, M.Reach x ∧ X.card + r*s ≤ r*k ∧
      (∀ i ∉ X, ∃ u, M.Poised x (i,u)) ∧ ¬Fills (Complex R x X) s := by
  classical
  let order : LinearOrder D := LinearOrder.lift' (Fintype.equivFin D) (Fintype.equivFin D).injective
  have : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  by_contra h
  apply many.not_ge
  apply carrier_bound hs (R := R)
  intro B hb
  apply Cell.move live.bounded
  intro c hc hn
  by_contra fail
  have eq : c.past.Allowed M R = Complex R (c.past.eval M R) (c.past.frozen M R) := by
    funext a
    apply propext
    exact ⟨fun g => ⟨fun e he => ⟨g.poised e he,g.fresh e he⟩,g.fits⟩,
      fun g => ⟨fun e he => (g.1 e he).1,fun e he => (g.1 e he).2,g.2⟩⟩
  rw [eq] at fail
  apply h
  refine ⟨_,_,_,hc.1.legal.history.1,?_,?_,fail⟩
  · apply le_trans (Nat.add_le_add_right (Log.count cost hc.1.legal) _)
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (hc.2.le.trans hb)
  intro i hi
  cases e : M.next i ((c.past.eval M R).pc i) with
  | done d => exact (hn ⟨d,i,hi,e⟩).elim
  | act u f => exact ⟨_,u,f,e,rfl⟩

end TruthMines.Results.Interference
