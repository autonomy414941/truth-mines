module

public import TruthMines.Results.SwapCodes.Coupling

/-!
# Distance between configurations forcing different answers

Run a matched process in both configurations up to the first
divergence of its private states. A solo completion must have
such a divergence. The process can then be left idle in both
runs at a saving of at least one unit of distance.
-/

@[expose] public section

namespace TruthMines.Results.SwapCodes

open Finset Function
open MixedHammingCodes.BinarySections

namespace Protocol

variable {n b t q : ℕ} {S C : Type} {M : Protocol n b t q S C}
  {x y : State n b t S} {i j : Fin n} {v z : Fin q}

def Forced (M : Protocol n b t q S C) (x : State n b t S) (v : Fin q) :=
  ∃ u, M.Reached u x ∧ ((∀ i, u i = v) ∨ ∃ i, M.result x i = some v)

theorem reached_first (M : Protocol n b t q S C) (u : Fin n → Fin q) :
    M.Reached u (M.first u) := ⟨[],rfl⟩

theorem Reached.solo {u : Fin n → Fin q} (h : M.Reached u x) (i : Fin n) (w : List C) :
    M.Reached u (M.solo x i w) := by
  obtain ⟨u',rfl⟩ := h
  exact ⟨u' ++ w.map (fun c => (i,c)),List.foldl_append⟩

theorem Forced.step (h : M.Forced x v) (e : Fin n × C) :
    M.Forced (M.step x e) v := by
  obtain ⟨u,⟨w,rfl⟩,g⟩ := h
  refine ⟨u,⟨w ++ [e],by rw [List.foldl_append]; rfl⟩,?_⟩
  rcases g with h|⟨i,out⟩
  · exact .inl h
  exact .inr ⟨i,permanent out e⟩

theorem Forced.unique (h : M.Forced x v) (hs : M.Safe) (out : M.result x i = some z) :
    z = v := by
  obtain ⟨u,hx,g|⟨j,hj⟩⟩ := h
  · obtain ⟨j,hj⟩ := (hs u x hx i z out).1
    exact hj.symm.trans (g j)
  exact (hs u x hx j v hj).2 i z out

theorem reduce (hs : M.Safe) (hx : M.Forced x v) (hy : M.Forced y z)
    (ne : v ≠ z) (same : x.pc i = y.pc i)
    {d : Fin q} (w : List C) (endSolo : M.result (M.solo x i w) i = some d) :
    ∃ x' y', M.Forced x' v ∧ M.Forced y' z ∧
      (∀ j, j ≠ i → x'.pc j = x.pc j ∧ y'.pc j = y.pc j) ∧
      distance x'.mem y'.mem < distance x.mem y.mem := by
  induction w generalizing x y with
  | nil =>
    have out : M.result y i = some d := by
      change M.output i (x.pc i) = some d at endSolo
      exact (congrArg (M.output i) same.symm).trans endSolo
    exact (ne ((hx.unique hs (i := i) endSolo).symm.trans (hy.unique hs out))).elim
  | cons c w ih =>
    have hx' := hx.step (i,c)
    have hy' := hy.step (i,c)
    obtain ⟨le,eq|lt⟩ := M.coupled c same
    · obtain ⟨x',y',h₁,h₂,rest,drop⟩ := ih hx' hy' eq endSolo
      refine ⟨x',y',h₁,h₂,?_,drop.trans_le le⟩
      intro j hj
      exact ⟨(rest j hj).1.trans (M.other _ _ hj),(rest j hj).2.trans (M.other _ _ hj)⟩
    exact ⟨_,_,hx',hy',fun _ hj => ⟨M.other _ _ hj,M.other _ _ hj⟩,lt⟩

theorem separation (hs : M.Safe) (ht : M.SoloTerminating)
    (hx : M.Forced x v) (hy : M.Forced y z) (ne : v ≠ z)
    (P : Finset (Fin n)) (same : ∀ i ∈ P, x.pc i = y.pc i) :
    P.card ≤ distance x.mem y.mem := by
  induction P using Finset.induction_on generalizing x y with
  | empty => exact Nat.zero_le _
  | @insert i P hi ih =>
    obtain ⟨u,hu,_⟩ := id hx
    obtain ⟨w,_,out⟩ := ht u x hu i
    obtain ⟨x',y',h₁,h₂,rest,drop⟩ :=
      reduce hs hx hy ne (same i (mem_insert_self ..)) w out
    have le := ih h₁ h₂ (by
      intro j hj
      have h := rest j (fun e => hi (e ▸ hj))
      exact h.1.trans ((same j (mem_insert_of_mem hj)).trans h.2.symm))
    rw [card_insert_of_notMem hi]
    exact Nat.lt_of_le_of_lt le drop

end Protocol

end TruthMines.Results.SwapCodes
