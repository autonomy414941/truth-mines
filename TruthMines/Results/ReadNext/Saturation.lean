module

public import TruthMines.Results.ReadNext.Batches
public import TruthMines.Results.Interference.Critical
public import TruthMines.Results.Interference.Simplex

/-!
# A legal log in which every process is frozen
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ReadNext

open scoped Classical
open Finset Function

open Interference

variable {P A W D S : Type} {E : A → A → Prop} [DecidableEq A]
  [Fintype P] [LinearOrder P] [Fintype D] [Nonempty D]
  {M : Program P D S E W} {k : ℕ}

abbrev History (P A W D : Type) := Log P D (Event P A W)

omit [Fintype D] in
theorem fill (l : History P A W D) (hn : ¬ l.Terminal M.machine (plan M))
    (hf : l.frozen M.machine (plan M) ≠ univ) (n : ℕ) :
    Fills (l.Allowed M.machine (plan M)) n := by
  obtain ⟨i,hi⟩ := IsConcreteLE.exists_of_lt (ssubset_univ_iff.mpr hf)
  have f : i ∉ l.frozen M.machine (plan M) := hi.2
  let x := l.eval M.machine (plan M)
  obtain ⟨u,hu⟩ : ∃ u, M.machine.Poised x (i,u) := by
    cases he : M.machine.next i (x.pc i) with
    | done d => exact (hn ⟨d,i,f,he⟩).elim
    | act a r => exact ⟨a x.mem,a,r,he,rfl⟩
  apply Simplex.fill_cone (i,u)
  intro s hs
  have poised : M.machine.Team x (insert (i,u) s) := by
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact hu
    exact hs.poised e he
  refine ⟨poised,?_,?_⟩
  · intro e he
    rcases mem_insert.mp he with rfl | he
    · exact f
    exact hs.fresh e he
  exact fun a ha b hb ne eq => ne ((poised a ha).unique (poised b hb) eq)

/-- In this model, all poised events on distinct processes are compatible.
Consequently any obstruction to moving a cell has exhausted the team. -/
theorem exhausted (hs : M.machine.Safe k) (live : M.machine.WaitFree)
    (many : k < Fintype.card D) :
    ∃ l : History P A W D, l.Legal M.machine (plan M) ∧ l.dim ≤ k ∧
      l.frozen M.machine (plan M) = univ := by
  let order : LinearOrder D :=
    LinearOrder.lift' (Fintype.equivFin D) (Fintype.equivFin D).injective
  by_contra no
  apply many.not_ge
  apply carrier_bound hs (R := plan M)
  intro B bh
  apply Cell.move live.bounded
  intro c hc hn
  apply fill _ hn
  intro he
  exact no ⟨_,hc.1.legal,(Nat.le_add_right _ _).trans (hc.2.le.trans bh),he⟩

end TruthMines.Results.ReadNext
