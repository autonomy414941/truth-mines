module

public import TruthMines.Results.TwoShotSeparation.Tournament

/-!
# Exact individual two-shot levels and unbounded joint power
-/

@[expose] public section

namespace TruthMines.Results.TwoShotSeparation

open TruthMines.Results.TwoShot

open Function
open scoped Classical

variable {P : Type}

def simple (T : Object) : Kit := ⟨Unit,fun _ => T,Unit,Bool⟩

def one (P : Type) : Protocol P (simple gate) :=
  ⟨⟨fun _ => Stage.empty,fun _ => false,fun _ => []⟩,fun _ d => .done d⟩

theorem one_solves [Subsingleton P] : (one P).Solves := by
  have he (u : P → Bool) (l : List P) (i : P) (d : Bool)
      (h : (((one P).start u).run l).pc i = .done d) : u i = d :=
    Tree.done.inj ((Config.retain (x := (one P).start u) (p := i) (d := u i) rfl l).symm.trans h)
  refine ⟨⟨0,fun _ _ => trivial⟩,fun _ _ _ => trivial,?_,?_⟩
  · intro u l i j d e hd he'
    rw [← he u l i d hd,← he u l j e he',Subsingleton.elim i j]
  · rintro u d ⟨l,i,hd⟩
    exact ⟨i,he u l i d hd⟩

def proposed (P : Type) : Protocol P (simple pair) :=
  ⟨⟨fun _ => Slot.free,fun _ => false,fun _ => []⟩,
    fun _ d => .ask (.use () d) (fun u => .done u)⟩

theorem pair_decision (u : Bool → Bool) (p : Bool) (l : List Bool) (i d : Bool)
    (hd : (((proposed Bool).start u).run (p :: l)).pc i = .done d) : d = u p := by
  let c := (proposed Bool).start u
  let c₁ := c.move p
  have move (q : Bool) : c.pc q =
      .ask (.use () (u q)) (fun v => .done v) := rfl
  have hp : c₁.pc p = .done (u p) := by
    unfold c₁
    rw [Config.moved (move p)]
    simp only [update_self]
    rfl
  have hold : c₁.mem.cells () = Slot.held (u p) := by
    unfold c₁
    rw [Config.moved (move p)]
    exact update_self _ _ _
  change (c₁.run l).pc i = .done d at hd
  by_cases e : i = p
  · subst i
    exact Tree.done.inj (hd.symm.trans (Config.retain hp l))
  have hi : c₁.pc i = .ask (.use () (u i)) (fun v => .done v) :=
    (Config.other e).trans (move i)
  have he : (c₁.move i).pc i = .done (u p) := by
    rw [Config.moved hi]
    simp only [update_self]
    change Tree.done (P := Bool) (K := simple pair)
      (pairStep (u i) (c₁.mem.cells ())).2 = _
    rw [hold]
    rfl
  induction l with
  | nil => rw [Config.run_nil,hi] at hd; contradiction
  | cons j l ih =>
    rw [Config.run_cons] at hd
    by_cases hj : j = p
    · subst j; rw [Config.frozen hp] at hd; exact ih hd
    · have hji : j = i := by cases j <;> cases p <;> cases i <;> simp_all
      subst j
      exact Tree.done.inj (hd.symm.trans (Config.retain he l))

theorem pair_solves : (proposed Bool).Solves := by
  refine ⟨⟨1,fun u p => ⟨0,by decide,fun _ => trivial⟩⟩,?_,?_,?_⟩
  · intro u p i
    refine ⟨0,?_,fun _ => trivial⟩
    simp [Call.cost]; split <;> decide
  · intro u l i j d e hd he
    cases l with
    | nil => contradiction
    | cons p l => exact (pair_decision u _ _ _ _ hd).trans (pair_decision u _ _ _ _ he).symm
  · rintro u d ⟨l,i,hd⟩
    cases l with
    | nil => contradiction
    | cons p l => exact ⟨p,(pair_decision u _ _ _ _ hd).symm⟩

/-- Two fixed finite unrestricted types at levels one and two of the
two-shot hierarchy jointly solve consensus for every finite number of
processes. The bank size may depend on the process count. -/
theorem separation_proof :
    (CanSolve Unit {gate} ∧ ∀ (P : Type) [Fintype P], 1 < Fintype.card P → ¬CanSolve P {gate}) ∧
    (CanSolve Bool {pair} ∧ ∀ (P : Type) [Fintype P], 2 < Fintype.card P → ¬CanSolve P {pair}) ∧
    ∀ (P : Type) [Fintype P] [Nonempty P], CanSolve P {gate,pair} :=
  ⟨⟨⟨simple gate,fun _ => rfl,one Unit,one_solves,fun _ _ => trivial⟩,
    fun _ _ => gate_limit⟩,
   ⟨⟨simple pair,fun _ => rfl,proposed Bool,pair_solves,fun _ _ => ⟨trivial,fun _ => trivial⟩⟩,
    fun _ _ => pair_limit⟩,Bank.mixed⟩

end TruthMines.Results.TwoShotSeparation
