module

public import TruthMines.Results.Martin.Vote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Primitive recursive branching decoder on pairs of finite tapes -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin


abbrev Inputs := Tape × Tape
abbrev Query := ℕ × Inputs

def firstBit (z : Inputs) : Option Bit :=
  if z.1.length = 0 then none else
    if z.2.length = 0 then none else some (z.1.getD 0 0 none + z.2.getD 0 0 none)

theorem firstBit_pr : Primrec firstBit :=
  Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const 0))
    (Primrec.const none)
    (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 0))
      (Primrec.const none)
      ((finite_pr fun p : Letter × Letter => some (p.1 none + p.2 none)).comp
        (((Primrec.list_getD 0).comp Primrec.fst (Primrec.const 0)).pair
          ((Primrec.list_getD 0).comp Primrec.snd (Primrec.const 0)))))

def advance (p : Program) (z : Inputs) : Inputs := (p.val z.1,p.val z.2)

theorem advance_pr (p : Program) : Primrec (advance p) :=
  (p.property.comp Primrec.fst).pair (p.property.comp Primrec.snd)

variable {k : ℕ}

def decode (P : Path k → Program) : ℕ → Inputs → Option Bit
  | 0, z => firstBit z
  | d+1, z => vote fun s => decode P d (advance (P s) z)

variable {m : ℕ} (e : Fin m ≃ Path k)

def tally (v : List (Option Bit)) := vote (fun s => v.getD (e.symm s).val none)

theorem tally_pr : Primrec (tally e) := by
  let f (i : Fin m) (l : List (Option Bit)) := l.getD i.val none
  have hf : Primrec₂ f :=
    Primrec.fin_curry₁.mpr fun i => (Primrec.list_getD none).comp Primrec.id (Primrec.const _)
  exact (finite_pr (fun h : Fin m → Option Bit => vote fun s => h (e.symm s))).comp
    (Primrec.fin_curry.mpr hf.swap)

theorem tally_ofFn (v : Path k → Option Bit) :
    tally e (List.ofFn (fun i => v (e i))) = vote v := by
  unfold tally
  congr 1
  funext s
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp)]
  simp

def branches (P : Path k → Program) (a : Query) : List Query :=
  if a.1 = 0 then [] else List.ofFn fun i => (a.1-1,advance (P (e i)) a.2)

theorem branches_pr (P : Path k → Program) : Primrec (branches e P) := by
  refine Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const []) ?_
  exact Primrec.list_ofFn (f:=fun i (a : Query) => (a.1-1,advance (P (e i)) a.2)) fun i =>
    (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).pair
      ((advance_pr _).comp Primrec.snd)

def finish (a : Query) (l : List (Option Bit)) :=
  some (if a.1 = 0 then firstBit a.2 else tally e l)

theorem finish_pr : Primrec₂ (finish e) := by
  apply Primrec₂.uncurry.mp
  apply Primrec.option_some_iff.mpr
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 0))
    (firstBit_pr.comp (Primrec.snd.comp Primrec.fst)) ((tally_pr e).comp Primrec.snd)

theorem decode_pr (P : Path k → Program) : Primrec₂ (decode P) := by
  let e := (Fintype.equivFin (Path k)).symm
  apply Primrec₂.uncurry.mp
  refine Primrec.nat_omega_rec' _ Primrec.fst (branches_pr e P) (finish_pr e) ?_ ?_
  · rintro ⟨d,z⟩ a ha
    cases d with
    | zero => simp [branches] at ha
    | succ d =>
      simp only [branches,Nat.succ_ne_zero,ite_false,List.mem_ofFn] at ha
      obtain ⟨i,rfl⟩ := ha
      exact Nat.lt_succ_self d
  · rintro ⟨_|d,z⟩
    · simp [finish,Function.uncurry,decode]
    · simp only [finish,branches,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
        List.map_ofFn,Function.uncurry,decode]
      exact congrArg some (tally_ofFn e (fun s => decode P d (advance (P s) z)))

end TruthMines.Results.Martin
