module

public import TruthMines.StrictStability.Machine
public import TruthMines.Core.NumberTheory.SingleFold.RecursiveEnumeration
public import Mathlib.Computability.Halting

/-! A fixed asynchronous paperfolding controller for each recursively
enumerable set. Only the length of one periodic counter depends on the
input. -/

@[expose] public noncomputable section

namespace TruthMines.StrictStability

open TruthMines.Core.NumberTheory.SingleFold

theorem universal_rules {p : ℕ → Prop} (hp : REPred p) :
    ∃ (L : Type) (_ : Fintype L) (R : Rules L), ∀ n : ℕ,
      (∃ f, R.Run (2^n) f) ↔ ¬p n := by
  let q := fun a : Fin 1 → ℕ => p (a 0)
  have he : Computable (fun a : Fin 1 → ℕ => a 0) := by
    exact (Computable.vector_get.comp Computable.vector_ofFn'
      (Computable.const (0 : Fin 1))).of_eq fun _ => List.Vector.get_ofFn _ _
  have hq : REPred q := hp.comp he
  obtain ⟨Q,hfin,hdec,M,hM⟩ := TM2Macro.exists_counter hq
  let input := fun j => (TM2Macro.inputSlot (n := 1) j).isSome
  let R := Rows.rules (Rows.process M input)
  refine ⟨_,inferInstance,R,fun n => ?_⟩
  have hi : Rows.initial input n = TM2Macro.counterInput (fun _ : Fin 1 => n) := by
    funext j
    unfold Rows.initial input TM2Macro.counterInput
    cases TM2Macro.inputSlot j <;> rfl
  change (∃ f, (Rows.rules (Rows.process M input)).Run (2^n) f) ↔ _
  rw [Rows.rows_iff,Rows.forever_iff,hi,←hM]

/-- All the sets, including the edge and wire sets, are fixed for p. -/
theorem universal_clock {p : ℕ → Prop} (hp : REPred p) :
    ∃ (E I : Type) (_ : Fintype E) (_ : Fintype I) (D : Device E I),
      ∀ n : ℕ, D.Runs (2^n) ↔ ¬p n := by
  classical
  obtain ⟨L,hL,R,hR⟩ := universal_rules hp
  refine ⟨Edge L,Wire L,inferInstance,inferInstance,controller R,fun n => ?_⟩
  rw [controller_iff R (by positivity),hR]

def halts (n : ℕ) :=
  (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom

theorem halts_re : REPred halts :=
  (ComputablePred.halting_problem_re 0).comp (Primrec.ofNat _).to_comp

theorem halts_not_computable : ¬ ComputablePred halts := by
  intro h
  apply ComputablePred.halting_problem 0
  classical
  have he : ComputablePred (fun c : Nat.Partrec.Code => halts (Encodable.encode c)) := by
    exact Computable.computablePred (h.decide.comp Primrec.encode.to_comp)
  exact he.of_eq (by intro a; simp [halts])

end TruthMines.StrictStability
