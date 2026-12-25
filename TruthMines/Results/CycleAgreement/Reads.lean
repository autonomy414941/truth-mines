module

public import TruthMines.Results.CycleAgreement.Serialization

/-!
# Solving the register equations in program order
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleAgreement

open scoped Classical
open Finset Function

namespace Schedule

variable {k : ℕ} {V : Type} {s : Schedule k} {a : Port k → Port k}
    {x : Call k → V} {r : Reads k V}

theorem Executes.early_iff (e : s.Executes x a r) (i : Port k) :
    r.gate i = false ↔ s.Early i := by simp [e.gate,Early]

theorem Executes.legal (e : s.Executes x a r) : s.Legal a where
  valid i hi := (e.early_iff _).mp (e.task.valid _ ((e.early_iff _).mpr hi))
  bound := by simpa only [e.early_iff] using e.task.bound

theorem Executes.raise_iff (e : s.Executes x a r) (i m : Port k) :
    r.raise i m ↔ s.Warn i m.val := by
  simp [Reads.raise,e.left,e.right,Warn,postedValue]

theorem Executes.warning_iff (e : s.Executes x a r) (i : Port k) :
    r.warning i = true ↔ s.Warned i := by
  rw [e.warning,decide_eq_true_iff]
  constructor
  · rintro ⟨j,m,he,hr,ht⟩
    exact ⟨j,m.val,m.isLt,he,(e.raise_iff _ _).mp hr,ht⟩
  · rintro ⟨j,m,hm,he,hr,ht⟩
    exact ⟨j,⟨m,hm⟩,he,(e.raise_iff _ _).mpr hr,ht⟩

theorem Executes.chosen (e : s.Executes x a r) (i : Port k) :
    ((!r.gate i && r.prize i) || r.warning i) = true ↔ s.Own a i := by
  simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',e.warning_iff,
    e.prize,e.early_iff,decide_eq_true_iff,Own,Elected]

theorem Executes.answer (e : s.Executes x a r) (c : Call k) :
    output r x c = s.returns a x c := by
  simp only [output,Reads.decide,e.chosen,e.next,postedValue,returns,result]
  by_cases h : s.Own a c.port
  · simp [h]
  · simp [h,fetches h]

/-- All access schedules are supported. Once the primitive returns a
legal vector, no further constraint is placed on its answers. -/
theorem realize (x : Call k → V) (h : s.Legal a) : ∃ r, s.Executes x a r := by
  let r : Reads k V := {
    gate := fun i => decide (∃ j, s.close j < s.enter i)
    prize := fun i => decide (∃ j, s.Early j ∧ a j = i ∧ s.award j < s.check i)
    left := fun i m => s.postedValue x (s.tail i m.val) (turn i m.val)
    right := fun i m => s.postedValue x (s.head i m.val) (succ (turn i m.val))
    warning := fun i => decide (s.Warned i)
    next := fun i => s.postedValue x (s.fetch i) (succ i) }
  have gate (i : Port k) : r.gate i = false ↔ s.Early i := by simp [r,Early]
  have hw (i m : Port k) : r.raise i m ↔ s.Warn i m.val := by
    simp [r,Reads.raise,postedValue,Warn]
  refine ⟨r,fun _ => rfl,⟨?_,?_⟩,?_,fun _ _ => rfl,fun _ _ => rfl,?_,fun _ => rfl⟩
  · simpa only [gate] using h.valid
  · simpa only [gate] using h.bound
  · intro i
    simp only [gate]
    rfl
  · intro i
    simp only [hw]
    change decide (s.Warned i) = _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff]
    constructor
    · rintro ⟨j,m,hm,he,hr,ht⟩
      exact ⟨j,⟨m,hm⟩,he,hr,ht⟩
    · rintro ⟨j,m,he,hr,ht⟩
      exact ⟨j,m.val,m.isLt,he,hr,ht⟩

end Schedule

end TruthMines.Results.CycleAgreement
