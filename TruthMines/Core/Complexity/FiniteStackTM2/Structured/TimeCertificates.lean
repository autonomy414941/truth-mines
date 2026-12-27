module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.BoundedSimulation
public import TruthMines.Core.Complexity.FiniteStackTM2.Certificates

/-! Uniform actual Mathlib time certificates for bounded-data register
programs. In particular a polynomial data bound and polynomial unit
instruction bound give a native polynomial-time computability
certificate, not a parallel definition of polynomial time. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

open Turing StateTransition
open Polynomial

variable {S A : Type} [DecidableEq S] [DecidableEq A] [Fintype S] [Fintype A]

/-- Uniform simulation in the existing Mathlib time-computability
model. The same finite machine works for every input; the logical
execution witness is used only to prove correctness and the bound. -/
noncomputable def boundedRegisterComputableInTime
    {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (p : RegCmd S A) (input output : RegisterStack S A)
    (dataBound stepsBound : ℕ → ℕ)
    (h : ∀ a, ∃ (M N : Registers S A) (n : ℕ),
      n ≤ stepsBound (ea a).length ∧
      BoundedUnitExec (dataBound (ea a).length) p M N n ∧
      (M.encoded = fun k => if k = input then ea a else []) ∧
      (N.encoded = fun k => if k = output then eb (f a) else [])) :
    TM2ComputableInTime ea eb f where
  tm := p.lower.machine input output
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time n := (30*dataBound n+20)*stepsBound n+1
  outputsFun a := by
    apply Classical.choice
    obtain ⟨M,N,n,hn,hr,hM,hN⟩ := h a
    obtain ⟨t,ht,⟨hte⟩⟩ := hr.outputs input output (ea a) (eb (f a)) hM hN
    have hle : t ≤ (30*dataBound (ea a).length+20)*stepsBound (ea a).length+1 :=
      ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) _)
    have cert : TM2OutputsInTime (p.lower.machine input output) (ea a) (some (eb (f a)))
        ((30*dataBound (ea a).length+20)*stepsBound (ea a).length+1) :=
      ⟨hte.toEvalsTo, hte.steps_le_m.trans hle⟩
    let P (xs ys : List Bool) := TM2OutputsInTime (p.lower.machine input output) xs (some ys)
      ((30*dataBound (ea a).length+20)*stepsBound (ea a).length+1)
    have hc : P (List.map id (ea a)) (List.map id (eb (f a))) :=
      cast (congrArg₂ P (List.map_id (ea a)).symm (List.map_id (eb (f a))).symm) cert
    exact ⟨hc⟩


/-- Polynomial-overhead simulation as the canonical native Mathlib
certificate. No fixed bound is required on the input integers or array
lengths: the stated polynomials bound their actual encoded sizes for
the executions under consideration. -/
noncomputable def boundedRegisterComputableInPolyTime
    {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (p : RegCmd S A) (input output : RegisterStack S A)
    (dataBound stepsBound : Polynomial ℕ)
    (h : ∀ a, ∃ (M N : Registers S A) (n : ℕ),
      n ≤ stepsBound.eval (ea a).length ∧
      BoundedUnitExec (dataBound.eval (ea a).length) p M N n ∧
      (M.encoded = fun k => if k = input then ea a else []) ∧
      (N.encoded = fun k => if k = output then eb (f a) else [])) :
    TM2ComputableInPolyTime ea eb f where
  tm := (boundedRegisterComputableInTime ea eb f p input output dataBound.eval stepsBound.eval h).tm
  inputAlphabet := (boundedRegisterComputableInTime ea eb f p input output
    dataBound.eval stepsBound.eval h).inputAlphabet
  outputAlphabet := (boundedRegisterComputableInTime ea eb f p input output
    dataBound.eval stepsBound.eval h).outputAlphabet
  time := (C 30 * dataBound + C 20) * stepsBound + 1
  outputsFun a := by
    let q := boundedRegisterComputableInTime ea eb f p input output
      dataBound.eval stepsBound.eval h
    have ht : q.time (ea a).length =
        (30*dataBound.eval (ea a).length+20)*stepsBound.eval (ea a).length+1 := rfl
    have hh := q.outputsFun a
    rw [ht] at hh
    simpa only [eval_add, eval_mul, eval_C, eval_one] using hh

/-- The same polynomial certificate with finite alphabets on every
work stack, directly composable with the existing Core machinery. -/
noncomputable def boundedRegisterFinStackPolyTime
    {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (p : RegCmd S A) (input output : RegisterStack S A)
    (dataBound stepsBound : Polynomial ℕ)
    (h : ∀ a, ∃ (M N : Registers S A) (n : ℕ),
      n ≤ stepsBound.eval (ea a).length ∧
      BoundedUnitExec (dataBound.eval (ea a).length) p M N n ∧
      (M.encoded = fun k => if k = input then ea a else []) ∧
      (N.encoded = fun k => if k = output then eb (f a) else [])) :
    FinStackTM2ComputableInPolyTime ea eb f where
  toTM2 := boundedRegisterComputableInPolyTime ea eb f p input output dataBound stepsBound h
  stkAlphabetFin := fun _ => inferInstanceAs (Fintype Bool)

end TruthMines.Core.Complexity.FiniteStackTM2.Structured
