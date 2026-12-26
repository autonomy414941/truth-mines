module

public import TruthMines.Results.CommonTwoQueue.Effective.Recursion
public import TruthMines.Results.CommonTwoQueue.Wire

/-!
# Effective next-action rules

At the outer interface, use only Mathlib's standard codes for naturals,
finite indices, booleans, unit, lists, sums, products and options.
The equivalences below specify all tags of requests, answers and commands.
-/

@[expose] public section

namespace TruthMines.Results.CommonTwoQueue.Effective

variable {L K V Q R : Type} {n : ℕ}

scoped instance : Primcodable Request := Primcodable.ofEquiv _ request
scoped instance : Primcodable Answer := Primcodable.ofEquiv _ answer
scoped instance [Primcodable L] [Primcodable K] [Primcodable V] :
    Primcodable (RAM.Op L K V) := Primcodable.ofEquiv _ op

open Primrec

theorem request_pr : Primrec request := of_equiv
theorem input : Primrec request.symm := of_equiv_symm
theorem answer_pr : Primrec answer := of_equiv
theorem output : Primrec answer.symm := of_equiv_symm

variable [Primcodable L] [Primcodable K] [Primcodable V]

theorem op_pr : Primrec (op (L := L) (K := K) (V := V)) := of_equiv
theorem command : Primrec (op (L := L) (K := K) (V := V)).symm := of_equiv_symm

theorem read : Primrec (@RAM.Op.read L K V) := command.comp sumInl
theorem write : Primrec₂ (@RAM.Op.write L K V) :=
  Primrec₂.mk <| command.comp (sumInr.comp sumInl)
theorem test : Primrec (@RAM.Op.test L K V) := command.comp (sumInr.comp sumInr)

def Local [Primcodable Q] [Primcodable R] (d : Driver n Q R) : Prop :=
  Primrec fun u : Job n × Request × List R => d u.1 u.2.1 u.2.2

theorem actionRule {d : Driver n Raw RawReply} (h : Local d) : ActionRule d := by
  unfold Local at h
  exact mapSum (h.comp (fst.pair ((input.comp (fst.comp snd)).pair (snd.comp snd))))
    answer_pr op_pr

end TruthMines.Results.CommonTwoQueue.Effective
