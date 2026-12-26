-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Transcript
public import TruthMines.Results.BooleanOracle.Separation

/-!
# Complete bounded computation languages

The binary description has a program, input, and a clock given by the
length of the last field. The first computation tests for some tape of
guesses with direct oracle access. The second is deterministic, with an
additional instruction for queries to the first tagged language.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Oracle.Stack
open Switch Rates
noncomputable section


namespace Job


lemma size (j : Job) : j.encode.1 = 2*j.machine.1 + 2*j.input.1 + j.time + 2 := by
  simp [encode,ones]; omega


@[simp] theorem parse_encode (j : Job) : parse j.encode = j := by
  have he : fields j.encode = j := by simp [fields,encode,ones]
  have hh := size j
  simp only [parse,he,ite_eq_left (show j.input.1+j.time ≤ j.encode.1 by omega)]

lemma fits (z : Key) : (parse z).input.1 + (parse z).time ≤ z.1 := by
  unfold parse
  dsimp only
  split
  · assumption
  · exact Nat.zero_le _


end Job


lemma universal_check (z : Key) : universal.check z = (Job.parse z).innerTest := rfl

lemma universal_head (z : Key) : universal.head z = (Job.parse z).headerTest := rfl


lemma view_direct (A : Table) (w : Key) : view A false w = readBit A w := rfl
lemma view_inner (A : Table) (w : Key) : view A true w = K A w := rfl


theorem K_bundle (A : Table) (z x : Key) (t : ℕ) :
    K A (bundle z x t) = nondet z x t A := by
  rw [K,bundle,base_inner,universal_check,Job.parse_encode]
  rfl

theorem head_bundle (A : Table) (z x : Key) (t : ℕ) :
    (tagged universal).answer (bundle z x t) A =
      acceptsAt (view A) z x (fun _ ↦ false) t := by
  have he : bundle z x t = (Command.base (Job.mk z x t).encode).encode := rfl
  rw [he,base_outer,universal_head,Job.parse_encode]
  rfl


lemma duration_poly (d : ℕ) : Poly (duration d) :=
  (Poly.id.add (Poly.const 2)).pow d


@[simp] lemma machineAt_index (z : Key) (d : ℕ) : machineAt (index z d) = z := by
  simp [machineAt,index,Encodable.encodek]

@[simp] lemma exponent_index (z : Key) (d : ℕ) : exponent (index z d) = d := by
  simp [exponent,index]


lemma transducer (z x : Key) (d : ℕ) :
    seeds.run (Nat.pair 0 (index z d)) x = output z x (duration d x.1) := by
  simp [seeds,transform]

lemma reduction (z x : Key) (d : ℕ) :
    seeds.run (Nat.pair 1 (index z d)) x = bundle z x (duration d x.1) := by
  simp [seeds,transform]

theorem nondet_in (A : Table) (z : Key) (d : ℕ) :
    (fun x ↦ nondet z x (duration d x.1) A) ∈ innerClass seeds universal A := by
  refine ⟨.basic (Nat.pair 1 (index z d)),fun x ↦ ?_⟩
  rw [MapExpr.apply,reduction]
  exact (K_bundle A _ _ _).symm

theorem det_in (A : Table) (z : Key) (d : ℕ) :
    (fun x ↦ acceptsAt (view A) z x (fun _ ↦ false) (duration d x.1)) ∈
      headerClass seeds universal A := by
  refine ⟨.basic (Nat.pair 1 (index z d)),fun x ↦ ?_⟩
  rw [MapExpr.apply,reduction]
  exact (head_bundle A _ _ _).symm

end
end TruthMines.Results.BooleanOracle.Oracle.Stack
