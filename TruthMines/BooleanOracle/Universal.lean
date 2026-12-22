-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Transcript
public import TruthMines.BooleanOracle.Separation

/-!
# Complete bounded computation languages

The binary description has a program, input, and a clock given by the
length of the last field. The first computation tests for some tape of
guesses with direct oracle access. The second is deterministic, with an
additional instruction for queries to the first tagged language.
-/

@[expose] public section
namespace TruthMines.BooleanOracle.Oracle.Stack
open Switch Rates
noncomputable section

structure Job where
  machine : Key
  input : Key
  time : ℕ

namespace Job

def encode (j : Job) : Key := join j.machine (join j.input (ones j.time))

lemma size (j : Job) : j.encode.1 = 2*j.machine.1 + 2*j.input.1 + j.time + 2 := by
  simp [encode,ones]; omega

def fields (z : Key) : Job :=
  let u := separate z
  let v := separate u.2
  ⟨u.1,v.1,v.2.1⟩

def parse (z : Key) : Job :=
  let j := fields z
  if j.input.1 + j.time ≤ z.1 then j else ⟨nilKey,nilKey,0⟩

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

def innerTest (j : Job) := nondet j.machine j.input j.time
def headerTest (j : Job) (u : Cube Query) :=
  acceptsAt (nested u) j.machine j.input (fun _ ↦ false) j.time

end Job

def universal : Library where
  check z := (Job.parse z).innerTest
  head z := (Job.parse z).headerTest
  positive z := (nondet_positive _ _ _).up ((Nat.le_add_left _ _).trans (Job.fits z))
  full z := (tape_full nested_full _ _ _ _).up ((Nat.le_add_left _ _).trans (Job.fits z))
  check_dep z _ _ h := nondet_eq h _ _ (Job.fits z)
  head_dep z := tape_dep (Job.fits z) _

lemma universal_check (z : Key) : universal.check z = (Job.parse z).innerTest := rfl

lemma universal_head (z : Key) : universal.head z = (Job.parse z).headerTest := rfl

def K (A : Table) (x : Key) : Bool := (tagged universal).check x A

def view (A : Table) : Replies := nested ((tagged universal).see A)

lemma view_direct (A : Table) (w : Key) : view A false w = readBit A w := rfl
lemma view_inner (A : Table) (w : Key) : view A true w = K A w := rfl

/-- The same tagged reduction works for both complete languages. -/
def bundle (z x : Key) (t : ℕ) := (Request.base (Job.mk z x t).encode).encode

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

def duration (d n : ℕ) := (n+2)^d

lemma duration_poly (d : ℕ) : Poly (duration d) :=
  (Poly.id.add (Poly.const 2)).pow d

def index (z : Key) (d : ℕ) := Nat.pair (Encodable.encode (bits z)) d

def machineAt (e : ℕ) : Key :=
  word ((Encodable.decode (Nat.unpair e).1).getD [])

def exponent (e : ℕ) := (Nat.unpair e).2

@[simp] lemma machineAt_index (z : Key) (d : ℕ) : machineAt (index z d) = z := by
  simp [machineAt,index,Encodable.encodek]

@[simp] lemma exponent_index (z : Key) (d : ℕ) : exponent (index z d) = d := by
  simp [exponent,index]

/-- Include both clocked word transducers and the syntactic map to a
bounded computation. The latter does not require running the computation. -/
def transform (i : ℕ) (x : Key) : Key :=
  let e := (Nat.unpair i).2
  let z := machineAt e
  let t := duration (exponent e) x.1
  if (Nat.unpair i).1 = 0 then output z x t else bundle z x t

def seeds : Seeds where
  run := transform
  size i n :=
    let e := (Nat.unpair i).2
    2*(machineAt e).1+2*n+duration (exponent e) n+3
  poly i :=
    let e := (Nat.unpair i).2
    (((Poly.const (2*(machineAt e).1)).add ((Poly.const 2).mul Poly.id)).add
      (duration_poly (exponent e))).add (.const 3)
  bound i x := by
    unfold transform
    dsimp only
    split
    · have h := output_length (machineAt (Nat.unpair i).2) x
        (duration (exponent (Nat.unpair i).2) x.1)
      omega
    · simp [bundle,Request.encode,Job.size]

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
end TruthMines.BooleanOracle.Oracle.Stack
