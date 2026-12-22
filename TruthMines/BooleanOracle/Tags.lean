-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Alphabet

/-!
# Explicit binary descriptions

A quoted word uses two bits per content bit and one terminator. The final
component of a tuple needs no terminator. An occupancy request includes enough
padding to make the addressed slot accessible within the request length.
-/

@[expose] public section
namespace TruthMines.BooleanOracle.Oracle
open Switch

def word (l : List Bool) : Key := ⟨l.length,l.get⟩
def bits (x : Key) := List.ofFn x.2
def ones (n : ℕ) : Key := ⟨n,fun _ ↦ true⟩
def nilKey : Key := word []

@[simp] lemma size_word (l : List Bool) : (word l).1 = l.length := rfl
@[simp] lemma bits_length (x : Key) : (bits x).length = x.1 := List.length_ofFn
@[simp] lemma bits_word (l : List Bool) : bits (word l) = l := by simp [bits,word]

lemma bits_injective : Function.Injective bits := by
  rintro ⟨n,x⟩ ⟨m,y⟩ he
  have h : n = m := by simpa only [bits_length] using congrArg List.length he
  subst m
  rw [show x = y from List.ofFn_injective he]

@[simp] lemma word_bits (x : Key) : word (bits x) = x := bits_injective (bits_word _)

def quoteBits : List Bool → List Bool
  | [] => [false]
  | b::l => true :: b :: quoteBits l

def unpack : List Bool → List Bool × List Bool
  | true::b::l => let z := unpack l; (b::z.1,z.2)
  | false::l => ([],l)
  | _ => ([],[])

@[simp] lemma quote_length (l : List Bool) : (quoteBits l).length = 2*l.length+1 := by
  induction l with
  | nil => simp [quoteBits]
  | cons b l ih => simp [quoteBits,ih]; omega

@[simp] lemma unpack_quote (x y : List Bool) : unpack (quoteBits x ++ y) = (x,y) := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [quoteBits,unpack,ih]

def join (x y : Key) : Key := word (quoteBits (bits x) ++ bits y)
def separate (x : Key) : Key × Key :=
  let z := unpack (bits x)
  (word z.1,word z.2)

@[simp] lemma join_size (x y : Key) : (join x y).1 = 2*x.1+1+y.1 := by simp [join]
@[simp] lemma separate_join (x y : Key) : separate (join x y) = (x,y) := by
  simp [separate,join]

/-- Tags for the inner language. -/
inductive Request where
  | empty
  | base (z : Key)
  | cell (z : Key) (b : Bool)
  | row (b : Bool) (x y : Key)

namespace Request

def encode : Request → Key
  | .empty => nilKey
  | .base z => word (false :: bits z)
  | .cell z b => word (true :: false :: b :: (quoteBits (bits z) ++ List.replicate (pad z.1) false))
  | .row b x y => word (true :: true :: b :: bits (join x y))

def parse (z : Key) : Request :=
  match bits z with
  | false::l => .base (word l)
  | true::false::b::l => .cell (word (unpack l).1) b
  | true::true::b::l => .row b (separate (word l)).1 (separate (word l)).2
  | _ => .empty

@[simp] theorem parse_encode (u : Request) : parse u.encode = u := by
  cases u <;> simp [parse,encode,nilKey]

def need : Request → ℕ
  | .empty => 0
  | .base z => z.1
  | .cell z _ => pad z.1
  | .row _ x _ => 2*x.1+1

lemma enough (u : Request) : u.need ≤ u.encode.1 := by
  cases u <;> simp [need,encode] <;> omega

lemma cell_length (z : Key) (b : Bool) :
    (encode (.cell z b)).1 = 2*z.1+1+pad z.1+3 := by simp [encode]

end Request

/-- The second header form computes a difference when the flag is false.
When true it computes the NAND of two differences. -/
inductive Command where
  | base (z : Key)
  | gate (flag : Bool) (a b c d : Key)

namespace Command

def encode : Command → Key
  | .base z => word (false :: bits z)
  | .gate f a b c d => word (true :: f :: bits (join a (join b (join c d))))

def parse (z : Key) : Command :=
  match bits z with
  | true::f::l =>
    let u := separate (word l)
    let v := separate u.2
    let w := separate v.2
    .gate f u.1 v.1 w.1 w.2
  | false::l => .base (word l)
  | _ => .base nilKey

@[simp] theorem parse_encode (u : Command) : parse u.encode = u := by
  cases u <;> simp [parse,encode]

def need : Command → ℕ
  | .base z => z.1
  | .gate _ a b c d => 4+a.1+b.1+c.1+d.1

lemma enough (u : Command) : u.need ≤ u.encode.1 := by
  cases u <;> simp [need,encode]
  omega

lemma gate_length (f : Bool) (a b c d : Key) :
    (encode (.gate f a b c d)).1 = 2*a.1+2*b.1+2*c.1+d.1+5 := by
  simp [encode]
  omega

end Command
end TruthMines.BooleanOracle.Oracle
