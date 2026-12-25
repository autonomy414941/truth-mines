-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Alphabet

/-!
# Explicit binary descriptions

A quoted word uses two bits per content bit and one terminator. The final
component of a tuple needs no terminator. An occupancy request includes enough
padding to make the addressed slot accessible within the request length.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Oracle
open Switch


@[simp] lemma size_word (l : List Bool) : (word l).1 = l.length := rfl
@[simp] lemma bits_length (x : Key) : (bits x).length = x.1 := List.length_ofFn
@[simp] lemma bits_word (l : List Bool) : bits (word l) = l := by simp [bits,word]

lemma bits_injective : Function.Injective bits := by
  rintro ⟨n,x⟩ ⟨m,y⟩ he
  have h : n = m := by simpa only [bits_length] using congrArg List.length he
  subst m
  rw [show x = y from List.ofFn_injective he]

@[simp] lemma word_bits (x : Key) : word (bits x) = x := bits_injective (bits_word _)


@[simp] lemma quote_length (l : List Bool) : (quoteBits l).length = 2*l.length+1 := by
  induction l with
  | nil => simp [quoteBits]
  | cons b l ih => simp [quoteBits,ih]; omega

@[simp] lemma unpack_quote (x y : List Bool) : unpack (quoteBits x ++ y) = (x,y) := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [quoteBits,unpack,ih]


@[simp] lemma join_size (x y : Key) : (join x y).1 = 2*x.1+1+y.1 := by simp [join]
@[simp] lemma separate_join (x y : Key) : separate (join x y) = (x,y) := by
  simp [separate,join]


namespace Request


@[simp] theorem parse_encode (u : Request) : parse u.encode = u := by
  cases u <;> simp [parse,encode,nilKey]


lemma enough (u : Request) : u.need ≤ u.encode.1 := by
  cases u <;> simp [need,encode] <;> omega

lemma cell_length (z : Key) (b : Bool) :
    (encode (.cell z b)).1 = 2*z.1+1+pad z.1+3 := by simp [encode]

end Request


namespace Command


@[simp] theorem parse_encode (u : Command) : parse u.encode = u := by
  cases u <;> simp [parse,encode]


lemma enough (u : Command) : u.need ≤ u.encode.1 := by
  cases u <;> simp [need,encode]
  omega

lemma gate_length (f : Bool) (a b c d : Key) :
    (encode (.gate f a b c d)).1 = 2*a.1+2*b.1+2*c.1+d.1+5 := by
  simp [encode]
  omega

end Command
end TruthMines.Results.BooleanOracle.Oracle
