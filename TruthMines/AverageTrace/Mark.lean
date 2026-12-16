module

public import TruthMines.AverageTrace.Window

/-!
# Reading a triangular state at a marked letter
-/

@[expose] public section

namespace TruthMines.AverageTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : Bits → ℂ} {α β γ : ℂ}

abbrev Mark := Sym → Signal

def Live (a δ : ℝ) (r : ℕ) (P : Mark) := ∀ b, State a δ r (P b)

def readAt (P : Mark) (x : Bits) (i : ℕ) := P (x[i]?.getD 0) (x.take i)

structure Pairing (x y : Bits) (N d : ℕ) : Prop where
  left : x.length = N
  right : y.length = N
  proper : d < N
  split : splitAt x y d

variable {P Q : Mark}

lemma Live.weaken (h : Live a δ r P) (ha : 0 ≤ b) (hb : b ≤ a) (hδ : 0 ≤ δ) (hr : r ≤ R) :
    Live b δ R P := fun u => (h u).weaken ha hb hδ hr

lemma Live.mul (h : Live a δ r P) (h' : Live a δ s Q) (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    Live a δ (r+s) (fun u x => P u x*Q u x) := fun u => (h u).mul (h' u) ha hδ

def reflected (P : Mark) : Mark := fun u x => conj (P u x)

lemma Live.reflected (h : Live a δ r P) : Live a δ r (reflected P) :=
  fun u => (h u).conjugate

lemma readAt_prefix (P : Mark) (x : Bits) (h : i < j) :
    readAt P (x.take j) i = readAt P x i := by
  simp only [readAt,List.getElem?_take,ite_eq_left h,List.take_take,Nat.min_eq_left h.le]

lemma readAt_common (h : splitAt x y d) (P : Mark) (hi : i < d) :
    readAt P x i = readAt P y i := by
  rw [← readAt_prefix P x hi,h.1,readAt_prefix P y hi]

lemma readAt_append (P : Mark) (x y : Bits) (hi : i < x.length) :
    readAt P (x++y) i = readAt P x i := by
  simp [readAt,List.getElem?_append_left hi,List.take_append_of_le_length hi.le]

@[simp] lemma readAt_last (P : Mark) (x : Bits) (b : Sym) :
    readAt P (x++[b]) x.length = P b x := by simp [readAt]

lemma Live.bound (h : Live a δ r P) (H : Room p a δ R N B) (hr : r ≤ R)
    (hx : x.length ≤ N) (i : ℕ) : ‖readAt P x i‖ ≤ B^r :=
  (h _).bound H hr (by rw [List.length_take]; omega)

lemma Live.forget (h : Live a δ r P) (H : Room p a δ R N B) (hr : r ≤ R)
    (hx : x.length ≤ N) (hi : k+i ≤ x.length) :
    ‖readAt P x (k+i) - readAt P (x.drop k) i‖ ≤ B^(r+1)*exp (-a*i) := by
  rw [readAt,readAt,List.getElem?_drop,List.take_add]
  have hh := (h (x[k+i]?.getD 0)).forget H hr (w := x.take k) (x := (x.drop k).take i)
    (by rw [List.length_take,List.length_take,List.length_drop]; omega)
  rwa [List.length_take,List.length_drop,Nat.min_eq_left (by omega : i ≤ x.length-k)] at hh

def totalMark (z : ℂ) (P : Mark) (x : Bits) :=
  ∑ i ∈ range x.length, z^i*readAt P x i

lemma total_append (z : ℂ) (P : Mark) (x : Bits) (b : Sym) :
    totalMark z P (x++[b]) = 1*totalMark z P x + 1*weighted z (P b) x := by
  rw [totalMark,List.length_append,List.length_singleton,sum_range_succ,readAt_last,
    one_mul,one_mul,weighted,totalMark]
  exact congrArg (· + z^x.length * P b x) (sum_congr rfl fun i hi => by
    rw [readAt_append P x _ (mem_range.mp hi)])

end

end TruthMines.AverageTrace
