import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.CharP.Two

/-! Binary differences and algebraic degree, using the vanishing-difference
definition. An iterated difference at the top degree is multilinear. -/

namespace TruthMines.AlternatingRank

abbrev Bit := ZMod 2
abbrev Bits (ι : Type*) := ι → Bit

variable {ι : Type*}

theorem bit_cases (a : Bit) : a = 0 ∨ a = 1 := by revert a; decide

def delta (a : Bits ι) (f : Bits ι → Bit) : Bits ι → Bit := fun x => f (x+a) + f x

def diff : List (Bits ι) → (Bits ι → Bit) → Bits ι → Bit
  | [], f => f
  | a :: l, f => delta a (diff l f)

/-- Degree at most d over the binary field, equivalently the (d+1)-fold
additive derivatives all vanish. -/
def Degree (f : Bits ι → Bit) (d : ℕ) : Prop :=
  ∀ l : List (Bits ι), l.length = d+1 → diff l f = 0

theorem delta_comm (a b : Bits ι) (f : Bits ι → Bit) :
    delta a (delta b f) = delta b (delta a f) := by
  ext x
  simp only [delta, add_right_comm x a b]
  rw [add_assoc, add_assoc (f (x + b + a)), add_left_comm (f (x+a)) (f (x+b))]

theorem diff_delta (l : List (Bits ι)) (a : Bits ι) (f : Bits ι → Bit) :
    diff l (delta a f) = delta a (diff l f) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [diff, ih, delta_comm, diff]

theorem diff_append (l l' : List (Bits ι)) (f : Bits ι → Bit) :
    diff (l ++ l') f = diff l (diff l' f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, diff, ih, diff]

theorem Degree.diff {d k : ℕ} {f : Bits ι → Bit} (h : Degree f (k+d))
    (l : List (Bits ι)) (hl : l.length = d) : Degree (diff l f) k := by
  intro l' he
  rw [← diff_append]
  exact h _ (by rw [List.length_append, hl, he]; omega)

theorem Degree.delta {d : ℕ} {f : Bits ι → Bit} (h : Degree f (d+1))
    (a : Bits ι) : Degree (delta a f) d := h.diff [a] rfl

theorem constant_of_degree_zero {f : Bits ι → Bit} (h : Degree f 0) (x : Bits ι) :
    f x = f 0 := by
  have he : f x + f 0 = 0 := by
    simpa [diff, delta] using congrFun (h [x] rfl) 0
  exact add_right_cancel (he.trans (CharTwo.add_self_eq_zero _).symm)

theorem affine_delta_add {f : Bits ι → Bit} (h : Degree f 1) (x a b : Bits ι) :
    delta (a+b) f x = delta a f x + delta b f x := by
  have he : delta a f (x+b) = delta a f x :=
    (constant_of_degree_zero (h.delta a) _).trans (constant_of_degree_zero (h.delta a) _).symm
  rw [← he]
  simp only [delta, add_right_comm x b a, add_assoc, CharTwo.add_cancel_left]

theorem affine_delta_smul (f : Bits ι → Bit) (x a : Bits ι) (t : Bit) :
    delta (t • a) f x = t * delta a f x := by
  rcases bit_cases t with rfl | rfl <;> simp [delta, CharTwo.add_self_eq_zero]

theorem diff_affine (l : List (Bits ι)) (f : Bits ι → Bit)
    (A : Bits ι →ₗ[Bit] Bits ι) (b x : Bits ι) :
    diff l (fun y => f (A y + b)) x = diff (l.map A) f (A x + b) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    simp only [diff, List.map_cons, delta, ih, map_add, add_right_comm (A x) (A a) b]

end TruthMines.AlternatingRank
