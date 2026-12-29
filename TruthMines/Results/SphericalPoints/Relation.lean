module

public import TruthMines.Results.SphericalPoints.BasePoint

/-!
# The equation in the three coordinates

The Jacobian identities imply the generalized Fermat equation by
alternation. They also recover the tangent vector in every oriented basis.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {K : Type*} [Field K] [CharZero K] {s : Signature}
variable {A : Slot → K} {F : Slot → K[X]}

def Relation {R : Type*} [CommRing R] (s : Signature) (A x : Slot → R) : Prop :=
  A .a*x .a^s.p .a + A .b*x .b^s.p .b + A .c*x .c^s.p .c = 0

def coords (s : Signature) (F : Slot → K[X]) (u : K × K) (i : Slot) :=
  hom (s.n i) (F i) u

def slopes (s : Signature) (F : Slot → K[X]) (u v : K × K) (i : Slot) :=
  eval 0 (derivative (change s F u v i)) / (s.n i : K)

lemma tangent_relation {R : Type*} [CommRing R] {A x y : Slot → R} (h : Tangent s A x y) : Relation s A x := by
  have he (i : Slot) : A i*x i^s.p i = x i*cross x y i := by
    rw [h, Gradient, mul_left_comm, ← pow_succ', Nat.sub_add_cancel (s.ppos i)]
  rw [Relation, he, he, he]
  simp only [cross, Slot.next, Slot.prev]
  ring

lemma Identities.initial_tangent (h : Identities s A F) :
    Tangent s A (fun i => eval 0 (F i))
      (fun i => eval 0 (derivative (F i)) / (s.n i : K)) := by
  intro i
  have he := congrArg (eval 0) (h.jacobi i)
  simp only [jac, eval_sub, eval_mul, eval_natCast, eval_pow, eval_C] at he
  have hn (j : Slot) : (s.n j : K) ≠ 0 := Nat.cast_ne_zero.mpr (s.npos j).ne'
  simp only [cross, Gradient]
  field_simp [hn]
  linear_combination he

variable [Infinite K]

theorem Identities.tangent (h : Identities s A F) {u v : K × K} (hu : det u v = 1) :
    Tangent s A (coords s F u) (slopes s F u v) := by
  have he (i : Slot) : eval 0 (change s F u v i) = coords s F u i := slice_zero ..
  have ht := (h.reframe hu).initial_tangent
  rw [funext he] at ht
  exact ht

theorem Identities.relation (h : Identities s A F) {u v : K × K} (hu : det u v = 1) :
    Relation s A (coords s F u) := tangent_relation (h.tangent hu)

theorem Identities.disjoint (h : Identities s A F) (ha : ∀ i, A i ≠ 0)
    (hf : ∀ i, F i ≠ 0) {u v : K × K} (hu : det u v = 1)
    (hx : coords s F u .a = 0) (hy : coords s F u .b = 0) : False := by
  have he := h.relation hu
  rw [Relation, hx, hy, zero_pow (s.ppos _).ne', zero_pow (s.ppos _).ne',
    mul_zero, mul_zero, zero_add, zero_add] at he
  have hz : coords s F u .c = 0 := eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp he).resolve_left (ha _))
  apply h.no_base ha hf hu
  intro i
  cases i
  · exact hx
  · exact hy
  · exact hz

end SphericalPoints
