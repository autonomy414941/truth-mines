module

public import TruthMines.Results.DyadicFractions.Rigidity
public import TruthMines.Results.DyadicFractions.Bound

/-!
# Simultaneous action on all maximal minors

A choice of columns consists of a passive row index in every copy
and one bit in each tensor slot of each copy. Expanding the determinant
shows that a simultaneous right action acts on the minors by the same
two-dimensional matrices in the enlarged set of slots.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.SparseFractions Matrix

variable {J K : Type} [Fintype J] [Field K]

abbrev Coord (J : Type) := Bits J × Bits J
abbrev Rows (J : Type) (r : ℕ) := Fin r → Bits J
abbrev Slots (J : Type) (r : ℕ) := Fin r × J
abbrev ArrayOf (J : Type) (r : ℕ) (K : Type) [Field K] := Packet (Rows J r) (Slots J r) K

variable {r : ℕ}

def select (o : Rows J r) (b : Bits (Slots J r)) (i : Fin r) : Coord J :=
  (o i,fun j => b (i,j))

def layout (J : Type) (r : ℕ) : Rows J r × Bits (Slots J r) ≃ (Fin r → Coord J) where
  toFun p := select p.1 p.2
  invFun c := (fun i => (c i).1,fun p => (c p.1).2 p.2)
  left_inv _ := rfl
  right_inv _ := rfl

def listOf (P : ArrayOf J r K) (c : Fin r → Coord J) :=
  P (fun i => (c i).1) (fun p => (c p.1).2 p.2)

def duplicate (r : ℕ) (A : J → Prop) (p : Slots J r) := A p.2

def entries (W : Tensor J K) (v : Coord J) := W v.1 v.2

def mix (T : Tensor J K) (H : SystemOf (Coord J) r K) : SystemOf (Coord J) r K :=
  fun p i => ∑ c, T p.2 c * H (p.1,c) i

theorem mix_null (T W : Tensor J K) (H : SystemOf (Coord J) r K) :
    Null (mix T H) (entries W) ↔ Null H (entries (W*T)) := by
  unfold Null
  apply forall_congr'
  intro i
  simp only [mix,entries,Fintype.sum_prod_type,Matrix.mul_apply,Finset.mul_sum,
    Finset.sum_mul,mul_assoc]
  apply iff_of_eq
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]

theorem mixed_minor (T : Tensor J K) (H : SystemOf (Coord J) r K)
    (o : Rows J r) (b : Bits (Slots J r)) :
    minor (mix T H) (select o b) = ∑ c : Fin r → Bits J,
      (∏ i, T (fun j => b (i,j)) (c i)) * minor H (fun i => (o i,c i)) := by
  simp only [minor,Matrix.det_apply',square,Matrix.of_apply,mix,select,Fintype.prod_sum,
    prod_mul_distrib,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem minor_act (A : J → Prop) (M : Mat K) (H : SystemOf (Coord J) r K)
    (o : Rows J r) (b : Bits (Slots J r)) :
    minor (mix (act A M) H) (select o b) =
      (act (duplicate r A) M *ᵥ fun c => minor H (select o c)) b := by
  rw [mixed_minor,← Equiv.sum_comp (Equiv.curry (Fin r) J (Fin 2))]
  change _ = ∑ c, act (duplicate r A) M b c * minor H (select o c)
  refine sum_congr rfl fun c _ => ?_
  simp only [act,pack_apply,Fintype.prod_prod_type,duplicate]
  rfl

theorem minor_torus (x : K) (H : SystemOf (Coord J) r K)
    (o : Rows J r) (b : Bits (Slots J r)) :
    minor (mix (pack (fun _ => torus x)) H) (select o b) =
      x ^ level b * minor H (select o b) := by
  have he {I : Type} [Fintype I] (A : I → Prop) (h : ∀ i, A i) :
      act A (torus x) = pack (fun _ => torus x) := by
    simp [act,h]
  rw [← he (fun _ => True) (fun _ => trivial),minor_act,he (duplicate r (fun _ : J => True)) (fun _ => trivial),
    diagonal_pack,Matrix.mulVec_diagonal]

theorem mix_mul (T U : Tensor J K) (H : SystemOf (Coord J) r K) :
    mix (T*U) H = mix T (mix U H) := by
  funext p i
  exact congrFun (mulVec_mulVec (fun b => H (p.1,b) i) T U).symm p.2

end TruthMines.DyadicFractions
