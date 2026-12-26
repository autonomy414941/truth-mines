module

public import TruthMines.Results.EFunctions.Blocks

/-!
# Multiplication by the dual fundamental matrix in polynomial coordinates

One enlargement of the product space accommodates every row of the
matrix. The resulting polynomial linear maps intertwine the connections
up to a term involving the original differential system.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix Module Finset PowerSeries

structure Enlargement {α : Type} [Fintype α] (g : Poly) (A : Matrix α α Poly)
    (J K : Type) where
  transport : Transport g A
  src : LocalFrame g J
  tgt : LocalFrame g K
  mul : ∀ {y}, y ∈ src.space → ∀ i j, transport.mat i j * y ∈ tgt.space

variable {α J K ι : Type} [Fintype α] {g : Poly} {A : Matrix α α Poly}

def Transport.enlarge (H : Transport g A) (D : ℕ) :
    Enlargement g A (Fin (finrank Poly (H.space D))) (Fin (finrank Poly (H.space (D+1)))) :=
  ⟨H, H.frame D, H.frame (D+1), fun h => H.mul_mem h⟩

namespace Enlargement

variable [Fintype J] [Fintype K] [Fintype ι]
    (e : Enlargement g A J K) (c : ι → α → ℚ) (k : α)

def product (p : ι × J → Poly) : Series :=
  ∑ i, ∑ j, shift (Polynomial.C (c i j)) * (e.transport.mat j k * e.src.sectionAt p i)

omit [Fintype K] in
lemma product_mem (p : ι × J → Poly) : e.product c k p ∈ e.tgt.space :=
  e.tgt.space.sum_mem fun _ _ => e.tgt.space.sum_mem fun _ _ =>
    shift_mul_mem (e.mul (e.src.realize_mem _) _ _) _

def mult : (ι × J → Poly) →ₗ[Poly] (K → Poly) where
  toFun p := e.tgt.coords ⟨_, e.product_mem c k p⟩
  map_add' p q := by
    apply e.tgt.injective
    simp only [map_add, LocalFrame.realize_coords, product, LocalFrame.sectionAt_add,
      mul_add, sum_add_distrib]
  map_smul' a p := by
    apply e.tgt.injective
    simp only [RingHom.id_apply, LocalFrame.realize_smul, LocalFrame.realize_coords, product,
      LocalFrame.sectionAt_smul, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma realize_mult (p : ι × J → Poly) :
    e.tgt.realize (e.mult c k p) = e.product c k p :=
  e.tgt.realize_coords ⟨_,e.product_mem c k p⟩

lemma initial (p : ι × J → Poly) :
    atOne (e.mult c k p) ⬝ᵥ e.tgt.init =
      ∑ i, c i k * constantCoeff (e.src.sectionAt p i) := by
  classical
  rw [← LocalFrame.at_zero, e.realize_mult]
  simp [product, shift_at_zero, e.transport.initial, ite_mul, mul_ite]

variable [DecidableEq ι]

omit [Fintype K] in
lemma product_op (p : ι × J → Poly) :
    e.product c k ((Connection.coordinates g (e.src.block ι)).op p) =
      localDiff g (e.product c k p) + ∑ m, shift (A m k) * e.product c m p := by
  simp only [product, LocalFrame.sectionAt_op, map_sum, localDiff_mul, localDiff_const,
    zero_mul, zero_add, e.transport.diff, mul_sum, sum_mul, neg_mul]
  conv => rhs; rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  conv => rhs; rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_add, mul_neg, mul_sum]
  have he : (∑ m, shift (Polynomial.C (c i j)) *
      (shift (A m k) * e.transport.mat j m * e.src.sectionAt p i)) =
      ∑ m, shift (A m k) * (shift (Polynomial.C (c i j)) *
        (e.transport.mat j m * e.src.sectionAt p i)) :=
    sum_congr rfl fun m _ => by ring
  rw [he]; ring

theorem mult_op (p : ι × J → Poly) :
    e.mult c k ((Connection.coordinates g (e.src.block ι)).op p) =
      (Connection.coordinates g e.tgt.mat).op (e.mult c k p) +
        ∑ m, A m k • e.mult c m p := by
  apply e.tgt.injective
  simp only [map_add, map_sum, LocalFrame.realize_smul, LocalFrame.realize_op,
    e.realize_mult, e.product_op]

end Enlargement
end TruthMines.EFunctions
