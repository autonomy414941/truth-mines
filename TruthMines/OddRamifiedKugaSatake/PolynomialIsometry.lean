module

public import TruthMines.OddRamifiedKugaSatake.Compare

/-!
# Polynomial square roots are isometries between the two forms

Self-adjointness for the original indefinite form passes to every
polynomial. Both signs on the positive plane yield the same Clifford
volume element.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
  {q r : QuadraticForm ℝ U}

namespace Frame

open scoped Polynomial
open Descent

variable {P : Frame q} {T : Frame r} {A : Module.End ℝ U}

theorem Compares.pow_adjoint (h : Compares q r A) (n : ℕ) (x y : U) :
    QuadraticMap.polar q ((A ^ n) x) y = QuadraticMap.polar q x ((A ^ n) y) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [pow_succ, Module.End.mul_apply, ih]
    rw [h _ _, pow_succ', Module.End.mul_apply, h.swap]

theorem Compares.poly_adjoint (h : Compares q r A) (p : ℝ[X]) (x y : U) :
    QuadraticMap.polar q (polynomial A p x) y = QuadraticMap.polar q x (polynomial A p y) := by
  rw [QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply,
    ← QuadraticMap.polarBilin_apply_apply, polynomial_apply, polynomial_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm _ y, h.pow_adjoint]

theorem Compares.poly_value (h : Compares q r A) {p : ℝ[X]}
    (hs : ∀ x, polynomial A p (polynomial A p x) = A x) (x : U) :
    q (polynomial A p x) = r x := by
  have e := h.poly_adjoint p x (polynomial A p x)
  rw [hs, h.swap, QuadraticMap.polar_self, QuadraticMap.polar_self, two_smul,
    two_smul] at e
  linarith only [e]

/-- The isometry obtained from one choice of signs on the spectrum. -/
def Compares.isometry [FiniteDimensional ℝ U] (h : Compares q r A)
    (ht : T.NegativeComplement) (p : ℝ[X])
    (hs : ∀ x, polynomial A p (polynomial A p x) = A x) : r.IsometryEquiv q := by
  have hi : Function.Injective (polynomial A p) := by
    intro x y e
    apply h.injective ht
    rw [← hs, ← hs y, e]
  exact {
    __ := LinearEquiv.ofBijective (polynomial A p) ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
    map_app' := h.poly_value hs }

theorem scalar_volume (D : Aligned P T) (g : r.IsometryEquiv q)
    (a : ℝ) (hx : g T.x = a • T.x) (hy : g T.y = a • T.y) :
    (T.push g).volume = P.volume := by
  have he : g T.x = (a * D.factor) • P.x := by rw [hx, D.first, smul_smul]
  have he' : g T.y = (a * D.factor) • P.y := by rw [hy, D.second, smul_smul]
  have hv : q (g T.x) = 1 := (g.map_app _).trans T.first
  rw [he, QuadraticMap.map_smul, P.first, smul_eq_mul, mul_one] at hv
  change (even.ι q).bilin (g T.x) (g T.y) = (even.ι q).bilin P.x P.y
  rw [he, he', map_smul (even.ι q).bilin, LinearMap.smul_apply, map_smul, smul_smul,
    hv, one_smul]

end Frame

end KS

end TruthMines.OddRamifiedKugaSatake
