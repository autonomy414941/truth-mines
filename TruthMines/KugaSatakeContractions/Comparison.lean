module

public import TruthMines.KugaSatakeContractions.Spectrum
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Comparison endomorphism of two polarizations

The rational comparison has positive real spectrum and acts by a scalar on
the period. Each polynomial square root gives an isometry preserving the
oriented Clifford volume.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
  {q r : QuadraticForm ℝ U}

namespace Frame

variable {P : Frame q} {T : Frame r} {A : Module.End ℝ U}

/-- A represents the second polar form via the first. -/
def Compares (q r : QuadraticForm ℝ U) (A : Module.End ℝ U) : Prop :=
  ∀ x y, QuadraticMap.polar q (A x) y = QuadraticMap.polar r x y

namespace Compares

theorem swap (h : Compares q r A) (x y : U) :
    QuadraticMap.polar q x (A y) = QuadraticMap.polar r x y := by
  rw [QuadraticMap.polar_comm, h _ _, QuadraticMap.polar_comm]

theorem metric (h : Compares q r A) (D : Aligned P T) (x y : U) :
    P.metric (A x) y = T.metric x y := by
  rw [Frame.metric, Frame.metric, h.swap, h.swap, h _ _, ← D.pair_x y, ← D.pair_y y,
    D.first, D.second]
  simp only [QuadraticMap.polar_smul_left, smul_eq_mul]
  ring

theorem metric_symmetric (h : Compares q r A) (D : Aligned P T) (x y : U) :
    P.metric (A x) y = P.metric x (A y) := by
  rw [h.metric D, P.metric_comm x, h.metric D, T.metric_comm]

theorem metric_positive (h : Compares q r A) (D : Aligned P T)
    (hn : T.NegativeComplement) (z : U) (hz : z ≠ 0) : 0 < P.metric (A z) z := by
  rw [h.metric D]
  exact metric_pos hn hz

theorem injective (h : Compares q r A) (hn : T.NegativeComplement) :
    Function.Injective A := by
  intro x y e
  apply polar_detect hn
  intro w
  rw [← h _ _, ← h _ _, e]

theorem common_scalar (h : Compares q r A) (D : Aligned P T) (hn : P.NegativeComplement) :
    ∃ a : ℝ, A T.x = a • T.x ∧ A T.y = a • T.y := by
  refine ⟨(D.factor ^ 2)⁻¹, polar_detect hn ?_, polar_detect hn ?_⟩
  · intro w
    rw [h _ _, QuadraticMap.polar_smul_left, smul_eq_mul]
    have e : QuadraticMap.polar q T.x w = D.factor ^ 2 * QuadraticMap.polar r T.x w := by
      rw [D.first, QuadraticMap.polar_smul_left, smul_eq_mul, ← D.pair_x w, D.first]
      ring
    rw [e, inv_mul_cancel_left₀ (pow_ne_zero _ D.pos.ne')]
  · intro w
    rw [h _ _, QuadraticMap.polar_smul_left, smul_eq_mul]
    have e : QuadraticMap.polar q T.y w = D.factor ^ 2 * QuadraticMap.polar r T.y w := by
      rw [D.second, QuadraticMap.polar_smul_left, smul_eq_mul, ← D.pair_y w, D.second]
      ring
    rw [e, inv_mul_cancel_left₀ (pow_ne_zero _ D.pos.ne')]

/-- Every real submodule containing all polynomial square roots of
the comparison contains the identity. -/
theorem span [FiniteDimensional ℝ U] (h : Compares q r A)
    (D : Aligned P T) (hp : P.NegativeComplement) (ht : T.NegativeComplement)
    (M : Submodule ℝ (Module.End ℝ U))
    (hm : ∀ p, (∀ x, Descent.polynomial A p (Descent.polynomial A p x) = A x) →
      Descent.polynomial A p ∈ M) : (LinearMap.id : Module.End ℝ U) ∈ M := by
  obtain ⟨b, a, he, ha⟩ := P.eigenbasis hp A (h.metric_symmetric D)
    (h.metric_positive D ht)
  exact Descent.identity_of_roots b a he ha M hm

end Compares

end Frame

end KS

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

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {q r : QuadraticForm ℚ V}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

theorem polar_base {A : Module.End ℚ V}
    (h : ∀ x y, QuadraticMap.polar q (A x) y = QuadraticMap.polar r x y) (x y : Space V) :
    QuadraticMap.polar (realForm q) (A.baseChange ℝ x) y =
      QuadraticMap.polar (realForm r) x y := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz =>
    rw [map_add, QuadraticMap.polar_add_left, QuadraticMap.polar_add_left, hx, hz]
  | tmul a v =>
    rw [← smul_inc, map_smul, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left]
    congr 1
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [QuadraticMap.polar_add_right, QuadraticMap.polar_add_right, hy, hz]
    | tmul b w =>
      rw [← smul_inc, QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right,
        show A.baseChange ℝ (inc v) = inc (A v) from LinearMap.baseChange_tmul _ _ _,
        polar_inc, polar_inc, h]

theorem rational_nondegenerate (hn : P.NegativeComplement) :
    Function.Injective q.polarBilin := by
  intro v w h
  apply inc_injective
  apply Frame.polar_detect hn
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [QuadraticMap.polar_add_right, QuadraticMap.polar_add_right, hx, hy]
  | tmul a x =>
    rw [← smul_inc, QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right,
      polar_inc, polar_inc, ← QuadraticMap.polarBilin_apply_apply, h,
      QuadraticMap.polarBilin_apply_apply]

/-- Comparison endomorphism, rational before extension to the reals. -/
theorem rational_comparison [FiniteDimensional ℚ V] (hn : P.NegativeComplement)
    (r : QuadraticForm ℚ V) :
    ∃ A : Module.End ℚ V, ∀ x y, QuadraticMap.polar (realForm q) (A.baseChange ℝ x) y =
      QuadraticMap.polar (realForm r) x y := by
  have hi := rational_nondegenerate hn
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi
  let E := LinearEquiv.ofBijective q.polarBilin ⟨hi, hs⟩
  refine ⟨E.symm.toLinearMap.comp r.polarBilin, polar_base ?_⟩
  intro x y
  exact DFunLike.congr_fun (E.apply_symm_apply (r.polarBilin x)) y

end Descent

end KS

end TruthMines.KugaSatakeContractions
