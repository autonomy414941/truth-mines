module

public import TruthMines.OddRamifiedKugaSatake.CoefficientMaps
public import Mathlib.LinearAlgebra.Trace

/-!
# The Clifford identities of the prescribed tensor

The square, the polar anticommutator and the cyclic trace recover the
original quadratic form up to the norm of the auxiliary vector.
The ternary identity detects left and right equivalences.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace Spin

open CliffordAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {q : QuadraticForm ℚ V}

theorem kappa_prod (e x y : V) (c : even q) :
    (kappa q e x (kappa q e y c) : CliffordAlgebra q) =
      q e • (ι q x * ι q y * c.val) := by
  rw [kappa_val, kappa_val, ← mul_assoc (ι q x), ← mul_assoc (ι q x),
    mul_assoc _ (ι q e), ι_sq_scalar, ← Algebra.commutes, ← Algebra.smul_def]

theorem kappa_square (e x : V) (c : even q) :
    kappa q e x (kappa q e x c) = (q e * q x) • c := by
  apply Subtype.ext
  rw [kappa_prod, ι_sq_scalar, ← Algebra.smul_def, smul_smul, Subalgebra.coe_smul]

theorem kappa_anticommute (e x y : V) (c : even q) :
    kappa q e x (kappa q e y c) + kappa q e y (kappa q e x c) =
      (q e * QuadraticMap.polar q x y) • c := by
  apply Subtype.ext
  rw [Subalgebra.coe_add, kappa_prod, kappa_prod, ← smul_add, ← add_mul,
    ι_mul_ι_add_swap, ← Algebra.smul_def, smul_smul, Subalgebra.coe_smul]

theorem kappa_triple (e x y : V) (c : even q) :
    kappa q e x (kappa q e y (kappa q e x c)) =
      q e • kappa q e (QuadraticMap.polar q x y • x - q x • y) c := by
  have h := kappa_anticommute e x y (kappa q e x c)
  rw [kappa_square, map_smul] at h
  rw [eq_sub_of_add_eq h, map_sub, map_smul, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_sub, smul_smul, smul_smul]

theorem kappa_trace [FiniteDimensional ℚ V] (q : QuadraticForm ℚ V) (e x y : V) :
    2 * LinearMap.trace ℚ (even q) (kappa q e x * kappa q e y) =
      q e * QuadraticMap.polar q x y * Module.finrank ℚ (even q) := by
  let : FiniteDimensional ℚ (even q) := KS.Descent.even_finite q
  have he : kappa q e x * kappa q e y + kappa q e y * kappa q e x =
      (q e * QuadraticMap.polar q x y) • (1 : Module.End ℚ (even q)) :=
    LinearMap.ext (kappa_anticommute e x y)
  have ht := congrArg (LinearMap.trace ℚ (even q)) he
  rw [map_add, LinearMap.trace_mul_comm ℚ (kappa q e y), ← two_mul,
    map_smul, smul_eq_mul, LinearMap.trace_one] at ht
  exact ht

theorem kappa_injective {e : V} (he : q e ≠ 0) : Function.Injective (kappa q e) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x h
  have hv : kappa q e x 1 = 0 := DFunLike.congr_fun h 1
  have hi : ι q x * ι q e = 0 := by
    simpa using congrArg (fun c : even q => c.val) hv
  have hi' := congrArg (fun c => c * ι q e) hi
  change ι q x * ι q e * ι q e = 0 * ι q e at hi'
  rw [mul_assoc, ι_sq_scalar, ← Algebra.commutes, ← Algebra.smul_def, zero_mul] at hi'
  have hz := (smul_eq_zero.mp hi').resolve_left he
  by_contra hn
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ hn
  have eq := congrArg (contractLeft (Q := q) f) hz
  rw [contractLeft_ι, hf, map_one, map_zero] at eq
  exact one_ne_zero eq

end Spin

end TruthMines.OddRamifiedKugaSatake
