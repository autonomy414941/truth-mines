module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Uniform

/-!
# Moving real multiplication off the surface

The involution on even pairs has two roles. It commutes with
the weight-one complex structure, and it implements the action
of D on a Clifford sandwich, after correcting the right factor.
Thus a change of quadratic form never requires applying D to
a cohomology class on the surface.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification TruthMines.MixedRamification.KS
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  {q r : QuadraticForm ℚ V} {D C : Module.End ℚ V} {d : ℚ}
  {x y : ℝ ⊗[ℚ] V} {t : ℝ}


open CliffordAlgebra

def input (h : RM q D d) : Module.End ℚ (H q) := h.θ.toLinearMap

def output (h : RM q D d) (w : V) : Module.End ℚ (H q) :=
  (q w)⁻¹ • ((LinearMap.mulRight ℚ (pair q (D w) w)) ∘ₗ input h)

theorem move (h : RM q D d) {w : V} (hw : q w ≠ 0) (z : V) (u : H q) :
    output h w (κ q w z (input h u)) = κ q w (D z) u := by
  have e : κ q (D w) (D z) u * pair q (D w) w = q (D w) • κ q w (D z) u := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_smul, κ_coe, pair_coe, κ_coe]
    rw [← mul_assoc, mul_assoc _ (ι q (D w)) (ι q (D w)), ι_sq_scalar,
      Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,smul_mul_assoc]
  change (q w)⁻¹ • (h.θ (κ q w z (h.θ u)) * pair q (D w) w) = _
  rw [h.θ_κ,h.θ_involutive,smul_mul_assoc,e,h.scale,smul_smul d⁻¹,inv_mul_cancel_left₀ h.nonzero,
    inv_smul_smul₀ hw]

theorem input_fixed (h : RM q D d) : Intertwines q q D LinearMap.id d (input h) := by
  intro a b u
  change h.θ (invariantPair q D d a b * u) = invariantPair q D d a b * h.θ u
  rw [map_mul,h.fixed_pair]

theorem output_fixed (h : RM q D d) (w : V) :
    Intertwines q q D LinearMap.id d (output h w) := by
  intro a b u
  change (q w)⁻¹ • (h.θ (invariantPair q D d a b * u) * pair q (D w) w) =
    invariantPair q D d a b * ((q w)⁻¹ • (h.θ u * pair q (D w) w))
  rw [map_mul,h.fixed_pair,mul_assoc,mul_smul_comm]

theorem fixed_complex (h : RM q D d) {p : Module.End ℚ (H q)}
    (hp : Intertwines q q D LinearMap.id d p)
    (ht : t^2 = (d : ℝ)) (hx : D.baseChange ℝ x = t • x) (hy : D.baseChange ℝ y = t • y) :
    PreservesComplex q q x y x y p := by
  have he : (LinearMap.id (R := ℚ) (M := V)).baseChange ℝ x = (1 : ℝ) • x := by
    rw [LinearMap.baseChange_id,LinearMap.id_apply,one_smul]
  simpa only [Real.sqrt_one,one_smul] using hp.complex h.nonzero ht hx hy he one_pos

theorem shifted (h : RM q D d) {w : V} (hw : q w ≠ 0) {a b : ℚ}
    (hc : ∀ z, C z = a • z + b • D z) (z : V) (u v : H q) :
    κ q w z u + κ q w (C z) v =
      κ q w z (u + a • v) + b • output h w (κ q w z (input h v)) := by
  rw [move h hw,hc,map_add,LinearMap.add_apply,map_smul,map_smul,
    LinearMap.smul_apply,LinearMap.smul_apply,map_add,map_smul,add_assoc]

end

end TruthMines.ElevenTwist
