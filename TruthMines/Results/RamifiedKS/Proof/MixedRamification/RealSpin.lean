module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Realification

/-!
# Intertwining on the real period domain

Extend the operator identity to real coefficients. In a single real
multiplication eigenspace it reduces to the usual ordered product of
two real vectors, with scalar equal to the eigenvalue of C.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {q r : QuadraticForm ℚ V} {D C : Module.End ℚ V} {d : ℚ}

/-- Realification of the sum of a pair and its parity conjugate. -/
def realInvariant (q : QuadraticForm ℚ V) (D : Module.End ℚ V) (d : ℚ)
    (x y : ℝ ⊗[ℚ] V) : ℝ ⊗[ℚ] H q :=
  realPair q x y + d⁻¹ • realPair q (D.baseChange ℝ x) (D.baseChange ℝ y)

theorem realInvariant_tmul (q : QuadraticForm ℚ V) (D : Module.End ℚ V) (d : ℚ)
    (a b : ℝ) (x y : V) :
    realInvariant q D d (a ⊗ₜ[ℚ] x) (b ⊗ₜ[ℚ] y) = (a * b) ⊗ₜ[ℚ] invariantPair q D d x y := by
  rw [realInvariant, realPair_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
    realPair_tmul, invariantPair, TensorProduct.tmul_add, TensorProduct.tmul_smul]

theorem realInvariant_add_left (q : QuadraticForm ℚ V) (D : Module.End ℚ V) (d : ℚ)
    (x y z : ℝ ⊗[ℚ] V) :
    realInvariant q D d (x + y) z = realInvariant q D d x z + realInvariant q D d y z := by
  simp only [realInvariant, map_add, LinearMap.add_apply, smul_add]
  exact add_add_add_comm _ _ _ _

theorem realInvariant_add_right (q : QuadraticForm ℚ V) (D : Module.End ℚ V) (d : ℚ)
    (x y z : ℝ ⊗[ℚ] V) :
    realInvariant q D d x (y + z) = realInvariant q D d x y + realInvariant q D d x z := by
  simp only [realInvariant, map_add, smul_add]
  exact add_add_add_comm _ _ _ _

theorem Intertwines.real {f : H q →ₗ[ℚ] H r} (h : Intertwines q r D C d f)
    (x y : ℝ ⊗[ℚ] V) (u : ℝ ⊗[ℚ] H q) :
    f.baseChange ℝ (realInvariant q D d x y * u) =
      realInvariant r D d (C.baseChange ℝ x) y * f.baseChange ℝ u := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => rw [realInvariant_add_left, add_mul, map_add, hx, hx',
      map_add, realInvariant_add_left, add_mul]
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => rw [realInvariant_add_right, add_mul, map_add, hy, hy',
        realInvariant_add_right, add_mul]
    | tmul b y =>
      induction u using TensorProduct.inductionOn with
      | add u u' hu hu' => rw [mul_add, map_add, hu, hu', map_add, mul_add]
      | tmul c z =>
        rw [realInvariant_tmul, LinearMap.baseChange_tmul, realInvariant_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul,
          LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, h]

theorem invariant_eigen (q : QuadraticForm ℚ V) {x y : ℝ ⊗[ℚ] V} {t : ℝ}
    (hd : d ≠ 0) (ht : t ^ 2 = (d : ℝ)) (hx : D.baseChange ℝ x = t • x)
    (hy : D.baseChange ℝ y = t • y) :
    realInvariant q D d x y = (2 : ℝ) • realPair q x y := by
  rw [realInvariant, hx, hy, map_smul, map_smul, LinearMap.smul_apply,
    smul_smul, ← sq, ht, ← IsScalarTower.algebraMap_smul ℝ d⁻¹,
    map_inv₀, show algebraMap ℚ ℝ d = (d : ℝ) from rfl,
    inv_smul_smul₀ (by exact_mod_cast hd : (d : ℝ) ≠ 0),
    two_smul]

theorem Intertwines.eigen {f : H q →ₗ[ℚ] H r} (h : Intertwines q r D C d f)
    {x y : ℝ ⊗[ℚ] V} {t c : ℝ} (hd : d ≠ 0) (ht : t ^ 2 = (d : ℝ))
    (hx : D.baseChange ℝ x = t • x) (hy : D.baseChange ℝ y = t • y)
    (hc : C.baseChange ℝ x = c • x) (u : ℝ ⊗[ℚ] H q) :
    f.baseChange ℝ (realPair q x y * u) = c • (realPair r x y * f.baseChange ℝ u) := by
  have hcx : D.baseChange ℝ (C.baseChange ℝ x) = t • C.baseChange ℝ x := by
    rw [hc, map_smul, hx, smul_comm]
  have e := h.real x y u
  rw [invariant_eigen q hd ht hx hy, invariant_eigen r hd ht hcx hy, hc,
    map_smul, LinearMap.smul_apply, smul_mul_assoc, map_smul (f.baseChange ℝ),
    smul_mul_assoc, smul_mul_assoc] at e
  exact smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0) e

end KS

end

end TruthMines.MixedRamification
