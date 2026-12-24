module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Realification

/-!
# Comparison of real quadratic polarizations

Over the two embeddings of the real quadratic field the ratio is read
off from the eigenvalue of the rational operator C.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {q r : QuadraticForm ℚ V} {D C : Module.End ℚ V} {d : ℚ}

scoped instance realTwo : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

theorem RM.adjoint (h : RM q D d) (x y : V) :
    q.polarBilin (D x) y = q.polarBilin x (D y) := by
  have e (z : V) : q.polarBilin (D x) (D z) = d * q.polarBilin x z := by
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, h.scale]
    ring
  have f := e (D y)
  rw [h.square, map_smul, smul_eq_mul] at f
  exact mul_left_cancel₀ h.nonzero f

theorem Change.adjoint (h : Change q r D C d) (x y : V) :
    r.polarBilin (C x) y = r.polarBilin x (C y) := by
  obtain ⟨a,b,e⟩ := h.expansion
  simp only [e, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h.tgt.adjoint]

theorem Change.polar (h : Change q r D C d) (x y : V) :
    r.polarBilin (C x) y = q.polarBilin x y := by
  have hs : r.polarBilin (C y) x = r.polarBilin (C x) y := by
    rw [h.adjoint y, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
      QuadraticMap.polar_comm]
  have he (z : V) : r.polarBilin (C z) z = 2 * q z := h.relation z
  have e := he (x + y)
  simp only [map_add, LinearMap.add_apply, he, hs] at e
  rw [QuadraticMap.polarBilin_apply_apply q, QuadraticMap.polar]
  linear_combination e / 2

theorem Change.real_polar (h : Change q r D C d) (x y : ℝ ⊗[ℚ] V) :
    (r.baseChange ℝ).polarBilin (C.baseChange ℝ x) y = (q.baseChange ℝ).polarBilin x y := by
  rw [QuadraticForm.polarBilin_baseChange, QuadraticForm.polarBilin_baseChange]
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul b y =>
      rw [LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
        LinearMap.BilinForm.baseChange_tmul, h.polar]

theorem Change.real_scale (h : Change q r D C d) {x : ℝ ⊗[ℚ] V} {c : ℝ}
    (hx : C.baseChange ℝ x = c • x) :
    c * r.baseChange ℝ x = q.baseChange ℝ x := by
  have e := h.real_polar x x
  rw [hx, map_smul, LinearMap.smul_apply, smul_eq_mul,
    QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar_self, QuadraticMap.polar_self, two_smul, two_smul] at e
  linear_combination e / 2

end KS

end

end TruthMines.MixedRamification
