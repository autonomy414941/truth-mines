module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.RationalPairing
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Clifford generators on the actual tangent space

Transposed multiplication by a vector, with a fixed unit vector on
the other side, squares to the given quadratic value. Consecutive
actions on the dual have the opposite order to those on cohomology.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open Module
open scoped TensorProduct

variable {X Y V : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
variable [AddCommGroup V] [Module ℚ V] {q : QuadraticForm ℚ V}

open CliffordAlgebra

def vec (q : QuadraticForm ℚ V) (a : V) :
    (ℝ ⊗[ℚ] V) →ₗ[ℝ] Module.End ℝ (ℝ ⊗[ℚ] H q) :=
  ((LinearMap.baseChangeHom ℚ ℝ (H q) (H q)).comp (κ q a)).liftBaseChange ℝ

theorem vec_tmul (q : QuadraticForm ℚ V) (a : V) (s t : ℝ) (x : V) (u : H q) :
    vec q a (s ⊗ₜ[ℚ] x) (t ⊗ₜ[ℚ] u) = (s*t) ⊗ₜ[ℚ] κ q a x u :=
  by
    rw [vec,LinearMap.liftBaseChange_tmul,LinearMap.smul_apply,LinearMap.comp_apply,
      LinearMap.baseChangeHom_apply,LinearMap.baseChange_tmul,TensorProduct.smul_tmul',smul_eq_mul]

theorem vec_rational (q : QuadraticForm ℚ V) (a x : V) :
    vec q a (1 ⊗ₜ[ℚ] x) = (κ q a x).baseChange ℝ := by
  apply LinearMap.ext
  intro u
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add,map_add,hu,hv]
  | tmul s u => rw [vec_tmul,one_mul,LinearMap.baseChange_tmul]

theorem vec_twice {a : V} (ha : q a = 1) (x y : ℝ ⊗[ℚ] V) (u : ℝ ⊗[ℚ] H q) :
    vec q a x (vec q a y u) = rotation q x y u := by
  rw [rotation,LinearMap.mulLeft_apply]
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => rw [map_add,LinearMap.add_apply,hx,hz,map_add,LinearMap.add_apply,add_mul]
  | tmul s x =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add,LinearMap.add_apply,map_add,hy,hz,map_add,add_mul]
    | tmul t y =>
      induction u using TensorProduct.inductionOn with
      | add u v hu hv => rw [map_add,map_add,hu,hv,mul_add]
      | tmul r u =>
        rw [vec_tmul,vec_tmul,κ_twice,ha,one_smul,realPair_tmul,
          Algebra.TensorProduct.tmul_mul_tmul,mul_assoc]

def genOp (q : QuadraticForm ℚ V) (a : V) :
    (ℝ ⊗[ℚ] V) →ₗ[ℝ] Module.End ℝ (Tangent (H q)) where
  toFun x := (vec q a x).dualMap
  map_add' x y := by ext u v; simp
  map_smul' s x := by ext u v; simp

theorem genOp_rat (q : QuadraticForm ℚ V) (a x : V) :
    RatEnd (genOp q a (1 ⊗ₜ[ℚ] x)) := by
  intro u hu
  change RatCycle ((vec q a (1 ⊗ₜ[ℚ] x)).dualMap u)
  rw [vec_rational]
  exact hu.transpose _

theorem genOp_pair {a : V} (ha : q a = 1) (x y : ℝ ⊗[ℚ] V) :
    genOp q a y * genOp q a x = (rotation q x y).dualMap := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  exact congrArg u (vec_twice ha x y v)

theorem genOp_sq {a : V} (ha : q a = 1) (x : ℝ ⊗[ℚ] V) (u : Tangent (H q)) :
    genOp q a x (genOp q a x u) = q.baseChange ℝ x • u := by
  have h : realPair q x x = q.baseChange ℝ x • (1 : ℝ ⊗[ℚ] H q) := by
    apply realize_injective q
    rw [realize_pair,ι_sq_scalar,map_smul,map_one,Algebra.algebraMap_eq_smul_one]
  change (genOp q a x * genOp q a x) u = _
  rw [genOp_pair ha,rotation,h]
  apply LinearMap.ext
  intro v
  rw [LinearMap.dualMap_apply,LinearMap.mulLeft_apply,smul_mul_assoc,one_mul,
    map_smul,LinearMap.smul_apply]

end KS

end

end TruthMines.MixedRamification
