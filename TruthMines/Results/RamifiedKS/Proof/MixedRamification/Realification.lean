module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.TensorComparison
public import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Realification of the even Kuga–Satake module

The realified pair product embeds in the Clifford algebra of the actual
real quadratic space. We will use it to prescribe the complex structure
at an arbitrary oriented positive plane.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {q r : QuadraticForm ℚ V} {D C : Module.End ℚ V} {d : ℚ}

scoped instance ratTwo : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- Multiplication of two real vectors as an element of the realified
rational weight-one space. -/
def realPair (q : QuadraticForm ℚ V) : LinearMap.BilinMap ℝ (ℝ ⊗[ℚ] V) (ℝ ⊗[ℚ] H q) :=
  LinearMap.BilinMap.baseChange ℝ (pair q)

theorem realPair_tmul (q : QuadraticForm ℚ V) (a b : ℝ) (x y : V) :
    realPair q (a ⊗ₜ[ℚ] x) (b ⊗ₜ[ℚ] y) = (a * b) ⊗ₜ[ℚ] pair q x y :=
  LinearMap.BilinMap.baseChange_tmul _ _ _ _ _

def realize (q : QuadraticForm ℚ V) : ℝ ⊗[ℚ] H q →ₐ[ℝ] CliffordAlgebra (q.baseChange ℝ) :=
  (ofBaseChange ℝ q).comp (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) (even q).val)

theorem realize_injective (q : QuadraticForm ℚ V) : Function.Injective (realize q) := by
  let f := (even q).val.toLinearMap
  have hi : Function.Injective f := fun _ _ h => Subtype.ext h
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hi)
  have hd : g.baseChange ℝ ∘ₗ f.baseChange ℝ = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id]
  intro x y h
  have e : f.baseChange ℝ x = f.baseChange ℝ y := (equivBaseChange ℝ q).symm.injective h
  have h' := congrArg (g.baseChange ℝ) e
  change (g.baseChange ℝ ∘ₗ f.baseChange ℝ) x = (g.baseChange ℝ ∘ₗ f.baseChange ℝ) y at h'
  rw [hd] at h'
  exact h'

theorem realize_pair (q : QuadraticForm ℚ V) (x y : ℝ ⊗[ℚ] V) :
    realize q (realPair q x y) = ι (q.baseChange ℝ) x * ι (q.baseChange ℝ) y := by
  induction x using TensorProduct.inductionOn with

  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, add_mul, hx, hx']
  | tmul a x =>
    induction y using TensorProduct.inductionOn with

    | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, mul_add]
    | tmul b y =>
      rw [realPair_tmul, realize, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul]
      change ofBaseChange ℝ q ((a*b) ⊗ₜ[ℚ] (ι q x * ι q y)) = _
      rw [← Algebra.TensorProduct.tmul_mul_tmul, map_mul, ofBaseChange_tmul_ι, ofBaseChange_tmul_ι]

end KS

end

end TruthMines.MixedRamification
