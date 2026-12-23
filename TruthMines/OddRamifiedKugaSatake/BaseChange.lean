module

public import TruthMines.OddRamifiedKugaSatake.Realization
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Compatibility of the even Clifford algebra with real scalar extension

The real Clifford model in the definition of the Hodge morphisms is
canonically the scalar extension of the rational one. The proof uses
the full Clifford base change equivalence for injectivity and even
induction for surjectivity.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Extend the inclusion of rational even products to a real algebra homomorphism. -/
def scalarMap (q : QuadraticForm ℚ V) : (ℝ ⊗[ℚ] even q) →ₐ[ℝ] even (realForm q) :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (realize q) fun _ _ => Algebra.commutes _ _

@[simp] theorem scalarMap_tmul (q : QuadraticForm ℚ V) (a : ℝ) (c : even q) :
    scalarMap q (a ⊗ₜ[ℚ] c) = a • realize q c := by
  change algebraMap ℝ (even (realForm q)) a * realize q c = _
  exact (Algebra.smul_def a (realize q c)).symm

theorem scalarMap_val (q : QuadraticForm ℚ V) (v : ℝ ⊗[ℚ] even q) :
    (scalarMap q v : CliffordAlgebra (realForm q)) =
      ofBaseChange ℝ q ((even q).val.toLinearMap.baseChange ℝ v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a c =>
    rw [scalarMap_tmul, Subalgebra.coe_smul, realize_val, LinearMap.baseChange_tmul]
    exact Algebra.smul_def _ _
  | add x y hx hy => rw [map_add, Subalgebra.coe_add, map_add, map_add, hx, hy]

theorem scalarMap_injective (q : QuadraticForm ℚ V) : Function.Injective (scalarMap q) := by
  let f := (even q).val.toLinearMap
  have hi : Function.Injective f := fun _ _ h => Subtype.ext h
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have h (v : ℝ ⊗[ℚ] even q) : g.baseChange ℝ (f.baseChange ℝ v) = v := by
    induction v using TensorProduct.inductionOn with
    | tmul a x =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        show g (f x) = x from DFunLike.congr_fun hg x]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  intro x y e
  have he := congrArg (fun z : even (realForm q) => toBaseChange ℝ q z.val) e
  change toBaseChange ℝ q (scalarMap q x) = toBaseChange ℝ q (scalarMap q y) at he
  rw [scalarMap_val, scalarMap_val, toBaseChange_ofBaseChange, toBaseChange_ofBaseChange] at he
  exact (h x).symm.trans ((congrArg (g.baseChange ℝ) he).trans (h y))

theorem smul_inc (a : ℝ) (x : V) : a • inc x = a ⊗ₜ[ℚ] x := by
  change a • ((1 : ℝ) ⊗ₜ[ℚ] x) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem pair_mem_range (q : QuadraticForm ℚ V) (x y : Space V) :
    (even.ι (realForm q)).bilin x y ∈ (scalarMap q).range := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' =>
    rw [map_add (even.ι (realForm q)).bilin, LinearMap.add_apply]
    exact add_mem hx hx'
  | tmul a x =>
    rw [← smul_inc, map_smul (even.ι (realForm q)).bilin, LinearMap.smul_apply]
    apply (scalarMap q).range.smul_mem
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => rw [map_add]; exact add_mem hy hy'
    | tmul b y =>
      rw [← smul_inc, map_smul, ← realize_pair]
      exact ⟨_, scalarMap_tmul q b _⟩

theorem scalarMap_surjective (q : QuadraticForm ℚ V) : Function.Surjective (scalarMap q) := by
  intro c
  change c ∈ (scalarMap q).range
  obtain ⟨c, hc⟩ := c
  change c ∈ evenOdd (realForm q) 0 at hc
  induction c, hc using even_induction with
  | algebraMap a => exact (scalarMap q).range.algebraMap_mem a
  | add x y _ _ hx hy => exact add_mem hx hy
  | ι_mul_ι_mul x y z _ hz => exact (scalarMap q).range.mul_mem (pair_mem_range q x y) hz

/-- Canonical scalar extension isomorphism for the even Clifford algebra. -/
def scalarEquiv (q : QuadraticForm ℚ V) : (ℝ ⊗[ℚ] even q) ≃ₐ[ℝ] even (realForm q) :=
  AlgEquiv.ofBijective (scalarMap q) ⟨scalarMap_injective q, scalarMap_surjective q⟩

end KS

end TruthMines.OddRamifiedKugaSatake
