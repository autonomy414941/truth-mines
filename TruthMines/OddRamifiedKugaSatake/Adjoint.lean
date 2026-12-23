module

public import TruthMines.OddRamifiedKugaSatake.Aligned
public import TruthMines.OddRamifiedKugaSatake.Normalization
public import TruthMines.OddRamifiedKugaSatake.BaseChange
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Recovering the rational comparison endomorphism

The index condition implies nondegeneracy of the rational form.
Represent each linear functional of the second polar form by a
vector of the first. The resulting rational operator is the
comparison on the entire real scalar extension.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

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

end TruthMines.OddRamifiedKugaSatake
