module

public import TruthMines.OddRamifiedKugaSatake.CoefficientMaps

/-!
# Moving a real polynomial across the period tensor

A real polynomial in a rational operator can be moved between the two
slots of each rational coefficient of the period tensor. Consequently
an isometry of this kind whose square is rational matches every
rational coefficient of the two Clifford volume elements.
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
  {g : (realForm q).IsometryEquiv (realForm r)} {A : Module.End ℚ V}

/-- Data of a polynomial normalizing isometry. The comparison map
itself need not be defined over a number field. -/
structure Normalizer (A : Module.End ℚ V) (g : (realForm q).IsometryEquiv (realForm r)) where
  S : Finset ℕ
  t : ℕ → ℝ
  expand : ∀ x, g x = ∑ i ∈ S, t i • (A ^ i).baseChange ℝ x
  square : ∃ B : Module.End ℚ V, ∀ x, g (g x) = B.baseChange ℝ x

/-- Pair after moving the first slot by the real isometry. -/
def mixed (g : (realForm q).IsometryEquiv (realForm r)) :
    V ⊗[ℚ] V →ₗ[ℚ] even (realForm r) :=
  TensorProduct.lift (((even.ι (realForm r)).bilin.restrictScalars₁₂ ℚ ℚ).compl₁₂
    ((g.toLinearEquiv.toLinearMap.restrictScalars ℚ).comp inc) inc)

theorem mixed_tmul (g : (realForm q).IsometryEquiv (realForm r)) (v w : V) :
    mixed g (v ⊗ₜ[ℚ] w) = (even.ι (realForm r)).bilin (g (inc v)) (inc w) := rfl

namespace Normalizer

theorem right (N : Normalizer A g) (z : V ⊗[ℚ] V) :
    Spin.evenEquiv g (realize q (pair q z)) =
      ∑ i ∈ N.S, N.t i • mixed g ((A ^ i).lTensor V z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, smul_add, Finset.sum_add_distrib, hx, hy]
  | tmul v w =>
    rw [pair_tmul, realize_pair, Spin.evenEquiv_ι, N.expand (inc w), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.lTensor_tmul, mixed_tmul]
    rfl

theorem left (N : Normalizer A g) {B : Module.End ℚ V} (hB : ∀ x, g (g x) = B.baseChange ℝ x)
    (z : V ⊗[ℚ] V) :
    realize r (pair r (B.rTensor V z)) =
      ∑ i ∈ N.S, N.t i • mixed g ((A ^ i).rTensor V z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, smul_add, Finset.sum_add_distrib, hx, hy]
  | tmul v w =>
    rw [LinearMap.rTensor_tmul, pair_tmul, realize_pair,
      show inc (B v) = g (g (inc v)) by rw [hB]; rfl,
      N.expand (inc v), map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.rTensor_tmul, mixed_tmul]
    rfl

theorem scalar (N : Normalizer A g) {x y : Space V} (h : ScalarAt x y A) :
    ∃ a : ℝ, g x = a • x ∧ g y = a • y := by
  choose b hb using fun n => h.pow n
  refine ⟨∑ i ∈ N.S, N.t i * b i, ?_, ?_⟩
  · rw [N.expand, Finset.sum_smul]
    exact Finset.sum_congr rfl (fun i _ => by rw [(hb i).1, smul_smul])
  · rw [N.expand, Finset.sum_smul]
    exact Finset.sum_congr rfl (fun i _ => by rw [(hb i).2, smul_smul])

/-- Simultaneous matching of every coefficient of the complex structure. -/
theorem match_volume (N : Normalizer A g) (P : Frame (realForm q)) (h : ScalarAt P.x P.y A)
    (φ : Coeff) :
    Spin.evenEquiv g (realize q (project q φ P.volume)) =
      realize r (project r φ (P.push g).volume) := by
  obtain ⟨B, hB⟩ := N.square
  obtain ⟨a, hx, hy⟩ := N.scalar h
  have e : part φ (g P.x) (g P.y) = B.rTensor V (part φ P.x P.y) := by
    rw [part_left, ← hB, hy, ← part_scalar, hx, map_smul, hx]
  change Spin.evenEquiv g (realize q (project q φ ((even.ι _).bilin P.x P.y))) =
    realize r (project r φ ((even.ι _).bilin (g P.x) (g P.y)))
  rw [project_pair, project_pair, e, N.right, N.left hB]
  exact Finset.sum_congr rfl (fun i _ => by rw [(h.pow i).balance])

end Normalizer

end Descent

end KS

end TruthMines.OddRamifiedKugaSatake
