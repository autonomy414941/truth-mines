module

public import TruthMines.Results.Estimation.Detection
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Orthogonal projection away from the radical slopes

The double commutator represents a given affine multiplier modulo
the solvable radical. Its directional derivative along the original
slope vanishes. Taking the slope perpendicular to the radical
slopes forces its square norm to vanish. -/

@[expose] public noncomputable section

open scoped Classical ContDiff RealInnerProductSpace
open Finset Module LieAlgebra
namespace TruthMines.Results.Estimation

attribute [local instance high] lieRingSelfModule

variable {V : Type*} [Fintype V]

variable [DecidableEq V] {E : Operators V} [FiniteDimensional ℝ E] {L : Op V}

private theorem orthogonal_zero (hL : Euclidean L) (hl : L ∈ E)
    (ho : AffineTest E) {v : Space V} (hv : v ∈ (slopes E)ᗮ)
    (x : E) {c : ℝ} (hx : x.val = mult (affine v c)) : v = 0 := by
  obtain ⟨y, hy⟩ := radical_double x (ho.cube hx)
  obtain ⟨g, hg⟩ := ho.double hx y
  have hd := ho.perpendicular hL hl hx y hg
  have he : (x - ⁅x, ⁅x, y⁆⁆ : E).val = mult (affine v c - g) := by
    change x.val - (⁅x, ⁅x, y⁆⁆ : E).val = _
    rw [hx, hg, mult_sub]
  obtain ⟨u, d, hu⟩ := (solvable_affine hL hl (radical ℝ E) _ hy he).rep
  have hm : u ∈ slopes E := ⟨_, d, hy, hu ▸ he⟩
  have hp := (Submodule.mem_orthogonal _ _).mp hv u hm
  have hh := congrArg (D v) hu
  rw [map_sub, hd, sub_zero, D_affine, D_affine, hp, zero_smul] at hh
  have he' := congrArg (fun f : Smooth V => f.val 0) hh
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simpa using he'

theorem affine_radical (hL : Euclidean L) (hl : L ∈ E) (ho : AffineTest E)
    (x : E) {g : Smooth V} (hx : x.val = mult g) (hg : IsAffine g) :
    x ∈ radical ℝ E := by
  obtain ⟨v, c, rfl⟩ := hg.rep
  obtain ⟨u, hu, w, hw, hv⟩ := (slopes E).exists_add_mem_mem_orthogonal v
  obtain ⟨a, d, ha, he⟩ := hu
  have hr : (x - a : E).val = mult (affine w (c - d)) := by
    change x.val - a.val = _
    rw [hx, he, ← mult_sub, ← affine_sub, hv, add_sub_cancel_left]
  have hw0 := orthogonal_zero hL hl ho hw (x - a) hr
  rw [hw0] at hr
  have hr' : x - a + a ∈ radical ℝ E :=
    (radical ℝ E).add_mem (scalar_radical (x - a) _ hr) ha
  rwa [sub_add_cancel] at hr'

end TruthMines.Results.Estimation
