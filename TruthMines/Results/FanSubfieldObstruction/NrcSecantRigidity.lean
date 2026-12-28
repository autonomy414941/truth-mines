module

public import TruthMines.Results.FanSubfieldObstruction.NrcSecantRank
public import TruthMines.Results.FanSubfieldObstruction.NrcSecantResidual
public import TruthMines.Results.FanSubfieldObstruction.NrcSecantGeometry

/-!
# Recovering the parent kernel on a conjugate secant

A nonrational nonpole parameter has a nonzero mixed solution. The polynomial
left inverse determines it up to scale and a second boundary forbids that
solution from extending to the parent.
-/

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset GlynnBoundary TruthMines.ArcMatrixKernelRigidity

variable {K : Type*} [Field K]

private theorem mixed_pivot_ne (φ : F9 →+* K) (t : K) (ht : ∀ z, t ≠ φ z) :
    mixedWeight φ t 175 ≠ 0 := by
  have hc : c₀ 175 = fin9ToF9 8 ∧ c₁ 175 = fin9ToF9 6 ∧ c₂ 175 = 0 := by decide
  simp only [mixedWeight,hc.1,hc.2.1,hc.2.2,map_zero,mul_zero,add_zero]
  intro he
  apply ht (-(fin9ToF9 8) / fin9ToF9 6)
  rw [map_div₀,map_neg,eq_div_iff ((map_ne_zero φ).mpr (by decide))]
  linear_combination he

/-- Off the reciprocal locus, all actual parent weights vanish on five-sets. -/
theorem parent_zero_of_nonpole (φ : F9 →+* K) (t : K) (ht : ∀ z, t ≠ φ z)
    (hsq : t^2 ≠ φ delta) {y : Finset (Fin 11) → K}
    (hy : InChowdhuryLeftKernel (lift φ t) 2 y) :
    ∀ C, C.card = 5 → y C = 0 := by
  classical
  let x := puncturedWeight (lift φ t) 0 y
  let z := mixedVector φ t
  let k := x (row 175).val / mixedWeight φ t 175
  have hv := isArc φ t ht
  have hx := puncturedWeight_mem hv (by decide) 0 pivot_ok hy
  have hz := mixedVector_mem φ t
  have hdiff : InHeightPencil (lift φ t) 0 pivot (fun C => x C - k * z C) := by
    intro S hs ha
    obtain ⟨h1,h2⟩ := hx S hs ha
    obtain ⟨h3,h4⟩ := hz S hs ha
    dsimp only [x,z]
    constructor
    · simp only [sum_sub_distrib, ← mul_sum,h1,h3,mul_zero,sub_self]
    · simp only [sub_mul,mul_assoc,sum_sub_distrib, ← mul_sum,h2,h4,mul_zero,sub_self]
  have he (d : Fin 252) : x (row d).val = k * mixedWeight φ t d := by
    apply sub_eq_zero.mp
    simpa only [z,mixedVector_row] using mixed_zero_of_row φ t ht hsq hdiff
      (by simp [z,k,div_mul_cancel₀ _ (mixed_pivot_ne φ t ht)]) d
  have hr := residual_zero_of_parent φ t hy
  change residual φ t (fun d => x (row d).val) = 0 at hr
  rw [funext he, residual_smul] at hr
  have hk := (mul_eq_zero.mp hr).resolve_right (residual_mixedWeight_ne φ t ht)
  apply puncturedWeight_detects hv (by decide) 0 hy
  intro C hc hzero
  obtain ⟨d,hd⟩ := row.surjective (⟨C,hc,hzero⟩ : GlynnRow)
  simpa only [x,hd,hk,zero_mul] using he d

end TruthMines.FanSubfieldObstruction.NrcSecant
