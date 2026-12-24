module

public import TruthMines.MixedRamification.Spanning
public import TruthMines.MixedRamification.Mobius

/-!
# Real reflection formula at the distinguished embedding

We check a rational displacement of rank two. Passing to the
eigenspace leaves a single negative real direction, giving the
Lorentzian half-turn with central sign minus one.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

open Matrix
open scoped Matrix

abbrev realAction (a : Sq 6) := (action a).baseChange ℝ

structure Reflects (a : Sq 6) (v : Six) : Prop where
  preserves : aᵀ * source * a = source
  commutes : a * radical = radical * a
  negative : action a v = -v
  direction : ∀ x, x - action a x ∈ Submodule.span ℚ ({v, sqrtFive v} : Set Six)
  time : qR (project v) < 0

namespace Reflects

variable {a : Sq 6} {v : Six} (h : Reflects a v)

include h

theorem polar (x y : RV) :
    qR.polarBilin (realAction a x) (realAction a y) = qR.polarBilin x y := by
  have e (x y : Six) : Q.polarBilin (action a x) (action a y) = Q.polarBilin x y := by
    simp only [Q, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add,
      form_transformed, h.preserves]
  rw [QuadraticForm.polarBilin_baseChange]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul c x =>
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul d y =>
      rw [realAction, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,e]

theorem on_project (x : Six) : realAction a (project x) = project (action a x) := by
  rw [realAction, project, map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
    sqrtFive, ← action_mul, h.commutes, action_mul, project]
  rfl

theorem reverse : realAction a (project v) = -project v := by
  rw [h.on_project, h.negative, project, map_neg, TensorProduct.tmul_neg,
    TensorProduct.tmul_neg, project, neg_add]

theorem difference (x : Six) :
    ∃ b : ℝ, project x - realAction a (project x) = b • project v := by
  obtain ⟨b,c,e⟩ := Submodule.mem_span_pair.mp (h.direction x)
  have hs (x y : Six) : project (x-y) = project x - project y := by
    rw [← add_left_inj (project y), ← project_add, sub_add_cancel, sub_add_cancel]
  rw [h.on_project, ← hs, ← e, project_add, project_scale, project_scale, project_sqrt,
    smul_smul, ← add_smul]
  exact ⟨_,rfl⟩

theorem displacement (x : space) : ∃ b : ℝ, frame x - realAction a (frame x) = b • project v := by
  obtain ⟨r,hr⟩ := h.difference axis
  obtain ⟨s,hs⟩ := h.difference row
  obtain ⟨u,hu⟩ := h.difference column
  let y := x 0 * (Real.sqrt (-qR (project axis)))⁻¹
  let z := x 1 * (Real.sqrt (qR (project row)))⁻¹
  let w := x 2 * (Real.sqrt (qR (project column)))⁻¹
  have e : frame x = y • project axis + z • project row + w • project column := by
    simp only [frame,timeAxis,east,north,y,z,w,mul_smul,LinearMap.coe_mk,AddHom.coe_mk]
  refine ⟨y*r+z*s+w*u,?_⟩
  rw [e,map_add,map_add,map_smul,map_smul,map_smul,add_smul,add_smul,mul_smul y r,mul_smul z s,
    mul_smul w u,← hr,← hs,← hu,smul_sub,smul_sub,smul_sub]
  abel

end Reflects

end Family

end

end TruthMines.MixedRamification
