module

public import TruthMines.Results.ZetaMultiplicity.ProjectiveAffine
public import TruthMines.Results.ZetaMultiplicity.TraceFibers
import Mathlib.Tactic.LinearCombination

/-!
# Classes and traces in PGL₂

Every nonscalar determinant-one matrix is conjugate to the companion
matrix of its characteristic polynomial. The change of basis is in GL₂,
which is why the two unipotent classes can be handled together here.
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F]

variable (F) in
def project : SL(2,F) →* PGL(2,F) := (embed F).comp (proj F)

@[simp] theorem project_neg (g : SL(2,F)) : project F (-g) = project F g := by
  simp [project,proj_neg]

def companion (t : F) : SL(2,F) :=
  ⟨!![0,-1;1,t],by simp⟩

private theorem cyclic_vector (g : SL(2,F)) (h : project F g ≠ 1) :
    ∃ x y : F, x * (g 1 0*x + g 1 1*y) - y * (g 0 0*x + g 0 1*y) ≠ 0 := by
  by_contra! hbad
  have hc : g 1 0 = 0 := by simpa using hbad 1 0
  have hb : g 0 1 = 0 := by simpa using hbad 0 1
  have hd : g 1 1 = g 0 0 := by simpa [hc,hb,sub_eq_zero] using hbad 1 1
  have ha : g 0 0 ^ 2 = (1:F)^2 := by
    simpa only [sq,det_fin_two,hb,hd,zero_mul,sub_zero,one_mul] using g.property
  apply h
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ ha with e|e
  · have he : g = 1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc,hb,hd,e]
    rw [he,map_one]
  · have he : g = -1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc,hb,hd,e]
    rw [he,project_neg,map_one]

theorem companion_conj (g : SL(2,F)) (h : project F g ≠ 1) :
    IsConj (project F (companion g.val.trace)) (project F g) := by
  obtain ⟨x,y,he⟩ := cyclic_vector g h
  let m := !![x, g 0 0*x + g 0 1*y; y, g 1 0*x + g 1 1*y]
  let w := GeneralLinearGroup.mkOfDetNeZero m (by
    rw [show m.det = _ from det_fin_two_of ..,mul_comm (_+_) y]
    exact he)
  refine ⟨toUnits (ProjGenLinGroup.mk w),?_⟩
  change ProjGenLinGroup.mk w * ProjGenLinGroup.mk
    (SpecialLinearGroup.toGL (companion g.val.trace)) =
      ProjGenLinGroup.mk (SpecialLinearGroup.toGL g) * ProjGenLinGroup.mk w
  rw [← map_mul,← map_mul]
  apply congrArg
  apply GeneralLinearGroup.ext
  intro i j
  change (m * (companion g.val.trace).val) i j = (g.val * m) i j
  have hd := g.property
  rw [det_fin_two] at hd
  fin_cases i <;> fin_cases j <;> simp [m,companion,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination x * hd
  · linear_combination y * hd

theorem project_conj {g k : SL(2,F)} (hg : project F g ≠ 1) (hk : project F k ≠ 1)
    (ht : g.val.trace = k.val.trace) : IsConj (project F g) (project F k) := by
  have h := companion_conj g hg
  rw [ht] at h
  exact h.symm.trans (companion_conj k hk)

theorem project_eq_one {g : SL(2,F)} : project F g = 1 ↔ g = 1 ∨ g = -1 := by
  rw [project,MonoidHom.comp_apply,← map_one (embed F),embed_injective.eq_iff,
    ← MonoidHom.mem_ker,proj_ker]

theorem project_trace_zero (h₂ : (2:F) ≠ 0) {g : SL(2,F)} (ht : g.val.trace = 0) :
    project F g ≠ 1 := by
  rintro h
  rcases project_eq_one.mp h with rfl|rfl <;> simp [h₂] at ht

end TruthMines.ZetaMultiplicity.Odd
