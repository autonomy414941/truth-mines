module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerOSII
public import Mathlib.Analysis.LocallyConvex.HahnBanach

@[expose] public section

noncomputable section
open Module
open scoped SchwartzMap ContDiff
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace OSWOriginalFlatInput

/-- The original zero-diagonal Schwartz tests, as an actual complex
submodule with its induced locally convex topology. -/
def collisionFlatSubmodule (n : ℕ) : Submodule ℂ (Test n) where
  carrier := {f | CollisionFlat f}
  zero_mem' := by
    intro x _
    refine ⟨rfl,fun r=>?_⟩
    change iteratedFDeriv ℝ r (0 : (Fin n→Euclidean4)→ℂ) x=0
    simp
  add_mem' := by
    intro f g hf hg x hx
    have hF := hf x hx
    have hG := hg x hx
    refine ⟨?_,fun r=>?_⟩
    · change f x+g x=0
      rw [hF.1,hG.1,add_zero]
    · change iteratedFDeriv ℝ r ((f : (Fin n→Euclidean4)→ℂ)+(g : (Fin n→Euclidean4)→ℂ)) x=0
      rw [iteratedFDeriv_add_apply (f.smooth r).contDiffAt (g.smooth r).contDiffAt,hF.2 r,hG.2 r,add_zero]
  smul_mem' := by
    intro a f hf x hx
    have hF := hf x hx
    refine ⟨?_,fun r=>?_⟩
    · change a • f x=0
      rw [hF.1,smul_zero]
    · change iteratedFDeriv ℝ r (a • (f : (Fin n→Euclidean4)→ℂ)) x=0
      rw [iteratedFDeriv_const_smul_apply (f.smooth r).contDiffAt,hF.2 r,smul_zero]

/-- Representing the original scalar data by a full Schwartz family imposes
no extension assumption: Hahn--Banach supplies the ambient representation
from continuous linear functionals on the original flat space. No
conditions on contact terms of the chosen extension are claimed. -/
theorem exists_ambient_scalarFamily
    (F₀ : ∀ n, StrongDual ℂ (collisionFlatSubmodule n)) :
    ∃ F : ScalarFamily, ∀ n (w : Fin n→PUnit) (f : collisionFlatSubmodule n),
      F n w f=F₀ n f := by
  have H (n : ℕ) : ∃ T : StrongDual ℂ (Test n), ∀ f : collisionFlatSubmodule n,T f=F₀ n f := by
    letI : PolynormableSpace ℂ (Test n) :=
      (schwartz_withSeminorms ℂ (Fin n→Euclidean4) ℂ).toPolynormableSpace
    exact StrongDual.exists_extension (collisionFlatSubmodule n) (F₀ n)
  choose T hT using H
  exact ⟨fun n _=>T n,fun n _ f=>hT n f⟩

end OSWOriginalFlatInput
