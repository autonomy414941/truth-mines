module

public import Mathlib.Analysis.Normed.Operator.Banach

/-! # Closed-graph lifting for weak and strong realizations of Cauchy data -/

@[expose] public section
set_option autoImplicit false
open Set
noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational

/-- A bounded map into a Hausdorff target lifts continuously through an injective
Banach-space realization whenever its pointwise lifts exist. The realization need not
have closed range or a continuous inverse on its image. -/
theorem boundedLift {𝕜 X Y T : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [AddCommGroup T] [Module 𝕜 T] [TopologicalSpace T] [T2Space T]
    (A : X →L[𝕜] T) (B : Y →L[𝕜] T) (iB : Function.Injective B)
    (ex : ∀ x, ∃ y, B y = A x) :
    ∃ L : X →L[𝕜] Y, ∀ x, B (L x) = A x := by
  classical
  choose g hg using ex
  let l : X →ₗ[𝕜] Y := {
    toFun := g
    map_add' := fun x y => iB (by rw [hg,map_add,map_add,hg x,hg y])
    map_smul' := fun c x => iB (by rw [hg,map_smul,map_smul,hg x]; rfl) }
  have hl (x : X) : B (l x) = A x := hg x
  have eq : (l.graph : Set (X × Y)) = {z | B z.2 = A z.1} := by
    ext z
    change z.2 = l z.1 ↔ B z.2 = A z.1
    constructor
    · intro h; rw [h,hl]
    · intro h; exact iB (h.trans (hl z.1).symm)
  have hc : IsClosed (l.graph : Set (X × Y)) := by
    rw [eq]; exact isClosed_eq (B.continuous.comp continuous_snd) (A.continuous.comp continuous_fst)
  exact ⟨ContinuousLinearMap.ofIsClosedGraph hc,hl⟩

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
