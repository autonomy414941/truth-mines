module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ZeroFormsFunctions
import Mathlib.Algebra.Module.Pi
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Native smooth complex sections and direct sums

Sections are the actual Mathlib `ContMDiffSection` types on the underlying
real smooth manifold. Smooth complex-valued functions act pointwise, and
the original bundle direct sum is taken to the module direct sum.
-/

@[expose] public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace TruthMines.Core.AlgebraicGeometry.Hodge

noncomputable section

variable {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,E)]

local notation "I₀" => 𝓘(ℝ,E)
local notation "S" => C^∞⟮I₀, M; 𝓘(ℝ, ℂ), ℂ⟯
local notation "Γₛ" => ContMDiffSection I₀ F ∞ V

theorem contMDiff_complex_smul_nativeSection (g : S) (s : Γₛ) :
    ContMDiff I₀ (ModelWithCorners.prod I₀ 𝓘(ℝ, F)) ∞ (fun y => TotalSpace.mk' F y (g y • s y)) := by
  intro x
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  apply (e.contMDiffAt_section_iff hx).2
  have hs := (e.contMDiffAt_section_iff hx).1 (s.contMDiff x)
  have hmul : ContMDiff 𝓘(ℝ, ℂ × F) 𝓘(ℝ,F) ∞ (fun p : ℂ × F => p.1 • p.2) :=
    (show ContDiff ℝ ∞ (fun p : ℂ × F => p.1 • p.2) from contDiff_smul).contMDiff
  apply ((hmul.contMDiffAt).comp x ((g.contMDiff x).prodMk_space hs)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact (e.linear ℂ hy).2 (g y) (s y)

/-- Pointwise smooth complex scalar multiplication on native real smooth sections. -/
@[instance_reducible] def nativeComplexSectionSMul : SMul S Γₛ :=
  ⟨fun g s => ⟨fun y => g y • s y, contMDiff_complex_smul_nativeSection g s⟩⟩

/-- Native smooth sections of a smooth complex bundle are modules over the
actual ring of smooth complex-valued functions on the base. -/
@[instance_reducible] def nativeComplexSectionModule : Module S Γₛ := by
  letI (x : M) : Module S (V x) := Module.compHom (V x) (ContMDiffMap.evalRingHom x)
  letI := nativeComplexSectionSMul (E := E) (F := F) (V := V)
  exact ContMDiffSection.coe_injective.module S (ContMDiffSection.coeAddHom I₀ F ∞ V) (fun _ _ => rfl)

attribute [local instance] nativeComplexSectionModule

end
end TruthMines.Core.AlgebraicGeometry.Hodge

namespace TruthMines.Core.AlgebraicGeometry.Hodge

noncomputable section

variable {E M F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V W : M → Type*} [TopologicalSpace (TotalSpace F V)] [TopologicalSpace (TotalSpace G W)]
  [∀ x, TopologicalSpace (V x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,E)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ,E)]

local notation "I₀" => 𝓘(ℝ,E)
local notation "Iᵥ" => (ModelWithCorners.prod I₀ 𝓘(ℝ,F))
local notation "I𝓌" => (ModelWithCorners.prod I₀ 𝓘(ℝ,G))
local notation "I⊕" => (ModelWithCorners.prod I₀ 𝓘(ℝ,F × G))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- A section of the native fibrewise product is smooth exactly when both
of its native component sections are smooth. -/
theorem contMDiffAt_nativeProdSection_iff (s : ∀ x, (V ×ᵇ W) x) (x : M) :
    ContMDiffAt I₀ I⊕ ∞ (fun y => TotalSpace.mk' (F × G) y (s y)) x ↔
      ContMDiffAt I₀ Iᵥ ∞ (fun y => TotalSpace.mk' F y (s y).1) x ∧
      ContMDiffAt I₀ I𝓌 ∞ (fun y => TotalSpace.mk' G y (s y).2) x := by
  let e := trivializationAt F V x
  let f := trivializationAt G W x
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  have hf : x ∈ f.baseSet := mem_baseSet_trivializationAt G W x
  have hprod : x ∈ (e.prod f).baseSet := ⟨he,hf⟩
  rw [(e.prod f).contMDiffAt_section_iff hprod, e.contMDiffAt_section_iff he,
    f.contMDiffAt_section_iff hf]
  let z (y : M) : F × G :=
    ((e (TotalSpace.mk' F y (s y).1)).2, (f (TotalSpace.mk' G y (s y).2)).2)
  exact contMDiffAt_prod_module_iff z

/-- Smooth sections carry the actual direct sum of two Mathlib bundles
to the product of the two section modules, at the additive level. -/
def nativeProdSectionsAddEquiv :
    ContMDiffSection I₀ (F × G) ∞ (V ×ᵇ W) ≃+
      (ContMDiffSection I₀ F ∞ V × ContMDiffSection I₀ G ∞ W) where
  toFun u := (⟨fun x => (u x).1, fun x => ((contMDiffAt_nativeProdSection_iff u x).mp
    (u.contMDiff x)).1⟩, ⟨fun x => (u x).2, fun x => ((contMDiffAt_nativeProdSection_iff u x).mp
    (u.contMDiff x)).2⟩)
  invFun u := ⟨fun x => (u.1 x,u.2 x), fun x =>
    (contMDiffAt_nativeProdSection_iff (fun y => (u.1 y,u.2 y)) x).mpr
      ⟨u.1.contMDiff x,u.2.contMDiff x⟩⟩
  left_inv _ := ContMDiffSection.ext (fun _ => rfl)
  right_inv _ := Prod.ext (ContMDiffSection.ext (fun _ => rfl)) (ContMDiffSection.ext (fun _ => rfl))
  map_add' _ _ := Prod.ext (ContMDiffSection.ext (fun _ => rfl)) (ContMDiffSection.ext (fun _ => rfl))

section ComplexProduct

variable [NormedSpace ℂ F] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ G]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℂ (W x)]
  [VectorBundle ℂ F V] [VectorBundle ℂ G W]

attribute [local instance] nativeComplexSectionModule

/-- Smooth sections take the actual Mathlib direct sum to the module
direct sum over the real-smooth complex function ring. -/
def nativeProdSectionsLinearEquiv :
    ContMDiffSection I₀ (F × G) ∞ (V ×ᵇ W) ≃ₗ[C^∞⟮I₀,M;𝓘(ℝ,ℂ),ℂ⟯]
      (ContMDiffSection I₀ F ∞ V × ContMDiffSection I₀ G ∞ W) :=
  { nativeProdSectionsAddEquiv with
    map_smul' := by
      intro _ _
      exact Prod.ext (ContMDiffSection.ext fun _ => rfl) (ContMDiffSection.ext fun _ => rfl) }

end ComplexProduct
end
end TruthMines.Core.AlgebraicGeometry.Hodge
