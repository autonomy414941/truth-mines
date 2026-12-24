module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.DeRham
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Smooth maps acting on the two torus factors
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.Core.Geometry.Hodge
open Filter IsManifold
open scoped ContDiff Manifold Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  {f : M → N}


scoped instance productCharts {E M F N : Type*} [TopologicalSpace E] [TopologicalSpace M]
    [TopologicalSpace F] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace F N] :
    ChartedSpace (E × F) (M × N) :=
  prodChartedSpace E M F N

/-- Use the model on the product normed space in the de Rham complex. -/
scoped instance productManifold : IsManifold 𝓘(ℝ, E × F) ∞ (M × N) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod M N

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] in
theorem smooth_fst : ContMDiff 𝓘(ℝ, E × F) 𝓘(ℝ, E) ∞ (@Prod.fst M N) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] in
theorem smooth_snd : ContMDiff 𝓘(ℝ, E × F) 𝓘(ℝ, F) ∞ (@Prod.snd M N) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

variable {G P : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace P] [ChartedSpace G P] [IsManifold 𝓘(ℝ, G) ∞ P] {g : M → P}

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] [IsManifold 𝓘(ℝ, G) ∞ P] in
theorem smooth_pair (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ g) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F × G) ∞ (fun x => (f x, g x)) := by
  rw [modelWithCornersSelf_prod]
  exact hf.prodMk hg

section Triple

variable {T X : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace X] [ChartedSpace T X]
variable {U A : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [TopologicalSpace A] [ChartedSpace U A]
variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace B] [ChartedSpace V B]
variable {W C : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace C] [ChartedSpace W C]
variable {Y D : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace D] [ChartedSpace Y D]

def onPair (f : A → C) (g : B → D) (p : X × A × B) : X × C × D :=
  (p.1, f p.2.1, g p.2.2)

theorem smooth_onPair {f : A → C} {g : B → D}
    (hf : ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, W) ∞ f) (hg : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Y) ∞ g) :
    ContMDiff 𝓘(ℝ, T × U × V) 𝓘(ℝ, T × W × Y) ∞ (onPair (X := X) f g) := by
  have h₁ : ContMDiff 𝓘(ℝ, T × U × V) 𝓘(ℝ, U × V) ∞ (@Prod.snd X (A × B)) :=
    smooth_snd (E := T) (F := U × V)
  have h₂ : ContMDiff 𝓘(ℝ, U × V) 𝓘(ℝ, U) ∞ (@Prod.fst A B) := smooth_fst
  have h₃ : ContMDiff 𝓘(ℝ, U × V) 𝓘(ℝ, V) ∞ (@Prod.snd A B) := smooth_snd
  exact smooth_pair (smooth_fst (E := T) (F := U × V))
    (smooth_pair (hf.comp (h₂.comp h₁)) (hg.comp (h₃.comp h₁)))

end Triple

end

end TruthMines.ElevenTwist
