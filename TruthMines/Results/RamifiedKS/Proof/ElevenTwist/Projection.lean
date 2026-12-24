module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Product
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Cup

/-!
# Projection maps for the exterior product with a surface

We keep the first factor in the actual de Rham complex. This
also permits relations among the surface classes being used.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.Core.Geometry.Hodge
open Filter IsManifold
open scoped ContDiff Manifold Topology



variable {T X : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace X] [ChartedSpace T X] [IsManifold 𝓘(ℝ, T) ∞ X] [FiniteDimensional ℝ T]
variable {U A : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [TopologicalSpace A] [ChartedSpace U A] [IsManifold 𝓘(ℝ, U) ∞ A] [FiniteDimensional ℝ U]
variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace B] [ChartedSpace V B] [IsManifold 𝓘(ℝ, V) ∞ B] [FiniteDimensional ℝ V]

abbrev Triple (T U V X A B : Type) [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace T X] [IsManifold 𝓘(ℝ, T) ∞ X]
    [TopologicalSpace A] [ChartedSpace U A] [IsManifold 𝓘(ℝ, U) ∞ A]
    [TopologicalSpace B] [ChartedSpace V B] [IsManifold 𝓘(ℝ, V) ∞ B] (k : ℕ) :=
  DR (T × U × V) (X × A × B) k

def fromBase (k : ℕ) : DR T X k →ₗ[ℚ] Triple T U V X A B k :=
  (drPull (smooth_fst (M := X) (N := A × B) (E := T) (F := U × V)) k).restrictScalars ℚ

def fromLeft (k : ℕ) : DR U A k →ₗ[ℚ] Triple T U V X A B k :=
  (drPull ((smooth_fst (M := A) (N := B) (E := U) (F := V)).comp
    (smooth_snd (M := X) (N := A × B) (E := T) (F := U × V))) k).restrictScalars ℚ

def fromRight (k : ℕ) : DR V B k →ₗ[ℚ] Triple T U V X A B k :=
  (drPull ((smooth_snd (M := A) (N := B) (E := U) (F := V)).comp
    (smooth_snd (M := X) (N := A × B) (E := T) (F := U × V))) k).restrictScalars ℚ

variable {W C : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace C] [ChartedSpace W C] [IsManifold 𝓘(ℝ, W) ∞ C] [FiniteDimensional ℝ W]
variable {Y D : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace D] [ChartedSpace Y D] [IsManifold 𝓘(ℝ, Y) ∞ D] [FiniteDimensional ℝ Y]

variable {f : A → C} {g : B → D}
  (hf : ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, W) ∞ f) (hg : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Y) ∞ g)

def onCohom (k : ℕ) : Triple T W Y X C D k →ₗ[ℚ] Triple T U V X A B k :=
  (drPull (smooth_onPair (T := T) (X := X) hf hg) k).restrictScalars ℚ

theorem onCohom_base {k : ℕ} (x : DR T X k) :
    onCohom (T := T) (X := X) hf hg k (fromBase k x) = fromBase k x :=
  drPull_comp (smooth_onPair (T := T) (X := X) hf hg)
    (smooth_fst (E := T) (F := W × Y) (M := X) (N := C × D)) x

theorem onCohom_left {k : ℕ} (x : DR W C k) :
    onCohom (T := T) (X := X) hf hg k (fromLeft k x) = fromLeft k (drPull hf k x) := by
  let i := (smooth_fst (M := A) (N := B) (E := U) (F := V)).comp
    (smooth_snd (M := X) (N := A × B) (E := T) (F := U × V))
  let j := (smooth_fst (M := C) (N := D) (E := W) (F := Y)).comp
    (smooth_snd (M := X) (N := C × D) (E := T) (F := W × Y))
  exact (drPull_comp (smooth_onPair (T := T) (X := X) hf hg) j x).trans
    (drPull_comp i hf x).symm

theorem onCohom_right {k : ℕ} (x : DR Y D k) :
    onCohom (T := T) (X := X) hf hg k (fromRight k x) = fromRight k (drPull hg k x) := by
  let i := (smooth_snd (M := A) (N := B) (E := U) (F := V)).comp
    (smooth_snd (M := X) (N := A × B) (E := T) (F := U × V))
  let j := (smooth_snd (M := C) (N := D) (E := W) (F := Y)).comp
    (smooth_snd (M := X) (N := C × D) (E := T) (F := W × Y))
  exact (drPull_comp (smooth_onPair (T := T) (X := X) hf hg) j x).trans
    (drPull_comp i hg x).symm

theorem onCohom_cup {k l : ℕ} (a : Triple T W Y X C D k) (b : Triple T W Y X C D l) :
    onCohom hf hg (k+l) (cup k l a b) =
      cup k l (onCohom hf hg k a) (onCohom hf hg l b) :=
  pull_cup (smooth_onPair hf hg) a b

end

end TruthMines.ElevenTwist
