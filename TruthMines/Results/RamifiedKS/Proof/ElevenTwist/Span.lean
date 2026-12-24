module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Character
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Incidence
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Product

/-!
# Rational classes from polynomial families of subspaces

The membership test concerns the actual rational linear span of
degree-four characters in the de Rham quotient on the full product.
For a smooth idempotent P its incidence set in the trivial bundle
is cut out fibrewise by Pv = v. Algebraicity is a condition on this
set in homogeneous coordinates and is independent of the complement.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.Core.Geometry.Hodge
open Filter IsManifold
open scoped ContDiff Manifold Topology
open TruthMines.MixedRamification.Graph



open SmoothFormMatrix
open scoped Matrix

section Evaluation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  {f : M → N}

variable [FiniteDimensional ℝ E]

theorem eval_pull_zero (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (p : SmoothForm F N 0) (x : M) :
    evalDegreeZero x (pull hf 0 p) = evalDegreeZero (f x) p := by
  rw [evalDegreeZero_apply,evalDegreeZero_apply]
  change p.field (f x) _ = p.field (f x) _
  exact congrArg (p.field (f x)) (Subsingleton.elim _ _)

end Evaluation

variable {T X : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace X] [ChartedSpace T X] [IsManifold 𝓘(ℝ, T) ∞ X] [FiniteDimensional ℝ T]
variable {U A : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [TopologicalSpace A] [ChartedSpace U A] [IsManifold 𝓘(ℝ, U) ∞ A] [FiniteDimensional ℝ U]
variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace B] [ChartedSpace V B] [IsManifold 𝓘(ℝ, V) ∞ B] [FiniteDimensional ℝ V]

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-- The subspace cut out by the fixed-vector equation at every point. -/
def fixedFamily {n : ℕ}
    (p : Matrix (Fin n) (Fin n) (SmoothForm (T × U × V) (X × A × B) 0))
    (x : X) (a : A) (b : B) (v : Points (Fin n)) : Prop :=
  p.map (evalDegreeZero (x,a,b)) *ᵥ v = v

/-- Rational span of the normalized second Chern characters of the
projectors whose images are algebraic incidence loci. -/
def chSpan (T U V : Type) [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ T] [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    {X A B : Type} [TopologicalSpace X] [ChartedSpace T X] [IsManifold 𝓘(ℝ, T) ∞ X]
    [TopologicalSpace A] [ChartedSpace U A] [IsManifold 𝓘(ℝ, U) ∞ A]
    [TopologicalSpace B] [ChartedSpace V B] [IsManifold 𝓘(ℝ, V) ∞ B]
    (P : Coordinates I X) (Q : Coordinates J A) (R : Coordinates K B) :
    Submodule ℚ (DR (T × U × V) (X × A × B) 4) :=
  Submodule.span ℚ {z | ∃ (n : ℕ)
    (p : Matrix (Fin n) (Fin n) (SmoothForm (T × U × V) (X × A × B) 0)) (hp : wedge p p = p),
    Incidence P Q R (fixedFamily p) ∧ z = projectorChernClass p hp 2}

variable {W C : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace C] [ChartedSpace W C] [IsManifold 𝓘(ℝ, W) ∞ C] [FiniteDimensional ℝ W]
variable {Y D : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace D] [ChartedSpace Y D] [IsManifold 𝓘(ℝ, Y) ∞ D] [FiniteDimensional ℝ Y]

variable {L O : Type} [Fintype L] [Fintype O]

/-- Direct pullback on X times both abelian factors. Both maps on
the last factors are allowed to change simultaneously. -/
theorem chSpan_pull {P : Coordinates I X} {Q : Coordinates J A} {R : Coordinates K B}
    {S : Coordinates L C} {H : Coordinates O D} {f : A → C} {g : B → D}
    (hq : Separates Q) (hr : Separates R) (hs : Separates S) (hh : Separates H)
    (hf : ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, W) ∞ f) (hg : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Y) ∞ g)
    (ef : Algebraic Q S (fun a c => f a = c)) (eg : Algebraic R H (fun b d => g b = d))
    {z : DR (T × W × Y) (X × C × D) 4} (hz : z ∈ chSpan T W Y P S H) :
    drPull (smooth_onPair (T := T) (X := X) hf hg) 4 z ∈ chSpan T U V P Q R := by
  let h := smooth_onPair (T := T) (X := X) hf hg
  let l := (drPull h 4).restrictScalars ℚ
  suffices h₁ : chSpan T W Y P S H ≤ (chSpan T U V P Q R).comap l from h₁ hz
  apply Submodule.span_le.mpr
  rintro z ⟨n,p,hp,hi,rfl⟩
  change drPull h 4 (projectorChernClass p hp 2) ∈ chSpan T U V P Q R
  rw [pull_ch₂]
  apply Submodule.subset_span
  refine ⟨n,p.map (pull h 0),pull_projector h hp,?_,rfl⟩
  have he : fixedFamily (p.map (pull h 0)) =
      fun x a b v => fixedFamily p x (f a) (g b) v := by
    funext x a b v
    have ht : (p.map (pull h 0)).map (evalDegreeZero (x,a,b)) =
        p.map (evalDegreeZero (x,f a,g b)) := by
      ext1 i j
      exact eval_pull_zero h (p i j) (x,a,b)
    simp only [fixedFamily,ht]
  rw [he]
  exact hi.both hq hr hs hh ef eg

end

end TruthMines.ElevenTwist
