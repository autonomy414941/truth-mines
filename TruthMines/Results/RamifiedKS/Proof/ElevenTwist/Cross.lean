module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Projection
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Contraction

/-!
# Endomorphisms as classes on the product

The two degree-one factors come first from H and then from its
dual with Tate twist. Apply the cup product on the product space
itself. The surface component is kept on the left.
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
variable {H H' : Type} [AddCommGroup H] [Module ℚ H] [AddCommGroup H'] [Module ℚ H']
  {I J S : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]


open Module

def composePair {A B C D E : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    [AddCommGroup D] [Module ℚ D] [AddCommGroup E] [Module ℚ E]
    (u : C →ₗ[ℚ] D →ₗ[ℚ] E) (a : A →ₗ[ℚ] C) (b : B →ₗ[ℚ] D) :
    A →ₗ[ℚ] B →ₗ[ℚ] E :=
  u.compl₁₂ a b

/-- Exterior product of a pair of degree-one classes. -/
def pairCup : DR U A 1 →ₗ[ℚ] DR V B 1 →ₗ[ℚ] Triple T U V X A B 2 :=
  composePair (A := DR U A 1) (B := DR V B 1) (C := Triple T U V X A B 1)
    (D := Triple T U V X A B 1) (E := Triple T U V X A B 2)
    (cup (E := T × U × V) (M := X × A × B) 1 1)
    (fromLeft (T := T) (U := U) (V := V) (X := X) (A := A) (B := B) 1)
    (fromRight (T := T) (U := U) (V := V) (X := X) (A := A) (B := B) 1)

def cross (a : H →ₗ[ℚ] DR U A 1) (b : Dual ℚ H →ₗ[ℚ] DR V B 1) :
    H →ₗ[ℚ] Dual ℚ H →ₗ[ℚ] Triple T U V X A B 2 :=
  composePair (pairCup (T := T) (X := X)) a b

/-- A degree-two surface class paired with an endomorphism of H. -/
def component (e : Basis I ℚ H) (a : H →ₗ[ℚ] DR U A 1) (b : Dual ℚ H →ₗ[ℚ] DR V B 1)
    (β : DR T X 2) : End ℚ H →ₗ[ℚ] Triple T U V X A B 4 :=
  (cup (E := T × U × V) (M := X × A × B) 2 2 (fromBase 2 β)) ∘ₗ
    contract e (cross a b)

def fullClass (e : Basis I ℚ H) (a : H →ₗ[ℚ] DR U A 1) (b : Dual ℚ H →ₗ[ℚ] DR V B 1)
    (β : S → DR T X 2) (u : S → End ℚ H) : Triple T U V X A B 4 :=
  ∑ j, component e a b (β j) (u j)

theorem fullClass_add (e : Basis I ℚ H) (a : H →ₗ[ℚ] DR U A 1)
    (b : Dual ℚ H →ₗ[ℚ] DR V B 1) (β : S → DR T X 2) (u v : S → End ℚ H) :
    fullClass e a b β (fun j => u j + v j) = fullClass e a b β u + fullClass e a b β v := by
  simp only [fullClass,map_add,Finset.sum_add_distrib]

theorem fullClass_basis (e : Basis I ℚ H) (e' : Basis J ℚ H)
    (a : H →ₗ[ℚ] DR U A 1) (b : Dual ℚ H →ₗ[ℚ] DR V B 1)
    (β : S → DR T X 2) (u : S → End ℚ H) :
    fullClass e a b β u = fullClass e' a b β u := by
  simp only [fullClass,component,LinearMap.comp_apply,contract_basis e e']

end

end TruthMines.ElevenTwist
