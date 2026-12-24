module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.CrossPull
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Span

/-!
# Pulling back a full degree-four class to the rational Chern span
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.Core.Geometry.Hodge
open Filter IsManifold
open scoped ContDiff Manifold Topology
open TruthMines.MixedRamification.Graph
variable {T X : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace X] [ChartedSpace T X] [IsManifold 𝓘(ℝ, T) ∞ X] [FiniteDimensional ℝ T]
variable {U A : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [TopologicalSpace A] [ChartedSpace U A] [IsManifold 𝓘(ℝ, U) ∞ A] [FiniteDimensional ℝ U]
variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace B] [ChartedSpace V B] [IsManifold 𝓘(ℝ, V) ∞ B] [FiniteDimensional ℝ V]
variable {H H' : Type} [AddCommGroup H] [Module ℚ H] [AddCommGroup H'] [Module ℚ H']
  {I J S : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S]
variable {W C : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace C] [ChartedSpace W C] [IsManifold 𝓘(ℝ, W) ∞ C] [FiniteDimensional ℝ W]
variable {Y D : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace D] [ChartedSpace Y D] [IsManifold 𝓘(ℝ, Y) ∞ D] [FiniteDimensional ℝ Y]

open Module
attribute [local instance] closedGroup

variable {f : A → C} {g : B → D}
  (hf : ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, W) ∞ f) (hg : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Y) ∞ g)
  {a : H →ₗ[ℚ] DR W C 1} {b : Dual ℚ H →ₗ[ℚ] DR Y D 1}
  {a' : H' →ₗ[ℚ] DR U A 1} {b' : Dual ℚ H' →ₗ[ℚ] DR V B 1}
  {p : H →ₗ[ℚ] H'} {q : H' →ₗ[ℚ] H} {r s : ℚ}


private theorem divide_mem {M : Type} [AddCommGroup M] [Module ℚ M] (L : Submodule ℚ M)
    {x y : M} (hx : x ∈ L) {c : ℚ} (hc : c ≠ 0) (e : x = c • y) : y ∈ L := by
  have hh := L.smul_mem c⁻¹ hx
  rwa [e,inv_smul_smul₀ hc] at hh

variable {I₀ I₁ I₂ I₃ I₄ : Type}
  [Fintype I₀] [Fintype I₁] [Fintype I₂] [Fintype I₃] [Fintype I₄]

set_option maxHeartbeats 490000 in
theorem full_mem {P : Coordinates I₀ X} {Q : Coordinates I₁ A} {R : Coordinates I₂ B}
    {L : Coordinates I₃ C} {O : Coordinates I₄ D}
    (hq : Separates Q) (hr : Separates R) (hl : Separates L) (ho : Separates O)
    (ef : Algebraic Q L (fun a c => f a = c)) (eg : Algebraic R O (fun b d => g b = d))
    (h₁ : r ≠ 0) (h₂ : s ≠ 0)
    (ha : ∀ x, drPull hf 1 (a x) = a' (r • p x))
    (hb : ∀ y, drPull hg 1 (b y) = b' (s • q.dualMap y))
    (e : Basis I ℚ H) (e' : Basis J ℚ H') (β : S → DR T X 2) (u : S → End ℚ H)
    (hz : fullClass e a b β u ∈ chSpan T W Y P L O) :
    fullClass e' a' b' β (fun j => p ∘ₗ u j ∘ₗ q) ∈ chSpan T U V P Q R :=
  divide_mem _ (chSpan_pull hq hr hl ho hf hg ef eg hz) (mul_ne_zero h₁ h₂)
    (onCohom_full hf hg ha hb e e' β u)

end

end TruthMines.ElevenTwist
