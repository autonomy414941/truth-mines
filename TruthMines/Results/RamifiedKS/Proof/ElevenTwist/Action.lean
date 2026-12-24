module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Dual
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.OneForm

/-!
# Realizing maps between the marked weight-one modules

The graph is algebraic in every pair of projective presentations.
The de Rham identity holds on the tori, with the integer factor
chosen once for the full rational map.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.Core.Geometry.Hodge
open Filter IsManifold
open scoped ContDiff Manifold Topology
open TruthMines.MixedRamification TruthMines.MixedRamification.KS
open TruthMines.MixedRamification.Graph
open scoped TensorProduct

variable {X Y : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
variable {J : Module.End ℝ (ℝ ⊗[ℚ] X)} {K : Module.End ℝ (ℝ ⊗[ℚ] Y)}
variable (F : Frame X J) (G : Frame Y K)


attribute [local instance] torusChartedSpace torus_isRealManifold

/-- A single homomorphism and denominator for the whole weight-one space. -/
theorem act {f : X →ₗ[ℚ] Y} (hf : Compatible J K f) :
    ∃ (g : G.Torus →+ F.Torus)
      (h : ContMDiff 𝓘(ℝ,Chart G.dim) 𝓘(ℝ,Chart F.dim) ∞ g) (r : ℚ),
      r ≠ 0 ∧ (∀ x, drPull h 1 (oneClass F x) = oneClass G (r • f x)) ∧
      ∀ (P : F.Presentation) (Q : G.Presentation),
        Algebraic Q.coords P.coords (fun a b => g a = b) := by
  obtain ⟨d,g,u,hd,hg,he,e,ha⟩ := F.realized G f hf
  have h : ContMDiff 𝓘(ℝ,Chart G.dim) 𝓘(ℝ,Chart F.dim) ∞ g := real_smooth hg
  exact ⟨g,h,d,Nat.cast_ne_zero.mpr hd,oneClass_map F G f d g h u he e,ha⟩

end

end TruthMines.ElevenTwist
