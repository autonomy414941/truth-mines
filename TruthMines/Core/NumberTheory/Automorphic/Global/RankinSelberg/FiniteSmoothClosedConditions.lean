/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.BoundedWhittakerFactors

/-! # Keep the actual finite-place stabilizer during other-place smoothing -/

@[expose] public noncomputable section
set_option autoImplicit false
open NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open scoped Classical ENNReal BoundedContinuousFunction
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL (n+1) K
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle) (S : ClosedSubmodule ℂ (cuspHilbert μ))
local notation "B" => boundedConstituent χ μ S
variable (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S)
local notation "ρ" => boundedConstituentAction χ μ (Nat.succ_pos n) S hS

/-- Smoothness for the actual local subgroup action at a finite place. -/
def IsFinitePlaceSmoothBoundedCusp (v : FinPlace K) (f : B) : Prop :=
  ∀ᶠ a : FinitePlaceGL (n+1) v in 𝓝 1,ρ (placeGLEmbed (n+1) (.fin v) a) f=f

/-- The fixed-vector subspace of a specified collection of local
translations, expressed as an intersection of actual closed kernels. -/
def finitePlaceFixedClosed (v : FinPlace K) (O : Set (FinitePlaceGL (n+1) v)) :
    ClosedSubmodule ℂ B :=
  ⨅ a : O,ClosedSubmodule.comap (ρ (placeGLEmbed (n+1) (.fin v) a.val)-1) ⊥

theorem mem_finitePlaceFixedClosed_iff (v : FinPlace K)
    (O : Set (FinitePlaceGL (n+1) v)) (f : B) :
    f∈finitePlaceFixedClosed μ χ S hS v O ↔
      ∀ a∈O,ρ (placeGLEmbed (n+1) (.fin v) a) f=f := by
  simp only [finitePlaceFixedClosed,ClosedSubmodule.mem_iInf,ClosedSubmodule.mem_comap,
    ClosedSubmodule.mem_bot,_root_.sub_apply,ContinuousLinearMap.one_apply,sub_eq_zero]
  exact Subtype.forall

set_option maxHeartbeats 500000 in
/-- Translations trivial in this local factor preserve the actual
finite-place stabilizer, not just a spherical Whittaker label. -/
theorem finitePlaceFixedClosed_translate (v : FinPlace K)
    (O : Set (FinitePlaceGL (n+1) v)) (g : G)
    (hg : adelicGLEval (n+1) (.fin v) g=1) (f : B)
    (hf : f∈finitePlaceFixedClosed μ χ S hS v O) :
    ρ g f∈finitePlaceFixedClosed μ χ S hS v O := by
  apply (mem_finitePlaceFixedClosed_iff μ χ S hS v O _).mpr
  intro a ha
  have hfₐ := (mem_finitePlaceFixedClosed_iff μ χ S hS v O _).mp hf a ha
  let k := placeGLEmbed (n+1) (.fin v) a
  change ρ k (ρ g f)=ρ g f
  calc
    _ = ρ (k*g) f := congrArg (fun L=>L f) ((ρ).map_mul k g).symm
    _ = ρ (g*k) f := congrArg (fun b : G=>ρ b f) (placeGLEmbed_commutes_of_eval_one (.fin v) g hg a).eq
    _ = ρ g (ρ k f) := congrArg (fun L=>L f) ((ρ).map_mul g k)
    _ = _ := congrArg (ρ g) hfₐ

end TruthMines.Core.NumberTheory.Automorphic.Global
end
