/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.ArchimedeanProductAction
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.WeightedCuspidalSeeds
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ArchimedeanMirabolicSynthesis
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ArchimedeanOrbitSmoothing
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.SmoothOrbitNaturality

/-! # Smooth rapid vectors stable under actual compact row synthesis

The same underlying cuspidal vector is lifted to every weighted Banach
graph. Compact smoothing and column Fourier synthesis respect those
projections. Thus all height powers and joint Archimedean smoothness
are retained, not merely one chosen finite set of moments.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open scoped Classical ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator
open scoped ContDiff FourierTransform SchwartzMap
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL (n+1) K
local notation "R" => ArchMatrixAlgebra (n+1) K
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle) (S : ClosedSubmodule ℂ (cuspHilbert μ))
local notation "B" => boundedConstituent χ μ S
variable (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S)
local notation "ρ" => boundedConstituentAction χ μ (Nat.succ_pos n) S hS
local notation "W" => weightedCuspGraph μ χ S
local notation "P" => weightedCuspGraph_projection μ χ S

def boundedArchAction : Rˣ→*(B→L[ℂ]B) := (ρ).comp archUnitEmbed

def weightedArchAction (k : ℕ) : Rˣ→*(W k→L[ℂ]W k) :=
  (weightedCuspAction μ χ S hS k).comp archUnitEmbed

local notation "τ" => boundedArchAction μ χ S hS
local notation "σ" => weightedArchAction μ χ S hS

theorem boundedArchAction_continuous (x : B) : Continuous fun a=>τ a x :=
  (boundedConstituentAction_strongContinuous χ μ (Nat.succ_pos n) S hS x).comp
    continuous_archUnitEmbed

theorem weightedArchAction_continuous (k : ℕ) (x : W k) : Continuous fun a=>σ k a x :=
  (weightedCuspAction_strongContinuous μ χ S hS k x).comp continuous_archUnitEmbed

theorem norm_boundedArchAction (a : Rˣ) (x : B) : ‖τ a x‖=‖x‖ :=
  norm_boundedConstituentAction χ μ (Nat.succ_pos n) S hS _ x

@[simp] theorem weightedArchAction_intertwines (k : ℕ) (a : Rˣ) (x : W k) :
    P k (σ k a x)=τ a (P k x) :=
  weightedCuspAction_intertwines μ χ S hS k _ x

local instance : NormedAddCommGroup (boundedCusp (n+1) K) :=
  (boundedCusp (n+1) K).normedAddCommGroup
local instance : NormedAddCommGroup B := (boundedConstituent χ μ S).normedAddCommGroup
local instance : NormedSpace ℂ B := (boundedConstituent χ μ S).normedSpace
local instance : CompleteSpace (boundedConstituent χ μ S).toSubmodule :=
  (boundedConstituent χ μ S).isClosed.completeSpace_coe
local instance (k : ℕ) : NormedAddCommGroup (W k) := (W k).normedAddCommGroup
local instance (k : ℕ) : NormedSpace ℂ (W k) := (W k).normedSpace
local instance (k : ℕ) : CompleteSpace (W k).toSubmodule := (W k).isClosed.completeSpace_coe

/-- A single actual cusp vector smooth jointly at all infinite places
in every graph norm. -/
def IsArchRapidSmooth (f : B) : Prop :=
  ∀ k,∃ x : W k,P k x=f ∧ SmoothUnitVector (σ k) x

theorem IsArchRapidSmooth.rapid {f : B} (hf : IsArchRapidSmooth μ χ S hS f) :
    IsRapidBoundedCusp μ χ S f := by
  intro k
  obtain ⟨x,hx,_⟩ := hf k
  refine ⟨‖x.val.2‖,norm_nonneg _,fun g=>?_⟩
  change x.val.1=f at hx
  rw [←hx,←(weightedCuspGraph_coordinates μ χ S k x).2]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero x.val.2 g

set_option maxHeartbeats 500000 in
theorem IsArchRapidSmooth.smul {f : B} (hf : IsArchRapidSmooth μ χ S hS f) (a : ℂ) :
    IsArchRapidSmooth μ χ S hS (a•f) := by
  intro k
  obtain ⟨x,hx,hs⟩ := hf k
  exact ⟨a•x,by rw [map_smul,hx],smoothUnitVector_smul (σ k) x hs a⟩

set_option maxHeartbeats 500000 in
/-- Project the smooth weighted orbit to the identical unweighted
representative. -/
theorem IsArchRapidSmooth.smooth {f : B} (hf : IsArchRapidSmooth μ χ S hS f) :
    SmoothUnitVector τ f := by
  obtain ⟨x,hx,hs⟩ := hf 0
  rw [←hx]
  exact smoothUnitVector_intertwines (σ 0) τ (P 0)
    (weightedArchAction_intertwines μ χ S hS 0) x hs

set_option maxHeartbeats 500000 in
/-- One compact convolution in the full Archimedean product gives
joint smoothness in all graph norms, while preserving every
closed orbit condition. -/
theorem exists_rapidArchSmooth_near (f : B) (hf : IsRapidBoundedCusp μ χ S f)
    {ε : ℝ} (hε : 0<ε) :
    ∃ y : B,IsArchRapidSmooth μ χ S hS y ∧ ‖y-f‖<ε ∧
      ∀ C : ClosedSubmodule ℂ B,(∀ a : Rˣ,τ a f∈C)→y∈C :=
  exists_simultaneousSmoothUnitLifts_near (A:=R) (Y:=B) (Z:=fun k=>↥(W k))
    τ σ P (weightedArchAction_intertwines μ χ S hS)
    (weightedArchAction_continuous μ χ S hS)
    (boundedArchAction_continuous μ χ S hS) f
    (fun k=>⟨weightedCuspGraph_of_rapid μ χ S k f hf,
      weightedCuspGraph_projection_of_rapid μ χ S k f hf⟩) hε

set_option maxHeartbeats 600000 in
/-- The full-weight smoothness property is preserved by the very same
column Fourier synthesis used by the genuine Whittaker realization. -/
theorem isArchRapidSmooth_rowSynthesisStable
    (M U : Rˣ→Prop) (hU : ∀ a,U a→determinantModulus (n+1) K (archUnitEmbed a)=1) :
    RowSynthesisStable τ (IsArchRapidSmooth μ χ S hS) M U := by
  let D (k : ℕ) (a : Rˣ) := weightedTranslateBound k (archUnitEmbed a)
  refine simultaneousSmoothUnitLifts_rowSynthesisStable (A:=R) (Y:=B) (Z:=fun k=>↥(W k))
    τ σ P (weightedArchAction_intertwines μ χ S hS)
    (weightedArchAction_continuous μ χ S hS) M U D
    (fun k=>(continuous_weightedTranslateBound k).comp continuous_archUnitEmbed)
    (fun k a=>zero_le_one.trans (one_le_weightedTranslateBound k _))
    ?_ (fun k a z=>norm_weightedCuspAction_le μ χ S hS k _ z) ?_
  · intro k a b
    change weightedTranslateBound k (archUnitEmbed (a*b))≤_
    rw [map_mul]
    exact weightedTranslateBound_mul _ _ _
  · intro k ι inst col hcol C hC hval hinv
    exact weightedTranslateBound_archProduct_column (K:=K) k col
      (fun u=>hU _ (hcol u)) C hC hval hinv



end TruthMines.Core.NumberTheory.Automorphic.Global
end
