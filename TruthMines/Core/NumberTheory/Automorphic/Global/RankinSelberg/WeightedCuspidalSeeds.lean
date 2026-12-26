/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.WeightedCuspidalContinuity
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.BoundedWhittakerFactors
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.FiniteOrbitSmoothing

/-! # Rapid generic seeds in the actual weighted cusp realizations -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open scoped Classical ENNReal BoundedContinuousFunction
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL (n+1) K
local notation "G₁" => normOneGL (n+1) K
local notation "H" => multiplicativeQuotientHeight
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle) (S : ClosedSubmodule ℂ (cuspHilbert μ))
local notation "B" => boundedConstituent χ μ S
variable (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S)
local notation "ρ" => boundedConstituentAction χ μ (Nat.succ_pos n) S hS

/-- Pointwise all-power bounds on the literal weighted evaluations. -/
def IsRapidBoundedCusp (f : B) : Prop :=
  ∀ k : ℕ,∃ C≥0,∀ g : G₁,‖weightedCuspEval μ χ S k f g‖≤C

theorem isRapidBoundedCusp_translate {f : B}
    (hf : IsRapidBoundedCusp μ χ S f) (a : G) :
    IsRapidBoundedCusp μ χ S (ρ a f) := by
  intro k
  obtain ⟨C,hC,hbound⟩ := hf k
  have ha := zero_le_one.trans (one_le_weightedTranslateBound k a)
  exact ⟨weightedTranslateBound k a*C,mul_nonneg ha hC,fun g=>
    (norm_weightedCuspEval_translate_le μ χ S hS k a f g).trans
      (mul_le_mul_of_nonneg_left (hbound _) ha)⟩

theorem isRapidBoundedCusp_smul {f : B}
    (hf : IsRapidBoundedCusp μ χ S f) (a : ℂ) :
    IsRapidBoundedCusp μ χ S (a•f) := by
  intro k
  obtain ⟨C,hC,hbound⟩ := hf k
  refine ⟨‖a‖*C,mul_nonneg (norm_nonneg _) hC,fun g=>?_⟩
  have he : weightedCuspEval μ χ S k (a•f) g=a•weightedCuspEval μ χ S k f g := by
    change ((H g.val)^k:ℝ) • (a • f.val.val g.val) =
      a • ((H g.val)^k:ℝ) • f.val.val g.val
    exact smul_comm _ _ _
  rw [he,norm_smul]
  exact mul_le_mul_of_nonneg_left (hbound g) (norm_nonneg _)

/-- Actual all-power rapid vectors form an ordinary linear invariant
subspace; no false closedness in the unweighted norm is asserted. -/
def rapidBoundedCuspSubmodule : Submodule ℂ B where
  carrier := {f|IsRapidBoundedCusp μ χ S f}
  zero_mem' := fun k=>⟨0,le_rfl,fun g=>by simp [weightedCuspEval]⟩
  add_mem' := by
    rintro u v hu hv k
    obtain ⟨C,hC,hCu⟩ := hu k
    obtain ⟨D,hD,hDv⟩ := hv k
    refine ⟨C+D,add_nonneg hC hD,fun g=>?_⟩
    have he : weightedCuspEval μ χ S k (u+v) g =
        weightedCuspEval μ χ S k u g+weightedCuspEval μ χ S k v g := by
      change ((H g.val)^k:ℝ) • (u.val.val g.val+v.val.val g.val)=_
      exact smul_add _ _ _
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (hCu g) (hDv g))
  smul_mem' a _ h := isRapidBoundedCusp_smul μ χ S h a

theorem isRapidBoundedCusp_of_weightedLifts (f : B)
    (hf : ∀ k,∃ x : weightedCuspGraph μ χ S k,
      weightedCuspGraph_projection μ χ S k x=f) : IsRapidBoundedCusp μ χ S f := by
  intro k
  obtain ⟨x,hx⟩ := hf k
  change x.val.1=f at hx
  exact ⟨‖x.val.2‖,norm_nonneg _,fun g=>by
    rw [←hx,←(weightedCuspGraph_coordinates μ χ S k x).2]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero x.val.2 g⟩

/-- Compact subgroup averages preserve every rapid bound via the
genuine weighted graph projection. -/
theorem isRapidBoundedCusp_compactAverage
    {J : Type*} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    [T2Space J] [TotallyDisconnectedSpace J]
    (e : J→*G) (he : Continuous e) (L : Subgroup J) (hc : IsCompact (L:Set J))
    {f : B} (hf : IsRapidBoundedCusp μ χ S f) :
    IsRapidBoundedCusp μ χ S (compactSubgroupOrbitAverage ((ρ).comp e) L hc f) := by
  apply isRapidBoundedCusp_of_weightedLifts μ χ S
  intro k
  letI : NormedAddCommGroup (boundedCusp (n+1) K) := (boundedCusp (n+1) K).normedAddCommGroup
  letI : NormedAddCommGroup B := (boundedConstituent χ μ S).normedAddCommGroup
  letI : NormedSpace ℂ B := (boundedConstituent χ μ S).normedSpace
  letI : CompleteSpace (boundedConstituent χ μ S).toSubmodule :=
    (boundedConstituent χ μ S).isClosed.completeSpace_coe
  letI : NormedAddCommGroup (weightedCuspGraph μ χ S k) :=
    (weightedCuspGraph μ χ S k).normedAddCommGroup
  letI : NormedSpace ℂ (weightedCuspGraph μ χ S k) := (weightedCuspGraph μ χ S k).normedSpace
  letI : CompleteSpace (weightedCuspGraph μ χ S k).toSubmodule :=
    (weightedCuspGraph μ χ S k).isClosed.completeSpace_coe
  let σ := (weightedCuspAction μ χ S hS k).comp e
  let x := weightedCuspGraph_of_rapid μ χ S k f hf
  refine ⟨compactSubgroupOrbitAverage σ L hc x,?_⟩
  exact (compactSubgroupOrbitAverage_intertwines σ ((ρ).comp e)
    (weightedCuspGraph_projection μ χ S k)
    (fun a z=>weightedCuspAction_intertwines μ χ S hS k (e a) z)
    (fun z=>(weightedCuspAction_strongContinuous μ χ S hS k z).comp he) L hc x)

/-- The rapid condition is not an extra assumption on the constituent:
the genuine compact-test convolution furnished by its Petersson
realization has the required pointwise bounds. -/
theorem isRapidBoundedCusp_of_convolution (f : B)
    (T : RestrictedGLTest (n+1) K) (φ : boundedCusp (n+1) K)
    (hf : f.val=boundedCuspConvolution μ T φ) :
    IsRapidBoundedCusp μ χ S f := by
  intro k
  let F := boundedCuspToSquareCusp μ φ
  obtain ⟨C,hC,hbound⟩ := quotientConvolution_rapid μ (Nat.succ_pos n) T (2*k)
  let A := multiplicativeHeightScale n K
  have hA : 0≤A := zero_le_one.trans (one_le_multiplicativeHeightScale n (K:=K))
  refine ⟨A^k*(C*‖cuspToL2 μ F‖),by positivity,fun g=>?_⟩
  have hq := quotientConvolution_cuspToL2 μ T F g
  change _=cuspConvolution μ T φ.val g.val at hq
  rw [norm_weightedCuspEval,hf,boundedCuspConvolution_apply,←hq]
  calc
    _ ≤ (A*quotientGLHeight g.val^2)^k*
        ‖quotientConvolution μ T (cuspToL2 μ F)
          (TruthMines.Core.MeasureTheory.InverseCoset.inverseCoset
            (rationalNormOneGL (n+1) K).range g)‖ := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (zero_le_one.trans (one_le_multiplicativeQuotientHeight _))
        (multiplicativeQuotientHeight_le_old g.val) _) (norm_nonneg _)
    _ = A^k*(‖quotientConvolution μ T (cuspToL2 μ F)
          (TruthMines.Core.MeasureTheory.InverseCoset.inverseCoset
            (rationalNormOneGL (n+1) K).range g)‖*quotientGLHeight g.val^(2*k)) := by
      rw [mul_pow,←pow_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hbound _ (Submodule.le_topologicalClosure _ ⟨F,rfl⟩) g)
      (pow_nonneg hA _)

/-- Every nonzero genuine cuspidal constituent has a rapid global
Whittaker-generic seed fixed at almost all finite places. -/
theorem exists_rapidBoundedConstituent_seed
    (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (hS₀ : S≠⊥) :
    ∃ f : B,IsRapidBoundedCusp μ χ S f ∧
      (∀ᶠ v : FinPlace K in cofinite,∀ k : finitePlaceIntegralSubgroup (n+1) v,
        ρ (placeGLEmbed (n+1) (.fin v) k.val) f=f) ∧
      ∃ g,globalWhittakerCoeff f.val.val g≠0 := by
  obtain ⟨f,T,φ,he,hfixed,hnon⟩ := exists_boundedConstituent_cofiniteFixed_seed_with_convolution
    μ (Nat.succ_pos n) χ hχ S hS hS₀
  exact ⟨f,isRapidBoundedCusp_of_convolution μ χ S f T φ he,hfixed,hnon⟩

open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

set_option maxHeartbeats 800000 in
/-- The generic normalized Eulerian vectors can be chosen rapid at
all powers while retaining their intrinsic spherical factors. -/
theorem exists_rapidBoundedConstituent_normalizedFactors
    (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (hmin : ∀ R : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) R → R≤S → R≠⊥ → R=S)
    (hS₀ : S≠⊥) :
    ∃ (good : Set (FinPlace K)),good∈cofinite ∧
      ∃ (α : (v : good)→Fin (n+1)→ℂˣ)
        (U : (v : good)→FinitePlaceGL (n+1) v.val→ℂ),
        (∀ v : good,
          IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S)
            (cuspidalSummandAction μ χ S hS) v.val (SatakeParameter.ofInducingValues (α v)) ∧
          IsConductorZero v.val (StandardCharacter.standardGenericCharacter (n:=n+1) v.val) ∧
          U v 1=1 ∧ IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (U v) ∧
          HasMinusculeEigenvalues v.val (α v) (U v)) ∧
        ∃ f : B,IsRapidBoundedCusp μ χ S f ∧
          f∈whittakerFactorClosed μ χ S good U ∧ boundedWhittakerAt μ χ S 1 f=1 := by
  obtain ⟨f,hf,hfix,hnon⟩ := exists_rapidBoundedConstituent_seed μ χ S hS hχ hS₀
  obtain ⟨good,hgood,α,U,hU,y,hy,hy₁,c,a,rfl⟩ :=
    exists_boundedConstituent_normalizedFactors_of_seed μ χ S hS hχ hmin hS₀ f hfix hnon
  exact ⟨good,hgood,α,U,hU,_,isRapidBoundedCusp_smul μ χ S
    (isRapidBoundedCusp_translate μ χ S hS hf a) c,hy,hy₁⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
end
