/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CuspidalCompactMirabolicTests
public import Mathlib.Analysis.Normed.Operator.Mul

/-! # Weighted Schwartz families of actual Archimedean-translated cusp pairs

The Banach-valued Schwartz family in pointwise bounded weighted values
supplies uniform scalar Schwartz estimates for the actual translated
cuspidal pair.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open scoped Classical ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator
open scoped ContDiff FourierTransform SchwartzMap
namespace TruthMines.Core.NumberTheory.Automorphic.Global

section OrbitValues
variable {A E Y₀ V I : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
local notation "L₀" => lp (fun _ : I=>ℂ) ∞

/-- A smooth lift of an orbit into pointwise bounded values gives the
Schwartz family obtained by applying its continuous graph coordinate. -/
private theorem exists_schwartzValues_of_lift
    (ρ : Aˣ→*(E→L[ℂ]E)) (τ : Aˣ→*(Y₀→L[ℂ]Y₀))
    (P : E→L[ℂ]Y₀) (Q : E→L[ℂ]L₀) (D : Y₀→I→ℂ)
    (hP : ∀ a x,P (ρ a x)=τ a (P x))
    (hQ : ∀ x i,Q x i=D (P x) i)
    (f : Y₀) (hf : ∃ x : E,P x=f ∧ SmoothUnitVector ρ x)
    (φ : V→ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    {o : Set V} (ho : IsOpen o) (hφo : tsupport φ⊆o)
    (b : V→Aˣ) (hb : ContDiffOn ℝ ∞ (fun y=>(b y:A)) o) :
    ∃ Z : 𝓢(V,L₀),∀ y i,Z y i=φ y • D (τ (b y) f) i := by
  obtain ⟨x,hx,hxs⟩ := hf
  obtain ⟨w,_,hw⟩ := exists_smoothCompactOrbitFamily ρ x hxs φ hφ hφc ho hφo b hb
  refine ⟨SchwartzMap.postcompCLM Q w,fun y i=>?_⟩
  rw [SchwartzMap.postcompCLM_apply,hw,map_smul]
  change φ y • Q (ρ (b y) x) i=_
  rw [hQ,hP,hx]

end OrbitValues

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "R" => ArchMatrixAlgebra (n+1) K
local notation "NormOneG" => normOneGL (n+1) K
local notation "L" => lp (fun _ : normOneGL (n+1) K=>ℂ) ∞
local notation "H" => multiplicativeQuotientHeight
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle) (S : ClosedSubmodule ℂ (cuspHilbert μ))
local notation "B" => boundedConstituent χ μ S
local notation "W" => weightedCuspGraph μ χ S
variable (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

local instance : NormedAddCommGroup (boundedCusp (n+1) K) :=
  (boundedCusp (n+1) K).normedAddCommGroup
local instance : NormedAddCommGroup B := (boundedConstituent χ μ S).normedAddCommGroup
local instance : NormedSpace ℂ B := (boundedConstituent χ μ S).normedSpace
local instance : CompleteSpace (boundedConstituent χ μ S).toSubmodule :=
  (boundedConstituent χ μ S).isClosed.completeSpace_coe
local instance (k : ℕ) : NormedAddCommGroup (W k) := (W k).normedAddCommGroup
local instance (k : ℕ) : NormedSpace ℂ (W k) := (W k).normedSpace
local instance (k : ℕ) : CompleteSpace (W k).toSubmodule := (W k).isClosed.completeSpace_coe

set_option maxHeartbeats 800000 in
/-- The compactly cut orbit of a single genuinely rapid smooth cusp
representative is Schwartz with values in the bounded family of its
pointwise arithmetic weighted values. -/
private theorem exists_weightedSchwartz_orbit_values
    (k : ℕ) (f : B) (hf : IsArchRapidSmooth μ χ S hS f)
    (φ : V→ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    {o : Set V} (ho : IsOpen o) (hφo : tsupport φ⊆o)
    (b : V→Rˣ) (hb : ContDiffOn ℝ ∞ (fun y=>(b y:R)) o) :
    ∃ Z : 𝓢(V,L),∀ y (g : NormOneG),
      Z y g=φ y • weightedCuspEval μ χ S k (boundedArchAction μ χ S hS (b y) f) g :=
  exists_schwartzValues_of_lift (A:=R) (E:=↥(W k)) (Y₀:=↥B) (I:=NormOneG)
    (weightedArchAction μ χ S hS k) (boundedArchAction μ χ S hS)
    (weightedCuspGraph_projection μ χ S k)
    ((ContinuousLinearMap.snd ℂ B L).comp (W k).toSubmodule.subtypeL)
    (weightedCuspEval μ χ S k)
    (weightedArchAction_intertwines μ χ S hS k)
    (fun x g=>(weightedCuspGraph_coordinates μ χ S k x).2 g)
    f (hf k) φ hφ hφc ho hφo b hb

section ScalarPair
variable {I : Type*}
local notation "L₀" => lp (fun _ : I=>ℂ) ∞

/-- Pointwise conjugation on bounded complex families is real-linear
and bounded. -/
private def boundedFamilyConj : L₀→L[ℝ]L₀ where
  toLinearMap := {
    toFun := star
    map_add' := star_add
    map_smul' := fun r x=>by rw [star_smul]; simp }
  cont := continuous_star

/-- The genuine pointwise Hermitian product of two Schwartz families
of bounded values is again a Banach-valued Schwartz map. -/
private def boundedFamilySchwartzPair (f g : 𝓢(V,L₀)) : 𝓢(V,L₀) :=
  let g' := SchwartzMap.postcompCLM boundedFamilyConj g
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ L₀) g'.hasTemperateGrowth f

@[simp] private theorem boundedFamilySchwartzPair_apply
    (f g : 𝓢(V,L₀)) (x : V) (i : I) :
    boundedFamilySchwartzPair f g x i=f x i*star (g x i) := rfl

private theorem exists_boundedFamilySchwartzPair
    {a b : V→I→ℂ}
    (ha : ∃ F : 𝓢(V,L₀),∀ x i,F x i=a x i)
    (hb : ∃ G : 𝓢(V,L₀),∀ x i,G x i=b x i) :
    ∃ Z : 𝓢(V,L₀),∀ x i,Z x i=a x i*star (b x i) := by
  obtain ⟨F,hF⟩ := ha
  obtain ⟨G,hG⟩ := hb
  exact ⟨boundedFamilySchwartzPair F G,fun x i=>by rw [boundedFamilySchwartzPair_apply,hF,hG]⟩

private theorem boundedFamilySchwartz_eval_seminorm_le
    (Z : 𝓢(V,L₀)) (i : I) (k m : ℕ) :
    SchwartzMap.seminorm ℝ k m (Z.postcompCLM (lp.evalCLM ℂ (fun _ : I=>ℂ) ∞ i))≤
      SchwartzMap.seminorm ℝ k m Z := by
  let T := lp.evalCLM ℂ (fun _ : I=>ℂ) ∞ i
  have hT : ‖T‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z=>by
    change ‖z i‖≤1*‖z‖
    rw [one_mul]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z i
  apply SchwartzMap.seminorm_le_bound ℝ k m _ (apply_nonneg _ _)
  intro x
  change ‖x‖^k*‖iteratedFDeriv ℝ m (fun y=>T (Z y)) x‖≤_
  rw [show iteratedFDeriv ℝ m (fun y=>T (Z y)) x=
      (T.restrictScalars ℝ).compContinuousMultilinearMap (iteratedFDeriv ℝ m Z x) from
    (T.restrictScalars ℝ).iteratedFDeriv_comp_left Z.smooth'.contDiffAt (mod_cast le_top)]
  calc
    _ ≤ ‖x‖^k*(‖T.restrictScalars ℝ‖*‖iteratedFDeriv ℝ m Z x‖) :=
      mul_le_mul_of_nonneg_left ((T.restrictScalars ℝ).norm_compContinuousMultilinearMap_le _) (by positivity)
    _ ≤ ‖x‖^k*‖iteratedFDeriv ℝ m Z x‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using mul_le_mul_of_nonneg_right hT (norm_nonneg (iteratedFDeriv ℝ m Z x))
    _ ≤ _ := SchwartzMap.le_seminorm ℝ k m Z x

/-- All scalar evaluations of one Banach-valued Schwartz function are
bounded in the genuine Schwartz topology. -/
theorem isVonNBounded_boundedFamilySchwartz_eval (Z : 𝓢(V,L₀)) :
    Bornology.IsVonNBounded ℝ
      (Set.range fun i : I=>Z.postcompCLM (lp.evalCLM ℂ (fun _ : I=>ℂ) ∞ i)) := by
  apply ((schwartz_withSeminorms ℝ V ℂ).isVonNBounded_iff_seminorm_bounded).2
  rintro ⟨k,m⟩
  refine ⟨SchwartzMap.seminorm ℝ k m Z+1,by positivity,?_⟩
  rintro _ ⟨i,rfl⟩
  exact (boundedFamilySchwartz_eval_seminorm_le Z i k m).trans_lt (lt_add_one _)

end ScalarPair

variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)

set_option maxHeartbeats 500000 in
/-- The Hermitian product of the two actual translated cusp vectors,
cut by the same compact smooth row test, is Schwartz in their
pointwise bounded weighted values. -/
theorem exists_weightedSchwartz_orbit_pair
    (k : ℕ)
    (f₁ : boundedConstituent χ₁ μ S₁) (f₂ : boundedConstituent χ₂ μ S₂)
    (hf₁ : IsArchRapidSmooth μ χ₁ S₁ hS₁ f₁)
    (hf₂ : IsArchRapidSmooth μ χ₂ S₂ hS₂ f₂)
    (φ : V→ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    {o : Set V} (ho : IsOpen o) (hφo : tsupport φ⊆o)
    (b : V→Rˣ) (hb : ContDiffOn ℝ ∞ (fun y=>(b y:R)) o) :
    ∃ Z : 𝓢(V,L),∀ y (g : NormOneG),
      Z y g=(φ y • weightedCuspEval μ χ₁ S₁ k
        (boundedArchAction μ χ₁ S₁ hS₁ (b y) f₁) g) *
        star (φ y • weightedCuspEval μ χ₂ S₂ k
          (boundedArchAction μ χ₂ S₂ hS₂ (b y) f₂) g) := by
  apply exists_boundedFamilySchwartzPair
  · exact exists_weightedSchwartz_orbit_values μ χ₁ S₁ hS₁ k f₁ hf₁
      φ hφ hφc ho hφo b hb
  · exact exists_weightedSchwartz_orbit_values μ χ₂ S₂ hS₂ k f₂ hf₂
      φ hφ hφc ho hφo b hb

end TruthMines.Core.NumberTheory.Automorphic.Global
end
