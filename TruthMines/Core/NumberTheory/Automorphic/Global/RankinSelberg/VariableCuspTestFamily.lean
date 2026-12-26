/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariableMirabolicRowTests
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.UniformArchFamilies
public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.StandardTest

/-! # Variable genuine restricted tests of a smooth rapid cuspidal pair

At each row the two representatives are translated by the native
Archimedean row section inverse. Their compactly cut Hermitian
products are Schwartz, uniformly after every arithmetic weight. At
finite exceptional places the compact row cutoffs are chosen within
the common smooth stabilizers, so no variable finite factors occur.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator
open scoped ContDiff FourierTransform SchwartzMap
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "NormOneG" => normOneGL (n+1) K
local notation "Rows" => ArchVector (Fin (n+1)) K
local notation "Values" => lp (fun _ : normOneGL (n+1) K=>ℂ) ∞
local notation "H" => multiplicativeQuotientHeight

variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
local notation "B₁" => boundedConstituent χ₁ μ S₁
local notation "B₂" => boundedConstituent χ₂ μ S₂
local notation "ρ₁" => boundedConstituentAction χ₁ μ (Nat.succ_pos n) S₁ hS₁
local notation "ρ₂" => boundedConstituentAction χ₂ μ (Nat.succ_pos n) S₂ hS₂
local notation "σ₁" => boundedArchAction μ χ₁ S₁ hS₁
local notation "σ₂" => boundedArchAction μ χ₂ S₂ hS₂

set_option maxHeartbeats 900000 in
/-- Actual compact row tests of a fixed rapid smooth cuspidal pair.
The weighted functions are determined by the values of the actual
translated representatives, not formal local coefficient labels. -/
structure CompactCuspRowFamily (F : Finset (FinPlace K)) (f₁ : B₁) (f₂ : B₂) where
  bump : Rows→ℂ
  bump_smooth : ContDiff ℝ ∞ bump
  bump_compact : HasCompactSupport bump
  bump_domain : tsupport bump⊆archMirabolicRowDomain
  bump_one : bump (fun w=>lastMatrixRow (1:PlaceGL (n+1) (.inf w)))=1
  finiteTensor : RestrictedTest (Fin (n+1)) K
  finite_good : ∀ v∉F,finiteTensor.fin v=basicVec (Fin (n+1)) v
  finite_bad : ∀ v∈F,
    finiteTensor.fin v (lastMatrixRow (1:FinitePlaceGL (n+1) v))=1 ∧
    (∀ x,finiteTensor.fin v x=0 ∨ finiteTensor.fin v x=1) ∧
    ∀ x,finiteTensor.fin v x≠0→∃ hx : x (Fin.last n)≠0,
      ρ₁ (placeGLEmbed (n+1) (.fin v) (lastRowSection (Fin.last n) ⟨x,hx⟩)) f₁=f₁ ∧
      ρ₂ (placeGLEmbed (n+1) (.fin v) (lastRowSection (Fin.last n) ⟨x,hx⟩)) f₂=f₂
  weighted (k : ℕ) : 𝓢(Rows,Values)
  weighted_values : ∀ k x (g : NormOneG),
    weighted k x g=(bump x • weightedCuspEval μ χ₁ S₁ k
      (σ₁ (archMirabolicRowSection x)⁻¹ f₁) g) *
        star (bump x • weightedCuspEval μ χ₂ S₂ k
          (σ₂ (archMirabolicRowSection x)⁻¹ f₂) g)

set_option maxHeartbeats 800000 in
/-- Construct the whole family for the same two actual cusp vectors.
No parameter-dependent finite test or choice of new cusp vector is
needed at different points of the quotient. -/
theorem nonempty_compactCuspRowFamily (F : Finset (FinPlace K))
    (f₁ : B₁) (f₂ : B₂)
    (h₁ : IsArchRapidSmooth μ χ₁ S₁ hS₁ f₁)
    (h₂ : IsArchRapidSmooth μ χ₂ S₂ hS₂ f₂)
    (hfin : ∀ v∈F, IsFinitePlaceSmoothBoundedCusp μ χ₁ S₁ hS₁ v f₁ ∧
      IsFinitePlaceSmoothBoundedCusp μ χ₂ S₂ hS₂ v f₂) :
    Nonempty (CompactCuspRowFamily μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ F f₁ f₂) := by
  obtain ⟨φ,hφ,hφc,hφo,hφ1⟩ := exists_archMirabolicRowBump (K:=K) (n:=n)
  let J := {v : FinPlace K//v∈F}
  choose τ hτ hτ1 hτ01 hτfix using fun v : J=>
    exists_finiteMirabolicRowTest μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ v.val f₁ f₂
      (hfin v.val v.property).1 (hfin v.val v.property).2
  let b (v : FinPlace K) : FiniteVector (Fin (n+1)) v→ℂ :=
    if hv : v∈F then τ ⟨v,hv⟩ else basicVec (Fin (n+1)) v
  have hgood (v : FinPlace K) (hv : v∉F) : b v=basicVec (Fin (n+1)) v := by simp [b,hv]
  let T : RestrictedTest (Fin (n+1)) K :=
    { arch:=0
      fin:=b
      finite_test:=fun v=>by
        by_cases hv : v∈F
        · simpa [b,hv] using hτ ⟨v,hv⟩
        · simpa [b,hv] using compactLocallyConstant_basicVec (n+1) v
      standard:=F.eventually_cofinite_notMem.mono (fun v hv=>hgood v hv) }
  choose Z hZ using fun k : ℕ=>
    exists_weightedSchwartz_orbit_pair μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ k f₁ f₂ h₁ h₂
      φ hφ hφc isOpen_archMirabolicRowDomain hφo
      (fun x : Rows=>(archMirabolicRowSection x)⁻¹)
      contDiffOn_archMirabolicRowSection_inv_val
  refine ⟨⟨φ,hφ,hφc,hφo,hφ1,T,hgood,?_,Z,hZ⟩⟩
  intro v hv
  simpa [T,b,hv] using And.intro (hτ1 ⟨v,hv⟩)
    (And.intro (hτ01 ⟨v,hv⟩) (hτfix ⟨v,hv⟩))

/-- Each weighted test belongs to the original arithmetic
Schwartz--Bruhat test space, with the same fixed finite factors. -/
def CompactCuspRowFamily.testAtWeight
    {F : Finset (FinPlace K)} {f₁ : B₁} {f₂ : B₂}
    (D : CompactCuspRowFamily μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ F f₁ f₂)
    (k : ℕ) (g : NormOneG) : RestrictedTest (Fin (n+1)) K :=
  D.finiteTensor.withArch
    ((D.weighted k).postcompCLM (lp.evalCLM ℂ (fun _ : NormOneG=>ℂ) ∞ g))

private theorem weightedScalarPair (a u v : ℂ) (r : ℝ) (k : ℕ) :
    (a • ((r^k:ℝ) • u))*star (a • ((r^k:ℝ) • v))=
      (r^(k+k):ℝ) • ((a*u)*star (a*v)) := by
  simp [Complex.real_smul,smul_eq_mul,star_mul,pow_add] <;> ring

set_option maxHeartbeats 700000 in
theorem CompactCuspRowFamily.weighted_value_eq
    {F : Finset (FinPlace K)} {f₁ : B₁} {f₂ : B₂}
    (D : CompactCuspRowFamily μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ F f₁ f₂)
    (k : ℕ) (g : NormOneG) (x : Rows) :
    D.weighted k x g=(H g.val^(k+k):ℝ) • D.weighted 0 x g := by
  rw [D.weighted_values,D.weighted_values 0]
  simp only [weightedCuspEval,pow_zero,one_smul]
  exact weightedScalarPair _ _ _ _ _

theorem CompactCuspRowFamily.testAtWeight_eval_eq
    {F : Finset (FinPlace K)} {f₁ : B₁} {f₂ : B₂}
    (D : CompactCuspRowFamily μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ F f₁ f₂)
    (k : ℕ) (g : NormOneG) :
    (D.testAtWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ k g).eval=
      ((H g.val^(k+k):ℝ):ℂ) •
        (D.testAtWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ 0 g).eval := by
  funext x
  unfold CompactCuspRowFamily.testAtWeight RestrictedTest.eval restrictedTensor RestrictedTest.withArch
  change D.weighted k _ g * _ = ((H g.val^(k+k):ℝ):ℂ) • (D.weighted 0 _ g * _)
  rw [D.weighted_value_eq]
  simp [Complex.real_smul,smul_eq_mul,mul_assoc]

set_option maxHeartbeats 800000 in
/-- Uniform height estimates for the actual variable test and its
actual adelic Fourier transform, after arbitrary pointwise weights
on the norm-one arithmetic quotient. -/
theorem CompactCuspRowFamily.uniform_weighted_height
    {F : Finset (FinPlace K)} {f₁ : B₁} {f₂ : B₂}
    (D : CompactCuspRowFamily μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ F f₁ f₂)
    (k m : ℕ) :
    ∃ C≥0,∀ g (x : Fin (n+1)→Adele K),
      (∏ i,(x i).height^m)*(H g.val^(k+k)*
        ‖(D.testAtWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ 0 g).eval x‖)≤C ∧
      (∏ i,(x i).height^m)*(H g.val^(k+k)*
        ‖vecFourier (Fin (n+1)) K
          (D.testAtWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ 0 g).eval x‖)≤C := by
  let A (g : NormOneG) := (D.weighted k).postcompCLM (lp.evalCLM ℂ (fun _ : NormOneG=>ℂ) ∞ g)
  obtain ⟨C,hC,h⟩ := uniform_heightBound_withArch_and_fourier D.finiteTensor A
    (isVonNBounded_boundedFamilySchwartz_eval (D.weighted k)) m
  refine ⟨C,hC,fun g x=>?_⟩
  have h' := h g x
  change _ * ‖(D.testAtWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ k g).eval x‖≤C ∧
    _ * ‖vecFourier (Fin (n+1)) K (D.testAtWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ k g).eval x‖≤C at h'
  rw [D.testAtWeight_eval_eq,vecFourier_smul] at h'
  simpa only [Pi.smul_apply,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans (one_le_multiplicativeQuotientHeight _)) _)] using h'

end TruthMines.Core.NumberTheory.Automorphic.Global
end
