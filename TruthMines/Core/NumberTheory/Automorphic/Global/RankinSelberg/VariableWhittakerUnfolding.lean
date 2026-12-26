/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariableDiagonalFamilies
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariableMirabolicUnfolding
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.StagePairFamilyProduct

/-! # Joint continuity of genuine variable vector tests and quotient invariance -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.DiscreteQuotient TruthMines.Core.MeasureTheory.InverseCoset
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
local notation "σ₁" => boundedArchAction μ χ₁ S₁ hS₁
local notation "σ₂" => boundedArchAction μ χ₂ S₂ hS₂

variable {F : Finset (FinPlace K)}
variable {f₁ : boundedConstituent χ₁ μ S₁} {f₂ : boundedConstituent χ₂ μ S₂}
variable (D : CompactCuspRowFamily μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ F f₁ f₂)

local notation "row" => fun g t=>rowScaleRight t (Subtype.val g) (diagVec (Fin (n+1)) K (lastMatrixRow 1))
local notation "Q" => NormOneG⧸adelicUnipotentNormOne (n+1) K

/-- The actual archimedean coordinates of the idelic last row. -/
def archMirabolicRowOf (g : NormOneG) (t : Idele K) : Rows :=
  fun v=>toLocal (Fin (n+1)) K (row g t) (.inf v)

theorem continuous_archMirabolicRowOf :
    Continuous (fun p : NormOneG×Idele K=>archMirabolicRowOf p.1 p.2) := by
  unfold archMirabolicRowOf
  exact continuous_pi fun v=>(RestrictedProduct.continuous_eval (Place.inf v)).comp
    ((toLocal_continuous (Fin (n+1)) K).comp
      (continuous_rowScaleRight_normOne_prod (diagVec (Fin (n+1)) K (lastMatrixRow 1))))

theorem archMirabolicRowOf_left_mirabolic (u g : NormOneG)
    (hu : u.val∈mirabolicSubgroup (n+1) (Adele K)) (t : Idele K) :
    archMirabolicRowOf (u*g) t=archMirabolicRowOf g t := by
  unfold archMirabolicRowOf
  dsimp only
  rw [show (u*g).val=u.val*g.val from rfl,rowScaleRight_lastMatrixRow_mirabolic _ _ _ hu]

/-- True finite-component row weight, including the idelic Mellin twist. -/
def CompactCuspRowFamily.mirabolicWeight (η : CFT.Hecke K) (s : ℂ)
    (g : NormOneG) (t : Idele K) : ℂ :=
  D.finiteRowWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ (row g t)*
    η.zetaTwist (((n+1:ℕ):ℂ)*s) t

theorem CompactCuspRowFamily.continuous_mirabolicWeight (η : CFT.Hecke K) (s : ℂ) :
    Continuous (fun p : NormOneG×Idele K=>D.mirabolicWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η s p.1 p.2) :=
  ((D.continuous_finiteRowWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂).comp
    (continuous_rowScaleRight_normOne_prod _)).mul
      ((η.continuous_zetaTwist (((n+1:ℕ):ℂ)*s)).comp continuous_snd)

theorem CompactCuspRowFamily.mirabolicWeight_left_mirabolic (η : CFT.Hecke K) (s : ℂ)
    (u g : NormOneG) (hu : u.val∈mirabolicSubgroup (n+1) (Adele K)) (t : Idele K) :
    D.mirabolicWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η s (u*g) t=
      D.mirabolicWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η s g t := by
  unfold CompactCuspRowFamily.mirabolicWeight
  dsimp only
  rw [show (u*g).val=u.val*g.val from rfl,rowScaleRight_lastMatrixRow_mirabolic _ _ _ hu]

/-- Genuine row-parameterized Whittaker integrand on the same native
unipotent quotient and idelic class slice as the ordinary pairing. -/
def CompactCuspRowFamily.whittakerIntegrand (η : CFT.Hecke K) (s : ℂ)
    (p : Q×Idele K) : ℂ :=
  let g:=p.1.out⁻¹
  let x:=archMirabolicRowOf g p.2
  (globalWhittakerCoeff (compactArchCuspFamily μ χ₁ S₁ hS₁ D.bump f₁ x).val.val g.val*
    starRingEnd ℂ (globalWhittakerCoeff (compactArchCuspFamily μ χ₂ S₂ hS₂ D.bump f₂ x).val.val g.val))*
    D.mirabolicWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η s g p.2

set_option maxHeartbeats 900000 in
theorem CompactCuspRowFamily.whittaker_unfolding_and_integrable
    (hf₁ : IsArchRapidSmooth μ χ₁ S₁ hS₁ f₁)
    (hf₂ : IsArchRapidSmooth μ χ₂ S₂ hS₂ f₂)
    (η : CFT.Hecke K) {a : Idele K} (ha : Idele.moduleCharacter a≠1)
    {s : ℂ} (hs : 3<s.re) :
    Integrable (D.whittakerIntegrand μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η s)
      ((unipotentQuotientMeasure μ).prod (Idele.classSlice K)) ∧
      D.globalRaw μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η a s=
      ∫ p,D.whittakerIntegrand μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η s p
        ∂(unipotentQuotientMeasure μ).prod (Idele.classSlice K) := by
  let Φ (x : Rows) (g : AdelicGL (n+1) K) :=
    (compactArchCuspFamily μ χ₁ S₁ hS₁ D.bump f₁ x).val.val g
  let Ψ (x : Rows) (g : AdelicGL (n+1) K) :=
    (compactArchCuspFamily μ χ₂ S₂ hS₂ D.bump f₂ x).val.val g
  let W : NormOneG→Idele K→ℂ := D.mirabolicWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η s
  let j : NormOneG→Idele K→Rows := archMirabolicRowOf (K:=K) (n:=n)
  let σ := Idele.classSlice K
  let ν := unipotentQuotientMeasure μ
  let I := D.whittakerIntegrand μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η s
  have hΦc : Continuous (Function.uncurry Φ) :=
    continuous_compactArchCuspFamily_eval μ χ₁ S₁ hS₁ D.bump D.bump_smooth D.bump_domain f₁
  have hΨc : Continuous (Function.uncurry Ψ) :=
    continuous_compactArchCuspFamily_eval μ χ₂ S₂ hS₂ D.bump D.bump_smooth D.bump_domain f₂
  have hΦ (x : Rows) : IsCuspidalAutomorphicFunction (Φ x) :=
    compactArchCuspFamily_isCuspidal μ χ₁ S₁ hS₁ D.bump f₁ x
  have hΨ (x : Rows) : IsCuspidalAutomorphicFunction (Ψ x) :=
    compactArchCuspFamily_isCuspidal μ χ₂ S₂ hS₂ D.bump f₂ x
  have hjC : Continuous (Function.uncurry j) := continuous_archMirabolicRowOf
  have hWC : Continuous (Function.uncurry W) :=
    D.continuous_mirabolicWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η s
  have hjI (t : Idele K) (u : NormOneG)
      (hu : u.val∈mirabolicSubgroup (n+1) (Adele K)) (g : NormOneG) :
      j (u*g) t=j g t := archMirabolicRowOf_left_mirabolic u g hu t
  have hWI (t : Idele K) (u : NormOneG)
      (hu : u.val∈mirabolicSubgroup (n+1) (Adele K)) (g : NormOneG) : W (u*g) t=W g t :=
    D.mirabolicWeight_left_mirabolic μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η s u g hu t
  obtain ⟨E₁,hE₁b,hE₁f⟩ := D.exists_left_diagonal μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ hf₁
  obtain ⟨E₂,hE₂b,hE₂f⟩ := D.exists_right_diagonal μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ hf₂
  have hI₁ := (E₁.mirabolic_unfolding_and_integrable μ χ₁ χ₁ S₁ S₁ hS₁ hS₁ η ha hs).1
  have hI₂ := (E₂.mirabolic_unfolding_and_integrable μ χ₂ χ₂ S₂ S₂ hS₂ hS₂ η ha hs).1
  let J₁ := mirabolicFamilyIntegrand (Function.uncurry j) Φ Φ (Function.uncurry W)
  let J₂ := mirabolicFamilyIntegrand (Function.uncurry j) Ψ Ψ (Function.uncurry W)
  have hJ₁ : Integrable J₁ ((μ.restrict (mirabolicDomain n K)).prod σ) := by
    refine hI₁.congr (.of_forall fun p=>?_)
    dsimp only [J₁,mirabolicFamilyIntegrand,Function.uncurry]
    rw [E₁.test_zero_eq_cusp_pair]
    unfold Φ j archMirabolicRowOf W CompactCuspRowFamily.mirabolicWeight CompactCuspRowFamily.finiteRowWeight
    rw [hE₁b,hE₁f,mul_assoc]
  have hJ₂ : Integrable J₂ ((μ.restrict (mirabolicDomain n K)).prod σ) := by
    refine hI₂.congr (.of_forall fun p=>?_)
    dsimp only [J₂,mirabolicFamilyIntegrand,Function.uncurry]
    rw [E₂.test_zero_eq_cusp_pair]
    unfold Ψ j archMirabolicRowOf W CompactCuspRowFamily.mirabolicWeight CompactCuspRowFamily.finiteRowWeight
    rw [hE₂b,hE₂f,mul_assoc]
  have hI := whittakerFamily_product_integral (Function.uncurry j) Φ Ψ (Function.uncurry W)
    hjC hjI hΦc hΨc hΦ hΨ hWC hWI μ hJ₁ hJ₂
  refine ⟨hI.2.1,?_⟩
  rw [(D.mirabolic_unfolding_and_integrable μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η ha hs).2]
  change _ = ∫ p,whittakerFamilyIntegrand (Function.uncurry j) Φ Ψ (Function.uncurry W) p ∂ν.prod σ
  rw [←hI.2.2,integral_prod_symm _ hI.1]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [←integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with g
  rw [D.test_zero_eq_cusp_pair]
  unfold mirabolicFamilyIntegrand Φ Ψ j W archMirabolicRowOf CompactCuspRowFamily.mirabolicWeight
  rw [mul_assoc]
  rfl

end TruthMines.Core.NumberTheory.Automorphic.Global
end
