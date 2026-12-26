/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariableEulerFactorization

/-! # Actual compact exceptional mirabolic factors -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 150000
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator Pointwise
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL (n+1) K
local notation "Rows" => ArchVector (Fin (n+1)) K

variable (B : Finset (Place K))
local notation "Block" => ((v : B)→PlaceGL (n+1) v.val)

/-- Restrict a native finite adelic block to a subset of its coordinates. -/
private def blockMask (s : Finset B) (z : Block) : G :=
  eulerBlockMatrix B fun v=>if v∈s then z v else 1

private theorem blockMask_empty (z : Block) : blockMask B ∅ z=1 := by
  apply (adelicGLRestrictedProductEquiv (n+1) K).injective
  apply Subtype.ext
  funext v
  change adelicGLEval (n+1) v (blockMask B ∅ z)=adelicGLEval (n+1) v 1
  simp [blockMask,adelicGLEval_eulerBlockMatrix]

private theorem blockMask_univ (z : Block) : blockMask B Finset.univ z=eulerBlockMatrix B z := by
  unfold blockMask
  congr 1
  funext v
  simp

private theorem blockMask_insert (s : Finset B) (i : B) (hi : i∉s) (z : Block) :
    blockMask B (insert i s) z=blockMask B s z*placeGLEmbed (n+1) i.val (z i) := by
  apply (adelicGLRestrictedProductEquiv (n+1) K).injective
  apply Subtype.ext
  funext v
  change adelicGLEval (n+1) v (blockMask B (insert i s) z)=
    adelicGLEval (n+1) v (blockMask B s z*placeGLEmbed (n+1) i.val (z i))
  rw [map_mul]
  by_cases hv : v∈B
  · let j : B := ⟨v,hv⟩
    by_cases he : v=i.val
    · subst v
      simp [blockMask,adelicGLEval_eulerBlockMatrix,i.property,hi]
    · have hji : (⟨v,hv⟩:B)≠i := fun h=>he (congrArg Subtype.val h)
      simp [blockMask,adelicGLEval_eulerBlockMatrix,hv,he,hji]
  · have he : v≠i.val := fun h=>hv (h.symm ▸ i.property)
    simp [blockMask,adelicGLEval_eulerBlockMatrix,hv,he]

variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle)
variable (S : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S)
local notation "V" => boundedConstituent χ μ S
local notation "ρ" => boundedConstituentAction χ μ (Nat.succ_pos n) S hS

private theorem boundedWhittakerAt_eulerBlock (f : V)
    (φ : (v : B)→mirabolicSubgroup (n+1) v.val.Completion→ℂ)
    (hf : ∀ v : B,f∈whittakerPlaceFactorClosed μ χ S v.val (φ v))
    (p : (v : B)→mirabolicSubgroup (n+1) v.val.Completion) :
    boundedWhittakerAt μ χ S (eulerBlockMatrix B fun v=>(p v).val) f=
      (∏ v,φ v (p v))*boundedWhittakerAt μ χ S 1 f := by
  let z : Block := fun v=>(p v).val
  have h (s : Finset B) : boundedWhittakerAt μ χ S (blockMask B s z) f=
      (∏ v∈s,φ v (p v))*boundedWhittakerAt μ χ S 1 f := by
    induction s using Finset.induction_on with
    | empty => simp [blockMask_empty]
    | @insert i s hi ih =>
      rw [blockMask_insert B s i hi,Finset.prod_insert hi]
      have he : adelicGLEval (n+1) i.val (blockMask B s z)=1 := by
        simp [blockMask,adelicGLEval_eulerBlockMatrix,i.property,hi]
      change boundedWhittakerAt μ χ S (blockMask B s z*placeGLEmbed (n+1) i.val (p i).val) f=_
      rw [(mem_whittakerPlaceFactorClosed_iff μ χ S i.val (φ i) f).mp (hf i) _ he (p i),ih,mul_assoc]
  simpa only [blockMask_univ,z] using h Finset.univ

theorem eulerBlockMatrix_mul (x y : Block) :
    eulerBlockMatrix B (x*y)=eulerBlockMatrix B x*eulerBlockMatrix B y := by
  apply (adelicGLRestrictedProductEquiv (n+1) K).injective
  apply Subtype.ext
  funext v
  change adelicGLEval (n+1) v (eulerBlockMatrix B (x*y))=
    adelicGLEval (n+1) v (eulerBlockMatrix B x*eulerBlockMatrix B y)
  rw [map_mul]
  by_cases hv : v∈B <;> simp [adelicGLEval_eulerBlockMatrix,hv]

private theorem boundedAction_eulerBlock_fixed (f : V) (z : Block)
    (hf : ∀ v : B,ρ (placeGLEmbed (n+1) v.val (z v)) f=f) :
    ρ (eulerBlockMatrix B z) f=f := by
  have h (s : Finset B) : ρ (blockMask B s z) f=f := by
    induction s using Finset.induction_on with
    | empty => rw [blockMask_empty,map_one]; rfl
    | @insert i s hi ih =>
      rw [blockMask_insert B s i hi,map_mul]
      change ρ (blockMask B s z) (ρ (placeGLEmbed (n+1) i.val (z i)) f)=f
      rw [hf,ih]
  simpa only [blockMask_univ] using h Finset.univ


section RowFactors

variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
local notation "B₁" => boundedConstituent χ₁ μ S₁
local notation "B₂" => boundedConstituent χ₂ μ S₂
local notation "ρ₁" => boundedConstituentAction χ₁ μ (Nat.succ_pos n) S₁ hS₁
local notation "ρ₂" => boundedConstituentAction χ₂ μ (Nat.succ_pos n) S₂ hS₂

variable {F : Finset (FinPlace K)}
variable {f₁ : boundedConstituent χ₁ μ S₁} {f₂ : boundedConstituent χ₂ μ S₂}
variable (D : CompactCuspRowFamily μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ F f₁ f₂)
local notation "E" => eulerExceptionalBlock F
local notation "Z" => ((v : E)→PlaceGL (n+1) v.val)

/-- The true exceptional kernel at exponent zero, without the Haar
cutoff or determinant power. Both will be inserted by Weil integration. -/
def CompactCuspRowFamily.exceptionalBase (z : Z) : ℂ :=
  D.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ 0 (eulerBlockMatrix E z)

private theorem finiteRowWeight_block (z : Z) :
    D.finiteRowWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ (fun j=>(eulerBlockMatrix E z).val (Fin.last n) j)=
      ∏ v∈F,D.finiteTensor.fin v (lastMatrixRow (adelicGLEval (n+1) (.fin v) (eulerBlockMatrix E z))) := by
  change (∏ᶠ v : FinPlace K,D.finiteTensor.fin v (lastMatrixRow
    (adelicGLEval (n+1) (.fin v) (eulerBlockMatrix E z))))=_
  apply finprod_eq_prod_of_mulSupport_subset
  intro v hv
  by_contra hn
  apply hv
  have he : Place.fin v∉E := by simpa using hn
  change D.finiteTensor.fin v (lastMatrixRow (adelicGLEval (n+1) (.fin v) (eulerBlockMatrix E z)))=1
  rw [D.finite_good v hn,adelicGLEval_eulerBlockMatrix,dif_neg he,basicVec,indicator_of_mem]
  apply (AddSubgroup.mem_pi _).mpr
  intro i _
  by_cases hi : i=Fin.last n <;> simp [lastMatrixRow,hi,Matrix.one_apply,eq_comm]

private theorem fullArchMirabolicRow_block (z : Z) (w : InfinitePlace K) :
    fullArchMirabolicRow (eulerBlockMatrix E z) w=
      lastMatrixRow (z ⟨.inf w,place_inf_mem_eulerExceptionalBlock F w⟩) := by
  change lastMatrixRow (adelicGLEval (n+1) (.inf w) (eulerBlockMatrix E z))=_
  rw [adelicGLEval_eulerBlockMatrix,dif_pos (place_inf_mem_eulerExceptionalBlock F w)]

private def nativeLastRowSection {L : Type*} [Field L] (r : Fin (n+1)→L) :
    GeneralLinearGroup (Fin (n+1)) L :=
  if h : r (Fin.last n)≠0 then lastRowSection (Fin.last n) ⟨r,h⟩ else 1

private theorem nativeLastRowSection_row {L : Type*} [Field L] {r : Fin (n+1)→L}
    (hr : r (Fin.last n)≠0) : lastMatrixRow (nativeLastRowSection r)=r := by
  rw [nativeLastRowSection,dif_pos hr,lastMatrixRow_lastRowSection]

private def finiteSection (z : Z) (v : E) : PlaceGL (n+1) v.val :=
  match v with
  | ⟨.inf _,_⟩=>1
  | ⟨.fin _,h⟩=>nativeLastRowSection (lastMatrixRow (z ⟨_,h⟩))

private def strippedBlock (z : Z) (v : E) : PlaceGL (n+1) v.val :=
  z v*(nativeLastRowSection (lastMatrixRow (z v)))⁻¹

private theorem eulerBlock_stripped (z : Z) :
    eulerBlockMatrix E (strippedBlock z)=eulerBlockMatrix E z*
      archUnitEmbed (archMirabolicRowSection (fullArchMirabolicRow (eulerBlockMatrix E z)))⁻¹*
        (eulerBlockMatrix E (finiteSection z))⁻¹ := by
  apply (adelicGLRestrictedProductEquiv (n+1) K).injective
  apply Subtype.ext
  funext v
  change adelicGLEval (n+1) v (eulerBlockMatrix E (strippedBlock z))=
    adelicGLEval (n+1) v (eulerBlockMatrix E z*
      archUnitEmbed (archMirabolicRowSection (fullArchMirabolicRow (eulerBlockMatrix E z)))⁻¹*
        (eulerBlockMatrix E (finiteSection z))⁻¹)
  rw [map_mul,map_mul,map_inv,map_inv,map_inv]
  cases v with
  | inf w =>
    rw [adelicGLEval_eulerBlockMatrix,dif_pos (place_inf_mem_eulerExceptionalBlock F w),
      adelicGLEval_eulerBlockMatrix,dif_pos (place_inf_mem_eulerExceptionalBlock F w),
      adelicGLEval_eulerBlockMatrix,dif_pos (place_inf_mem_eulerExceptionalBlock F w),
      archMirabolicRowSection_inf,fullArchMirabolicRow_block]
    simp [strippedBlock,finiteSection,nativeLastRowSection,lastPivotRowSection]
  | fin v =>
    by_cases hv : Place.fin v∈E <;>
      simp [adelicGLEval_eulerBlockMatrix,hv,strippedBlock,finiteSection]

private theorem rowSections_fixed (z : Z)
    (hfin : ∀ v∈F,D.finiteTensor.fin v (lastMatrixRow
      (adelicGLEval (n+1) (.fin v) (eulerBlockMatrix E z)))≠0) :
    ρ₁ (eulerBlockMatrix E (finiteSection z)) f₁=f₁ ∧
      ρ₂ (eulerBlockMatrix E (finiteSection z)) f₂=f₂ := by
  have hloc (v : E) : ρ₁ (placeGLEmbed (n+1) v.val (finiteSection z v)) f₁=f₁ ∧
      ρ₂ (placeGLEmbed (n+1) v.val (finiteSection z v)) f₂=f₂ := by
    rcases v with ⟨v,hv⟩
    cases v with
    | inf w => simp [finiteSection]
    | fin v =>
      have hvF : v∈F := by simpa using hv
      have hn := hfin v hvF
      rw [adelicGLEval_eulerBlockMatrix,dif_pos hv] at hn
      obtain ⟨hp,h₁,h₂⟩ := (D.finite_bad v hvF).2.2 _ hn
      simpa only [finiteSection,nativeLastRowSection,dif_pos hp] using And.intro h₁ h₂
  exact ⟨boundedAction_eulerBlock_fixed E μ χ₁ S₁ hS₁ f₁ _ (fun v=>(hloc v).1),
    boundedAction_eulerBlock_fixed E μ χ₂ S₂ hS₂ f₂ _ (fun v=>(hloc v).2)⟩

private theorem strippedBlock_mem_mirabolic (z : Z)
    (ha : fullArchMirabolicRow (eulerBlockMatrix E z)∈archMirabolicRowDomain)
    (hf : ∀ v∈F,D.finiteTensor.fin v (lastMatrixRow
      (adelicGLEval (n+1) (.fin v) (eulerBlockMatrix E z)))≠0) (v : E) :
    strippedBlock z v∈mirabolicSubgroup (n+1) v.val.Completion := by
  have hp : lastMatrixRow (z v) (Fin.last n)≠0 := by
    rcases v with ⟨v,hv⟩
    cases v with
    | inf w =>
      have h := ha w
      rwa [fullArchMirabolicRow_block] at h
    | fin v =>
      have hvF : v∈F := by simpa using hv
      have h := hf v hvF
      rw [adelicGLEval_eulerBlockMatrix,dif_pos hv] at h
      exact ((D.finite_bad v hvF).2.2 _ h).choose
  apply (lastMatrixRow_eq_iff_mul_inv _ _).mp
  exact (nativeLastRowSection_row hp).symm

private theorem boundedWhittakerAt_stripRows (z : Z)
    (hf : ∀ v∈F,D.finiteTensor.fin v (lastMatrixRow
      (adelicGLEval (n+1) (.fin v) (eulerBlockMatrix E z)))≠0) :
    let g:=eulerBlockMatrix E z
    let x:=fullArchMirabolicRow g
    globalWhittakerCoeff (compactArchCuspFamily μ χ₁ S₁ hS₁ D.bump f₁ x).val.val g=
      D.bump x*boundedWhittakerAt μ χ₁ S₁ (eulerBlockMatrix E (strippedBlock z)) f₁ ∧
    globalWhittakerCoeff (compactArchCuspFamily μ χ₂ S₂ hS₂ D.bump f₂ x).val.val g=
      D.bump x*boundedWhittakerAt μ χ₂ S₂ (eulerBlockMatrix E (strippedBlock z)) f₂ := by
  let g:=eulerBlockMatrix E z
  let x:=fullArchMirabolicRow g
  let b:=eulerBlockMatrix E (finiteSection z)
  obtain ⟨h₁,h₂⟩ := rowSections_fixed μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ D z hf
  have he : eulerBlockMatrix E (strippedBlock z)*b=g*archUnitEmbed (archMirabolicRowSection x)⁻¹ := by
    rw [eulerBlock_stripped]
    change g*archUnitEmbed (archMirabolicRowSection x)⁻¹*b⁻¹*b=_
    group
  constructor
  · rw [compactArchCuspFamily_whittaker,←he,←boundedWhittakerAt_apply,
      ←boundedWhittakerAt_translate μ χ₁ S₁ hS₁,h₁]
  · rw [compactArchCuspFamily_whittaker,←he,←boundedWhittakerAt_apply,
      ←boundedWhittakerAt_translate μ χ₂ S₂ hS₂,h₂] 


private theorem exceptionalBase_formula
    (φ : (v : E)→mirabolicSubgroup (n+1) v.val.Completion→ℂ)
    (hφ₁ : ∀ v : E,f₁∈whittakerPlaceFactorClosed μ χ₁ S₁ v.val (φ v))
    (hφ₂ : ∀ v : E,f₂∈whittakerPlaceFactorClosed μ χ₂ S₂ v.val (φ v))
    (h₁ : boundedWhittakerAt μ χ₁ S₁ 1 f₁=1)
    (h₂ : boundedWhittakerAt μ χ₂ S₂ 1 f₂=1)
    (z : Z)
    (p : (v : E)→mirabolicSubgroup (n+1) v.val.Completion)
    (hp : ∀ v,(p v).val=strippedBlock z v)
    (hf : ∀ v∈F,D.finiteTensor.fin v (lastMatrixRow
      (adelicGLEval (n+1) (.fin v) (eulerBlockMatrix E z)))≠0) :
    D.exceptionalBase μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ z=
      (‖D.bump (fullArchMirabolicRow (eulerBlockMatrix E z))*∏ v,φ v (p v)‖^2:ℝ) := by
  let g := eulerBlockMatrix E z
  let x := fullArchMirabolicRow g
  have hp₁ := boundedWhittakerAt_eulerBlock E μ χ₁ S₁ f₁ φ hφ₁ p
  have hp₂ := boundedWhittakerAt_eulerBlock E μ χ₂ S₂ f₂ φ hφ₂ p
  rw [h₁,mul_one] at hp₁
  rw [h₂,mul_one] at hp₂
  obtain ⟨hw₁,hw₂⟩ := boundedWhittakerAt_stripRows μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ D z hf
  have hpe : strippedBlock z = (fun v=>(p v).val) := funext fun v=>(hp v).symm
  rw [hpe] at hw₁ hw₂
  change globalWhittakerCoeff (compactArchCuspFamily μ χ₁ S₁ hS₁ D.bump f₁ x).val.val g=
    D.bump x*boundedWhittakerAt μ χ₁ S₁ (eulerBlockMatrix E fun v=>(p v).val) f₁ at hw₁
  change globalWhittakerCoeff (compactArchCuspFamily μ χ₂ S₂ hS₂ D.bump f₂ x).val.val g=
    D.bump x*boundedWhittakerAt μ χ₂ S₂ (eulerBlockMatrix E fun v=>(p v).val) f₂ at hw₂
  rw [hp₁] at hw₁
  rw [hp₂] at hw₂
  have hf1 : D.finiteRowWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
      (fun j=>g.val (Fin.last n) j)=1 := by
    rw [finiteRowWeight_block]
    apply Finset.prod_eq_one
    intro v hv
    exact ((D.finite_bad v hv).2.1 _).resolve_left (hf v hv)
  dsimp only [CompactCuspRowFamily.exceptionalBase,CompactCuspRowFamily.fullWhittakerKernel,
    Global.fullWhittakerKernel]
  change _ * star _ * _ * (determinantModulus (n+1) K g:ℂ)^0=
    (‖D.bump x*∏ v,φ v (p v)‖^2:ℝ)
  rw [hw₁,hw₂,hf1,Complex.cpow_zero,mul_one,mul_one]
  simpa only [Complex.ofReal_pow,starRingEnd_apply] using Complex.mul_conj' (D.bump x*∏ v,φ v (p v))

private theorem exceptionalBase_conditions (z : Z)
    (hz : D.exceptionalBase μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ z≠0) :
    D.bump (fullArchMirabolicRow (eulerBlockMatrix E z))≠0 ∧
    ∀ v∈F,D.finiteTensor.fin v (lastMatrixRow
      (adelicGLEval (n+1) (.fin v) (eulerBlockMatrix E z)))≠0 := by
  let g:=eulerBlockMatrix E z
  let x:=fullArchMirabolicRow g
  constructor
  · intro hzero
    apply hz
    dsimp only [CompactCuspRowFamily.exceptionalBase,CompactCuspRowFamily.fullWhittakerKernel,
      Global.fullWhittakerKernel]
    rw [compactArchCuspFamily_whittaker]
    rw [hzero,zero_mul,zero_mul,zero_mul,zero_mul]
  · intro v hv hzero
    apply hz
    dsimp only [CompactCuspRowFamily.exceptionalBase,CompactCuspRowFamily.fullWhittakerKernel,
      Global.fullWhittakerKernel]
    rw [finiteRowWeight_block,Finset.prod_eq_zero hv hzero,mul_zero,zero_mul]

/-- The same compact mirabolic test for the two genuine Whittaker
vectors makes the exceptional kernel pointwise nonnegative. -/
theorem CompactCuspRowFamily.exceptionalBase_nonnegative
    (φ : (v : E)→mirabolicSubgroup (n+1) v.val.Completion→ℂ)
    (hφ₁ : ∀ v : E,f₁∈whittakerPlaceFactorClosed μ χ₁ S₁ v.val (φ v))
    (hφ₂ : ∀ v : E,f₂∈whittakerPlaceFactorClosed μ χ₂ S₂ v.val (φ v))
    (h₁ : boundedWhittakerAt μ χ₁ S₁ 1 f₁=1)
    (h₂ : boundedWhittakerAt μ χ₂ S₂ 1 f₂=1)
    (z : Z) :
    ∃ r : ℝ,r≥0 ∧ D.exceptionalBase μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ z=(r:ℂ) := by
  by_cases hz : D.exceptionalBase μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ z=0
  · exact ⟨0,le_rfl,by simpa using hz⟩
  obtain ⟨ha,hf⟩ := exceptionalBase_conditions μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ D z hz
  let p (v : E) : mirabolicSubgroup (n+1) v.val.Completion :=
    ⟨strippedBlock z v,strippedBlock_mem_mirabolic μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ D z
      (D.bump_domain (subset_tsupport _ ha)) hf v⟩
  exact ⟨_,sq_nonneg _,exceptionalBase_formula μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ D φ hφ₁ hφ₂ h₁ h₂ z p (fun _=>rfl) hf⟩

private theorem exists_compact_rowSections {L : Type*} [Field L] [TopologicalSpace L]
    [IsTopologicalRing L] [ContinuousInv₀ L] [T2Space L] (C : Set (Fin (n+1)→L)) (hC : IsCompact C)
    (hd : ∀ r∈C,r (Fin.last n)≠0) :
    ∃ R : Set (GeneralLinearGroup (Fin (n+1)) L),IsCompact R ∧
      ∀ r∈C,nativeLastRowSection r∈R := by
  let A := {r : Fin (n+1)→L // r (Fin.last n)≠0}
  let T : Set A := Subtype.val ⁻¹' C
  have hT : IsCompact T := by
    apply Subtype.isCompact_iff.mpr
    rw [image_preimage_eq_inter_range]
    have he : C∩range (Subtype.val : A→Fin (n+1)→L)=C := inter_eq_self_of_subset_left
      (fun r hr=>⟨⟨r,hd r hr⟩,rfl⟩)
    rw [he]
    exact hC
  refine ⟨lastRowSection (Fin.last n) '' T,hT.image (continuous_lastRowSection _),?_⟩
  intro r hr
  refine ⟨⟨r,hd r hr⟩,hr,?_⟩
  simp [nativeLastRowSection,hd r hr]

private theorem exists_exceptionalRowCompacts :
    ∃ R : (v : E)→Set (PlaceGL (n+1) v.val), (∀ v,IsCompact (R v)) ∧
      ∀ z : Z, D.exceptionalBase μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ z≠0→
        ∀ v,nativeLastRowSection (lastMatrixRow (z v))∈R v := by
  have hex (v : E) : ∃ R : Set (PlaceGL (n+1) v.val),IsCompact R ∧
      ∀ z : Z,D.exceptionalBase μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ z≠0→
        nativeLastRowSection (lastMatrixRow (z v))∈R := by
    rcases v with ⟨v,hv⟩
    cases v with
    | inf w =>
      let C := (fun x : Rows=>x w) '' tsupport D.bump
      have hc : IsCompact C := D.bump_compact.image (continuous_apply w)
      obtain ⟨R,hR,hRC⟩ := exists_compact_rowSections C hc (by
        rintro r ⟨x,hx,rfl⟩
        exact D.bump_domain hx w)
      refine ⟨R,hR,fun z hz=>hRC _ ?_⟩
      have ha := (exceptionalBase_conditions μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ D z hz).1
      exact ⟨fullArchMirabolicRow (eulerBlockMatrix E z),subset_tsupport _ ha,
        fullArchMirabolicRow_block z w⟩
    | fin v =>
      have hvF : v∈F := by simpa using hv
      let C := Function.support (D.finiteTensor.fin v)
      have hc : IsCompact C := (D.finiteTensor.finite_test v).2.of_isClosed_subset
        ((D.finiteTensor.finite_test v).1.isOpen_fiber 0).isClosed_compl
        (subset_tsupport _)
      obtain ⟨R,hR,hRC⟩ := exists_compact_rowSections C hc (fun r hr=>
        ((D.finite_bad v hvF).2.2 _ hr).choose)
      refine ⟨R,hR,fun z hz=>hRC _ ?_⟩
      have h := (exceptionalBase_conditions μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ D z hz).2 v hvF
      rwa [adelicGLEval_eulerBlockMatrix,dif_pos hv] at h
  choose R hR hRC using hex
  exact ⟨R,hR,fun z hz v=>hRC v z hz⟩


/-- The literal product of maximal unipotent groups at the exceptional
places, as a closed subgroup of the native finite matrix block. -/
def exceptionalUnipotent (F : Finset (FinPlace K)) :
    Subgroup ((v : eulerExceptionalBlock F)→PlaceGL (n+1) v.val) :=
  Subgroup.pi univ fun v=>(Pattern.full (n+1)).grp v.val.Completion

theorem isClosed_exceptionalUnipotent (F : Finset (FinPlace K)) :
    IsClosed (exceptionalUnipotent (n:=n) F : Set ((v : eulerExceptionalBlock F)→PlaceGL (n+1) v.val)) := by
  rw [exceptionalUnipotent,Subgroup.coe_pi]
  exact isClosed_set_pi fun v _=>isClosed_patternGrp _

theorem eulerBlockMatrix_exceptionalUnipotent (u : exceptionalUnipotent (n:=n) F) :
    eulerBlockMatrix E u.val∈(Pattern.full (n+1)).grp (Adele K) := by
  apply (Pattern.mem_grp _ _).mpr
  intro i j hij
  ext v
  have h : (adelicGLEval (n+1) v (eulerBlockMatrix E u.val)).val i j=
      (1:Matrix (Fin (n+1)) (Fin (n+1)) v.Completion) i j := by
    by_cases hv : v∈E
    · rw [adelicGLEval_eulerBlockMatrix,dif_pos hv]
      exact ((Subgroup.mem_pi univ).mp u.property ⟨v,hv⟩ (mem_univ _)) hij
    · simp [adelicGLEval_eulerBlockMatrix,hv]
  by_cases he : i=j <;> simpa [adelicGLEval,Matrix.one_apply,he] using h

theorem CompactCuspRowFamily.exceptionalBase_unipotent
    (u : exceptionalUnipotent (n:=n) F) (z : Z) :
    D.exceptionalBase μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ (u.val*z)=
      D.exceptionalBase μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ z := by
  unfold CompactCuspRowFamily.exceptionalBase
  rw [eulerBlockMatrix_mul]
  exact D.fullWhittakerKernel_unipotent μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ 0
    ⟨_,eulerBlockMatrix_exceptionalUnipotent u⟩ _

/-- Compact support of the exceptional scalar factor on the actual
product quotient, not on the full matrix group. -/
theorem CompactCuspRowFamily.exceptionalBase_compact
    (φ : (v : E)→mirabolicSubgroup (n+1) v.val.Completion→ℂ)
    (hφ₁ : ∀ v : E,f₁∈whittakerPlaceFactorClosed μ χ₁ S₁ v.val (φ v))
    (hφ₂ : ∀ v : E,f₂∈whittakerPlaceFactorClosed μ χ₂ S₂ v.val (φ v))
    (h₁ : boundedWhittakerAt μ χ₁ S₁ 1 f₁=1)
    (h₂ : boundedWhittakerAt μ χ₂ S₂ 1 f₂=1)
    (hc : ∀ v : E,HasCompactSupportModulo (mirabolicUnipotentInclusion n v.val.Completion) (φ v)) :
    HasCompactSupportModulo (exceptionalUnipotent (n:=n) F).subtype
      (D.exceptionalBase μ χ₁ χ₂ S₁ S₂ hS₁ hS₂) := by
  obtain ⟨R,hR,hrow⟩ := exists_exceptionalRowCompacts μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ D
  choose C hC hCcov using hc
  let L (v : E) : Set (PlaceGL (n+1) v.val) := (Subtype.val '' C v)*R v
  have hL (v : E) : IsCompact (L v) := ((hC v).image continuous_subtype_val).mul (hR v)
  refine ⟨univ.pi L,isCompact_univ_pi hL,fun z hz=>?_⟩
  obtain ⟨ha,hf⟩ := exceptionalBase_conditions μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ D z hz
  let p (v : E) : mirabolicSubgroup (n+1) v.val.Completion :=
    ⟨strippedBlock z v,strippedBlock_mem_mirabolic μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ D z
      (D.bump_domain (subset_tsupport _ ha)) hf v⟩
  have hformula := exceptionalBase_formula μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ D φ hφ₁ hφ₂ h₁ h₂ z p (fun _=>rfl) hf
  change D.exceptionalBase μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ z=
      (‖D.bump (fullArchMirabolicRow (eulerBlockMatrix E z))*∏ v,φ v (p v)‖^2:ℝ) at hformula
  have hp (v : E) : φ v (p v)≠0 := by
    intro hv
    rw [hformula,Finset.prod_eq_zero (Finset.mem_univ v) hv,mul_zero,norm_zero,zero_pow (by decide)] at hz
    exact hz rfl
  choose u c hc he using fun v=>hCcov v (p v) (hp v)
  let U : exceptionalUnipotent (n:=n) F :=
    ⟨fun v=>(u v).val,fun v _=>(u v).property⟩
  let a : Z := fun v=>(c v).val*nativeLastRowSection (lastMatrixRow (z v))
  refine ⟨U,a,fun v _=>⟨(c v).val,⟨c v,hc v,rfl⟩,_,hrow z hz v,rfl⟩,?_⟩
  funext v
  have h : strippedBlock z v=(u v).val*(c v).val := congrArg Subtype.val (he v)
  change z v*(nativeLastRowSection (lastMatrixRow (z v)))⁻¹=(u v).val*(c v).val at h
  change z v=(u v).val*((c v).val*nativeLastRowSection (lastMatrixRow (z v)))
  calc z v=(z v* (nativeLastRowSection (lastMatrixRow (z v)))⁻¹)*
          nativeLastRowSection (lastMatrixRow (z v)) := by group
       _=_ := by rw [h,mul_assoc]

private theorem eulerBlockMatrix_one : eulerBlockMatrix (n:=n+1) E (1:Z)=1 := by
  apply (adelicGLRestrictedProductEquiv (n+1) K).injective
  apply Subtype.ext
  funext v
  change adelicGLEval (n+1) v (eulerBlockMatrix E (1:Z))=adelicGLEval (n+1) v 1
  simp [adelicGLEval_eulerBlockMatrix]

theorem CompactCuspRowFamily.exceptionalBase_one
    (h₁ : boundedWhittakerAt μ χ₁ S₁ 1 f₁=1)
    (h₂ : boundedWhittakerAt μ χ₂ S₂ 1 f₂=1) :
    D.exceptionalBase μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ (1:Z)=1 := by
  let x : Rows := fun w=>lastMatrixRow (1:PlaceGL (n+1) (.inf w))
  have hx : fullArchMirabolicRow (1:G)=x := by
    funext w
    change lastMatrixRow (adelicGLEval (n+1) (.inf w) 1)=_
    rw [map_one]
  have hsec : archMirabolicRowSection x=1 := by
    apply (ContinuousMulEquiv.piUnits (M:=fun w : InfinitePlace K=>
      Matrix (Fin (n+1)) (Fin (n+1)) (Place.inf w).Completion)).injective
    rw [archMirabolicRowSection,ContinuousMulEquiv.apply_symm_apply,map_one]
    funext w
    exact lastPivotRowSection_identity n
  have hfin : D.finiteRowWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ (fun j=>(1:G).val (Fin.last n) j)=1 := by
    rw [←eulerBlockMatrix_one (F:=F),finiteRowWeight_block]
    apply Finset.prod_eq_one
    intro v hv
    rw [eulerBlockMatrix_one,map_one]
    exact (D.finite_bad v hv).1
  unfold CompactCuspRowFamily.exceptionalBase
  rw [eulerBlockMatrix_one]
  dsimp only [CompactCuspRowFamily.fullWhittakerKernel,Global.fullWhittakerKernel]
  rw [hx,compactArchCuspFamily_whittaker,compactArchCuspFamily_whittaker,hsec,inv_one,map_one,
    mul_one,show D.bump x=1 from D.bump_one]
  simp only [one_mul,←boundedWhittakerAt_apply,h₁,h₂,hfin,Complex.cpow_zero,star_one,mul_one]

end RowFactors

end TruthMines.Core.NumberTheory.Automorphic.Global
end
