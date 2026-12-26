/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.RapidMirabolicPlaceFactors

/-! # A simultaneous system of all exceptional compact mirabolic tests -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open scoped Classical ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL (n+1) K
local notation "R" => ArchMatrixAlgebra (n+1) K
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
local notation "B₁" => boundedConstituent χ₁ μ S₁
local notation "B₂" => boundedConstituent χ₂ μ S₂
local notation "ρ₁" => boundedConstituentAction χ₁ μ (Nat.succ_pos n) S₁ hS₁
local notation "ρ₂" => boundedConstituentAction χ₂ μ (Nat.succ_pos n) S₂ hS₂
variable (good : Set (FinPlace K))
variable (U V : (v : good)→FinitePlaceGL (n+1) v.val→ℂ)

/-- The genuine full local Whittaker multipliers on good finite
places and common compact mirabolic multipliers at the selected
exceptional places. Every multiplier is imposed on the actual global
Whittaker evaluations, not on a formal local factor label. -/
def CompactMirabolicSystem (s : Set (Place K)) (x₁ : B₁) (x₂ : B₂) : Prop :=
  boundedWhittakerAt μ χ₁ S₁ 1 x₁=1 ∧ boundedWhittakerAt μ χ₂ S₂ 1 x₂=1 ∧
  x₁∈whittakerFactorClosed μ χ₁ S₁ good U ∧
  x₂∈whittakerFactorClosed μ χ₂ S₂ good V ∧
  (∀ v∈s,∃ φ : mirabolicSubgroup (n+1) v.Completion→ℂ,
    HasCompactSupportModulo (mirabolicUnipotentInclusion n v.Completion) φ ∧
    x₁∈whittakerPlaceFactorClosed μ χ₁ S₁ v φ ∧
    x₂∈whittakerPlaceFactorClosed μ χ₂ S₂ v φ) ∧
  ∀ v : FinPlace K,Place.fin v∈s→
    IsFinitePlaceSmoothBoundedCusp μ χ₁ S₁ hS₁ v x₁ ∧
    IsFinitePlaceSmoothBoundedCusp μ χ₂ S₂ hS₂ v x₂

set_option maxHeartbeats 800000 in
/-- Collect the exact current relations as closed linear conditions
stable under all adelic translations trivial on their indexed places. -/
theorem CompactMirabolicSystem.closedConditions (s : Set (Place K))
    (x₁ : B₁) (x₂ : B₂) (h : CompactMirabolicSystem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V s x₁ x₂) :
    ∃ (C₁ : ClosedSubmodule ℂ B₁) (C₂ : ClosedSubmodule ℂ B₂),
      x₁∈C₁ ∧ x₂∈C₂ ∧
      (∀ a : G,(∀ v : good,adelicGLEval (n+1) (.fin v.val) a=1)→
        (∀ v∈s,adelicGLEval (n+1) v a=1)→
        (∀ z∈C₁,ρ₁ a z∈C₁) ∧ (∀ z∈C₂,ρ₂ a z∈C₂)) ∧
      (∀ y₁∈C₁,∀ y₂∈C₂,boundedWhittakerAt μ χ₁ S₁ 1 y₁=1→
        boundedWhittakerAt μ χ₂ S₂ 1 y₂=1→
        CompactMirabolicSystem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V s y₁ y₂) := by
  obtain ⟨h₁,h₂,hU,hV,hf,hsm⟩ := h
  choose φ hφ hφ₁ hφ₂ using fun v : s=>hf v.val v.property
  let I := {v : FinPlace K // Place.fin v∈s}
  let O₁ (v : I) := {a : FinitePlaceGL (n+1) v.val|ρ₁ (placeGLEmbed (n+1) (.fin v.val) a) x₁=x₁}
  let O₂ (v : I) := {a : FinitePlaceGL (n+1) v.val|ρ₂ (placeGLEmbed (n+1) (.fin v.val) a) x₂=x₂}
  have hO₁ (v : I) : O₁ v∈𝓝 1 := (hsm v.val v.property).1
  have hO₂ (v : I) : O₂ v∈𝓝 1 := (hsm v.val v.property).2
  let C₁ := (whittakerFactorClosed μ χ₁ S₁ good U ⊓
    ⨅ v : s,whittakerPlaceFactorClosed μ χ₁ S₁ v.val (φ v)) ⊓
      ⨅ v : I,finitePlaceFixedClosed μ χ₁ S₁ hS₁ v.val (O₁ v)
  let C₂ := (whittakerFactorClosed μ χ₂ S₂ good V ⊓
    ⨅ v : s,whittakerPlaceFactorClosed μ χ₂ S₂ v.val (φ v)) ⊓
      ⨅ v : I,finitePlaceFixedClosed μ χ₂ S₂ hS₂ v.val (O₂ v)
  have hx₁ : x₁∈C₁ := ⟨⟨hU,ClosedSubmodule.mem_iInf.mpr hφ₁⟩,
    ClosedSubmodule.mem_iInf.mpr fun v=>(mem_finitePlaceFixedClosed_iff μ χ₁ S₁ hS₁ _ _ _).mpr
      (fun _ ha=>ha)⟩
  have hx₂ : x₂∈C₂ := ⟨⟨hV,ClosedSubmodule.mem_iInf.mpr hφ₂⟩,
    ClosedSubmodule.mem_iInf.mpr fun v=>(mem_finitePlaceFixedClosed_iff μ χ₂ S₂ hS₂ _ _ _).mpr
      (fun _ ha=>ha)⟩
  refine ⟨C₁,C₂,hx₁,hx₂,?_,?_⟩
  · intro a ha hs
    constructor
    · intro z hz
      refine ⟨⟨whittakerFactorClosed_translate μ χ₁ S₁ hS₁ good U a ha z hz.1.1,
        ClosedSubmodule.mem_iInf.mpr (fun v=>?_ )⟩,ClosedSubmodule.mem_iInf.mpr (fun v=>?_ )⟩
      · exact whittakerPlaceFactorClosed_translate μ χ₁ S₁ hS₁ v.val (φ v) a (hs v.val v.property)
          z (ClosedSubmodule.mem_iInf.mp hz.1.2 v)
      · exact finitePlaceFixedClosed_translate μ χ₁ S₁ hS₁ v.val (O₁ v) a (hs _ v.property)
          z (ClosedSubmodule.mem_iInf.mp hz.2 v)
    · intro z hz
      refine ⟨⟨whittakerFactorClosed_translate μ χ₂ S₂ hS₂ good V a ha z hz.1.1,
        ClosedSubmodule.mem_iInf.mpr (fun v=>?_ )⟩,ClosedSubmodule.mem_iInf.mpr (fun v=>?_ )⟩
      · exact whittakerPlaceFactorClosed_translate μ χ₂ S₂ hS₂ v.val (φ v) a (hs v.val v.property)
          z (ClosedSubmodule.mem_iInf.mp hz.1.2 v)
      · exact finitePlaceFixedClosed_translate μ χ₂ S₂ hS₂ v.val (O₂ v) a (hs _ v.property)
          z (ClosedSubmodule.mem_iInf.mp hz.2 v)
  · intro y₁ hy₁ y₂ hy₂ hy₁₀ hy₂₀
    refine ⟨hy₁₀,hy₂₀,hy₁.1.1,hy₂.1.1,fun v hv=>⟨φ ⟨v,hv⟩,hφ ⟨v,hv⟩,
      ClosedSubmodule.mem_iInf.mp hy₁.1.2 ⟨v,hv⟩,
      ClosedSubmodule.mem_iInf.mp hy₂.1.2 ⟨v,hv⟩⟩,?_⟩
    intro v hv
    let i : I := ⟨v,hv⟩
    have hy₁i := (mem_finitePlaceFixedClosed_iff μ χ₁ S₁ hS₁ v (O₁ i) y₁).mp
      (ClosedSubmodule.mem_iInf.mp hy₁.2 i)
    have hy₂i := (mem_finitePlaceFixedClosed_iff μ χ₂ S₂ hS₂ v (O₂ i) y₂).mp
      (ClosedSubmodule.mem_iInf.mp hy₂.2 i)
    exact ⟨Filter.mem_of_superset (hO₁ i) (fun a ha=>hy₁i a ha),
      Filter.mem_of_superset (hO₂ i) (fun a ha=>hy₂i a ha)⟩

set_option maxHeartbeats 800000 in
private theorem system_insert
    (s : Set (Place K)) (v : Place K)
    (y₁ : B₁) (y₂ : B₂) (h : CompactMirabolicSystem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V s y₁ y₂)
    (φ : mirabolicSubgroup (n+1) v.Completion→ℂ)
    (hc : HasCompactSupportModulo (mirabolicUnipotentInclusion n v.Completion) φ)
    (h₁ : y₁∈whittakerPlaceFactorClosed μ χ₁ S₁ v φ)
    (h₂ : y₂∈whittakerPlaceFactorClosed μ χ₂ S₂ v φ)
    (hsm : ∀ w : FinPlace K,Place.fin w=v→
      IsFinitePlaceSmoothBoundedCusp μ χ₁ S₁ hS₁ w y₁ ∧
      IsFinitePlaceSmoothBoundedCusp μ χ₂ S₂ hS₂ w y₂) :
    CompactMirabolicSystem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V (insert v s) y₁ y₂ := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,(fun a ha=>?_),?_⟩
  · rcases mem_insert_iff.mp ha with rfl|ha
    · exact ⟨φ,hc,h₁,h₂⟩
    · exact h.2.2.2.2.1 a ha
  · intro w hw
    rcases mem_insert_iff.mp hw with he|he
    · exact hsm w he
    · exact h.2.2.2.2.2 w he

set_option maxHeartbeats 800000 in
/-- Insert one exceptional finite test by compact averaging and the
actual local mirabolic realization; every rapid bound is preserved. -/
theorem exists_compactMirabolicSystem_insert_fin
    (s : Set (Place K)) (v : FinPlace K) (hv : v∉good) (hvs : Place.fin v∉s)
    (x₁ : B₁) (x₂ : B₂) (h : CompactMirabolicSystem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V s x₁ x₂)
    (hr₁ : IsRapidBoundedCusp μ χ₁ S₁ x₁) (hr₂ : IsRapidBoundedCusp μ χ₂ S₂ x₂) :
    ∃ y₁ y₂,CompactMirabolicSystem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V (insert (.fin v) s) y₁ y₂ ∧
      IsRapidBoundedCusp μ χ₁ S₁ y₁ ∧ IsRapidBoundedCusp μ χ₂ S₂ y₂ := by
  obtain ⟨C₁,C₂,hC₁,hC₂,hstable,hrebuild⟩ :=
    CompactMirabolicSystem.closedConditions μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V s x₁ x₂ h
  have hs (a : FinitePlaceGL (n+1) v) :=
    hstable (placeGLEmbed (n+1) (.fin v) a)
      (fun w=>adelicGLEval_placeGLEmbed_ne (v:=.fin v) (w:=.fin w.val) _
        (fun he=>hv (by have he' := Place.fin.inj he; simpa only [he'] using w.property)) a)
      (fun w hw=>adelicGLEval_placeGLEmbed_ne (v:=.fin v) (w:=w) _
        (fun he=>hvs (by simpa only [he] using hw)) a)
  obtain ⟨f,hf,hf₁⟩ := exists_mirabolicCompactTest_at_identity v n
  obtain ⟨y₁,hy₁,hr₁',hy₁₀,hy₁f,hy₁s⟩ := exists_rapidFinitePlaceFactor μ χ₁ S₁ hS₁ v C₁
    (fun a=>(hs a).1) x₁ hC₁ hr₁ h.1 f hf hf₁
  obtain ⟨y₂,hy₂,hr₂',hy₂₀,hy₂f,hy₂s⟩ := exists_rapidFinitePlaceFactor μ χ₂ S₂ hS₂ v C₂
    (fun a=>(hs a).2) x₂ hC₂ hr₂ h.2.1 f hf hf₁
  exact ⟨y₁,y₂,system_insert μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V s (.fin v) y₁ y₂
    (hrebuild y₁ hy₁ y₂ hy₂ hy₁₀ hy₂₀) _ (finiteWhittakerTestMultiplier_compact v f hf) hy₁f hy₂f
      (fun w he=>by obtain rfl := Place.fin.inj he; exact ⟨hy₁s,hy₂s⟩),hr₁',hr₂'⟩

set_option maxHeartbeats 800000 in
/-- Smooth the entire Archimedean product after the exceptional finite
places have been handled, retaining the same actual local relations. -/
theorem exists_compactMirabolicSystem_smooth
    (s : Set (Place K)) (hs : ∀ v∈s,∃ w : FinPlace K,v=.fin w)
    (x₁ : B₁) (x₂ : B₂) (h : CompactMirabolicSystem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V s x₁ x₂)
    (hr₁ : IsRapidBoundedCusp μ χ₁ S₁ x₁) (hr₂ : IsRapidBoundedCusp μ χ₂ S₂ x₂) :
    ∃ y₁ y₂,CompactMirabolicSystem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V s y₁ y₂ ∧
      IsArchRapidSmooth μ χ₁ S₁ hS₁ y₁ ∧ IsArchRapidSmooth μ χ₂ S₂ hS₂ y₂ := by
  obtain ⟨C₁,C₂,hC₁,hC₂,hstable,hrebuild⟩ :=
    CompactMirabolicSystem.closedConditions μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V s x₁ x₂ h
  have hcs (a : Rˣ) :=
    hstable (archUnitEmbed a) (fun w=>adelicGLEval_archUnitEmbed_fin a w.val)
      (fun w hw=>by obtain ⟨v,rfl⟩ := hs w hw; exact adelicGLEval_archUnitEmbed_fin a v)
  obtain ⟨y₁,hy₁,hy₁r,hy₁₀⟩ := exists_normalizedRapidArchSmooth μ χ₁ S₁ hS₁ C₁
    (fun a=>(hcs a).1) x₁ hC₁ hr₁ h.1
  obtain ⟨y₂,hy₂,hy₂r,hy₂₀⟩ := exists_normalizedRapidArchSmooth μ χ₂ S₂ hS₂ C₂
    (fun a=>(hcs a).2) x₂ hC₂ hr₂ h.2.1
  exact ⟨y₁,y₂,hrebuild y₁ hy₁ y₂ hy₂ hy₁₀ hy₂₀,hy₁r,hy₂r⟩

set_option maxHeartbeats 800000 in
/-- Insert one exceptional infinite test, retaining joint smoothness in
every weighted graph norm and all previously imposed factors. -/
theorem exists_compactMirabolicSystem_insert_inf
    (s : Set (Place K)) (w : InfinitePlace K) (hws : Place.inf w∉s)
    (x₁ : B₁) (x₂ : B₂) (h : CompactMirabolicSystem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V s x₁ x₂)
    (hr₁ : IsArchRapidSmooth μ χ₁ S₁ hS₁ x₁) (hr₂ : IsArchRapidSmooth μ χ₂ S₂ hS₂ x₂) :
    ∃ y₁ y₂,CompactMirabolicSystem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V (insert (.inf w) s) y₁ y₂ ∧
      IsArchRapidSmooth μ χ₁ S₁ hS₁ y₁ ∧ IsArchRapidSmooth μ χ₂ S₂ hS₂ y₂ := by
  obtain ⟨C₁,C₂,hC₁,hC₂,hstable,hrebuild⟩ :=
    CompactMirabolicSystem.closedConditions μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V s x₁ x₂ h
  have hs (a : PlaceGL (n+1) (.inf w)) :=
    hstable (placeGLEmbed (n+1) (.inf w) a)
      (fun v=>adelicGLEval_placeGLEmbed_ne _ (by simp) a)
      (fun v hv=>adelicGLEval_placeGLEmbed_ne (v:=.inf w) (w:=v) _
        (fun he=>hws (by simpa only [he] using hv)) a)
  obtain ⟨φ,y₁,y₂,hφ,hy₁,hy₂,hy₁r,hy₂r,hy₁₀,hy₂₀,hy₁f,hy₂f⟩ :=
    exists_shared_rapidArchimedeanPlaceFactor μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ w C₁ C₂
      (fun a=>(hs a).1) (fun a=>(hs a).2) x₁ x₂ hC₁ hC₂ hr₁ hr₂ h.1 h.2.1
  exact ⟨y₁,y₂,system_insert μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V s (.inf w) y₁ y₂
    (hrebuild y₁ hy₁ y₂ hy₂ hy₁₀ hy₂₀) φ hφ hy₁f hy₂f (fun v he=>by cases he),hy₁r,hy₂r⟩

set_option maxHeartbeats 800000 in
/-- For a finite exceptional set of finite places, perform all finite
compact tests, smooth the full Archimedean group once, then perform
the entire finite set of infinite-place compact tests. -/
theorem exists_compactMirabolicSystem_all
    (F : Finset (FinPlace K)) (hF : ∀ v∈F,v∉good)
    (x₁ : B₁) (x₂ : B₂) (h : CompactMirabolicSystem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V ∅ x₁ x₂)
    (hr₁ : IsRapidBoundedCusp μ χ₁ S₁ x₁) (hr₂ : IsRapidBoundedCusp μ χ₂ S₂ x₂) :
    ∃ y₁ y₂,CompactMirabolicSystem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V
      (eulerExceptionalBlock F : Set (Place K)) y₁ y₂ ∧
      IsArchRapidSmooth μ χ₁ S₁ hS₁ y₁ ∧ IsArchRapidSmooth μ χ₂ S₂ hS₂ y₂ := by
  have hfin (s : Finset (FinPlace K)) (hs : s⊆F) :
      ∃ y₁ y₂,CompactMirabolicSystem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V (Place.fin '' (s:Set _)) y₁ y₂ ∧
        IsRapidBoundedCusp μ χ₁ S₁ y₁ ∧ IsRapidBoundedCusp μ χ₂ S₂ y₂ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x₁,x₂,by simpa using h,hr₁,hr₂⟩
    | insert a s ha ih =>
      obtain ⟨y₁,y₂,hy,hy₁,hy₂⟩ := ih (fun v hv=>hs (Finset.mem_insert_of_mem hv))
      have hnot : Place.fin a∉Place.fin '' (s:Set _) := by
        rintro ⟨v,hv,he⟩
        exact ha (Place.fin.inj he ▸ hv)
      obtain ⟨z₁,z₂,hz,hz₁,hz₂⟩ := exists_compactMirabolicSystem_insert_fin
        μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V _ a (hF a (hs (Finset.mem_insert_self _ _))) hnot
        y₁ y₂ hy hy₁ hy₂
      exact ⟨z₁,z₂,by simpa [Finset.coe_insert] using hz,hz₁,hz₂⟩
  obtain ⟨y₁,y₂,hy,hy₁,hy₂⟩ := hfin F (Finset.Subset.refl _)
  let s₀ : Set (Place K) := Place.fin '' (F:Set _)
  obtain ⟨z₁,z₂,hz,hz₁,hz₂⟩ := exists_compactMirabolicSystem_smooth
    μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V s₀ (fun v hv=>by
      obtain ⟨w,_,rfl⟩ := hv; exact ⟨w,rfl⟩) y₁ y₂ hy hy₁ hy₂
  have hinf (t : Finset (InfinitePlace K)) :
      ∃ u₁ u₂,CompactMirabolicSystem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V
        (s₀∪Place.inf '' (t:Set _)) u₁ u₂ ∧
        IsArchRapidSmooth μ χ₁ S₁ hS₁ u₁ ∧ IsArchRapidSmooth μ χ₂ S₂ hS₂ u₂ := by
    induction t using Finset.induction_on with
    | empty => exact ⟨z₁,z₂,by simpa using hz,hz₁,hz₂⟩
    | insert w t hw ih =>
      obtain ⟨u₁,u₂,hu,hu₁,hu₂⟩ := ih
      have hnot : Place.inf w∉s₀∪Place.inf '' (t:Set _) := by
        rintro (⟨v,_,he⟩|⟨v,hv,he⟩)
        · cases he
        · exact hw (Place.inf.inj he ▸ hv)
      obtain ⟨v₁,v₂,hv,hv₁,hv₂⟩ := exists_compactMirabolicSystem_insert_inf
        μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ good U V _ w hnot u₁ u₂ hu hu₁ hu₂
      have he : s₀∪Place.inf '' ((insert w t : Finset _):Set _)=
          insert (.inf w) (s₀∪Place.inf '' (t:Set _)) := by
        ext x; simp [Finset.coe_insert] <;> tauto
      exact ⟨v₁,v₂,he.symm▸hv,hv₁,hv₂⟩
  obtain ⟨u₁,u₂,hu,hu₁,hu₂⟩ := hinf Finset.univ
  have he : s₀∪Place.inf '' ((Finset.univ:Finset (InfinitePlace K)):Set _) =
      (eulerExceptionalBlock F:Set (Place K)) := by
    simp [s₀,eulerExceptionalBlock,Finset.coe_union,Finset.coe_image,Set.union_comm]
  exact ⟨u₁,u₂,he▸hu,hu₁,hu₂⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
end
