/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.FinitePlaceFactorConstruction
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ArchimedeanPlaceFactorConstruction
public import TruthMines.Core.NumberTheory.Automorphic.AdelicGroup.Mask

/-! # Simultaneous all-place Whittaker factors and comparison

The common-factor condition is preserved while the finite exceptional
set is removed one place at a time. Equality on genuine adelic
mirabolic points then follows by convergence of the actual
restricted-product coordinate masks.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
open Matrix NumberField Set Filter Topology _root_.MeasureTheory
open scoped Classical BoundedContinuousFunction ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL (n+1) K
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
local notation "B₁" => boundedConstituent χ₁ μ S₁
local notation "B₂" => boundedConstituent χ₂ μ S₂
local notation "ρ₁" => boundedConstituentAction χ₁ μ (Nat.succ_pos n) S₁ hS₁
local notation "ρ₂" => boundedConstituentAction χ₂ μ (Nat.succ_pos n) S₂ hS₂

/-- A normalized pair of actual vectors with common local multipliers
at the specified places. -/
def CommonPlaceFactors (s : Set (Place K)) (x₁ : B₁) (x₂ : B₂) : Prop :=
  boundedWhittakerAt μ χ₁ S₁ 1 x₁=1 ∧ boundedWhittakerAt μ χ₂ S₂ 1 x₂=1 ∧
    ∀ v∈s,∃ φ : mirabolicSubgroup (n+1) v.Completion→ℂ,
      x₁∈whittakerPlaceFactorClosed μ χ₁ S₁ v φ ∧
      x₂∈whittakerPlaceFactorClosed μ χ₂ S₂ v φ

include hS₁ hS₂ in
set_option maxHeartbeats 1200000 in
/-- Add a genuine local factor, retaining all existing common factors.
The closed subspaces are formed from the actual previous multiplier
conditions, not from an abstract restricted tensor product. -/
theorem exists_commonPlaceFactors_insert (s : Set (Place K)) (v : Place K)
    (x₁ : B₁) (x₂ : B₂) (hx : CommonPlaceFactors μ χ₁ χ₂ S₁ S₂ s x₁ x₂) :
    ∃ y₁ y₂,CommonPlaceFactors μ χ₁ χ₂ S₁ S₂ (insert v s) y₁ y₂ := by
  by_cases hv : v∈s
  · exact ⟨x₁,x₂,by rwa [insert_eq_of_mem hv]⟩
  obtain ⟨h₁,h₂,hf⟩ := hx
  choose φ hφ₁ hφ₂ using fun u : s=>hf u.val u.prop
  let C₁ : ClosedSubmodule ℂ B₁ := ⨅ u : s,whittakerPlaceFactorClosed μ χ₁ S₁ u.val (φ u)
  let C₂ : ClosedSubmodule ℂ B₂ := ⨅ u : s,whittakerPlaceFactorClosed μ χ₂ S₂ u.val (φ u)
  have hx₁ : x₁∈C₁ := ClosedSubmodule.mem_iInf.mpr hφ₁
  have hx₂ : x₂∈C₂ := ClosedSubmodule.mem_iInf.mpr hφ₂
  have hC₁ (a : PlaceGL (n+1) v) (x : B₁) (hx : x∈C₁) :
      ρ₁ (placeGLEmbed (n+1) v a) x∈C₁ := by
    apply ClosedSubmodule.mem_iInf.mpr
    intro u
    have huv : u.val≠v := fun he=>hv (he▸u.prop)
    exact whittakerPlaceFactorClosed_translate μ χ₁ S₁ hS₁ u.val (φ u) _
      (adelicGLEval_placeGLEmbed_ne (n+1) huv a)
      x (ClosedSubmodule.mem_iInf.mp hx u)
  have hC₂ (a : PlaceGL (n+1) v) (x : B₂) (hx : x∈C₂) :
      ρ₂ (placeGLEmbed (n+1) v a) x∈C₂ := by
    apply ClosedSubmodule.mem_iInf.mpr
    intro u
    have huv : u.val≠v := fun he=>hv (he▸u.prop)
    exact whittakerPlaceFactorClosed_translate μ χ₂ S₂ hS₂ u.val (φ u) _
      (adelicGLEval_placeGLEmbed_ne (n+1) huv a)
      x (ClosedSubmodule.mem_iInf.mp hx u)
  have hnew : ∃ (ψ : mirabolicSubgroup (n+1) v.Completion→ℂ) (y₁ : B₁) (y₂ : B₂),
      y₁∈C₁ ∧ y₂∈C₂ ∧ boundedWhittakerAt μ χ₁ S₁ 1 y₁=1 ∧
      boundedWhittakerAt μ χ₂ S₂ 1 y₂=1 ∧
      y₁∈whittakerPlaceFactorClosed μ χ₁ S₁ v ψ ∧ y₂∈whittakerPlaceFactorClosed μ χ₂ S₂ v ψ := by
    cases v with
    | fin a =>
      obtain ⟨f,hf,hf₁⟩ := exists_mirabolicCompactTest_at_identity a n
      obtain ⟨y₁,hy₁,hy₁₀,hy₁f⟩ :=
        exists_boundedConstituent_finitePlaceFactor a μ χ₁ S₁ hS₁ C₁ hC₁ x₁ hx₁ h₁ f hf hf₁
      obtain ⟨y₂,hy₂,hy₂₀,hy₂f⟩ :=
        exists_boundedConstituent_finitePlaceFactor a μ χ₂ S₂ hS₂ C₂ hC₂ x₂ hx₂ h₂ f hf hf₁
      exact ⟨finiteWhittakerTestMultiplier a f,y₁,y₂,hy₁,hy₂,hy₁₀,hy₂₀,hy₁f,hy₂f⟩
    | inf a =>
      exact exists_shared_archimedeanPlaceFactor a μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
        C₁ C₂ hC₁ hC₂ x₁ x₂ hx₁ hx₂ h₁ h₂
  obtain ⟨ψ,y₁,y₂,hy₁,hy₂,hy₁₀,hy₂₀,hy₁f,hy₂f⟩ := hnew
  refine ⟨y₁,y₂,hy₁₀,hy₂₀,fun u hu=>?_⟩
  rcases mem_insert_iff.mp hu with rfl|hu
  · exact ⟨ψ,hy₁f,hy₂f⟩
  · exact ⟨φ ⟨u,hu⟩,ClosedSubmodule.mem_iInf.mp hy₁ ⟨u,hu⟩,
      ClosedSubmodule.mem_iInf.mp hy₂ ⟨u,hu⟩⟩

include hS₁ hS₂ in
/-- Finish a cofinite common system at the finite exceptional set,
including every infinite place. -/
theorem exists_commonPlaceFactors_all (s : Set (Place K)) (hs : s∈cofinite)
    (x₁ : B₁) (x₂ : B₂) (hx : CommonPlaceFactors μ χ₁ χ₂ S₁ S₂ s x₁ x₂) :
    ∃ y₁ y₂,CommonPlaceFactors μ χ₁ χ₂ S₁ S₂ univ y₁ y₂ := by
  have hs' : (sᶜ).Finite := mem_cofinite.mp hs
  have hall (t : Finset (Place K)) :
      ∃ y₁ y₂,CommonPlaceFactors μ χ₁ χ₂ S₁ S₂ (s∪(t:Set (Place K))) y₁ y₂ := by
    induction t using Finset.induction_on with
    | empty => exact ⟨x₁,x₂,by simpa using hx⟩
    | insert u t hu ih =>
      obtain ⟨y₁,y₂,hy⟩ := ih
      obtain ⟨z₁,z₂,hz⟩ := exists_commonPlaceFactors_insert μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ _ u y₁ y₂ hy
      have he : s∪((insert u t : Finset (Place K)):Set (Place K))=insert u (s∪(t:Set (Place K))) := by
        ext a
        simp only [mem_union,Finset.coe_insert,mem_insert_iff]
        tauto
      exact ⟨z₁,z₂,he.symm▸hz⟩
  obtain ⟨y₁,y₂,hy⟩ := hall hs'.toFinset
  exact ⟨y₁,y₂,by simpa only [Set.Finite.coe_toFinset,Set.union_compl_self] using hy⟩

section TrueMasks

private def retainPlaces (g : G) (s : Set (Place K)) : G :=
  (adelicGLRestrictedProductEquiv (n+1) K).symm
    (maskPlaces (adelicGLRestrictedProductEquiv (n+1) K g) s)

private theorem eval_retainPlaces (g : G) (s : Set (Place K)) (v : Place K) :
    adelicGLEval (n+1) v (retainPlaces g s)=if v∈s then adelicGLEval (n+1) v g else 1 := by
  let e := adelicGLRestrictedProductEquiv (n+1) K
  change e (e.symm (maskPlaces (e g) s)) v=_
  rw [e.apply_symm_apply,maskPlaces_apply]
  rfl

private theorem retainPlaces_empty (g : G) : retainPlaces g ∅=1 := by
  apply (adelicGLRestrictedProductEquiv (n+1) K).injective
  apply Subtype.ext
  funext v
  change adelicGLEval (n+1) v (retainPlaces g ∅)=adelicGLEval (n+1) v 1
  rw [eval_retainPlaces,map_one]
  simp

private theorem retainPlaces_insert (g : G) (s : Set (Place K)) (v : Place K) (hv : v∉s) :
    retainPlaces g (insert v s)=retainPlaces g s*placeGLEmbed (n+1) v (adelicGLEval (n+1) v g) := by
  apply (adelicGLRestrictedProductEquiv (n+1) K).injective
  apply Subtype.ext
  funext w
  change adelicGLEval (n+1) w (retainPlaces g (insert v s))=
    adelicGLEval (n+1) w (retainPlaces g s*placeGLEmbed (n+1) v (adelicGLEval (n+1) v g))
  rw [map_mul,eval_retainPlaces,eval_retainPlaces]
  rcases eq_or_ne w v with rfl|h
  · simp [hv,adelicGLEval_placeGLEmbed_same]
  · rw [adelicGLEval_placeGLEmbed_ne (n+1) h,mul_one]
    simp [h]

private theorem tendsto_retainPlaces (g : G) :
    Tendsto (fun s : Finset (Place K)=>retainPlaces g (s:Set (Place K))) atTop (𝓝 g) := by
  let e := adelicGLRestrictedProductEquiv (n+1) K
  have ht : Tendsto (fun s : Finset (Place K)=>maskPlaces (e g) (s:Set (Place K))) atTop
      (𝓝 (maskPlaces (e g) univ)) :=
    tendsto_maskPlaces (e g) _ univ (fun v=>eventually_atTop.2 ⟨{v},fun s hs=>by
      change v∈s ↔ True
      exact iff_true_intro (hs (Finset.mem_singleton_self v))⟩)
  have he : maskPlaces (e g) univ=e g := by
    apply Subtype.ext
    funext v
    change maskPlaces (e g) univ v=e g v
    rw [maskPlaces_apply]
    simp
  rw [he] at ht
  have h := (e.symm.continuous.tendsto (e g)).comp ht
  change Tendsto (fun s : Finset (Place K)=>e.symm (maskPlaces (e g) (s:Set (Place K))))
    atTop (𝓝 (e.symm (e g))) at h
  rw [e.symm_apply_apply] at h
  exact h

private theorem adelicGLEval_mem_mirabolic (g : G) (hg : g∈mirabolicSubgroup (n+1) (Adele K))
    (v : Place K) : adelicGLEval (n+1) v g∈mirabolicSubgroup (n+1) v.Completion := by
  rw [mem_mirabolicSubgroup_succ] at hg ⊢
  intro j
  change (Adele.eval v) (g.val (Fin.last n) j)=_
  rw [hg j]
  by_cases h : Fin.last n=j <;> simp [Matrix.one_apply,h]

end TrueMasks

set_option maxHeartbeats 900000 in
/-- Common local multipliers determine the same restriction to the
actual adelic mirabolic. The finite coordinate masks converge in its
native restricted-product topology. -/
theorem commonPlaceFactors_eq_mirabolic (x₁ : B₁) (x₂ : B₂)
    (h : CommonPlaceFactors μ χ₁ χ₂ S₁ S₂ univ x₁ x₂)
    (g : G) (hg : g∈mirabolicSubgroup (n+1) (Adele K)) :
    boundedWhittakerAt μ χ₁ S₁ g x₁=boundedWhittakerAt μ χ₂ S₂ g x₂ := by
  obtain ⟨h₁,h₂,hf⟩ := h
  have he (s : Finset (Place K)) :
      boundedWhittakerAt μ χ₁ S₁ (retainPlaces g s) x₁=
      boundedWhittakerAt μ χ₂ S₂ (retainPlaces g s) x₂ := by
    induction s using Finset.induction_on with
    | empty => simpa [retainPlaces_empty] using h₁.trans h₂.symm
    | insert v s hv ih =>
      obtain ⟨φ,hφ₁,hφ₂⟩ := hf v (mem_univ _)
      let q : mirabolicSubgroup (n+1) v.Completion :=
        ⟨adelicGLEval (n+1) v g,adelicGLEval_mem_mirabolic g hg v⟩
      have h0 : adelicGLEval (n+1) v (retainPlaces g s)=1 := by
        rw [eval_retainPlaces]; simp [hv]
      rw [Finset.coe_insert,retainPlaces_insert g s v (by simpa using hv)]
      change boundedWhittakerAt μ χ₁ S₁ (retainPlaces g s*placeGLEmbed (n+1) v q.val) x₁=
        boundedWhittakerAt μ χ₂ S₂ (retainPlaces g s*placeGLEmbed (n+1) v q.val) x₂
      rw [(mem_whittakerPlaceFactorClosed_iff μ χ₁ S₁ v φ _).mp hφ₁ _ h0 q,
        (mem_whittakerPlaceFactorClosed_iff μ χ₂ S₂ v φ _).mp hφ₂ _ h0 q,ih]
  have hc : IsClosed {g : G| boundedWhittakerAt μ χ₁ S₁ g x₁=
      boundedWhittakerAt μ χ₂ S₂ g x₂} :=
    isClosed_eq (continuous_globalWhittakerCoeff x₁.val.val.continuous)
      (continuous_globalWhittakerCoeff x₂.val.val.continuous)
  exact hc.mem_of_tendsto (tendsto_retainPlaces g) (Eventually.of_forall he)

end TruthMines.Core.NumberTheory.Automorphic.Global
end
