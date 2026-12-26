/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.WhittakerPlaceFactors
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ArchimedeanMirabolicSynthesis
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ArchimedeanOrbitSmoothing

/-! # A common Archimedean factor for two true bounded automorphic constituents

Work in the product of the genuine closed subspaces that record all
previous local multiplier relations. Compact Haar regularization and
the vector-valued mirabolic synthesis operate on that product, hence
produce the same scalar factor for both cusp forms in every outside
adelic argument.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
open NumberField Set Filter Topology _root_.MeasureTheory
open scoped Classical BoundedContinuousFunction Matrix Matrix.Norms.Operator ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (w : InfinitePlace K)
local notation "v" => Place.inf w
local notation "Fv" => Place.Completion (Place.inf w)
local notation "J" => PlaceGL (n+1) v
local notation "P" => mirabolicSubgroup (n+1) Fv
local notation "G" => AdelicGL (n+1) K

section PairSynthesis
variable {E₁ E₂ Y₁ Y₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup Y₂] [NormedSpace ℂ Y₂] [CompleteSpace Y₂]

set_option maxHeartbeats 950000 in
private theorem exists_common_archimedean_factor
    (ρ₁ : J→*(E₁→L[ℂ]E₁)) (ρ₂ : J→*(E₂→L[ℂ]E₂))
    (hc₁ : ∀ x,Continuous fun a=>ρ₁ a x) (hc₂ : ∀ x,Continuous fun a=>ρ₂ a x)
    (hn₁ : ∀ a x,‖ρ₁ a x‖=‖x‖) (hn₂ : ∀ a x,‖ρ₂ a x‖=‖x‖)
    (L₁ : E₁→L[ℂ]Y₁) (L₂ : E₂→L[ℂ]Y₂) (ℓ₁ : Y₁→L[ℂ]ℂ) (ℓ₂ : Y₂→L[ℂ]ℂ)
    (hL₁ : ∀ u : Gn.N (n+1) Fv,∀ x,L₁ (ρ₁ u.val x)=(Place.inf w).psi (globalSimpleRootSum u) • L₁ x)
    (hL₂ : ∀ u : Gn.N (n+1) Fv,∀ x,L₂ (ρ₂ u.val x)=(Place.inf w).psi (globalSimpleRootSum u) • L₂ x)
    (x₁ : E₁) (x₂ : E₂) (hx₁ : ℓ₁ (L₁ x₁)=1) (hx₂ : ℓ₂ (L₂ x₂)=1) :
    ∃ (φ : P→ℂ) (y₁ : E₁) (y₂ : E₂),ℓ₁ (L₁ y₁)=1 ∧ ℓ₂ (L₂ y₂)=1 ∧
      (∀ q : P,L₁ (ρ₁ q.val y₁)=φ q • L₁ y₁) ∧
      (∀ q : P,L₂ (ρ₂ q.val y₂)=φ q • L₂ y₂) := by
  let σ : J→*((E₁×E₂)→L[ℂ](E₁×E₂)) := {
    toFun a := (ρ₁ a).prodMap (ρ₂ a)
    map_one' := by ext z <;> simp
    map_mul' a b := by ext z <;> simp [map_mul] }
  have hσ (x : E₁×E₂) : Continuous fun a=>σ a x := (hc₁ x.1).prodMk (hc₂ x.2)
  have hn (a : J) (x : E₁×E₂) : ‖σ a x‖=‖x‖ := by
    change max ‖ρ₁ a x.1‖ ‖ρ₂ a x.2‖=max ‖x.1‖ ‖x.2‖
    rw [hn₁,hn₂]
  let L := L₁.prodMap L₂
  let e₁ := (ℓ₁.comp L₁).comp (ContinuousLinearMap.fst ℂ E₁ E₂)
  let e₂ := (ℓ₂.comp L₂).comp (ContinuousLinearMap.snd ℂ E₁ E₂)
  let X : E₁×E₂ := (x₁,x₂)
  have hX₁ : e₁ X=1 := hx₁
  have hX₂ : e₂ X=1 := hx₂
  have hU : {x : E₁×E₂|e₁ x≠0 ∧ e₂ x≠0}∈𝓝 X := by
    apply ((isOpen_ne_fun e₁.continuous continuous_const).inter
      (isOpen_ne_fun e₂.continuous continuous_const)).mem_nhds
    change e₁ X≠0 ∧ e₂ X≠0
    rw [hX₁,hX₂]
    exact ⟨one_ne_zero,one_ne_zero⟩
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨X',hX's,hX'near⟩ := exists_smoothUnitVector_near_canonical σ hσ X hε
  have hX'n : e₁ X'≠0 ∧ e₂ X'≠0 := hεsub (by rwa [Metric.mem_ball,dist_eq_norm])
  let i := AffineGLMap.identity (F:=Fv) (n+1)
  have hcov (u : Gn.N (n+1) Fv) (z : E₁×E₂) :
      L (σ (i.action u.val) z)=(Place.inf w).psi (globalSimpleRootSum u) • L z :=
    Prod.ext (hL₁ u z.1) (hL₂ u z.2)
  obtain ⟨f,hf,Y,_,hY⟩ := exists_archimedean_mirabolic_test w σ hσ hn L n i hcov X' hX's
  let c (q : P) := mirabolicColumnUnipotent n Fv
    (Multiplicative.ofAdd (mirabolic_eq_column_mul_levi q).choose)
  let φ (q : P) : ℂ := (Place.inf w).psi (globalSimpleRootSum (c q))*f (mirabolicTopLeft q)
  have hY₀ : L Y=L X' := by
    have h := hY (1:Gn n Fv)
    rw [hf,one_smul,map_one,map_one,ContinuousLinearMap.one_apply] at h
    exact h
  have hYq (q : P) : L (σ q.val Y)=φ q • L X' := by
    have hq : q.val=(c q).val*(mirabolicLevi n Fv (mirabolicTopLeft q)).val :=
      congrArg Subtype.val (mirabolic_eq_column_mul_levi q).choose_spec
    rw [hq,map_mul,ContinuousLinearMap.mul_apply]
    change L (σ (i.action (c q).val) (σ (i.levi.action (mirabolicTopLeft q)) Y))=_
    rw [hcov,hY,smul_smul]
  have h₀₁ : L₁ Y.1=L₁ X'.1 := congrArg Prod.fst hY₀
  have h₀₂ : L₂ Y.2=L₂ X'.2 := congrArg Prod.snd hY₀
  have hq₁ (q : P) : L₁ (ρ₁ q.val Y.1)=φ q • L₁ Y.1 := by
    rw [h₀₁]; exact congrArg Prod.fst (hYq q)
  have hq₂ (q : P) : L₂ (ρ₂ q.val Y.2)=φ q • L₂ Y.2 := by
    rw [h₀₂]; exact congrArg Prod.snd (hYq q)
  refine ⟨φ,(e₁ X')⁻¹ • Y.1,(e₂ X')⁻¹ • Y.2,?_,?_,fun q=>?_,fun q=>?_⟩
  · rw [map_smul,map_smul,h₀₁]
    change (e₁ X')⁻¹*(e₁ X')=1
    exact inv_mul_cancel₀ hX'n.1
  · rw [map_smul,map_smul,h₀₂]
    change (e₂ X')⁻¹*(e₂ X')=1
    exact inv_mul_cancel₀ hX'n.2
  · rw [map_smul,map_smul,hq₁,map_smul,smul_comm]
  · rw [map_smul,map_smul,hq₂,map_smul,smul_comm]

end PairSynthesis

variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
local notation "B₁" => boundedConstituent χ₁ μ S₁
local notation "B₂" => boundedConstituent χ₂ μ S₂
local notation "ρ₁" => boundedConstituentAction χ₁ μ (Nat.succ_pos n) S₁ hS₁
local notation "ρ₂" => boundedConstituentAction χ₂ μ (Nat.succ_pos n) S₂ hS₂

set_option maxHeartbeats 1600000 in
/-- At each infinite place two normalized Whittaker vectors can be
given a single common mirabolic factor, still normalized at the
identity and still satisfying all previous closed conditions. -/
theorem exists_shared_archimedeanPlaceFactor
    (C₁ : ClosedSubmodule ℂ B₁) (C₂ : ClosedSubmodule ℂ B₂)
    (hC₁ : ∀ a : J,∀ x : B₁,x∈C₁→ρ₁ (placeGLEmbed (n+1) v a) x∈C₁)
    (hC₂ : ∀ a : J,∀ x : B₂,x∈C₂→ρ₂ (placeGLEmbed (n+1) v a) x∈C₂)
    (x₁ : B₁) (x₂ : B₂) (hx₁ : x₁∈C₁) (hx₂ : x₂∈C₂)
    (h₁ : boundedWhittakerAt μ χ₁ S₁ 1 x₁=1)
    (h₂ : boundedWhittakerAt μ χ₂ S₂ 1 x₂=1) :
    ∃ (φ : P→ℂ) (y₁ : B₁) (y₂ : B₂),
      y₁∈C₁ ∧ y₂∈C₂ ∧
      boundedWhittakerAt μ χ₁ S₁ 1 y₁=1 ∧ boundedWhittakerAt μ χ₂ S₂ 1 y₂=1 ∧
      y₁∈whittakerPlaceFactorClosed μ χ₁ S₁ v φ ∧
      y₂∈whittakerPlaceFactorClosed μ χ₂ S₂ v φ := by
  letI : NormedAddCommGroup (boundedCusp (n+1) K) := (boundedCusp (n+1) K).normedAddCommGroup
  letI : NormedAddCommGroup B₁ := (boundedConstituent χ₁ μ S₁).normedAddCommGroup
  letI : NormedAddCommGroup B₂ := (boundedConstituent χ₂ μ S₂).normedAddCommGroup
  letI : NormedAddCommGroup C₁ := C₁.normedAddCommGroup
  letI : NormedAddCommGroup C₂ := C₂.normedAddCommGroup
  letI : NormedSpace ℂ C₁ := C₁.normedSpace
  letI : NormedSpace ℂ C₂ := C₂.normedSpace
  letI : CompleteSpace C₁.toSubmodule := C₁.isClosed.completeSpace_coe
  letI : CompleteSpace C₂.toSubmodule := C₂.isClosed.completeSpace_coe
  let σ₁ := boundedLocalClosedAction μ χ₁ S₁ hS₁ v C₁ hC₁
  let σ₂ := boundedLocalClosedAction μ χ₂ S₂ hS₂ v C₂ hC₂
  let T := OutsidePlace (n:=n) v
  let L₁ : C₁→L[ℂ](T→ᵇℂ) := (boundedWhittakerOutside μ χ₁ S₁ v).comp C₁.toSubmodule.subtypeL
  let L₂ : C₂→L[ℂ](T→ᵇℂ) := (boundedWhittakerOutside μ χ₂ S₂ v).comp C₂.toSubmodule.subtypeL
  let ℓ := BoundedContinuousFunction.evalCLM (β:=ℂ) ℂ (⟨1,map_one _⟩ : T)
  have hL₁ (u : Gn.N (n+1) Fv) (z : C₁) :
      L₁ (σ₁ u.val z)=(Place.inf w).psi (globalSimpleRootSum u) • L₁ z :=
    boundedWhittakerOutside_unipotent μ χ₁ S₁ hS₁ v u z.val
  have hL₂ (u : Gn.N (n+1) Fv) (z : C₂) :
      L₂ (σ₂ u.val z)=(Place.inf w).psi (globalSimpleRootSum u) • L₂ z :=
    boundedWhittakerOutside_unipotent μ χ₂ S₂ hS₂ v u z.val
  obtain ⟨φ,y₁,y₂,hy₁,hy₂,hF₁,hF₂⟩ := exists_common_archimedean_factor w σ₁ σ₂
    (boundedLocalClosedAction_continuous μ χ₁ S₁ hS₁ v C₁ hC₁)
    (boundedLocalClosedAction_continuous μ χ₂ S₂ hS₂ v C₂ hC₂)
    (norm_boundedLocalClosedAction μ χ₁ S₁ hS₁ v C₁ hC₁)
    (norm_boundedLocalClosedAction μ χ₂ S₂ hS₂ v C₂ hC₂)
    L₁ L₂ ℓ ℓ hL₁ hL₂ ⟨x₁,hx₁⟩ ⟨x₂,hx₂⟩ h₁ h₂
  refine ⟨φ,y₁.val,y₂.val,y₁.prop,y₂.prop,hy₁,hy₂,?_,?_⟩
  · apply (mem_whittakerPlaceFactorClosed_iff μ χ₁ S₁ v φ _).mpr
    intro g hg q
    have h := congrArg (fun b : T→ᵇℂ=>b ⟨g,hg⟩) (hF₁ q)
    change boundedWhittakerAt μ χ₁ S₁ g (ρ₁ (placeGLEmbed (n+1) v q.val) y₁.val)=
      φ q * boundedWhittakerAt μ χ₁ S₁ g y₁.val at h
    rwa [boundedWhittakerAt_translate] at h
  · apply (mem_whittakerPlaceFactorClosed_iff μ χ₂ S₂ v φ _).mpr
    intro g hg q
    have h := congrArg (fun b : T→ᵇℂ=>b ⟨g,hg⟩) (hF₂ q)
    change boundedWhittakerAt μ χ₂ S₂ g (ρ₂ (placeGLEmbed (n+1) v q.val) y₂.val)=
      φ q * boundedWhittakerAt μ χ₂ S₂ g y₂.val at h
    rwa [boundedWhittakerAt_translate] at h

end TruthMines.Core.NumberTheory.Automorphic.Global
end
