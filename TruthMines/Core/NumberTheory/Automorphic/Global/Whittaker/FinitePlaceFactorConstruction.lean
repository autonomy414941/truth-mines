/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.WhittakerPlaceFactors

/-! # Common finite-place factor in the actual bounded cusp constituent

Realize a common normalized compact local test in the actual bounded constituents.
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
open TruthMines.Core.NumberTheory.Automorphic.Spherical
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "P" => mirabolicSubgroup (n+1) Fv

/-- The normalized finite-place test has value one at the identity of
the actual local mirabolic. -/
theorem finiteWhittakerTestMultiplier_one (f : Gn n Fv→ℂ) (hf : f 1=1) :
    finiteWhittakerTestMultiplier v f (1:P)=1 := by
  have ht : mirabolicTopLeft (1:P)=1 := by
    rw [←(mirabolicLevi n Fv).map_one,mirabolicTopLeft_levi]
  let b := (mirabolic_eq_column_mul_levi (1:P)).choose
  have hb := (mirabolic_eq_column_mul_levi (1:P)).choose_spec
  change (1:P)=mirabolicColumn n Fv (Multiplicative.ofAdd b)*
    mirabolicLevi n Fv (mirabolicTopLeft (1:P)) at hb
  rw [ht,map_one,mul_one] at hb
  have hb₀ : b=0 := by
    funext j
    have h := congrArg (fun q : P=>q.val.val j.castSucc (Fin.last n)) hb
    change (1:Matrix (Fin (n+1)) (Fin (n+1)) Fv) j.castSucc (Fin.last n)=
      (mirabolicBlock (1:Gn n Fv) (Matrix.of fun k _=>b k)).val j.castSucc (Fin.last n) at h
    simpa [mirabolicBlock_entry₁₂,Matrix.one_apply,Fin.castSucc_ne_last] using h.symm
  unfold finiteWhittakerTestMultiplier
  change (upperUnipotentWhittakerCharacter v (n+1)
    (mirabolicColumnUnipotent n Fv (Multiplicative.ofAdd b))).val*f (mirabolicTopLeft (1:P))=1
  rw [hb₀,ht,hf,mul_one]
  change (upperUnipotentWhittakerCharacter v (n+1) (mirabolicColumnUnipotent n Fv 1)).val=1
  rw [map_one,map_one,Units.val_one]

variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle) (S : ClosedSubmodule ℂ (cuspHilbert μ))
local notation "B" => boundedConstituent χ μ S
variable (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S)
local notation "ρ" => boundedConstituentAction χ μ (Nat.succ_pos n) S hS
local notation "G" => AdelicGL (n+1) K

set_option maxHeartbeats 1000000 in
/-- Realize any normalized compact local test while preserving closed conditions elsewhere. -/
theorem exists_boundedConstituent_finitePlaceFactor_with_submodule
    (C : ClosedSubmodule ℂ B)
    (hC : ∀ a : FinitePlaceGL (n+1) v,∀ x : B,x∈C→ρ (placeGLEmbed (n+1) (.fin v) a) x∈C)
    (Q : Submodule ℂ B)
    (hQ : ∀ a : FinitePlaceGL (n+1) v,∀ x : B,x∈Q→ρ (placeGLEmbed (n+1) (.fin v) a) x∈Q)
    (hQavg : ∀ L : Subgroup (FinitePlaceGL (n+1) v),∀ hLc : IsCompact (L:Set (FinitePlaceGL (n+1) v)),
      ∀ x∈Q,compactSubgroupOrbitAverage ((ρ).comp (placeGLEmbed (n+1) (.fin v))) L hLc x∈Q)
    (x : B) (hx : x∈C) (hxQ : x∈Q) (hx₁ : boundedWhittakerAt μ χ S 1 x=1)
    (f : Gn n Fv→ℂ) (hf : IsMirabolicCompactTest v f) (hf₁ : f 1=1) :
    ∃ y : B,y∈C ∧ y∈Q ∧ boundedWhittakerAt μ χ S 1 y=1 ∧
      y∈whittakerPlaceFactorClosed μ χ S (.fin v) (finiteWhittakerTestMultiplier v f) ∧
      (∀ᶠ a : FinitePlaceGL (n+1) v in 𝓝 1,ρ (placeGLEmbed (n+1) (.fin v) a) y=y) := by
  let L := boundedWhittakerAt μ χ S 1
  have hnn : {z : B|L z≠0}∈𝓝 x :=
    (isOpen_ne_fun L.continuous continuous_const).mem_nhds (by change L x≠0; rw [hx₁]; exact one_ne_zero)
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp hnn
  letI : TotallyDisconnectedSpace (FinitePlaceGL (n+1) v) := finitePlaceGL_totallyDisconnected (n+1) v
  let τ : FinitePlaceGL (n+1) v→*(B→L[ℂ]B) := (ρ).comp (placeGLEmbed (n+1) (.fin v))
  have hτ (z : B) : Continuous fun g=>τ g z :=
    (boundedConstituentAction_strongContinuous χ μ (Nat.succ_pos n) S hS z).comp
      (continuous_placeGLEmbed (n+1) (.fin v))
  obtain ⟨x',hx's,hxx',hspan,L₀,hL₀,he₀⟩ := exists_compactOpen_average_near_with_average τ hτ
    (finitePlaceIntegralSubgroup (n+1) v) (finitePlaceIntegralSubgroup_isCompact (n+1) v)
    (finitePlaceIntegralSubgroup_isOpen (n+1) v) x hε
  have hx' : x'∈C := hspan C (fun g=>hC g x hx)
  have hx'Q : x'∈Q := he₀.symm ▸ hQavg L₀ hL₀ x hxQ
  have hx'₀ : L x'≠0 := hεsub (by rwa [Metric.mem_ball,dist_eq_norm])
  let z := (L x')⁻¹ • x'
  have hz : z∈C := C.smul_mem _ hx'
  have hzQ : z∈Q := Q.smul_mem _ hx'Q
  have hz₁ : L z=1 := by
    change L ((L x')⁻¹ • x')=1
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hx'₀]
  let σ : Representation ℂ G B := ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp ρ
  let I : B→ₗ[ℂ] cuspidalFunctionSubmodule (n+1) K :=
    boundedCuspToCusp.comp (boundedConstituent χ μ S).toSubmodule.subtype
  have hI (g : G) (y : B) : I (σ g y)=cuspidalRightAction (n+1) K g (I y) := Subtype.ext rfl
  have hx's' : x'∈smoothVectorSpace (σ.comp (placeGLEmbed (n+1) (.fin v))) := hx's
  have hzs : z∈smoothVectorSpace (σ.comp (placeGLEmbed (n+1) (.fin v))) :=
    (smoothVectorSpace _).smul_mem _ hx's'
  obtain ⟨y,hys,hy⟩ := exists_finiteWhittakerMultiplier_in_orbitSpan v σ I hI z hzs f hf
  have hyC : y∈C := by
    apply (Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact hC g z hz) : _≤C.toSubmodule) hys
  have hyQ : y∈Q := (Submodule.span_le.mpr
    (by rintro _ ⟨g,rfl⟩; exact hQ g z hzQ) : _≤Q) hys
  have hyOut (g : G) (hg : adelicGLEval (n+1) (.fin v) g=1) :
      boundedWhittakerAt μ χ S g y=boundedWhittakerAt μ χ S g z := by
    have h := hy (1:P) g hg
    change boundedWhittakerAt μ χ S (placeGLEmbed (n+1) (.fin v) (1:FinitePlaceGL (n+1) v)*g) y =
      finiteWhittakerTestMultiplier v f 1 * boundedWhittakerAt μ χ S g z at h
    rw [map_one,one_mul,finiteWhittakerTestMultiplier_one v f hf₁,one_mul] at h
    exact h
  have hyF : y∈whittakerPlaceFactorClosed μ χ S (.fin v) (finiteWhittakerTestMultiplier v f) := by
    apply (mem_whittakerPlaceFactorClosed_iff μ χ S (.fin v) _ y).mpr
    intro g hg q
    rw [(placeGLEmbed_commutes_of_eval_one (.fin v) g hg q.val).symm.eq]
    have h := hy q g hg
    change boundedWhittakerAt μ χ S (placeGLEmbed (n+1) (.fin v) q.val*g) y =
      finiteWhittakerTestMultiplier v f q * boundedWhittakerAt μ χ S g z at h
    rwa [←hyOut g hg] at h
  have hyS : y∈smoothVectorSpace (σ.comp (placeGLEmbed (n+1) (.fin v))) :=
    (Submodule.span_le.mpr (by
      rintro _ ⟨a,rfl⟩
      exact smoothVector_translate (σ.comp (placeGLEmbed (n+1) (.fin v))) a hzs) :
      _≤smoothVectorSpace (σ.comp (placeGLEmbed (n+1) (.fin v)))) hys
  exact ⟨y,hyC,hyQ,(hyOut 1 (map_one _)).trans hz₁,hyF,hyS⟩

/-- The ordinary bounded case has no additional algebraic regularity condition. -/
theorem exists_boundedConstituent_finitePlaceFactor
    (C : ClosedSubmodule ℂ B)
    (hC : ∀ a : FinitePlaceGL (n+1) v,∀ x : B,x∈C→ρ (placeGLEmbed (n+1) (.fin v) a) x∈C)
    (x : B) (hx : x∈C) (hx₁ : boundedWhittakerAt μ χ S 1 x=1)
    (f : Gn n Fv→ℂ) (hf : IsMirabolicCompactTest v f) (hf₁ : f 1=1) :
    ∃ y : B,y∈C ∧ boundedWhittakerAt μ χ S 1 y=1 ∧
      y∈whittakerPlaceFactorClosed μ χ S (.fin v) (finiteWhittakerTestMultiplier v f) := by
  obtain ⟨y,hy,_,hy₁,hyf,_⟩ :=
    exists_boundedConstituent_finitePlaceFactor_with_submodule v μ χ S hS C hC
      ⊤ (fun _ _ _=>Submodule.mem_top) (fun _ _ _ _=>Submodule.mem_top)
      x hx Submodule.mem_top hx₁ f hf hf₁
  exact ⟨y,hy,hy₁,hyf⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
end
