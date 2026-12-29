/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalDeterminantTwist
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.EulerProductAndSchur
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSummand
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.FullCenterCharacter
public import TruthMines.Core.NumberTheory.Automorphic.Global.IntrinsicSatakeTwist
import TruthMines.Core.NumberTheory.Arith.CFT.HeckeFinite

/-! The finite-order twist of a genuine irreducible cusp constituent and
its actual local Satake parameters. -/
@[expose] public noncomputable section
set_option autoImplicit false
open NumberField Matrix
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : MeasureTheory.Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle) (η : CFT.Hecke K)
local notation "V" => cuspHilbert μ
local notation "U" => heckeDetTwistCusp μ η
local notation "T" => LinearIsometryEquiv.toContinuousLinearEquiv (heckeDetTwistCusp μ η)
local notation "ρ" => cuspHilbertAction μ (Nat.succ_pos n) χ

/-- The image is a closed subspace of the same actual cusp Hilbert space. -/
def heckeDetTwistConstituent (S : ClosedSubmodule ℂ V) : ClosedSubmodule ℂ V :=
  S.mapEquiv T

set_option maxHeartbeats 600000 in
@[simp] theorem heckeDetTwistConstituent_one (S : ClosedSubmodule ℂ V) :
    heckeDetTwistConstituent μ (1:CFT.Hecke K) S=S := by
  apply le_antisymm
  · intro x hx
    have h := (ClosedSubmodule.mem_mapEquiv_iff
      (heckeDetTwistCusp μ (1:CFT.Hecke K)).toContinuousLinearEquiv S x).mp hx
    have he : (heckeDetTwistCusp μ (1:CFT.Hecke K)).symm x=x := by
      apply (heckeDetTwistCusp μ (1:CFT.Hecke K)).injective
      simp
    change (heckeDetTwistCusp μ (1:CFT.Hecke K)).symm x ∈ S at h
    rwa [he] at h
  · intro x hx
    have h := (ClosedSubmodule.mem_mapEquiv_iff'
      (heckeDetTwistCusp μ (1:CFT.Hecke K)).toContinuousLinearEquiv S x).mpr hx
    change heckeDetTwistCusp μ (1:CFT.Hecke K) x ∈ heckeDetTwistConstituent μ 1 S at h
    rwa [heckeDetTwistCusp_one] at h

theorem heckeDetTwistConstituent_invariant (S : ClosedSubmodule ℂ V)
    (hS : IsClosedInvariant ρ S) : IsClosedInvariant ρ (heckeDetTwistConstituent μ η S) := by
  intro g x hx
  let y := (U).symm x
  have hy : y∈S := (ClosedSubmodule.mem_mapEquiv_iff T S x).mp hx
  have he : x=U y := ((U).apply_symm_apply x).symm
  rw [he,cuspHilbertAction_heckeDetTwistCusp]
  apply (heckeDetTwistConstituent μ η S).smul_mem
  exact (ClosedSubmodule.mem_mapEquiv_iff' T S _).mpr (hS g y hy)

theorem heckeDetTwistConstituent_ne_bot (S : ClosedSubmodule ℂ V) (hS : S≠⊥) :
    heckeDetTwistConstituent μ η S≠⊥ := by
  intro h
  apply hS
  exact (ClosedSubmodule.mapEquiv T).injective (h.trans (ClosedSubmodule.mapEquiv_bot_eq_bot T).symm)

private theorem minimal_map_of_scalar_intertwining {G E : Type*}
    [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ₀ : G→*(E→L[ℂ]E)) (J : E≃ₗᵢ[ℂ]E) (c : G→ℂ)
    (hc : ∀ g,c g≠0) (hJ : ∀ g x,ρ₀ g (J x)=c g • J (ρ₀ g x))
    (S₀ : ClosedSubmodule ℂ E)
    (hmin : ∀ A : ClosedSubmodule ℂ E,IsClosedInvariant ρ₀ A→A≤S₀→A≠⊥→A=S₀) :
    ∀ A : ClosedSubmodule ℂ E,IsClosedInvariant ρ₀ A→
      A≤S₀.mapEquiv J.toContinuousLinearEquiv→A≠⊥→A=S₀.mapEquiv J.toContinuousLinearEquiv := by
  intro A hA hAS hA₀
  let T₀ := J.toContinuousLinearEquiv
  let B := A.mapEquiv T₀.symm
  have hB (x : E) : x∈B ↔ J x∈A := by
    change x∈A.mapEquiv T₀.symm ↔ T₀ x∈A
    simpa only [ContinuousLinearEquiv.symm_symm] using (ClosedSubmodule.mem_mapEquiv_iff T₀.symm A x)
  have hBi : IsClosedInvariant ρ₀ B := by
    intro g x hx
    have hg := hA g (J x) ((hB x).mp hx)
    rw [hJ] at hg
    apply (hB _).mpr
    have hh := A.smul_mem (c g)⁻¹ hg
    rwa [smul_smul,inv_mul_cancel₀ (hc g),one_smul] at hh
  have hBS : B≤S₀ := by
    intro x hx
    have hUx : J x ∈ S₀.mapEquiv T₀ := hAS ((hB x).mp hx)
    exact (ClosedSubmodule.mem_mapEquiv_iff' T₀ S₀ x).mp hUx
  have hB₀ : B≠⊥ := by
    intro he
    apply hA₀
    exact (ClosedSubmodule.mapEquiv T₀.symm).injective
      (he.trans (ClosedSubmodule.mapEquiv_bot_eq_bot T₀.symm).symm)
  have he := hmin B hBi hBS hB₀
  have hE := congrArg (ClosedSubmodule.mapEquiv T₀) he
  change (ClosedSubmodule.mapEquiv T₀) ((ClosedSubmodule.mapEquiv T₀).symm A)=_ at hE
  rw [Equiv.apply_symm_apply] at hE
  exact hE

theorem heckeDetTwistConstituent_minimal (S : ClosedSubmodule ℂ V)
    (hmin : ∀ A : ClosedSubmodule ℂ V,IsClosedInvariant ρ A→A≤S→A≠⊥→A=S) :
    ∀ A : ClosedSubmodule ℂ V,IsClosedInvariant ρ A→
      A≤heckeDetTwistConstituent μ η S→A≠⊥→A=heckeDetTwistConstituent μ η S := by
  exact minimal_map_of_scalar_intertwining (E:=V) ρ (U)
    (fun g => (heckeDetCharacter (n+1) η g : ℂ))
    (fun g => Units.ne_zero _) (cuspHilbertAction_heckeDetTwistCusp μ η (Nat.succ_pos n) χ) S hmin

/-- The actual unitary map to the twisted constituent, with no new abstract
choice of representation. -/
def heckeDetTwistConstituentEquiv (S : ClosedSubmodule ℂ V) :
    S ≃ₗᵢ[ℂ] heckeDetTwistConstituent μ η S :=
  (U).submoduleMap S.toSubmodule

set_option maxHeartbeats 600000 in
theorem heckeDetTwistConstituent_intertwines (S : ClosedSubmodule ℂ V)
    (hS : IsClosedInvariant ρ S) (g : AdelicGL (n+1) K) (x : S) :
    heckeDetTwistConstituentEquiv μ η S
      (Spherical.twistHilbertAction (cuspidalSummandAction μ χ S hS)
        (heckeDetCharacter (n+1) η) g x)=
    cuspidalSummandAction μ χ (heckeDetTwistConstituent μ η S)
      (heckeDetTwistConstituent_invariant μ χ η S hS) g (heckeDetTwistConstituentEquiv μ η S x) := by
  apply Subtype.ext
  change U ((heckeDetCharacter (n+1) η g : ℂ) • ρ g x.val)=ρ g (U x.val)
  exact (map_smul (U) (heckeDetCharacter (n+1) η g : ℂ) (ρ g x.val)).trans
    (cuspHilbertAction_heckeDetTwistCusp μ η (Nat.succ_pos n) χ g x.val).symm

/-- At a place unramified for the finite-order twisting character, the
intrinsic Satake multiset of the actual twisted irreducible constituent is
the corresponding global Hecke twist. -/
theorem heckeDetTwistConstituent_satake (S : ClosedSubmodule ℂ V)
    (hS : IsClosedInvariant ρ S) (v : FinPlace K) (hη : η.Unramified v)
    (a : SatakeParameter (n+1))
    (ha : Spherical.IsAdelicSatakeParameter (E:=S) (cuspidalSummandAction μ χ S hS) v a) :
    Spherical.IsAdelicSatakeParameter (E:=heckeDetTwistConstituent μ η S) (cuspidalSummandAction μ χ (heckeDetTwistConstituent μ η S)
      (heckeDetTwistConstituent_invariant μ χ η S hS)) v (a.twistHecke η v hη) := by
  letI : CompleteSpace S := S.isClosed.completeSpace_coe
  letI : CompleteSpace (heckeDetTwistConstituent μ η S) := (heckeDetTwistConstituent μ η S).isClosed.completeSpace_coe
  exact (adelicSatake_iff_of_unitaryEquiv
    (heckeDetTwistConstituentEquiv μ η S)
    (heckeDetTwistConstituent_intertwines μ χ η S hS) v _).mp (ha.detTwist η hη)
/-- Finite order Hecke values viewed as the corresponding circle character. -/
def heckeCircle (η : CFT.Hecke K) : Idele K→*Circle where
  toFun t := ⟨(η t:ℂ),by
    simp [Submonoid.unitSphere, CFT.Hecke.norm_coe_apply]⟩
  map_one' := by apply Circle.ext; change (η 1:ℂ)=1; simp
  map_mul' x y := by
    apply Circle.ext
    change (η (x*y):ℂ)=(η x:ℂ)*(η y:ℂ)
    simp

theorem heckeDetCharacter_scalar (η : CFT.Hecke K) (t : Idele K) :
    (heckeDetCharacter (n+1) η (scalarAdelicGL (n+1) t):ℂ)=(η t:ℂ)^(n+1) := by
  change (η (Idele.unitsEquiv.symm (GeneralLinearGroup.det (scalarAdelicGL (n+1) t))):ℂ)=_
  rw [show GeneralLinearGroup.det (scalarAdelicGL (n+1) t)=
      Idele.unitsEquiv t^(n+1) by simp [scalarAdelicGL,Gn.det_scalar],
    map_pow,Idele.unitsEquiv.symm_apply_apply,map_pow]
  norm_cast

private theorem centralAction_of_scalar_intertwining {G C E₁ E₂ : Type*}
    [Group G] [Group C] [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (π₁ : G→*(E₁→L[ℂ]E₁)) (π₂ : G→*(E₂→L[ℂ]E₂)) (J : E₁≃ₗᵢ[ℂ]E₂)
    (c : G→ℂ) (hJ : ∀ g x,J (c g • π₁ g x)=π₂ g (J x))
    (j : C→*G) (ω₁ ω₂ : C→*Circle)
    (hω : HasCentralAction π₁ j ω₁)
    (hc : ∀ t,c (j t)*(ω₁ t:ℂ)=(ω₂ t:ℂ)) : HasCentralAction π₂ j ω₂ := by
  intro t x
  obtain ⟨y,rfl⟩ := J.surjective x
  rw [←hJ,hω,smul_smul,hc,map_smul]

set_option maxHeartbeats 350000 in
/-- The actual scalar action on the twisted cusp summand is the old full
central character times the rank-th power of the twisting Hecke character. -/
theorem heckeDetTwistConstituent_fullCenter (S : ClosedSubmodule ℂ V)
    (hS : IsClosedInvariant ρ S) (ω : Idele K→*Circle)
    (hω : HasCentralAction (E:=S) (cuspidalSummandAction μ χ S hS) (scalarAdelicGL (n+1)) ω) :
    HasCentralAction (E:=heckeDetTwistConstituent μ η S)
      (cuspidalSummandAction μ χ (heckeDetTwistConstituent μ η S)
        (heckeDetTwistConstituent_invariant μ χ η S hS))
      (scalarAdelicGL (n+1)) (heckeCircle η^(n+1)*ω) := by
  let S' := heckeDetTwistConstituent μ η S
  let π₁ : AdelicGL (n+1) K→*(S→L[ℂ]S) := cuspidalSummandAction μ χ S hS
  let π₂ : AdelicGL (n+1) K→*(S'→L[ℂ]S') :=
    cuspidalSummandAction μ χ S' (heckeDetTwistConstituent_invariant μ χ η S hS)
  let J : S≃ₗᵢ[ℂ]S' := heckeDetTwistConstituentEquiv μ η S
  let c (g : AdelicGL (n+1) K) : ℂ := (heckeDetCharacter (n+1) η g:ℂ)
  have hJ (g : AdelicGL (n+1) K) (x : S) : J (c g • π₁ g x)=π₂ g (J x) := by
    exact heckeDetTwistConstituent_intertwines μ χ η S hS g x
  have hc (t : Idele K) : c (scalarAdelicGL (n+1) t)*(ω t:ℂ)=
      ((heckeCircle η^(n+1)*ω) t:ℂ) := by
    dsimp [c]
    rw [heckeDetCharacter_scalar]
    rfl
  exact @centralAction_of_scalar_intertwining (AdelicGL (n+1) K) (Idele K) S S'
    inferInstance inferInstance
    (inferInstance : NormedAddCommGroup S) (inferInstance : InnerProductSpace ℂ S)
    (inferInstance : NormedAddCommGroup S') (inferInstance : InnerProductSpace ℂ S')
    π₁ π₂ J c hJ (scalarAdelicGL (n+1)) ω _ hω hc

end TruthMines.Core.NumberTheory.Automorphic.Global
