/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CompressedCharacter
public import Mathlib.Analysis.Complex.Circle

/-! # Central characters of actual irreducible unitary representations -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 150000
open scoped InnerProductSpace Classical
open Topology
namespace TruthMines.Core.NumberTheory.Automorphic.Global

section Abstract
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [Nontrivial E]

/-- Schur's lemma on the original Hilbert space, using the existing genuine
compression theorem on the full subspace. -/
theorem hilbert_eq_scalar_of_irreducible
    (ρ : G→*(E→L[ℂ] E)) (hu : ∀ g,(ρ g).adjoint=ρ g⁻¹)
    (hirr : ∀ x : E,x≠0→
      (Submodule.span ℂ (Set.range fun g : G=>ρ g x)).topologicalClosure=⊤)
    (a : E→L[ℂ] E) (hc : ∀ g,Commute a (ρ g)) :
    ∃ z : ℂ,∀ x : E,a x=z•x := by
  let F : Submodule ℂ E := ⊤
  have : CompleteSpace F := by
    change CompleteSpace (⊤ : Submodule ℂ E)
    exact (Submodule.top_coe (R:=ℂ) (M:=E) ▸ isClosed_univ).completeSpace_coe
  have : Nontrivial F := by
    obtain ⟨x,hx⟩ := exists_ne (0:E)
    exact ⟨⟨x,trivial⟩,⟨0,trivial⟩,fun h=>hx (congrArg Subtype.val h)⟩
  let aF : F→L[ℂ] F:=F.orthogonalProjectionOnto.comp (a.comp F.subtypeL)
  have hv (x : F) : (aF x:E)=a x.val :=
    congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K:=F) ⟨a x.val,trivial⟩)
  have hρ (g : G) (x : F) : (orbitCompression ρ F g x:E)=ρ g x.val :=
    congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K:=F) ⟨ρ g x.val,trivial⟩)
  have hcomm (g : G) : Commute aF (orbitCompression ρ F g) := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change (aF (orbitCompression ρ F g x):E)=(orbitCompression ρ F g (aF x):E)
    rw [hv,hρ,hρ,hv]
    exact DFunLike.congr_fun (hc g).eq x.val
  obtain ⟨z,hz⟩ := compressed_eq_scalar ρ hu F hirr aF hcomm
  refine ⟨z,fun x=>?_⟩
  have hh := congrArg (fun y : F=>(y:E))
    (DFunLike.congr_fun hz ⟨x,trivial⟩)
  rw [hv] at hh
  exact hh

/-- Scalar action through a specified unitary character of a subgroup. -/
def HasCentralAction {C : Type*} [Group C] (ρ : G→*(E→L[ℂ] E))
    (j : C→*G) (ω : C→*Circle) : Prop :=
  ∀ c x,ρ (j c) x=(ω c:ℂ)•x

/-- A central subgroup acting in an irreducible strongly continuous
unitary representation acts by a genuine continuous circle-valued character. -/
theorem exists_continuous_centralCharacter
    {C : Type*} [Group C] [TopologicalSpace C] [TopologicalSpace G]
    (ρ : G→*(E→L[ℂ] E)) (hu : ∀ g,(ρ g).adjoint=ρ g⁻¹)
    (hcρ : ∀ x : E,Continuous fun g=>ρ g x)
    (hirr : ∀ x : E,x≠0→
      (Submodule.span ℂ (Set.range fun g : G=>ρ g x)).topologicalClosure=⊤)
    (j : C→*G) (hj : Continuous j) (hcenter : ∀ c g,Commute (j c) g) :
    ∃ ω : C→*Circle,Continuous ω ∧ HasCentralAction ρ j ω := by
  classical
  choose z hz using fun c=>hilbert_eq_scalar_of_irreducible ρ hu hirr
    (ρ (j c)) (fun g=>(hcenter c g).map ρ)
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  have hnorm (g : G) : ‖ρ g x‖=‖x‖ :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (ρ g)).mpr (by
      rw [hu]; change ρ g⁻¹ * ρ g=1
      rw [←map_mul,inv_mul_cancel,map_one]) x
  have hzNorm (c : C) : ‖z c‖=1 := by
    have h := hnorm (j c)
    rw [hz,norm_smul] at h
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) (h.trans (one_mul _).symm)
  have z1 : z 1=1 := by
    apply smul_left_injective ℂ hx
    change z 1•x=(1:ℂ)•x
    rw [←hz,map_one,map_one]; simp
  have zm (a b : C) : z (a*b)=z a*z b := by
    apply smul_left_injective ℂ hx
    change z (a*b)•x=(z a*z b)•x
    rw [←hz,map_mul,map_mul]
    change ρ (j a) (ρ (j b) x)=(z a*z b)•x
    rw [hz b,hz a,mul_smul]
  let ω : C→*Circle := {
    toFun c:=⟨z c,mem_sphere_zero_iff_norm.mpr (hzNorm c)⟩
    map_one':=Circle.ext z1
    map_mul' a b:=Circle.ext (zm a b) }
  have hzc : Continuous z := by
    have hformula (c : C) : z c=⟪x,ρ (j c) x⟫_ℂ/⟪x,x⟫_ℂ := by
      rw [hz,inner_smul_right,mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr hx)]
    rw [show z=(fun c=>⟪x,ρ (j c) x⟫_ℂ/⟪x,x⟫_ℂ) from funext hformula]
    exact (continuous_const.inner ((hcρ x).comp hj)).div_const _
  exact ⟨ω,hzc.subtype_mk _,hz⟩

end Abstract
end TruthMines.Core.NumberTheory.Automorphic.Global
end
