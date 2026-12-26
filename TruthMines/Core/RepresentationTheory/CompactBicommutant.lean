/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import Mathlib.Order.Zorn

/-! Auxiliary geometric argument for the discrete cuspidal spectrum. In a
unitary representation, a separating compact integrated action admits
nonzero irreducible summands. A finite eigenspace gives the descending-chain
argument; the group need not be compact. -/

@[expose] public noncomputable section
set_option autoImplicit false
open ContinuousLinearMap Module Set
open scoped Classical InnerProductSpace
namespace TruthMines.Core.RepresentationTheory

variable {G E : Type*} [Group G] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A closed subspace stable under every member of the actual representation. -/
def IsClosedInvariant (ρ : G →* (E →L[ℂ] E)) (S : ClosedSubmodule ℂ E) : Prop :=
  ∀ g x, x∈S → ρ g x∈S

omit [CompleteSpace E] in
private theorem invariant_inf (ρ : G →* (E →L[ℂ] E)) {S T : ClosedSubmodule ℂ E}
    (hS : IsClosedInvariant ρ S) (hT : IsClosedInvariant ρ T) : IsClosedInvariant ρ (S⊓T) := by
  intro g x hx
  exact ⟨hS g x hx.1,hT g x hx.2⟩

private theorem invariant_orthogonal (ρ : G →* (E →L[ℂ] E))
    (hu : ∀ g,(ρ g).adjoint=ρ g⁻¹) {S : ClosedSubmodule ℂ E} (hS : IsClosedInvariant ρ S) :
    IsClosedInvariant ρ Sᗮ := by
  intro g x hx
  rw [ClosedSubmodule.mem_orthogonal] at hx ⊢
  intro y hy
  rw [←ContinuousLinearMap.adjoint_inner_left,hu]
  exact hx _ (hS g⁻¹ y hy)

omit [CompleteSpace E] in
private theorem chain_meets_finite (ρ : G →* (E →L[ℂ] E))
    (W : ClosedSubmodule ℂ E) (V : Submodule ℂ E) [FiniteDimensional ℂ V]
    (c : Set (ClosedSubmodule ℂ E))
    (hc : IsChain (· ≥ ·) c) (hne : c.Nonempty)
    (hp : ∀ S∈c,IsClosedInvariant ρ S ∧ S≤W ∧ ∃ x∈S,x∈V ∧ x≠0) :
    IsClosedInvariant ρ (sInf c) ∧ sInf c≤W ∧ ∃ x∈sInf c,x∈V ∧ x≠0 := by
  classical
  let d (S : ClosedSubmodule ℂ E) := Module.finrank ℂ (S.toSubmodule⊓V : Submodule ℂ E)
  have hmin : ∃ k : ℕ,∃ S∈c,d S=k := by
    obtain ⟨S,hS⟩ := hne
    exact ⟨d S,S,hS,rfl⟩
  obtain ⟨S₀,hS₀,hd₀⟩ := Nat.find_spec hmin
  obtain ⟨x,hxS,hxV,hx₀⟩ := (hp S₀ hS₀).2.2
  refine ⟨?_, (sInf_le hS₀).trans (hp S₀ hS₀).2.1, x, ?_, hxV, hx₀⟩
  · intro g y hy
    rw [ClosedSubmodule.mem_sInf] at hy ⊢
    exact fun S hS=>(hp S hS).1 g y (hy S hS)
  · rw [ClosedSubmodule.mem_sInf]
    intro S hS
    rcases hc.total hS₀ hS with h|h
    · have hle : S.toSubmodule⊓V ≤ S₀.toSubmodule⊓V := inf_le_inf h le_rfl
      have hd : d S₀≤d S := by
        rw [hd₀]
        exact Nat.find_min' hmin ⟨S,hS,rfl⟩
      have he := Submodule.eq_of_le_of_finrank_le hle hd
      have hx : x∈S₀.toSubmodule⊓V := ⟨hxS,hxV⟩
      rw [←he] at hx
      exact hx.1
    · exact h hxS

/-- Inside an invariant closed W, if a finite eigenspace of a projection-
commuting operator has a nonzero vector in W, then W contains a nonzero
minimal closed invariant subspace. This proof uses the finite eigenspace
to bound descending chains, not finite dimension of W. -/
private theorem minimal_invariant_of_finite_eigenspace
    (ρ : G →* (E →L[ℂ] E)) (hu : ∀ g,(ρ g).adjoint=ρ g⁻¹)
    (W : ClosedSubmodule ℂ E) (hW : IsClosedInvariant ρ W)
    (A : E →L[ℂ] E) (eigenvalue : ℂ)
    [FiniteDimensional ℂ (Module.End.eigenspace A.toLinearMap eigenvalue)]
    (hA : ∀ S : ClosedSubmodule ℂ E,IsClosedInvariant ρ S →
      ∀ x,S.toSubmodule.starProjection (A x)=A (S.toSubmodule.starProjection x))
    (hne : ∃ x∈W,x∈Module.End.eigenspace A.toLinearMap eigenvalue ∧ x≠0) :
    ∃ L : ClosedSubmodule ℂ E,IsClosedInvariant ρ L ∧ L≤W ∧ L≠⊥ ∧
      ∀ S : ClosedSubmodule ℂ E,IsClosedInvariant ρ S → S≤L → S≠⊥ → S=L := by
  classical
  let V := Module.End.eigenspace A.toLinearMap eigenvalue
  let C : Set (ClosedSubmodule ℂ E) :=
    {S | IsClosedInvariant ρ S ∧ S≤W ∧ ∃ x∈S,x∈V ∧ x≠0}
  have hWC : W∈C := ⟨hW,le_rfl,hne⟩
  obtain ⟨L,hL,hmin⟩ := zorn_ge₀ C (fun c hcs hc=> by
    by_cases hne' : c.Nonempty
    · exact ⟨sInf c,chain_meets_finite ρ W V c hc hne' (fun S hS=>hcs hS),
        fun S hS=>sInf_le hS⟩
    · exact ⟨W,hWC,fun S hS=>(hne' ⟨S,hS⟩).elim⟩)
  obtain ⟨hLi,hLW,x,hxL,hxv,hx₀⟩ := hL
  refine ⟨L,hLi,hLW,fun he =>hx₀ (by simpa [he] using hxL),?_⟩
  intro S hSi hSL hS₀
  let y := S.toSubmodule.starProjection x
  have hyS : y∈S := S.toSubmodule.starProjection_apply_mem x
  have hyV : y∈V := by
    have h := hA S hSi x
    change x∈Module.End.eigenspace A.toLinearMap eigenvalue at hxv
    change y∈Module.End.eigenspace A.toLinearMap eigenvalue
    rw [Module.End.mem_eigenspace_iff] at hxv ⊢
    change A x=eigenvalue • x at hxv
    change A y=eigenvalue • y
    rw [hxv,map_smul] at h
    exact h.symm
  by_cases h0 : y=0
  · let T := L⊓Sᗮ
    have hxT : x∈T := ⟨hxL, S.toSubmodule.starProjection_apply_eq_zero_iff.mp h0⟩
    have hTC : T∈C := ⟨invariant_inf ρ hLi (invariant_orthogonal ρ hu hSi),
      inf_le_left.trans hLW,x,hxT,hxv,hx₀⟩
    have hLT : L≤T := hmin hTC inf_le_left
    have horth : S≤Sᗮ := fun z hz=>(hLT (hSL hz)).2
    have hbot : S=⊥ := by
      exact (inf_eq_left.mpr horth).symm.trans S.inf_orthogonal_eq_bot
    exact (hS₀ hbot).elim
  · exact le_antisymm hSL (hmin ⟨hSi,hSL.trans hLW,y,hyS,hyV,h0⟩ hSL)


private theorem projection_commute_adjoint_comp (T : E→L[ℂ]E)
    (S : ClosedSubmodule ℂ E)
    (h : ∀ z,S.toSubmodule.starProjection (T z)=T (S.toSubmodule.starProjection z)) (z : E) :
    S.toSubmodule.starProjection (T.adjoint (T z))=
      T.adjoint (T (S.toSubmodule.starProjection z)) := by
  let P := S.toSubmodule.starProjection
  have hh : P.comp T=T.comp P := ContinuousLinearMap.ext h
  have hP : P.adjoint=P := isSelfAdjoint_starProjection S.toSubmodule
  have hadj := congrArg (fun L : E→L[ℂ]E=>L.adjoint) hh
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,hP] at hadj
  have he (w : E) : P (T.adjoint w)=T.adjoint (P w) :=
    (DFunLike.congr_fun hadj w).symm
  rw [←h z]
  exact he (T z)

private theorem invariant_nonzero_eigen_of_compact
    {ι : Type*} (ρ : G→* (E→L[ℂ]E))
    (T : ι→E→L[ℂ]E) (hT : ∀ i,IsCompactOperator (T i))
    (hsep : ∀ x : E,x≠0→∃ i,T i x≠0)
    (hcomm : ∀ i (S : ClosedSubmodule ℂ E),IsClosedInvariant ρ S →
      ∀ x,S.toSubmodule.starProjection (T i x)=T i (S.toSubmodule.starProjection x))
    (W : ClosedSubmodule ℂ E) (hW : IsClosedInvariant ρ W) (hW₀ : W≠⊥) :
    ∃ i : ι,∃ e : ℂ,e≠0 ∧
      (∃ y∈W,y∈Module.End.eigenspace ((T i).adjoint.comp (T i)).toLinearMap e ∧ y≠0) := by
  classical
  obtain ⟨x,hx,hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show W.toSubmodule≠⊥ from fun h=>hW₀ (ClosedSubmodule.toSubmodule_injective h))
  obtain ⟨i,hi⟩ := hsep x hx₀
  let A : E→L[ℂ] E := (T i).adjoint.comp (T i)
  have hAc : IsCompactOperator A := (hT i).clm_comp (T i).adjoint
  have hAs : A.IsSymmetric :=
    (IsSelfAdjoint.star_mul_self (T i)).isSymmetric
  have hAcomm (S : ClosedSubmodule ℂ E) (hS : IsClosedInvariant ρ S) (z : E) :
      S.toSubmodule.starProjection (A z)=A (S.toSubmodule.starProjection z) := by
    exact projection_commute_adjoint_comp (T i) S (hcomm i S hS) z
  let : CompleteSpace W.toSubmodule := W.isClosed.completeSpace_coe
  have hAW (z : E) (hz : z∈W.toSubmodule) : A z∈W.toSubmodule := by
    apply (W.toSubmodule.starProjection_eq_self_iff).mp
    rw [hAcomm W hW,W.toSubmodule.starProjection_eq_self_iff.mpr hz]
  let AW : W.toSubmodule→L[ℂ] W.toSubmodule := A.restrict hAW
  have hAWc : IsCompactOperator AW := hAc.restrict' hAW
  have hAWs : AW.IsSymmetric := hAs.restrict_invariant hAW
  have hAW₀ : AW≠0 := by
    intro he
    have hAx : A x=0 := by
      have h := DFunLike.congr_fun he (⟨x,hx⟩ : W.toSubmodule)
      exact congrArg Subtype.val h
    have hmem : x∈A.ker := hAx
    change x∈((T i).adjoint.comp (T i)).ker at hmem
    rw [ContinuousLinearMap.ker_adjoint_comp_self] at hmem
    exact hi hmem
  have he : ∃ eigenvalue : ℂ,
      Module.End.HasEigenvalue AW.toLinearMap eigenvalue ∧ eigenvalue≠0 := by
    by_contra! h
    exact hAW₀ ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hAWc hAWs).mp h)
  obtain ⟨e,he,he₀⟩ := he
  obtain ⟨y,hy⟩ := he.exists_hasEigenvector
  have hyA : y.val∈Module.End.eigenspace A.toLinearMap e := by
    rw [Module.End.mem_eigenspace_iff]
    exact congrArg Subtype.val hy.apply_eq_smul
  have hy₀ : y.val≠0 := fun h=>hy.2 (Subtype.ext h)
  exact ⟨i,e,he₀,y.val,y.property,hyA,hy₀⟩

private theorem invariant_has_irreducible_of_compact
    {ι : Type*} (ρ : G→* (E→L[ℂ]E)) (hu : ∀ g,(ρ g).adjoint=ρ g⁻¹)
    (T : ι→E→L[ℂ]E) (hT : ∀ i,IsCompactOperator (T i))
    (hsep : ∀ x : E,x≠0→∃ i,T i x≠0)
    (hcomm : ∀ i (S : ClosedSubmodule ℂ E),IsClosedInvariant ρ S →
      ∀ x,S.toSubmodule.starProjection (T i x)=T i (S.toSubmodule.starProjection x))
    (W : ClosedSubmodule ℂ E) (hW : IsClosedInvariant ρ W) (hW₀ : W≠⊥) :
    ∃ L : ClosedSubmodule ℂ E,IsClosedInvariant ρ L ∧ L≤W ∧ L≠⊥ ∧
      ∀ S : ClosedSubmodule ℂ E,IsClosedInvariant ρ S → S≤L → S≠⊥ → S=L := by
  obtain ⟨i,e,he,hy⟩ := invariant_nonzero_eigen_of_compact ρ T hT hsep hcomm W hW hW₀
  let A : E→L[ℂ]E := (T i).adjoint.comp (T i)
  let : FiniteDimensional ℂ (Module.End.eigenspace A.toLinearMap e) :=
    ContinuousLinearMap.finite_dimensional_eigenspace ((hT i).clm_comp (T i).adjoint) e he
  exact minimal_invariant_of_finite_eigenspace ρ hu W hW A e
    (fun S hS z=>projection_commute_adjoint_comp (T i) S (hcomm i S hS) z) hy


private theorem invariant_hilbertSum_of_compact
    {ι : Type*} (ρ : G→* (E→L[ℂ]E)) (hu : ∀ g,(ρ g).adjoint=ρ g⁻¹)
    (T : ι→E→L[ℂ]E) (hT : ∀ i,IsCompactOperator (T i))
    (hsep : ∀ x : E,x≠0→∃ i,T i x≠0)
    (hcomm : ∀ i (S : ClosedSubmodule ℂ E),IsClosedInvariant ρ S →
      ∀ x,S.toSubmodule.starProjection (T i x)=T i (S.toSubmodule.starProjection x)) :
    ∃ A : Set (ClosedSubmodule ℂ E),
      (∀ S∈A,IsClosedInvariant ρ S ∧ S≠⊥ ∧
        ∀ R : ClosedSubmodule ℂ E,IsClosedInvariant ρ R → R≤S → R≠⊥ → R=S) ∧
      A.Pairwise (fun S R=>S≤Rᗮ) ∧
      IsHilbertSum ℂ (fun i : A=>i.val.toSubmodule)
        (fun i : A=>i.val.toSubmodule.subtypeₗᵢ) := by
  classical
  let irred (S : ClosedSubmodule ℂ E) : Prop :=
    IsClosedInvariant ρ S ∧ S≠⊥ ∧
      ∀ R : ClosedSubmodule ℂ E,IsClosedInvariant ρ R → R≤S → R≠⊥ → R=S
  let F : Set (Set (ClosedSubmodule ℂ E)) :=
    {A | (∀ S∈A,irred S) ∧ A.Pairwise (fun S R=>S≤Rᗮ)}
  obtain ⟨A,hA,hmax⟩ := zorn_subset F (fun c hc hchain=>by
    refine ⟨⋃₀ c,⟨?_,?_⟩,fun s hs=>subset_sUnion_of_mem hs⟩
    · intro S hS
      obtain ⟨B,hB,hSB⟩ := mem_sUnion.mp hS
      exact (hc hB).1 S hSB
    · intro S hS R hR hne
      obtain ⟨B,hB,hSB⟩ := mem_sUnion.mp hS
      obtain ⟨C,hC,hRC⟩ := mem_sUnion.mp hR
      rcases hchain.total hB hC with h|h
      · exact (hc hC).2 (h hSB) hRC hne
      · exact (hc hB).2 hSB (h hRC) hne)
  let W := (sSup A)ᗮ
  have hW : IsClosedInvariant ρ W := by
    intro g x hx
    change x∈(sSup A)ᗮ at hx
    change ρ g x∈(sSup A)ᗮ
    rw [←ClosedSubmodule.sInf_orthogonal] at hx ⊢
    simp only [ClosedSubmodule.mem_iInf] at hx ⊢
    exact fun S hS=>invariant_orthogonal ρ hu ((hA.1 S hS).1) g x (hx S hS)
  have hW₀ : W=⊥ := by
    by_contra hW₀
    obtain ⟨L,hLi,hLW,hL₀,hLmin⟩ :=
      invariant_has_irreducible_of_compact ρ hu T hT hsep hcomm W hW hW₀
    have hLA (S : ClosedSubmodule ℂ E) (hS : S∈A) : L≤Sᗮ :=
      hLW.trans (ClosedSubmodule.orthogonal_le (le_sSup hS))
    have hLnot : L∉A := by
      intro hL
      exact hL₀ ((inf_eq_left.mpr (hLA L hL)).symm.trans L.inf_orthogonal_eq_bot)
    have hAL (S : ClosedSubmodule ℂ E) (hS : S∈A) : S≤Lᗮ := by
      intro x hx
      apply (ClosedSubmodule.mem_orthogonal _ _).mpr
      intro y hy
      exact inner_eq_zero_symm.mp ((ClosedSubmodule.mem_orthogonal _ _).mp (hLA S hS hy) x hx)
    have hnew : insert L A∈F := by
      refine ⟨?_,?_⟩
      · intro S hS
        rcases mem_insert_iff.mp hS with rfl|h
        · exact ⟨hLi,hL₀,hLmin⟩
        · exact hA.1 S h
      · exact hA.2.insert_of_notMem hLnot (fun S hS=>⟨hLA S hS,hAL S hS⟩)
    exact hLnot (hmax hnew (subset_insert L A) (mem_insert L A))
  have htop : sSup A=⊤ := by
    apply ClosedSubmodule.toSubmodule_injective
    apply Submodule.orthogonal_eq_bot_iff.mp
    exact congrArg ClosedSubmodule.toSubmodule hW₀
  have htop' : (⨆ i : A,i.val)=⊤ := by
    simpa only [iSup_subtype, sSup_eq_iSup] using htop
  let : ∀ i : A,CompleteSpace i.val.toSubmodule :=
    fun i=>i.val.isClosed.completeSpace_coe
  refine ⟨A,hA.1,hA.2,IsHilbertSum.mkInternal (fun i : A=>i.val.toSubmodule) ?_ ?_⟩
  · intro i j hij x y
    exact Submodule.inner_left_of_mem_orthogonal y.property
      ((hA.2 i.property j.property (fun he=>hij (Subtype.ext he))) x.property)
  · change (⊤ : Submodule ℂ E) ≤ (Submodule.closure (⨆ i : A,i.val.toSubmodule)).toSubmodule
    rw [←ClosedSubmodule.toSubmodule_iSup,htop']
    exact le_rfl


private theorem invariant_projection_commutes (ρ : G→* (E→L[ℂ]E))
    (hu : ∀ g,(ρ g).adjoint=ρ g⁻¹)
    (S : ClosedSubmodule ℂ E) (hS : IsClosedInvariant ρ S) (g : G) (x : E) :
    S.toSubmodule.starProjection (ρ g x)=ρ g (S.toSubmodule.starProjection x) := by
  let P := S.toSubmodule.starProjection
  apply S.toSubmodule.eq_starProjection_of_mem_orthogonal
  · exact hS g (P x) (S.toSubmodule.starProjection_apply_mem x)
  · rw [←map_sub]
    exact invariant_orthogonal ρ hu hS g (x-P x) (S.toSubmodule.sub_starProjection_mem_orthogonal x)

private theorem intertwiner_adjoint_commutes (ρ : G→* (E→L[ℂ]E))
    (hu : ∀ g,(ρ g).adjoint=ρ g⁻¹) (L : E→L[ℂ]E)
    (hL : ∀ g x,L (ρ g x)=ρ g (L x)) (g : G) (x : E) :
    L.adjoint (ρ g x)=ρ g (L.adjoint x) := by
  have he : L.comp (ρ g⁻¹)=(ρ g⁻¹).comp L := ContinuousLinearMap.ext (hL g⁻¹)
  have hh := congrArg (fun f : E→L[ℂ]E=>f.adjoint) he
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,hu,inv_inv] at hh
  exact (DFunLike.congr_fun hh x).symm

private theorem commutes_adjoint_of_adjoint_commutes (L T : E→L[ℂ]E)
    (h : ∀ x,L.adjoint (T x)=T (L.adjoint x)) (x : E) :
    T.adjoint (L x)=L (T.adjoint x) := by
  have hh : L.adjoint.comp T=T.comp L.adjoint := ContinuousLinearMap.ext h
  have ha := congrArg (fun f : E→L[ℂ]E=>f.adjoint) hh
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint] at ha
  exact DFunLike.congr_fun ha x

/-- Isometric equivalence of the actual restricted unitary actions. -/
def InvariantUnitaryEquiv (ρ : G→* (E→L[ℂ]E))
    (S R : ClosedSubmodule ℂ E) : Prop :=
    IsClosedInvariant ρ S ∧ IsClosedInvariant ρ R ∧
    ∃ e : S.toSubmodule ≃ₗᵢ[ℂ] R.toSubmodule,
      ∀ g (x : S.toSubmodule) (hx : ρ g x.val∈S),
        (e ⟨ρ g x.val,hx⟩).val=ρ g (e x).val

private theorem invariant_finite_multiplicity {ι : Type*}
    (ρ : G→* (E→L[ℂ]E)) (hu : ∀ g,(ρ g).adjoint=ρ g⁻¹)
    (T : ι→E→L[ℂ]E) (hT : ∀ i,IsCompactOperator (T i))
    (hsep : ∀ x : E,x≠0→∃ i,T i x≠0)
    (hcomm : ∀ i (L : E→L[ℂ]E),(∀ g x,L (ρ g x)=ρ g (L x)) →
      ∀ x,L (T i x)=T i (L x))
    (W : ClosedSubmodule ℂ E) (hW : IsClosedInvariant ρ W) (hW₀ : W≠⊥)
    (A : Set (ClosedSubmodule ℂ E)) (hA : A.Pairwise (fun S R=>S≤Rᗮ)) :
    {S | S∈A ∧ InvariantUnitaryEquiv ρ W S}.Finite := by
  classical
  obtain ⟨i,elam,helam,y,hyW,hyEig,hy₀⟩ := invariant_nonzero_eigen_of_compact ρ T hT hsep
    (fun i S hS=>hcomm i S.toSubmodule.starProjection (invariant_projection_commutes ρ hu S hS))
    W hW hW₀
  let V := Module.End.eigenspace ((T i).adjoint.comp (T i)).toLinearMap elam
  let : FiniteDimensional ℂ V :=
    ContinuousLinearMap.finite_dimensional_eigenspace ((hT i).clm_comp (T i).adjoint) elam helam
  let B : Set (ClosedSubmodule ℂ E) := {S | S∈A ∧ InvariantUnitaryEquiv ρ W S}
  let z : W.toSubmodule := ⟨y,hyW⟩
  let Q (S : B) := Classical.choose S.property.2.2.2
  have hQ (S : B) := Classical.choose_spec S.property.2.2.2
  let L (S : B) : E→L[ℂ]E :=
    S.val.toSubmodule.subtypeL.comp ((Q S).toContinuousLinearEquiv.toContinuousLinearMap.comp
      W.toSubmodule.orthogonalProjectionOnto)
  have hL (S : B) (g : G) (x : E) : L S (ρ g x)=ρ g (L S x) := by
    let P := W.toSubmodule.orthogonalProjectionOnto
    have he : P (ρ g x)=⟨ρ g (P x).val,hW g _ (P x).property⟩ :=
      Subtype.ext (invariant_projection_commutes ρ hu W hW g x)
    change (Q S (P (ρ g x))).val=ρ g (Q S (P x)).val
    rw [he]
    exact hQ S g (P x) _
  have hLy (S : B) : L S y = (Q S z).val := by
    change (Q S (W.toSubmodule.orthogonalProjectionOnto y)).val = _
    exact congrArg (fun w : W.toSubmodule=>(Q S w).val) (W.toSubmodule.orthogonalProjectionOnto_mem_subspace_eq_self z)
  have hmem (S : B) : L S y∈V := by
    change L S y∈Module.End.eigenspace ((T i).adjoint.comp (T i)).toLinearMap elam
    rw [Module.End.mem_eigenspace_iff]
    have ha' := commutes_adjoint_of_adjoint_commutes (L S) (T i)
      (hcomm i (L S).adjoint (intertwiner_adjoint_commutes ρ hu _ (hL S)))
    have he := Module.End.mem_eigenspace_iff.mp hyEig
    change (T i).adjoint (T i y)=elam • y at he
    change (T i).adjoint (T i (L S y))=elam • L S y
    rw [←hcomm i (L S) (hL S),ha',he,map_smul]
  let v (S : B) : V := (‖y‖⁻¹ : ℂ) • ⟨L S y,hmem S⟩
  have hv : Orthonormal ℂ v := by
    refine ⟨?_,?_⟩
    · intro S
      change ‖(‖y‖⁻¹ : ℂ) • (L S y)‖=1
      rw [norm_smul,hLy]
      change ‖(‖y‖⁻¹ : ℂ)‖ * ‖Q S z‖ = 1
      rw [(Q S).norm_map]
      change ‖(‖y‖⁻¹ : ℂ)‖ * ‖y‖ = 1
      simpa [norm_smul] using (norm_smul_inv_norm (𝕜:=ℂ) hy₀)
    · intro S R hSR
      change ⟪(‖y‖⁻¹ : ℂ) • L S y,(‖y‖⁻¹ : ℂ) • L R y⟫_ℂ=0
      rw [hLy,hLy,inner_smul_left,inner_smul_right]
      have hzero : ⟪(Q S z).val,(Q R z).val⟫_ℂ=0 :=
        Submodule.inner_left_of_mem_orthogonal (Q R z).property
          ((hA S.property.1 R.property.1 (fun he=>hSR (Subtype.ext he))) (Q S z).property)
      simp [hzero]
  let : Finite B := hv.linearIndependent.finite_of_isNoetherian
  exact Set.toFinite B


/-- A unitary action with separating compact operators belonging to the
bicommutant is a Hilbert direct sum of genuine nonzero topologically
irreducible closed subrepresentations, with finite multiplicity of each
unitary equivalence class. The compact operators need not be group
operators and the group need not be compact. -/
theorem discreteHilbertSum_of_compact_bicommutant {ι : Type*}
    (ρ : G→* (E→L[ℂ]E)) (hu : ∀ g,(ρ g).adjoint=ρ g⁻¹)
    (T : ι→E→L[ℂ]E) (hT : ∀ i,IsCompactOperator (T i))
    (hsep : ∀ x : E,x≠0→∃ i,T i x≠0)
    (hcomm : ∀ i (L : E→L[ℂ]E),(∀ g x,L (ρ g x)=ρ g (L x)) →
      ∀ x,L (T i x)=T i (L x)) :
    ∃ A : Set (ClosedSubmodule ℂ E),
      (∀ S∈A,IsClosedInvariant ρ S ∧ S≠⊥ ∧
        ∀ R : ClosedSubmodule ℂ E,IsClosedInvariant ρ R → R≤S → R≠⊥ → R=S) ∧
      IsHilbertSum ℂ (fun i : A=>i.val.toSubmodule)
        (fun i : A=>i.val.toSubmodule.subtypeₗᵢ) ∧
      ∀ W : ClosedSubmodule ℂ E,IsClosedInvariant ρ W → W≠⊥ →
        {S | S∈A ∧ InvariantUnitaryEquiv ρ W S}.Finite := by
  obtain ⟨A,hS,hA,hsum⟩ := invariant_hilbertSum_of_compact ρ hu T hT hsep
    (fun i S hS=>hcomm i S.toSubmodule.starProjection (invariant_projection_commutes ρ hu S hS))
  exact ⟨A,hS,hsum,fun W hW hW₀=>invariant_finite_multiplicity ρ hu T hT hsep hcomm W hW hW₀ A hA⟩

end TruthMines.Core.RepresentationTheory
end
