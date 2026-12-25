/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.GLKernelBound
public import TruthMines.Core.NumberTheory.Automorphic.Induction.Exactness

@[expose] public noncomputable section
set_option autoImplicit false
open Function Matrix Set MeasureTheory NumberField Filter Topology Bornology
open scoped Classical BigOperators RestrictedProduct SchwartzMap
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/- Genuine nonnegative restricted tests supported in any neighborhood
of the identity. Reuse finite-place total disconnectedness from
Induction.Exactness, exposing it for this actual downstream use. -/

private theorem exists_compactClopen_one (w : FinPlace K) {U : Set (PlaceGL n (.fin w))}
    (hU : U∈𝓝 (1 : PlaceGL n (.fin w))) :
    ∃ C : Set (PlaceGL n (.fin w)),IsCompact C ∧ IsClopen C ∧ 1∈C ∧ C⊆U := by
  let : TotallyDisconnectedSpace (PlaceGL n (.fin w)) := TruthMines.Core.NumberTheory.Automorphic.finitePlaceGL_totallyDisconnected n w
  let J := placeGLSubgroup n (.fin w)
  have hJ := finitePlaceIntegralSubgroup_isCompact n w
  have hJo := placeGLSubgroup_isOpen n (.fin w)
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have h := (continuous_subtype_val.tendsto (1 : J)) hU
  obtain ⟨W,⟨hW,hW1⟩,hWU⟩ := (nhds_basis_isClopen (1 : J)).mem_iff.mp h
  let C : Set (PlaceGL n (.fin w)) := Subtype.val '' W
  have hC : IsCompact C := (hW.1.isCompact).image continuous_subtype_val
  refine ⟨C,hC,⟨hC.isClosed,hJo.isOpenEmbedding_subtypeVal.isOpenMap _ hW.2⟩,
    ⟨1,hW1,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hWU hx

/-- Positive real-valued smooth restricted tests form a local base at the
identity of actual adelic GL, with value one at the identity. -/
theorem exists_restrictedGLTest_nonneg_nhds {V : Set (AdelicGL n K)}
    (hV : V∈𝓝 (1 : AdelicGL n K)) :
    ∃ T : RestrictedGLTest n K, T.eval 1=1 ∧
      (∀ g, ∃ a : ℝ,0≤a ∧ T.eval g=(a:ℂ)) ∧ Function.support T.eval⊆V := by
  classical
  let e := adelicGLRestrictedProductEquiv n K
  have hV' : e.symm ⁻¹' V∈𝓝 (e 1) := by
    apply e.symm.continuous.continuousAt.preimage_mem_nhds
    simpa using hV
  obtain ⟨U,hU,hStd,hUV⟩ := RProd.exists_pi (placeGLSubgroup_isOpen n) hV'
  have hUone (v : Place K) : U v∈𝓝 (1 : PlaceGL n v) := by
    simpa [e] using hU v
  let D : Set (ArchGL n K) := univ.pi (fun w : InfinitePlace K=>U (.inf w))
  have hD : D∈𝓝 (1 : ArchGL n K) := set_pi_mem_nhds (finite_univ) (fun w _=>hUone (.inf w))
  let a := archGLEntries (n:=n) (K:=K)
  have ha := isOpenEmbedding_archGLEntries (n:=n) (K:=K)
  obtain ⟨f,hfs,hfc,hfd,hfn,hf1⟩ := exists_contDiff_tsupport_subset (n:=⊤) (ha.image_mem_nhds.mpr hD)
  let F : ArchVector (Fin n×Fin n) K→ℂ := Complex.ofRealCLM ∘ f
  have hFc : HasCompactSupport F := hfc.comp_left rfl
  have hFs : tsupport F⊆a '' D := (tsupport_comp_subset rfl _).trans hfs
  let A := hFc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hfd)
  have hloc (w : FinPlace K) : ∃ C : Set (PlaceGL n (.fin w)),
      IsCompact C ∧ IsClopen C ∧ 1∈C ∧ C⊆U (.fin w) ∧
        (U (.fin w)=(placeGLSubgroup n (.fin w):Set _)→C=U (.fin w)) := by
    by_cases he : U (.fin w)=(placeGLSubgroup n (.fin w):Set _)
    · refine ⟨U (.fin w),?_,?_,mem_of_mem_nhds (hUone _),Subset.rfl,fun _=>rfl⟩
      · rw [he];exact finitePlaceIntegralSubgroup_isCompact n w
      · rw [he];exact ⟨(finitePlaceIntegralSubgroup_isCompact n w).isClosed,placeGLSubgroup_isOpen n _⟩
    · obtain ⟨C,hC,hCl,hC1,hCU⟩ := exists_compactClopen_one w (hUone (.fin w))
      exact ⟨C,hC,hCl,hC1,hCU,fun hh=>(he hh).elim⟩
  choose C hCc hCl hC1 hCU hCstd using hloc
  let b (w : FinPlace K) : PlaceGL n (.fin w)→ℂ := (C w).indicator (fun _=>1)
  have hb (w : FinPlace K) : IsLocallyConstant (b w) ∧ HasCompactSupport (b w) := by
    refine ⟨?_,?_⟩
    · change IsLocallyConstant ((C w).indicator (1 : PlaceGL n (.fin w)→ℂ))
      rw [←LocallyConstant.coe_charFn ℂ (hCl w)]
      exact (LocallyConstant.charFn ℂ (hCl w)).isLocallyConstant
    · exact (hCc w).of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal support_indicator_subset (hCl w).1)
  have hbstd : ∀ᶠ w : FinPlace K in cofinite,b w=basicGL n w := by
    filter_upwards [Place.eventually_iff_fin.mp hStd] with w hw
    simp only [b,basicGL,hCstd w hw,hw]
  let T : RestrictedGLTest n K :=
    ⟨A,hasCompactSupport_archGLEntries hFc (hFs.trans (image_subset_range _ _)),b,hb,hbstd⟩
  refine ⟨T,?_,?_,?_⟩
  · have harch : archGLProjection (1 : AdelicGL n K)=1 := by
      funext w
      simp [archGLProjection]
    have hstd : (∏ᶠ w : FinPlace K,T.fin w (adelicGLEval n (.fin w) 1))=1 := by
      apply finprod_eq_one_of_forall_eq_one
      intro w
      simp [T,b,hC1 w]
    rw [RestrictedGLTest.eval,harch,hstd,mul_one]
    change Complex.ofReal (f (a 1))=1
    rw [hf1]
    simp
  · intro g
    have hfinite := T.finiteMulSupport_eval g
    by_cases hgood : ∀ w : FinPlace K,adelicGLEval n (.fin w) g∈C w
    · have h1 : (∏ᶠ w : FinPlace K,T.fin w (adelicGLEval n (.fin w) g))=1 :=
        finprod_eq_one_of_forall_eq_one fun w=>by
          change (C w).indicator (fun _=>1) (adelicGLEval n (.fin w) g)=1
          rw [indicator_of_mem (hgood w)]
      refine ⟨f (a (archGLProjection g)),(hfn ⟨_,rfl⟩).1,?_⟩
      rw [RestrictedGLTest.eval,h1,mul_one]
      rfl
    · push Not at hgood
      obtain ⟨w,hw⟩ := hgood
      have h0 : T.fin w (adelicGLEval n (.fin w) g)=0 := by
        change (C w).indicator (fun _=>1) (adelicGLEval n (.fin w) g)=0
        rw [indicator_of_notMem hw]
      refine ⟨0,le_rfl,?_⟩
      rw [RestrictedGLTest.eval,finprod_eq_zero _ w h0 hfinite,mul_zero,Complex.ofReal_zero]
  · intro g hg
    have ha₁ : T.arch (a (archGLProjection g))≠0 := by
      intro hz
      apply hg
      change T.arch (a (archGLProjection g))*_ = 0
      rw [hz,zero_mul]
    have hA : archGLProjection g∈D := by
      obtain ⟨z,hz,hze⟩ := hFs (subset_tsupport _ ha₁)
      exact ha.injective hze ▸ hz
    have hF₁ (w : FinPlace K) : adelicGLEval n (.fin w) g∈C w := by
      by_contra h
      have h0 : T.fin w (adelicGLEval n (.fin w) g)=0 := by
        change (C w).indicator (fun _=>1) (adelicGLEval n (.fin w) g)=0
        rw [indicator_of_notMem h]
      exact hg (by rw [RestrictedGLTest.eval,finprod_eq_zero _ w h0
        (T.finiteMulSupport_eval g),mul_zero])
    have hg' : e g∈RProd.pi U := by
      intro v
      cases v with
      | inf w=>exact hA w (mem_univ _)
      | fin w=>exact hCU w (hF₁ w)
    have := hUV hg'
    simpa [e] using this

end TruthMines.Core.NumberTheory.Automorphic.Global
end
