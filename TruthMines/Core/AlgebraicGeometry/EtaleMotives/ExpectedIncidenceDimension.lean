/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RegularProjectiveIncidence

/-! # Expected dimension of the incidence divisor

Off the exceptional zero locus the tautological hyperplane is Cartier.
A nonempty regular sequence cannot exist in the Artinian local ring of
a generic point. Thus the dimension drops by one even when the base is
mixed-dimensional and has embedded components. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Order
open RingTheory.Sequence
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSection
open Projectivization Relative
universe u
variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem line_regular_at {L : X.Modules} (hL : HasLocalFrames L 1) (t : Γ(L,⊤))
    (z : (zeroIdeal hL t).subscheme) (V : X.Opens) (hv : (zeroIdeal hL t).subschemeι z ∈ V)
    (h : ∀ (W : X.Opens), W ≤ V → ∀ a : Γ(X,W), a • sectionValue t W = 0 → a = 0) :
    HasRegularEquationsAt (zeroIdeal hL t) ((zeroIdeal hL t).subschemeι z) 1 := by
  let I := zeroIdeal hL t
  let x := I.subschemeι z
  obtain ⟨U,hu,⟨l⟩⟩ := (hasLocalFrames_one L).mp hL x
  obtain ⟨W,hW,hw,hsub⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (show x ∈ V ⊓ U from ⟨hv,hu⟩)
  let A : X.affineOpens := ⟨W,hW⟩
  let eqv := openFrameEquiv l (hsub.trans inf_le_right)
  let b := eqv.symm (sectionValue t W)
  have hb : b ∈ nonZeroDivisors Γ(X,W) := by
    apply mem_nonZeroDivisors_iff_right.mpr
    intro a ha
    apply h W (hsub.trans inf_le_left) a
    apply eqv.symm.injective
    rw [map_smul,map_zero]
    exact ha
  let g := (X.presheaf.germ W x hw).hom
  let := X.presheaf.algebra_section_stalk (⟨x,hw⟩ : W)
  let P := (hW.primeIdealOf ⟨x,hw⟩).asIdeal
  let : IsLocalization.AtPrime (X.presheaf.stalk x) P := hW.isLocalization_stalk ⟨x,hw⟩
  have hg : g b ∈ nonZeroDivisors (X.presheaf.stalk x) :=
    IsLocalization.nonZeroDivisors_le_comap P.primeCompl (X.presheaf.stalk x) hb
  let e := biproductUniqueIso (fun _ : Fin 1 ↦ SheafOfModules.unit (X.ringCatSheaf.over W)) ≪≫
    restrictOpenModuleFrame l (hsub.trans inf_le_right)
  have hi : definingIdealAt I x = Ideal.span {g b} := by
    rw [definingIdealAt_chart I A hw,zeroIdeal_affine hL t A e,evaluationIdeal_line eqv,Ideal.map_span,Set.image_singleton]
  have hm : g b ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    have hk : g b ∈ definingIdealAt I x := hi ▸ Ideal.subset_span (Set.mem_singleton _)
    rw [definingIdealAt_subscheme] at hk
    exact (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top (I.subschemeι.stalkMap z).hom)) hk
  refine ⟨[g b],rfl,?_,(show Ideal.ofList [g b] = Ideal.span {g b} by simp [Ideal.ofList]).trans hi.symm⟩
  apply (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal (M:=X.presheaf.stalk x) (rs:=[g b]) (by simpa using hm)).mpr
  exact (isWeaklyRegular_cons_iff _ _ []).mpr ⟨(isRegular_iff_mem_nonZeroDivisors.mpr hg).left,IsWeaklyRegular.nil _ _⟩

omit [_root_.AlgebraicGeometry.IsNoetherian X] in
abbrev incidenceSection {E : X.Modules} {r : ℕ} (hE : HasLocalFrames E r)
    [IsAffineHom (pullback.diagonal (terminal.from X))] (v : Γ(E,⊤)) : Γ(twist E r hE 1,⊤) :=
  (tautologicalQuotient E r hE).app ⊤ (pullModuleSection (projection E r hE) E ⊤ v)

theorem incidence_regular_at {E : X.Modules} {r : ℕ} (hE : HasLocalFrames E r)
    [IsAffineHom (pullback.diagonal (terminal.from X))] [_root_.AlgebraicGeometry.IsNoetherian (projectivization E r hE)]
    (v : Γ(E,⊤)) (hL : HasLocalFrames (twist E r hE 1) 1)
    (z : (zeroIdeal hL (incidenceSection hE v)).subscheme)
    (hx : projection E r hE ((zeroIdeal hL (incidenceSection hE v)).subschemeι z) ∉ (zeroIdeal hE v).support) :
    HasRegularEquationsAt (zeroIdeal hL (incidenceSection hE v)) ((zeroIdeal hL (incidenceSection hE v)).subschemeι z) 1 := by
  obtain ⟨A,hA,hreg⟩ := exists_regular_linear_chart hE v _ hx
  apply line_regular_at hL _ z (vertical E r hE A) hA
  exact incidence_smul_eq_zero hE v A hreg

/-- It is enough for the universal divisor to have a regular equation at the
two highest ambient strata. At the upper one this is impossible on its support. -/
theorem expected_divisor_of_regular_at (δ : CycleDimensionFunction X) (k : ℤ) (J : X.IdealSheafData)
    (hX : ∀ x, δ.dim x ≤ k+1)
    (hr : ∀ z : J.subscheme, k ≤ δ.dim (J.subschemeι z) → HasRegularEquationsAt J (J.subschemeι z) 1) :
    (∀ z : J.subscheme, δ.dim (J.subschemeι z) ≤ k) ∧ RegularZeroAtExpectedPoints δ k 1 J := by
  constructor
  · intro z
    by_contra! hn
    let x := J.subschemeι z
    have hmax : IsMax x := by
      apply isMax_iff_forall_not_lt.mpr
      intro y hxy
      have h1 := δ.strictMono hxy
      have h2 := hX y
      change k < δ.dim x at hn
      omega
    let : Ring.KrullDimLE 0 (X.presheaf.stalk x) :=
      krullDimLE_of_coheight_le (by simpa using hmax.coheight_eq_zero.le)
    let : IsArtinianRing (X.presheaf.stalk x) := isArtinianRing_iff_krullDimLE_zero.mpr ‹_›
    obtain ⟨l,hl,hreg,_⟩ := hr z hn.le
    have hnil := eq_nil_of_isRegular_on_artinian hreg
    simp [hnil] at hl
  · intro z _ hd
    simpa only [HasRegularEquationsAt,definingIdealAt_subscheme] using hr z hd.ge

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSection
