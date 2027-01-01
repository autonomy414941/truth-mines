/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleZeroScheme
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CartierZeroFundamental

/-! # The Chow class of the closed zero scheme of an invertible sheaf section
For every nonzero global section on a Noetherian integral scheme, the pushforward of its true zero scheme's fundamental cycle represents the first Chow class of the line bundle.
See Stacks Project, Chow Homology, Section 42.24, Lemma 2. -/

@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Opposite Module
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
noncomputable section
universe u
variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] {M : X.Modules}

theorem zeroIdeal_on_chart_affine (A : FiniteFrameAtlas M) (s : Γ(M,⊤)) (i : Fin A.count)
    (V : (A.chart i).U.toScheme.affineOpens) :
    (sectionIdealOfAtlas A s).ideal ⟨(A.chart i).U.ι ''ᵁ V.val,V.prop.image_of_isOpenImmersion _⟩ =
      Ideal.span {sectionFrameCoordinate (A.chart i) s ((A.chart i).U.ι ''ᵁ V.val) ((A.chart i).U.ι_image_le V.val)} := by
  rw [← sectionFrameCoordinate_restrict (A.chart i) s le_rfl ((A.chart i).U.ι_image_le V.val)]
  exact ideal_of_principal_restriction _ _ _ (sectionIdealOfAtlas_chart A s i) _

theorem zeroIdeal_germ_at (A : FiniteFrameAtlas M) (s : Γ(M,⊤)) (x : X) :
    ∃ (i : Fin A.count) (hx : x ∈ (A.chart i).U) (W : X.affineOpens) (hxW : x ∈ W.val)
        (a : Γ(X,W.val)), (sectionIdealOfAtlas A s).ideal W = Ideal.span {a} ∧
          X.presheaf.germ W x hxW a = sectionLocalEquation s (A.chart i) hx := by
  obtain ⟨i,hx⟩ := A.cover x
  let U := (A.chart i).U
  let z : U := ⟨x,hx⟩
  obtain ⟨_,⟨V,hV,rfl⟩,hxV,_⟩ := U.toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  let W : X.affineOpens := ⟨U.ι ''ᵁ V,hV.image_of_isOpenImmersion _⟩
  have hxW : x ∈ W.val := ⟨z,hxV,rfl⟩
  let hWU := U.ι_image_le V
  refine ⟨i,hx,W,hxW,sectionFrameCoordinate (A.chart i) s W hWU,zeroIdeal_on_chart_affine A s i ⟨V,hV⟩,?_⟩
  rw [← sectionFrameCoordinate_restrict (A.chart i) s le_rfl hWU]
  exact X.presheaf.germ_res_apply (homOfLE hWU) x hxW _

variable [IsIntegral X]

/-- The actual scheme-theoretic zero locus computes the Cartier cycle of a
nonzero global section, including scheme-theoretic multiplicity. -/
theorem sectionZeroCartier_fundamentalCycle (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (hs : s ≠ 0) :
    cartierWeilCycle X (sectionZeroCartier hM s hs) = closedSubschemeCycle (sectionZeroIdeal hM s) := by
  apply effectiveCartier_fundamentalCycle
  intro x
  let A := finiteFrameAtlas hM
  obtain ⟨i,hx,W,hxW,a,ha,hg⟩ := zeroIdeal_germ_at A s x
  refine ⟨W,hxW,a,rationalSectionUnit hM s hs (A.chart i),ha,?_,sectionZeroCartier_local hM s hs (A.chart i) hx⟩
  rw [hg]
  exact algebraMap_sectionLocalEquation s (A.chart i) hx

/-- The fundamental cycle of the zero scheme lies in its correct degree;
this also proves purity of all its multiplicity-bearing components. -/
theorem sectionZeroFundamental_homogeneous (δ : CycleDimensionFunction X)
    (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) (hs : s ≠ 0) :
    closedSubschemeCycle (sectionZeroIdeal hM s) ∈ degreeCycles δ (δ.dim (genericPoint X)-1) := by
  rw [← sectionZeroCartier_fundamentalCycle hM s hs]
  exact cartierWeilCycle_mem X δ _

/-- Chow class of the embedded zero scheme with true multiplicities. -/
def sectionZeroSchemeChow (δ : CycleDimensionFunction X)
    (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) (hs : s ≠ 0) :
    ChowGroup δ (δ.dim (genericPoint X)-1) :=
  QuotientAddGroup.mk
    (⟨closedSubschemeCycle (sectionZeroIdeal hM s),sectionZeroFundamental_homogeneous δ hM s hs⟩ :
      degreeCycles δ (δ.dim (genericPoint X)-1))

/-- Stacks Project 42.24.2: the honest Chow class of the true closed zero
subscheme of any nonzero section is the first Chow class of the line bundle. -/
theorem lineBundleChowClass_eq_zeroScheme (δ : CycleDimensionFunction X)
    (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) (hs : s ≠ 0) :
    lineBundleChowClass δ hM = sectionZeroSchemeChow δ hM s hs := by
  rw [lineBundleChowClass_eq_section δ hM s hs]
  apply congrArg (fun c : degreeCycles δ (δ.dim (genericPoint X)-1) ↦
    (QuotientAddGroup.mk c : ChowGroup δ (δ.dim (genericPoint X)-1)))
  exact Subtype.ext (sectionZeroCartier_fundamentalCycle hM s hs)

section Push
variable (δ : CycleDimensionFunction X) (hM : IsRankOneSchemeModule M)
  (s : Γ(M,⊤)) (hs : s ≠ 0)

local instance : _root_.AlgebraicGeometry.IsNoetherian (sectionZeroScheme hM s) :=
  noetherian_of_immersion (sectionZeroImmersion hM s)

include hs in
/-- The zero scheme's own fundamental cycle has codimension one in the
grading induced from the ambient dimension function. -/
theorem sectionZeroFundamentalCycle_mem :
    fundamentalCycle (sectionZeroScheme hM s) ∈ degreeCycles (δ.onClosed (sectionZeroImmersion hM s))
      (δ.dim (genericPoint X)-1) := by
  intro z hz
  apply (mem_degreeCycles _ _ _).mp (sectionZeroFundamental_homogeneous δ hM s hs) (sectionZeroImmersion hM s z)
  intro hv
  have he := cycleExtend_apply_image (X := sectionZeroScheme hM s) (Y := X)
    ⟨sectionZeroImmersion hM s,(sectionZeroImmersion hM s).isClosedEmbedding.injective⟩
    (fundamentalCycle (sectionZeroScheme hM s)) z
  exact hz (he.symm.trans hv)

/-- Fulton's zero-locus formula expressed using the pre-existing closed
Chow pushforward, applied to the fundamental class on the zero scheme itself. -/
theorem lineBundleChowClass_eq_closedChowPush :
    lineBundleChowClass δ hM = closedChowPush (sectionZeroImmersion hM s) δ _
      (QuotientAddGroup.mk (⟨fundamentalCycle (sectionZeroScheme hM s),
        sectionZeroFundamentalCycle_mem δ hM s hs⟩ :
          degreeCycles (δ.onClosed (sectionZeroImmersion hM s)) _)) := by
  rw [lineBundleChowClass_eq_zeroScheme δ hM s hs]
  rfl

end Push

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
