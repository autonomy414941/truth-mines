module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CartierAssociatedCycle
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.OpenPrincipalDivisor

/-! # Rational equivalence in degree one below the generic dimension
On an integral Noetherian scheme, every relation in this degree is
one principal Weil divisor on the scheme itself. The actual rational
equivalence definition allows arbitrary integral closed subschemes;
strict monotonicity of the dimension forces each relevant closed
immersion to be surjective, hence an isomorphism. -/

@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{u}} [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
variable (δ : CycleDimensionFunction X)

/-- The existing principal Cartier divisor, followed by its actual
degree-graded Weil cycle. -/
def principalGradedHom : Additive X.functionFieldˣ →+
    degreeCycles δ (δ.dim (genericPoint X)-1) :=
  (cartierGradedCycle X δ).comp (principalCartier X).toAdditive

theorem principalGradedHom_val (q : X.functionFieldˣ) :
    (principalGradedHom δ (.ofMul q)).val = principalCycle q.val :=
  cartierWeilCycle_principal X q

theorem topRelationGenerator_principal (W : IntegralSubscheme X)
    (h : δ.dim (W.inclusion (genericPoint W.carrier)) = (δ.dim (genericPoint X)-1)+1)
    (f : W.carrier.functionField) (hf : f ≠ 0) :
    ∃ q : X.functionFieldˣ, W.divisorInDegree δ (δ.dim (genericPoint X)-1) h f =
      principalGradedHom δ (.ofMul q) := by
  have he : W.inclusion (genericPoint W.carrier) = genericPoint X := by
    by_contra hn
    have hl := δ.dim_lt_generic _ hn
    omega
  have hsurj : Surjective W.inclusion := ⟨by
    intro x
    have hr : IsClosed (Set.range W.inclusion) := W.inclusion.isClosedEmbedding.isClosed_range
    have hg : genericPoint X ∈ Set.range W.inclusion := ⟨genericPoint W.carrier,he⟩
    have H := (genericPoint_spec X).specializes (Set.mem_univ x)
    exact H.mem_closed hr hg⟩
  letI : Surjective W.inclusion := hsurj
  letI : IsIso W.inclusion := isIso_of_isClosedImmersion_of_surjective W.inclusion
  let e := openFunctionFieldIso W.inclusion
  let q := Units.mk0 (e.inv f) (by
    intro he
    apply hf
    apply (ConcreteCategory.bijective_of_isIso e.inv).1
    exact he.trans (map_zero e.inv.hom).symm)
  refine ⟨q,Subtype.ext ?_⟩
  rw [principalGradedHom_val]
  ext x
  obtain ⟨v,rfl⟩ := W.inclusion.surjective x
  change cycleExtend ⟨W.inclusion,W.inclusion.isClosedEmbedding.injective⟩
    (principalCycle f) (W.inclusion v) = X.ord (e.inv f) (W.inclusion v)
  have h0 := cycleExtend_apply_image (X := W.carrier) (Y := X)
    ⟨W.inclusion,W.inclusion.isClosedEmbedding.injective⟩ (principalCycle f) v
  have hh := order_restrict_open W.inclusion (e.inv f) v
  change W.carrier.ord (e.hom (e.inv f)) v = _ at hh
  have hinv : e.hom (e.inv f) = f := by
    change (e.inv ≫ e.hom) f = f
    rw [Iso.inv_hom_id]
    rfl
  rw [hinv] at hh
  exact h0.trans hh

/-- The top-minus-one subgroup of rational equivalences is the image
of the principal divisor map, not a larger subgroup. -/
theorem rationalEquivalences_top_sub_one :
    rationalEquivalences δ (δ.dim (genericPoint X)-1) = (principalGradedHom δ).range := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro a ⟨W,h,f,hf,rfl⟩
    obtain ⟨q,hq⟩ := topRelationGenerator_principal δ W h f hf
    exact ⟨.ofMul q,hq.symm⟩
  · rintro a ⟨q,rfl⟩
    apply (mem_relationCycles_iff _ _ _).1
    change (principalGradedHom δ q).val ∈ relationCycles δ _
    rw [show (principalGradedHom δ q).val = principalCycle q.toMul.val from principalGradedHom_val δ q.toMul]
    exact principalCycle_mem_relation δ _ (by omega) _ q.toMul.ne_zero

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
